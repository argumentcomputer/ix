import IxCCAiur.Compression.Refine.StarkVerifier.BoundsAff

/-! # ROM widths of the key and the closure widths (`Refine.StarkVerifier.BoundsWidths`)

Canonical segmented `<ROM:w>` verifier (`circuit_memseg_width`, matching
`AdmissionSpec.circuitMemsegWidth?`), `system_rom_widths`, and `assert_closure_widths_ok`
(with `ClosureWidthsLeaf`).

Generic list lemmas (`listDrop_obs`, `listLookup_obs`, `listLength_obs`, `field_in_list_refines`,
etc.) live in `BoundsLists.lean`, imported transitively via `BoundsAff.lean`. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs.Names
open Aiur.Library.List (RepList nodeEnumName)
open Refine.ProofDes (headersL messagesL)

/-! ## Local helpers -/

private theorem affTermL_not_cons {h : Heap F} {l : AffTermList} {v w : SourceValue F}
    (hl : RepAffTermList h l v) (ld : loadValue h v = .ok w)
    (hne : ∀ vs : List (SourceValue F), vs.length = 2 →
      w ≠ .construct «Lists::Node<StarkVerifier::AffTerm>» "Cons" vs) : l = .nil := by
  unfold RepAffTermList at hl
  rcases repList_load hl ld with ⟨he, -⟩ | ⟨_, _, hv, tp, -, rfl, -, -⟩
  · cases l with
    | nil => rfl
    | cons _ _ => simp [affTermsL] at he
  · exact absurd rfl (hne [hv, tp] rfl)

private theorem lkL_not_nil {h : Heap F} {l : SysLookupList} {v w : SourceValue F}
    (hl : RepSysLookups h l v) (ld : loadValue h v = .ok w)
    (hne : ∀ vs : List (SourceValue F), vs.length = 0 →
      w ≠ .construct «Lists::Node<SystemDeserialize::SysLookup>» "Nil" vs) :
    ∃ x l', l = .cons x l' := by
  unfold RepSysLookups at hl
  rw [lookupNodeEnum_eq] at hl
  rcases repList_load hl ld with ⟨-, rfl⟩ | ⟨_, _, _, _, he, -, -, -⟩
  · exact absurd rfl (hne [] rfl)
  · cases l with
    | nil => simp [lookupsL] at he
    | cons x l' => exact ⟨x, l', rfl⟩

private theorem lookupLength_name' : «Lists::length<SystemDeserialize::SysLookup>» =
    (Instance.mk "Lists::length" [.named "SystemDeserialize::SysLookup" []]).symbol := by
  decide +kernel

private theorem sysLookupListLen_eq_len : ∀ ls : SysLookupList,
    sysLookupListLen ls = (lookupsL ls).length
  | .nil => rfl
  | .cons _ rest => by simp [sysLookupListLen, lookupsL, sysLookupListLen_eq_len rest]; omega

private theorem affAsConst_fst_le (oa : OptAff) : (affAsConst oa).fst ≤ 1 := by
  cases oa with
  | none => simp [affAsConst]
  | some _ ts => cases ts <;> simp [affAsConst]

private theorem bit_or_natV {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) :
    ((1 : F) - ((1 : F) - (a : F)) * ((1 : F) - (b : F))) =
      ((if a == 1 || b == 1 then 1 else 0 : Nat) : F) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> simp

private theorem glEq_one_and_glAdd_one_zero_false (x : Nat) :
    ¬ (glEq x 1 = 1 ∧ glIsZero (glAdd x 1) = 1) := by
  rintro ⟨h1, h2⟩
  have hp : p = 18446744069414584321 := rfl
  unfold glEq at h1
  unfold glIsZero glAdd at h2
  rw [glPrime_eq_p] at h1 h2
  have hm1 : x % p = 1 := by
    have : 1 % p = 1 := Nat.mod_eq_of_lt (by rw [hp]; omega)
    rw [this] at h1
    split at h1 <;> simp_all
  have hm2 : (x + 1) % p = 0 := by
    split at h2 <;> simp_all
  have : (x + 1) % p = 2 := by
    rw [Nat.add_mod, hm1, Nat.mod_eq_of_lt (show 1 < p by rw [hp]; omega)]
    exact Nat.mod_eq_of_lt (by rw [hp]; omega)
  omega

/-- Look up a `SysNode` in `RepSysNodes` by canonical index, returning membership as well. -/
theorem lookupSysNode_obs {ns : SysNodeList} {i : Nat} {nv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hi : Canon i) (hns : RepSysNodes h ns nv)
    (ob : ObsFn W «Lists::lookup<SystemDeserialize::SysNode>» [nv, natV i] h r h' cs) :
    h' = h ∧ i < (sysNodesL ns).length ∧ RepSysNode h (sysNodeLookup ns i) r ∧
      sysNodeLookup ns i ∈ sysNodesL ns := by
  rw [lookupNode_name] at ob
  obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hi hns ob
  have hget := sysNodeLookup_get ns i hlt
  refine ⟨rfl, hlt, hget ▸ hn, hget ▸ List.getElem_mem hlt⟩

private theorem canon_of_lt16 {x : Nat} (hx : x < 2 ^ 16) : Canon x := by
  unfold Canon; rw [p_eq]; omega

private theorem bit_eq_one_iff {b : Nat} (hb : b ≤ 1) : (natV b : SourceValue F) = .field 1 ↔ b = 1 := by
  constructor
  · intro e
    exact natCast_inj (canon_of_lt (by omega)) (canon_of_lt (by omega)) (by simpa [natV] using e)
  · intro e; rw [e]; rfl

private theorem bit_ne_one_iff {b : Nat} (hb : b ≤ 1) : (natV b : SourceValue F) ≠ .field 1 ↔ b ≠ 1 := by
  rw [not_iff_not]; exact bit_eq_one_iff hb

private theorem bit_eq_zero_iff {b : Nat} (hb : b ≤ 1) : (natV b : SourceValue F) = .field 0 ↔ b = 0 := by
  constructor
  · intro e
    exact natCast_inj (canon_of_lt (by omega)) (canon_of_lt (by omega)) (by simpa [natV] using e)
  · intro e; rw [e]; rfl

private theorem bit_ne_zero_iff {b : Nat} (hb : b ≤ 1) : (natV b : SourceValue F) ≠ .field 0 ↔ b ≠ 0 := by
  rw [not_iff_not]; exact bit_eq_zero_iff hb

private theorem natV_eq_field_iff {a b : Nat} (ha : Canon a) (hb : Canon b) :
    (natV a : SourceValue F) = natV b ↔ a = b := by
  constructor
  · intro e; exact natCast_inj ha hb (Value.field.inj e)
  · intro e; rw [e]

private theorem glEq_eq_ite {a b : Nat} (ha : Canon a) (hb : Canon b) :
    glEq a b = if a == b then 1 else 0 := by
  unfold glEq Canon at *
  rw [glPrime_eq_p, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-! ## Affine node/lookup matchers -/

theorem nodeIsConstEq_le_one (affsRev : OptAffList) (nc id target : Nat) :
    nodeIsConstEq affsRev nc id target ≤ 1 := by
  unfold nodeIsConstEq; dsimp only; split <;> omega

theorem node_is_const_eq_refines {affsRev : OptAffList} {nc id target : Nat}
    {av r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hnc : nc < 2 ^ 16) (hid : id < 2 ^ 16) (hlen : (optAffsL affsRev).length = nc)
    (hav : RepOptAffList h affsRev av)
    (ob : ObsFn W "StarkVerifier::node_is_const_eq" [av, natV nc, natV id, natV target] h r h' cs) :
    h' = h ∧ r = natV (nodeIsConstEq affsRev nc id target) := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::node_is_const_eq».obs ob
  rename_i epa eac hsub ez hmul _
  obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hid hlen hav epa
  obtain ⟨rfl, et, -⟩ := aff_as_const_refines hoa eac
  obtain ⟨rfl, rfl⟩ := tuple2 et
  rw [natV_glSub] at hsub; cases hsub
  obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
  rw [glIsZero_sub_eq_glEq] at hmul
  obtain rfl := byte_mul_natV hmul
  refine ⟨rfl, ?_⟩
  apply congrArg natV
  unfold nodeIsConstEq
  dsimp only
  have hf := affAsConst_fst_le (priorAff affsRev nc id)
  have hg := glEq_le_one (affAsConst (priorAff affsRev nc id)).snd target
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hf with h1 | h1 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hg with h2 | h2 <;> simp [h1, h2]

theorem affIsMainPlusConst_le_one (oa : OptAff) (col k : Nat) :
    affIsMainPlusConst oa col k ≤ 1 := by
  unfold affIsMainPlusConst
  split
  · split <;> omega
  · omega

theorem aff_is_main_plus_const_refines {oa : OptAff} {col k : Nat} {oav r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hcol : Canon col) (hoa : RepOptAff h oa oav)
    (ob : ObsFn W "StarkVerifier::aff_is_main_plus_const" [oav, natV col, natV k] h r h' cs) :
    h' = h ∧ r = natV (affIsMainPlusConst oa col k) := by
  cases oa with
  | none =>
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_is_main_plus_const».obs ob with
    | other => rename_i _ hr hh _; exact ⟨hh, by rw [hr]; rfl⟩
    | Some_Cons_Nil => rename_i heq _ _ _ _ _ _ _ _ _ _ _; exact (ctor_ne (by decide) (hoa.symm.trans heq)).elim
    | Some_Cons_other => rename_i heq _ _ _ _ _ _; exact (ctor_ne (by decide) (hoa.symm.trans heq)).elim
    | Some_other => rename_i heq _ _ _ _ _; exact (ctor_ne (by decide) (hoa.symm.trans heq)).elim
  | some c ts =>
    obtain ⟨tv, hv, hc, hts, -⟩ := hoa
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_is_main_plus_const».obs ob with
    | other => rename_i hne _ _ _; exact (hne [natV c, tv] rfl hv).elim
    | Some_other =>
      rename_i heq ld hne hr hh _
      rw [hv] at heq
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain rfl := affTermL_not_cons hts ld hne
      exact ⟨hh, by rw [hr]; rfl⟩
    | Some_Cons_other =>
      rename_i heq ld1 ld2 hne hr hh _
      rw [hv] at heq
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨t0, r1, rfl, -, hr1⟩ := affTermL_cons hts ld1
      obtain ⟨t1, r2, rfl⟩ := affTermL_not_nil hr1 ld2 (fun e => hne [] rfl e)
      exact ⟨hh, by rw [hr]; rfl⟩
    | Some_Cons_Nil =>
      rename_i heq ld1 ld2 subC ezC subK ezK mul1 subV ezV mul2 _
      rw [hv] at heq
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨t0, r1, rfl, ⟨ht0v, ht0c, ht0k⟩, hr1⟩ := affTermL_cons hts ld1
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      obtain rfl := affTermL_nil hr1 ld2
      rw [natV_glSub] at subC; cases subC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezC
      rw [glIsZero_sub_eq_glEq] at mul1
      rw [natV_glSub] at subK; cases subK
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezK
      rw [glIsZero_sub_eq_glEq] at mul1
      obtain rfl := byte_mul_natV mul1
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subV; cases subV
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezV
      rw [glIsZero_sub_eq_glEq] at mul2
      obtain rfl := byte_mul_natV mul2
      refine ⟨rfl, ?_⟩
      apply congrArg natV
      unfold affIsMainPlusConst
      have hkEq : glEq t0.col col = if t0.col == col then 1 else 0 :=
        glEq_eq_ite (canon_of_lt16 ht0c) hcol
      rw [hkEq]
      have h1 := glEq_le_one c k
      have h3 := glEq_le_one t0.coeff 1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h1 | h1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with h3 | h3 <;>
        cases h2 : (t0.col == col) <;> simp [h1, h2, h3]

theorem affIsNegMain_le_one (oa : OptAff) (col : Nat) : affIsNegMain oa col ≤ 1 := by
  unfold affIsNegMain
  split
  · split <;> omega
  · omega

theorem aff_is_neg_main_refines {oa : OptAff} {col : Nat} {oav r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hcol : Canon col) (hoa : RepOptAff h oa oav)
    (ob : ObsFn W "StarkVerifier::aff_is_neg_main" [oav, natV col] h r h' cs) :
    h' = h ∧ r = natV (affIsNegMain oa col) := by
  cases oa with
  | none =>
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_is_neg_main».obs ob with
    | other => rename_i _ hr hh _; exact ⟨hh, by rw [hr]; rfl⟩
    | Some_Cons_Nil => rename_i heq _ _ _ _ _ _ _ _ _ _; exact (ctor_ne (by decide) (hoa.symm.trans heq)).elim
    | Some_Cons_other => rename_i heq _ _ _ _ _ _; exact (ctor_ne (by decide) (hoa.symm.trans heq)).elim
    | Some_other => rename_i heq _ _ _ _ _; exact (ctor_ne (by decide) (hoa.symm.trans heq)).elim
  | some c ts =>
    obtain ⟨tv, hv, hc, hts, -⟩ := hoa
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_is_neg_main».obs ob with
    | other => rename_i hne _ _ _; exact (hne [natV c, tv] rfl hv).elim
    | Some_other =>
      rename_i heq ld hne hr hh _
      rw [hv] at heq
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain rfl := affTermL_not_cons hts ld hne
      exact ⟨hh, by rw [hr]; rfl⟩
    | Some_Cons_other =>
      rename_i heq ld1 ld2 hne hr hh _
      rw [hv] at heq
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨t0, r1, rfl, -, hr1⟩ := affTermL_cons hts ld1
      obtain ⟨t1, r2, rfl⟩ := affTermL_not_nil hr1 ld2 (fun e => hne [] rfl e)
      exact ⟨hh, by rw [hr]; rfl⟩
    | Some_Cons_Nil =>
      rename_i heq ld1 ld2 ezC subK ezK mul1 addV ezV mul2 _
      rw [hv] at heq
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨t0, r1, rfl, ⟨ht0v, ht0c, ht0k⟩, hr1⟩ := affTermL_cons hts ld1
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      obtain rfl := affTermL_nil hr1 ld2
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezC
      rw [natV_glSub] at subK; cases subK
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezK
      rw [glIsZero_sub_eq_glEq] at mul1
      obtain rfl := byte_mul_natV mul1
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at addV; cases addV
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezV
      obtain rfl := byte_mul_natV mul2
      refine ⟨rfl, ?_⟩
      apply congrArg natV
      unfold affIsNegMain
      have hkEq : glEq t0.col col = if t0.col == col then 1 else 0 :=
        glEq_eq_ite (canon_of_lt16 ht0c) hcol
      rw [hkEq]
      have h1 := glIsZero_le_one c
      have h3 := glIsZero_le_one (glAdd t0.coeff 1)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h1 | h1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with h3 | h3 <;>
        cases h2 : (t0.col == col) <;> simp [h1, h2, h3]

theorem affTermsMatchActives_le_one (ts : AffTermList) (stride l lanes : Nat) :
    affTermsMatchActives ts stride l lanes ≤ 1 := by
  induction ts generalizing l with
  | nil => unfold affTermsMatchActives; split <;> omega
  | cons _ rest ih =>
    unfold affTermsMatchActives
    split
    · omega
    · split
      · exact ih (l + 1)
      · omega

theorem aff_terms_match_actives_refines (ts : AffTermList) : ∀ {stride l lanes : Nat}
    {tv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon lanes → l ≤ lanes → 2 + lanes * stride < p → RepAffTermList h ts tv →
    ObsFn W "StarkVerifier::aff_terms_match_actives" [tv, natV stride, natV l, natV lanes] h r h' cs →
    h' = h ∧ r = natV (affTermsMatchActives ts stride l lanes) := by
  induction ts with
  | nil =>
    intro stride l lanes tv r h h' cs hlanes hle hbound hts ob
    have hlC : Canon l := by unfold Canon at hlanes ⊢; omega
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_terms_match_actives».obs ob with
    | n1_Nil =>
      rename_i hsub ez ld hr hh _
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, heq⟩ := fields_is_zero_natV ez
      rw [glIsZero_sub_eq_glEq] at heq
      have hll : l = lanes := (glEq_canon_iff hlC hlanes).mp ((bit_eq_one_iff (glEq_le_one l lanes)).mp heq.symm)
      exact ⟨hh, by rw [hr]; simp [affTermsMatchActives, hll, natV]⟩
    | n1_other =>
      rename_i hsub ez ld hne _ _ _
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, -⟩ := fields_is_zero_natV ez
      exact (affTermL_not_nil hts ld (fun e => hne [] rfl e) |> fun ⟨_, _, h⟩ => by cases h)
    | other_Cons_n1 =>
      rename_i hsub ez _ ld _ _ _ _ _ _ _ _ _ _
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, -⟩ := fields_is_zero_natV ez
      obtain ⟨_, _, he, -⟩ := affTermL_cons hts ld; cases he
    | other_Cons_other =>
      rename_i hsub ez _ ld _ _ _ _ _ _ _ _ _ _ _
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, -⟩ := fields_is_zero_natV ez
      obtain ⟨_, _, he, -⟩ := affTermL_cons hts ld; cases he
    | other_other =>
      rename_i hsub ez hne _ _ hr hh _
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
      rw [glIsZero_sub_eq_glEq] at hne
      have hll : l ≠ lanes := fun e => hne (by rw [(glEq_canon_iff hlC hlanes).mpr e]; rfl)
      exact ⟨hh, by rw [hr]; simp [affTermsMatchActives, hll, natV]⟩
  | cons t0 rest ih =>
    intro stride l lanes tv r h h' cs hlanes hle hbound hts ob
    have hlC : Canon l := by unfold Canon at hlanes ⊢; omega
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_terms_match_actives».obs ob with
    | n1_Nil =>
      rename_i hsub ez ld _ _ _
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, -⟩ := fields_is_zero_natV ez
      cases affTermL_nil hts ld
    | n1_other =>
      rename_i hsub ez _ _ hr hh _
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, heq⟩ := fields_is_zero_natV ez
      rw [glIsZero_sub_eq_glEq] at heq
      have hll : l = lanes := (glEq_canon_iff hlC hlanes).mp ((bit_eq_one_iff (glEq_le_one l lanes)).mp heq.symm)
      exact ⟨hh, by rw [hr]; simp [affTermsMatchActives, hll, natV]⟩
    | other_other =>
      rename_i hsub ez _ ld hne _ _ _
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, -⟩ := fields_is_zero_natV ez
      cases affTermL_not_cons hts ld hne
    | other_Cons_n1 =>
      rename_i hsub ez hne ld hmul hadd2 hsubC ezC subV ezV hmul1 hadd1 rec _
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
      rw [glIsZero_sub_eq_glEq] at hne
      have hll : l ≠ lanes := fun e => hne (by rw [(glEq_canon_iff hlC hlanes).mpr e]; rfl)
      obtain ⟨t0', rest', he, ⟨ht0v, ht0c, -⟩, hrest⟩ := affTermL_cons hts ld
      cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      obtain rfl := byte_mul_natV hmul
      rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl] at hadd2
      obtain rfl := byte_add_natV hadd2
      rw [natV_glSub] at hsubC; cases hsubC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezC
      rw [glIsZero_sub_eq_glEq] at hmul1
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subV; cases subV
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezV
      rw [glIsZero_sub_eq_glEq] at hmul1
      have hmul1' := byte_mul_natV hmul1
      have hm1 : glEq t0.col (2 + l * stride) * glEq t0.coeff 1 = 1 :=
        (bit_eq_one_iff (bit_mul_le_one (glEq_le_one _ _) (glEq_le_one _ _))).mp hmul1'.symm
      obtain ⟨he1, he2⟩ := bit_mul_eq_one (glEq_le_one _ _) hm1
      have hls : 2 + l * stride < p := by
        have := Nat.mul_le_mul_right stride hle; omega
      have hcolEq : t0.col = 2 + l * stride := (glEq_canon_iff (canon_of_lt16 ht0c) hls).mp he1
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at hadd1
      obtain rfl := byte_add_natV hadd1
      obtain ⟨hh, hr⟩ := ih hlanes (by omega) hbound hrest rec
      refine ⟨hh, ?_⟩
      simpa [affTermsMatchActives, hll, hcolEq, he2] using hr
    | other_Cons_other =>
      rename_i hsub ez hne ld hmul hadd2 hsubC ezC subV ezV hmul1 hne1 hr hh _
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
      rw [glIsZero_sub_eq_glEq] at hne
      have hll : l ≠ lanes := fun e => hne (by rw [(glEq_canon_iff hlC hlanes).mpr e]; rfl)
      obtain ⟨t0', rest', he, ⟨ht0v, ht0c, -⟩, -⟩ := affTermL_cons hts ld
      cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      obtain rfl := byte_mul_natV hmul
      rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl] at hadd2
      obtain rfl := byte_add_natV hadd2
      rw [natV_glSub] at hsubC; cases hsubC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezC
      rw [glIsZero_sub_eq_glEq] at hmul1
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subV; cases subV
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezV
      rw [glIsZero_sub_eq_glEq] at hmul1
      obtain rfl := byte_mul_natV hmul1
      have hls : 2 + l * stride < p := by
        have := Nat.mul_le_mul_right stride hle; omega
      have hnot : ¬ (t0.col == 2 + l * stride && glEq t0.coeff 1 == 1) = true := by
        intro hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        apply hne1
        rw [(glEq_canon_iff (canon_of_lt16 ht0c) hls).mpr hc.1, hc.2]
        rfl
      exact ⟨hh, by rw [hr]; simp [affTermsMatchActives, hll, hnot, natV]⟩

theorem affIsBasePlusActives_le_one (oa : OptAff) (stride lanes : Nat) :
    affIsBasePlusActives oa stride lanes ≤ 1 := by
  unfold affIsBasePlusActives
  split
  · split
    · exact affTermsMatchActives_le_one _ _ _ _
    · omega
  · omega

theorem aff_is_base_plus_actives_refines {oa : OptAff} {stride lanes : Nat}
    {oav r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hlanes : Canon lanes) (hbound : 2 + lanes * stride < p) (hoa : RepOptAff h oa oav)
    (ob : ObsFn W "StarkVerifier::aff_is_base_plus_actives" [oav, natV stride, natV lanes] h r h' cs) :
    h' = h ∧ r = natV (affIsBasePlusActives oa stride lanes) := by
  cases oa with
  | none =>
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_is_base_plus_actives».obs ob with
    | other => rename_i _ hr hh _; exact ⟨hh, by rw [hr]; rfl⟩
    | Some_n1_Cons_n1 => rename_i heq _ _ _ _ _ _ _ _; exact (ctor_ne (by decide) (hoa.symm.trans heq)).elim
    | Some_n1_Cons_other => rename_i heq _ _ _ _ _ _ _ _ _ _; exact (ctor_ne (by decide) (hoa.symm.trans heq)).elim
    | Some_n1_other => rename_i heq _ _ _ _ _ _; exact (ctor_ne (by decide) (hoa.symm.trans heq)).elim
    | Some_other => rename_i heq _ _ _ _ _; exact (ctor_ne (by decide) (hoa.symm.trans heq)).elim
  | some c ts =>
    obtain ⟨tv, hv, hc, hts, -⟩ := hoa
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_is_base_plus_actives».obs ob with
    | other => rename_i hne _ _ _; exact (hne [natV c, tv] rfl hv).elim
    | Some_other =>
      rename_i heq ez hne hr hh _
      rw [hv] at heq
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
      have hc0 : glIsZero c ≠ 1 := (bit_ne_one_iff (glIsZero_le_one c)).mp hne
      cases ts <;> exact ⟨hh, by rw [hr]; simp [affIsBasePlusActives, hc0, natV]⟩
    | Some_n1_other =>
      rename_i heq ez ld hne hr hh _
      rw [hv] at heq
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨rfl, -⟩ := fields_is_zero_natV ez
      obtain rfl := affTermL_not_cons hts ld hne
      exact ⟨hh, by rw [hr]; rfl⟩
    | Some_n1_Cons_other =>
      rename_i heq ez ld ezK subV ezV hmul hne hr hh _
      rw [hv] at heq
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨rfl, hezc⟩ := fields_is_zero_natV ez
      have hc0 : glIsZero c = 1 := (bit_eq_one_iff (glIsZero_le_one c)).mp hezc.symm
      obtain ⟨t0, rest, rfl, ⟨ht0v, ht0c, -⟩, -⟩ := affTermL_cons hts ld
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezK
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subV; cases subV
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezV
      rw [glIsZero_sub_eq_glEq] at hmul
      obtain rfl := byte_mul_natV hmul
      have hnot : ¬ (t0.col == 0 && glEq t0.coeff 1 == 1) = true := by
        intro hc'
        simp only [Bool.and_eq_true, beq_iff_eq] at hc'
        apply hne
        rw [(glIsZero_canon_iff (canon_of_lt16 ht0c)).mpr hc'.1, hc'.2]
        rfl
      exact ⟨hh, by rw [hr]; simp [affIsBasePlusActives, hc0, hnot, natV]⟩
    | Some_n1_Cons_n1 =>
      rename_i heq ez ld ezK subV ezV hmul erec _
      rw [hv] at heq
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨rfl, hezc⟩ := fields_is_zero_natV ez
      have hc0 : glIsZero c = 1 := (bit_eq_one_iff (glIsZero_le_one c)).mp hezc.symm
      obtain ⟨t0, rest, rfl, ⟨ht0v, ht0c, -⟩, hrest⟩ := affTermL_cons hts ld
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezK
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subV; cases subV
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezV
      rw [glIsZero_sub_eq_glEq] at hmul
      have hm := byte_mul_natV hmul
      have hm1 : glIsZero t0.col * glEq t0.coeff 1 = 1 :=
        (bit_eq_one_iff (bit_mul_le_one (glIsZero_le_one _) (glEq_le_one _ _))).mp hm.symm
      obtain ⟨he1, he2⟩ := bit_mul_eq_one (glIsZero_le_one _) hm1
      have hcol0 : t0.col = 0 := (glIsZero_canon_iff (canon_of_lt16 ht0c)).mp he1
      rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at erec
      obtain ⟨hh, hr⟩ := aff_terms_match_actives_refines rest hlanes (Nat.zero_le _) hbound hrest erec
      refine ⟨hh, ?_⟩
      simpa [affIsBasePlusActives, hc0, hcol0, he2] using hr

/-! ## `find_memseg_cand_w`, `rom_payload_match`, `has_lookup_rom_pull`, `has_lookup_memseg` -/

private def findCandHit (affsRev : OptAffList) (nc : Nat) (lk : SysLookup) : NatPair :=
  match lk.args with
  | .cons a0 (.cons a1 (.cons _ .nil)) =>
    let r0 := affAsConst (priorAff affsRev nc a0)
    let r1 := affAsConst (priorAff affsRev nc a1)
    if r0.fst == 1 && r1.fst == 1 && glEq r0.snd 16 == 1 then { fst := 1, snd := r1.snd }
    else { fst := 0, snd := 0 }
  | _ => { fst := 0, snd := 0 }

private theorem findCandHit_fst_le (affsRev : OptAffList) (nc : Nat) (lk : SysLookup) :
    (findCandHit affsRev nc lk).fst ≤ 1 := by
  unfold findCandHit; split
  · dsimp only; split <;> simp
  · simp

private theorem findMemsegCandW_fst_le (affsRev : OptAffList) (nc : Nat) :
    ∀ lks : SysLookupList, (findMemsegCandW affsRev nc lks).fst ≤ 1
  | .nil => by simp [findMemsegCandW]
  | .cons lk rest => by
    have hhit := findCandHit_fst_le affsRev nc lk
    change (if (findCandHit affsRev nc lk).fst == 1 then findCandHit affsRev nc lk
      else findMemsegCandW affsRev nc rest).fst ≤ 1
    split
    · exact hhit
    · exact findMemsegCandW_fst_le affsRev nc rest

private theorem find_memseg_cand_w_seg_refines {affsRev : OptAffList} {nc : Nat}
    {lk : SysLookup} {av lkv restv x_lks r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hnc : nc < 2 ^ 16) (hlen : (optAffsL affsRev).length = nc)
    (hav : RepOptAffList h affsRev av) (hlk : RepSysLookup h lk lkv)
    (hargs16 : ∀ a ∈ lk.args.toL, a < 2 ^ 16)
    {e0 e1 : SourceValue F}
    (hmk : lkv = .construct "SystemDeserialize::SysLookup" "Mk" [e0, e1])
    (seg : MultiStarkSource.Aggregate.Obs.«StarkVerifier::find_memseg_cand_w».Seg_yvonlggb
      e0 e1 lkv restv av (natV nc) x_lks h r h' cs) :
    h' = h ∧ r = .tuple [natV (findCandHit affsRev nc lk).fst,
      natV (findCandHit affsRev nc lk).snd] ∧ Canon (findCandHit affsRev nc lk).snd := by
  obtain ⟨argsv, hlkv, -, hargs⟩ := hlk
  rw [hlkv] at hmk
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
  obtain ⟨-, rfl⟩ := hmk
  cases seg with
  | other =>
    rename_i ld hne hr hh _
    have hnil := natL_not_cons hargs ld hne
    exact ⟨hh, by rw [hr]; simp [findCandHit, hnil, natV],
      by simp only [findCandHit, hnil]; exact canon_of_lt (n := 0) (by omega)⟩
  | Cons_other =>
    rename_i ld1 ld2 hne hr hh _
    obtain ⟨a0, r1, he1, -, -, hr1⟩ := natL_cons hargs ld1
    have hnil := natL_not_cons hr1 ld2 hne
    exact ⟨hh, by rw [hr]; simp [findCandHit, he1, hnil, natV],
      by simp only [findCandHit, he1, hnil]; exact canon_of_lt (n := 0) (by omega)⟩
  | Cons_Cons_other =>
    rename_i ld1 ld2 ld3 hne hr hh _
    obtain ⟨a0, r1, he1, -, -, hr1⟩ := natL_cons hargs ld1
    obtain ⟨a1, r2, rfl, -, -, hr2⟩ := natL_cons hr1 ld2
    have hnil := natL_not_cons hr2 ld3 hne
    exact ⟨hh, by rw [hr]; simp [findCandHit, he1, hnil, natV],
      by simp only [findCandHit, he1, hnil]; exact canon_of_lt (n := 0) (by omega)⟩
  | Cons_Cons_Cons_other =>
    rename_i ld1 ld2 ld3 ld4 hne hr hh _
    obtain ⟨a0, r1, he1, -, -, hr1⟩ := natL_cons hargs ld1
    obtain ⟨a1, r2, rfl, -, -, hr2⟩ := natL_cons hr1 ld2
    obtain ⟨a2, r3, rfl, -, -, hr3⟩ := natL_cons hr2 ld3
    obtain ⟨a3, r4, rfl⟩ := natL_ne_nil hr3 ld4 hne
    exact ⟨hh, by rw [hr]; simp [findCandHit, he1, natV],
      by simp only [findCandHit, he1]; exact canon_of_lt (n := 0) (by omega)⟩
  | Cons_Cons_Cons_Nil =>
    rename_i ld1 ld2 ld3 ld4 pa0 ac0 pa1 ac1 mul01 sub16 ez16 mulOk hr mulW hh _
    obtain ⟨a0, r1, he1, rfl, -, hr1⟩ := natL_cons hargs ld1
    obtain ⟨a1, r2, rfl, rfl, -, hr2⟩ := natL_cons hr1 ld2
    obtain ⟨a2, r3, rfl, rfl, -, hr3⟩ := natL_cons hr2 ld3
    obtain rfl := natL_nil hr3 ld4
    have ha0 : a0 < 2 ^ 16 := hargs16 a0 (by simp [he1, NatList.toL])
    have ha1 : a1 < 2 ^ 16 := hargs16 a1 (by simp [he1, NatList.toL])
    obtain ⟨rfl, -, hoa0⟩ := prior_aff_refines hnc ha0 hlen hav pa0
    obtain ⟨rfl, et0, -⟩ := aff_as_const_refines hoa0 ac0
    obtain ⟨rfl, rfl⟩ := tuple2 et0
    obtain ⟨rfl, -, hoa1⟩ := prior_aff_refines hnc ha1 hlen hav pa1
    obtain ⟨rfl, et1, hc1⟩ := aff_as_const_refines hoa1 ac1
    obtain ⟨rfl, rfl⟩ := tuple2 et1
    obtain rfl := byte_mul_natV mul01
    rw [show (Value.field 16 : SourceValue F) = natV 16 by rfl, natV_glSub] at sub16; cases sub16
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez16
    rw [glIsZero_sub_eq_glEq] at mulOk
    obtain rfl := byte_mul_natV mulOk
    obtain rfl := byte_mul_natV mulW
    subst hr hh
    have hf0 := affAsConst_fst_le (priorAff affsRev nc a0)
    have hf1 := affAsConst_fst_le (priorAff affsRev nc a1)
    have hg := glEq_le_one (affAsConst (priorAff affsRev nc a0)).snd 16
    refine ⟨rfl, ?_, ?_⟩
    · simp only [findCandHit, he1]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hf0 with h0 | h0 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hf1 with h1 | h1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hg with h2 | h2 <;>
        simp [h0, h1, h2, natV]
    · simp only [findCandHit, he1]
      split_ifs
      · exact hc1
      · exact canon_of_lt (n := 0) (by omega)

theorem find_memseg_cand_w_refines (lks : SysLookupList) : ∀ {affsRev : OptAffList} {nc : Nat}
    {av lv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    nc < 2 ^ 16 → (optAffsL affsRev).length = nc → RepOptAffList h affsRev av →
    RepSysLookups h lks lv → (∀ lk ∈ lookupsL lks, ∀ a ∈ lk.args.toL, a < 2 ^ 16) →
    ObsFn W "StarkVerifier::find_memseg_cand_w" [av, natV nc, lv] h r h' cs →
    h' = h ∧ r = .tuple [natV (findMemsegCandW affsRev nc lks).fst,
      natV (findMemsegCandW affsRev nc lks).snd] ∧ Canon (findMemsegCandW affsRev nc lks).snd := by
  induction lks with
  | nil =>
    intro affsRev nc av lv r h h' cs _ _ _ hl _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::find_memseg_cand_w».obs ob with
    | Nil => rename_i _ hr hh _; exact ⟨hh, by rw [hr]; rfl, canon_of_lt (n := 0) (by omega)⟩
    | Cons_n1 => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hl ld; cases he
    | Cons_other => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hl ld; cases he
  | cons lk0 rest0 ih =>
    intro affsRev nc av lv r h h' cs hnc hlen hav hl hargs ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::find_memseg_cand_w».obs ob with
    | Nil => rename_i ld _ _ _; cases lkL_nil hl ld
    | Cons_n1 =>
      rename_i ld seg hr hh _
      obtain ⟨lk1, rest1, he, hlk, -⟩ := lkL_cons hl ld; cases he
      have h0 : ∀ a ∈ lk0.args.toL, a < 2 ^ 16 := hargs lk0 (by simp [lookupsL])
      obtain ⟨rfl, et, hc⟩ := find_memseg_cand_w_seg_refines hnc hlen hav hlk h0 rfl seg
      obtain ⟨e0, rfl⟩ := tuple2 et
      have hf1 : (findCandHit affsRev nc lk0).fst = 1 :=
        (bit_eq_one_iff (findCandHit_fst_le affsRev nc lk0)).mp e0.symm
      subst hr hh
      have hmir : findMemsegCandW affsRev nc (.cons lk0 rest0) = findCandHit affsRev nc lk0 := by
        change (if (findCandHit affsRev nc lk0).fst == 1 then findCandHit affsRev nc lk0
          else findMemsegCandW affsRev nc rest0) = _
        simp [hf1]
      refine ⟨rfl, ?_, ?_⟩
      · rw [hmir, hf1]; rfl
      · rw [hmir]; exact hc
    | Cons_other =>
      rename_i ld seg hne rec _
      obtain ⟨lk1, rest1, he, hlk, hrest⟩ := lkL_cons hl ld; cases he
      have h0 : ∀ a ∈ lk0.args.toL, a < 2 ^ 16 := hargs lk0 (by simp [lookupsL])
      have hR : ∀ lk ∈ lookupsL rest0, ∀ a ∈ lk.args.toL, a < 2 ^ 16 :=
        fun lk hm => hargs lk (by simp [lookupsL, hm])
      obtain ⟨rfl, et, -⟩ := find_memseg_cand_w_seg_refines hnc hlen hav hlk h0 rfl seg
      obtain ⟨rfl, rfl⟩ := tuple2 et
      have hf0 : (findCandHit affsRev nc lk0).fst ≠ 1 :=
        (bit_ne_one_iff (findCandHit_fst_le affsRev nc lk0)).mp hne
      obtain ⟨hh, hr, hc⟩ := ih hnc hlen hav hrest hR rec
      have hmir : findMemsegCandW affsRev nc (.cons lk0 rest0) = findMemsegCandW affsRev nc rest0 := by
        change (if (findCandHit affsRev nc lk0).fst == 1 then findCandHit affsRev nc lk0
          else findMemsegCandW affsRev nc rest0) = _
        simp [hf0]
      rw [hmir]; exact ⟨hh, hr, hc⟩

theorem romPayloadMatch_le_one (affsRev : OptAffList) (nc : Nat) :
    ∀ (args : NatList) (col rem : Nat), romPayloadMatch affsRev nc args col rem ≤ 1
  | .nil, _, 0 => by simp [romPayloadMatch]
  | .cons _ _, _, 0 => by simp [romPayloadMatch]
  | .nil, _, _ + 1 => by simp [romPayloadMatch]
  | .cons _ rest, col, rem + 1 => by
    simp only [romPayloadMatch]
    split
    · exact romPayloadMatch_le_one affsRev nc rest (col + 1) rem
    · omega

theorem romPayloadMatch_eq_one_imp_len (affsRev : OptAffList) (nc : Nat) :
    ∀ (rem : Nat) (args : NatList) (col : Nat),
      romPayloadMatch affsRev nc args col rem = 1 → rem = args.toL.length
  | 0, .nil, _, _ => rfl
  | 0, .cons _ _, _, h => by simp [romPayloadMatch] at h
  | _ + 1, .nil, _, h => by simp [romPayloadMatch] at h
  | rem + 1, .cons _ rest, col, h => by
    simp only [romPayloadMatch] at h
    split at h
    · have ih := romPayloadMatch_eq_one_imp_len affsRev nc rem rest (col + 1) h
      simp [NatList.toL, ih]
    · omega

theorem rom_payload_match_refines (args : NatList) : ∀ {affsRev : OptAffList} {nc col rem : Nat}
    {av argsv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    nc < 2 ^ 16 → (optAffsL affsRev).length = nc → col + args.toL.length < p → Canon rem →
    RepOptAffList h affsRev av → RepNatList h args argsv → (∀ a ∈ args.toL, a < 2 ^ 16) →
    ObsFn W "StarkVerifier::rom_payload_match" [av, natV nc, argsv, natV col, natV rem] h r h' cs →
    h' = h ∧ r = natV (romPayloadMatch affsRev nc args col rem) := by
  induction args with
  | nil =>
    intro affsRev nc col rem av argsv r h h' cs _ _ _ hrem _ hargs _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::rom_payload_match».obs ob with
    | n0_Nil =>
      rename_i h0 _ hr hh _
      have hr0 : rem = 0 := (natV_eq_field_iff hrem (canon_of_lt (by omega))).mp h0
      subst hr0; exact ⟨hh, by rw [hr]; rfl⟩
    | n0_other =>
      rename_i _ ld hne _ _ _
      obtain ⟨_, _, h⟩ := natL_ne_nil hargs ld hne; cases h
    | other_Cons_n1 =>
      rename_i _ ld _ _ _ _ _ _; obtain ⟨_, _, h, -⟩ := natL_cons hargs ld; cases h
    | other_Cons_other =>
      rename_i _ ld _ _ _ _ _ _; obtain ⟨_, _, h, -⟩ := natL_cons hargs ld; cases h
    | other_other =>
      rename_i hne _ _ hr hh _
      have hrne : rem ≠ 0 := fun e => hne (by rw [e]; rfl)
      cases rem with
      | zero => exact (hrne rfl).elim
      | succ k => exact ⟨hh, by rw [hr]; rfl⟩
  | cons a rest ih =>
    intro affsRev nc col rem av argsv r h h' cs hnc hlen hcol hrem hav hargs ha16 ob
    have hcolC : Canon col := by unfold Canon; simp [NatList.toL] at hcol; omega
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::rom_payload_match».obs ob with
    | n0_Nil => rename_i _ ld _ _ _; cases natL_nil hargs ld
    | n0_other =>
      rename_i h0 _ _ hr hh _
      have hr0 : rem = 0 := (natV_eq_field_iff hrem (canon_of_lt (by omega))).mp h0
      subst hr0; exact ⟨hh, by rw [hr]; rfl⟩
    | other_other =>
      rename_i _ ld hne _ _ _; cases natL_not_cons hargs ld hne
    | other_Cons_n1 =>
      rename_i hne ld epa empc hadd1 hsub1 rec _
      have hrne : rem ≠ 0 := fun e => hne (by rw [e]; rfl)
      cases rem with
      | zero => exact (hrne rfl).elim
      | succ k =>
        obtain ⟨a', rest', he, rfl, -, hrest⟩ := natL_cons hargs ld; cases he
        have ha0 : a < 2 ^ 16 := ha16 a (by simp [NatList.toL])
        have haR : ∀ x ∈ rest.toL, x < 2 ^ 16 := fun x hm => ha16 x (by simp [NatList.toL, hm])
        obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc ha0 hlen hav epa
        rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at empc
        obtain ⟨rfl, e1⟩ := aff_is_main_plus_const_refines hcolC hoa empc
        have hmpc : affIsMainPlusConst (priorAff affsRev nc a) col 0 = 1 :=
          (bit_eq_one_iff (affIsMainPlusConst_le_one _ _ _)).mp e1.symm
        rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at hadd1
        obtain rfl := byte_add_natV hadd1
        have hsubk : evalBinOp .sub (natV (k + 1) : SourceValue F) (.field 1) = .ok (natV k) := by
          simp [natV, sub_field]
        rw [hsubk] at hsub1; cases hsub1
        have hkC : Canon k := by unfold Canon at hrem ⊢; omega
        obtain ⟨hh, hr⟩ := ih hnc hlen (by simp [NatList.toL] at hcol ⊢; omega) hkC hav hrest haR rec
        exact ⟨hh, by simpa [romPayloadMatch, hmpc] using hr⟩
    | other_Cons_other =>
      rename_i hne ld epa empc hne1 hr hh _
      have hrne : rem ≠ 0 := fun e => hne (by rw [e]; rfl)
      cases rem with
      | zero => exact (hrne rfl).elim
      | succ k =>
        obtain ⟨a', rest', he, rfl, -, -⟩ := natL_cons hargs ld; cases he
        have ha0 : a < 2 ^ 16 := ha16 a (by simp [NatList.toL])
        obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc ha0 hlen hav epa
        rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at empc
        obtain ⟨rfl, rfl⟩ := aff_is_main_plus_const_refines hcolC hoa empc
        have hmpc : affIsMainPlusConst (priorAff affsRev nc a) col 0 ≠ 1 :=
          (bit_ne_one_iff (affIsMainPlusConst_le_one _ _ _)).mp hne1
        exact ⟨hh, by rw [hr]; simp [romPayloadMatch, hmpc, natV]⟩

private def romPullHit (affsRev : OptAffList) (nc : Nat) (lk : SysLookup)
    (countCol w baseCol addrOff payloadCol : Nat) : Nat :=
  if affIsNegMain (priorAff affsRev nc lk.multNode) countCol == 1 then
    match lk.args with
    | .cons a0 (.cons a1 (.cons a2 r3)) =>
      if nodeIsConstEq affsRev nc a0 2 == 1 &&
         nodeIsConstEq affsRev nc a1 w == 1 &&
         affIsMainPlusConst (priorAff affsRev nc a2) baseCol addrOff == 1 then
        romPayloadMatch affsRev nc r3 payloadCol w
      else 0
    | _ => 0
  else 0

private theorem romPullHit_le_one (affsRev : OptAffList) (nc : Nat) (lk : SysLookup)
    (countCol w baseCol addrOff payloadCol : Nat) :
    romPullHit affsRev nc lk countCol w baseCol addrOff payloadCol ≤ 1 := by
  unfold romPullHit
  split
  · split
    · split
      · exact romPayloadMatch_le_one _ _ _ _ _
      · omega
    · omega
  · omega

theorem hasLookupRomPull_le_one (affsRev : OptAffList) (nc : Nat) (lks : SysLookupList)
    (countCol w baseCol addrOff payloadCol : Nat) :
    hasLookupRomPull affsRev nc lks countCol w baseCol addrOff payloadCol ≤ 1 := by
  induction lks with
  | nil => simp [hasLookupRomPull]
  | cons lk rest ih =>
    change (if romPullHit affsRev nc lk countCol w baseCol addrOff payloadCol == 1 then 1
      else hasLookupRomPull affsRev nc rest countCol w baseCol addrOff payloadCol) ≤ 1
    split <;> [omega; exact ih]

private theorem has_lookup_rom_pull_seg_refines {affsRev : OptAffList} {nc : Nat}
    {lk : SysLookup} {countCol w baseCol addrOff payloadCol : Nat}
    {av lkv restv x_lks r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hnc : nc < 2 ^ 16) (hlen : (optAffsL affsRev).length = nc)
    (hcc : Canon countCol) (hw : Canon w) (hbc : Canon baseCol)
    (hpl : payloadCol + lk.args.toL.length < p)
    (hav : RepOptAffList h affsRev av) (hlk : RepSysLookup h lk lkv)
    (hm16 : lk.multNode < 2 ^ 16) (hargs16 : ∀ a ∈ lk.args.toL, a < 2 ^ 16)
    {e0 e1 : SourceValue F}
    (hmk : lkv = .construct "SystemDeserialize::SysLookup" "Mk" [e0, e1])
    (seg : MultiStarkSource.Aggregate.Obs.«StarkVerifier::has_lookup_rom_pull».Seg_yvonlggb
      e0 e1 lkv restv av (natV nc) x_lks (natV countCol) (natV w) (natV baseCol) (natV addrOff)
      (natV payloadCol) h r h' cs) :
    h' = h ∧ r = natV (romPullHit affsRev nc lk countCol w baseCol addrOff payloadCol) := by
  obtain ⟨argsv, hlkv, -, hargs⟩ := hlk
  rw [hlkv] at hmk
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
  obtain ⟨rfl, rfl⟩ := hmk
  cases seg with
  | other =>
    rename_i epa enm hne hr hh _
    obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hm16 hlen hav epa
    obtain ⟨rfl, rfl⟩ := aff_is_neg_main_refines hcc hoa enm
    have h0 : affIsNegMain (priorAff affsRev nc lk.multNode) countCol ≠ 1 :=
      (bit_ne_one_iff (affIsNegMain_le_one _ _)).mp hne
    exact ⟨hh, by rw [hr]; simp [romPullHit, h0, natV]⟩
  | n1_other =>
    rename_i epa enm ld hne hr hh _
    obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hm16 hlen hav epa
    obtain ⟨rfl, e1⟩ := aff_is_neg_main_refines hcc hoa enm
    have hnil := natL_not_cons hargs ld hne
    exact ⟨hh, by rw [hr]; simp [romPullHit, hnil, natV]⟩
  | n1_Cons_other =>
    rename_i epa enm ld1 ld2 hne hr hh _
    obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hm16 hlen hav epa
    obtain ⟨rfl, -⟩ := aff_is_neg_main_refines hcc hoa enm
    obtain ⟨a0, r1, he1, -, -, hr1⟩ := natL_cons hargs ld1
    have hnil := natL_not_cons hr1 ld2 hne
    exact ⟨hh, by rw [hr]; simp [romPullHit, he1, hnil, natV]⟩
  | n1_Cons_Cons_other =>
    rename_i epa enm ld1 ld2 ld3 hne hr hh _
    obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hm16 hlen hav epa
    obtain ⟨rfl, -⟩ := aff_is_neg_main_refines hcc hoa enm
    obtain ⟨a0, r1, he1, -, -, hr1⟩ := natL_cons hargs ld1
    obtain ⟨a1, r2, rfl, -, -, hr2⟩ := natL_cons hr1 ld2
    have hnil := natL_not_cons hr2 ld3 hne
    exact ⟨hh, by rw [hr]; simp [romPullHit, he1, hnil, natV]⟩
  | n1_Cons_Cons_Cons_n1 =>
    rename_i epa enm ld1 ld2 ld3 ec0 ec1 mul01 pa2 empc2 mulOk erpm _
    obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hm16 hlen hav epa
    obtain ⟨rfl, e1⟩ := aff_is_neg_main_refines hcc hoa enm
    have hnm : affIsNegMain (priorAff affsRev nc lk.multNode) countCol = 1 :=
      (bit_eq_one_iff (affIsNegMain_le_one _ _)).mp e1.symm
    obtain ⟨a0, r1, he1, rfl, -, hr1⟩ := natL_cons hargs ld1
    obtain ⟨a1, r2, rfl, rfl, -, hr2⟩ := natL_cons hr1 ld2
    obtain ⟨a2, r3, rfl, rfl, -, hr3⟩ := natL_cons hr2 ld3
    have ha0 : a0 < 2 ^ 16 := hargs16 a0 (by simp [he1, NatList.toL])
    have ha1 : a1 < 2 ^ 16 := hargs16 a1 (by simp [he1, NatList.toL])
    have ha2 : a2 < 2 ^ 16 := hargs16 a2 (by simp [he1, NatList.toL])
    have ha3 : ∀ x ∈ r3.toL, x < 2 ^ 16 := fun x hm => hargs16 x (by simp [he1, NatList.toL, hm])
    rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl] at ec0
    obtain ⟨rfl, rfl⟩ := node_is_const_eq_refines hnc ha0 hlen hav ec0
    obtain ⟨rfl, rfl⟩ := node_is_const_eq_refines hnc ha1 hlen hav ec1
    obtain rfl := byte_mul_natV mul01
    obtain ⟨rfl, -, hoa2⟩ := prior_aff_refines hnc ha2 hlen hav pa2
    obtain ⟨rfl, rfl⟩ := aff_is_main_plus_const_refines hbc hoa2 empc2
    have hm := byte_mul_natV mulOk
    have hm1 : nodeIsConstEq affsRev nc a0 2 * nodeIsConstEq affsRev nc a1 w *
        affIsMainPlusConst (priorAff affsRev nc a2) baseCol addrOff = 1 :=
      (bit_eq_one_iff (bit_mul_le_one (bit_mul_le_one (nodeIsConstEq_le_one _ _ _ _)
        (nodeIsConstEq_le_one _ _ _ _)) (affIsMainPlusConst_le_one _ _ _))).mp hm.symm
    obtain ⟨h01, h2⟩ := bit_mul_eq_one (bit_mul_le_one (nodeIsConstEq_le_one _ _ _ _)
      (nodeIsConstEq_le_one _ _ _ _)) hm1
    obtain ⟨h0, h1⟩ := bit_mul_eq_one (nodeIsConstEq_le_one _ _ _ _) h01
    have hpl3 : payloadCol + r3.toL.length < p := by simp [he1, NatList.toL] at hpl; omega
    obtain ⟨hh, hr⟩ := rom_payload_match_refines r3 hnc hlen hpl3 hw hav hr3 ha3 erpm
    exact ⟨hh, by simpa [romPullHit, hnm, he1, h0, h1, h2] using hr⟩
  | n1_Cons_Cons_Cons_other =>
    rename_i epa enm ld1 ld2 ld3 ec0 ec1 mul01 pa2 empc2 mulOk hne hr hh _
    obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hm16 hlen hav epa
    obtain ⟨rfl, e1⟩ := aff_is_neg_main_refines hcc hoa enm
    have hnm : affIsNegMain (priorAff affsRev nc lk.multNode) countCol = 1 :=
      (bit_eq_one_iff (affIsNegMain_le_one _ _)).mp e1.symm
    obtain ⟨a0, r1, he1, rfl, -, hr1⟩ := natL_cons hargs ld1
    obtain ⟨a1, r2, rfl, rfl, -, hr2⟩ := natL_cons hr1 ld2
    obtain ⟨a2, r3, rfl, rfl, -, -⟩ := natL_cons hr2 ld3
    have ha0 : a0 < 2 ^ 16 := hargs16 a0 (by simp [he1, NatList.toL])
    have ha1 : a1 < 2 ^ 16 := hargs16 a1 (by simp [he1, NatList.toL])
    have ha2 : a2 < 2 ^ 16 := hargs16 a2 (by simp [he1, NatList.toL])
    rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl] at ec0
    obtain ⟨rfl, rfl⟩ := node_is_const_eq_refines hnc ha0 hlen hav ec0
    obtain ⟨rfl, rfl⟩ := node_is_const_eq_refines hnc ha1 hlen hav ec1
    obtain rfl := byte_mul_natV mul01
    obtain ⟨rfl, -, hoa2⟩ := prior_aff_refines hnc ha2 hlen hav pa2
    obtain ⟨rfl, rfl⟩ := aff_is_main_plus_const_refines hbc hoa2 empc2
    obtain rfl := byte_mul_natV mulOk
    have hnot : ¬ (nodeIsConstEq affsRev nc a0 2 == 1 && nodeIsConstEq affsRev nc a1 w == 1 &&
        affIsMainPlusConst (priorAff affsRev nc a2) baseCol addrOff == 1) = true := by
      intro hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      apply hne; rw [hc.1.1, hc.1.2, hc.2]; rfl
    exact ⟨hh, by rw [hr]; simp [romPullHit, hnm, he1, hnot, natV]⟩

theorem has_lookup_rom_pull_refines (lks : SysLookupList) : ∀ {affsRev : OptAffList}
    {nc countCol w baseCol addrOff payloadCol : Nat}
    {av lv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    nc < 2 ^ 16 → (optAffsL affsRev).length = nc → Canon countCol → Canon w → Canon baseCol →
    (∀ lk ∈ lookupsL lks, payloadCol + lk.args.toL.length < p) →
    RepOptAffList h affsRev av → RepSysLookups h lks lv →
    (∀ lk ∈ lookupsL lks, lk.multNode < 2 ^ 16 ∧ ∀ a ∈ lk.args.toL, a < 2 ^ 16) →
    ObsFn W "StarkVerifier::has_lookup_rom_pull"
      [av, natV nc, lv, natV countCol, natV w, natV baseCol, natV addrOff, natV payloadCol] h r h' cs →
    h' = h ∧ r = natV (hasLookupRomPull affsRev nc lks countCol w baseCol addrOff payloadCol) := by
  induction lks with
  | nil =>
    intro affsRev nc countCol w baseCol addrOff payloadCol av lv r h h' cs _ _ _ _ _ _ _ hl _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::has_lookup_rom_pull».obs ob with
    | Nil => rename_i _ hr hh _; exact ⟨hh, by rw [hr]; rfl⟩
    | Cons_n1 => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hl ld; cases he
    | Cons_other => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hl ld; cases he
  | cons lk0 rest0 ih =>
    intro affsRev nc countCol w baseCol addrOff payloadCol av lv r h h' cs
      hnc hlen hcc hw hbc hpl hav hl hdag ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::has_lookup_rom_pull».obs ob with
    | Nil => rename_i ld _ _ _; cases lkL_nil hl ld
    | Cons_n1 =>
      rename_i ld seg hr hh _
      obtain ⟨lk1, rest1, he, hlk, -⟩ := lkL_cons hl ld; cases he
      have hd0 := hdag lk0 (by simp [lookupsL])
      have hp0 := hpl lk0 (by simp [lookupsL])
      obtain ⟨rfl, e1⟩ := has_lookup_rom_pull_seg_refines hnc hlen hcc hw hbc hp0 hav hlk
        hd0.1 hd0.2 rfl seg
      have hh1 : romPullHit affsRev nc lk0 countCol w baseCol addrOff payloadCol = 1 :=
        (bit_eq_one_iff (romPullHit_le_one _ _ _ _ _ _ _ _)).mp e1.symm
      have hmir : hasLookupRomPull affsRev nc (.cons lk0 rest0) countCol w baseCol addrOff payloadCol = 1 := by
        change (if romPullHit affsRev nc lk0 countCol w baseCol addrOff payloadCol == 1 then 1
          else hasLookupRomPull affsRev nc rest0 countCol w baseCol addrOff payloadCol) = 1
        simp [hh1]
      exact ⟨hh, by rw [hr, hmir]; rfl⟩
    | Cons_other =>
      rename_i ld seg hne rec _
      obtain ⟨lk1, rest1, he, hlk, hrest⟩ := lkL_cons hl ld; cases he
      have hd0 := hdag lk0 (by simp [lookupsL])
      have hp0 := hpl lk0 (by simp [lookupsL])
      have hdR : ∀ lk ∈ lookupsL rest0, lk.multNode < 2 ^ 16 ∧ ∀ a ∈ lk.args.toL, a < 2 ^ 16 :=
        fun lk hm => hdag lk (by simp [lookupsL, hm])
      have hpR : ∀ lk ∈ lookupsL rest0, payloadCol + lk.args.toL.length < p :=
        fun lk hm => hpl lk (by simp [lookupsL, hm])
      obtain ⟨rfl, rfl⟩ := has_lookup_rom_pull_seg_refines hnc hlen hcc hw hbc hp0 hav hlk
        hd0.1 hd0.2 rfl seg
      have hh0 : romPullHit affsRev nc lk0 countCol w baseCol addrOff payloadCol ≠ 1 :=
        (bit_ne_one_iff (romPullHit_le_one _ _ _ _ _ _ _ _)).mp hne
      obtain ⟨hh, hr⟩ := ih hnc hlen hcc hw hbc hpR hav hrest hdR rec
      have hmir : hasLookupRomPull affsRev nc (.cons lk0 rest0) countCol w baseCol addrOff payloadCol =
          hasLookupRomPull affsRev nc rest0 countCol w baseCol addrOff payloadCol := by
        change (if romPullHit affsRev nc lk0 countCol w baseCol addrOff payloadCol == 1 then 1
          else hasLookupRomPull affsRev nc rest0 countCol w baseCol addrOff payloadCol) = _
        simp [hh0]
      rw [hmir]; exact ⟨hh, hr⟩

private def memsegMOk (affsRev : OptAffList) (nc : Nat) (lk : SysLookup)
    (isPull activeCol : Nat) : Nat :=
  if isPull == 0 then affIsMainPlusConst (priorAff affsRev nc lk.multNode) activeCol 0
  else affIsNegMain (priorAff affsRev nc lk.multNode) activeCol

private theorem memsegMOk_le_one (affsRev : OptAffList) (nc : Nat) (lk : SysLookup)
    (isPull activeCol : Nat) : memsegMOk affsRev nc lk isPull activeCol ≤ 1 := by
  unfold memsegMOk; split
  · exact affIsMainPlusConst_le_one _ _ _
  · exact affIsNegMain_le_one _ _

private def memsegHit (affsRev : OptAffList) (nc : Nat) (lk : SysLookup)
    (isPull activeCol w addrCol stride lanes : Nat) : Nat :=
  if memsegMOk affsRev nc lk isPull activeCol == 1 then
    match lk.args with
    | .cons a0 (.cons a1 (.cons a2 .nil)) =>
      let a2Ok :=
        if isPull == 0 then affIsMainPlusConst (priorAff affsRev nc a2) addrCol 0
        else if lanes == 1 then affIsMainPlusConst (priorAff affsRev nc a2) addrCol 1
        else affIsBasePlusActives (priorAff affsRev nc a2) stride lanes
      if nodeIsConstEq affsRev nc a0 16 == 1 &&
         nodeIsConstEq affsRev nc a1 w == 1 && a2Ok == 1 then 1 else 0
    | _ => 0
  else 0

private theorem memsegHit_le_one (affsRev : OptAffList) (nc : Nat) (lk : SysLookup)
    (isPull activeCol w addrCol stride lanes : Nat) :
    memsegHit affsRev nc lk isPull activeCol w addrCol stride lanes ≤ 1 := by
  unfold memsegHit
  split
  · split
    · dsimp only; split_ifs <;> omega
    · omega
  · omega

theorem hasLookupMemseg_le_one (affsRev : OptAffList) (nc : Nat) (lks : SysLookupList)
    (isPull activeCol w addrCol stride lanes : Nat) :
    hasLookupMemseg affsRev nc lks isPull activeCol w addrCol stride lanes ≤ 1 := by
  induction lks with
  | nil => simp [hasLookupMemseg]
  | cons lk rest ih =>
    change (if memsegHit affsRev nc lk isPull activeCol w addrCol stride lanes == 1 then 1
      else hasLookupMemseg affsRev nc rest isPull activeCol w addrCol stride lanes) ≤ 1
    split <;> [omega; exact ih]

private theorem has_lookup_memseg_seg1_refines {affsRev : OptAffList} {nc : Nat}
    {lk : SysLookup} {isPull activeCol w addrCol stride lanes : Nat}
    {av lkv restv x_lks r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hnc : nc < 2 ^ 16) (hlen : (optAffsL affsRev).length = nc)
    (hip : Canon isPull) (hac : Canon activeCol)
    (hav : RepOptAffList h affsRev av) (hlk : RepSysLookup h lk lkv) (hm16 : lk.multNode < 2 ^ 16)
    {e0 e1 : SourceValue F}
    (hmk : lkv = .construct "SystemDeserialize::SysLookup" "Mk" [e0, e1])
    (seg : MultiStarkSource.Aggregate.Obs.«StarkVerifier::has_lookup_memseg».Seg_tdxwtwxh
      e0 e1 lkv restv av (natV nc) x_lks (natV isPull) (natV activeCol) (natV w) (natV addrCol)
      (natV stride) (natV lanes) h r h' cs) :
    h' = h ∧ r = natV (memsegMOk affsRev nc lk isPull activeCol) := by
  obtain ⟨argsv, hlkv, -, -⟩ := hlk
  rw [hlkv] at hmk
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
  obtain ⟨rfl, rfl⟩ := hmk
  cases seg with
  | n0 =>
    rename_i h0 epa empc _
    have hip0 : isPull = 0 := (natV_eq_field_iff hip (canon_of_lt (by omega))).mp h0
    obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hm16 hlen hav epa
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at empc
    obtain ⟨rfl, rfl⟩ := aff_is_main_plus_const_refines hac hoa empc
    exact ⟨rfl, by simp [memsegMOk, hip0]⟩
  | other =>
    rename_i hne epa enm _
    have hipne : isPull ≠ 0 := fun e => hne (by rw [e]; rfl)
    obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hm16 hlen hav epa
    obtain ⟨rfl, rfl⟩ := aff_is_neg_main_refines hac hoa enm
    exact ⟨rfl, by simp [memsegMOk, hipne]⟩

private theorem has_lookup_memseg_seg2_refines {affsRev : OptAffList} {nc : Nat}
    {lk : SysLookup} {isPull activeCol w addrCol stride lanes : Nat}
    {av lkv restv x_lks r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hnc : nc < 2 ^ 16) (hlen : (optAffsL affsRev).length = nc)
    (hip : Canon isPull) (haddr : Canon addrCol) (hlanes : Canon lanes)
    (hstr : isPull ≠ 0 → lanes ≠ 1 → 2 + lanes * stride < p)
    (hav : RepOptAffList h affsRev av) (hlk : RepSysLookup h lk lkv)
    (hargs16 : ∀ a ∈ lk.args.toL, a < 2 ^ 16)
    {e0 e1 : SourceValue F}
    (hmk : lkv = .construct "SystemDeserialize::SysLookup" "Mk" [e0, e1])
    (seg : MultiStarkSource.Aggregate.Obs.«StarkVerifier::has_lookup_memseg».Seg_yvonlggb
      (natV (memsegMOk affsRev nc lk isPull activeCol))
      e0 e1 lkv restv av (natV nc) x_lks (natV isPull) (natV activeCol) (natV w) (natV addrCol)
      (natV stride) (natV lanes) h r h' cs) :
    h' = h ∧ r = natV (memsegHit affsRev nc lk isPull activeCol w addrCol stride lanes) := by
  obtain ⟨argsv, hlkv, -, hargs⟩ := hlk
  rw [hlkv] at hmk
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
  obtain ⟨rfl, rfl⟩ := hmk
  cases seg with
  | other =>
    rename_i hne hr hh _
    have hm0 : memsegMOk affsRev nc lk isPull activeCol ≠ 1 :=
      (bit_ne_one_iff (memsegMOk_le_one _ _ _ _ _)).mp hne
    exact ⟨hh, by rw [hr]; simp [memsegHit, hm0, natV]⟩
  | n1_other =>
    rename_i _ ld hne hr hh _
    have hnil := natL_not_cons hargs ld hne
    exact ⟨hh, by rw [hr]; simp [memsegHit, hnil, natV]⟩
  | n1_Cons_other =>
    rename_i _ ld1 ld2 hne hr hh _
    obtain ⟨a0, r1, he1, -, -, hr1⟩ := natL_cons hargs ld1
    have hnil := natL_not_cons hr1 ld2 hne
    exact ⟨hh, by rw [hr]; simp [memsegHit, he1, hnil, natV]⟩
  | n1_Cons_Cons_other =>
    rename_i _ ld1 ld2 ld3 hne hr hh _
    obtain ⟨a0, r1, he1, -, -, hr1⟩ := natL_cons hargs ld1
    obtain ⟨a1, r2, rfl, -, -, hr2⟩ := natL_cons hr1 ld2
    have hnil := natL_not_cons hr2 ld3 hne
    exact ⟨hh, by rw [hr]; simp [memsegHit, he1, hnil, natV]⟩
  | n1_Cons_Cons_Cons_other =>
    rename_i _ ld1 ld2 ld3 ld4 hne hr hh _
    obtain ⟨a0, r1, he1, -, -, hr1⟩ := natL_cons hargs ld1
    obtain ⟨a1, r2, rfl, -, -, hr2⟩ := natL_cons hr1 ld2
    obtain ⟨a2, r3, rfl, -, -, hr3⟩ := natL_cons hr2 ld3
    obtain ⟨a3, r4, rfl⟩ := natL_ne_nil hr3 ld4 hne
    exact ⟨hh, by rw [hr]; simp [memsegHit, he1, natV]⟩
  | n1_Cons_Cons_Cons_Nil_n0 =>
    rename_i hm1 ld1 ld2 ld3 ld4 hip0 pa2 ea2 ec0 ec1 mul01 hh mulFin _
    have hmOk : memsegMOk affsRev nc lk isPull activeCol = 1 :=
      (bit_eq_one_iff (memsegMOk_le_one _ _ _ _ _)).mp hm1
    have hipEq : isPull = 0 := (natV_eq_field_iff hip (canon_of_lt (by omega))).mp hip0
    obtain ⟨a0, r1, he1, rfl, -, hr1⟩ := natL_cons hargs ld1
    obtain ⟨a1, r2, rfl, rfl, -, hr2⟩ := natL_cons hr1 ld2
    obtain ⟨a2, r3, rfl, rfl, -, hr3⟩ := natL_cons hr2 ld3
    obtain rfl := natL_nil hr3 ld4
    have ha0 : a0 < 2 ^ 16 := hargs16 a0 (by simp [he1, NatList.toL])
    have ha1 : a1 < 2 ^ 16 := hargs16 a1 (by simp [he1, NatList.toL])
    have ha2 : a2 < 2 ^ 16 := hargs16 a2 (by simp [he1, NatList.toL])
    obtain ⟨rfl, -, hoa2⟩ := prior_aff_refines hnc ha2 hlen hav pa2
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at ea2
    obtain ⟨rfl, rfl⟩ := aff_is_main_plus_const_refines haddr hoa2 ea2
    rw [show (Value.field 16 : SourceValue F) = natV 16 by rfl] at ec0
    obtain ⟨rfl, rfl⟩ := node_is_const_eq_refines hnc ha0 hlen hav ec0
    obtain ⟨rfl, rfl⟩ := node_is_const_eq_refines hnc ha1 hlen hav ec1
    obtain rfl := byte_mul_natV mul01
    obtain rfl := byte_mul_natV mulFin
    refine ⟨hh, ?_⟩
    apply congrArg natV
    have h0 := nodeIsConstEq_le_one affsRev nc a0 16
    have h1 := nodeIsConstEq_le_one affsRev nc a1 w
    have h2 := affIsMainPlusConst_le_one (priorAff affsRev nc a2) addrCol 0
    rw [hipEq] at hmOk
    unfold memsegHit; dsimp only
    rw [he1, hipEq]; simp only [hmOk, beq_self_eq_true, ↓reduceIte]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h0 with h0 | h0 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h1 | h1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h2 | h2 <;> simp [h0, h1, h2]
  | n1_Cons_Cons_Cons_Nil_other_n1 =>
    rename_i hm1 ld1 ld2 ld3 ld4 hipne hln1 pa2 ea2 ec0 ec1 mul01 hh mulFin _
    have hmOk : memsegMOk affsRev nc lk isPull activeCol = 1 :=
      (bit_eq_one_iff (memsegMOk_le_one _ _ _ _ _)).mp hm1
    have hipNe : isPull ≠ 0 := fun e => hipne (by rw [e]; rfl)
    have hlnEq : lanes = 1 := (natV_eq_field_iff hlanes (canon_of_lt (by omega))).mp hln1
    obtain ⟨a0, r1, he1, rfl, -, hr1⟩ := natL_cons hargs ld1
    obtain ⟨a1, r2, rfl, rfl, -, hr2⟩ := natL_cons hr1 ld2
    obtain ⟨a2, r3, rfl, rfl, -, hr3⟩ := natL_cons hr2 ld3
    obtain rfl := natL_nil hr3 ld4
    have ha0 : a0 < 2 ^ 16 := hargs16 a0 (by simp [he1, NatList.toL])
    have ha1 : a1 < 2 ^ 16 := hargs16 a1 (by simp [he1, NatList.toL])
    have ha2 : a2 < 2 ^ 16 := hargs16 a2 (by simp [he1, NatList.toL])
    obtain ⟨rfl, -, hoa2⟩ := prior_aff_refines hnc ha2 hlen hav pa2
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at ea2
    obtain ⟨rfl, rfl⟩ := aff_is_main_plus_const_refines haddr hoa2 ea2
    rw [show (Value.field 16 : SourceValue F) = natV 16 by rfl] at ec0
    obtain ⟨rfl, rfl⟩ := node_is_const_eq_refines hnc ha0 hlen hav ec0
    obtain ⟨rfl, rfl⟩ := node_is_const_eq_refines hnc ha1 hlen hav ec1
    obtain rfl := byte_mul_natV mul01
    obtain rfl := byte_mul_natV mulFin
    refine ⟨hh, ?_⟩
    apply congrArg natV
    have h0 := nodeIsConstEq_le_one affsRev nc a0 16
    have h1 := nodeIsConstEq_le_one affsRev nc a1 w
    have h2 := affIsMainPlusConst_le_one (priorAff affsRev nc a2) addrCol 1
    simp only [memsegHit, hmOk, he1, hipNe, hlnEq, beq_iff_eq, beq_self_eq_true, ↓reduceIte]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h0 with h0 | h0 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h1 | h1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h2 | h2 <;> simp [h0, h1, h2]
  | n1_Cons_Cons_Cons_Nil_other_other =>
    rename_i hm1 ld1 ld2 ld3 ld4 hipne hlnne pa2 ea2 ec0 ec1 mul01 hh mulFin _
    have hmOk : memsegMOk affsRev nc lk isPull activeCol = 1 :=
      (bit_eq_one_iff (memsegMOk_le_one _ _ _ _ _)).mp hm1
    have hipNe : isPull ≠ 0 := fun e => hipne (by rw [e]; rfl)
    have hlnNe : lanes ≠ 1 := fun e => hlnne (by rw [e]; rfl)
    obtain ⟨a0, r1, he1, rfl, -, hr1⟩ := natL_cons hargs ld1
    obtain ⟨a1, r2, rfl, rfl, -, hr2⟩ := natL_cons hr1 ld2
    obtain ⟨a2, r3, rfl, rfl, -, hr3⟩ := natL_cons hr2 ld3
    obtain rfl := natL_nil hr3 ld4
    have ha0 : a0 < 2 ^ 16 := hargs16 a0 (by simp [he1, NatList.toL])
    have ha1 : a1 < 2 ^ 16 := hargs16 a1 (by simp [he1, NatList.toL])
    have ha2 : a2 < 2 ^ 16 := hargs16 a2 (by simp [he1, NatList.toL])
    obtain ⟨rfl, -, hoa2⟩ := prior_aff_refines hnc ha2 hlen hav pa2
    obtain ⟨rfl, rfl⟩ := aff_is_base_plus_actives_refines hlanes (hstr hipNe hlnNe) hoa2 ea2
    rw [show (Value.field 16 : SourceValue F) = natV 16 by rfl] at ec0
    obtain ⟨rfl, rfl⟩ := node_is_const_eq_refines hnc ha0 hlen hav ec0
    obtain ⟨rfl, rfl⟩ := node_is_const_eq_refines hnc ha1 hlen hav ec1
    obtain rfl := byte_mul_natV mul01
    obtain rfl := byte_mul_natV mulFin
    refine ⟨hh, ?_⟩
    apply congrArg natV
    have h0 := nodeIsConstEq_le_one affsRev nc a0 16
    have h1 := nodeIsConstEq_le_one affsRev nc a1 w
    have h2 := affIsBasePlusActives_le_one (priorAff affsRev nc a2) stride lanes
    simp only [memsegHit, hmOk, he1, hipNe, hlnNe, beq_iff_eq, beq_self_eq_true, ↓reduceIte]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h0 with h0 | h0 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h1 | h1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h2 | h2 <;> simp [h0, h1, h2]

theorem has_lookup_memseg_refines (lks : SysLookupList) : ∀ {affsRev : OptAffList}
    {nc isPull activeCol w addrCol stride lanes : Nat}
    {av lv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    nc < 2 ^ 16 → (optAffsL affsRev).length = nc →
    Canon isPull → Canon activeCol → Canon addrCol → Canon lanes →
    (isPull ≠ 0 → lanes ≠ 1 → 2 + lanes * stride < p) →
    RepOptAffList h affsRev av → RepSysLookups h lks lv →
    (∀ lk ∈ lookupsL lks, lk.multNode < 2 ^ 16 ∧ ∀ a ∈ lk.args.toL, a < 2 ^ 16) →
    ObsFn W "StarkVerifier::has_lookup_memseg"
      [av, natV nc, lv, natV isPull, natV activeCol, natV w, natV addrCol, natV stride, natV lanes]
      h r h' cs →
    h' = h ∧ r = natV (hasLookupMemseg affsRev nc lks isPull activeCol w addrCol stride lanes) := by
  induction lks with
  | nil =>
    intro affsRev nc isPull activeCol w addrCol stride lanes av lv r h h' cs _ _ _ _ _ _ _ _ hl _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::has_lookup_memseg».obs ob with
    | Nil => rename_i _ hr hh _; exact ⟨hh, by rw [hr]; rfl⟩
    | Cons_n1 => rename_i ld _ _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hl ld; cases he
    | Cons_other => rename_i ld _ _ _ _ _; obtain ⟨_, _, he, -⟩ := lkL_cons hl ld; cases he
  | cons lk0 rest0 ih =>
    intro affsRev nc isPull activeCol w addrCol stride lanes av lv r h h' cs
      hnc hlen hip hac haddr hlanes hstr hav hl hdag ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::has_lookup_memseg».obs ob with
    | Nil => rename_i ld _ _ _; cases lkL_nil hl ld
    | Cons_n1 =>
      rename_i ld seg1 seg2 hr hh _
      obtain ⟨lk1, rest1, he, hlk, -⟩ := lkL_cons hl ld; cases he
      have hd0 := hdag lk0 (by simp [lookupsL])
      obtain ⟨rfl, rfl⟩ := has_lookup_memseg_seg1_refines hnc hlen hip hac hav hlk hd0.1 rfl seg1
      obtain ⟨rfl, e1⟩ := has_lookup_memseg_seg2_refines hnc hlen hip haddr hlanes hstr hav hlk
        hd0.2 rfl seg2
      have hh1 : memsegHit affsRev nc lk0 isPull activeCol w addrCol stride lanes = 1 :=
        (bit_eq_one_iff (memsegHit_le_one _ _ _ _ _ _ _ _ _)).mp e1.symm
      refine ⟨hh, ?_⟩
      rw [hr]
      have hmir : hasLookupMemseg affsRev nc (.cons lk0 rest0) isPull activeCol w addrCol stride lanes = 1 := by
        change (if memsegHit affsRev nc lk0 isPull activeCol w addrCol stride lanes == 1 then 1
          else hasLookupMemseg affsRev nc rest0 isPull activeCol w addrCol stride lanes) = 1
        simp [hh1]
      rw [hmir]; rfl
    | Cons_other =>
      rename_i ld seg1 seg2 hne rec _
      obtain ⟨lk1, rest1, he, hlk, hrest⟩ := lkL_cons hl ld; cases he
      have hd0 := hdag lk0 (by simp [lookupsL])
      have hdR : ∀ lk ∈ lookupsL rest0, lk.multNode < 2 ^ 16 ∧ ∀ a ∈ lk.args.toL, a < 2 ^ 16 :=
        fun lk hm => hdag lk (by simp [lookupsL, hm])
      obtain ⟨rfl, rfl⟩ := has_lookup_memseg_seg1_refines hnc hlen hip hac hav hlk hd0.1 rfl seg1
      obtain ⟨rfl, rfl⟩ := has_lookup_memseg_seg2_refines hnc hlen hip haddr hlanes hstr hav hlk
        hd0.2 rfl seg2
      have hh0 : memsegHit affsRev nc lk0 isPull activeCol w addrCol stride lanes ≠ 1 :=
        (bit_ne_one_iff (memsegHit_le_one _ _ _ _ _ _ _ _ _)).mp hne
      obtain ⟨hh, hr⟩ := ih hnc hlen hip hac haddr hlanes hstr hav hrest hdR rec
      have hmir : hasLookupMemseg affsRev nc (.cons lk0 rest0) isPull activeCol w addrCol stride lanes =
          hasLookupMemseg affsRev nc rest0 isPull activeCol w addrCol stride lanes := by
        change (if memsegHit affsRev nc lk0 isPull activeCol w addrCol stride lanes == 1 then 1
          else hasLookupMemseg affsRev nc rest0 isPull activeCol w addrCol stride lanes) = _
        simp [hh0]
      rw [hmir]; exact ⟨hh, hr⟩

theorem checkVecRomLookups_le_one (affsRev : OptAffList) (nc : Nat) (lks : SysLookupList)
    (w stride : Nat) : ∀ (l rem : Nat), checkVecRomLookups affsRev nc lks w stride l rem ≤ 1
  | _, 0 => by simp [checkVecRomLookups]
  | l, rem + 1 => by
    simp only [checkVecRomLookups]
    split
    · exact checkVecRomLookups_le_one affsRev nc lks w stride (l + 1) rem
    · omega

theorem check_vec_rom_lookups_refines : ∀ (rem : Nat) {affsRev : OptAffList}
    {nc w stride l lanes : Nat} {lks : SysLookupList} {av lv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    l + rem = lanes → nc < 2 ^ 16 → (optAffsL affsRev).length = nc →
    Canon w → Canon lanes → 3 + lanes * stride + 2 ^ 16 < p →
    RepOptAffList h affsRev av → RepSysLookups h lks lv →
    (∀ lk ∈ lookupsL lks, lk.args.toL.length < 2 ^ 16) →
    (∀ lk ∈ lookupsL lks, lk.multNode < 2 ^ 16 ∧ ∀ a ∈ lk.args.toL, a < 2 ^ 16) →
    ObsFn W "StarkVerifier::check_vec_rom_lookups"
      [av, natV nc, lv, natV w, natV stride, natV l, natV lanes] h r h' cs →
    h' = h ∧ r = natV (checkVecRomLookups affsRev nc lks w stride l rem)
  | 0, affsRev, nc, w, stride, l, lanes, lks, av, lv, r, h, h', cs, hsum, _, _, _, hlanes, _, _, _, _, _, ob => by
    have hll : l = lanes := by omega
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::check_vec_rom_lookups».obs ob with
    | n1 =>
      rename_i hsub ez hr hh _
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, -⟩ := fields_is_zero_natV ez
      exact ⟨hh, by rw [hr]; rfl⟩
    | other_n1 =>
      rename_i hsub ez hne _ _ _ _ _ _ _ _ _
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
      rw [glIsZero_sub_eq_glEq, (glEq_canon_iff (by rw [hll]; exact hlanes) hlanes).mpr hll] at hne
      exact (hne rfl).elim
    | other_other =>
      rename_i hsub ez hne _ _ _ _ _ _ _ _ _ _
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
      rw [glIsZero_sub_eq_glEq, (glEq_canon_iff (by rw [hll]; exact hlanes) hlanes).mpr hll] at hne
      exact (hne rfl).elim
  | rem + 1, affsRev, nc, w, stride, l, lanes, lks, av, lv, r, h, h', cs,
      hsum, hnc, hlen, hw, hlanes, hbound, hav, hl, harglen, hdag, ob => by
    have hlC : Canon l := by unfold Canon at hlanes ⊢; omega
    have hneL : l ≠ lanes := by omega
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::check_vec_rom_lookups».obs ob with
    | n1 =>
      rename_i hsub ez _ _ _
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, heq⟩ := fields_is_zero_natV ez
      rw [glIsZero_sub_eq_glEq] at heq
      have := (glEq_canon_iff hlC hlanes).mp ((bit_eq_one_iff (glEq_le_one l lanes)).mp heq.symm)
      omega
    | other_n1 =>
      rename_i hsub ez _ hm1 ha1 hm2 ha2 ha3 erp haL rec _
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, -⟩ := fields_is_zero_natV ez
      obtain rfl := byte_mul_natV hm1
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at ha1
      obtain rfl := byte_add_natV ha1
      obtain rfl := byte_mul_natV hm2
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at ha2
      obtain rfl := byte_add_natV ha2
      rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl] at ha3
      obtain rfl := byte_add_natV ha3
      have hls : l * stride ≤ lanes * stride := Nat.mul_le_mul_right stride (by omega)
      have hcC : Canon (1 + l * stride) := by unfold Canon; omega
      have hpl : ∀ lk ∈ lookupsL lks, 1 + l * stride + 2 + lk.args.toL.length < p := by
        intro lk hmem; have := harglen lk hmem; omega
      rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at erp
      obtain ⟨rfl, e1⟩ := has_lookup_rom_pull_refines lks hnc hlen hcC hw (canon_of_lt (by omega))
        hpl hav hl hdag erp
      have hp1 : hasLookupRomPull affsRev nc lks (1 + l * stride) w 0 l (1 + l * stride + 2) = 1 :=
        (bit_eq_one_iff (hasLookupRomPull_le_one _ _ _ _ _ _ _ _)).mp e1.symm
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at haL
      obtain rfl := byte_add_natV haL
      obtain ⟨hh, hr⟩ := check_vec_rom_lookups_refines rem (by omega) hnc hlen hw hlanes hbound
        hav hl harglen hdag rec
      exact ⟨hh, by simpa [checkVecRomLookups, hp1] using hr⟩
    | other_other =>
      rename_i hsub ez _ hm1 ha1 hm2 ha2 ha3 erp hne hr hh _
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, -⟩ := fields_is_zero_natV ez
      obtain rfl := byte_mul_natV hm1
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at ha1
      obtain rfl := byte_add_natV ha1
      obtain rfl := byte_mul_natV hm2
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at ha2
      obtain rfl := byte_add_natV ha2
      rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl] at ha3
      obtain rfl := byte_add_natV ha3
      have hls : l * stride ≤ lanes * stride := Nat.mul_le_mul_right stride (by omega)
      have hcC : Canon (1 + l * stride) := by unfold Canon; omega
      have hpl : ∀ lk ∈ lookupsL lks, 1 + l * stride + 2 + lk.args.toL.length < p := by
        intro lk hmem; have := harglen lk hmem; omega
      rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at erp
      obtain ⟨rfl, rfl⟩ := has_lookup_rom_pull_refines lks hnc hlen hcC hw (canon_of_lt (by omega))
        hpl hav hl hdag erp
      have hp0 : hasLookupRomPull affsRev nc lks (1 + l * stride) w 0 l (1 + l * stride + 2) ≠ 1 :=
        (bit_ne_one_iff (hasLookupRomPull_le_one _ _ _ _ _ _ _ _)).mp hne
      exact ⟨hh, by rw [hr]; simp [checkVecRomLookups, hp0, natV]⟩

/-! ## Zero-polynomial ROM-equation matchers -/

theorem affIsVarUpToSign_le_one (oa : OptAff) (col : Nat) : affIsVarUpToSign oa col ≤ 1 := by
  unfold affIsVarUpToSign; split
  · split <;> omega
  · omega

theorem aff_is_var_up_to_sign_refines {oa : OptAff} {col : Nat} {oav r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hcol : Canon col) (hoa : RepOptAff h oa oav)
    (ob : ObsFn W "StarkVerifier::aff_is_var_up_to_sign" [oav, natV col] h r h' cs) :
    h' = h ∧ r = natV (affIsVarUpToSign oa col) := by
  cases oa with
  | none =>
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_is_var_up_to_sign».obs ob with
    | other => rename_i _ hr hh _; exact ⟨hh, by rw [hr]; rfl⟩
    | Some_Cons_Nil => rename_i heq _ _ _ _ _ _ _ _ _ _ _ _ _; exact (ctor_ne (by decide) (hoa.symm.trans heq)).elim
    | Some_Cons_other => rename_i heq _ _ _ _ _ _; exact (ctor_ne (by decide) (hoa.symm.trans heq)).elim
    | Some_other => rename_i heq _ _ _ _ _; exact (ctor_ne (by decide) (hoa.symm.trans heq)).elim
  | some c ts =>
    obtain ⟨tv, hv, hc, hts, -⟩ := hoa
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_is_var_up_to_sign».obs ob with
    | other => rename_i hne _ _ _; exact (hne [natV c, tv] rfl hv).elim
    | Some_other =>
      rename_i heq ld hne hr hh _
      rw [hv] at heq; simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain rfl := affTermL_not_cons hts ld hne
      exact ⟨hh, by rw [hr]; rfl⟩
    | Some_Cons_other =>
      rename_i heq ld1 ld2 hne hr hh _
      rw [hv] at heq; simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨t0, r1, rfl, -, hr1⟩ := affTermL_cons hts ld1
      obtain ⟨_, _, rfl⟩ := affTermL_not_nil hr1 ld2 (fun e => hne [] rfl e)
      exact ⟨hh, by rw [hr]; rfl⟩
    | Some_Cons_Nil =>
      rename_i heq ld1 ld2 ezC subK ezK mul1 subV ezV1 addV ezV2 add12 mulFin _
      rw [hv] at heq; simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨t0, r1, rfl, ⟨ht0v, ht0c, -⟩, hr1⟩ := affTermL_cons hts ld1
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      obtain rfl := affTermL_nil hr1 ld2
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezC
      rw [natV_glSub] at subK; cases subK
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezK
      rw [glIsZero_sub_eq_glEq] at mul1
      obtain rfl := byte_mul_natV mul1
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subV; cases subV
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezV1
      rw [glIsZero_sub_eq_glEq] at add12
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at addV; cases addV
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezV2
      obtain rfl := byte_add_natV add12
      obtain rfl := byte_mul_natV mulFin
      refine ⟨rfl, ?_⟩
      apply congrArg natV
      unfold affIsVarUpToSign
      rw [glEq_eq_ite (canon_of_lt16 ht0c) hcol]
      have h1 := glIsZero_le_one c
      have h3 := glEq_le_one t0.coeff 1
      have h4 := glIsZero_le_one (glAdd t0.coeff 1)
      have hdisj := glEq_one_and_glAdd_one_zero_false t0.coeff
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h1 | h1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with h3 | h3 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with h4 | h4 <;>
        cases h2 : (t0.col == col) <;> simp_all

theorem affIsOneMinusVarUpToSign_le_one (oa : OptAff) (col : Nat) :
    affIsOneMinusVarUpToSign oa col ≤ 1 := by
  unfold affIsOneMinusVarUpToSign; split
  · split <;> omega
  · omega

theorem aff_is_one_minus_var_up_to_sign_refines {oa : OptAff} {col : Nat} {oav r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hcol : Canon col) (hoa : RepOptAff h oa oav)
    (ob : ObsFn W "StarkVerifier::aff_is_one_minus_var_up_to_sign" [oav, natV col] h r h' cs) :
    h' = h ∧ r = natV (affIsOneMinusVarUpToSign oa col) := by
  cases oa with
  | none =>
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_is_one_minus_var_up_to_sign».obs ob with
    | other => rename_i _ hr hh _; exact ⟨hh, by rw [hr]; rfl⟩
    | Some_Cons_Nil => rename_i heq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact (ctor_ne (by decide) (hoa.symm.trans heq)).elim
    | Some_Cons_other => rename_i heq _ _ _ _ _ _; exact (ctor_ne (by decide) (hoa.symm.trans heq)).elim
    | Some_other => rename_i heq _ _ _ _ _; exact (ctor_ne (by decide) (hoa.symm.trans heq)).elim
  | some c ts =>
    obtain ⟨tv, hv, hc, hts, -⟩ := hoa
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_is_one_minus_var_up_to_sign».obs ob with
    | other => rename_i hne _ _ _; exact (hne [natV c, tv] rfl hv).elim
    | Some_other =>
      rename_i heq ld hne hr hh _
      rw [hv] at heq; simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain rfl := affTermL_not_cons hts ld hne
      exact ⟨hh, by rw [hr]; rfl⟩
    | Some_Cons_other =>
      rename_i heq ld1 ld2 hne hr hh _
      rw [hv] at heq; simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨t0, r1, rfl, -, hr1⟩ := affTermL_cons hts ld1
      obtain ⟨_, _, rfl⟩ := affTermL_not_nil hr1 ld2 (fun e => hne [] rfl e)
      exact ⟨hh, by rw [hr]; rfl⟩
    | Some_Cons_Nil =>
      rename_i heq ld1 ld2 subK ezK subC ezC1 addV ezV1 mul1 addC ezC2 subV ezV2 mul2 add12 mulFin _
      rw [hv] at heq; simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨t0, r1, rfl, ⟨ht0v, ht0c, -⟩, hr1⟩ := affTermL_cons hts ld1
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      obtain rfl := affTermL_nil hr1 ld2
      rw [natV_glSub] at subK; cases subK
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezK
      rw [glIsZero_sub_eq_glEq] at mulFin
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subC; cases subC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezC1
      rw [glIsZero_sub_eq_glEq] at mul1
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at addV; cases addV
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezV1
      obtain rfl := byte_mul_natV mul1
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at addC; cases addC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezC2
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subV; cases subV
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezV2
      rw [glIsZero_sub_eq_glEq] at mul2
      obtain rfl := byte_mul_natV mul2
      obtain rfl := byte_add_natV add12
      obtain rfl := byte_mul_natV mulFin
      refine ⟨rfl, ?_⟩
      apply congrArg natV
      unfold affIsOneMinusVarUpToSign
      rw [glEq_eq_ite (canon_of_lt16 ht0c) hcol]
      have h1 := glEq_le_one c 1
      have h2 := glIsZero_le_one (glAdd t0.coeff 1)
      have h3 := glIsZero_le_one (glAdd c 1)
      have h4 := glEq_le_one t0.coeff 1
      have hdisjC := glEq_one_and_glAdd_one_zero_false c
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h1 | h1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h2 | h2 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with h3 | h3 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with h4 | h4 <;>
        cases hcolB : (t0.col == col) <;> simp_all

theorem nodeIsMainNextCol_le_one (nodes : SysNodeList) (id expCol : Nat) :
    nodeIsMainNextCol nodes id expCol ≤ 1 := by
  unfold nodeIsMainNextCol; split
  · split <;> omega
  · omega

theorem node_is_main_next_col_refines {nodes : SysNodeList} {id expCol : Nat}
    {nv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hid : Canon id) (hexp : Canon expCol) (hns : RepSysNodes h nodes nv)
    (ob : ObsFn W "StarkVerifier::node_is_main_next_col" [nv, natV id, natV expCol] h r h' cs) :
    h' = h ∧ r = natV (nodeIsMainNextCol nodes id expCol) := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::node_is_main_next_col».obs ob with
  | Var =>
    rename_i elkp subS ezS subO ezO mul1 subC ezC mul2 _
    obtain ⟨rfl, -, hnd, -⟩ := lookupSysNode_obs hid hns elkp
    unfold nodeIsMainNextCol
    revert hnd
    cases sysNodeLookup nodes id with
    | var src off col =>
      rintro ⟨hv, hs, ho, hc⟩
      simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subS; cases subS
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezS
      rw [glIsZero_sub_eq_glEq] at mul1
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subO; cases subO
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezO
      rw [glIsZero_sub_eq_glEq] at mul1
      obtain rfl := byte_mul_natV mul1
      rw [natV_glSub] at subC; cases subC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezC
      rw [glIsZero_sub_eq_glEq] at mul2
      obtain rfl := byte_mul_natV mul2
      refine ⟨rfl, ?_⟩
      apply congrArg natV
      rw [glEq_eq_ite hs (canon_of_lt (by omega)), glEq_eq_ite ho (canon_of_lt (by omega)),
        glEq_eq_ite hc hexp]
      cases h1 : (src == 1) <;> cases h2 : (off == 1) <;> cases h3 : (col == expCol) <;> simp [h1, h2, h3]
    | _ =>
      intro hnd; exfalso
      first | (obtain ⟨hv, -⟩ := hnd; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hnd
  | other =>
    rename_i elkp hne hr hh _
    obtain ⟨rfl, -, hnd, -⟩ := lookupSysNode_obs hid hns elkp
    refine ⟨hh, ?_⟩
    rw [hr]; unfold nodeIsMainNextCol
    cases he : sysNodeLookup nodes id with
    | var src off col =>
      rw [he] at hnd; obtain ⟨hv, -⟩ := hnd
      exact (hne [natV src, natV off, natV col] rfl hv).elim
    | _ => rfl

private theorem unwrapNeg_seg_refines {nodes : SysNodeList} {id : Nat} {nv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hid : id < 2 ^ 16) (hns : RepSysNodes h nodes nv)
    (hdag : ∀ nd ∈ sysNodesL nodes, NodeDagOk nd)
    (hobs : (∃ inner, ObsFn W «Lists::lookup<SystemDeserialize::SysNode>» [nv, natV id] h
        (.construct "SystemDeserialize::SysNode" "Neg" [inner]) h' cs ∧ r = inner) ∨
      (∃ v, ObsFn W «Lists::lookup<SystemDeserialize::SysNode>» [nv, natV id] h v h' cs ∧
        (∀ vs : List (SourceValue F), vs.length = 1 → v ≠ .construct "SystemDeserialize::SysNode" "Neg" vs) ∧
        r = natV id)) :
    let id2 := match sysNodeLookup nodes id with | .neg inner => inner | _ => id
    h' = h ∧ r = natV id2 ∧ id2 < 2 ^ 16 := by
  rcases hobs with ⟨inner, elkp, rfl⟩ | ⟨v, elkp, hne, rfl⟩
  · obtain ⟨rfl, -, hnd, hmem⟩ := lookupSysNode_obs (canon_of_lt16 hid) hns elkp
    have hdk := hdag _ hmem
    revert hnd hdk
    cases sysNodeLookup nodes id with
    | neg a =>
      rintro ⟨hv, -⟩ ha
      simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
      exact ⟨rfl, hv, ha⟩
    | _ =>
      intro hnd _; exfalso
      first | (obtain ⟨hv, -⟩ := hnd; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hnd
  · obtain ⟨rfl, -, hnd, -⟩ := lookupSysNode_obs (canon_of_lt16 hid) hns elkp
    dsimp only
    cases he : sysNodeLookup nodes id with
    | neg a =>
      rw [he] at hnd; obtain ⟨hv, -⟩ := hnd
      exact (hne [natV a] rfl hv).elim
    | _ => exact ⟨rfl, rfl, hid⟩

private def addrStepC1 (nodes : SysNodeList) (affsRev : OptAffList) (nc a b addrCol step : Nat) : Nat :=
  match sysNodeLookup nodes a with
  | .sub x y =>
    if nodeIsMainNextCol nodes x addrCol == 1 &&
       affIsMainPlusConst (priorAff affsRev nc y) addrCol 0 == 1 &&
       nodeIsConstEq affsRev nc b step == 1 then 1 else 0
  | _ => 0

private theorem addrStepC1_le_one (nodes : SysNodeList) (affsRev : OptAffList)
    (nc a b addrCol step : Nat) : addrStepC1 nodes affsRev nc a b addrCol step ≤ 1 := by
  unfold addrStepC1; split
  · split <;> omega
  · omega

theorem nodeIsAddrStep_le_one (nodes : SysNodeList) (affsRev : OptAffList)
    (nc id addrCol step : Nat) : nodeIsAddrStep nodes affsRev nc id addrCol step ≤ 1 := by
  unfold nodeIsAddrStep; dsimp only; split
  · split_ifs <;> omega
  · omega

theorem node_is_addr_step_refines {nodes : SysNodeList} {affsRev : OptAffList}
    {nc id addrCol step : Nat} {nv av r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hnc : nc < 2 ^ 16) (hid : id < 2 ^ 16) (haddr : Canon addrCol)
    (hlen : (optAffsL affsRev).length = nc) (hns : RepSysNodes h nodes nv)
    (hdag : ∀ nd ∈ sysNodesL nodes, NodeDagOk nd) (hav : RepOptAffList h affsRev av)
    (ob : ObsFn W "StarkVerifier::node_is_addr_step"
      [nv, av, natV nc, natV id, natV addrCol, natV step] h r h' cs) :
    h' = h ∧ r = natV (nodeIsAddrStep nodes affsRev nc id addrCol step) := by
  have hseg1 : ∀ {v m c},
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::node_is_addr_step».Seg_crqwcxwp
        nv av (natV nc) (natV id) (natV addrCol) (natV step) h v m c →
      let id2 := match sysNodeLookup nodes id with | .neg inner => inner | _ => id
      m = h ∧ v = natV id2 ∧ id2 < 2 ^ 16 := by
    intro v m c s
    cases s with
    | Neg => rename_i elkp hr hh _; exact unwrapNeg_seg_refines hid hns hdag (Or.inl ⟨_, hh ▸ elkp, hr⟩)
    | other => rename_i elkp hne hr hh _; exact unwrapNeg_seg_refines hid hns hdag (Or.inr ⟨_, hh ▸ elkp, hne, hr⟩)
  have hseg2 : ∀ {a b id2 : Nat} {v m c}, a < 2 ^ 16 → b < 2 ^ 16 →
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::node_is_addr_step».Seg_lvqllapq
        (natV a) (natV b) (natV id2) nv av (natV nc) (natV id) (natV addrCol) (natV step) h v m c →
      m = h ∧ v = natV (addrStepC1 nodes affsRev nc a b addrCol step) := by
    intro a b id2 v m c ha hb s
    cases s with
    | other =>
      rename_i elkp hne hr hh _
      obtain ⟨rfl, -, hnd, -⟩ := lookupSysNode_obs (canon_of_lt16 ha) hns elkp
      refine ⟨hh, ?_⟩; rw [hr]; unfold addrStepC1
      cases he : sysNodeLookup nodes a with
      | sub x y => rw [he] at hnd; obtain ⟨hv, -⟩ := hnd; exact (hne [natV x, natV y] rfl hv).elim
      | _ => rfl
    | Sub =>
      rename_i elkp emnc epa empc mul1 ece mul2 _
      obtain ⟨rfl, -, hnd, hmem⟩ := lookupSysNode_obs (canon_of_lt16 ha) hns elkp
      have hdk := hdag _ hmem
      unfold addrStepC1
      revert hnd hdk
      cases sysNodeLookup nodes a with
      | sub x y =>
        rintro ⟨hv, hxC, hyC⟩ ⟨hx16, hy16⟩
        simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
        obtain ⟨rfl, rfl⟩ := hv
        obtain ⟨rfl, rfl⟩ := node_is_main_next_col_refines hxC haddr hns emnc
        obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hy16 hlen hav epa
        rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at empc
        obtain ⟨rfl, rfl⟩ := aff_is_main_plus_const_refines haddr hoa empc
        obtain rfl := byte_mul_natV mul1
        obtain ⟨rfl, rfl⟩ := node_is_const_eq_refines hnc hb hlen hav ece
        obtain rfl := byte_mul_natV mul2
        refine ⟨rfl, ?_⟩; apply congrArg natV
        have h1 := nodeIsMainNextCol_le_one nodes x addrCol
        have h2 := affIsMainPlusConst_le_one (priorAff affsRev nc y) addrCol 0
        have h3 := nodeIsConstEq_le_one affsRev nc b step
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h1 | h1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h2 | h2 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with h3 | h3 <;> simp [h1, h2, h3]
      | _ =>
        intro hnd _; exfalso
        first | (obtain ⟨hv, -⟩ := hnd; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hnd
  set id2 := match sysNodeLookup nodes id with | .neg inner => inner | _ => id
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::node_is_addr_step».obs ob with
  | other =>
    rename_i s1 elkp hne hr hh _
    obtain ⟨rfl, rfl, hid2⟩ := hseg1 s1
    obtain ⟨rfl, -, hnd, -⟩ := lookupSysNode_obs (canon_of_lt16 hid2) hns elkp
    refine ⟨hh, ?_⟩; rw [hr]; unfold nodeIsAddrStep; dsimp only
    change natV 0 = natV (match sysNodeLookup nodes id2 with | .sub _ _ => _ | _ => 0)
    cases he : sysNodeLookup nodes id2 with
    | sub a b => rw [he] at hnd; obtain ⟨hv, -⟩ := hnd; exact (hne [natV a, natV b] rfl hv).elim
    | _ => rfl
  | Sub_n1 =>
    rename_i s1 elkp s2 hr hh _
    obtain ⟨rfl, rfl, hid2⟩ := hseg1 s1
    obtain ⟨rfl, -, hnd, hmem⟩ := lookupSysNode_obs (canon_of_lt16 hid2) hns elkp
    have hdk := hdag _ hmem
    unfold nodeIsAddrStep; dsimp only
    change _ ∧ r = natV (match sysNodeLookup nodes id2 with | .sub a b => _ | _ => 0)
    revert hnd hdk
    cases sysNodeLookup nodes id2 with
    | sub a b =>
      rintro ⟨hv, -, -⟩ ⟨ha16, hb16⟩
      simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
      obtain ⟨rfl, rfl⟩ := hv
      obtain ⟨rfl, e1⟩ := hseg2 ha16 hb16 s2
      have hc1 : addrStepC1 nodes affsRev nc a b addrCol step = 1 :=
        (bit_eq_one_iff (addrStepC1_le_one _ _ _ _ _ _ _)).mp e1.symm
      refine ⟨hh, ?_⟩; rw [hr]
      change natV 1 = natV (if addrStepC1 nodes affsRev nc a b addrCol step == 1 then 1 else _)
      simp [hc1]
    | _ =>
      intro hnd _; exfalso
      first | (obtain ⟨hv, -⟩ := hnd; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hnd
  | Sub_other_n1 =>
    rename_i s1 elkp s2 hne emnc epa empc hmul hr hh _
    obtain ⟨rfl, rfl, hid2⟩ := hseg1 s1
    obtain ⟨rfl, -, hnd, hmem⟩ := lookupSysNode_obs (canon_of_lt16 hid2) hns elkp
    have hdk := hdag _ hmem
    unfold nodeIsAddrStep; dsimp only
    change _ ∧ r = natV (match sysNodeLookup nodes id2 with | .sub a b => _ | _ => 0)
    revert hnd hdk
    cases sysNodeLookup nodes id2 with
    | sub a b =>
      rintro ⟨hv, haC, -⟩ ⟨ha16, hb16⟩
      simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
      obtain ⟨rfl, rfl⟩ := hv
      obtain ⟨rfl, rfl⟩ := hseg2 ha16 hb16 s2
      have hc1 : addrStepC1 nodes affsRev nc a b addrCol step ≠ 1 :=
        (bit_ne_one_iff (addrStepC1_le_one _ _ _ _ _ _ _)).mp hne
      obtain ⟨rfl, rfl⟩ := node_is_main_next_col_refines haC haddr hns emnc
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hb16 hlen hav epa
      obtain ⟨rfl, rfl⟩ := aff_is_main_plus_const_refines haddr hoa empc
      have hm := byte_mul_natV hmul
      have hm1 : nodeIsMainNextCol nodes a addrCol *
          affIsMainPlusConst (priorAff affsRev nc b) addrCol step = 1 :=
        (bit_eq_one_iff (bit_mul_le_one (nodeIsMainNextCol_le_one _ _ _)
          (affIsMainPlusConst_le_one _ _ _))).mp hm.symm
      obtain ⟨h1, h2⟩ := bit_mul_eq_one (nodeIsMainNextCol_le_one _ _ _) hm1
      refine ⟨hh, ?_⟩; rw [hr]
      change natV 1 = natV (if addrStepC1 nodes affsRev nc a b addrCol step == 1 then 1 else _)
      simp [hc1, h1, h2]
    | _ =>
      intro hnd _; exfalso
      first | (obtain ⟨hv, -⟩ := hnd; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hnd
  | Sub_other_other =>
    rename_i s1 elkp s2 hne1 emnc1 epa1 empc1 hmul1 hne2 epa2 empc2 emnc2 hmul2 _
    obtain ⟨rfl, rfl, hid2⟩ := hseg1 s1
    obtain ⟨rfl, -, hnd, hmem⟩ := lookupSysNode_obs (canon_of_lt16 hid2) hns elkp
    have hdk := hdag _ hmem
    unfold nodeIsAddrStep; dsimp only
    change _ ∧ r = natV (match sysNodeLookup nodes id2 with | .sub a b => _ | _ => 0)
    revert hnd hdk
    cases sysNodeLookup nodes id2 with
    | sub a b =>
      rintro ⟨hv, haC, hbC⟩ ⟨ha16, hb16⟩
      simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
      obtain ⟨rfl, rfl⟩ := hv
      obtain ⟨rfl, rfl⟩ := hseg2 ha16 hb16 s2
      have hc1 : addrStepC1 nodes affsRev nc a b addrCol step ≠ 1 :=
        (bit_ne_one_iff (addrStepC1_le_one _ _ _ _ _ _ _)).mp hne1
      obtain ⟨rfl, rfl⟩ := node_is_main_next_col_refines haC haddr hns emnc1
      obtain ⟨rfl, -, hoaB⟩ := prior_aff_refines hnc hb16 hlen hav epa1
      obtain ⟨rfl, rfl⟩ := aff_is_main_plus_const_refines haddr hoaB empc1
      obtain rfl := byte_mul_natV hmul1
      have hc2 : (nodeIsMainNextCol nodes a addrCol == 1 &&
          affIsMainPlusConst (priorAff affsRev nc b) addrCol step == 1) = false := by
        cases hc : (nodeIsMainNextCol nodes a addrCol == 1 &&
          affIsMainPlusConst (priorAff affsRev nc b) addrCol step == 1)
        · rfl
        · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          apply hne2; rw [hc.1, hc.2]; rfl
      obtain ⟨rfl, -, hoaA⟩ := prior_aff_refines hnc ha16 hlen hav epa2
      obtain ⟨rfl, rfl⟩ := aff_is_main_plus_const_refines haddr hoaA empc2
      obtain ⟨rfl, rfl⟩ := node_is_main_next_col_refines hbC haddr hns emnc2
      obtain rfl := byte_mul_natV hmul2
      refine ⟨rfl, ?_⟩
      apply congrArg natV
      change _ = if addrStepC1 nodes affsRev nc a b addrCol step == 1 then 1
        else if nodeIsMainNextCol nodes a addrCol == 1 &&
          affIsMainPlusConst (priorAff affsRev nc b) addrCol step == 1 then 1
        else if affIsMainPlusConst (priorAff affsRev nc a) addrCol step == 1 &&
          nodeIsMainNextCol nodes b addrCol == 1 then 1 else 0
      simp only [hc1, hc2, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
      have h3 := affIsMainPlusConst_le_one (priorAff affsRev nc a) addrCol step
      have h4 := nodeIsMainNextCol_le_one nodes b addrCol
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with h3 | h3 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with h4 | h4 <;> simp [h3, h4]
    | _ =>
      intro hnd _; exfalso
      first | (obtain ⟨hv, -⟩ := hnd; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hnd

private def transNextHalf (nodes : SysNodeList) (a b actCol : Nat) : Nat :=
  match sysNodeLookup nodes a with
  | .isTransition =>
    match sysNodeLookup nodes b with
    | .var src off col => if src == 1 && off == 1 && col == actCol then 1 else 0
    | .neg inner => nodeIsMainNextCol nodes inner actCol
    | _ => 0
  | _ => 0

private theorem transNextHalf_le_one (nodes : SysNodeList) (a b actCol : Nat) :
    transNextHalf nodes a b actCol ≤ 1 := by
  unfold transNextHalf; split
  · split
    · split <;> omega
    · exact nodeIsMainNextCol_le_one _ _ _
    · omega
  · omega

theorem nodeIsTransAndNext_le_one (nodes : SysNodeList) (id actCol : Nat) :
    nodeIsTransAndNext nodes id actCol ≤ 1 := by
  unfold nodeIsTransAndNext; dsimp only; split
  · rename_i a b _
    change (if transNextHalf nodes a b actCol == 1 then 1 else transNextHalf nodes b a actCol) ≤ 1
    split
    · omega
    · exact transNextHalf_le_one _ _ _ _
  · omega

theorem node_is_trans_and_next_refines {nodes : SysNodeList} {id actCol : Nat}
    {nv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hid : id < 2 ^ 16) (hact : Canon actCol) (hns : RepSysNodes h nodes nv)
    (hdag : ∀ nd ∈ sysNodesL nodes, NodeDagOk nd)
    (ob : ObsFn W "StarkVerifier::node_is_trans_and_next" [nv, natV id, natV actCol] h r h' cs) :
    h' = h ∧ r = natV (nodeIsTransAndNext nodes id actCol) := by
  have hseg1 : ∀ {v m c},
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::node_is_trans_and_next».Seg_crqwcxwp
        nv (natV id) (natV actCol) h v m c →
      let id2 := match sysNodeLookup nodes id with | .neg inner => inner | _ => id
      m = h ∧ v = natV id2 ∧ id2 < 2 ^ 16 := by
    intro v m c s
    cases s with
    | Neg => rename_i elkp hr hh _; exact unwrapNeg_seg_refines hid hns hdag (Or.inl ⟨_, hh ▸ elkp, hr⟩)
    | other => rename_i elkp hne hr hh _; exact unwrapNeg_seg_refines hid hns hdag (Or.inr ⟨_, hh ▸ elkp, hne, hr⟩)
  have hseg2 : ∀ {a b id2 : Nat} {v m c}, a < 2 ^ 16 → b < 2 ^ 16 →
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::node_is_trans_and_next».Seg_kgwydpik
        (natV a) (natV b) (natV id2) nv (natV id) (natV actCol) h v m c →
      m = h ∧ v = natV (transNextHalf nodes a b actCol) := by
    intro a b id2 v m c ha hb s
    cases s with
    | other =>
      rename_i elkp hne hr hh _
      obtain ⟨rfl, -, hnd, -⟩ := lookupSysNode_obs (canon_of_lt16 ha) hns elkp
      refine ⟨hh, ?_⟩; rw [hr]; unfold transNextHalf
      cases he : sysNodeLookup nodes a with
      | isTransition => rw [he] at hnd; exact (hne [] rfl hnd).elim
      | _ => rfl
    | IsTransition_other =>
      rename_i elkpA elkpB hneV hneN hr hh _
      obtain ⟨rfl, -, hndA, -⟩ := lookupSysNode_obs (canon_of_lt16 ha) hns elkpA
      obtain ⟨rfl, -, hndB, -⟩ := lookupSysNode_obs (canon_of_lt16 hb) hns elkpB
      refine ⟨hh, ?_⟩; rw [hr]; unfold transNextHalf
      cases heA : sysNodeLookup nodes a with
      | isTransition =>
        cases heB : sysNodeLookup nodes b with
        | var s o c => rw [heB] at hndB; obtain ⟨hv, -⟩ := hndB; exact (hneV [natV s, natV o, natV c] rfl hv).elim
        | neg inner => rw [heB] at hndB; obtain ⟨hv, -⟩ := hndB; exact (hneN [natV inner] rfl hv).elim
        | _ => rfl
      | _ => rfl
    | IsTransition_Neg =>
      rename_i elkpA elkpB emnc _
      obtain ⟨rfl, -, hndA, -⟩ := lookupSysNode_obs (canon_of_lt16 ha) hns elkpA
      obtain ⟨rfl, -, hndB, -⟩ := lookupSysNode_obs (canon_of_lt16 hb) hns elkpB
      unfold transNextHalf
      revert hndA hndB
      cases sysNodeLookup nodes a with
      | isTransition =>
        intro _
        cases sysNodeLookup nodes b with
        | neg inner =>
          rintro ⟨hv, hiC⟩
          simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
          subst hv
          exact node_is_main_next_col_refines hiC hact hns emnc
        | _ =>
          intro hndB; exfalso
          first | (obtain ⟨hv, -⟩ := hndB; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hndB
      | _ =>
        intro hndA _; exfalso
        first | (obtain ⟨hv, -⟩ := hndA; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hndA
    | IsTransition_Var =>
      rename_i elkpA elkpB subS ezS subO ezO mul1 subC ezC mul2 _
      obtain ⟨rfl, -, hndA, -⟩ := lookupSysNode_obs (canon_of_lt16 ha) hns elkpA
      obtain ⟨rfl, -, hndB, -⟩ := lookupSysNode_obs (canon_of_lt16 hb) hns elkpB
      unfold transNextHalf
      revert hndA hndB
      cases sysNodeLookup nodes a with
      | isTransition =>
        intro _
        cases sysNodeLookup nodes b with
        | var src off col =>
          rintro ⟨hv, hs, ho, hc⟩
          simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
          obtain ⟨rfl, rfl, rfl⟩ := hv
          rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subS; cases subS
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezS; rw [glIsZero_sub_eq_glEq] at mul1
          rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subO; cases subO
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezO; rw [glIsZero_sub_eq_glEq] at mul1
          obtain rfl := byte_mul_natV mul1
          rw [natV_glSub] at subC; cases subC
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezC; rw [glIsZero_sub_eq_glEq] at mul2
          obtain rfl := byte_mul_natV mul2
          refine ⟨rfl, ?_⟩; apply congrArg natV
          rw [glEq_eq_ite hs (canon_of_lt (by omega)), glEq_eq_ite ho (canon_of_lt (by omega)),
            glEq_eq_ite hc hact]
          cases h1 : (src == 1) <;> cases h2 : (off == 1) <;> cases h3 : (col == actCol) <;> simp [h1, h2, h3]
        | _ =>
          intro hndB; exfalso
          first | (obtain ⟨hv, -⟩ := hndB; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hndB
      | _ =>
        intro hndA _; exfalso
        first | (obtain ⟨hv, -⟩ := hndA; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hndA
  set id2 := match sysNodeLookup nodes id with | .neg inner => inner | _ => id
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::node_is_trans_and_next».obs ob with
  | other =>
    rename_i s1 elkp hne hr hh _
    obtain ⟨rfl, rfl, hid2⟩ := hseg1 s1
    obtain ⟨rfl, -, hnd, -⟩ := lookupSysNode_obs (canon_of_lt16 hid2) hns elkp
    refine ⟨hh, ?_⟩; rw [hr]; unfold nodeIsTransAndNext; dsimp only
    change natV 0 = natV (match sysNodeLookup nodes id2 with | .mul _ _ => _ | _ => 0)
    cases he : sysNodeLookup nodes id2 with
    | mul a b => rw [he] at hnd; obtain ⟨hv, -⟩ := hnd; exact (hne [natV a, natV b] rfl hv).elim
    | _ => rfl
  | Mul_n1 =>
    rename_i s1 elkp s2 hr hh _
    obtain ⟨rfl, rfl, hid2⟩ := hseg1 s1
    obtain ⟨rfl, -, hnd, hmem⟩ := lookupSysNode_obs (canon_of_lt16 hid2) hns elkp
    have hdk := hdag _ hmem
    unfold nodeIsTransAndNext; dsimp only
    change _ ∧ r = natV (match sysNodeLookup nodes id2 with | .mul a b => _ | _ => 0)
    revert hnd hdk
    cases sysNodeLookup nodes id2 with
    | mul a b =>
      rintro ⟨hv, -, -⟩ ⟨ha16, hb16⟩
      simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
      obtain ⟨rfl, rfl⟩ := hv
      obtain ⟨rfl, e1⟩ := hseg2 ha16 hb16 s2
      have hm1 : transNextHalf nodes a b actCol = 1 :=
        (bit_eq_one_iff (transNextHalf_le_one _ _ _ _)).mp e1.symm
      refine ⟨hh, ?_⟩; rw [hr]
      change natV 1 = natV (if transNextHalf nodes a b actCol == 1 then 1 else transNextHalf nodes b a actCol)
      simp [hm1]
    | _ =>
      intro hnd _; exfalso
      first | (obtain ⟨hv, -⟩ := hnd; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hnd
  | Mul_other_other =>
    rename_i s1 elkp s2 hne elkpB hneT hr hh _
    obtain ⟨rfl, rfl, hid2⟩ := hseg1 s1
    obtain ⟨rfl, -, hnd, hmem⟩ := lookupSysNode_obs (canon_of_lt16 hid2) hns elkp
    have hdk := hdag _ hmem
    unfold nodeIsTransAndNext; dsimp only
    change _ ∧ r = natV (match sysNodeLookup nodes id2 with | .mul a b => _ | _ => 0)
    revert hnd hdk
    cases sysNodeLookup nodes id2 with
    | mul a b =>
      rintro ⟨hv, -, -⟩ ⟨ha16, hb16⟩
      simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
      obtain ⟨rfl, rfl⟩ := hv
      obtain ⟨rfl, rfl⟩ := hseg2 ha16 hb16 s2
      have hm0 : transNextHalf nodes a b actCol ≠ 1 :=
        (bit_ne_one_iff (transNextHalf_le_one _ _ _ _)).mp hne
      obtain ⟨rfl, -, hndB, -⟩ := lookupSysNode_obs (canon_of_lt16 hb16) hns elkpB
      refine ⟨hh, ?_⟩; rw [hr]
      have hif : (if transNextHalf nodes a b actCol == 1 then 1 else transNextHalf nodes b a actCol) =
          transNextHalf nodes b a actCol := by simp [hm0]
      change natV 0 = natV (if transNextHalf nodes a b actCol == 1 then 1 else transNextHalf nodes b a actCol)
      rw [hif]; unfold transNextHalf
      cases heB : sysNodeLookup nodes b with
      | isTransition => rw [heB] at hndB; exact (hneT [] rfl hndB).elim
      | _ => rfl
    | _ =>
      intro hnd _; exfalso
      first | (obtain ⟨hv, -⟩ := hnd; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hnd
  | Mul_other_IsTransition_other =>
    rename_i s1 elkp s2 hne elkpB elkpA hneV hneN hr hh _
    obtain ⟨rfl, rfl, hid2⟩ := hseg1 s1
    obtain ⟨rfl, -, hnd, hmem⟩ := lookupSysNode_obs (canon_of_lt16 hid2) hns elkp
    have hdk := hdag _ hmem
    unfold nodeIsTransAndNext; dsimp only
    change _ ∧ r = natV (match sysNodeLookup nodes id2 with | .mul a b => _ | _ => 0)
    revert hnd hdk
    cases sysNodeLookup nodes id2 with
    | mul a b =>
      rintro ⟨hv, -, -⟩ ⟨ha16, hb16⟩
      simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
      obtain ⟨rfl, rfl⟩ := hv
      obtain ⟨rfl, rfl⟩ := hseg2 ha16 hb16 s2
      have hm0 : transNextHalf nodes a b actCol ≠ 1 :=
        (bit_ne_one_iff (transNextHalf_le_one _ _ _ _)).mp hne
      obtain ⟨rfl, -, hndB, -⟩ := lookupSysNode_obs (canon_of_lt16 hb16) hns elkpB
      obtain ⟨rfl, -, hndA, -⟩ := lookupSysNode_obs (canon_of_lt16 ha16) hns elkpA
      refine ⟨hh, ?_⟩; rw [hr]
      have hif : (if transNextHalf nodes a b actCol == 1 then 1 else transNextHalf nodes b a actCol) =
          transNextHalf nodes b a actCol := by simp [hm0]
      change natV 0 = natV (if transNextHalf nodes a b actCol == 1 then 1 else transNextHalf nodes b a actCol)
      rw [hif]; unfold transNextHalf
      cases heB : sysNodeLookup nodes b with
      | isTransition =>
        cases heA : sysNodeLookup nodes a with
        | var s o c => rw [heA] at hndA; obtain ⟨hv, -⟩ := hndA; exact (hneV [natV s, natV o, natV c] rfl hv).elim
        | neg inner => rw [heA] at hndA; obtain ⟨hv, -⟩ := hndA; exact (hneN [natV inner] rfl hv).elim
        | _ => rfl
      | _ => rfl
    | _ =>
      intro hnd _; exfalso
      first | (obtain ⟨hv, -⟩ := hnd; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hnd
  | Mul_other_IsTransition_Neg =>
    rename_i s1 elkp s2 hne elkpB elkpA emnc _
    obtain ⟨rfl, rfl, hid2⟩ := hseg1 s1
    obtain ⟨rfl, -, hnd, hmem⟩ := lookupSysNode_obs (canon_of_lt16 hid2) hns elkp
    have hdk := hdag _ hmem
    unfold nodeIsTransAndNext; dsimp only
    change _ ∧ r = natV (match sysNodeLookup nodes id2 with | .mul a b => _ | _ => 0)
    revert hnd hdk
    cases sysNodeLookup nodes id2 with
    | mul a b =>
      rintro ⟨hv, -, -⟩ ⟨ha16, hb16⟩
      simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
      obtain ⟨rfl, rfl⟩ := hv
      obtain ⟨rfl, rfl⟩ := hseg2 ha16 hb16 s2
      have hm0 : transNextHalf nodes a b actCol ≠ 1 :=
        (bit_ne_one_iff (transNextHalf_le_one _ _ _ _)).mp hne
      obtain ⟨rfl, -, hndB, -⟩ := lookupSysNode_obs (canon_of_lt16 hb16) hns elkpB
      obtain ⟨rfl, -, hndA, -⟩ := lookupSysNode_obs (canon_of_lt16 ha16) hns elkpA
      have hif : (if transNextHalf nodes a b actCol == 1 then 1 else transNextHalf nodes b a actCol) =
          transNextHalf nodes b a actCol := by simp [hm0]
      change _ ∧ r = natV (if transNextHalf nodes a b actCol == 1 then 1 else transNextHalf nodes b a actCol)
      rw [hif]; unfold transNextHalf
      revert hndB hndA
      cases sysNodeLookup nodes b with
      | isTransition =>
        intro _
        cases sysNodeLookup nodes a with
        | neg inner =>
          rintro ⟨hv, hiC⟩
          simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
          subst hv
          exact node_is_main_next_col_refines hiC hact hns emnc
        | _ =>
          intro hndA; exfalso
          first | (obtain ⟨hv, -⟩ := hndA; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hndA
      | _ =>
        intro hndB _; exfalso
        first | (obtain ⟨hv, -⟩ := hndB; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hndB
    | _ =>
      intro hnd _; exfalso
      first | (obtain ⟨hv, -⟩ := hnd; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hnd
  | Mul_other_IsTransition_Var =>
    rename_i s1 elkp s2 hne elkpB elkpA subS ezS subO ezO mul1 subC ezC mul2 _
    obtain ⟨rfl, rfl, hid2⟩ := hseg1 s1
    obtain ⟨rfl, -, hnd, hmem⟩ := lookupSysNode_obs (canon_of_lt16 hid2) hns elkp
    have hdk := hdag _ hmem
    unfold nodeIsTransAndNext; dsimp only
    change _ ∧ r = natV (match sysNodeLookup nodes id2 with | .mul a b => _ | _ => 0)
    revert hnd hdk
    cases sysNodeLookup nodes id2 with
    | mul a b =>
      rintro ⟨hv, -, -⟩ ⟨ha16, hb16⟩
      simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
      obtain ⟨rfl, rfl⟩ := hv
      obtain ⟨rfl, rfl⟩ := hseg2 ha16 hb16 s2
      have hm0 : transNextHalf nodes a b actCol ≠ 1 :=
        (bit_ne_one_iff (transNextHalf_le_one _ _ _ _)).mp hne
      obtain ⟨rfl, -, hndB, -⟩ := lookupSysNode_obs (canon_of_lt16 hb16) hns elkpB
      obtain ⟨rfl, -, hndA, -⟩ := lookupSysNode_obs (canon_of_lt16 ha16) hns elkpA
      have hif : (if transNextHalf nodes a b actCol == 1 then 1 else transNextHalf nodes b a actCol) =
          transNextHalf nodes b a actCol := by simp [hm0]
      change _ ∧ r = natV (if transNextHalf nodes a b actCol == 1 then 1 else transNextHalf nodes b a actCol)
      rw [hif]; unfold transNextHalf
      revert hndB hndA
      cases sysNodeLookup nodes b with
      | isTransition =>
        intro _
        cases sysNodeLookup nodes a with
        | var src off col =>
          rintro ⟨hv, hs, ho, hc⟩
          simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
          obtain ⟨rfl, rfl, rfl⟩ := hv
          rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subS; cases subS
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezS; rw [glIsZero_sub_eq_glEq] at mul1
          rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subO; cases subO
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezO; rw [glIsZero_sub_eq_glEq] at mul1
          obtain rfl := byte_mul_natV mul1
          rw [natV_glSub] at subC; cases subC
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezC; rw [glIsZero_sub_eq_glEq] at mul2
          obtain rfl := byte_mul_natV mul2
          refine ⟨rfl, ?_⟩; apply congrArg natV
          rw [glEq_eq_ite hs (canon_of_lt (by omega)), glEq_eq_ite ho (canon_of_lt (by omega)),
            glEq_eq_ite hc hact]
          cases h1 : (src == 1) <;> cases h2 : (off == 1) <;> cases h3 : (col == actCol) <;> simp [h1, h2, h3]
        | _ =>
          intro hndA; exfalso
          first | (obtain ⟨hv, -⟩ := hndA; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hndA
      | _ =>
        intro hndB _; exfalso
        first | (obtain ⟨hv, -⟩ := hndB; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hndB
    | _ =>
      intro hnd _; exfalso
      first | (obtain ⟨hv, -⟩ := hnd; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hnd

private def zeroRomEqHit (nodes : SysNodeList) (affsRev : OptAffList) (nc z kind c1 c2 k : Nat) : Nat :=
  let z2 := match sysNodeLookup nodes z with | .neg inner => inner | _ => z
  match sysNodeLookup nodes z2 with
  | .mul a b =>
    if kind == 0 then
      let oa := priorAff affsRev nc a
      let ob := priorAff affsRev nc b
      if (affIsVarUpToSign oa c1 == 1 && affIsOneMinusVarUpToSign ob c2 == 1) ||
         (affIsVarUpToSign ob c1 == 1 && affIsOneMinusVarUpToSign oa c2 == 1) then 1 else 0
    else if kind == 1 then
      if (nodeIsTransAndNext nodes a c1 == 1 && affIsOneMinusVarUpToSign (priorAff affsRev nc b) c2 == 1) ||
         (nodeIsTransAndNext nodes b c1 == 1 && affIsOneMinusVarUpToSign (priorAff affsRev nc a) c2 == 1) then 1 else 0
    else
      if (nodeIsTransAndNext nodes a c1 == 1 && nodeIsAddrStep nodes affsRev nc b c2 k == 1) ||
         (nodeIsTransAndNext nodes b c1 == 1 && nodeIsAddrStep nodes affsRev nc a c2 k == 1) then 1 else 0
  | _ => 0

private theorem zeroRomEqHit_le_one (nodes : SysNodeList) (affsRev : OptAffList)
    (nc z kind c1 c2 k : Nat) : zeroRomEqHit nodes affsRev nc z kind c1 c2 k ≤ 1 := by
  unfold zeroRomEqHit; dsimp only; split
  · split
    · split <;> omega
    · split
      · split <;> omega
      · split <;> omega
  · omega

theorem hasZeroRomEq_le_one (nodes : SysNodeList) (affsRev : OptAffList) (nc : Nat)
    (zeros : NatList) (kind c1 c2 k : Nat) :
    hasZeroRomEq nodes affsRev nc zeros kind c1 c2 k ≤ 1 := by
  induction zeros with
  | nil => simp [hasZeroRomEq]
  | cons z rest ih =>
    change (if zeroRomEqHit nodes affsRev nc z kind c1 c2 k == 1 then 1
      else hasZeroRomEq nodes affsRev nc rest kind c1 c2 k) ≤ 1
    split <;> [omega; exact ih]

theorem has_zero_rom_eq_refines (zeros : NatList) : ∀ {nodes : SysNodeList}
    {affsRev : OptAffList} {nc kind c1 c2 k : Nat} {nv av zv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    nc < 2 ^ 16 → (optAffsL affsRev).length = nc →
    Canon kind → Canon c1 → Canon c2 →
    RepSysNodes h nodes nv → (∀ nd ∈ sysNodesL nodes, NodeDagOk nd) →
    RepOptAffList h affsRev av → RepNatList h zeros zv → (∀ z ∈ zeros.toL, z < 2 ^ 16) →
    ObsFn W "StarkVerifier::has_zero_rom_eq"
      [nv, av, natV nc, zv, natV kind, natV c1, natV c2, natV k] h r h' cs →
    h' = h ∧ r = natV (hasZeroRomEq nodes affsRev nc zeros kind c1 c2 k) := by
  induction zeros with
  | nil =>
    intro nodes affsRev nc kind c1 c2 k nv av zv r h h' cs _ _ _ _ _ _ _ _ hzs _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::has_zero_rom_eq».obs ob with
    | Nil => rename_i _ hr hh _; exact ⟨hh, by rw [hr]; rfl⟩
    | Cons_n1 => rename_i ld _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hzs ld; cases he
    | Cons_other => rename_i ld _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hzs ld; cases he
  | cons z0 rest0 ih =>
    intro nodes affsRev nc kind c1 c2 k nv av zv r h h' cs
      hnc hlen hkind hc1 hc2 hns hdag hav hzs hz16 ob
    have hz0 : z0 < 2 ^ 16 := hz16 z0 (by simp [NatList.toL])
    have hzR : ∀ z ∈ rest0.toL, z < 2 ^ 16 := fun z hm => hz16 z (by simp [NatList.toL, hm])
    have hseg1 : ∀ {restv v m c},
        MultiStarkSource.Aggregate.Obs.«StarkVerifier::has_zero_rom_eq».Seg_lffjegqy
          (natV z0) restv nv av (natV nc) zv (natV kind) (natV c1) (natV c2) (natV k) h v m c →
        let z2 := match sysNodeLookup nodes z0 with | .neg inner => inner | _ => z0
        m = h ∧ v = natV z2 ∧ z2 < 2 ^ 16 := by
      intro restv v m c s
      cases s with
      | Neg => rename_i elkp hr hh _; exact unwrapNeg_seg_refines hz0 hns hdag (Or.inl ⟨_, hh ▸ elkp, hr⟩)
      | other => rename_i elkp hne hr hh _; exact unwrapNeg_seg_refines hz0 hns hdag (Or.inr ⟨_, hh ▸ elkp, hne, hr⟩)
    have hseg2 : ∀ {restv v m c},
        let z2 := match sysNodeLookup nodes z0 with | .neg inner => inner | _ => z0
        z2 < 2 ^ 16 →
        MultiStarkSource.Aggregate.Obs.«StarkVerifier::has_zero_rom_eq».Seg_tjyrwkkq
          (natV z2) (natV z0) restv nv av (natV nc) zv (natV kind) (natV c1) (natV c2) (natV k) h v m c →
        m = h ∧ v = natV (zeroRomEqHit nodes affsRev nc z0 kind c1 c2 k) := by
      intro restv v m c z2 hz2 s
      cases s with
      | other =>
        rename_i elkp hne hr hh _
        obtain ⟨rfl, -, hnd, -⟩ := lookupSysNode_obs (canon_of_lt16 hz2) hns elkp
        refine ⟨hh, ?_⟩; rw [hr]; unfold zeroRomEqHit; dsimp only
        change natV 0 = natV (match sysNodeLookup nodes z2 with | .mul _ _ => _ | _ => 0)
        cases he : sysNodeLookup nodes z2 with
        | mul a b => rw [he] at hnd; obtain ⟨hv, -⟩ := hnd; exact (hne [natV a, natV b] rfl hv).elim
        | _ => rfl
      | Mul_n0 =>
        rename_i elkp hk0 epa epb ev1 eo1 hm1 ev2 eo2 hm2 hs1 hh hs2 hmp hs3 _
        have hkEq : kind = 0 := (natV_eq_field_iff hkind (canon_of_lt (by omega))).mp hk0
        obtain ⟨rfl, -, hnd, hmem⟩ := lookupSysNode_obs (canon_of_lt16 hz2) hns elkp
        have hdk := hdag _ hmem
        unfold zeroRomEqHit; dsimp only
        change _ ∧ v = natV (match sysNodeLookup nodes z2 with | .mul a b => _ | _ => 0)
        revert hnd hdk
        cases sysNodeLookup nodes z2 with
        | mul a b =>
          rintro ⟨hv, -, -⟩ ⟨ha16, hb16⟩
          simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
          obtain ⟨rfl, rfl⟩ := hv
          obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc ha16 hlen hav epa
          obtain ⟨rfl, -, hob⟩ := prior_aff_refines hnc hb16 hlen hav epb
          obtain ⟨rfl, rfl⟩ := aff_is_var_up_to_sign_refines hc1 hoa ev1
          obtain ⟨rfl, rfl⟩ := aff_is_one_minus_var_up_to_sign_refines hc2 hob eo1
          obtain rfl := byte_mul_natV hm1
          obtain ⟨rfl, rfl⟩ := aff_is_var_up_to_sign_refines hc1 hob ev2
          obtain ⟨rfl, rfl⟩ := aff_is_one_minus_var_up_to_sign_refines hc2 hoa eo2
          obtain rfl := byte_mul_natV hm2
          simp only [natV, sub_field, Except.ok.injEq] at hs1 hs2
          cases hs1; cases hs2
          simp only [mul_field, Except.ok.injEq] at hmp; cases hmp
          simp only [sub_field, Except.ok.injEq] at hs3; subst hs3 hh
          have h1 := bit_mul_le_one (affIsVarUpToSign_le_one (priorAff affsRev nc a) c1)
            (affIsOneMinusVarUpToSign_le_one (priorAff affsRev nc b) c2)
          have h2 := bit_mul_le_one (affIsVarUpToSign_le_one (priorAff affsRev nc b) c1)
            (affIsOneMinusVarUpToSign_le_one (priorAff affsRev nc a) c2)
          refine ⟨rfl, ?_⟩
          simp only [natV, Value.field.injEq]
          rw [bit_or_natV h1 h2]
          apply congrArg (Nat.cast : Nat → F)
          simp only [hkEq, beq_self_eq_true, ↓reduceIte]
          have ha1 := affIsVarUpToSign_le_one (priorAff affsRev nc a) c1
          have hb2 := affIsOneMinusVarUpToSign_le_one (priorAff affsRev nc b) c2
          have hb1 := affIsVarUpToSign_le_one (priorAff affsRev nc b) c1
          have ha2 := affIsOneMinusVarUpToSign_le_one (priorAff affsRev nc a) c2
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha1 with ha1 | ha1 <;>
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb2 with hb2 | hb2 <;>
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb1 with hb1 | hb1 <;>
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha2 with ha2 | ha2 <;> simp [ha1, hb2, hb1, ha2]
        | _ =>
          intro hnd _; exfalso
          first | (obtain ⟨hv, -⟩ := hnd; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hnd
      | Mul_n1 =>
        rename_i elkp hk0 hk1 et1 epb eo1 hm1 et2 epa eo2 hm2 hs1 hh hs2 hmp hs3 _
        have hkNe0 : kind ≠ 0 := fun e => hk0 (by rw [e]; rfl)
        have hkEq1 : kind = 1 := (natV_eq_field_iff hkind (canon_of_lt (by omega))).mp hk1
        obtain ⟨rfl, -, hnd, hmem⟩ := lookupSysNode_obs (canon_of_lt16 hz2) hns elkp
        have hdk := hdag _ hmem
        unfold zeroRomEqHit; dsimp only
        change _ ∧ v = natV (match sysNodeLookup nodes z2 with | .mul a b => _ | _ => 0)
        revert hnd hdk
        cases sysNodeLookup nodes z2 with
        | mul a b =>
          rintro ⟨hv, -, -⟩ ⟨ha16, hb16⟩
          simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
          obtain ⟨rfl, rfl⟩ := hv
          obtain ⟨rfl, rfl⟩ := node_is_trans_and_next_refines ha16 hc1 hns hdag et1
          obtain ⟨rfl, -, hob⟩ := prior_aff_refines hnc hb16 hlen hav epb
          obtain ⟨rfl, rfl⟩ := aff_is_one_minus_var_up_to_sign_refines hc2 hob eo1
          obtain rfl := byte_mul_natV hm1
          obtain ⟨rfl, rfl⟩ := node_is_trans_and_next_refines hb16 hc1 hns hdag et2
          obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc ha16 hlen hav epa
          obtain ⟨rfl, rfl⟩ := aff_is_one_minus_var_up_to_sign_refines hc2 hoa eo2
          obtain rfl := byte_mul_natV hm2
          simp only [natV, sub_field, Except.ok.injEq] at hs1 hs2
          cases hs1; cases hs2
          simp only [mul_field, Except.ok.injEq] at hmp; cases hmp
          simp only [sub_field, Except.ok.injEq] at hs3; subst hs3 hh
          have h1 := bit_mul_le_one (nodeIsTransAndNext_le_one nodes a c1)
            (affIsOneMinusVarUpToSign_le_one (priorAff affsRev nc b) c2)
          have h2 := bit_mul_le_one (nodeIsTransAndNext_le_one nodes b c1)
            (affIsOneMinusVarUpToSign_le_one (priorAff affsRev nc a) c2)
          refine ⟨rfl, ?_⟩
          simp only [natV, Value.field.injEq]
          rw [bit_or_natV h1 h2]
          apply congrArg (Nat.cast : Nat → F)
          simp only [hkNe0, hkEq1, beq_iff_eq, ↓reduceIte]
          have ha1 := nodeIsTransAndNext_le_one nodes a c1
          have hb2 := affIsOneMinusVarUpToSign_le_one (priorAff affsRev nc b) c2
          have hb1 := nodeIsTransAndNext_le_one nodes b c1
          have ha2 := affIsOneMinusVarUpToSign_le_one (priorAff affsRev nc a) c2
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha1 with ha1 | ha1 <;>
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb2 with hb2 | hb2 <;>
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb1 with hb1 | hb1 <;>
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha2 with ha2 | ha2 <;> simp [ha1, hb2, hb1, ha2]
        | _ =>
          intro hnd _; exfalso
          first | (obtain ⟨hv, -⟩ := hnd; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hnd
      | Mul_other =>
        rename_i elkp hk0 hk1 et1 ea1 hm1 et2 ea2 hm2 hs1 hh hs2 hmp hs3 _
        have hkNe0 : kind ≠ 0 := fun e => hk0 (by rw [e]; rfl)
        have hkNe1 : kind ≠ 1 := fun e => hk1 (by rw [e]; rfl)
        obtain ⟨rfl, -, hnd, hmem⟩ := lookupSysNode_obs (canon_of_lt16 hz2) hns elkp
        have hdk := hdag _ hmem
        unfold zeroRomEqHit; dsimp only
        change _ ∧ v = natV (match sysNodeLookup nodes z2 with | .mul a b => _ | _ => 0)
        revert hnd hdk
        cases sysNodeLookup nodes z2 with
        | mul a b =>
          rintro ⟨hv, -, -⟩ ⟨ha16, hb16⟩
          simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
          obtain ⟨rfl, rfl⟩ := hv
          obtain ⟨rfl, rfl⟩ := node_is_trans_and_next_refines ha16 hc1 hns hdag et1
          obtain ⟨rfl, rfl⟩ := node_is_addr_step_refines hnc hb16 hc2 hlen hns hdag hav ea1
          obtain rfl := byte_mul_natV hm1
          obtain ⟨rfl, rfl⟩ := node_is_trans_and_next_refines hb16 hc1 hns hdag et2
          obtain ⟨rfl, rfl⟩ := node_is_addr_step_refines hnc ha16 hc2 hlen hns hdag hav ea2
          obtain rfl := byte_mul_natV hm2
          simp only [natV, sub_field, Except.ok.injEq] at hs1 hs2
          cases hs1; cases hs2
          simp only [mul_field, Except.ok.injEq] at hmp; cases hmp
          simp only [sub_field, Except.ok.injEq] at hs3; subst hs3 hh
          have h1 := bit_mul_le_one (nodeIsTransAndNext_le_one nodes a c1)
            (nodeIsAddrStep_le_one nodes affsRev nc b c2 k)
          have h2 := bit_mul_le_one (nodeIsTransAndNext_le_one nodes b c1)
            (nodeIsAddrStep_le_one nodes affsRev nc a c2 k)
          refine ⟨rfl, ?_⟩
          simp only [natV, Value.field.injEq]
          rw [bit_or_natV h1 h2]
          apply congrArg (Nat.cast : Nat → F)
          simp only [hkNe0, hkNe1, beq_iff_eq, ↓reduceIte]
          have ha1 := nodeIsTransAndNext_le_one nodes a c1
          have hb2 := nodeIsAddrStep_le_one nodes affsRev nc b c2 k
          have hb1 := nodeIsTransAndNext_le_one nodes b c1
          have ha2 := nodeIsAddrStep_le_one nodes affsRev nc a c2 k
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha1 with ha1 | ha1 <;>
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb2 with hb2 | hb2 <;>
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb1 with hb1 | hb1 <;>
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha2 with ha2 | ha2 <;> simp [ha1, hb2, hb1, ha2]
        | _ =>
          intro hnd _; exfalso
          first | (obtain ⟨hv, -⟩ := hnd; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hnd
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::has_zero_rom_eq».obs ob with
    | Nil => rename_i ld _ _ _; cases natL_nil hzs ld
    | Cons_n1 =>
      rename_i ld s1 s2 hr hh _
      obtain ⟨z', rest', he, rfl, -, -⟩ := natL_cons hzs ld; cases he
      obtain ⟨rfl, rfl, hz2⟩ := hseg1 s1
      obtain ⟨rfl, e1⟩ := hseg2 hz2 s2
      have hh1 : zeroRomEqHit nodes affsRev nc z0 kind c1 c2 k = 1 :=
        (bit_eq_one_iff (zeroRomEqHit_le_one _ _ _ _ _ _ _ _)).mp e1.symm
      refine ⟨hh, ?_⟩; rw [hr]
      have hmir : hasZeroRomEq nodes affsRev nc (.cons z0 rest0) kind c1 c2 k = 1 := by
        change (if zeroRomEqHit nodes affsRev nc z0 kind c1 c2 k == 1 then 1
          else hasZeroRomEq nodes affsRev nc rest0 kind c1 c2 k) = 1
        simp [hh1]
      rw [hmir]; rfl
    | Cons_other =>
      rename_i ld s1 s2 hne rec _
      obtain ⟨z', rest', he, rfl, -, hrest⟩ := natL_cons hzs ld; cases he
      obtain ⟨rfl, rfl, hz2⟩ := hseg1 s1
      obtain ⟨rfl, rfl⟩ := hseg2 hz2 s2
      have hh0 : zeroRomEqHit nodes affsRev nc z0 kind c1 c2 k ≠ 1 :=
        (bit_ne_one_iff (zeroRomEqHit_le_one _ _ _ _ _ _ _ _)).mp hne
      obtain ⟨hh, hr⟩ := ih hnc hlen hkind hc1 hc2 hns hdag hav hrest hzR rec
      have hmir : hasZeroRomEq nodes affsRev nc (.cons z0 rest0) kind c1 c2 k =
          hasZeroRomEq nodes affsRev nc rest0 kind c1 c2 k := by
        change (if zeroRomEqHit nodes affsRev nc z0 kind c1 c2 k == 1 then 1
          else hasZeroRomEq nodes affsRev nc rest0 kind c1 c2 k) = _
        simp [hh0]
      rw [hmir]; exact ⟨hh, hr⟩

theorem checkVecRomZeros_le_one (nodes : SysNodeList) (affsRev : OptAffList) (nc : Nat)
    (zeros : NatList) (stride : Nat) : ∀ (l rem : Nat),
    checkVecRomZeros nodes affsRev nc zeros stride l rem ≤ 1
  | _, 0 => by simp [checkVecRomZeros]
  | l, rem + 1 => by
    unfold checkVecRomZeros; dsimp only
    split_ifs
    · exact checkVecRomZeros_le_one nodes affsRev nc zeros stride (l + 1) rem
    · omega
    · exact checkVecRomZeros_le_one nodes affsRev nc zeros stride (l + 1) rem
    · omega

theorem check_vec_rom_zeros_refines : ∀ (rem : Nat) {nodes : SysNodeList} {affsRev : OptAffList}
    {nc stride l lanes : Nat} {zeros : NatList} {nv av zv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    l + rem = lanes → nc < 2 ^ 16 → (optAffsL affsRev).length = nc →
    Canon lanes → 2 + lanes * stride < p →
    RepSysNodes h nodes nv → (∀ nd ∈ sysNodesL nodes, NodeDagOk nd) →
    RepOptAffList h affsRev av → RepNatList h zeros zv → (∀ z ∈ zeros.toL, z < 2 ^ 16) →
    ObsFn W "StarkVerifier::check_vec_rom_zeros"
      [nv, av, natV nc, zv, natV stride, natV l, natV lanes] h r h' cs →
    h' = h ∧ r = natV (checkVecRomZeros nodes affsRev nc zeros stride l rem)
  | 0, nodes, affsRev, nc, stride, l, lanes, zeros, nv, av, zv, r, h, h', cs,
      hsum, _, _, hlanes, _, _, _, _, _, _, ob => by
    have hll : l = lanes := by omega
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::check_vec_rom_zeros».obs ob with
    | n1 =>
      rename_i hsub ez hr hh _
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, -⟩ := fields_is_zero_natV ez
      exact ⟨hh, by rw [hr]; rfl⟩
    | other_n1 =>
      rename_i hsub ez hne _ _ _ _ _ _ _ _ _ _ _ _
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
      rw [glIsZero_sub_eq_glEq, (glEq_canon_iff (by rw [hll]; exact hlanes) hlanes).mpr hll] at hne
      exact (hne rfl).elim
    | other_other =>
      rename_i hsub ez hne _ _ _ _ _ _ _ _ _ _ _ _ _
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
      rw [glIsZero_sub_eq_glEq, (glEq_canon_iff (by rw [hll]; exact hlanes) hlanes).mpr hll] at hne
      exact (hne rfl).elim
  | rem + 1, nodes, affsRev, nc, stride, l, lanes, zeros, nv, av, zv, r, h, h', cs,
      hsum, hnc, hlen, hlanes, hbound, hns, hdag, hav, hzs, hz16, ob => by
    have hlC : Canon l := by unfold Canon at hlanes ⊢; omega
    have hls : l * stride ≤ lanes * stride := Nat.mul_le_mul_right stride (by omega)
    have hcc : Canon (1 + l * stride) := by unfold Canon; omega
    have hac : Canon (2 + l * stride) := by unfold Canon; omega
    have hl1C : Canon (l + 1) := by unfold Canon at hlanes ⊢; omega
    have hseg : ∀ {v0 v m c},
        MultiStarkSource.Aggregate.Obs.«StarkVerifier::check_vec_rom_zeros».Seg_yjufutiv
          v0 (natV (2 + l * stride)) (natV (1 + l * stride)) nv av (natV nc) zv
          (natV stride) (natV l) (natV lanes) h v m c →
        m = h ∧ v = natV (if rem == 0 then 1
          else hasZeroRomEq nodes affsRev nc zeros 0 (2 + (l + 1) * stride) (2 + l * stride) 0) := by
      intro v0 v m c s
      cases s with
      | n1 =>
        rename_i ha1 hsub ez hr hh _
        rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at ha1
        obtain rfl := byte_add_natV ha1
        rw [natV_glSub] at hsub; cases hsub
        obtain ⟨rfl, heq⟩ := fields_is_zero_natV ez
        rw [glIsZero_sub_eq_glEq] at heq
        have hl1 : l + 1 = lanes := (glEq_canon_iff hl1C hlanes).mp ((bit_eq_one_iff (glEq_le_one _ _)).mp heq.symm)
        have hr0 : rem = 0 := by omega
        exact ⟨hh, by rw [hr]; simp [hr0, natV]⟩
      | other =>
        rename_i ha1 hsub ez hne ha1' hm2 ha2 ezr _
        rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at ha1 ha1'
        obtain rfl := byte_add_natV ha1
        rw [natV_glSub] at hsub; cases hsub
        obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
        rw [glIsZero_sub_eq_glEq] at hne
        have hl1 : l + 1 ≠ lanes := fun e => hne (by rw [(glEq_canon_iff hl1C hlanes).mpr e]; rfl)
        have hrne : rem ≠ 0 := by omega
        obtain rfl := byte_add_natV ha1'
        obtain rfl := byte_mul_natV hm2
        rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl] at ha2
        obtain rfl := byte_add_natV ha2
        have hl1s : (l + 1) * stride ≤ lanes * stride := Nat.mul_le_mul_right stride (by omega)
        have hnc1 : Canon (2 + (l + 1) * stride) := by unfold Canon; omega
        rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at ezr
        obtain ⟨hh, hr⟩ := has_zero_rom_eq_refines zeros hnc hlen (canon_of_lt (by omega))
          hnc1 hac hns hdag hav hzs hz16 ezr
        exact ⟨hh, by simpa [hrne] using hr⟩
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::check_vec_rom_zeros».obs ob with
    | n1 =>
      rename_i hsub ez _ _ _
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, heq⟩ := fields_is_zero_natV ez
      rw [glIsZero_sub_eq_glEq] at heq
      have := (glEq_canon_iff hlC hlanes).mp ((bit_eq_one_iff (glEq_le_one l lanes)).mp heq.symm)
      omega
    | other_n1 =>
      rename_i hsub ez _ hm1 ha1 hm2 ha2 ez1 ez2 hmul1 seg hmul2 haL rec _
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, -⟩ := fields_is_zero_natV ez
      obtain rfl := byte_mul_natV hm1
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at ha1
      obtain rfl := byte_add_natV ha1
      obtain rfl := byte_mul_natV hm2
      rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl] at ha2
      obtain rfl := byte_add_natV ha2
      rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at ez1 ez2
      obtain ⟨rfl, rfl⟩ := has_zero_rom_eq_refines zeros hnc hlen (canon_of_lt (by omega))
        hac hac hns hdag hav hzs hz16 ez1
      obtain ⟨rfl, rfl⟩ := has_zero_rom_eq_refines zeros hnc hlen (canon_of_lt (by omega))
        hcc hac hns hdag hav hzs hz16 ez2
      obtain rfl := byte_mul_natV hmul1
      obtain ⟨rfl, rfl⟩ := hseg seg
      have hpfLe : (if rem == 0 then 1 else hasZeroRomEq nodes affsRev nc zeros 0
          (2 + (l + 1) * stride) (2 + l * stride) 0) ≤ 1 := by
        split <;> [omega; exact hasZeroRomEq_le_one _ _ _ _ _ _ _ _]
      have hm := byte_mul_natV hmul2
      have hm1' : hasZeroRomEq nodes affsRev nc zeros 0 (2 + l * stride) (2 + l * stride) 0 *
          hasZeroRomEq nodes affsRev nc zeros 0 (1 + l * stride) (2 + l * stride) 0 *
          (if rem == 0 then 1 else hasZeroRomEq nodes affsRev nc zeros 0
            (2 + (l + 1) * stride) (2 + l * stride) 0) = 1 :=
        (bit_eq_one_iff (bit_mul_le_one (bit_mul_le_one (hasZeroRomEq_le_one _ _ _ _ _ _ _ _)
          (hasZeroRomEq_le_one _ _ _ _ _ _ _ _)) hpfLe)).mp hm.symm
      obtain ⟨h12, h3⟩ := bit_mul_eq_one (bit_mul_le_one (hasZeroRomEq_le_one _ _ _ _ _ _ _ _)
        (hasZeroRomEq_le_one _ _ _ _ _ _ _ _)) hm1'
      obtain ⟨h1, h2⟩ := bit_mul_eq_one (hasZeroRomEq_le_one _ _ _ _ _ _ _ _) h12
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at haL
      obtain rfl := byte_add_natV haL
      obtain ⟨hh, hr⟩ := check_vec_rom_zeros_refines rem (by omega) hnc hlen hlanes hbound
        hns hdag hav hzs hz16 rec
      have hprefT : (if rem == 0 then true
          else hasZeroRomEq nodes affsRev nc zeros 0 (2 + (l + 1) * stride) (2 + l * stride) 0 == 1) = true := by
        by_cases hr0 : rem = 0
        · simp [hr0]
        · simp only [hr0, beq_iff_eq, ↓reduceIte] at h3 ⊢; exact h3
      refine ⟨hh, ?_⟩
      rw [hr]
      apply congrArg natV
      conv_rhs => unfold checkVecRomZeros
      dsimp only
      simp only [h1, h2, hprefT, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    | other_other =>
      rename_i hsub ez _ hm1 ha1 hm2 ha2 ez1 ez2 hmul1 seg hmul2 hne hr hh _
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, -⟩ := fields_is_zero_natV ez
      obtain rfl := byte_mul_natV hm1
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at ha1
      obtain rfl := byte_add_natV ha1
      obtain rfl := byte_mul_natV hm2
      rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl] at ha2
      obtain rfl := byte_add_natV ha2
      rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at ez1 ez2
      obtain ⟨rfl, rfl⟩ := has_zero_rom_eq_refines zeros hnc hlen (canon_of_lt (by omega))
        hac hac hns hdag hav hzs hz16 ez1
      obtain ⟨rfl, rfl⟩ := has_zero_rom_eq_refines zeros hnc hlen (canon_of_lt (by omega))
        hcc hac hns hdag hav hzs hz16 ez2
      obtain rfl := byte_mul_natV hmul1
      obtain ⟨rfl, rfl⟩ := hseg seg
      obtain rfl := byte_mul_natV hmul2
      have hnot : ((hasZeroRomEq nodes affsRev nc zeros 0 (2 + l * stride) (2 + l * stride) 0 == 1 &&
          hasZeroRomEq nodes affsRev nc zeros 0 (1 + l * stride) (2 + l * stride) 0 == 1) &&
          (if rem == 0 then true
            else hasZeroRomEq nodes affsRev nc zeros 0 (2 + (l + 1) * stride) (2 + l * stride) 0 == 1)) = false := by
        cases hc : ((hasZeroRomEq nodes affsRev nc zeros 0 (2 + l * stride) (2 + l * stride) 0 == 1 &&
          hasZeroRomEq nodes affsRev nc zeros 0 (1 + l * stride) (2 + l * stride) 0 == 1) &&
          (if rem == 0 then true
            else hasZeroRomEq nodes affsRev nc zeros 0 (2 + (l + 1) * stride) (2 + l * stride) 0 == 1))
        · rfl
        · exfalso
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          apply hne
          have h3 : (if rem == 0 then 1 else hasZeroRomEq nodes affsRev nc zeros 0
              (2 + (l + 1) * stride) (2 + l * stride) 0) = 1 := by
            by_cases hr0 : rem = 0
            · simp [hr0]
            · simp only [hr0, beq_iff_eq, ↓reduceIte] at hc ⊢; exact hc.2
          rw [hc.1.1, hc.1.2, h3]; rfl
      refine ⟨hh, ?_⟩
      rw [hr]
      unfold checkVecRomZeros
      simp only [hnot, Bool.false_eq_true, ↓reduceIte]; rfl

/-! ## `circuit_memseg_width` -/

theorem circuitMemsegWidth_fst_le (circ : SysCircuit) (affsRev : OptAffList) :
    (circuitMemsegWidth circ affsRev).fst ≤ 1 := by
  simp only [circuitMemsegWidth]
  split_ifs <;> simp

private theorem romLanesOf_ne_one_imp {w : Nat} (h : romLanesOf w ≠ 1) :
    w ≤ 12 ∧ (romLanesOf w = 4 ∨ romLanesOf w = 8) := by
  unfold romLanesOf at h ⊢
  split_ifs at h ⊢ <;> omega

private theorem romLanesOf_le_8 (w : Nat) : romLanesOf w ≤ 8 := by
  unfold romLanesOf; split_ifs <;> omega

/-- **`StarkVerifier::circuit_memseg_width(circ, affs_rev)`** refines
`CompressWrapPure.circuitMemsegWidth circ affsRev` for every `CircuitOk` circuit. -/
theorem circuit_memseg_width_refines {circ : SysCircuit} {affsRev : OptAffList}
    {cv av r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hok : CircuitOk circ) (hlen : (optAffsL affsRev).length = circ.nodeCount)
    (hcirc : RepSysCircuit h circ cv) (hav : RepOptAffList h affsRev av)
    (ob : ObsFn W "StarkVerifier::circuit_memseg_width" [cv, av] h r h' cs) :
    h' = h ∧ r = .tuple [natV (circuitMemsegWidth circ affsRev).fst,
      natV (circuitMemsegWidth circ affsRev).snd] ∧ Canon (circuitMemsegWidth circ affsRev).snd := by
  obtain ⟨⟨hnc16, hnslen, hdag, hzs16, hz16, hlk16⟩, hmw16, hpw16, hlklen16, harglen16⟩ := hok
  obtain ⟨nv, zv, lv, hcv, _, _, _, cmw, cpw, cph, _, hns, hzs, hlks⟩ := hcirc
  have hpre : ∀ {lcv zv' phz pwz m1 m1_mul lt2 m2 m2_mul lt3 m3 r0 m4 m5 m6 cs1 cs2 cs3 cs4 cs5 cs6},
      ObsFn W «Lists::length<SystemDeserialize::SysLookup>» [lv] h lcv m1 cs1 →
      ObsFn W «Lists::length<Field>» [zv] m1 zv' m2 cs2 →
      ObsFn W "Fields::is_zero" [natV circ.prepHeight] m2 phz m3 cs3 →
      ObsFn W "Fields::is_zero" [natV circ.prepWidth] m3 pwz m4 cs4 →
      evalBinOp .mul phz pwz = .ok m1_mul →
      ObsFn W "UInt32::less_than_fields" [.field 2, lcv] m4 lt2 m5 cs5 →
      evalBinOp .mul m1_mul lt2 = .ok m2_mul →
      ObsFn W "UInt32::less_than_fields" [.field 3, zv'] m5 lt3 m6 cs6 →
      evalBinOp .mul m2_mul lt3 = .ok r0 →
      m6 = h ∧ lcv = natV (sysLookupListLen circ.lookups) ∧ zv' = natV (natListLen circ.zeros) ∧
        r0 = natV (if circ.prepHeight != 0 || circ.prepWidth != 0 ||
            sysLookupListLen circ.lookups ≤ 2 || natListLen circ.zeros ≤ 3 then 0 else 1) := by
    intro lcv zv' phz pwz m1 m1_mul lt2 m2 m2_mul lt3 m3 r0 m4 m5 m6 cs1 cs2 cs3 cs4 cs5 cs6
      elL elZ ezPh ezPw hm1 elt2 hm2 elt3 hm3
    rw [lookupLength_name'] at elL
    obtain ⟨rfl, rfl⟩ := listLength_obs _ hlks elL
    rw [fieldLength_name] at elZ
    obtain ⟨rfl, rfl⟩ := listLength_obs _ hzs elZ
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezPh
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezPw
    obtain rfl := byte_mul_natV hm1
    obtain ⟨-, -, rfl, rfl⟩ := less_than_fields elt2.erase
    obtain ⟨-, -, rfl, rfl⟩ := less_than_fields elt3.erase
    have hlC : Canon (lookupsL circ.lookups).length := canon_of_lt16 hlklen16
    have hzC : Canon circ.zeros.toL.length := canon_of_lt16 hzs16
    have hlt2 : (if ((2 : F).val < ((lookupsL circ.lookups).length : F).val) then (1 : F) else 0) =
        ((if 2 < (lookupsL circ.lookups).length then 1 else 0 : Nat) : F) := by
      rw [val_natCast hlC, show (2 : F).val = 2 from rfl]
      split <;> simp
    have hlt3 : (if ((3 : F).val < (circ.zeros.toL.length : F).val) then (1 : F) else 0) =
        ((if 3 < circ.zeros.toL.length then 1 else 0 : Nat) : F) := by
      rw [val_natCast hzC, show (3 : F).val = 3 from rfl]
      split <;> simp
    rw [hlt2] at hm2
    change evalBinOp .mul (natV _) (natV (if 2 < (lookupsL circ.lookups).length then 1 else 0)) = .ok _ at hm2
    obtain rfl := byte_mul_natV hm2
    rw [hlt3] at hm3
    change evalBinOp .mul (natV _) (natV (if 3 < circ.zeros.toL.length then 1 else 0)) = .ok r0 at hm3
    obtain rfl := byte_mul_natV hm3
    refine ⟨rfl, by simp [sysLookupListLen_eq_len, natV], by simp [natListLen_toL, natV], ?_⟩
    apply congrArg natV
    rw [sysLookupListLen_eq_len, natListLen_toL]
    have hph : glIsZero circ.prepHeight = if circ.prepHeight == 0 then 1 else 0 := by
      have := glIsZero_canon_iff cph
      have hle := glIsZero_le_one circ.prepHeight
      by_cases h0 : circ.prepHeight = 0 <;> rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with e | e <;> simp_all
    have hpw : glIsZero circ.prepWidth = if circ.prepWidth == 0 then 1 else 0 := by
      have := glIsZero_canon_iff cpw
      have hle := glIsZero_le_one circ.prepWidth
      by_cases h0 : circ.prepWidth = 0 <;> rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with e | e <;> simp_all
    rw [hph, hpw]
    by_cases h1 : circ.prepHeight = 0 <;> by_cases h2 : circ.prepWidth = 0 <;>
      by_cases h3 : 2 < (lookupsL circ.lookups).length <;> by_cases h4 : 3 < circ.zeros.toL.length <;>
      simp_all
  have hsegLanes : ∀ {found w y z lc : Nat} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : SourceValue F} {v m c},
      Canon w → Canon lc →
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_memseg_width».Seg_ldleygme
        (natV found) (natV w) (natV y) (natV z) (natV lc) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 cv av h v m c →
      m = h ∧ v = natV (if lc == 3 then 1 else romLanesOf w) := by
    intro found w y z lc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 v m c hw hlc s
    cases s with
    | n3 =>
      rename_i h3 hr hh _
      have hl3 : lc = 3 := (natV_eq_field_iff hlc (canon_of_lt (by omega))).mp h3
      exact ⟨hh, by rw [hr]; simp [hl3, natV]⟩
    | other =>
      rename_i hne erom _
      have hlne : lc ≠ 3 := fun e => hne (by rw [e]; rfl)
      obtain ⟨rfl, rfl⟩ := rom_lanes_of_refines hw erom
      exact ⟨rfl, by simp [hlne]⟩
  have hargs16 : ∀ lk ∈ lookupsL circ.lookups, ∀ a ∈ lk.args.toL, a < 2 ^ 16 :=
    fun lk hm => (hlk16 lk hm).2
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::circuit_memseg_width».obs ob with
  | n0 =>
    rename_i hmk elL elZ ezPh ezPw hm1 elt2 hm2 elt3 hm3 hr hh _
    rw [hcv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl, rfl, -, rfl, -, rfl, rfl, rfl, -⟩ := hmk
    obtain ⟨rfl, -, -, hr0⟩ := hpre elL elZ ezPh ezPw hm1 elt2 hm2 elt3 hm3
    have hbad : (circ.prepHeight != 0 || circ.prepWidth != 0 ||
        sysLookupListLen circ.lookups ≤ 2 || natListLen circ.zeros ≤ 3) = true := by
      by_contra hnb
      simp only [Bool.not_eq_true] at hnb
      rw [hnb] at hr0; simp at hr0
    subst hr hh
    refine ⟨rfl, ?_, ?_⟩ <;> simp [circuitMemsegWidth, hbad, natV]
    exact canon_of_lt (n := 0) (by omega)
  | other_n0 =>
    rename_i hmk elL elZ ezPh ezPw hm1 elt2 hm2 elt3 hm3 hne0 ecand hr hh _
    rw [hcv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl, rfl, -, rfl, -, rfl, rfl, rfl, -⟩ := hmk
    obtain ⟨rfl, -, -, rfl⟩ := hpre elL elZ ezPh ezPw hm1 elt2 hm2 elt3 hm3
    have hgood : (circ.prepHeight != 0 || circ.prepWidth != 0 ||
        sysLookupListLen circ.lookups ≤ 2 || natListLen circ.zeros ≤ 3) = false := by
      cases hb : (circ.prepHeight != 0 || circ.prepWidth != 0 ||
        sysLookupListLen circ.lookups ≤ 2 || natListLen circ.zeros ≤ 3)
      · rfl
      · rw [hb] at hne0; exact (hne0 rfl).elim
    obtain ⟨rfl, et, -⟩ := find_memseg_cand_w_refines circ.lookups hnc16 hlen hav hlks hargs16 ecand
    obtain ⟨e0, rfl⟩ := tuple2 et
    have hf0 : (findMemsegCandW affsRev circ.nodeCount circ.lookups).fst = 0 :=
      (bit_eq_zero_iff (findMemsegCandW_fst_le _ _ _)).mp e0.symm
    subst hr hh
    refine ⟨rfl, ?_, ?_⟩ <;> simp [circuitMemsegWidth, hgood, hf0, natV]
    exact canon_of_lt (n := 0) (by omega)
  | other_other_n0 =>
    rename_i hmk elL elZ ezPh ezPw hm1 elt2 hm2 elt3 hm3 hne0 ecand hcfne segL
      haddW haddL hsubL ezL hmulStr hadd1 hsubMw ezMw hmulDim hr hh _
    rw [hcv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl, rfl, -, rfl, -, rfl, rfl, rfl, -⟩ := hmk
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hpre elL elZ ezPh ezPw hm1 elt2 hm2 elt3 hm3
    have hgood : (circ.prepHeight != 0 || circ.prepWidth != 0 ||
        sysLookupListLen circ.lookups ≤ 2 || natListLen circ.zeros ≤ 3) = false := by
      cases hb : (circ.prepHeight != 0 || circ.prepWidth != 0 ||
        sysLookupListLen circ.lookups ≤ 2 || natListLen circ.zeros ≤ 3)
      · rfl
      · rw [hb] at hne0; exact (hne0 rfl).elim
    obtain ⟨rfl, et, hcw⟩ := find_memseg_cand_w_refines circ.lookups hnc16 hlen hav hlks hargs16 ecand
    obtain ⟨rfl, rfl⟩ := tuple2 et
    have hcf : (findMemsegCandW affsRev circ.nodeCount circ.lookups).fst ≠ 0 :=
      (bit_ne_zero_iff (findMemsegCandW_fst_le _ _ _)).mp hcfne
    set w := (findMemsegCandW affsRev circ.nodeCount circ.lookups).snd
    set lcount := sysLookupListLen circ.lookups
    have hlcC : Canon lcount := by rw [show lcount = (lookupsL circ.lookups).length from sysLookupListLen_eq_len _]; exact canon_of_lt16 hlklen16
    obtain ⟨rfl, rfl⟩ := hsegLanes hcw hlcC segL
    set lanes := if lcount == 3 then 1 else romLanesOf w
    have hlanesLe : lanes ≤ 8 := by
      dsimp only [lanes]; split <;> [omega; exact romLanesOf_le_8 w]
    rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl, natV_glAdd] at haddW; cases haddW
    rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl] at haddL
    obtain rfl := byte_add_natV haddL
    rw [natV_glSub] at hsubL; cases hsubL
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezL
    rw [glIsZero_sub_eq_glEq] at hmulDim
    rw [natV_glMul'] at hmulStr; cases hmulStr
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at hadd1; cases hadd1
    rw [natV_glSub] at hsubMw; cases hsubMw
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezMw
    rw [glIsZero_sub_eq_glEq] at hmulDim
    have hmd0 := byte_mul_natV hmulDim
    have hprod0 : glEq lcount (lanes + 2) * glEq circ.mainWidth (glAdd 1 (glMul lanes (glAdd w 2))) = 0 :=
      (bit_eq_zero_iff (bit_mul_le_one (glEq_le_one _ _) (glEq_le_one _ _))).mp hmd0.symm
    have hdimBad : (lcount != lanes + 2 || circ.mainWidth != 1 + lanes * (w + 2)) = true := by
      by_contra hokDim
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hokDim
      have h1 : glEq lcount (lanes + 2) = 1 :=
        (glEq_canon_iff hlcC (canon_of_lt (by omega))).mpr hokDim.1
      have h2lt : 1 + lanes * (w + 2) < p := by
        rw [← hokDim.2]; exact cmw
      have hmod : glAdd 1 (glMul lanes (glAdd w 2)) = 1 + lanes * (w + 2) := by
        have hp : p = 18446744069414584321 := rfl
        have hlanesPos : 0 < lanes := by
          dsimp only [lanes]; split
          · omega
          · unfold romLanesOf; split_ifs <;> omega
        have hw2lt : w + 2 < p := by
          have := Nat.le_mul_of_pos_left (w + 2) hlanesPos; omega
        unfold glAdd glMul; rw [glPrime_eq_p]
        rw [Nat.mod_eq_of_lt hw2lt, Nat.mod_eq_of_lt (show lanes * (w + 2) < p by omega),
          Nat.mod_eq_of_lt h2lt]
      have h2 : glEq circ.mainWidth (glAdd 1 (glMul lanes (glAdd w 2))) = 1 := by
        rw [hmod]; exact (glEq_canon_iff cmw h2lt).mpr hokDim.2
      rw [h1, h2] at hprod0; omega
    subst hr hh
    have hcmw0 : circuitMemsegWidth circ affsRev = { fst := 0, snd := 0 } := by
      unfold circuitMemsegWidth; dsimp only
      have hcfB : ((findMemsegCandW affsRev circ.nodeCount circ.lookups).fst == 0) = false := by
        simp [hcf]
      change (if (circ.prepHeight != 0 || circ.prepWidth != 0 ||
          decide (lcount ≤ 2) || decide (natListLen circ.zeros ≤ 3)) = true then _
        else if ((findMemsegCandW affsRev circ.nodeCount circ.lookups).fst == 0) = true then _
        else if (lcount != lanes + 2 || circ.mainWidth != 1 + lanes * (w + 2)) = true then _ else _) = _
      simp only [hgood, hcfB, hdimBad, Bool.false_eq_true, ↓reduceIte]
    rw [hcmw0]
    exact ⟨rfl, by simp [natV], canon_of_lt (n := 0) (by omega)⟩
  | other_other_other_n1 =>
    rename_i hmk elL elZ ezPh ezPw hm1 elt2 hm2 elt3 hm3 hne0 ecand hcfne segL
      haddW haddL hsubL ezL hmulStr hadd1 hsubMw ezMw hmulDim hmdne
      erpull ems0 hml1 ems1 hml2 ez0 ez1 hmz1 ez2 hmz2 ez3 hmz3 hmAll hr hmW hh _
    rw [hcv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl, rfl, -, rfl, -, rfl, rfl, rfl, -⟩ := hmk
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hpre elL elZ ezPh ezPw hm1 elt2 hm2 elt3 hm3
    have hgood : (circ.prepHeight != 0 || circ.prepWidth != 0 ||
        sysLookupListLen circ.lookups ≤ 2 || natListLen circ.zeros ≤ 3) = false := by
      cases hb : (circ.prepHeight != 0 || circ.prepWidth != 0 ||
        sysLookupListLen circ.lookups ≤ 2 || natListLen circ.zeros ≤ 3)
      · rfl
      · rw [hb] at hne0; exact (hne0 rfl).elim
    obtain ⟨rfl, et, hcw⟩ := find_memseg_cand_w_refines circ.lookups hnc16 hlen hav hlks hargs16 ecand
    obtain ⟨rfl, rfl⟩ := tuple2 et
    have hcf : (findMemsegCandW affsRev circ.nodeCount circ.lookups).fst ≠ 0 :=
      (bit_ne_zero_iff (findMemsegCandW_fst_le _ _ _)).mp hcfne
    set w := (findMemsegCandW affsRev circ.nodeCount circ.lookups).snd
    set lcount := sysLookupListLen circ.lookups
    have hlcC : Canon lcount := by rw [show lcount = (lookupsL circ.lookups).length from sysLookupListLen_eq_len _]; exact canon_of_lt16 hlklen16
    obtain ⟨rfl, hln1V⟩ := hsegLanes hcw hlcC segL
    set lanes := if lcount == 3 then 1 else romLanesOf w
    have hlanesLe : lanes ≤ 8 := by
      dsimp only [lanes]; split <;> [omega; exact romLanesOf_le_8 w]
    have hlanes1 : lanes = 1 :=
      (natV_eq_field_iff (canon_of_lt (by omega)) (canon_of_lt (by omega))).mp hln1V.symm
    rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl, natV_glAdd] at haddW; cases haddW
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, show (Value.field 2 : SourceValue F) = natV 2 by rfl] at haddL
    obtain rfl := byte_add_natV haddL
    rw [natV_glSub] at hsubL; cases hsubL
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezL
    rw [glIsZero_sub_eq_glEq] at hmulDim
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glMul'] at hmulStr; cases hmulStr
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at hadd1; cases hadd1
    rw [natV_glSub] at hsubMw; cases hsubMw
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezMw
    rw [glIsZero_sub_eq_glEq] at hmulDim
    obtain rfl := byte_mul_natV hmulDim
    have hprod1 : glEq lcount 3 * glEq circ.mainWidth (glAdd 1 (glMul 1 (glAdd w 2))) = 1 := by
      have hle := bit_mul_le_one (glEq_le_one lcount 3) (glEq_le_one circ.mainWidth (glAdd 1 (glMul 1 (glAdd w 2))))
      have hnz := (bit_ne_zero_iff hle).mp hmdne
      omega
    obtain ⟨hlcEq, hmwEq⟩ := bit_mul_eq_one (glEq_le_one _ _) hprod1
    have hlc3 : lcount = 3 := (glEq_canon_iff hlcC (canon_of_lt (by omega))).mp hlcEq
    -- Evaluate all 7 checks in the `lanes == 1` branch
    have hpl3 : ∀ lk ∈ lookupsL circ.lookups, 3 + lk.args.toL.length < p := by
      intro lk hm; have := harglen16 lk hm; rw [p_eq]; omega
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl,
      show (Value.field 2 : SourceValue F) = natV 2 by rfl,
      show (Value.field 3 : SourceValue F) = natV 3 by rfl] at erpull
    obtain ⟨rfl, rfl⟩ := has_lookup_rom_pull_refines circ.lookups hnc16 hlen
      (canon_of_lt (by omega)) hcw (canon_of_lt (by omega)) hpl3 hav hlks hlk16 erpull
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl,
      show (Value.field 1 : SourceValue F) = natV 1 by rfl,
      show (Value.field 2 : SourceValue F) = natV 2 by rfl] at ems0
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl,
      show (Value.field 2 : SourceValue F) = natV 2 by rfl] at ems1
    obtain ⟨rfl, rfl⟩ := has_lookup_memseg_refines circ.lookups hnc16 hlen
      (canon_of_lt (by omega)) (canon_of_lt (by omega)) (canon_of_lt (by omega))
      (canon_of_lt (by omega)) (fun h0 => (h0 rfl).elim) hav hlks hlk16 ems0
    obtain rfl := byte_mul_natV hml1
    obtain ⟨rfl, rfl⟩ := has_lookup_memseg_refines circ.lookups hnc16 hlen
      (canon_of_lt (by omega)) (canon_of_lt (by omega)) (canon_of_lt (by omega))
      (canon_of_lt (by omega)) (fun _ h1 => (h1 rfl).elim) hav hlks hlk16 ems1
    obtain rfl := byte_mul_natV hml2
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl,
      show (Value.field 1 : SourceValue F) = natV 1 by rfl] at ez0 ez1 ez2
    rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl,
      show (Value.field 1 : SourceValue F) = natV 1 by rfl] at ez3
    obtain ⟨rfl, rfl⟩ := has_zero_rom_eq_refines circ.zeros hnc16 hlen
      (canon_of_lt (by omega)) (canon_of_lt (by omega)) (canon_of_lt (by omega))
      hns hdag hav hzs hz16 ez0
    obtain ⟨rfl, rfl⟩ := has_zero_rom_eq_refines circ.zeros hnc16 hlen
      (canon_of_lt (by omega)) (canon_of_lt (by omega)) (canon_of_lt (by omega))
      hns hdag hav hzs hz16 ez1
    obtain rfl := byte_mul_natV hmz1
    obtain ⟨rfl, rfl⟩ := has_zero_rom_eq_refines circ.zeros hnc16 hlen
      (canon_of_lt (by omega)) (canon_of_lt (by omega)) (canon_of_lt (by omega))
      hns hdag hav hzs hz16 ez2
    obtain rfl := byte_mul_natV hmz2
    obtain ⟨rfl, rfl⟩ := has_zero_rom_eq_refines circ.zeros hnc16 hlen
      (canon_of_lt (by omega)) (canon_of_lt (by omega)) (canon_of_lt (by omega))
      hns hdag hav hzs hz16 ez3
    obtain rfl := byte_mul_natV hmz3
    obtain rfl := byte_mul_natV hmAll
    obtain rfl := byte_mul_natV hmW
    subst hr hh
    -- Case split on whether `w + 3 < p` (no wraparound) or `w + 3 ≥ p` (adversarial wraparound)!
    by_cases hw3 : w + 3 < p
    · have hmod : glAdd 1 (glMul 1 (glAdd w 2)) = 1 + 1 * (w + 2) := by
        unfold glAdd glMul; rw [glPrime_eq_p]
        rw [Nat.mod_eq_of_lt (show w + 2 < p by omega),
          Nat.mod_eq_of_lt (show 1 * (w + 2) < p by omega),
          Nat.mod_eq_of_lt (show 1 + 1 * (w + 2) < p by omega)]
      have hmw : circ.mainWidth = 1 + 1 * (w + 2) := by
        rw [hmod] at hmwEq
        exact (glEq_canon_iff cmw (show Canon (1 + 1 * (w + 2)) by unfold Canon; omega)).mp hmwEq
      have hglw2 : glAdd w 2 = w + 2 := by
        unfold glAdd; rw [glPrime_eq_p, Nat.mod_eq_of_lt (by omega)]
      -- Notice `hasLookupMemseg` with `lanes = 1` does not depend on `stride`!
      have hmsStr : ∀ ip, hasLookupMemseg affsRev circ.nodeCount circ.lookups ip 1 w 2 (glAdd w 2) 1 =
          hasLookupMemseg affsRev circ.nodeCount circ.lookups ip 1 w 2 (w + 2) 1 := by
        intro ip; rw [hglw2]
      rw [hmsStr 0, hmsStr 1]
      set b1 := hasLookupRomPull affsRev circ.nodeCount circ.lookups 0 w 2 0 3
      set b2 := hasLookupMemseg affsRev circ.nodeCount circ.lookups 0 1 w 2 (w + 2) 1
      set b3 := hasLookupMemseg affsRev circ.nodeCount circ.lookups 1 1 w 2 (w + 2) 1
      set b4 := hasZeroRomEq circ.nodes affsRev circ.nodeCount circ.zeros 0 1 1 0
      set b5 := hasZeroRomEq circ.nodes affsRev circ.nodeCount circ.zeros 0 0 1 0
      set b6 := hasZeroRomEq circ.nodes affsRev circ.nodeCount circ.zeros 1 1 1 0
      set b7 := hasZeroRomEq circ.nodes affsRev circ.nodeCount circ.zeros 2 1 2 1
      have hcmw : circuitMemsegWidth circ affsRev =
          if (b1 == 1 && b2 == 1 && b3 == 1) && (b4 == 1 && b5 == 1 && b6 == 1 && b7 == 1)
          then { fst := 1, snd := w } else { fst := 0, snd := 0 } := by
        unfold circuitMemsegWidth; dsimp only
        have hcfB : ((findMemsegCandW affsRev circ.nodeCount circ.lookups).fst == 0) = false := by
          simp [hcf]
        change (if (circ.prepHeight != 0 || circ.prepWidth != 0 ||
            decide (lcount ≤ 2) || decide (natListLen circ.zeros ≤ 3)) = true then _
          else if ((findMemsegCandW affsRev circ.nodeCount circ.lookups).fst == 0) = true then _
          else if (lcount != lanes + 2 || circ.mainWidth != 1 + lanes * (w + 2)) = true then _
          else if (lanes == 1) = true then _ else _) = _
        simp only [hgood, hcfB, Bool.false_eq_true, ↓reduceIte]
        rw [hlanes1, hlc3, hmw]; simp [b1, b2, b3, b4, b5, b6, b7, w]
      rw [hcmw]
      have hb1 : b1 ≤ 1 := hasLookupRomPull_le_one affsRev circ.nodeCount circ.lookups 0 w 2 0 3
      have hb2 : b2 ≤ 1 := hasLookupMemseg_le_one affsRev circ.nodeCount circ.lookups 0 1 w 2 (w + 2) 1
      have hb3 : b3 ≤ 1 := hasLookupMemseg_le_one affsRev circ.nodeCount circ.lookups 1 1 w 2 (w + 2) 1
      have hb4 : b4 ≤ 1 := hasZeroRomEq_le_one circ.nodes affsRev circ.nodeCount circ.zeros 0 1 1 0
      have hb5 : b5 ≤ 1 := hasZeroRomEq_le_one circ.nodes affsRev circ.nodeCount circ.zeros 0 0 1 0
      have hb6 : b6 ≤ 1 := hasZeroRomEq_le_one circ.nodes affsRev circ.nodeCount circ.zeros 1 1 1 0
      have hb7 : b7 ≤ 1 := hasZeroRomEq_le_one circ.nodes affsRev circ.nodeCount circ.zeros 2 1 2 1
      refine ⟨rfl, ?_, ?_⟩
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb1 with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb2 with e2 | e2 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb3 with e3 | e3 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb4 with e4 | e4 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb5 with e5 | e5 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb6 with e6 | e6 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb7 with e7 | e7 <;>
          simp [e1, e2, e3, e4, e5, e6, e7, natV]
      · split_ifs
        · exact hcw
        · exact canon_of_lt (n := 0) (by omega)
    · -- Adversarial wraparound: `w ≥ p - 3 ≥ 2^16`, so `hasLookupRomPull = 0` and `mainWidth ≠ w + 3`!
      have hmwNe : circ.mainWidth ≠ 1 + 1 * (w + 2) := by rw [p_eq] at hw3; omega
      have hrp0 : hasLookupRomPull affsRev circ.nodeCount circ.lookups 0 w 2 0 3 = 0 := by
        have haux : ∀ ls : SysLookupList, (∀ lk ∈ lookupsL ls, lk.args.toL.length < 2 ^ 16) →
            hasLookupRomPull affsRev circ.nodeCount ls 0 w 2 0 3 = 0 := by
          intro ls; induction ls with
          | nil => intro _; rfl
          | cons lk rest ih =>
            intro hlenL
            have hltL : lk.args.toL.length < 2 ^ 16 := hlenL lk (by simp [lookupsL])
            have hhit0 : romPullHit affsRev circ.nodeCount lk 0 w 2 0 3 ≠ 1 := by
              intro h1
              unfold romPullHit at h1
              split at h1
              · split at h1
                · rename_i a0 a1 a2 r3 heq
                  split at h1
                  · have hweq := romPayloadMatch_eq_one_imp_len affsRev circ.nodeCount w r3 3 h1
                    have : r3.toL.length < 2 ^ 16 := by simp [heq, NatList.toL] at hltL; omega
                    rw [p_eq] at hw3; omega
                  · omega
                · omega
              · omega
            change (if romPullHit affsRev circ.nodeCount lk 0 w 2 0 3 == 1 then 1
              else hasLookupRomPull affsRev circ.nodeCount rest 0 w 2 0 3) = 0
            simp only [hhit0, beq_iff_eq, ↓reduceIte]
            exact ih (fun lk' hm => hlenL lk' (by simp [lookupsL, hm]))
        exact haux circ.lookups harglen16
      have hcmw0 : circuitMemsegWidth circ affsRev = { fst := 0, snd := 0 } := by
        unfold circuitMemsegWidth; dsimp only
        have hcfB : ((findMemsegCandW affsRev circ.nodeCount circ.lookups).fst == 0) = false := by
          simp [hcf]
        change (if (circ.prepHeight != 0 || circ.prepWidth != 0 ||
            decide (lcount ≤ 2) || decide (natListLen circ.zeros ≤ 3)) = true then _
          else if ((findMemsegCandW affsRev circ.nodeCount circ.lookups).fst == 0) = true then _
          else if (lcount != lanes + 2 || circ.mainWidth != 1 + lanes * (w + 2)) = true then _ else _) = _
        simp only [hgood, hcfB, Bool.false_eq_true, ↓reduceIte]
        have hmwNe' : circ.mainWidth ≠ 1 + (w + 2) := by omega
        rw [hlanes1]; simp [hmwNe', w]
      rw [hrp0, hcmw0]
      exact ⟨rfl, by simp [natV], canon_of_lt (n := 0) (by omega)⟩
  | other_other_other_other =>
    rename_i hmk elL elZ ezPh ezPw hm1 elt2 hm2 elt3 hm3 hne0 ecand hcfne segL
      haddW haddL hsubL ezL hmulStr hadd1 hsubMw ezMw hmulDim hmdne hlnNe1
      ecvl ems0 hml1 ems1 hml2 hsubLn1 hmulLa haddLa ecvz ez1 hmz1 ez2 hmz2 hmAll hr hmW hh _
    rw [hcv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl, rfl, -, rfl, -, rfl, rfl, rfl, -⟩ := hmk
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hpre elL elZ ezPh ezPw hm1 elt2 hm2 elt3 hm3
    have hgood : (circ.prepHeight != 0 || circ.prepWidth != 0 ||
        sysLookupListLen circ.lookups ≤ 2 || natListLen circ.zeros ≤ 3) = false := by
      cases hb : (circ.prepHeight != 0 || circ.prepWidth != 0 ||
        sysLookupListLen circ.lookups ≤ 2 || natListLen circ.zeros ≤ 3)
      · rfl
      · rw [hb] at hne0; exact (hne0 rfl).elim
    obtain ⟨rfl, et, hcw⟩ := find_memseg_cand_w_refines circ.lookups hnc16 hlen hav hlks hargs16 ecand
    obtain ⟨rfl, rfl⟩ := tuple2 et
    have hcf : (findMemsegCandW affsRev circ.nodeCount circ.lookups).fst ≠ 0 :=
      (bit_ne_zero_iff (findMemsegCandW_fst_le _ _ _)).mp hcfne
    set w := (findMemsegCandW affsRev circ.nodeCount circ.lookups).snd
    set lcount := sysLookupListLen circ.lookups
    have hlcC : Canon lcount := by rw [show lcount = (lookupsL circ.lookups).length from sysLookupListLen_eq_len _]; exact canon_of_lt16 hlklen16
    obtain ⟨rfl, rfl⟩ := hsegLanes hcw hlcC segL
    set lanes := if lcount == 3 then 1 else romLanesOf w
    have hlanesLe : lanes ≤ 8 := by
      dsimp only [lanes]; split <;> [omega; exact romLanesOf_le_8 w]
    have hlanesC : Canon lanes := canon_of_lt (by omega)
    have hlanesNe1 : lanes ≠ 1 := fun e => hlnNe1 (by rw [e]; rfl)
    -- Since `lanes ≠ 1`, we MUST have `lcount ≠ 3` and `romLanesOf w ≠ 1`, so `w ≤ 12` and `lanes ∈ {4, 8}`!
    have hromNe1 : romLanesOf w ≠ 1 := by
      intro e; apply hlanesNe1; dsimp only [lanes]; split <;> [rfl; exact e]
    obtain ⟨hw12, hrom48⟩ := romLanesOf_ne_one_imp hromNe1
    have hlanesPos : 1 < lanes := by
      dsimp only [lanes]; split
      · exfalso; exact hlanesNe1 (by simp [lanes, *])
      · omega
    have hstride : glAdd w 2 = w + 2 := by
      unfold glAdd; rw [glPrime_eq_p, Nat.mod_eq_of_lt (by rw [p_eq]; omega)]
    rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl, natV_glAdd, hstride] at haddW; cases haddW
    rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl] at haddL
    obtain rfl := byte_add_natV haddL
    rw [natV_glSub] at hsubL; cases hsubL
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezL
    rw [glIsZero_sub_eq_glEq] at hmulDim
    obtain rfl := byte_mul_natV hmulStr
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at hadd1
    obtain rfl := byte_add_natV hadd1
    rw [natV_glSub] at hsubMw; cases hsubMw
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezMw
    rw [glIsZero_sub_eq_glEq] at hmulDim
    obtain rfl := byte_mul_natV hmulDim
    have hprod1 : glEq lcount (lanes + 2) * glEq circ.mainWidth (1 + lanes * (w + 2)) = 1 := by
      have hle := bit_mul_le_one (glEq_le_one lcount (lanes + 2)) (glEq_le_one circ.mainWidth (1 + lanes * (w + 2)))
      have hnz := (bit_ne_zero_iff hle).mp hmdne
      omega
    obtain ⟨hlcEq, hmwEq⟩ := bit_mul_eq_one (glEq_le_one _ _) hprod1
    have hbound1 : 3 + lanes * (w + 2) + 2 ^ 16 < p := by
      have : lanes * (w + 2) ≤ 8 * 14 := Nat.mul_le_mul hlanesLe (by omega)
      rw [p_eq]; omega
    have hbound2 : 2 + lanes * (w + 2) < p := by omega
    have hlcDim : lcount = lanes + 2 := (glEq_canon_iff hlcC (canon_of_lt (by omega))).mp hlcEq
    have hmwDim : circ.mainWidth = 1 + lanes * (w + 2) :=
      (glEq_canon_iff cmw (show Canon (1 + lanes * (w + 2)) by unfold Canon; omega)).mp hmwEq
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at ecvl
    obtain ⟨rfl, rfl⟩ := check_vec_rom_lookups_refines lanes (by omega) hnc16 hlen hcw hlanesC
      hbound1 hav hlks harglen16 hlk16 ecvl
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl,
      show (Value.field 2 : SourceValue F) = natV 2 by rfl] at ems0
    obtain ⟨rfl, rfl⟩ := has_lookup_memseg_refines circ.lookups hnc16 hlen
      (canon_of_lt (by omega)) (canon_of_lt (by omega)) (canon_of_lt (by omega)) hlanesC
      (fun _ _ => hbound2) hav hlks hlk16 ems0
    obtain rfl := byte_mul_natV hml1
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl,
      show (Value.field 2 : SourceValue F) = natV 2 by rfl,
      show (Value.field 0 : SourceValue F) = natV 0 by rfl] at ems1
    obtain ⟨rfl, rfl⟩ := has_lookup_memseg_refines circ.lookups hnc16 hlen
      (canon_of_lt (by omega)) (canon_of_lt (by omega)) (canon_of_lt (by omega)) hlanesC
      (fun _ _ => hbound2) hav hlks hlk16 ems1
    obtain rfl := byte_mul_natV hml2
    have hsubLn : evalBinOp .sub (natV lanes : SourceValue F) (.field 1) = .ok (natV (lanes - 1)) := by
      have : lanes = (lanes - 1) + 1 := by omega
      conv_lhs => rw [this]
      simp [natV, sub_field]
    rw [hsubLn] at hsubLn1; cases hsubLn1
    obtain rfl := byte_mul_natV hmulLa
    rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl] at haddLa
    obtain rfl := byte_add_natV haddLa
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at ecvz
    obtain ⟨rfl, rfl⟩ := check_vec_rom_zeros_refines lanes (by omega) hnc16 hlen hlanesC
      hbound2 hns hdag hav hzs hz16 ecvz
    have hlastC : Canon (2 + (lanes - 1) * (w + 2)) := by
      have : (lanes - 1) * (w + 2) ≤ lanes * (w + 2) := Nat.mul_le_mul_right _ (by omega)
      unfold Canon; omega
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl,
      show (Value.field 2 : SourceValue F) = natV 2 by rfl,
      show (Value.field 0 : SourceValue F) = natV 0 by rfl] at ez1
    obtain ⟨rfl, rfl⟩ := has_zero_rom_eq_refines circ.zeros hnc16 hlen
      (canon_of_lt (by omega)) (canon_of_lt (by omega)) hlastC hns hdag hav hzs hz16 ez1
    obtain rfl := byte_mul_natV hmz1
    rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl,
      show (Value.field 0 : SourceValue F) = natV 0 by rfl] at ez2
    obtain ⟨rfl, rfl⟩ := has_zero_rom_eq_refines circ.zeros hnc16 hlen
      (canon_of_lt (by omega)) (canon_of_lt (by omega)) (canon_of_lt (by omega))
      hns hdag hav hzs hz16 ez2
    obtain rfl := byte_mul_natV hmz2
    obtain rfl := byte_mul_natV hmAll
    obtain rfl := byte_mul_natV hmW
    subst hr hh
    set b1 := checkVecRomLookups affsRev circ.nodeCount circ.lookups w (w + 2) 0 lanes
    set b2 := hasLookupMemseg affsRev circ.nodeCount circ.lookups 0 2 w 0 (w + 2) lanes
    set b3 := hasLookupMemseg affsRev circ.nodeCount circ.lookups 1 2 w 0 (w + 2) lanes
    set b4 := checkVecRomZeros circ.nodes affsRev circ.nodeCount circ.zeros (w + 2) 0 lanes
    set b5 := hasZeroRomEq circ.nodes affsRev circ.nodeCount circ.zeros 1 2 (2 + (lanes - 1) * (w + 2)) 0
    set b6 := hasZeroRomEq circ.nodes affsRev circ.nodeCount circ.zeros 2 2 0 lanes
    have hcmw : circuitMemsegWidth circ affsRev =
        if (b1 == 1 && b2 == 1 && b3 == 1) && (b4 == 1 && b5 == 1 && b6 == 1)
        then { fst := 1, snd := w } else { fst := 0, snd := 0 } := by
      unfold circuitMemsegWidth; dsimp only
      have hcfB : ((findMemsegCandW affsRev circ.nodeCount circ.lookups).fst == 0) = false := by
        simp [hcf]
      change (if (circ.prepHeight != 0 || circ.prepWidth != 0 ||
          decide (lcount ≤ 2) || decide (natListLen circ.zeros ≤ 3)) = true then _
        else if ((findMemsegCandW affsRev circ.nodeCount circ.lookups).fst == 0) = true then _
        else if (lcount != lanes + 2 || circ.mainWidth != 1 + lanes * (w + 2)) = true then _
        else if (lanes == 1) = true then _ else _) = _
      simp only [hgood, hcfB, Bool.false_eq_true, ↓reduceIte]
      simp only [hlcDim, hmwDim, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        beq_iff_eq, hlanesNe1]
      simp [b1, b2, b3, b4, b5, b6, w, lanes, lcount]
    rw [hcmw]
    have hb1 : b1 ≤ 1 := checkVecRomLookups_le_one affsRev circ.nodeCount circ.lookups w (w + 2) 0 lanes
    have hb2 : b2 ≤ 1 := hasLookupMemseg_le_one affsRev circ.nodeCount circ.lookups 0 2 w 0 (w + 2) lanes
    have hb3 : b3 ≤ 1 := hasLookupMemseg_le_one affsRev circ.nodeCount circ.lookups 1 2 w 0 (w + 2) lanes
    have hb4 : b4 ≤ 1 := checkVecRomZeros_le_one circ.nodes affsRev circ.nodeCount circ.zeros (w + 2) 0 lanes
    have hb5 : b5 ≤ 1 := hasZeroRomEq_le_one circ.nodes affsRev circ.nodeCount circ.zeros 1 2 (2 + (lanes - 1) * (w + 2)) 0
    have hb6 : b6 ≤ 1 := hasZeroRomEq_le_one circ.nodes affsRev circ.nodeCount circ.zeros 2 2 0 lanes
    refine ⟨rfl, ?_, ?_⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb1 with e1 | e1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb2 with e2 | e2 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb3 with e3 | e3 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb4 with e4 | e4 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb5 with e5 | e5 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb6 with e6 | e6 <;>
        simp [e1, e2, e3, e4, e5, e6, natV]
    · split_ifs
      · exact hcw
      · exact canon_of_lt (n := 0) (by omega)

/-! ## `system_rom_widths` -/

private def circuitRomWidthStep (c : SysCircuit) : NatPair :=
  match c.lookups with
  | .nil => { fst := 0, snd := 0 }
  | .cons _ _ => circuitMemsegWidth c (buildAffs c.nodes .nil 0)

private theorem circuitRomWidthStep_fst_le (c : SysCircuit) : (circuitRomWidthStep c).fst ≤ 1 := by
  unfold circuitRomWidthStep; split
  · simp
  · exact circuitMemsegWidth_fst_le _ _

private theorem system_rom_widths_seg_refines {c : SysCircuit}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 restv x_cs r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hok : CircuitOk c)
    (hcc : RepSysCircuit h c (.construct "SystemDeserialize::SysCircuit" "Mk"
      [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]))
    (seg : MultiStarkSource.Aggregate.Obs.«StarkVerifier::system_rom_widths».Seg_ilgdzenv
      a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
      (.construct "SystemDeserialize::SysCircuit" "Mk" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9])
      restv x_cs h r h' cs) :
    Heap.Extends h h' ∧ r = .tuple [natV (circuitRomWidthStep c).fst,
      natV (circuitRomWidthStep c).snd] ∧ Canon (circuitRomWidthStep c).snd := by
  have hcc0 := hcc
  obtain ⟨nv, zv, lv, hv, _, _, _, _, _, _, _, hns, -, hlks⟩ := hcc
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv
  cases seg with
  | Nil =>
    rename_i ld hr hh _
    have hnil := lkL_nil hlks ld
    exact ⟨hh ▸ Heap.Extends.refl h, by rw [hr]; simp [circuitRomWidthStep, hnil, natV],
      by simp only [circuitRomWidthStep, hnil]; exact canon_of_lt (n := 0) (by omega)⟩
  | other =>
    rename_i ld hne hm1 eba ecmw _
    obtain ⟨lk0, restL, hlkEq⟩ := lkL_not_nil hlks ld hne
    subst hm1
    have ext0 := Heap.Extends.snoc h (.construct «Lists::Node<StarkVerifier::OptAff>» "Nil" [])
    have hnil : RepOptAffList (h ++ [.construct «Lists::Node<StarkVerifier::OptAff>» "Nil" []])
        .nil (.ptr (.enum «Lists::Node<StarkVerifier::OptAff>») h.length) :=
      repList_store_nil h
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eba
    have hlenN : 0 + (sysNodesL c.nodes).length < 2 ^ 16 := by
      rw [hok.1.2.1]; have := hok.1.1; omega
    obtain ⟨ext1, haffs⟩ := build_affs_refines c.nodes hlenN rfl
      (repSysNodes_mono ext0 hns) hok.1.2.2.1 hnil eba
    have haffLen : (optAffsL (buildAffs c.nodes .nil 0)).length = c.nodeCount := by
      rw [buildAffs_len, hok.1.2.1]; simp [optAffsL]
    obtain ⟨rfl, hr, hcw⟩ := circuit_memseg_width_refines hok haffLen
      (repSysCircuit_mono (ext0.trans ext1) hcc0) haffs ecmw
    refine ⟨ext0.trans ext1, ?_, ?_⟩
    · simpa [circuitRomWidthStep, hlkEq] using hr
    · simpa [circuitRomWidthStep, hlkEq] using hcw

/-- **`StarkVerifier::system_rom_widths(circuits)`** holds `systemRomWidths circuits`, in an
extension of the heap. -/
theorem system_rom_widths_refines (C : SysCircuitList) : ∀ {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, RepSysCircuits h C v → (∀ c ∈ circuitsL C, CircuitOk c) →
    ObsFn W "StarkVerifier::system_rom_widths" [v] h r h' cs →
    Heap.Extends h h' ∧ RepNatList h' (systemRomWidths C) r := by
  induction C with
  | nil =>
    intro v r h h' cs hc _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::system_rom_widths».obs ob with
    | Nil =>
      rename_i _ hr hh _
      subst hr hh
      exact ⟨Heap.Extends.snoc _ _, by simpa [systemRomWidths] using natL_store_nil h⟩
    | Cons_n1_n1 => rename_i ld _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := circL_cons hc ld; cases he
    | Cons_n1_other => rename_i ld _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := circL_cons hc ld; cases he
    | Cons_other => rename_i ld _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := circL_cons hc ld; cases he
  | cons c0 rest0 ih =>
    intro v r h h' cs hc hok ob
    have hok0 : CircuitOk c0 := hok c0 (by simp [circuitsL])
    have hokR : ∀ c ∈ circuitsL rest0, CircuitOk c := fun c hm => hok c (by simp [circuitsL, hm])
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::system_rom_widths».obs ob with
    | Nil => rename_i ld _ _ _; cases circL_nil hc ld
    | Cons_n1_n1 =>
      rename_i ld seg e2 e3 hr hh _
      obtain ⟨c, rest, he, hcc, hrest⟩ := circL_cons hc ld; cases he
      obtain ⟨ext1, e, hcw⟩ := system_rom_widths_seg_refines hok0 hcc seg
      obtain ⟨e0, rfl⟩ := tuple2 e
      have h1 : (circuitRomWidthStep c0).fst = 1 :=
        (bit_eq_one_iff (circuitRomWidthStep_fst_le c0)).mp e0.symm
      obtain ⟨ext2, htail⟩ := ih (repSysCircuits_mono ext1 hrest) hokR e2
      obtain ⟨rfl, e3'⟩ := field_in_list_refines _ hcw htail e3
      have hin : natInList (systemRomWidths rest0) (circuitRomWidthStep c0).snd = 1 :=
        (bit_eq_one_iff (natInList_le_one _ _)).mp e3'.symm
      subst hr hh
      refine ⟨ext1.trans ext2, ?_⟩
      change RepNatList _ (if (circuitRomWidthStep c0).fst == 1 then
        if natInList (systemRomWidths rest0) (circuitRomWidthStep c0).snd == 1 then
          systemRomWidths rest0
        else .cons (circuitRomWidthStep c0).snd (systemRomWidths rest0)
        else systemRomWidths rest0) _
      simpa [h1, hin] using htail
    | Cons_n1_other =>
      rename_i ld seg e2 e3 hne hr hh _
      obtain ⟨c, rest, he, hcc, hrest⟩ := circL_cons hc ld; cases he
      obtain ⟨ext1, e, hcw⟩ := system_rom_widths_seg_refines hok0 hcc seg
      obtain ⟨e0, rfl⟩ := tuple2 e
      have h1 : (circuitRomWidthStep c0).fst = 1 :=
        (bit_eq_one_iff (circuitRomWidthStep_fst_le c0)).mp e0.symm
      obtain ⟨ext2, htail⟩ := ih (repSysCircuits_mono ext1 hrest) hokR e2
      obtain ⟨rfl, rfl⟩ := field_in_list_refines _ hcw htail e3
      have hin : natInList (systemRomWidths rest0) (circuitRomWidthStep c0).snd ≠ 1 :=
        (bit_ne_one_iff (natInList_le_one _ _)).mp hne
      subst hr hh
      refine ⟨(ext1.trans ext2).trans (Heap.Extends.snoc _ _), ?_⟩
      change RepNatList _ (if (circuitRomWidthStep c0).fst == 1 then
        if natInList (systemRomWidths rest0) (circuitRomWidthStep c0).snd == 1 then
          systemRomWidths rest0
        else .cons (circuitRomWidthStep c0).snd (systemRomWidths rest0)
        else systemRomWidths rest0) _
      simpa [h1, hin] using natL_store_cons hcw htail
    | Cons_other =>
      rename_i ld seg e2 hne hr hh _
      obtain ⟨c, rest, he, hcc, hrest⟩ := circL_cons hc ld; cases he
      obtain ⟨ext1, e, -⟩ := system_rom_widths_seg_refines hok0 hcc seg
      obtain ⟨rfl, rfl⟩ := tuple2 e
      have h1 : (circuitRomWidthStep c0).fst ≠ 1 :=
        (bit_ne_one_iff (circuitRomWidthStep_fst_le c0)).mp hne
      obtain ⟨ext2, htail⟩ := ih (repSysCircuits_mono ext1 hrest) hokR e2
      subst hr hh
      refine ⟨ext1.trans ext2, ?_⟩
      change RepNatList _ (if (circuitRomWidthStep c0).fst == 1 then
        if natInList (systemRomWidths rest0) (circuitRomWidthStep c0).snd == 1 then
          systemRomWidths rest0
        else .cons (circuitRomWidthStep c0).snd (systemRomWidths rest0)
        else systemRomWidths rest0) _
      simpa [h1] using htail

/-! ## `assert_closure_widths_loop`, `assert_closure_widths_ok` -/

theorem glValBytes_lt (x : U64Bytes) : glValBytes x < p := by
  rw [CompressWrapSpec.glValBytes_eq_mod, CompressWrapSpec.glPrime_val]
  exact Nat.mod_lt _ (by decide)

theorem natV_glValBytes (x : U64Bytes) :
    (natV (u64Nat x) : SourceValue F) = natV (glValBytes x) := by
  rw [CompressWrapSpec.glValBytes_eq_mod, CompressWrapSpec.glPrime_val, u64BytesToNat_eq]
  simp only [natV, Value.field.injEq]
  exact (ZMod.natCast_mod _ _).symm

/-- **`StarkVerifier::assert_closure_widths_loop(ms, rom_widths, pairs)`** returns the pair count
`assertClosureWidthsLoop` returns, and the mirror accepts. -/
theorem assert_closure_widths_loop_le (n : Nat) : ∀ (ms : BatchMessageList) {rw : NatList}
    {k : Nat} {mv wv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    (messagesL ms).length ≤ n → RepMessages h ms mv → RepNatList h rw wv →
    k + (messagesL ms).length < p →
    ObsFn W "StarkVerifier::assert_closure_widths_loop" [mv, wv, natV k] h r h' cs →
    h' = h ∧ (assertClosureWidthsLoop ms rw k).fst = 1 ∧
      r = natV (assertClosureWidthsLoop ms rw k).snd ∧
      (assertClosureWidthsLoop ms rw k).snd ≤ k + (messagesL ms).length := by
  induction n with
  | zero =>
    intro ms rw k mv wv r h h' cs hn hm hw hk ob
    cases ms with
    | cons _ _ => simp [messagesL] at hn
    | nil =>
      rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_closure_widths_loop».obs ob with
        ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, -⟩
      · subst hr
        exact ⟨hh, by simp [assertClosureWidthsLoop], by simp [assertClosureWidthsLoop],
          by simp [assertClosureWidthsLoop]⟩
      · obtain ⟨_, _, he, -⟩ := msgL_cons hm ld
        cases he
  | succ n ih =>
    intro ms rw k mv wv r h h' cs hn hm hw hk ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_closure_widths_loop».obs ob with
      ⟨ld, hr, hh, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, ld2, tl, gv, fil, hfil, hadd,
        rec, -⟩
    · obtain rfl := msgL_nil hm ld
      subst hr
      exact ⟨hh, by simp [assertClosureWidthsLoop], by simp [assertClosureWidthsLoop],
        by simp [assertClosureWidthsLoop]⟩
    · obtain ⟨pull, ms1, rfl, ⟨pav, hpv, hpargs, -⟩, hm1⟩ := msgL_cons hm ld
      obtain ⟨rfl, rfl⟩ := obtain_mk hpv
      obtain ⟨push, ms2, rfl, -, hm2⟩ := msgL_cons hm1 ld2
      obtain ⟨rfl, pc, pw, pa, hpa, -, opw, -, hpt⟩ := three_limbs_refines hpargs tl
      obtain ⟨rfl, rfl, rfl⟩ := tuple3 hpt
      obtain ⟨rfl, rfl⟩ := gl_val_nat opw gv
      rw [natV_glValBytes] at fil
      obtain ⟨rfl, rfl⟩ := field_in_list_refines _ (glValBytes_lt pw) hw fil
      have hin : natInList rw (glValBytes pw) = 1 :=
        natCast_inj (canon_of_lt (by have := natInList_le_one rw (glValBytes pw); omega))
          (canon_of_lt (by omega)) (by simpa using Value.field.inj hfil)
      simp only [natV] at hadd
      rw [add_field] at hadd
      cases hadd
      have hrec : (Value.field ((k : F) + 1) : SourceValue F) = natV (k + 1) := by simp [natV]
      rw [hrec] at rec
      have hlen : (messagesL ms2).length ≤ n := by
        simp [messagesL] at hn
        omega
      have hk' : k + 1 + (messagesL ms2).length < p := by
        simp [messagesL] at hk
        omega
      obtain ⟨hh, h1, hr, hle⟩ := ih ms2 hlen hm2 hw hk' rec
      have hmir : assertClosureWidthsLoop (.cons pull (.cons push ms2)) rw k =
          assertClosureWidthsLoop ms2 rw (k + 1) := by
        rw [assertClosureWidthsLoop]
        simp only [hpa]
        simp [hin]
      rw [hmir]
      refine ⟨hh, h1, hr, ?_⟩
      simp [messagesL]
      omega

/-- **`StarkVerifier::assert_closure_widths_ok(circuits, headers, ms)`** returns `1` and the mirror's
check `closureWidthsOk` accepts. -/
theorem assert_closure_widths_ok_refines {C : SysCircuitList} {H : ShardHeaderList}
    {M : BatchMessageList} {cv hv mv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hc : RepSysCircuits h C cv) (hok : ∀ c ∈ circuitsL C, CircuitOk c)
    (hh : RepHeaders h H hv) (hm : RepMessages h M mv)
    (hmw : (messagesL M).length < 2 ^ 56)
    (ob : ObsFn W "StarkVerifier::assert_closure_widths_ok" [cv, hv, mv] h r h' cs) :
    r = .field 1 ∧ closureWidthsOk C H M = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, srw, loop, lenh, lenw, hmul, hadd,
    lt, hlt, hr, -, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_closure_widths_ok».obs ob
  obtain ⟨ext, hrw⟩ := system_rom_widths_refines C hc hok srw
  rw [show (Value.field 0 : SourceValue F) = natV 0 by simp [natV]] at loop
  obtain ⟨rfl, h1, rfl, hle⟩ := assert_closure_widths_loop_le _ M (le_refl _)
    (repMessages_mono ext hm) hrw (by simp; rw [p_eq]; omega) loop
  rw [headerLength_name] at lenh
  obtain ⟨rfl, rfl⟩ := listLength_obs _ (repHeaders_mono ext hh) lenh
  rw [fieldLength_name] at lenw
  obtain ⟨rfl, rfl⟩ := listLength_obs _ hrw lenw
  rw [mul_field] at hmul
  cases hmul
  rw [add_field] at hadd
  cases hadd
  obtain ⟨-, -, rfl, -⟩ := less_than_fields lt.erase
  refine ⟨hr, ?_⟩
  have hs := flag_one hlt
  have hkc : Canon (assertClosureWidthsLoop M (systemRomWidths C) 0).snd :=
    canon_of_lt (by omega)
  rw [val_natCast hkc] at hs
  have e : ((headersL H).length : F) * (((systemRomWidths C).toL.length : Nat) : F) + 1 =
      (((headersL H).length * (systemRomWidths C).toL.length + 1 : Nat) : F) := by simp
  rw [e, ZMod.val_natCast] at hs
  have hk2 := lt_of_lt_of_le hs (Nat.mod_le _ _)
  unfold closureWidthsOk
  simp only [h1, shardHeaderListLen_eq, natListLen_toL]
  have : ¬ ((assertClosureWidthsLoop M (systemRomWidths C) 0).snd >
      (headersL H).length * (systemRomWidths C).toL.length) := by omega
  simp [this]

/-- **The closure-widths leaf** (`ClosureWidthsLeaf`). -/
theorem closureWidthsLeaf : ClosureWidthsLeaf := by
  intro S H M cv hv mv r h h' cs hc hSok hh _ hm hmw ob _
  exact ⟨ob.heap_extends, fun _ =>
    (assert_closure_widths_ok_refines hc hSok.circuitOk hh hm hmw.1 ob).2⟩

end Refine.StarkVerifier
