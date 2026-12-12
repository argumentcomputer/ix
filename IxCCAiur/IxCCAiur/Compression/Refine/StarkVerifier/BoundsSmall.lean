import IxCCAiur.Compression.Refine.StarkVerifier.BoundsMsg
import IxCCAiur.Compression.Refine.StarkVerifier.BoundsWidths

/-! # Small checks of the shard verifier (`Refine.StarkVerifier.BoundsSmall`)

`StarkVerifier::assert_same_u8s`, `assert_u64s_zero`, `claims_acc`, `select_active_circuits` and
`select_active_prep` against the mirror.

`select_active_circuits(circuits, active)` returns the empty list once `circuits` is exhausted,
whatever remains of `active`, where the mirror's `selectActiveCircuits` rejects a longer `active`
list (likewise `select_active_prep`). Its caller `verify_shard` asserts
`Lists::length(active) = Lists::length(circuits)` first, and the key's fixed-trace indices are one
per circuit (`SysOk`); the lemmas take the equal lengths as hypotheses. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs.Names
open Aiur.Library.List (RepList nodeEnumName)

/-! ## `assert_same_u8s` -/

/-- **`StarkVerifier::assert_same_u8s(a, b)`** returns `1` and the byte lists are equal. -/
theorem assert_same_u8s_refines (a : NatList) : ∀ {b : NatList} {av bv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, RepNatList h a av → RepNatList h b bv →
    ObsFn W "StarkVerifier::assert_same_u8s" [av, bv] h r h' cs →
    h' = h ∧ r = .field 1 ∧ assertSameNatList a b = 1 := by
  induction a with
  | nil =>
    intro b av bv r h h' cs ha hb ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_same_u8s».obs ob with
      ⟨lda, ldb, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, lda, -⟩
    · cases natL_nil hb ldb
      exact ⟨hh, hr, rfl⟩
    · obtain ⟨n, l', he, -⟩ := natL_cons ha lda
      cases he
  | cons n a' ih =>
    intro b av bv r h h' cs ha hb ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_same_u8s».obs ob with
      ⟨lda, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, lda, ldb, t1, t2, hxy, ob1, -⟩
    · cases natL_nil ha lda
    · obtain ⟨n2, a2, he, rfl, hc, ha2⟩ := natL_cons ha lda
      cases he
      obtain ⟨m, b', rfl, rfl, hm, hb'⟩ := natL_cons hb ldb
      obtain ⟨rfl, rfl⟩ := u8_to_field t1.erase
      obtain ⟨rfl, rfl⟩ := u8_to_field t2.erase
      have hnm : n = m := natV_inj hc hm hxy
      subst hnm
      obtain ⟨hh, hr, hs⟩ := ih ha2 hb' ob1
      exact ⟨hh, hr, by simp [assertSameNatList, hs]⟩

/-! ## `assert_u64s_zero` -/

/-- **`StarkVerifier::assert_u64s_zero(ws)`** is `1` exactly when every word is zero. -/
theorem assert_u64s_zero_refines (ws : U64List) : ∀ {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, RepU64List h ws v →
    ObsFn W "StarkVerifier::assert_u64s_zero" [v] h r h' cs →
    h' = h ∧ r = natV (if ∀ w ∈ ws.toL, u64Nat w = 0 then 1 else 0) := by
  induction ws with
  | nil =>
    intro v r h h' cs hl ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_u64s_zero».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, ld, -⟩
    · exact ⟨hh, by simp [hr, U64List.toL, natV]⟩
    · obtain ⟨_, _, he, -⟩ := u64L_cons hl ld
      cases he
  | cons w0 rest0 ih =>
    intro v r h h' cs hl ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_u64s_zero».obs ob with
      ⟨ld, -⟩ | ⟨_, _, _, _, _, _, _, ld, isz, rec, mul, -⟩
    · cases u64L_nil hl ld
    · obtain ⟨w, l', he, rfl, hw, hl'⟩ := u64L_cons hl ld
      cases he
      obtain ⟨rfl, rfl⟩ := u64_is_zero hw isz.erase
      obtain ⟨rfl, rfl⟩ := ih hl' rec
      simp only [natV] at mul
      rw [mul_field] at mul
      cases mul
      refine ⟨rfl, ?_⟩
      by_cases h0 : u64Nat w0 = 0 <;> by_cases hr : ∀ w ∈ rest0.toL, u64Nat w = 0 <;>
        simp [h0, hr, U64List.toL, natV]

/-! ## `claims_acc` -/

/-- A derivation of `StarkVerifier::fingerprint_vals` asserts that every value is below `p`. -/
theorem fingerprint_vals_allLtP (vals : U64List) : ∀ {fch : ExtGl} {vv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, RepU64List h vals vv →
    ObsFn W "StarkVerifier::fingerprint_vals" [extV fch, vv] h r h' cs →
    u64ListAllLtP vals = 1 := by
  induction vals with
  | nil => intro _ _ _ _ _ _ _ _; simp [u64ListAllLtP]
  | cons v0 rest0 ih =>
    intro fch vv r h h' cs hl ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::fingerprint_vals».obs ob with
      ⟨ld, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, glt, hglt, gv, rec, -⟩
    · cases u64L_nil hl ld
    · obtain ⟨w, l', he, rfl, hw, hl'⟩ := u64L_cons hl ld
      cases he
      obtain ⟨rfl, hlt, -⟩ := lt_p_of_gl hw glt hglt
      obtain ⟨rfl, rfl⟩ := gl_val_nat hw gv
      have := ih hl' rec
      simp [u64ListAllLtP, hlt, this]

/-- **`StarkVerifier::claims_acc(acc, claims, β, γ)`** is `claimsAcc acc claims β γ`, which
accepts. -/
theorem claims_acc_refines (cl : U64ListList) : ∀ {acc lch fch : ExtGl}
    {cv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}, ExtOk acc → ExtOk lch →
    ExtOk fch → RepU64ListList h cl cv →
    ObsFn W "StarkVerifier::claims_acc" [extV acc, cv, extV lch, extV fch] h r h' cs →
    h' = h ∧ (claimsAcc acc cl lch fch).ok = 1 ∧ r = extV (claimsAcc acc cl lch fch).lastAcc ∧
      ExtOk (claimsAcc acc cl lch fch).lastAcc := by
  induction cl with
  | nil =>
    intro acc lch fch cv r h h' cs hacc _ _ hc ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::claims_acc».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, -⟩
    · subst hr
      exact ⟨hh, by simp [claimsAcc], by simp [claimsAcc], by simpa [claimsAcc] using hacc⟩
    · obtain ⟨_, _, he, -⟩ := u64LL_cons hc ld
      cases he
  | cons c0 rest0 ih =>
    intro acc lch fch cv r h h' cs hacc hl hf hc ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::claims_acc».obs ob with
      ⟨ld, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, fp, add1, inv, add2, rec, -⟩
    · cases u64LL_nil hc ld
    · obtain ⟨c, cl1, he, hcv, hc1⟩ := u64LL_cons hc ld
      cases he
      have hlt := fingerprint_vals_allLtP _ hcv fp
      obtain ⟨rfl, rfl, hfpok⟩ := fingerprint_vals_refines_b _ hf hcv fp
      obtain ⟨rfl, ha1⟩ := Refine.Pcs.eg3_add_refines add1.erase
      rw [ha1.1] at inv
      obtain ⟨hnz, rfl, hi⟩ := Refine.Pcs.eg3_inv_nonzero_refines inv.erase
      rw [hi.1] at add2
      obtain ⟨rfl, ha2⟩ := Refine.Pcs.eg3_add_refines add2.erase
      rw [ha2.1] at rec
      obtain ⟨hh, hok, hr, hrok⟩ := ih (Refine.Pcs.extAdd_ok _ _) hl hf hc1 rec
      have hz : extIsZero (extAdd lch (fingerprintVals fch c0)) ≠ 1 := by omega
      refine ⟨hh, ?_, ?_, ?_⟩
      · simpa [claimsAcc, hlt, hz] using hok
      · simpa [claimsAcc, hlt, hz] using hr
      · simpa [claimsAcc, hlt, hz] using hrok

/-! ## `select_active_circuits` and `select_active_prep` -/

theorem circL_store_nil (h : Heap F) :
    RepSysCircuits (h ++ [.construct «Lists::Node<SystemDeserialize::SysCircuit>» "Nil" []]) .nil
      (.ptr (.enum «Lists::Node<SystemDeserialize::SysCircuit>») h.length) := by
  unfold RepSysCircuits
  rw [circuitNodeEnum_eq']
  exact .nil (by simp)

theorem circL_store_cons {h : Heap F} {c : SysCircuit} {l : SysCircuitList} {x p : SourceValue F}
    (hc : RepSysCircuit h c x) (hl : RepSysCircuits h l p) :
    RepSysCircuits (h ++ [.construct «Lists::Node<SystemDeserialize::SysCircuit>» "Cons" [x, p]])
      (.cons c l) (.ptr (.enum «Lists::Node<SystemDeserialize::SysCircuit>») h.length) := by
  have ext := Heap.Extends.snoc h
    (.construct «Lists::Node<SystemDeserialize::SysCircuit>» "Cons" [x, p])
  have hl' := repSysCircuits_mono ext hl
  have hc' := repSysCircuit_mono ext hc
  unfold RepSysCircuits at hl' ⊢
  rw [circuitNodeEnum_eq'] at hl' ⊢
  exact .cons (by simp) hc' hl'

/-- **`StarkVerifier::select_active_circuits(circuits, active)`** is `selectActiveCircuits`,
which accepts, for an activation list as long as the circuit list. -/
theorem select_active_circuits_refines (C : SysCircuitList) : ∀ {A : NatList}
    {cv av r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepSysCircuits h C cv → RepNatList h A av → A.toL.length = (circuitsL C).length →
    ObsFn W "StarkVerifier::select_active_circuits" [cv, av] h r h' cs →
    Heap.Extends h h' ∧ (selectActiveCircuits C A).ok = 1 ∧
      RepSysCircuits h' (selectActiveCircuits C A).circuits r := by
  induction C with
  | nil =>
    intro A cv av r h h' cs hc ha hlen ob
    cases A with
    | cons _ _ => simp [NatList.toL, circuitsL] at hlen
    | nil =>
      rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::select_active_circuits».obs ob with
        ⟨ld, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ld, -⟩ |
        ⟨_, _, _, _, _, _, _, ld, -⟩
      · subst hr hh
        exact ⟨Heap.Extends.snoc _ _, by simp [selectActiveCircuits],
          by simpa [selectActiveCircuits] using circL_store_nil h⟩
      · obtain ⟨_, _, he, -⟩ := circL_cons hc ld
        cases he
      · obtain ⟨_, _, he, -⟩ := circL_cons hc ld
        cases he
  | cons c0 rest0 ih =>
    intro A cv av r h h' cs hc ha hlen ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::select_active_circuits».obs ob with
      ⟨ld, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ld, la, hph, rec, -⟩ |
      ⟨_, _, _, _, _, _, _, ld, la, hb, hr, hh, rec, -⟩
    · cases circL_nil hc ld
    · obtain ⟨c, rest, he, hcc, hrest⟩ := circL_cons hc ld
      cases he
      obtain ⟨b, A1, rfl, hb, hbc, ha1⟩ := natL_cons ha la
      have hb0 : b = 0 := natCast_inj (b := 0) hbc (canon_of_lt (by omega))
        (by simpa using (Value.field.inj hb).symm)
      subst hb0
      obtain ⟨-, -, -, hph', -, cph⟩ := circuit_mk hcc
      rw [hph'] at hph
      have hph0 : c0.prepHeight = 0 := natCast_inj (b := 0) cph (canon_of_lt (by omega))
        (by simpa using Value.field.inj hph)
      have hlen1 : A1.toL.length = (circuitsL rest0).length := by
        simpa [NatList.toL, circuitsL] using hlen
      obtain ⟨ext, hok, hrep⟩ := ih hrest ha1 hlen1 rec
      exact ⟨ext, by simpa [selectActiveCircuits, hph0] using hok,
        by simpa [selectActiveCircuits, hph0] using hrep⟩
    · obtain ⟨c, rest, he, hcc, hrest⟩ := circL_cons hc ld
      cases he
      obtain ⟨b, A1, rfl, rfl, hbc, ha1⟩ := natL_cons ha la
      have hbne : (b == 0) = false := by
        simp only [beq_eq_false_iff_ne]
        rintro rfl
        exact hb (by simp [natV])
      have hlen1 : A1.toL.length = (circuitsL rest0).length := by
        simpa [NatList.toL, circuitsL] using hlen
      obtain ⟨ext, hok, hrep⟩ := ih hrest ha1 hlen1 rec
      subst hr hh
      refine ⟨ext.trans (Heap.Extends.snoc _ _), by simpa [selectActiveCircuits, hbne] using hok,
        ?_⟩
      simp only [selectActiveCircuits, hbne, Bool.false_eq_true, ↓reduceIte]
      exact circL_store_cons (repSysCircuit_mono ext hcc) hrep

theorem optL_nil {h : Heap F} {l : OptIdxList} {v : SourceValue F} (hl : RepOptIdxs h l v)
    (ld : loadValue h v =
      .ok (.construct «Lists::Node<SystemDeserialize::OptIdx>» "Nil" [])) : l = .nil := by
  unfold RepOptIdxs at hl
  rw [optIdxNodeEnum_eq] at hl
  have e := repList_nil hl ld
  cases l with
  | nil => rfl
  | cons _ _ => simp [optIdxsL] at e

theorem optL_cons {h : Heap F} {l : OptIdxList} {v x y : SourceValue F} (hl : RepOptIdxs h l v)
    (ld : loadValue h v =
      .ok (.construct «Lists::Node<SystemDeserialize::OptIdx>» "Cons" [x, y])) :
    ∃ o l', l = .cons o l' ∧ RepOptIdx h o x ∧ RepOptIdxs h l' y := by
  unfold RepOptIdxs at hl
  rw [optIdxNodeEnum_eq] at hl
  obtain ⟨z, zs, he, hx, ht⟩ := repList_cons hl ld
  cases l with
  | nil => simp [optIdxsL] at he
  | cons o l' =>
    simp only [optIdxsL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨o, l', rfl, hx, ?_⟩
    unfold RepOptIdxs
    rw [optIdxNodeEnum_eq]
    exact ht

theorem optL_store_nil (h : Heap F) :
    RepOptIdxs (h ++ [.construct «Lists::Node<SystemDeserialize::OptIdx>» "Nil" []]) .nil
      (.ptr (.enum «Lists::Node<SystemDeserialize::OptIdx>») h.length) := by
  unfold RepOptIdxs
  rw [optIdxNodeEnum_eq]
  exact .nil (by simp)

theorem optL_store_cons {h : Heap F} {o : OptIdx} {l : OptIdxList} {x p : SourceValue F}
    (ho : RepOptIdx h o x) (hl : RepOptIdxs h l p) :
    RepOptIdxs (h ++ [.construct «Lists::Node<SystemDeserialize::OptIdx>» "Cons" [x, p]])
      (.cons o l) (.ptr (.enum «Lists::Node<SystemDeserialize::OptIdx>») h.length) := by
  have ext := Heap.Extends.snoc h
    (.construct «Lists::Node<SystemDeserialize::OptIdx>» "Cons" [x, p])
  have hl' := repOptIdxs_mono ext hl
  have ho' := repOptIdx_mono ext ho
  unfold RepOptIdxs at hl' ⊢
  rw [optIdxNodeEnum_eq] at hl' ⊢
  exact .cons (by simp) ho' hl'

/-- **`StarkVerifier::select_active_prep(prep_indices, active)`** is `selectActivePrep`, which
accepts, for an activation list as long as the index list. -/
theorem select_active_prep_refines (P : OptIdxList) : ∀ {A : NatList}
    {pv av r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepOptIdxs h P pv → RepNatList h A av → A.toL.length = (optIdxsL P).length →
    ObsFn W "StarkVerifier::select_active_prep" [pv, av] h r h' cs →
    Heap.Extends h h' ∧ (selectActivePrep P A).ok = 1 ∧
      RepOptIdxs h' (selectActivePrep P A).prepIndices r := by
  induction P with
  | nil =>
    intro A pv av r h h' cs hp ha hlen ob
    cases A with
    | cons _ _ => simp [NatList.toL, optIdxsL] at hlen
    | nil =>
      rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::select_active_prep».obs ob with
        ⟨ld, hr, hh, -⟩ | ⟨_, _, _, ld, -⟩ | ⟨_, _, _, _, _, _, _, ld, -⟩
      · subst hr hh
        exact ⟨Heap.Extends.snoc _ _, by simp [selectActivePrep],
          by simpa [selectActivePrep] using optL_store_nil h⟩
      · obtain ⟨_, _, he, -⟩ := optL_cons hp ld
        cases he
      · obtain ⟨_, _, he, -⟩ := optL_cons hp ld
        cases he
  | cons o0 rest0 ih =>
    intro A pv av r h h' cs hp ha hlen ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::select_active_prep».obs ob with
      ⟨ld, -⟩ | ⟨_, _, _, ld, la, rec, -⟩ |
      ⟨_, _, _, _, _, _, _, ld, la, hb, hr, hh, rec, -⟩
    · cases optL_nil hp ld
    · obtain ⟨o, rest, he, ho, hrest⟩ := optL_cons hp ld
      cases he
      have ho0 : o0 = .noIdx := by
        cases o0 with
        | noIdx => rfl
        | someIdx i => obtain ⟨e, -⟩ := ho; simp at e
      subst ho0
      obtain ⟨b, A1, rfl, hb, hbc, ha1⟩ := natL_cons ha la
      have hb0 : b = 0 := natCast_inj (b := 0) hbc (canon_of_lt (by omega))
        (by simpa using (Value.field.inj hb).symm)
      subst hb0
      have hlen1 : A1.toL.length = (optIdxsL rest0).length := by
        simpa [NatList.toL, optIdxsL] using hlen
      obtain ⟨ext, hok, hrep⟩ := ih hrest ha1 hlen1 rec
      exact ⟨ext, by simpa [selectActivePrep] using hok, by simpa [selectActivePrep] using hrep⟩
    · obtain ⟨o, rest, he, ho, hrest⟩ := optL_cons hp ld
      cases he
      obtain ⟨b, A1, rfl, rfl, hbc, ha1⟩ := natL_cons ha la
      have hbne : (b == 0) = false := by
        simp only [beq_eq_false_iff_ne]
        rintro rfl
        exact hb (by simp [natV])
      have hlen1 : A1.toL.length = (optIdxsL rest0).length := by
        simpa [NatList.toL, optIdxsL] using hlen
      obtain ⟨ext, hok, hrep⟩ := ih hrest ha1 hlen1 rec
      subst hr hh
      refine ⟨ext.trans (Heap.Extends.snoc _ _), by simpa [selectActivePrep, hbne] using hok, ?_⟩
      simp only [selectActivePrep, hbne, Bool.false_eq_true, ↓reduceIte]
      exact optL_store_cons (repOptIdx_mono ext ho) hrep

end Refine.StarkVerifier
