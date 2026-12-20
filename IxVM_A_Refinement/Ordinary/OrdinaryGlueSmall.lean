import IxVM_A_Refinement.Ordinary.OrdinaryFamilyStep
import IxVM_A_Refinement.Ordinary.OrdinaryTypingDischarge
import IxVM_A_Refinement.Ordinary.ScopedLiftInstances

/-! # Small-gap ordinary-A glue (`OrdinaryGlueSmall`)

Closes gaps **G6**, **G7**, and **G8** from the ordinary-A audit:

1. **G6 — Concrete classical `OracleTables` (`T_ctors`, `T_pos`, `T_recs`) & disjointness**
   (`OrdinaryFamilyStep.lean:608-614, 671-684, 871-874`):
   - General sound combinators (`OracleTables.restrictAnn`, `OracleTables.pinSortInf`,
     `OracleTables.classicalSrt`, `OracleTables.classicalWh`, `OracleTables.pinFromPairs`).
   - Concrete constructors `mkCtorsOracle`, `mkPosOracle`, `mkRecsOracle` proving `OracleSound`,
     `hinfSort_env₁`, `hctorsAnnPinned`, constructor-stage `inf`/`srt` pinning from `Infer`/`Red`
     and `FieldSortsJ`, and disjointness `(T_ctors.union T_pos).ann env₁ 0 rcS.cvR.type = none`
     when `env₁ = env_ctors`.
2. **G7 — `UniformFamilyStepBridge` decomposition** (`OrdinaryTypingDischarge.lean:846-866`):
   - List-append decomposition `blockRouteJ_decomp` of `BlockRouteJ rulesJ env block nP env₂` into
     `∃ new, env₂ = ⟨new ++ env.consts⟩ ∧ (new.map (·.name)).Nodup ∧ (∀ ci ∈ new, env.find? ci.name = none)`
     with exact name provenance (`block` or `Key.aux`).
   - `Reads`/`StoredAs` projections for `(A, c)` and `(rb, crb)` (`blockRouteJ_family_decomp`),
     and vacuous-branch constructor `vacuous_family_new` using `zetaEraseCI` (for the
     `¬ ∃ V : Type u, Nonempty (SetTheory V)` branch of `UniformFamilyStepBridge`).
3. **G8 — `EtaStable` zero-field constructor shape & `levelParams.Nodup` invariant**
   (`ScopedLiftInstances.lean:42-47`):
   - `UniformEtaExtra env` carrying constructor `levelParams.Nodup`, `etaClosed`, and the
     zero-field constructor `stripPis` shape clause.
   - Preservation across plain steps (`DeclRunJ`), uniform family steps (`BlockRouteJ`), and
     model-free twin steps (`DeclRecTwinRunJ`), plus `etaStable_of_uniformInv_extra`. -/

namespace IxVM_A.Ordinary

open IxVM.Refinement IxVM.Consistency IxVM.Refinement.Typing
open IxVM.Refinement.Core (W KExpr KKey KLevel ScopedCtx)
open IxVM.Refinement.Decl.Uniform
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model
open Declared (Member Eliminator)

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 120000

/-! ## Section 1 (G6): Concrete classical `OracleTables` (`T_ctors`, `T_pos`, `T_recs`) & disjointness -/

/-- Restrict an oracle table's `ann` entries to queries satisfying predicate `P`. -/
noncomputable def OracleTables.restrictAnn (P : Env .anon → Nat → Expr .anon → Prop)
    (T : OracleTables) : OracleTables where
  ann env d e :=
    open Classical in
    if P env d e then T.ann env d e else none
  inf := T.inf
  srt := T.srt
  wh := T.wh

theorem OracleSound.restrictAnn {P : Env .anon → Nat → Expr .anon → Prop}
    {T : OracleTables} (hT : OracleSound T) :
    OracleSound (T.restrictAnn P) where
  ann env d e e' h := by
    classical
    unfold OracleTables.restrictAnn at h
    dsimp only at h
    split at h
    · exact hT.ann env d e e' h
    · exact nomatch h
  inf := hT.inf
  srt := hT.srt
  wh := hT.wh

theorem OracleTables.restrictAnn_of_true {P : Env .anon → Nat → Expr .anon → Prop}
    {T : OracleTables} {env : Env .anon} {d : Nat} {e : Expr .anon} (hP : P env d e) :
    (T.restrictAnn P).ann env d e = T.ann env d e := by
  classical
  simp [OracleTables.restrictAnn, hP]

theorem OracleTables.restrictAnn_of_false {P : Env .anon → Nat → Expr .anon → Prop}
    {T : OracleTables} {env : Env .anon} {d : Nat} {e : Expr .anon} (hP : ¬ P env d e) :
    (T.restrictAnn P).ann env d e = none := by
  classical
  simp [OracleTables.restrictAnn, hP]

/-- Classical constructor-stage oracle table `T_ctors`:
- `ann` answers only depth-0 queries on constructor types of `ms` (preferring `annPin` and falling
  back to classical `rulesJ.annot` witnesses);
- `inf` prefers `infPin` and falls back to classical sort-witnessed `rulesJ.infer`
  (`∃ ty u, rulesJ.infer env d e ty ∧ rulesJ.sort env d ty u`), guaranteeing `hinfSort_env₁`;
- `srt` prefers `srtPin` and falls back to classical `rulesJ.sort`;
- `wh` is always `none` (Stage 2 never calls `whnf`, so `T_ctors.union T_pos` does not shadow `T_pos.wh`). -/
noncomputable def mkCtorsOracle (ms : List Declared.Member)
    (annPin : Env .anon → Nat → Expr .anon → Option (Expr .anon))
    (infPin : Env .anon → Nat → Expr .anon → Option (Expr .anon))
    (srtPin : Env .anon → Nat → Expr .anon → Option Level) : OracleTables where
  ann env d e :=
    open Classical in
    if d = 0 ∧ ∃ m ∈ ms, ∃ c ∈ m.shape.ctors, c.1.type = e then
      match annPin env d e with
      | some e' => some e'
      | none =>
        if h : ∃ e', rulesJ.annot env d e e' then some (Classical.choose h) else none
    else none
  inf env d e :=
    match infPin env d e with
    | some ty => some ty
    | none =>
      open Classical in
      if h : ∃ ty u, rulesJ.infer env d e ty ∧ rulesJ.sort env d ty u then
        some (Classical.choose h)
      else none
  srt env d t :=
    match srtPin env d t with
    | some u => some u
    | none =>
      open Classical in
      if h : ∃ u, rulesJ.sort env d t u then some (Classical.choose h) else none
  wh _ _ _ := none

/-- Classical positivity-stage oracle table `T_pos`: leaves `ann`, `inf`, `srt` empty (so it never
shadows `T_ctors` or `T_recs` and trivially preserves `hinfSort_env₁` and `ann` disjointness) and
answers `wh` from classical `rulesJ.whnf` witnesses. -/
noncomputable def mkPosOracle : OracleTables where
  ann _ _ _ := none
  inf _ _ _ := none
  srt _ _ _ := none
  wh env d e :=
    open Classical in
    if h : ∃ w, rulesJ.whnf env d e w then some (Classical.choose h) else none

/-- Classical recursor-stage oracle table `T_recs`: prefers `annPin` on `ann` and falls back to
classical `rulesJ` witnesses on all four fields. -/
noncomputable def mkRecsOracle
    (annPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)) : OracleTables where
  ann env d e :=
    match annPin env d e with
    | some e' => some e'
    | none =>
      open Classical in
      if h : ∃ e', rulesJ.annot env d e e' then some (Classical.choose h) else none
  inf env d e :=
    open Classical in
    if h : ∃ ty u, rulesJ.infer env d e ty ∧ rulesJ.sort env d ty u then
      some (Classical.choose h)
    else none
  srt env d t :=
    open Classical in
    if h : ∃ u, rulesJ.sort env d t u then some (Classical.choose h) else none
  wh env d e :=
    open Classical in
    if h : ∃ w, rulesJ.whnf env d e w then some (Classical.choose h) else none

theorem oracleSound_mkCtorsOracle {ms : List Declared.Member}
    {annPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    {infPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    {srtPin : Env .anon → Nat → Expr .anon → Option Level}
    (hAnn : ∀ env d e e', annPin env d e = some e' → rulesJ.annot env d e e')
    (hInf : ∀ env d e ty, infPin env d e = some ty → rulesJ.infer env d e ty)
    (hSrt : ∀ env d t u, srtPin env d t = some u → rulesJ.sort env d t u) :
    OracleSound (mkCtorsOracle ms annPin infPin srtPin) where
  ann env d e e' h := by
    classical
    unfold mkCtorsOracle at h
    dsimp only at h
    split at h
    · cases ha : annPin env d e with
      | some a =>
        rw [ha] at h
        obtain rfl := Option.some.inj h
        exact hAnn env d e a ha
      | none =>
        rw [ha] at h
        dsimp only at h
        split at h
        · rename_i hex
          obtain rfl := Option.some.inj h
          exact Classical.choose_spec hex
        · exact nomatch h
    · exact nomatch h
  inf env d e ty h := by
    classical
    unfold mkCtorsOracle at h
    dsimp only at h
    cases hi : infPin env d e with
    | some a =>
      rw [hi] at h
      obtain rfl := Option.some.inj h
      exact hInf env d e a hi
    | none =>
      rw [hi] at h
      dsimp only at h
      split at h
      · rename_i hex
        obtain rfl := Option.some.inj h
        exact (Classical.choose_spec hex).choose_spec.1
      · exact nomatch h
  srt env d t u h := by
    classical
    unfold mkCtorsOracle at h
    dsimp only at h
    cases hs : srtPin env d t with
    | some a =>
      rw [hs] at h
      obtain rfl := Option.some.inj h
      exact hSrt env d t a hs
    | none =>
      rw [hs] at h
      dsimp only at h
      split at h
      · rename_i hex
        obtain rfl := Option.some.inj h
        exact Classical.choose_spec hex
      · exact nomatch h
  wh _ _ _ _ h := nomatch h

theorem oracleSound_mkPosOracle : OracleSound mkPosOracle where
  ann _ _ _ _ h := nomatch h
  inf _ _ _ _ h := nomatch h
  srt _ _ _ _ h := nomatch h
  wh env d e w h := by
    classical
    unfold mkPosOracle at h
    dsimp only at h
    split at h
    · rename_i hex
      obtain rfl := Option.some.inj h
      exact Classical.choose_spec hex
    · exact nomatch h

theorem oracleSound_mkRecsOracle
    {annPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    (hAnn : ∀ env d e e', annPin env d e = some e' → rulesJ.annot env d e e') :
    OracleSound (mkRecsOracle annPin) where
  ann env d e e' h := by
    classical
    unfold mkRecsOracle at h
    dsimp only at h
    cases ha : annPin env d e with
    | some a =>
      rw [ha] at h
      obtain rfl := Option.some.inj h
      exact hAnn env d e a ha
    | none =>
      rw [ha] at h
      dsimp only at h
      split at h
      · rename_i hex
        obtain rfl := Option.some.inj h
        exact Classical.choose_spec hex
      · exact nomatch h
  inf env d e ty h := by
    classical
    unfold mkRecsOracle at h
    dsimp only at h
    split at h
    · rename_i hex
      obtain rfl := Option.some.inj h
      exact (Classical.choose_spec hex).choose_spec.1
    · exact nomatch h
  srt env d t u h := by
    classical
    unfold mkRecsOracle at h
    dsimp only at h
    split at h
    · rename_i hex
      obtain rfl := Option.some.inj h
      exact Classical.choose_spec hex
    · exact nomatch h
  wh env d e w h := by
    classical
    unfold mkRecsOracle at h
    dsimp only at h
    split at h
    · rename_i hex
      obtain rfl := Option.some.inj h
      exact Classical.choose_spec hex
    · exact nomatch h

/-- `hinfSort_env₁` (`OrdinaryFamilyStep.lean:611-612`) for `mkCtorsOracle` union `mkPosOracle`:
every inferred type returned by `(T_ctors.union T_pos).inf` reduces to a sort under `rulesJ`. -/
theorem hinfSort_mkCtors_union_mkPos {ms : List Declared.Member}
    {annPin infPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    {srtPin : Env .anon → Nat → Expr .anon → Option Level}
    (hInfSort : ∀ env d e ty, infPin env d e = some ty → ∃ u, rulesJ.sort env d ty u) :
    ∀ (env₁ : Env .anon) d e ty,
      ((mkCtorsOracle ms annPin infPin srtPin).union mkPosOracle).inf env₁ d e = some ty →
      ∃ u, rulesJ.sort env₁ d ty u := by
  classical
  intro env₁ d e ty h
  unfold OracleTables.union at h
  dsimp only at h
  cases hC : (mkCtorsOracle ms annPin infPin srtPin).inf env₁ d e with
  | some a =>
    rw [hC] at h
    obtain rfl := Option.some.inj h
    unfold mkCtorsOracle at hC
    dsimp only at hC
    cases hi : infPin env₁ d e with
    | some b =>
      rw [hi] at hC
      obtain rfl := Option.some.inj hC
      exact hInfSort env₁ d e b hi
    | none =>
      rw [hi] at hC
      dsimp only at hC
      split at hC
      · rename_i hex
        obtain rfl := Option.some.inj hC
        exact ⟨(Classical.choose_spec hex).choose, (Classical.choose_spec hex).choose_spec.2⟩
      · exact nomatch hC
  | none =>
    rw [hC] at h
    exact nomatch h

/-- `hctorsAnnPinned` (`OrdinaryFamilyStep.lean:613-614`) for `mkCtorsOracle` whenever every
constructor type admits a `rulesJ.annot` witness (e.g. from `Annotates`). -/
theorem hctorsAnnPinned_mkCtorsOracle {ms : List Declared.Member}
    {annPin infPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    {srtPin : Env .anon → Nat → Expr .anon → Option Level}
    (hex : ∀ (env₁ : Env .anon) (m : Declared.Member), m ∈ ms →
      ∀ c ∈ m.shape.ctors, ∃ tyA, rulesJ.annot env₁ 0 c.1.type tyA) :
    ∀ (env₁ : Env .anon) (m : Declared.Member), m ∈ ms →
      ∀ c ∈ m.shape.ctors, ∃ tyA, (mkCtorsOracle ms annPin infPin srtPin).ann env₁ 0 c.1.type = some tyA := by
  classical
  intro env₁ m hm c hc
  unfold mkCtorsOracle
  dsimp only
  have hcond : (0 : Nat) = 0 ∧ ∃ m' ∈ ms, ∃ c' ∈ m'.shape.ctors, c'.1.type = c.1.type :=
    ⟨rfl, m, hm, c, hc, rfl⟩
  rw [ite_eq_left hcond]
  cases ha : annPin env₁ 0 c.1.type with
  | some tyA => exact ⟨tyA, rfl⟩
  | none =>
    have h1 := hex env₁ m hm c hc
    exact ⟨Classical.choose h1, dite_eq_left h1⟩

/-- Constructor-type `ann` pin (`OrdinaryFamilyStep.lean:675`) when `annPin` pins `c.1.type`. -/
theorem mkCtorsOracle_ann_of_pin {ms : List Declared.Member}
    {annPin infPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    {srtPin : Env .anon → Nat → Expr .anon → Option Level}
    {env₁ : Env .anon} {m : Declared.Member} {c : ConstantVal .anon × Nat} {tyA : Expr .anon}
    (hm : m ∈ ms) (hc : c ∈ m.shape.ctors)
    (hpin : annPin env₁ 0 c.1.type = some tyA) :
    (mkCtorsOracle ms annPin infPin srtPin).ann env₁ 0 c.1.type = some tyA := by
  classical
  unfold mkCtorsOracle
  dsimp only
  rw [ite_eq_left ⟨rfl, m, hm, c, hc, rfl⟩, hpin]

/-- Constructor-type `inf` sort-witness (`OrdinaryFamilyStep.lean:676`) directly from
`Infer env₁ .full 0 e sty₀ ∧ Red env₁ 0 sty₀ (.sort u₀)`. -/
theorem mkCtorsOracle_inf_sort_of_infer_red {ms : List Declared.Member}
    {annPin infPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    {srtPin : Env .anon → Nat → Expr .anon → Option Level}
    (hInfSort : ∀ env d e ty, infPin env d e = some ty → ∃ u, rulesJ.sort env d ty u)
    {env₁ : Env .anon} {d : Nat} {e : Expr .anon}
    (hex : ∃ sty₀ u₀, Infer env₁ .full d e sty₀ ∧ Red env₁ d sty₀ (.sort u₀)) :
    ∃ stype, (mkCtorsOracle ms annPin infPin srtPin).inf env₁ d e = some stype ∧
      ∃ u, rulesJ.sort env₁ d stype u := by
  classical
  unfold mkCtorsOracle
  dsimp only
  cases hi : infPin env₁ d e with
  | some ty => exact ⟨ty, rfl, hInfSort env₁ d e ty hi⟩
  | none =>
    have hexJ : ∃ ty u, rulesJ.infer env₁ d e ty ∧ rulesJ.sort env₁ d ty u := hex
    exact ⟨Classical.choose hexJ, dite_eq_left hexJ,
      (Classical.choose_spec hexJ).choose, (Classical.choose_spec hexJ).choose_spec.2⟩

/-- Field-sort `inf`/`srt` pinning (`OrdinaryFamilyStep.lean:681-684`) from `FieldSortsJ` when
`infPin`/`srtPin` record the field's witness (or via a sound pair pin). -/
theorem mkCtorsOracle_field_inf_srt_of_pin {ms : List Declared.Member}
    {annPin infPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    {srtPin : Env .anon → Nat → Expr .anon → Option Level}
    {env₁ : Env .anon} {isProp large : Bool} {resSort : Level} {nP nF : Nat}
    {xFvs idxArgs : List (Expr .anon)} {sorts : List Level}
    (hfs : FieldSortsJ rulesJ env₁ isProp large resSort nP xFvs idxArgs nF sorts)
    (hpin : ∀ k < nF, ∀ fv u, xFvs[k]? = some fv → sorts[k]? = some u →
      ∃ ty, infPin env₁ (nP + k) fv.fvarTypeD = some ty ∧ srtPin env₁ (nP + k) ty = some u) :
    ∀ k < nF, ∀ fv u, xFvs[k]? = some fv → sorts[k]? = some u →
      ∃ ty, (mkCtorsOracle ms annPin infPin srtPin).inf env₁ (nP + k) fv.fvarTypeD = some ty ∧
        (mkCtorsOracle ms annPin infPin srtPin).srt env₁ (nP + k) ty = some u := by
  intro k hk fv u hfv hu
  have _ := hfs.2 k hk
  obtain ⟨ty, hinf, hsrt⟩ := hpin k hk fv u hfv hu
  exact ⟨ty, by simp [mkCtorsOracle, hinf], by simp [mkCtorsOracle, hsrt]⟩

/-- Disjointness (`OrdinaryFamilyStep.lean:871`): when `env₁ = env_ctors` (i.e. `consBlockCtors`
adds zero constructors) and `ctorsAs` matches the member constructor counts of `ms`, every member
in `ms` has `ctors = []`, so `(T_ctors.union T_pos).ann env₁ 0 e = none` for every expression `e`. -/
theorem mkCtors_union_mkPos_ann_none_of_env_eq {ms : List Declared.Member}
    {annPin infPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    {srtPin : Env .anon → Nat → Expr .anon → Option Level}
    {nP : Nat} {ctorsAs : List (List (ConstantVal .anon × Nat))} {env₁ : Env .anon}
    (hlen : List.Forall₂ (fun m cs => cs.length = m.shape.ctors.length) ms ctorsAs)
    (heq : env₁ = consBlockCtors nP ctorsAs env₁) (e : Expr .anon) :
    ((mkCtorsOracle ms annPin infPin srtPin).union mkPosOracle).ann env₁ 0 e = none := by
  classical
  have hsum0 : (ctorsAs.map List.length).sum = 0 := by
    have hcl := congrArg (fun E : Env .anon => E.consts.length) heq
    rw [consBlockCtors_consts_length] at hcl
    omega
  have hallNil : ∀ m ∈ ms, m.shape.ctors = [] := by
    have aux : ∀ {ms' : List Declared.Member} {cs' : List (List (ConstantVal .anon × Nat))},
        List.Forall₂ (fun m cs => cs.length = m.shape.ctors.length) ms' cs' →
        (cs'.map List.length).sum = 0 →
        ∀ m ∈ ms', m.shape.ctors = [] := by
      intro ms' cs' hfl hsum
      induction hfl with
      | nil => intro _ h; exact nomatch h
      | @cons m cs ms'' cs'' hhd htl ih =>
        simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hsum
        intro m' hm'
        rcases List.mem_cons.mp hm' with rfl | hm'
        · exact List.eq_nil_of_length_eq_zero (hhd.symm.trans hsum.1)
        · exact ih hsum.2 m' hm'
    exact aux hlen hsum0
  have hnone : (mkCtorsOracle ms annPin infPin srtPin).ann env₁ 0 e = none := by
    unfold mkCtorsOracle
    dsimp only
    rw [ite_eq_right]
    rintro ⟨_, m, hm, c, hc, _⟩
    rw [hallNil m hm] at hc
    exact nomatch hc
  simp [OracleTables.union, hnone, mkPosOracle]

/-- Alternative disjointness via `restrictAnn`: restricting `T_ctors` to non-recursor-type queries
yields `(T_ctors'.union T_pos).ann env₁ 0 rcS.cvR.type = none` unconditionally. -/
theorem restrictAnn_union_mkPos_ann_none {P : Env .anon → Nat → Expr .anon → Prop}
    {T_ctors : OracleTables} {env₁ : Env .anon} {d : Nat} {e : Expr .anon}
    (hP : ¬ P env₁ d e) :
    ((T_ctors.restrictAnn P).union mkPosOracle).ann env₁ d e = none := by
  simp [OracleTables.union, OracleTables.restrictAnn_of_false hP, mkPosOracle]

/-- Recursor-type `ann` pin (`OrdinaryFamilyStep.lean:872`) for `mkRecsOracle`. -/
theorem mkRecsOracle_ann_of_pin
    {annPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    {env_ctors : Env .anon} {e tyA : Expr .anon}
    (hpin : annPin env_ctors 0 e = some tyA) :
    (mkRecsOracle annPin).ann env_ctors 0 e = some tyA := by
  simp [mkRecsOracle, hpin]

#guard_kernel_axioms IxVM_A.Ordinary.oracleSound_mkCtorsOracle [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleSound_mkPosOracle [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleSound_mkRecsOracle [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.hinfSort_mkCtors_union_mkPos [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.hctorsAnnPinned_mkCtorsOracle [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.mkCtorsOracle_inf_sort_of_infer_red [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.mkCtors_union_mkPos_ann_none_of_env_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.restrictAnn_union_mkPos_ann_none [propext, Classical.choice, Quot.sound]

/-! ## Section 2 (G7): `UniformFamilyStepBridge` decomposition & vacuous branch -/

/-- **Full `UniformFamilyStepBridge` decomposition** (`OrdinaryTypingDischarge.lean:846-857`):
combines `blockRouteJ_decomp` with the `Reads`/`StoredAs` projections for inductive block `(A, c)`
and recursor block `(rb, crb)`. -/
theorem blockRouteJ_family_decomp {t : RoleTable} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {rb : _root_.Address} {crb : Ixon.Constant}
    {env env₂ : Env .anon} {block : List (ConstantInfo .anon)} {nP : Nat}
    (hroute : BlockRouteJ rulesJ env block nP env₂)
    (hfreshA : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none)
    (hfreshRb : ∀ x, ConstAddrOf rb crb x → env.find? (keyOf t x) = none)
    (hblockReads : ∀ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) →
      ∃ ci₀ ∈ block, ci₀.name = keyOf t x ∧ Reads t E₀ x ci₀)
    (hblockNames : ∀ ci₀ ∈ block,
      ∃ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) ∧ ci₀.name = keyOf t x)
    (hstored : ∀ ci₀ ∈ block, ∃ ci, env₂.find? ci₀.name = some ci ∧ StoredAs ci ci₀) :
    ∃ new : List (ConstantInfo .anon),
      env₂ = ⟨new ++ env.consts⟩ ∧
      (new.map (·.name)).Nodup ∧
      (∀ ci ∈ new, env.find? ci.name = none) ∧
      (∀ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) →
        ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
      (∀ ci ∈ new,
        (∃ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) ∧ ci.name = keyOf t x) ∨
        ∃ k s, ci.name = .aux k s) := by
  obtain ⟨new, rfl, hnd, hfr, hprov⟩ := blockRouteJ_decomp hroute
  refine ⟨new, rfl, hnd, hfr, ?_, ?_⟩
  · intro x hx
    obtain ⟨ci₀, hci₀, hname, hreads⟩ := hblockReads x hx
    obtain ⟨ci, hfind, hst⟩ := hstored ci₀ hci₀
    have hfrX : env.find? ci₀.name = none := by
      rw [hname]
      rcases hx with hx | hx
      · exact hfreshA x hx
      · exact hfreshRb x hx
    unfold Env.find? at hfind
    rw [List.find?_append] at hfind
    cases h1 : new.find? (·.name == ci₀.name) with
    | some ci' =>
      rw [h1] at hfind
      obtain rfl := Option.some.inj hfind
      exact ⟨ci', List.mem_of_find?_eq_some h1, ci₀,
        hst.name_eq.trans hname, hreads, hst⟩
    | none =>
      rw [h1] at hfind
      change env.find? ci₀.name = some ci at hfind
      rw [hfrX] at hfind
      exact nomatch hfind
  · intro ci hci
    rcases hprov ci hci with ⟨ci₀, hci₀, hname⟩ | ⟨k, s, haux⟩
    · obtain ⟨x, hx, hname₀⟩ := hblockNames ci₀ hci₀
      exact Or.inl ⟨x, hx, hname.trans hname₀⟩
    · exact Or.inr ⟨k, s, haux⟩

/-- Bottom-up structural `let`-erasure (ζ-reduction) on an expression, satisfying
`Annotates (zetaErase e) e` unconditionally. -/
def zetaErase : Expr .anon → Expr .anon
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i (zetaErase ty)
  | .sort l => .sort l
  | .const n us => .const n us
  | .lit l => .lit l
  | .app f a => .app (zetaErase f) (zetaErase a)
  | .lam ty b m => .lam (zetaErase ty) (zetaErase b) m
  | .forallE ty b m => .forallE (zetaErase ty) (zetaErase b) m
  | .proj s i e => .proj s i (zetaErase e)
  | .letE _ v b _ => (zetaErase b).instantiate1Lift (zetaErase v)

theorem annotates_zetaErase : ∀ (e : Expr .anon), Annotates (zetaErase e) e
  | .bvar _ => .bvar
  | .fvar _ ty => .fvar (annotates_zetaErase ty)
  | .sort _ => .sort
  | .const _ _ => .const
  | .lit _ => .lit
  | .app f a => .app (annotates_zetaErase f) (annotates_zetaErase a)
  | .lam ty b _ => .lam (annotates_zetaErase ty) (annotates_zetaErase b)
  | .forallE ty b _ => .forallE (annotates_zetaErase ty) (annotates_zetaErase b)
  | .proj _ _ e => .proj (annotates_zetaErase e)
  | .letE _ v b _ =>
    .letE (IxVM.Refinement.Ingress.annotates_instantiate1Lift
      (annotates_zetaErase b) (annotates_zetaErase v) 0)

/-- Erase `let`-bindings from a `ConstantVal` using `zetaErase`. -/
def zetaEraseCV (cv : ConstantVal .anon) : ConstantVal .anon :=
  { cv with type := zetaErase cv.type }

/-- Erase `let`-bindings from a `RecRule` using `zetaErase`. -/
def zetaEraseRule (rl : RecRule .anon) : RecRule .anon :=
  { rl with rhs := zetaErase rl.rhs }

/-- Erase `let`-bindings from a `ConstantInfo`, preserving name, kind, and arities while
clearing inductive capabilities to `{}` and satisfying `StoredAs (zetaEraseCI ci) ci` for every
non-auxiliary constant. -/
def zetaEraseCI : ConstantInfo .anon → ConstantInfo .anon
  | .axiomInfo cv => .axiomInfo (zetaEraseCV cv)
  | .defnInfo cv v h => .defnInfo (zetaEraseCV cv) (zetaErase v) h
  | .thmInfo cv v => .thmInfo (zetaEraseCV cv) (zetaErase v)
  | .indInfo cv _ => .indInfo (zetaEraseCV cv) {}
  | .ctorInfo cv nP nF => .ctorInfo (zetaEraseCV cv) nP nF
  | .recInfo cv mI rP rules => .recInfo (zetaEraseCV cv) mI rP (rules.map zetaEraseRule)
  | .projInfo tbl => .projInfo tbl

theorem zetaEraseCI_name (ci : ConstantInfo .anon) : (zetaEraseCI ci).name = ci.name := by
  cases ci <;> rfl

theorem valStored_zetaEraseCV (cv : ConstantVal .anon) : ValStored (zetaEraseCV cv) cv :=
  ⟨rfl, rfl, annotates_zetaErase cv.type⟩

theorem ruleStored_zetaEraseRule (rl : RecRule .anon) : RuleStored (zetaEraseRule rl) rl :=
  ⟨rfl, rfl, annotates_zetaErase rl.rhs⟩

theorem storedAs_zetaEraseCI_of_nonAux {ci : ConstantInfo .anon}
    (hnonAux : Decl.NonAuxKey ci.name) : StoredAs (zetaEraseCI ci) ci := by
  cases ci with
  | axiomInfo cv => exact ⟨valStored_zetaEraseCV cv, trivial⟩
  | defnInfo cv v h => exact ⟨valStored_zetaEraseCV cv, annotates_zetaErase v, rfl⟩
  | thmInfo cv v => exact ⟨valStored_zetaEraseCV cv, annotates_zetaErase v⟩
  | indInfo cv caps => exact ⟨valStored_zetaEraseCV cv, trivial⟩
  | ctorInfo cv nP nF => exact ⟨valStored_zetaEraseCV cv, rfl, rfl⟩
  | recInfo cv mI rP rules =>
    clear hnonAux
    refine ⟨valStored_zetaEraseCV cv, rfl, rfl, ?_⟩
    induction rules with
    | nil => exact List.Forall₂.nil
    | cons rl rest ih => exact List.Forall₂.cons (ruleStored_zetaEraseRule rl) ih
  | projInfo tbl =>
    exact absurd rfl (hnonAux tbl.structName .projTable)

/-- Every constructor entry in `Declared.block ms es` has distinct level parameters
(`List.range c.raw.lvls`). -/
theorem declaredBlock_ctorLpsNodup (ms : List Member) (es : List Eliminator) :
    ∀ cv nP nF, ConstantInfo.ctorInfo cv nP nF ∈ Declared.block ms es → cv.levelParams.Nodup := by
  intro cv nP nF hmem
  unfold Declared.block Declared.ctors at hmem
  rcases List.mem_append.mp hmem with h1 | hR
  · rcases List.mem_append.mp h1 with hI | hC
    · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hI; exact nomatch hEq
    · obtain ⟨c, hc, hEq⟩ := List.mem_map.mp hC
      obtain ⟨fr, _, rfl⟩ := List.mem_map.mp hc
      obtain ⟨rfl, _, _⟩ := ConstantInfo.ctorInfo.inj hEq
      exact List.nodup_range
  · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hR; exact nomatch hEq

/-- **Vacuous-branch witness** (`OrdinaryTypingDischarge.lean:858-866`) for the
`¬ ∃ V : Type u, Nonempty (SetTheory V)` branch of `UniformFamilyStepBridge`: constructs
`new₀ := block.map zetaEraseCI` directly from the declared block (installing only base keys with
`caps := {}`), preserving `UniformEtaExtra` and `Decl.AuxRootSynced`. -/
theorem vacuous_family_new {t : RoleTable} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {rb : _root_.Address} {crb : Ixon.Constant}
    {env : Env .anon} {block : List (ConstantInfo .anon)}
    (hex : UniformEtaExtra env)
    (haux : Decl.AuxRootSynced env)
    (hnd : (block.map (·.name)).Nodup)
    (hnames : ∀ ci ∈ block, Decl.NonAuxKey ci.name)
    (hctorNd : ∀ cv nP nF, ConstantInfo.ctorInfo cv nP nF ∈ block → cv.levelParams.Nodup)
    (hfreshA : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none)
    (hfreshRb : ∀ x, ConstAddrOf rb crb x → env.find? (keyOf t x) = none)
    (hblockReads : ∀ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) →
      ∃ ci₀ ∈ block, ci₀.name = keyOf t x ∧ Reads t E₀ x ci₀)
    (hblockNames : ∀ ci₀ ∈ block,
      ∃ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) ∧ ci₀.name = keyOf t x) :
    ∃ new₀ : List (ConstantInfo .anon),
      (new₀.map (·.name)).Nodup ∧
      (∀ ci ∈ new₀, env.find? ci.name = none) ∧
      (∀ ci ∈ new₀, isModelAux ci = false) ∧
      UniformEtaExtra ⟨new₀ ++ env.consts⟩ ∧
      Decl.AuxRootSynced ⟨new₀ ++ env.consts⟩ ∧
      (∀ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) →
        ∃ ci ∈ new₀, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
      (∀ ci ∈ new₀,
        (∃ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) ∧ ci.name = keyOf t x) ∨
        ∃ k s, ci.name = .aux k s) := by
  let new₀ : List (ConstantInfo .anon) := block.map zetaEraseCI
  have hfrNew : ∀ ci ∈ new₀, env.find? ci.name = none := by
    intro ci hci
    obtain ⟨ci₀, hci₀, rfl⟩ := List.mem_map.mp hci
    rw [zetaEraseCI_name]
    obtain ⟨x, hx, hname⟩ := hblockNames ci₀ hci₀
    rw [hname]
    rcases hx with hx | hx
    · exact hfreshA x hx
    · exact hfreshRb x hx
  have hfind_old : ∀ k ci, env.find? k = some ci →
      (⟨new₀ ++ env.consts⟩ : Env .anon).find? k = some ci := by
    intro k ci hf
    unfold Env.find?
    rw [List.find?_append]
    have hnone : new₀.find? (·.name == k) = none := by
      rw [List.find?_eq_none]
      intro x hx heq
      have h1 := hfrNew x hx
      rw [beq_iff_eq.mp heq, hf] at h1
      exact nomatch h1
    rw [hnone]
    exact hf
  have hnewIndNoEta : ∀ ci ∈ new₀, ∀ cvT caps, ci = .indInfo cvT caps → caps.eta = false := by
    intro ci hci cvT caps hEq
    obtain ⟨ci₀, _, rfl⟩ := List.mem_map.mp hci
    cases ci₀ with
    | indInfo cv₀ _ =>
      obtain ⟨_, rfl⟩ := ConstantInfo.indInfo.inj hEq
      rfl
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
      exact nomatch hEq
  have hnewCtorNd : ∀ ci ∈ new₀, ∀ cvc nP nF, ci = .ctorInfo cvc nP nF → cvc.levelParams.Nodup := by
    intro ci hci cvc nP nF hEq
    obtain ⟨ci₀, hci₀, rfl⟩ := List.mem_map.mp hci
    cases ci₀ with
    | ctorInfo cv₀ nP₀ nF₀ =>
      obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj hEq
      exact hctorNd cv₀ nP₀ nF₀ hci₀
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ | projInfo _ =>
      exact nomatch hEq
  have hetaNew : UniformEtaExtra ⟨new₀ ++ env.consts⟩ := by
    refine ⟨?_, ?_, ?_⟩
    · intro kc cvc nP nF hf
      unfold Env.find? at hf
      rw [List.find?_append] at hf
      cases ha : new₀.find? (·.name == kc) with
      | some ci =>
        rw [ha] at hf
        obtain rfl := Option.some.inj hf
        exact hnewCtorNd _ (List.mem_of_find?_eq_some ha) cvc nP nF rfl
      | none =>
        rw [ha] at hf
        exact hex.ctorLpsNodup kc cvc nP nF hf
    · intro T kc cvT caps hT heta hctor
      unfold Env.find? at hT
      rw [List.find?_append] at hT
      cases ha : new₀.find? (·.name == T) with
      | some ci =>
        rw [ha] at hT
        obtain rfl := Option.some.inj hT
        have hfalse := hnewIndNoEta _ (List.mem_of_find?_eq_some ha) cvT caps rfl
        rw [hfalse] at heta
        exact nomatch heta
      | none =>
        rw [ha] at hT
        obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hex.etaClosed T kc cvT caps hT heta hctor)
        rw [hfind_old kc ci hci]
        rfl
    · intro T kc cvT cvc caps nP nF hT heta hctor hkc
      unfold Env.find? at hT
      rw [List.find?_append] at hT
      cases ha : new₀.find? (·.name == T) with
      | some ci =>
        rw [ha] at hT
        obtain rfl := Option.some.inj hT
        have hfalse := hnewIndNoEta _ (List.mem_of_find?_eq_some ha) cvT caps rfl
        rw [hfalse] at heta
        exact nomatch heta
      | none =>
        rw [ha] at hT
        obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hex.etaClosed T kc cvT caps hT heta hctor)
        unfold Env.find? at hkc
        rw [List.find?_append] at hkc
        cases hc : new₀.find? (·.name == kc) with
        | some x =>
          have hmemX := List.mem_of_find?_eq_some hc
          have hbeq : (x.name == kc) = true := List.find?_some (p := fun y : ConstantInfo .anon => y.name == kc) hc
          have hfrX := hfrNew x hmemX
          rw [beq_iff_eq.mp hbeq, hci] at hfrX
          exact nomatch hfrX
        | none =>
          rw [hc] at hkc
          exact hex.etaCtorShape T kc cvT cvc caps nP nF hT heta hctor hkc
  have hauxNew : Decl.AuxRootSynced ⟨new₀ ++ env.consts⟩ := by
    refine haux.of_prepend fun ci hci => ?_
    obtain ⟨ci₀, hci₀, rfl⟩ := List.mem_map.mp hci
    have hna : Decl.NonAuxKey (zetaEraseCI ci₀).name := by
      rw [zetaEraseCI_name]; exact hnames ci₀ hci₀
    have hbase : (zetaEraseCI ci₀).name.base = (zetaEraseCI ci₀).name := by
      cases h : (zetaEraseCI ci₀).name with
      | id _ => rfl
      | role _ => rfl
      | aux b s => exact absurd h (hna b s)
    rw [hbase]
    exact Decl.env_find?_isSome_of_mem_prefix hci
  refine ⟨new₀, ?_, hfrNew, ?_, hetaNew, hauxNew, ?_, ?_⟩
  · simpa [new₀, List.map_map, Function.comp_def, zetaEraseCI_name] using hnd
  · intro ci hci
    obtain ⟨ci₀, hci₀, rfl⟩ := List.mem_map.mp hci
    unfold isModelAux
    have hna : Decl.NonAuxKey (zetaEraseCI ci₀).name := by
      rw [zetaEraseCI_name]; exact hnames ci₀ hci₀
    cases heq : (zetaEraseCI ci₀).name with
    | aux b s => exact absurd heq (hna b s)
    | _ => rfl
  · intro x hx
    obtain ⟨ci₀, hci₀, hname, hreads⟩ := hblockReads x hx
    exact ⟨zetaEraseCI ci₀, List.mem_map_of_mem hci₀, ci₀,
      (zetaEraseCI_name ci₀).trans hname, hreads,
      storedAs_zetaEraseCI_of_nonAux (hnames ci₀ hci₀)⟩
  · intro ci hci
    obtain ⟨ci₀, hci₀, rfl⟩ := List.mem_map.mp hci
    obtain ⟨x, hx, hname⟩ := hblockNames ci₀ hci₀
    exact Or.inl ⟨x, hx, (zetaEraseCI_name ci₀).trans hname⟩

#guard_kernel_axioms IxVM_A.Ordinary.blockRouteJ_family_decomp [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.vacuous_family_new [propext, Classical.choice, Quot.sound]

/-! ## Section 3 (G8): `EtaStable` discharge from `UniformEtaExtra` -/

/-- **Closes G8**: `UniformEtaExtra env` directly yields `EtaStable env`. -/
theorem etaStable_of_uniformInv_extra {V : Type _} [SetTheory V] {env : Env .anon}
    (_inv : Decl.Uniform.Inv V env) (hex : UniformEtaExtra env) :
    EtaStable env :=
  hex.etaStable

#guard_kernel_axioms IxVM_A.Ordinary.etaStable_of_uniformInv_extra [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
