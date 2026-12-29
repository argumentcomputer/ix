module

public import IxCK.ConIx.CfkFast
public import IxCK.ConIx.Verify.IxeV6Sound
import all IxCK.Kernel.PropWhen
import all IxCK.ConIx.Verify.EnvBuildExt
import all IxCK.ConIx.Verify.IxeV6Helpers

public section

/-!
# `CFK1` Fast-Path Level Renaming, Key-Morphism, & `WorkerInv` Extension (`IxCK.ConIx.Verify.CfkFastEnv`)

Core verification infrastructure shared by `CfkFastMirror.lean` and `CfkFastSound.lean`:
1. Exact universe-parameter renaming (`cfkRenLvl`, `cfkUnrenLvl`, `cfkRenExpr`, `cfkUnrenExpr`)
   and exact specs for `cfkInternEnvLevel`, `cfkInternEnvLevels`, `cfkInternScratchLevel`,
   and `cfkInternScratchLevels`.
2. `StoreNoEmptyKeys`, `GlobalKeyInj`, `ceMapKeyFrom`, and `khm_exprMapKeys`: preservation of
   all 5 `ConIx-KHM` judgements (`KhmRed`, `KhmDefEq`, `KhmInfer`, `KhmCerts`, `KhmDefEqList`)
   under key morphisms fixing real keys and avoiding pinned roles.
3. `arenaInv_of_conIxEnvExt` and `workerInv_of_conIxEnvExt`: extending `w.arena.env` lazily
   by `ConIxEnvExt` while keeping ALL 6 epoch-stamped worker caches warm and sound!
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.ConIx.ScopedFVarTable (OccFVarExpr renFVarExpr)
open Ix.Kernel (Env Expr HExpr Key Role Level LevelParam Literal BinderMeta ConstantInfo ConstantVal
  RecRule ProjEntry PropWhen EnvExt StoreClosed unfoldDefinition natLitSupported
  strLitSupported natOpStored natOpResult natLitToConstructor strLitToConstructor rawNatLit?
  piResidual recFireComparands isProofFast isUnitLikeTy typeSortPW headTypePW headProofPW proofPW
  residualPW natName natZeroName natSuccName natAddName natPredName
  stringName stringOfListName listNilName listConsName charName charOfNatName punitName)
open Ix.Kernel.Rules (Grade FireSem Annot Infer Red DefEq natAddTyOk natOffsetOf natOffsetAdd natOffsetStep natBinOpNames)

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## Section 1: Exact Level & `Expr` Parameter Renaming (`lps ↦ 0..lps.length - 1`) -/

/-- Canonical renaming of level parameters `lps ↦ [0, ..., lps.length - 1]`. -/
@[expose] def cfkRenLvl (lps : List LevelParam) (u : Level) : Level :=
  Level.subst lps ((List.range lps.length).map Level.param) u

/-- Inverse renaming `[0, ..., lps.length - 1] ↦ lps`. -/
@[expose] def cfkUnrenLvl (lps : List LevelParam) (u : Level) : Level :=
  Level.subst (List.range lps.length) (lps.map Level.param) u

/-- Canonical level-parameter renaming on `Expr .anon`. -/
@[expose] def cfkRenExpr (lps : List LevelParam) (e : Expr .anon) : Expr .anon :=
  e.instantiateLevelParams lps ((List.range lps.length).map Level.param)

/-- Inverse level-parameter renaming on `Expr .anon`. -/
@[expose] def cfkUnrenExpr (lps : List LevelParam) (e : Expr .anon) : Expr .anon :=
  e.instantiateLevelParams (List.range lps.length) (lps.map Level.param)

private theorem congrArg2 {α β γ : Sort _} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ := by
  subst ha; subst hb; rfl

theorem level_subst_param_of_nodup :
    ∀ (ps : List LevelParam) (vs : List Level) (i : Nat),
      LevelParam.nodup ps = true → (hlen : vs.length = ps.length) → (hi : i < ps.length) →
      Level.subst ps vs (.param (ps[i]'hi)) = vs[i]'(hlen.symm ▸ hi)
  | [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | p :: ps, [], _, _, hlen, _ => by simp at hlen
  | p :: ps, v :: vs, 0, _, _, _ => by simp [Level.subst, Level.subst.go]
  | p :: ps, v :: vs, i + 1, hnd, hlen, hi => by
    simp only [LevelParam.nodup, Bool.and_eq_true] at hnd
    simp only [List.length_cons] at hlen hi
    have hne : p ≠ ps[i]'(by omega) := by
      intro heq
      have hc : ps.contains p = true := List.contains_iff_mem.mpr (heq ▸ List.getElem_mem (by omega))
      rw [hc] at hnd; exact Bool.noConfusion hnd.1
    simp only [List.getElem_cons_succ, Level.subst, Level.subst.go, hne, ↓reduceIte]
    exact level_subst_param_of_nodup ps vs i hnd.2 (by omega) (by omega)

theorem level_subst_range_param :
    ∀ (k : Nat) (vs : List Level) (j : Nat) (hj : j < vs.length),
      Level.subst (List.range' k vs.length) vs (.param (k + j)) = vs[j]'hj
  | _, [], _, hj => absurd hj (Nat.not_lt_zero _)
  | k, v :: vs, 0, _ => by simp [List.length_cons, List.range'_succ, Level.subst, Level.subst.go]
  | k, v :: vs, j + 1, hj => by
    have hne : k ≠ k + (j + 1) := by omega
    simp only [List.length_cons, List.range'_succ, Level.subst, Level.subst.go, hne, ↓reduceIte]
    have hadd : k + (j + 1) = (k + 1) + j := by omega
    rw [hadd]
    exact level_subst_range_param (k + 1) vs j (by simp at hj; omega)

theorem cfkRenLvl_param_get {lps : List LevelParam} (hnd : LevelParam.nodup lps = true)
    {i : Nat} (hi : i < lps.length) :
    cfkRenLvl lps (.param (lps[i]'hi)) = .param i := by
  unfold cfkRenLvl
  rw [level_subst_param_of_nodup lps ((List.range lps.length).map Level.param) i hnd (by simp) hi]
  simp

theorem cfkRenLvl_param_of_idx {lps : List LevelParam} {p : LevelParam} {idx : UInt32}
    (hlt : lps.length < 2 ^ 32) (hnd : LevelParam.nodup lps = true)
    (hidx : cfkListIdxOf lps p 0 = idx) (hne : idx ≠ notFound32) :
    p ∈ lps ∧ idx.toNat < lps.length ∧ cfkRenLvl lps (.param p) = .param idx.toNat := by
  obtain ⟨hi, hget⟩ := cfkListIdxOf_zero_spec hlt hidx hne
  refine ⟨hget ▸ List.getElem_mem hi, hi, ?_⟩
  rw [← hget]; exact cfkRenLvl_param_get hnd hi

theorem cfkRenLvl_allParamsDefined {lps : List LevelParam} (hnd : LevelParam.nodup lps = true) :
    ∀ u : Level, u.allParamsDefined lps = true →
      (cfkRenLvl lps u).allParamsDefined (List.range lps.length) = true
  | .zero, _ => rfl
  | .succ u, h => cfkRenLvl_allParamsDefined hnd u h
  | .max u v, h | .imax u v, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true, cfkRenLvl, Level.subst] at h ⊢
    exact ⟨cfkRenLvl_allParamsDefined hnd u h.1, cfkRenLvl_allParamsDefined hnd v h.2⟩
  | .param p, h => by
    have hmem : p ∈ lps := List.contains_iff_mem.mp h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    rw [cfkRenLvl_param_get hnd hi]
    simp only [Level.allParamsDefined]
    exact List.contains_iff_mem.mpr (List.mem_range.mpr hi)

theorem cfkRenLvl_subst_eq {lps : List LevelParam} {us : List Level}
    (hnd : LevelParam.nodup lps = true) (hlen : us.length = lps.length) :
    ∀ u : Level, u.allParamsDefined lps = true →
      Level.subst (List.range us.length) us (cfkRenLvl lps u) = Level.subst lps us u
  | .zero, _ => rfl
  | .succ u, h => congrArg Level.succ (cfkRenLvl_subst_eq hnd hlen u h)
  | .max u v, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    exact congrArg2 Level.max (cfkRenLvl_subst_eq hnd hlen u h.1) (cfkRenLvl_subst_eq hnd hlen v h.2)
  | .imax u v, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    exact congrArg2 Level.imax (cfkRenLvl_subst_eq hnd hlen u h.1) (cfkRenLvl_subst_eq hnd hlen v h.2)
  | .param p, h => by
    have hmem : p ∈ lps := List.contains_iff_mem.mp h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    have hsub1 : Level.subst (List.range' 0 us.length) us (.param i) = us[i]'(hlen.symm ▸ hi) := by
      simpa using level_subst_range_param 0 us i (hlen.symm ▸ hi)
    rw [cfkRenLvl_param_get hnd hi, List.range_eq_range', hsub1,
        level_subst_param_of_nodup lps us i hnd hlen hi]

theorem level_subst_id_of_defined :
    ∀ (ps : List LevelParam) (u : Level),
      LevelParam.nodup ps = true → u.allParamsDefined ps = true →
      Level.subst ps (ps.map Level.param) u = u
  | _, .zero, _, _ => rfl
  | ps, .succ u, hnd, h => congrArg Level.succ (level_subst_id_of_defined ps u hnd h)
  | ps, .max u v, hnd, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    exact congrArg2 Level.max (level_subst_id_of_defined ps u hnd h.1) (level_subst_id_of_defined ps v hnd h.2)
  | ps, .imax u v, hnd, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    exact congrArg2 Level.imax (level_subst_id_of_defined ps u hnd h.1) (level_subst_id_of_defined ps v hnd h.2)
  | ps, .param p, hnd, h => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.contains_iff_mem.mp h)
    rw [level_subst_param_of_nodup ps (ps.map Level.param) i hnd (by simp) hi]
    simp

theorem cfkUnrenLvl_cfkRenLvl {lps : List LevelParam} (hnd : LevelParam.nodup lps = true)
    {u : Level} (hdef : u.allParamsDefined lps = true) :
    cfkUnrenLvl lps (cfkRenLvl lps u) = u := by
  unfold cfkUnrenLvl
  have hlen : (lps.map Level.param).length = lps.length := List.length_map ..
  rw [← hlen, cfkRenLvl_subst_eq hnd hlen u hdef]
  exact level_subst_id_of_defined lps u hnd hdef

theorem substPW_id_of_defined {ps : List LevelParam} (hnd : LevelParam.nodup ps = true)
    {pw : PropWhen} (hdef : pw.paramsDefined ps = true) :
    Level.substPW ps (ps.map Level.param) pw = pw := by
  rw [PropWhen.eq_iff_holds]; intro φ
  rw [Level.holds_substPW]
  cases pw with
  | never => simp [PropWhen.holds_never]
  | ifAllZero qs =>
    rw [PropWhen.paramsDefined_ifAllZero, List.all_eq_true] at hdef
    simp only [PropWhen.holds_ifAllZero]
    have hEq : ∀ q ∈ qs, Level.substFn φ ps (ps.map Level.param) q = φ q := fun q hq => by
      have hmem : q ∈ ps := List.contains_iff_mem.mp (hdef q hq)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      have h1 := level_subst_param_of_nodup ps (ps.map Level.param) i hnd (by simp) hi
      have h2 := congrArg (Level.eval φ) h1
      rw [Level.eval_subst] at h2
      simpa [Level.eval] using h2
    have hAll : ∀ (l : List LevelParam), (∀ q ∈ l, Level.substFn φ ps (ps.map Level.param) q = φ q) →
        (l.all fun p => Level.substFn φ ps (ps.map Level.param) p == 0) = (l.all fun p => φ p == 0) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hx; simp only [List.all_cons, hx x (List.Mem.head _), ih (fun q hq => hx q (List.Mem.tail _ hq))]
    exact hAll qs hEq

theorem cfkEncodePwCode_eq_substPW {lps : List LevelParam} {pw : PropWhen}
    (hlt : lps.length < 2 ^ 32) (hnd : LevelParam.nodup lps = true)
    (hv : pwCodeValid (cfkEncodePwCode lps pw) = true) :
    decodePwCode8 (cfkEncodePwCode lps pw &&& (0xFF : UInt32)) =
      Level.substPW lps ((List.range lps.length).map Level.param) pw := by
  obtain ⟨hdef, hsub⟩ := cfkEncodePwCode_spec hlt hnd hv
  have hlen : ((List.range lps.length).map Level.param).length = lps.length := by simp
  have h1 := hsub ((List.range lps.length).map Level.param) hlen
  rw [hlen, substPW_id_of_defined (levelParam_nodup_range lps.length) hdef] at h1
  exact h1

theorem cfkEncodePwCode_paramsDefined {lps : List LevelParam} {pw : PropWhen}
    (hlt : lps.length < 2 ^ 32) (hnd : LevelParam.nodup lps = true)
    (hv : pwCodeValid (cfkEncodePwCode lps pw) = true) :
    pw.paramsDefined lps = true := by
  have hvalidOv : pwCodeValid pwCodeOverflow = false := by decide
  unfold cfkEncodePwCode at hv
  cases htl : pw.toList? with
  | none =>
    cases pw with
    | never => exact PropWhen.paramsDefined_never lps
    | ifAllZero _ => simp [PropWhen.toList?_ifAllZero] at htl
  | some qs =>
    rw [htl] at hv
    have hAllMem : ∀ x ∈ qs, x ∈ lps := by
      rcases qs with _ | ⟨p, _ | ⟨q, _ | _⟩⟩
      · intro _ h; exact nomatch h
      · dsimp only at hv
        cases hnf : (cfkListIdxOf lps p 0 == notFound32) with
        | true => simp only [hnf, ↓reduceIte, hvalidOv] at hv; exact Bool.noConfusion hv
        | false =>
          have hne : cfkListIdxOf lps p 0 ≠ notFound32 := fun h => by
            rw [h] at hnf; exact absurd hnf (by decide)
          obtain ⟨hmem, _, _⟩ := cfkRenLvl_param_of_idx hlt hnd rfl hne
          intro x hx; rcases List.mem_singleton.mp hx with rfl; exact hmem
      · dsimp only at hv
        cases hnf : (cfkListIdxOf lps p 0 == notFound32 || cfkListIdxOf lps q 0 == notFound32) with
        | true => simp only [hnf, ↓reduceIte, hvalidOv] at hv; exact Bool.noConfusion hv
        | false =>
          obtain ⟨hnf1, hnf2⟩ := Bool.or_eq_false_iff.mp hnf
          have hne1 : cfkListIdxOf lps p 0 ≠ notFound32 := fun h => by
            rw [h] at hnf1; exact absurd hnf1 (by decide)
          have hne2 : cfkListIdxOf lps q 0 ≠ notFound32 := fun h => by
            rw [h] at hnf2; exact absurd hnf2 (by decide)
          obtain ⟨hm1, _, _⟩ := cfkRenLvl_param_of_idx hlt hnd rfl hne1
          obtain ⟨hm2, _, _⟩ := cfkRenLvl_param_of_idx hlt hnd rfl hne2
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hm1
          · exact hm2
      · dsimp only at hv; rw [hvalidOv] at hv; exact Bool.noConfusion hv
    cases pw with
    | never => simp [PropWhen.toList?_never] at htl
    | ifAllZero ps =>
      rw [PropWhen.toList?_ifAllZero] at htl
      have hqs : PropWhen.canon ps = qs := Option.some.inj htl
      rw [PropWhen.paramsDefined_ifAllZero, List.all_eq_true]
      intro x hx
      exact List.contains_iff_mem.mpr (hAllMem x (hqs ▸ PropWhen.mem_canon.mpr hx))

theorem cfkRenExpr_inst {lps : List LevelParam} {us : List Level}
    (hnd : LevelParam.nodup lps = true) (hlen : us.length = lps.length) :
    ∀ e : Expr .anon, e.allLevelParamsDefined lps = true →
      (cfkRenExpr lps e).instantiateLevelParams (List.range us.length) us =
        e.instantiateLevelParams lps us
  | .bvar _, _ | .lit _, _ => rfl
  | .fvar i ty, h => congrArg (Expr.fvar i) (cfkRenExpr_inst hnd hlen ty h)
  | .sort u, h => congrArg Expr.sort (cfkRenLvl_subst_eq hnd hlen u h)
  | .const k lvls, h => by
    simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h
    simp only [cfkRenExpr, Expr.instantiateLevelParams, List.map_map]
    congr 1; apply List.map_congr_left; intro u hu
    exact cfkRenLvl_subst_eq hnd hlen u (h u hu)
  | .app f x, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    exact congrArg2 Expr.app (cfkRenExpr_inst hnd hlen f h.1) (cfkRenExpr_inst hnd hlen x h.2)
  | .lam t b mb, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [cfkRenExpr, Expr.instantiateLevelParams, Expr.lam.injEq]
    refine ⟨cfkRenExpr_inst hnd hlen t h.1.1, cfkRenExpr_inst hnd hlen b h.1.2, ?_⟩
    cases mb with | mk pw =>
    congr 1
    rw [PropWhen.eq_iff_holds]; intro φ
    rw [Level.holds_substPW, Level.holds_substPW, Level.holds_substPW]
    cases hpw : pw with
    | never => simp [PropWhen.holds_never]
    | ifAllZero qs =>
      rw [hpw, PropWhen.paramsDefined_ifAllZero, List.all_eq_true] at h
      simp only [PropWhen.holds_ifAllZero]
      have hAll : ∀ l : List LevelParam, (∀ q ∈ l, q ∈ lps) →
          (l.all fun p => Level.substFn (Level.substFn φ (List.range us.length) us) lps
            ((List.range lps.length).map Level.param) p == 0) =
          (l.all fun p => Level.substFn φ lps us p == 0) := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons q qs' ih =>
          intro hq
          have hq1 : q ∈ lps := hq q (List.Mem.head _)
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq1
          have hStep : Level.substFn (Level.substFn φ (List.range us.length) us) lps
              ((List.range lps.length).map Level.param) (lps[i]'hi) =
              Level.substFn φ lps us (lps[i]'hi) := by
            have h1 := cfkRenLvl_subst_eq hnd hlen (.param (lps[i]'hi))
              (List.contains_iff_mem.mpr (List.getElem_mem hi))
            have h2 := congrArg (Level.eval φ) h1
            unfold cfkRenLvl at h2
            rw [Level.eval_subst, Level.eval_subst, Level.eval_subst] at h2
            exact h2
          simp only [List.all_cons, hStep, ih (fun x hx => hq x (List.Mem.tail _ hx))]
      exact hAll qs (fun q hq => List.contains_iff_mem.mp (h.2 q hq))
  | .forallE t b mb, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [cfkRenExpr, Expr.instantiateLevelParams, Expr.forallE.injEq]
    refine ⟨cfkRenExpr_inst hnd hlen t h.1.1, cfkRenExpr_inst hnd hlen b h.1.2, ?_⟩
    cases mb with | mk pw =>
    congr 1
    rw [PropWhen.eq_iff_holds]; intro φ
    rw [Level.holds_substPW, Level.holds_substPW, Level.holds_substPW]
    cases hpw : pw with
    | never => simp [PropWhen.holds_never]
    | ifAllZero qs =>
      rw [hpw, PropWhen.paramsDefined_ifAllZero, List.all_eq_true] at h
      simp only [PropWhen.holds_ifAllZero]
      have hAll : ∀ l : List LevelParam, (∀ q ∈ l, q ∈ lps) →
          (l.all fun p => Level.substFn (Level.substFn φ (List.range us.length) us) lps
            ((List.range lps.length).map Level.param) p == 0) =
          (l.all fun p => Level.substFn φ lps us p == 0) := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons q qs' ih =>
          intro hq
          have hq1 : q ∈ lps := hq q (List.Mem.head _)
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq1
          have hStep : Level.substFn (Level.substFn φ (List.range us.length) us) lps
              ((List.range lps.length).map Level.param) (lps[i]'hi) =
              Level.substFn φ lps us (lps[i]'hi) := by
            have h1 := cfkRenLvl_subst_eq hnd hlen (.param (lps[i]'hi))
              (List.contains_iff_mem.mpr (List.getElem_mem hi))
            have h2 := congrArg (Level.eval φ) h1
            unfold cfkRenLvl at h2
            rw [Level.eval_subst, Level.eval_subst, Level.eval_subst] at h2
            exact h2
          simp only [List.all_cons, hStep, ih (fun x hx => hq x (List.Mem.tail _ hx))]
      exact hAll qs (fun q hq => List.contains_iff_mem.mp (h.2 q hq))
  | .letE t v b lm, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    have ht := cfkRenExpr_inst hnd hlen t h.1.1
    have hv := cfkRenExpr_inst hnd hlen v h.1.2
    have hb := cfkRenExpr_inst hnd hlen b h.2
    simp only [cfkRenExpr, Expr.instantiateLevelParams] at ht hv hb ⊢
    rw [ht, hv, hb]
  | .proj sn i s, h => congrArg (Expr.proj sn i) (cfkRenExpr_inst hnd hlen s h)

theorem expr_inst_id_of_defined (ps : List LevelParam) (hnd : LevelParam.nodup ps = true) :
    ∀ e : Expr .anon, e.allLevelParamsDefined ps = true →
      e.instantiateLevelParams ps (ps.map Level.param) = e
  | .bvar _, _ | .lit _, _ => rfl
  | .fvar i ty, h => congrArg (Expr.fvar i) (expr_inst_id_of_defined ps hnd ty h)
  | .sort u, h => congrArg Expr.sort (level_subst_id_of_defined ps u hnd h)
  | .const k lvls, h => by
    simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h
    simp only [Expr.instantiateLevelParams]
    congr 1
    induction lvls with
    | nil => rfl
    | cons u us ih =>
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨level_subst_id_of_defined ps u hnd (h u (List.Mem.head _)),
             ih (fun x hx => h x (List.Mem.tail _ hx))⟩
  | .app f x, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    exact congrArg2 Expr.app (expr_inst_id_of_defined ps hnd f h.1) (expr_inst_id_of_defined ps hnd x h.2)
  | .lam t b mb, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiateLevelParams, Expr.lam.injEq]
    exact ⟨expr_inst_id_of_defined ps hnd t h.1.1, expr_inst_id_of_defined ps hnd b h.1.2,
           by cases mb; simp [substPW_id_of_defined hnd h.2]⟩
  | .forallE t b mb, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiateLevelParams, Expr.forallE.injEq]
    exact ⟨expr_inst_id_of_defined ps hnd t h.1.1, expr_inst_id_of_defined ps hnd b h.1.2,
           by cases mb; simp [substPW_id_of_defined hnd h.2]⟩
  | .letE t v b lm, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiateLevelParams]
    rw [expr_inst_id_of_defined ps hnd t h.1.1, expr_inst_id_of_defined ps hnd v h.1.2,
        expr_inst_id_of_defined ps hnd b h.2]
  | .proj sn i s, h => congrArg (Expr.proj sn i) (expr_inst_id_of_defined ps hnd s h)

theorem cfkUnrenExpr_cfkRenExpr {lps : List LevelParam} (hnd : LevelParam.nodup lps = true)
    {e : Expr .anon} (hdef : e.allLevelParamsDefined lps = true) :
    cfkUnrenExpr lps (cfkRenExpr lps e) = e := by
  unfold cfkUnrenExpr
  have hlen : (lps.map Level.param).length = lps.length := List.length_map ..
  rw [← hlen, cfkRenExpr_inst hnd hlen e hdef]
  exact expr_inst_id_of_defined lps hnd e hdef

theorem cfkRenExpr_noLetE {lps : List LevelParam} :
    ∀ {e : Expr .anon}, NoLetE e → NoLetE (cfkRenExpr lps e)
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => trivial
  | .fvar _ ty, h => cfkRenExpr_noLetE (e := ty) h
  | .app _ _, ⟨h1, h2⟩ => ⟨cfkRenExpr_noLetE h1, cfkRenExpr_noLetE h2⟩
  | .lam _ _ _, ⟨h1, h2⟩ => ⟨cfkRenExpr_noLetE h1, cfkRenExpr_noLetE h2⟩
  | .forallE _ _ _, ⟨h1, h2⟩ => ⟨cfkRenExpr_noLetE h1, cfkRenExpr_noLetE h2⟩
  | .letE _ _ _ _, h => False.elim h
  | .proj _ _ s, h => cfkRenExpr_noLetE (e := s) h

/-! ## Section 2: `cfkInternEnvLevel*` & `cfkInternScratchLevel*` Exact Specs -/

theorem cfkInternEnvLevel_spec {ce : ConIxEnv} {lps : List LevelParam}
    (hce : EnvSoAInv ce) (hlt : lps.length < 2 ^ 32) (hnd : LevelParam.nodup lps = true) :
    ∀ u : Level,
      let (el', uid) := cfkInternEnvLevel ce.levels lps u
      let ce' := { ce with levels := el' }
      ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
      (isSentinel32 uid = false →
        u.allParamsDefined lps = true ∧
        LvlDenotes (ConIxArena.ofEnv ce' 64 64) uid (cfkRenLvl lps u))
  | .zero => by
    unfold cfkInternEnvLevel; dsimp only
    refine ⟨ConIxEnvExt.refl _, hce, fun _ => ⟨rfl, ?_⟩⟩
    exact .zero ((ofEnv_liveLvl_iff 64 64 0).mpr ⟨by decide, hce.wf.1⟩)
      (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo
          simp only [show isScratchHandle (0 : UInt32) = false by decide, Bool.false_eq_true, ↓reduceIte,
            env_ofEnv, u32_or_zero]; exact hce.wf.2.2.2.1)
  | .succ u => by
    unfold cfkInternEnvLevel; dsimp only
    have ih := cfkInternEnvLevel_spec hce hlt hnd u
    rcases hu : cfkInternEnvLevel ce.levels lps u with ⟨el1, uId⟩
    rw [hu] at ih; dsimp only at ih ⊢
    obtain ⟨hext1, hce1, huSpec⟩ := ih
    cases hs1 : isSentinel32 uId with
    | true => simp only [↓reduceIte]; exact ⟨hext1, hce1, fun hc => by rw [hs1] at hc; exact Bool.noConfusion hc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨huDef, huDen⟩ := huSpec hs1
      have hsc := EnvLevelSoA.mkSucc_spec hce1 huDen
      rcases h2 : el1.mkSucc uId with ⟨el2, r⟩
      rw [h2] at hsc; dsimp only at hsc ⊢
      exact ⟨hext1.trans hsc.1, hsc.2.1, fun hns => ⟨huDef, hsc.2.2 hns⟩⟩
  | .max u v => by
    unfold cfkInternEnvLevel; dsimp only
    have ih1 := cfkInternEnvLevel_spec hce hlt hnd u
    rcases hu : cfkInternEnvLevel ce.levels lps u with ⟨el1, uId⟩
    rw [hu] at ih1; dsimp only at ih1 ⊢
    obtain ⟨hext1, hce1, huSpec⟩ := ih1
    cases hs1 : isSentinel32 uId with
    | true => simp only [↓reduceIte]; exact ⟨hext1, hce1, fun hc => by rw [hs1] at hc; exact Bool.noConfusion hc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨huDef, huDen⟩ := huSpec hs1
      have ih2 := cfkInternEnvLevel_spec hce1 hlt hnd v
      rcases hv : cfkInternEnvLevel el1 lps v with ⟨el2, vId⟩
      rw [hv] at ih2; dsimp only at ih2 ⊢
      obtain ⟨hext2, hce2, hvSpec⟩ := ih2
      cases hs2 : isSentinel32 vId with
      | true => simp only [↓reduceIte]; exact ⟨hext1.trans hext2, hce2, fun hc => by rw [hs2] at hc; exact Bool.noConfusion hc⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hvDef, hvDen⟩ := hvSpec hs2
        have huDen2 := lvlDenotes_of_envExt (a₁ := ConIxArena.ofEnv { ce with levels := el1 } 64 64)
          (a₂ := ConIxArena.ofEnv { ce with levels := el2 } 64 64) (by simpa [env_ofEnv] using hext2) rfl huDen
        have hmx := mkEnvMaxExact_spec hce2 huDen2 hvDen
        unfold mkEnvMaxExactCfk; dsimp only at hmx ⊢
        rcases hm : el2.internRaw ltagMax uId vId _ with ⟨el3, r⟩
        rw [hm] at hmx; dsimp only at hmx ⊢
        exact ⟨(hext1.trans hext2).trans hmx.1, hmx.2.1,
          fun hns => ⟨by simp [Level.allParamsDefined, huDef, hvDef], hmx.2.2 hns⟩⟩
  | .imax u v => by
    unfold cfkInternEnvLevel; dsimp only
    have ih1 := cfkInternEnvLevel_spec hce hlt hnd u
    rcases hu : cfkInternEnvLevel ce.levels lps u with ⟨el1, uId⟩
    rw [hu] at ih1; dsimp only at ih1 ⊢
    obtain ⟨hext1, hce1, huSpec⟩ := ih1
    cases hs1 : isSentinel32 uId with
    | true => simp only [↓reduceIte]; exact ⟨hext1, hce1, fun hc => by rw [hs1] at hc; exact Bool.noConfusion hc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨huDef, huDen⟩ := huSpec hs1
      have ih2 := cfkInternEnvLevel_spec hce1 hlt hnd v
      rcases hv : cfkInternEnvLevel el1 lps v with ⟨el2, vId⟩
      rw [hv] at ih2; dsimp only at ih2 ⊢
      obtain ⟨hext2, hce2, hvSpec⟩ := ih2
      cases hs2 : isSentinel32 vId with
      | true => simp only [↓reduceIte]; exact ⟨hext1.trans hext2, hce2, fun hc => by rw [hs2] at hc; exact Bool.noConfusion hc⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hvDef, hvDen⟩ := hvSpec hs2
        have huDen2 := lvlDenotes_of_envExt (a₁ := ConIxArena.ofEnv { ce with levels := el1 } 64 64)
          (a₂ := ConIxArena.ofEnv { ce with levels := el2 } 64 64) (by simpa [env_ofEnv] using hext2) rfl huDen
        have him := mkEnvIMaxExact_spec hce2 huDen2 hvDen
        unfold mkEnvIMaxExactCfk; dsimp only at him ⊢
        rcases hm : el2.internRaw ltagIMax uId vId _ with ⟨el3, r⟩
        rw [hm] at him; dsimp only at him ⊢
        exact ⟨(hext1.trans hext2).trans him.1, him.2.1,
          fun hns => ⟨by simp [Level.allParamsDefined, huDef, hvDef], him.2.2 hns⟩⟩
  | .param p => by
    unfold cfkInternEnvLevel; dsimp only
    cases hnf : (cfkListIdxOf lps p 0 == notFound32) with
    | true =>
      simp only [↓reduceIte]
      exact ⟨ConIxEnvExt.refl _, hce, fun hc => by rw [isSentinel32_fallback_fs] at hc; exact Bool.noConfusion hc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : cfkListIdxOf lps p 0 ≠ notFound32 := fun h => by
        rw [h] at hnf; exact absurd hnf (by decide)
      obtain ⟨hmem, _, hren⟩ := cfkRenLvl_param_of_idx hlt hnd rfl hne
      have hpm := EnvLevelSoA.mkParam_spec hce (cfkListIdxOf lps p 0)
      rcases h2 : ce.levels.mkParam (cfkListIdxOf lps p 0) with ⟨el', r⟩
      rw [h2] at hpm; dsimp only at hpm ⊢
      exact ⟨hpm.1, hpm.2.1, fun hns => ⟨List.contains_iff_mem.mpr hmem, hren ▸ hpm.2.2 hns⟩⟩

theorem cfkInternEnvLevels_spec {lps : List LevelParam}
    (hlt : lps.length < 2 ^ 32) (hnd : LevelParam.nodup lps = true) :
    ∀ (us : List Level) (ce : ConIxEnv) (acc : Array LevelId) (accLvls : List Level),
      EnvSoAInv ce → acc.size = accLvls.length →
      (∀ i (hi : i < accLvls.length), LvlDenotes (ConIxArena.ofEnv ce 64 64) (acc.getD i 0) (accLvls[i]'hi)) →
      let (ok, el', out) := cfkInternEnvLevels lps us ce.levels acc
      let ce' := { ce with levels := el' }
      ConIxEnvExt ce ce' ∧ EnvSoAInv ce' ∧
      (ok = true →
        (∀ u ∈ us, u.allParamsDefined lps = true) ∧
        out.size = accLvls.length + us.length ∧
        ∀ i (hi : i < (accLvls ++ us.map (cfkRenLvl lps)).length),
          LvlDenotes (ConIxArena.ofEnv ce' 64 64) (out.getD i 0) ((accLvls ++ us.map (cfkRenLvl lps))[i]'hi))
  | [], ce, acc, accLvls, hce, hsz, hacc => by
    unfold cfkInternEnvLevels; dsimp only
    exact ⟨ConIxEnvExt.refl _, hce, fun _ => ⟨(fun _ h => nomatch h), by simp [hsz], by simpa using hacc⟩⟩
  | u :: rest, ce, acc, accLvls, hce, hsz, hacc => by
    unfold cfkInternEnvLevels; dsimp only
    have hu := cfkInternEnvLevel_spec hce hlt hnd u
    rcases hr : cfkInternEnvLevel ce.levels lps u with ⟨el1, uid⟩
    rw [hr] at hu; dsimp only at hu ⊢
    obtain ⟨hext1, hce1, huSpec⟩ := hu
    cases hs : isSentinel32 uid with
    | true => simp only [↓reduceIte]; exact ⟨hext1, hce1, fun h => Bool.noConfusion h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨huDef, huDen⟩ := huSpec hs
      have hacc1 : ∀ i (hi : i < (accLvls ++ [cfkRenLvl lps u]).length),
          LvlDenotes (ConIxArena.ofEnv { ce with levels := el1 } 64 64) ((acc.push uid).getD i 0)
            ((accLvls ++ [cfkRenLvl lps u])[i]'hi) := by
        intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hltA : i < accLvls.length
        · rw [array_getD_eq_getElem! _ i _ (by simp; omega), getElem!_pos _ i (by simp; omega),
              Array.getElem_push_lt (by omega), ← getElem!_pos acc i (by omega),
              ← array_getD_eq_getElem! acc i _ (by omega), List.getElem_append_left hltA]
          exact lvlDenotes_of_envExt (a₁ := ConIxArena.ofEnv ce 64 64)
            (a₂ := ConIxArena.ofEnv { ce with levels := el1 } 64 64) (by simpa [env_ofEnv] using hext1) rfl
            (hacc i hltA)
        · have heqi : i = accLvls.length := by omega
          subst heqi
          have hElem : (acc.push uid).getD accLvls.length 0 = uid := by
            rw [← hsz, array_getD_eq_getElem! _ acc.size _ (by simp),
                getElem!_pos _ acc.size (by simp), Array.getElem_push_eq]
          rw [hElem, List.getElem_append_right (Nat.le_refl _)]
          simpa using huDen
      have ih := cfkInternEnvLevels_spec hlt hnd rest { ce with levels := el1 } (acc.push uid)
        (accLvls ++ [cfkRenLvl lps u]) hce1 (by simp [hsz]) hacc1
      rcases hr2 : cfkInternEnvLevels lps rest el1 (acc.push uid) with ⟨ok2, el2, out⟩
      rw [hr2] at ih; dsimp only at ih ⊢
      obtain ⟨hext2, hce2, hok2⟩ := ih
      refine ⟨hext1.trans hext2, hce2, fun hok => ?_⟩
      obtain ⟨hdefs, houtSz, houtD⟩ := hok2 hok
      refine ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact huDef; exact hdefs x hx',
              by simp [houtSz]; omega, fun i hi => ?_⟩
      have hlist : accLvls ++ (u :: rest).map (cfkRenLvl lps) =
          (accLvls ++ [cfkRenLvl lps u]) ++ rest.map (cfkRenLvl lps) := by simp [List.append_assoc]
      have h0 := houtD i (by rw [← hlist]; exact hi)
      simpa [hlist] using h0

private theorem arenaInv_of_lvl_only_cfk {a a' : ConIxArena} (hi : ArenaInv a)
    (hext : ArenaExt a a') (hexpr : a'.scratchExprs = a.scratchExprs) (hlvl : ArenaLvlInv a') :
    ArenaInv a' :=
  arenaInv_of_same_exprCount hi hext hlvl (hexpr ▸ hi.sizesOk) (by rw [hexpr])

theorem cfkInternScratchLevel_spec {a : ConIxArena} {lps : List LevelParam} (epoch : UInt32)
    (hi : ArenaInv a) (hlt : lps.length < 2 ^ 32) (hnd : LevelParam.nodup lps = true) :
    ∀ u : Level,
      let (a', uid) := cfkInternScratchLevel a lps epoch u
      ArenaExt a a' ∧ ArenaInv a' ∧
      (isSentinel32 uid = false →
        u.allParamsDefined lps = true ∧ LvlDenotes a' uid (cfkRenLvl lps u))
  | .zero => by
    unfold cfkInternScratchLevel; dsimp only
    exact ⟨ArenaExt.refl _, hi, fun _ => ⟨rfl, hi.lvlInv.zero_denotes⟩⟩
  | .succ u => by
    unfold cfkInternScratchLevel; dsimp only
    have ih := cfkInternScratchLevel_spec epoch hi hlt hnd u
    rcases hu : cfkInternScratchLevel a lps epoch u with ⟨a1, uId⟩
    rw [hu] at ih; dsimp only at ih ⊢
    obtain ⟨hext1, hi1, huSpec⟩ := ih
    cases hs1 : isSentinel32 uId with
    | true => simp only [↓reduceIte]; exact ⟨hext1, hi1, fun hc => by rw [hs1] at hc; exact Bool.noConfusion hc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨huDef, huDen⟩ := huSpec hs1
      have hsc := mkLvlSucc_spec a1 uId epoch hi1.lvlInv huDen
      rcases h2 : a1.mkLvlSucc uId epoch with ⟨a2, r⟩
      rw [h2] at hsc; dsimp only at hsc ⊢
      cases hsr : isSentinel32 r with
      | false =>
        obtain ⟨hext2, hexpr2, hlvl2, hden2⟩ := hsc hsr
        exact ⟨hext1.trans hext2, arenaInv_of_lvl_only_cfk hi1 hext2 hexpr2 hlvl2,
               fun _ => ⟨huDef, hden2⟩⟩
      | true =>
        have ha2Eq : a2 = a1 := by
          have h0 : (a1.mkLvlSucc uId epoch).1 = a1 := by
            unfold ConIxArena.mkLvlSucc
            exact mkLvlRaw_sentinel_eq a1 ltagSucc uId 0 _ epoch
              (by change isSentinel32 (a1.mkLvlSucc uId epoch).2 = true; rw [h2]; exact hsr)
          rw [h2] at h0; exact h0
        subst ha2Eq
        exact ⟨hext1, hi1, fun hc => Bool.noConfusion hc⟩
  | .max u v => by
    unfold cfkInternScratchLevel; dsimp only
    have ih1 := cfkInternScratchLevel_spec epoch hi hlt hnd u
    rcases hu : cfkInternScratchLevel a lps epoch u with ⟨a1, uId⟩
    rw [hu] at ih1; dsimp only at ih1 ⊢
    obtain ⟨hext1, hi1, huSpec⟩ := ih1
    cases hs1 : isSentinel32 uId with
    | true => simp only [↓reduceIte]; exact ⟨hext1, hi1, fun hc => by rw [hs1] at hc; exact Bool.noConfusion hc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨huDef, huDen⟩ := huSpec hs1
      have ih2 := cfkInternScratchLevel_spec epoch hi1 hlt hnd v
      rcases hv : cfkInternScratchLevel a1 lps epoch v with ⟨a2, vId⟩
      rw [hv] at ih2; dsimp only at ih2 ⊢
      obtain ⟨hext2, hi2, hvSpec⟩ := ih2
      cases hs2 : isSentinel32 vId with
      | true => simp only [↓reduceIte]; exact ⟨hext1.trans hext2, hi2, fun hc => by rw [hs2] at hc; exact Bool.noConfusion hc⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hvDef, hvDen⟩ := hvSpec hs2
        have hmx := mkArenaMaxExact_spec a2 uId vId epoch hi2 (huDen.mono hext2) hvDen
        rcases hm : mkArenaMaxExactCfk a2 uId vId epoch with ⟨a3, r⟩
        rw [hm] at hmx; dsimp only at hmx ⊢
        exact ⟨(hext1.trans hext2).trans hmx.1, hmx.2.1,
          fun hns => ⟨by simp [Level.allParamsDefined, huDef, hvDef], hmx.2.2 hns⟩⟩
  | .imax u v => by
    unfold cfkInternScratchLevel; dsimp only
    have ih1 := cfkInternScratchLevel_spec epoch hi hlt hnd u
    rcases hu : cfkInternScratchLevel a lps epoch u with ⟨a1, uId⟩
    rw [hu] at ih1; dsimp only at ih1 ⊢
    obtain ⟨hext1, hi1, huSpec⟩ := ih1
    cases hs1 : isSentinel32 uId with
    | true => simp only [↓reduceIte]; exact ⟨hext1, hi1, fun hc => by rw [hs1] at hc; exact Bool.noConfusion hc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨huDef, huDen⟩ := huSpec hs1
      have ih2 := cfkInternScratchLevel_spec epoch hi1 hlt hnd v
      rcases hv : cfkInternScratchLevel a1 lps epoch v with ⟨a2, vId⟩
      rw [hv] at ih2; dsimp only at ih2 ⊢
      obtain ⟨hext2, hi2, hvSpec⟩ := ih2
      cases hs2 : isSentinel32 vId with
      | true => simp only [↓reduceIte]; exact ⟨hext1.trans hext2, hi2, fun hc => by rw [hs2] at hc; exact Bool.noConfusion hc⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hvDef, hvDen⟩ := hvSpec hs2
        have him := mkArenaIMaxExact_spec a2 uId vId epoch hi2 (huDen.mono hext2) hvDen
        rcases hm : mkArenaIMaxExactCfk a2 uId vId epoch with ⟨a3, r⟩
        rw [hm] at him; dsimp only at him ⊢
        exact ⟨(hext1.trans hext2).trans him.1, him.2.1,
          fun hns => ⟨by simp [Level.allParamsDefined, huDef, hvDef], him.2.2 hns⟩⟩
  | .param p => by
    unfold cfkInternScratchLevel; dsimp only
    cases hnf : (cfkListIdxOf lps p 0 == notFound32) with
    | true =>
      simp only [↓reduceIte]
      exact ⟨ArenaExt.refl _, hi, fun hc => by rw [isSentinel32_fallback_fs] at hc; exact Bool.noConfusion hc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : cfkListIdxOf lps p 0 ≠ notFound32 := fun h => by
        rw [h] at hnf; exact absurd hnf (by decide)
      obtain ⟨hmem, _, hren⟩ := cfkRenLvl_param_of_idx hlt hnd rfl hne
      have hpm := mkLvlParam_spec a (cfkListIdxOf lps p 0) epoch hi.lvlInv
      rcases h2 : a.mkLvlParam (cfkListIdxOf lps p 0) epoch with ⟨a', r⟩
      rw [h2] at hpm; dsimp only at hpm ⊢
      cases hsr : isSentinel32 r with
      | false =>
        obtain ⟨hext', hexpr', hlvl', hden'⟩ := hpm hsr
        exact ⟨hext', arenaInv_of_lvl_only_cfk hi hext' hexpr' hlvl',
               fun _ => ⟨List.contains_iff_mem.mpr hmem, hren ▸ hden'⟩⟩
      | true =>
        have haEq : a' = a := by
          have h0 : (a.mkLvlParam (cfkListIdxOf lps p 0) epoch).1 = a := by
            unfold ConIxArena.mkLvlParam
            exact mkLvlRaw_sentinel_eq a ltagParam (cfkListIdxOf lps p 0) 0 lflagHasParam epoch
              (by change isSentinel32 (a.mkLvlParam (cfkListIdxOf lps p 0) epoch).2 = true; rw [h2]; exact hsr)
          rw [h2] at h0; exact h0
        subst haEq
        exact ⟨ArenaExt.refl _, hi, fun hc => Bool.noConfusion hc⟩

theorem cfkInternScratchLevels_spec {lps : List LevelParam} (epoch : UInt32)
    (hlt : lps.length < 2 ^ 32) (hnd : LevelParam.nodup lps = true) :
    ∀ (us : List Level) (a : ConIxArena) (acc : Array LevelId) (accLvls : List Level),
      ArenaInv a → acc.size = accLvls.length →
      (∀ i (hi : i < accLvls.length), LvlDenotes a (acc.getD i 0) (accLvls[i]'hi)) →
      let (ok, a', out) := cfkInternScratchLevels lps epoch us a acc
      ArenaExt a a' ∧ ArenaInv a' ∧
      (ok = true →
        (∀ u ∈ us, u.allParamsDefined lps = true) ∧
        out.size = accLvls.length + us.length ∧
        ∀ i (hi : i < (accLvls ++ us.map (cfkRenLvl lps)).length),
          LvlDenotes a' (out.getD i 0) ((accLvls ++ us.map (cfkRenLvl lps))[i]'hi))
  | [], a, acc, accLvls, hi, hsz, hacc => by
    unfold cfkInternScratchLevels; dsimp only
    exact ⟨ArenaExt.refl _, hi, fun _ => ⟨(fun _ h => nomatch h), by simp [hsz], by simpa using hacc⟩⟩
  | u :: rest, a, acc, accLvls, hi, hsz, hacc => by
    unfold cfkInternScratchLevels; dsimp only
    have hu := cfkInternScratchLevel_spec epoch hi hlt hnd u
    rcases hr : cfkInternScratchLevel a lps epoch u with ⟨a1, uid⟩
    rw [hr] at hu; dsimp only at hu ⊢
    obtain ⟨hext1, hi1, huSpec⟩ := hu
    cases hs : isSentinel32 uid with
    | true => simp only [↓reduceIte]; exact ⟨hext1, hi1, fun h => Bool.noConfusion h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨huDef, huDen⟩ := huSpec hs
      have hacc1 : ∀ i (hi' : i < (accLvls ++ [cfkRenLvl lps u]).length),
          LvlDenotes a1 ((acc.push uid).getD i 0) ((accLvls ++ [cfkRenLvl lps u])[i]'hi') := by
        intro i hi'
        simp only [List.length_append, List.length_singleton] at hi'
        by_cases hltA : i < accLvls.length
        · rw [array_getD_eq_getElem! _ i _ (by simp; omega), getElem!_pos _ i (by simp; omega),
              Array.getElem_push_lt (by omega), ← getElem!_pos acc i (by omega),
              ← array_getD_eq_getElem! acc i _ (by omega), List.getElem_append_left hltA]
          exact (hacc i hltA).mono hext1
        · have heqi : i = accLvls.length := by omega
          subst heqi
          have hElem : (acc.push uid).getD accLvls.length 0 = uid := by
            rw [← hsz, array_getD_eq_getElem! _ acc.size _ (by simp),
                getElem!_pos _ acc.size (by simp), Array.getElem_push_eq]
          rw [hElem, List.getElem_append_right (Nat.le_refl _)]
          simpa using huDen
      have ih := cfkInternScratchLevels_spec epoch hlt hnd rest a1 (acc.push uid)
        (accLvls ++ [cfkRenLvl lps u]) hi1 (by simp [hsz]) hacc1
      rcases hr2 : cfkInternScratchLevels lps epoch rest a1 (acc.push uid) with ⟨ok2, a2, out⟩
      rw [hr2] at ih; dsimp only at ih ⊢
      obtain ⟨hext2, hi2, hok2⟩ := ih
      refine ⟨hext1.trans hext2, hi2, fun hok => ?_⟩
      obtain ⟨hdefs, houtSz, houtD⟩ := hok2 hok
      refine ⟨fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact huDef; exact hdefs x hx',
              by simp [houtSz]; omega, fun i hi' => ?_⟩
      have hlist : accLvls ++ (u :: rest).map (cfkRenLvl lps) =
          (accLvls ++ [cfkRenLvl lps u]) ++ rest.map (cfkRenLvl lps) := by simp [List.append_assoc]
      have h0 := houtD i (by rw [← hlist]; exact hi')
      simpa [hlist] using h0

/-! ## Section 3: `StoreNoEmptyKeys`, `ceMapKeyFrom`, & `khm_exprMapKeys` -/

/-- No constant, type, value, recursor rule, or projection entry stored in `env` contains an
internal `conIxEmptyKey` sentinel. -/
@[expose] def ConstInfoNoEmptyKeys : ConstantInfo .anon → Prop
  | .axiomInfo cv => ¬ isConIxEmptyKey cv.name ∧ ExprNoEmptyKeys cv.type
  | .defnInfo cv v _ => ¬ isConIxEmptyKey cv.name ∧ ExprNoEmptyKeys cv.type ∧ ExprNoEmptyKeys v
  | .thmInfo cv v => ¬ isConIxEmptyKey cv.name ∧ ExprNoEmptyKeys cv.type ∧ ExprNoEmptyKeys v
  | .ctorInfo cv _ _ => ¬ isConIxEmptyKey cv.name ∧ ExprNoEmptyKeys cv.type
  | .indInfo cv _ => ¬ isConIxEmptyKey cv.name ∧ ExprNoEmptyKeys cv.type
  | .recInfo cv _ _ rules => ¬ isConIxEmptyKey cv.name ∧ ExprNoEmptyKeys cv.type ∧
      ∀ rl ∈ rules, ¬ isConIxEmptyKey rl.ctor ∧ ExprNoEmptyKeys rl.rhs ∧
        match rl.fire with
        | .nested _ pins => ∀ p ∈ pins, ExprNoEmptyKeys p
        | _ => True
  | .projInfo tbl => ¬ isConIxEmptyKey tbl.structName ∧ ¬ isConIxEmptyKey tbl.ctor ∧
      ∀ b ∈ tbl.bodies, ExprNoEmptyKeys b

@[expose] def StoreNoEmptyKeys (env : Env .anon) : Prop :=
  ∀ ci ∈ env.consts, ConstInfoNoEmptyKeys ci

/-- Global injectivity of `ce.keyOfCid` over ALL `ConstId`s (pinned, user, and empty sentinels). -/
@[expose] def GlobalKeyInj (ce : ConIxEnv) : Prop :=
  ∀ {c₁ c₂ : ConstId}, ce.keyOfCid c₁ = ce.keyOfCid c₂ → c₁ = c₂

/-- Key morphism transporting ONLY slots that were still `isConIxEmptyKey` in `ce₁` to their
new keys in `ce₂`, while acting as the identity on all real keys AND all slots already bound in `ce₁`. -/
@[expose] noncomputable def ceMapKeyFrom (ce₁ ce₂ : ConIxEnv) : Key .anon → Key .anon
  | .aux (.aux (.id a) .projTable) (.projFn idx) =>
      open Classical in
      if a = conIxZeroAddr ∧ isConIxEmptyKey (ce₁.keyOfCid (UInt32.ofNat idx)) then
        ce₂.keyOfCid (UInt32.ofNat idx)
      else .aux (.aux (.id a) .projTable) (.projFn idx)
  | k => k

theorem ceMapKeyFrom_eq_self {ce₁ ce₂ : ConIxEnv} {k : Key .anon} (hk : ¬ isConIxEmptyKey k) :
    ceMapKeyFrom ce₁ ce₂ k = k := by
  unfold ceMapKeyFrom; split
  · next a idx =>
    have hne : a ≠ conIxZeroAddr := hk
    simp [hne]
  · rfl

theorem ceMapKeyFrom_keyOfCid {ce₁ ce₂ : ConIxEnv} (hext : ConIxEnvExt ce₁ ce₂)
    (hclean₁ : ConIxEnvKeysClean ce₁) (cid : ConstId) :
    ceMapKeyFrom ce₁ ce₂ (ce₁.keyOfCid cid) = ce₂.keyOfCid cid := by
  by_cases hem : isConIxEmptyKey (ce₁.keyOfCid cid)
  · have hEq := hclean₁.emptyIdx cid hem
    rw [hEq]
    unfold ceMapKeyFrom conIxEmptyKey
    simp only [UInt32.ofNat_toNat, true_and, hem, ↓reduceIte]
  · rw [ceMapKeyFrom_eq_self hem, hext.keysAgree cid hem]

theorem ceMapKeyFrom_ne_pinned_role {ce₁ ce₂ : ConIxEnv}
    (hclean₁ : ConIxEnvKeysClean ce₁) (hclean₂ : ConIxEnvKeysClean ce₂) (hinj₂ : GlobalKeyInj ce₂)
    {k : Key .anon} (hk : isConIxEmptyKey k) {r : Role} {pin : ConstId}
    (hpin : cidToRole? pin = some r) :
    ceMapKeyFrom ce₁ ce₂ k ≠ .role r := by
  cases k with
  | role _ | id _ => exact False.elim hk
  | aux outer inner =>
    cases outer with
    | role _ | id _ => exact False.elim hk
    | aux a0 tag0 =>
      cases a0 with
      | role _ | aux _ _ => exact False.elim hk
      | id a =>
        cases tag0 with
        | projTable =>
          cases inner with
          | projFn idx =>
            have ha : a = conIxZeroAddr := hk
            subst ha
            unfold ceMapKeyFrom
            by_cases hem : isConIxEmptyKey (ce₁.keyOfCid (UInt32.ofNat idx))
            · simp only [true_and, hem, ↓reduceIte]
              intro heq
              have hpin2 : ce₂.keyOfCid pin = .role r := hclean₂.roles pin r hpin
              have hcidEq : UInt32.ofNat idx = pin := hinj₂ (heq.trans hpin2.symm)
              rw [hcidEq, hclean₁.roles pin r hpin] at hem
              exact not_isConIxEmptyKey_role r hem
            · simp only [true_and, hem, ↓reduceIte]
              intro h; exact nomatch h
          | _ => exact False.elim hk
        | _ => exact False.elim hk

theorem exprMapKeys_eq_self_of_noEmptyKeys_gen {σ : Key .anon → Key .anon}
    (hfix : ∀ k, ¬ isConIxEmptyKey k → σ k = k) :
    ∀ {E : Expr .anon}, ExprNoEmptyKeys E → exprMapKeys σ E = E
  | .bvar _, _ | .sort _, _ | .lit _, _ => rfl
  | .fvar i _, h => congrArg (Expr.fvar i) (exprMapKeys_eq_self_of_noEmptyKeys_gen hfix h)
  | .const k us, h => by simp [exprMapKeys, hfix k h]
  | .app _ _, ⟨h1, h2⟩ => by
    simp [exprMapKeys, exprMapKeys_eq_self_of_noEmptyKeys_gen hfix h1, exprMapKeys_eq_self_of_noEmptyKeys_gen hfix h2]
  | .lam _ _ _, ⟨h1, h2⟩ => by
    simp [exprMapKeys, exprMapKeys_eq_self_of_noEmptyKeys_gen hfix h1, exprMapKeys_eq_self_of_noEmptyKeys_gen hfix h2]
  | .forallE _ _ _, ⟨h1, h2⟩ => by
    simp [exprMapKeys, exprMapKeys_eq_self_of_noEmptyKeys_gen hfix h1, exprMapKeys_eq_self_of_noEmptyKeys_gen hfix h2]
  | .letE _ _ _ _, ⟨h1, h2, h3⟩ => by
    simp [exprMapKeys, exprMapKeys_eq_self_of_noEmptyKeys_gen hfix h1,
          exprMapKeys_eq_self_of_noEmptyKeys_gen hfix h2, exprMapKeys_eq_self_of_noEmptyKeys_gen hfix h3]
  | .proj sn i _, ⟨h1, h2⟩ => by
    simp [exprMapKeys, hfix sn h1, exprMapKeys_eq_self_of_noEmptyKeys_gen hfix h2]

theorem exprNoEmptyKeys_instLevels (ps : List LevelParam) (us : List Level) :
    ∀ {E : Expr .anon}, ExprNoEmptyKeys E → ExprNoEmptyKeys (E.instantiateLevelParams ps us)
  | .bvar _, _ | .sort _, _ | .lit _, _ => trivial
  | .fvar _ ty, h => exprNoEmptyKeys_instLevels ps us (E := ty) h
  | .const _ _, h => h
  | .app _ _, ⟨h1, h2⟩ => ⟨exprNoEmptyKeys_instLevels ps us h1, exprNoEmptyKeys_instLevels ps us h2⟩
  | .lam _ _ _, ⟨h1, h2⟩ => ⟨exprNoEmptyKeys_instLevels ps us h1, exprNoEmptyKeys_instLevels ps us h2⟩
  | .forallE _ _ _, ⟨h1, h2⟩ => ⟨exprNoEmptyKeys_instLevels ps us h1, exprNoEmptyKeys_instLevels ps us h2⟩
  | .letE _ _ _ _, ⟨h1, h2, h3⟩ =>
    ⟨exprNoEmptyKeys_instLevels ps us h1, exprNoEmptyKeys_instLevels ps us h2, exprNoEmptyKeys_instLevels ps us h3⟩
  | .proj _ _ _, ⟨h1, h2⟩ => ⟨h1, exprNoEmptyKeys_instLevels ps us h2⟩

theorem exprMapKeys_getAppArgs (σ : Key .anon → Key .anon) :
    ∀ E : Expr .anon, (exprMapKeys σ E).getAppArgs = E.getAppArgs.map (exprMapKeys σ)
  | .app f x => by simp [exprMapKeys, Expr.getAppArgs, exprMapKeys_getAppArgs σ f]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

theorem exprMapKeys_mkAppN (σ : Key .anon → Key .anon) :
    ∀ (f : Expr .anon) (as : List (Expr .anon)),
      exprMapKeys σ (Expr.mkAppN f as) = Expr.mkAppN (exprMapKeys σ f) (as.map (exprMapKeys σ))
  | _, [] => rfl
  | f, a :: as => by
    simp only [Expr.mkAppN, List.map_cons]
    exact exprMapKeys_mkAppN σ (.app f a) as

theorem exprMapKeys_liftLooseBVars (σ : Key .anon → Key .anon) (amt : Nat) :
    ∀ (E : Expr .anon) (c : Nat),
      exprMapKeys σ (Expr.liftLooseBVars amt c E) = Expr.liftLooseBVars amt c (exprMapKeys σ E)
  | .bvar i, c => by unfold Expr.liftLooseBVars; by_cases h : i ≥ c <;> simp [h, exprMapKeys]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f x, c => by simp [Expr.liftLooseBVars, exprMapKeys, exprMapKeys_liftLooseBVars σ amt f c, exprMapKeys_liftLooseBVars σ amt x c]
  | .lam t b _, c => by simp [Expr.liftLooseBVars, exprMapKeys, exprMapKeys_liftLooseBVars σ amt t c, exprMapKeys_liftLooseBVars σ amt b (c + 1)]
  | .forallE t b _, c => by simp [Expr.liftLooseBVars, exprMapKeys, exprMapKeys_liftLooseBVars σ amt t c, exprMapKeys_liftLooseBVars σ amt b (c + 1)]
  | .letE t v b _, c => by
    simp [Expr.liftLooseBVars, exprMapKeys, exprMapKeys_liftLooseBVars σ amt t c,
          exprMapKeys_liftLooseBVars σ amt v c, exprMapKeys_liftLooseBVars σ amt b (c + 1)]
  | .proj _ _ s, c => by simp [Expr.liftLooseBVars, exprMapKeys, exprMapKeys_liftLooseBVars σ amt s c]

theorem exprMapKeys_instantiate1 (σ : Key .anon → Key .anon) (v : Expr .anon) :
    ∀ (E : Expr .anon) (k : Nat),
      exprMapKeys σ (E.instantiate1 v k) = (exprMapKeys σ E).instantiate1 (exprMapKeys σ v) k
  | .bvar i, k => by
    unfold Expr.instantiate1
    by_cases h1 : i = k
    · simp [h1, exprMapKeys]
    · by_cases h2 : i > k <;> simp [h1, h2, exprMapKeys]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f x, k => by simp [Expr.instantiate1, exprMapKeys, exprMapKeys_instantiate1 σ v f k, exprMapKeys_instantiate1 σ v x k]
  | .lam t b _, k => by simp [Expr.instantiate1, exprMapKeys, exprMapKeys_instantiate1 σ v t k, exprMapKeys_instantiate1 σ v b (k + 1)]
  | .forallE t b _, k => by simp [Expr.instantiate1, exprMapKeys, exprMapKeys_instantiate1 σ v t k, exprMapKeys_instantiate1 σ v b (k + 1)]
  | .letE t x b _, k => by
    simp [Expr.instantiate1, exprMapKeys, exprMapKeys_instantiate1 σ v t k,
          exprMapKeys_instantiate1 σ v x k, exprMapKeys_instantiate1 σ v b (k + 1)]
  | .proj _ _ s, k => by simp [Expr.instantiate1, exprMapKeys, exprMapKeys_instantiate1 σ v s k]

theorem exprMapKeys_instantiate1Lift (σ : Key .anon → Key .anon) (v : Expr .anon) :
    ∀ (E : Expr .anon) (k : Nat),
      exprMapKeys σ (E.instantiate1Lift v k) = (exprMapKeys σ E).instantiate1Lift (exprMapKeys σ v) k
  | .bvar i, k => by
    unfold Expr.instantiate1Lift
    by_cases h1 : i = k
    · simp only [h1, ↓reduceIte, exprMapKeys]; exact exprMapKeys_liftLooseBVars σ k v 0
    · by_cases h2 : i > k <;> simp [h1, h2, exprMapKeys]
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f x, k => by simp [Expr.instantiate1Lift, exprMapKeys, exprMapKeys_instantiate1Lift σ v f k, exprMapKeys_instantiate1Lift σ v x k]
  | .lam t b _, k => by simp [Expr.instantiate1Lift, exprMapKeys, exprMapKeys_instantiate1Lift σ v t k, exprMapKeys_instantiate1Lift σ v b (k + 1)]
  | .forallE t b _, k => by simp [Expr.instantiate1Lift, exprMapKeys, exprMapKeys_instantiate1Lift σ v t k, exprMapKeys_instantiate1Lift σ v b (k + 1)]
  | .letE t x b _, k => by
    simp [Expr.instantiate1Lift, exprMapKeys, exprMapKeys_instantiate1Lift σ v t k,
          exprMapKeys_instantiate1Lift σ v x k, exprMapKeys_instantiate1Lift σ v b (k + 1)]
  | .proj _ _ s, k => by simp [Expr.instantiate1Lift, exprMapKeys, exprMapKeys_instantiate1Lift σ v s k]

theorem exprMapKeys_instantiateList (σ : Key .anon → Key .anon) (vs : List (Expr .anon))
    (E : Expr .anon) (k : Nat) :
    exprMapKeys σ (E.instantiateList vs k) = (exprMapKeys σ E).instantiateList (vs.map (exprMapKeys σ)) k := by
  cases E with
  | bvar i =>
    dsimp only [exprMapKeys]
    unfold Expr.instantiateList
    by_cases hlt : i < k
    · simp [hlt, exprMapKeys]
    · simp only [hlt, ↓reduceIte, List.length_map]
      by_cases h2 : i - k < vs.length
      · simp only [h2, ↓reduceDIte, List.getElem_map]
        have htk : (vs.map (exprMapKeys σ)).take (i - k) = (vs.take (i - k)).map (exprMapKeys σ) :=
          (List.map_take).symm
        rw [htk]
        exact exprMapKeys_instantiateList σ (vs.take (i - k)) vs[i - k] k
      · simp [h2, exprMapKeys]
  | fvar _ _ | sort _ | const _ _ | lit _ => simp [Expr.instantiateList, exprMapKeys]
  | app f x => simp [Expr.instantiateList, exprMapKeys, exprMapKeys_instantiateList σ vs f k, exprMapKeys_instantiateList σ vs x k]
  | lam t b _ => simp [Expr.instantiateList, exprMapKeys, exprMapKeys_instantiateList σ vs t k, exprMapKeys_instantiateList σ vs b (k + 1)]
  | forallE t b _ => simp [Expr.instantiateList, exprMapKeys, exprMapKeys_instantiateList σ vs t k, exprMapKeys_instantiateList σ vs b (k + 1)]
  | letE t x b _ =>
    simp [Expr.instantiateList, exprMapKeys, exprMapKeys_instantiateList σ vs t k,
          exprMapKeys_instantiateList σ vs x k, exprMapKeys_instantiateList σ vs b (k + 1)]
  | proj _ _ s => simp [Expr.instantiateList, exprMapKeys, exprMapKeys_instantiateList σ vs s k]
termination_by (vs.length, sizeOf E)
decreasing_by
  all_goals simp_wf
  · left; exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) h2
  all_goals right; omega

theorem exprMapKeys_abstract1 (σ : Key .anon → Key .anon) (fid : Nat) :
    ∀ (E : Expr .anon) (k : Nat),
      exprMapKeys σ (E.abstract1 fid k) = (exprMapKeys σ E).abstract1 fid k
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar i ty, k => by unfold Expr.abstract1; by_cases h : i = fid <;> simp [h, exprMapKeys]
  | .app f x, k => by simp [Expr.abstract1, exprMapKeys, exprMapKeys_abstract1 σ fid f k, exprMapKeys_abstract1 σ fid x k]
  | .lam t b _, k => by simp [Expr.abstract1, exprMapKeys, exprMapKeys_abstract1 σ fid t k, exprMapKeys_abstract1 σ fid b (k + 1)]
  | .forallE t b _, k => by simp [Expr.abstract1, exprMapKeys, exprMapKeys_abstract1 σ fid t k, exprMapKeys_abstract1 σ fid b (k + 1)]
  | .letE t v b _, k => by
    simp [Expr.abstract1, exprMapKeys, exprMapKeys_abstract1 σ fid t k,
          exprMapKeys_abstract1 σ fid v k, exprMapKeys_abstract1 σ fid b (k + 1)]
  | .proj _ _ s, k => by simp [Expr.abstract1, exprMapKeys, exprMapKeys_abstract1 σ fid s k]

theorem exprMapKeys_instLevels (σ : Key .anon → Key .anon) (ps : List LevelParam) (us : List Level) :
    ∀ E : Expr .anon,
      exprMapKeys σ (E.instantiateLevelParams ps us) = (exprMapKeys σ E).instantiateLevelParams ps us
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar i ty => congrArg (Expr.fvar i) (exprMapKeys_instLevels σ ps us ty)
  | .app f x => congrArg2 Expr.app (exprMapKeys_instLevels σ ps us f) (exprMapKeys_instLevels σ ps us x)
  | .lam t b mb => by simp [exprMapKeys, Expr.instantiateLevelParams, exprMapKeys_instLevels σ ps us t, exprMapKeys_instLevels σ ps us b]
  | .forallE t b mb => by simp [exprMapKeys, Expr.instantiateLevelParams, exprMapKeys_instLevels σ ps us t, exprMapKeys_instLevels σ ps us b]
  | .letE t v b lm => by
    simp [exprMapKeys, Expr.instantiateLevelParams, exprMapKeys_instLevels σ ps us t,
          exprMapKeys_instLevels σ ps us v, exprMapKeys_instLevels σ ps us b]
  | .proj sn i s => congrArg (Expr.proj (σ sn) i) (exprMapKeys_instLevels σ ps us s)

theorem exprMapKeys_zeta (σ : Key .anon → Key .anon) :
    ∀ E : Expr .anon, exprMapKeys σ (zeta E) = zeta (exprMapKeys σ E)
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar i ty => congrArg (Expr.fvar i) (exprMapKeys_zeta σ ty)
  | .app f x => congrArg2 Expr.app (exprMapKeys_zeta σ f) (exprMapKeys_zeta σ x)
  | .lam t b _ => by simp [zeta, exprMapKeys, exprMapKeys_zeta σ t, exprMapKeys_zeta σ b]
  | .forallE t b _ => by simp [zeta, exprMapKeys, exprMapKeys_zeta σ t, exprMapKeys_zeta σ b]
  | .letE _ v b _ => by
    simp only [zeta, exprMapKeys]
    rw [exprMapKeys_instantiate1Lift, exprMapKeys_zeta σ b, exprMapKeys_zeta σ v]
  | .proj sn i s => congrArg (Expr.proj (σ sn) i) (exprMapKeys_zeta σ s)

theorem exprMapKeys_renFV (σ : Key .anon → Key .anon) (ρ : Nat → Nat) :
    ∀ E : Expr .anon, exprMapKeys σ (E.renFV ρ) = (exprMapKeys σ E).renFV ρ
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar i ty => congrArg (Expr.fvar (ρ i)) (exprMapKeys_renFV σ ρ ty)
  | .app f x => congrArg2 Expr.app (exprMapKeys_renFV σ ρ f) (exprMapKeys_renFV σ ρ x)
  | .lam t b _ => by simp [Expr.renFV, exprMapKeys, exprMapKeys_renFV σ ρ t, exprMapKeys_renFV σ ρ b]
  | .forallE t b _ => by simp [Expr.renFV, exprMapKeys, exprMapKeys_renFV σ ρ t, exprMapKeys_renFV σ ρ b]
  | .letE t v b _ => by
    simp [Expr.renFV, exprMapKeys, exprMapKeys_renFV σ ρ t, exprMapKeys_renFV σ ρ v, exprMapKeys_renFV σ ρ b]
  | .proj sn i s => congrArg (Expr.proj (σ sn) i) (exprMapKeys_renFV σ ρ s)

theorem exprMapKeys_renCanon (σ : Key .anon → Key .anon) (t : ScopedFVarTable) (E : Expr .anon) :
    renCanon t (exprMapKeys σ E) = exprMapKeys σ (renCanon t E) := by
  unfold renCanon
  rw [renFVarExpr_eq_renFV, renFVarExpr_eq_renFV, ← exprMapKeys_zeta, ← exprMapKeys_renFV]

theorem exprMapKeys_occFVar (σ : Key .anon → Key .anon) :
    ∀ (E : Expr .anon) (v : Nat), OccFVarExpr (exprMapKeys σ E) v ↔ OccFVarExpr E v
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => Iff.rfl
  | .fvar _ ty, v => or_congr Iff.rfl (exprMapKeys_occFVar σ ty v)
  | .app f x, v | .lam f x _, v | .forallE f x _, v =>
    or_congr (exprMapKeys_occFVar σ f v) (exprMapKeys_occFVar σ x v)
  | .letE t x b _, v =>
    or_congr (exprMapKeys_occFVar σ t v) (or_congr (exprMapKeys_occFVar σ x v) (exprMapKeys_occFVar σ b v))
  | .proj _ _ s, v => exprMapKeys_occFVar σ s v

theorem exprMapKeys_fVarsOrdered (σ : Key .anon → Key .anon) {S : Nat → Prop} :
    ∀ E : Expr .anon, FVarsOrdered S (exprMapKeys σ E) ↔ FVarsOrdered S E
  | .bvar _ | .sort _ | .const _ _ | .lit _ => Iff.rfl
  | .fvar _ ty => and_congr Iff.rfl (exprMapKeys_fVarsOrdered σ ty)
  | .app f x | .lam f x _ | .forallE f x _ =>
    and_congr (exprMapKeys_fVarsOrdered σ f) (exprMapKeys_fVarsOrdered σ x)
  | .letE t v b _ =>
    and_congr (exprMapKeys_fVarsOrdered σ t) (and_congr (exprMapKeys_fVarsOrdered σ v) (exprMapKeys_fVarsOrdered σ b))
  | .proj _ _ s => exprMapKeys_fVarsOrdered σ s

theorem exprMapKeys_levelEquiv (σ : Key .anon → Key .anon) {E₁ E₂ : Expr .anon}
    (h : LevelEquivExpr E₁ E₂) : LevelEquivExpr (exprMapKeys σ E₁) (exprMapKeys σ E₂) := by
  induction h with
  | bvar => exact .bvar
  | fvar _ ih => exact .fvar ih
  | sort hu => exact .sort hu
  | const hus => exact .const hus
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | forallE _ _ ih1 ih2 => exact .forallE ih1 ih2
  | lit => exact .lit
  | proj _ ih => exact .proj ih

private theorem exprMapKeys_peelNeverPis (σ : Key .anon → Key .anon) :
    ∀ (n : Nat) (E : Expr .anon),
      (exprMapKeys σ E).peelNeverPis n = (E.peelNeverPis n).map (exprMapKeys σ)
  | 0, _ => rfl
  | n + 1, .forallE _ b m => by
    simp only [exprMapKeys, Expr.peelNeverPis]
    cases m.pw.isNever <;> simp [exprMapKeys_peelNeverPis σ n b]
  | _ + 1, .bvar _ | _ + 1, .fvar _ _ | _ + 1, .sort _ | _ + 1, .const _ _ | _ + 1, .lit _
  | _ + 1, .app _ _ | _ + 1, .lam _ _ _ | _ + 1, .letE _ _ _ _ | _ + 1, .proj _ _ _ => rfl

private theorem exprMapKeys_residualPW (σ : Key .anon → Key .anon) :
    ∀ o : Option (Expr .anon), residualPW (o.map (exprMapKeys σ)) = residualPW o
  | none => rfl
  | some (.sort _) => rfl
  | some (.bvar _) | some (.fvar _ _) | some (.const _ _) | some (.lit _)
  | some (.app _ _) | some (.lam _ _ _) | some (.forallE _ _ _)
  | some (.letE _ _ _ _) | some (.proj _ _ _) => rfl

private theorem exprMapKeys_headTypePW {env : Env .anon} (hne : StoreNoEmptyKeys env)
    {σ : Key .anon → Key .anon} (hfix : ∀ k, ¬ isConIxEmptyKey k → σ k = k)
    (fn : Expr .anon) (n : Nat) {pw : PropWhen} (hht : headTypePW env.find? fn n = some pw) :
    headTypePW env.find? (exprMapKeys σ fn) n = some pw := by
  cases fn with
  | const I us =>
    unfold headTypePW at hht ⊢
    cases hf : env.find? I with
    | none => rw [hf] at hht; exact nomatch hht
    | some ci =>
      have hciNE := hne ci (List.mem_of_find?_eq_some hf)
      have hI : ¬ isConIxEmptyKey I := by
        have hnm : ci.name = I := beq_iff_eq.mp (by simpa using List.find?_some hf)
        rw [← hnm]
        cases ci with
        | projInfo _ => rw [hf] at hht; exact nomatch hht
        | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | indInfo _ _ | recInfo _ _ _ _ =>
          exact hciNE.1
      simp only [exprMapKeys, hfix I hI]
      exact hht
  | fvar _ ty =>
    unfold headTypePW at hht ⊢
    simp only [exprMapKeys, exprMapKeys_peelNeverPis, exprMapKeys_residualPW]
    exact hht
  | bvar _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    exact hht

private theorem exprMapKeys_typeSortPW {env : Env .anon} (hne : StoreNoEmptyKeys env)
    {σ : Key .anon → Key .anon} (hfix : ∀ k, ¬ isConIxEmptyKey k → σ k = k)
    {T : Expr .anon} {pw : PropWhen} (h : typeSortPW env.find? T = some pw) :
    typeSortPW env.find? (exprMapKeys σ T) = some pw := by
  cases T with
  | forallE _ _ _ | sort _ => exact h
  | app f x =>
    unfold typeSortPW at h ⊢
    dsimp only [exprMapKeys]
    rw [show ((exprMapKeys σ f).app (exprMapKeys σ x)) = exprMapKeys σ (f.app x) from rfl,
        exprMapKeys_getAppFn, exprMapKeys_numArgs]
    exact exprMapKeys_headTypePW hne hfix _ _ h
  | const I us =>
    unfold typeSortPW at h ⊢
    exact exprMapKeys_headTypePW hne hfix (.const I us) 0 h
  | fvar i ty =>
    unfold typeSortPW at h ⊢
    exact exprMapKeys_headTypePW hne hfix (.fvar i ty) 0 h
  | bvar _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ => exact h

private theorem exprMapKeys_headProofPW {env : Env .anon} (hne : StoreNoEmptyKeys env)
    {σ : Key .anon → Key .anon} (hfix : ∀ k, ¬ isConIxEmptyKey k → σ k = k)
    (fn : Expr .anon) {pw : PropWhen} (hp : headProofPW env.find? fn = some pw) :
    headProofPW env.find? (exprMapKeys σ fn) = some pw := by
  cases fn with
  | const c us =>
    unfold headProofPW at hp ⊢
    cases hf : env.find? c with
    | none => rw [hf] at hp; exact nomatch hp
    | some ci =>
      have hciNE := hne ci (List.mem_of_find?_eq_some hf)
      have hc : ¬ isConIxEmptyKey c := by
        have hnm : ci.name = c := beq_iff_eq.mp (by simpa using List.find?_some hf)
        rw [← hnm]
        cases ci with
        | projInfo _ => rw [hf] at hp; exact nomatch hp
        | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | indInfo _ _ | recInfo _ _ _ _ =>
          exact hciNE.1
      simp only [exprMapKeys, hfix c hc]; exact hp
  | fvar _ ty =>
    unfold headProofPW at hp ⊢
    simp only [exprMapKeys]
    exact exprMapKeys_typeSortPW hne hfix hp
  | sort _ | forallE _ _ _ | lit _ | bvar _ | app _ _ | lam _ _ _ | letE _ _ _ _ | proj _ _ _ =>
    exact hp

private theorem exprMapKeys_isProofFast {env : Env .anon} (hne : StoreNoEmptyKeys env)
    {σ : Key .anon → Key .anon} (hfix : ∀ k, ¬ isConIxEmptyKey k → σ k = k)
    {a : Expr .anon} (h : isProofFast env.find? a = true) :
    isProofFast env.find? (exprMapKeys σ a) = true := by
  unfold isProofFast at h ⊢
  cases hp : proofPW env.find? a with
  | none => rw [hp] at h; exact Bool.noConfusion h
  | some pw =>
    rw [hp] at h
    have hp' : proofPW env.find? (exprMapKeys σ a) = some pw := by
      cases a with
      | lam _ _ _ => exact hp
      | app f x =>
        unfold proofPW at hp ⊢
        dsimp only [exprMapKeys]
        rw [show ((exprMapKeys σ f).app (exprMapKeys σ x)) = exprMapKeys σ (f.app x) from rfl,
            exprMapKeys_getAppFn]
        exact exprMapKeys_headProofPW hne hfix _ hp
      | const c us =>
        unfold proofPW at hp ⊢; exact exprMapKeys_headProofPW hne hfix (.const c us) hp
      | fvar i ty =>
        unfold proofPW at hp ⊢; exact exprMapKeys_headProofPW hne hfix (.fvar i ty) hp
      | bvar _ | sort _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ => exact hp
    rw [hp']; exact h

private theorem exprMapKeys_isUnitLikeTy {env : Env .anon}
    {σ : Key .anon → Key .anon} (hfix : ∀ k, ¬ isConIxEmptyKey k → σ k = k)
    {e : Expr .anon} (h : isUnitLikeTy env e = true) :
    isUnitLikeTy env (exprMapKeys σ e) = true := by
  cases e with
  | const c us =>
    have h1 := h
    simp only [isUnitLikeTy, Bool.and_eq_true] at h1
    have hce : c = punitName := beq_iff_eq.mp h1.1.1
    subst hce
    simp only [exprMapKeys, hfix punitName (not_isConIxEmptyKey_role _)]
    exact h
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    exact h

private theorem exprMapKeys_rawNatLit? {σ : Key .anon → Key .anon}
    (hfix : ∀ k, ¬ isConIxEmptyKey k → σ k = k) :
    ∀ {w : Expr .anon} {n : Nat}, rawNatLit? w = some n → rawNatLit? (exprMapKeys σ w) = some n
  | .lit (.natVal _), _, h => h
  | .const c [], _, h => by
    unfold rawNatLit? at h ⊢
    split at h
    · rename_i heq; subst heq
      simp only [exprMapKeys, hfix natZeroName (not_isConIxEmptyKey_role _), ↓reduceIte]
      exact h
    · cases h
  | .const _ (_ :: _), _, h | .bvar _, _, h | .fvar _ _, _, h | .sort _, _, h | .app _ _, _, h
  | .lam _ _ _, _, h | .forallE _ _ _, _, h | .letE _ _ _ _, _, h | .lit (.strVal _), _, h
  | .proj _ _ _, _, h => nomatch h

private theorem exprMapKeys_natLitToConstructor {σ : Key .anon → Key .anon}
    (hfix : ∀ k, ¬ isConIxEmptyKey k → σ k = k) :
    ∀ n : Nat, exprMapKeys σ (natLitToConstructor n) = natLitToConstructor n
  | 0 => by simp [natLitToConstructor, exprMapKeys, hfix _ (not_isConIxEmptyKey_role _)]
  | n + 1 => by
    simp [natLitToConstructor, exprMapKeys, hfix _ (not_isConIxEmptyKey_role _)]

private theorem exprMapKeys_strLitToConstructor {σ : Key .anon → Key .anon}
    (hfix : ∀ k, ¬ isConIxEmptyKey k → σ k = k) (s : String) :
    exprMapKeys σ (strLitToConstructor s) = strLitToConstructor s := by
  have hlist : ∀ cs : List Char,
      exprMapKeys σ (cs.foldr
        (fun c acc => .app (.app (.app (.const listConsName [.zero]) (.const charName []))
          (.app (.const charOfNatName []) (.lit (.natVal c.toNat)))) acc)
        (.app (.const listNilName [.zero]) (.const charName []))) =
      cs.foldr
        (fun c acc => .app (.app (.app (.const listConsName [.zero]) (.const charName []))
          (.app (.const charOfNatName []) (.lit (.natVal c.toNat)))) acc)
        (.app (.const listNilName [.zero]) (.const charName [])) := by
    intro cs; induction cs with
    | nil => simp [exprMapKeys, hfix _ (not_isConIxEmptyKey_role _)]
    | cons c cs ih =>
      simp only [List.foldr_cons, exprMapKeys, hfix _ (not_isConIxEmptyKey_role _), ih]
  unfold strLitToConstructor
  simp only [exprMapKeys, hfix _ (not_isConIxEmptyKey_role _), hlist]

private theorem exprMapKeys_natOpResult {σ : Key .anon → Key .anon}
    (hfix : ∀ k, ¬ isConIxEmptyKey k → σ k = k) {c : Key .anon} {n₁ n₂ : Nat} {r : Expr .anon}
    (h : natOpResult c n₁ n₂ = some r) : exprMapKeys σ r = r := by
  unfold natOpResult at h
  by_cases h1 : c = natPredName
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h; rw [← h]; rfl
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : c = natAddName
  · simp only [h2, ↓reduceIte, Option.some.injEq] at h; rw [← h]; rfl
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : c = Ix.Kernel.natSubName
  · simp only [h3, ↓reduceIte, Option.some.injEq] at h; rw [← h]; rfl
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : c = Ix.Kernel.natMulName
  · simp only [h4, ↓reduceIte, Option.some.injEq] at h; rw [← h]; rfl
  simp only [h4, ↓reduceIte] at h
  by_cases h5 : c = Ix.Kernel.natPowName
  · simp only [h5, ↓reduceIte] at h
    by_cases hp : n₂ > 16777216
    · simp only [hp, ↓reduceIte] at h; cases h
    · simp only [hp, ↓reduceIte, Option.some.injEq] at h; rw [← h]; rfl
  simp only [h5, ↓reduceIte] at h
  by_cases h6 : c = Ix.Kernel.natDivName
  · simp only [h6, ↓reduceIte, Option.some.injEq] at h; rw [← h]; rfl
  simp only [h6, ↓reduceIte] at h
  by_cases h7 : c = Ix.Kernel.natModName
  · simp only [h7, ↓reduceIte, Option.some.injEq] at h; rw [← h]; rfl
  simp only [h7, ↓reduceIte] at h
  by_cases h8 : c = Ix.Kernel.natGcdName
  · simp only [h8, ↓reduceIte, Option.some.injEq] at h; rw [← h]; rfl
  simp only [h8, ↓reduceIte] at h
  by_cases h9 : c = Ix.Kernel.natLandName
  · simp only [h9, ↓reduceIte, Option.some.injEq] at h; rw [← h]; rfl
  simp only [h9, ↓reduceIte] at h
  by_cases h10 : c = Ix.Kernel.natLorName
  · simp only [h10, ↓reduceIte, Option.some.injEq] at h; rw [← h]; rfl
  simp only [h10, ↓reduceIte] at h
  by_cases h11 : c = Ix.Kernel.natXorName
  · simp only [h11, ↓reduceIte, Option.some.injEq] at h; rw [← h]; rfl
  simp only [h11, ↓reduceIte] at h
  by_cases h12 : c = Ix.Kernel.natShiftLeftName
  · simp only [h12, ↓reduceIte, Option.some.injEq] at h; rw [← h]; rfl
  simp only [h12, ↓reduceIte] at h
  by_cases h13 : c = Ix.Kernel.natShiftRightName
  · simp only [h13, ↓reduceIte, Option.some.injEq] at h; rw [← h]; rfl
  simp only [h13, ↓reduceIte] at h
  by_cases h14 : c = Ix.Kernel.natBeqName
  · simp only [h14, ↓reduceIte, Option.some.injEq] at h; rw [← h]
    split <;> simp [exprMapKeys, hfix _ (not_isConIxEmptyKey_role _)]
  simp only [h14, ↓reduceIte] at h
  by_cases h15 : c = Ix.Kernel.natBleName
  · simp only [h15, ↓reduceIte, Option.some.injEq] at h; rw [← h]
    split <;> simp [exprMapKeys, hfix _ (not_isConIxEmptyKey_role _)]
  simp only [h15, ↓reduceIte] at h; cases h

private theorem sigma_eq_role_iff {σ : Key .anon → Key .anon} {r : Role}
    (hfix : ∀ k, ¬ isConIxEmptyKey k → σ k = k)
    (hnoR : ∀ k, isConIxEmptyKey k → σ k ≠ .role r) (k : Key .anon) :
    σ k = .role r ↔ k = .role r := by
  constructor
  · intro h
    by_cases hem : isConIxEmptyKey k
    · exact False.elim (hnoR k hem h)
    · rw [hfix k hem] at h; exact h
  · rintro rfl; exact hfix (.role r) (not_isConIxEmptyKey_role r)

private theorem exprMapKeys_natOffsetOf_eq {σ : Key .anon → Key .anon}
    (hfix : ∀ k, ¬ isConIxEmptyKey k → σ k = k)
    (hnoSucc : ∀ k, isConIxEmptyKey k → σ k ≠ natSuccName)
    (hnoAdd : ∀ k, isConIxEmptyKey k → σ k ≠ natAddName) :
    ∀ e : Expr .anon,
      natOffsetOf (exprMapKeys σ e) = (natOffsetOf e).map (fun p => (exprMapKeys σ p.1, p.2))
  | .lit (.natVal n) => rfl
  | .app (.const c us) x => by
    have hiff := sigma_eq_role_iff (r := .natSucc) hfix hnoSucc c
    simp only [exprMapKeys, natOffsetOf]
    by_cases hc : c = natSuccName
    · subst hc
      simp only [hfix natSuccName (not_isConIxEmptyKey_role _), ↓reduceIte,
        exprMapKeys_natOffsetOf_eq hfix hnoSucc hnoAdd x]
      cases natOffsetOf x <;> rfl
    · have hsc : σ c ≠ natSuccName := fun h => hc (hiff.mp h)
      simp [hc, hsc]
  | .app (.app (.const c us) x) (.lit (.natVal m)) => by
    have hiff := sigma_eq_role_iff (r := .natAdd) hfix hnoAdd c
    simp only [exprMapKeys, natOffsetOf]
    by_cases hc : c = natAddName
    · subst hc
      simp only [hfix natAddName (not_isConIxEmptyKey_role _), ↓reduceIte,
        exprMapKeys_natOffsetOf_eq hfix hnoSucc hnoAdd x]
      cases natOffsetOf x <;> rfl
    · have hsc : σ c ≠ natAddName := fun h => hc (hiff.mp h)
      simp [hc, hsc]
  | .app (.app (.const _ _) _) (.lit (.strVal _))
  | .app (.app (.const _ _) _) (.bvar _) | .app (.app (.const _ _) _) (.fvar _ _)
  | .app (.app (.const _ _) _) (.sort _) | .app (.app (.const _ _) _) (.const _ _)
  | .app (.app (.const _ _) _) (.app _ _) | .app (.app (.const _ _) _) (.lam _ _ _)
  | .app (.app (.const _ _) _) (.forallE _ _ _) | .app (.app (.const _ _) _) (.letE _ _ _ _)
  | .app (.app (.const _ _) _) (.proj _ _ _)
  | .app (.app (.bvar _) _) _ | .app (.app (.fvar _ _) _) _ | .app (.app (.sort _) _) _
  | .app (.app (.app _ _) _) _ | .app (.app (.lam _ _ _) _) _ | .app (.app (.forallE _ _ _) _) _
  | .app (.app (.letE _ _ _ _) _) _ | .app (.app (.lit _) _) _ | .app (.app (.proj _ _ _) _) _
  | .app (.bvar _) _ | .app (.fvar _ _) _ | .app (.sort _) _ | .app (.lam _ _ _) _
  | .app (.forallE _ _ _) _ | .app (.letE _ _ _ _) _ | .app (.lit _) _ | .app (.proj _ _ _) _
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit (.strVal _) | .proj _ _ _ => rfl

private theorem exprMapKeys_natOffsetAdd_eq {σ : Key .anon → Key .anon}
    (hfix : ∀ k, ¬ isConIxEmptyKey k → σ k = k)
    (hnoSucc : ∀ k, isConIxEmptyKey k → σ k ≠ natSuccName)
    (hnoAdd : ∀ k, isConIxEmptyKey k → σ k ≠ natAddName) :
    ∀ e : Expr .anon, natOffsetAdd (exprMapKeys σ e) = natOffsetAdd e
  | .app (.const c us) x => by
    have hiff := sigma_eq_role_iff (r := .natSucc) hfix hnoSucc c
    simp only [exprMapKeys, natOffsetAdd]
    by_cases hc : c = natSuccName
    · subst hc
      simp only [hfix natSuccName (not_isConIxEmptyKey_role _), ↓reduceIte]
      exact exprMapKeys_natOffsetAdd_eq hfix hnoSucc hnoAdd x
    · have hsc : σ c ≠ natSuccName := fun h => hc (hiff.mp h)
      simp [hc, hsc]
  | .app (.app (.const c us) _) (.lit (.natVal _)) => by
    have hiff := sigma_eq_role_iff (r := .natAdd) hfix hnoAdd c
    simp only [exprMapKeys, natOffsetAdd]
    by_cases hc : c = natAddName
    · subst hc; simp [hfix natAddName (not_isConIxEmptyKey_role _)]
    · have hsc : σ c ≠ natAddName := fun h => hc (hiff.mp h)
      simp [hc, hsc]
  | .app (.app (.const _ _) _) (.lit (.strVal _))
  | .app (.app (.const _ _) _) (.bvar _) | .app (.app (.const _ _) _) (.fvar _ _)
  | .app (.app (.const _ _) _) (.sort _) | .app (.app (.const _ _) _) (.const _ _)
  | .app (.app (.const _ _) _) (.app _ _) | .app (.app (.const _ _) _) (.lam _ _ _)
  | .app (.app (.const _ _) _) (.forallE _ _ _) | .app (.app (.const _ _) _) (.letE _ _ _ _)
  | .app (.app (.const _ _) _) (.proj _ _ _)
  | .app (.app (.bvar _) _) _ | .app (.app (.fvar _ _) _) _ | .app (.app (.sort _) _) _
  | .app (.app (.app _ _) _) _ | .app (.app (.lam _ _ _) _) _ | .app (.app (.forallE _ _ _) _) _
  | .app (.app (.letE _ _ _ _) _) _ | .app (.app (.lit _) _) _ | .app (.app (.proj _ _ _) _) _
  | .app (.bvar _) _ | .app (.fvar _ _) _ | .app (.sort _) _ | .app (.lam _ _ _) _
  | .app (.forallE _ _ _) _ | .app (.letE _ _ _ _) _ | .app (.lit _) _ | .app (.proj _ _ _) _
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

private theorem exprMapKeys_piResidual (σ : Key .anon → Key .anon) :
    ∀ (e : Expr .anon) (args : List (Expr .anon)),
      piResidual (exprMapKeys σ e) (args.map (exprMapKeys σ)) = (piResidual e args).map (exprMapKeys σ)
  | e, [] => rfl
  | .forallE _ b _, a :: args => by
    simp only [exprMapKeys, List.map_cons, piResidual, ← exprMapKeys_instantiate1]
    exact exprMapKeys_piResidual σ (b.instantiate1 a) args
  | .bvar _, _ :: _ | .fvar _ _, _ :: _ | .sort _, _ :: _ | .const _ _, _ :: _ | .lit _, _ :: _
  | .app _ _, _ :: _ | .lam _ _ _, _ :: _ | .letE _ _ _ _, _ :: _ | .proj _ _ _, _ :: _ => rfl

private theorem exprMapKeys_instSpine (σ : Key .anon → Key .anon) :
    ∀ (args : List (Expr .anon)) (k : Nat) (e : Expr .anon),
      Expr.instSpine (args.map (exprMapKeys σ)) k (exprMapKeys σ e) =
        exprMapKeys σ (Expr.instSpine args k e)
  | [], _, _ => rfl
  | a :: as, k, e => by
    simp only [List.map_cons, Expr.instSpine, ← exprMapKeys_instantiate1]
    exact exprMapKeys_instSpine σ as (k - 1) (e.instantiate1 a k)

private theorem exprMapKeys_unfoldDefinition {env : Env .anon} (hne : StoreNoEmptyKeys env)
    {σ : Key .anon → Key .anon} (hfix : ∀ k, ¬ isConIxEmptyKey k → σ k = k)
    {e e' : Expr .anon} (h : unfoldDefinition env e = some e') :
    unfoldDefinition env (exprMapKeys σ e) = some (exprMapKeys σ e') := by
  unfold unfoldDefinition at h ⊢
  rw [exprMapKeys_getAppFn, exprMapKeys_getAppArgs]
  cases hfn : e.getAppFn with
  | const n us =>
    rw [hfn] at h; dsimp only at h
    cases hf : env.find? n with
    | none => rw [hf] at h; cases h
    | some ci =>
      rw [hf] at h
      have hciNE := hne ci (List.mem_of_find?_eq_some hf)
      cases ci with
      | defnInfo cv val hint =>
        dsimp only at h
        have hnm : cv.name = n := by simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some hf
        have hnNE : ¬ isConIxEmptyKey n := hnm ▸ hciNE.1
        simp only [exprMapKeys, hfix n hnNE, hf]
        split at h
        · rename_i hlen
          injection h with hEq; subst hEq
          simp only [hlen, ↓reduceIte, Option.some.injEq]
          rw [exprMapKeys_mkAppN, exprMapKeys_eq_self_of_noEmptyKeys_gen hfix
            (exprNoEmptyKeys_instLevels _ _ hciNE.2.2)]
        · cases h
      | _ => cases h
  | _ => rw [hfn] at h; cases h

private theorem env_findProj?_noEmptyKeys {env : Env .anon} (hne : StoreNoEmptyKeys env)
    {sn : Key .anon} {i : Nat} {entry : ProjEntry .anon}
    (h : env.findProj? sn i = some entry) :
    ¬ isConIxEmptyKey sn ∧ ¬ isConIxEmptyKey entry.ctor ∧ ExprNoEmptyKeys entry.body := by
  unfold Ix.Kernel.Env.findProj? at h
  cases hf : env.find? (Ix.Kernel.projTableName sn) with
  | none => rw [hf] at h; cases h
  | some ci =>
    rw [hf] at h
    have hciNE := hne ci (List.mem_of_find?_eq_some hf)
    cases ci with
    | projInfo tbl =>
      dsimp only at h
      split at h
      · injection h with hEq; subst hEq
        have hsnEq : tbl.structName = sn := by
          have h2 : Ix.Kernel.projTableName tbl.structName = Ix.Kernel.projTableName sn := by
            simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some hf
          exact Ix.Kernel.projTableName_inj h2
        refine ⟨hsnEq ▸ hciNE.1, hciNE.2.1, ?_⟩
        unfold Ix.Kernel.ProjTable.entry; dsimp only
        by_cases hlt : i < tbl.bodies.size
        · rw [array_getD_eq_getElem! _ i _ hlt, getElem!_pos _ i hlt]
          exact hciNE.2.2 tbl.bodies[i] (Array.getElem_mem hlt)
        · simp only [Array.getD, hlt, ↓reduceDIte]; trivial
      · cases h
    | _ => cases h

private theorem list_getD_map_exprMapKeys (σ : Key .anon → Key .anon)
    (l : List (Expr .anon)) (i : Nat) :
    (l.map (exprMapKeys σ)).getD i (.bvar 0) = exprMapKeys σ (l.getD i (.bvar 0)) := by
  unfold List.getD
  rw [List.getElem?_map]
  cases l[i]? <;> rfl

private theorem exprMapKeys_lamPw (σ : Key .anon → Key .anon) :
    ∀ e : Expr .anon, (exprMapKeys σ e).lamPw = e.lamPw
  | .lam _ _ _ => rfl
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

mutual

theorem khmRed_exprMapKeys {env : Env .anon} (hne : StoreNoEmptyKeys env)
    {σ : Key .anon → Key .anon}
    (hfix : ∀ k, ¬ isConIxEmptyKey k → σ k = k)
    (hnoSucc : ∀ k, isConIxEmptyKey k → σ k ≠ natSuccName)
    (hnoAdd : ∀ k, isConIxEmptyKey k → σ k ≠ natAddName) :
    ∀ {d : Nat} {e₁ e₂ : Expr .anon}, KhmRed env d e₁ e₂ →
      KhmRed env d (exprMapKeys σ e₁) (exprMapKeys σ e₂)
  | _, _, _, .refl => .refl
  | _, _, _, .trans h1 h2 =>
    .trans (khmRed_exprMapKeys hne hfix hnoSucc hnoAdd h1)
           (khmRed_exprMapKeys hne hfix hnoSucc hnoAdd h2)
  | _, _, _, .appFn h => .appFn (khmRed_exprMapKeys hne hfix hnoSucc hnoAdd h)
  | _, _, _, .projArg h => .projArg (khmRed_exprMapKeys hne hfix hnoSucc hnoAdd h)
  | _, _, _, .betaGate hpw => by
    rw [exprMapKeys_instantiate1]; exact .betaGate hpw
  | _, _, _, .beta h1 h2 => by
    rw [exprMapKeys_instantiate1]
    exact .beta (khmInfer_exprMapKeys hne hfix hnoSucc hnoAdd h1)
                (khmDefEq_exprMapKeys hne hfix hnoSucc hnoAdd h2)
  | _, _, _, .delta h => .delta (exprMapKeys_unfoldDefinition hne hfix h)
  | _, _, _, .natLit h => by
    rw [exprMapKeys_natLitToConstructor hfix]; exact .natLit h
  | _, _, _, .strLit h => by
    rw [exprMapKeys_strLitToConstructor hfix]; exact .strLit h
  | _, _, _, .natSucc hsup hr hraw => by
    simp only [exprMapKeys, hfix natSuccName (not_isConIxEmptyKey_role _)]
    exact .natSucc hsup (khmRed_exprMapKeys hne hfix hnoSucc hnoAdd hr) (exprMapKeys_rawNatLit? hfix hraw)
  | _, _, _, .natPred hsup hr hraw => by
    simp only [exprMapKeys, hfix natPredName (not_isConIxEmptyKey_role _)]
    exact .natPred hsup (khmRed_exprMapKeys hne hfix hnoSucc hnoAdd hr) (exprMapKeys_rawNatLit? hfix hraw)
  | _, _, _, @KhmRed.natOp _ _ c _ _ _ _ _ _ _ hmem hst hr1 hraw1 hr2 hraw2 hres => by
    have hcNE : ¬ isConIxEmptyKey c := by
      simp only [natBinOpNames, Ix.Kernel.natDivModNames, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        exact not_isConIxEmptyKey_role _
    simp only [exprMapKeys, hfix c hcNE]
    rw [exprMapKeys_natOpResult hfix hres]
    exact .natOp hmem hst (khmRed_exprMapKeys hne hfix hnoSucc hnoAdd hr1) (exprMapKeys_rawNatLit? hfix hraw1)
      (khmRed_exprMapKeys hne hfix hnoSucc hnoAdd hr2) (exprMapKeys_rawNatLit? hfix hraw2) hres
  | _, _, _, @KhmRed.natAddSucc _ d us b k hsup hty => by
    by_cases hk : k = 0
    · simp only [Ix.Kernel.Rules.natAddLit, hk, ↓reduceIte, exprMapKeys,
        hfix Ix.Kernel.natAddName (not_isConIxEmptyKey_role _),
        hfix natSuccName (not_isConIxEmptyKey_role _)]
      have h := KhmRed.natAddSucc (d := d) (us := us) (b := exprMapKeys σ b) (k := 0) hsup hty
      simpa [Ix.Kernel.Rules.natAddLit] using h
    · simp only [Ix.Kernel.Rules.natAddLit, hk, ↓reduceIte, exprMapKeys,
        hfix Ix.Kernel.natAddName (not_isConIxEmptyKey_role _),
        hfix natSuccName (not_isConIxEmptyKey_role _)]
      have h := KhmRed.natAddSucc (d := d) (us := us) (b := exprMapKeys σ b) (k := k) hsup hty
      simpa [Ix.Kernel.Rules.natAddLit, hk] using h
  | _, _, _, .natAddZero hsup hty hr hraw => by
    simp only [exprMapKeys, hfix Ix.Kernel.natAddName (not_isConIxEmptyKey_role _)]
    exact .natAddZero hsup hty (khmRed_exprMapKeys hne hfix hnoSucc hnoAdd hr) (exprMapKeys_rawNatLit? hfix hraw)
  | _, _, _, @KhmRed.proj _ _ sn _ _ entry _ _ _ _ hfp hfn hi hlen hus hfire hfc hcerts => by
    obtain ⟨hsnNE, hctorNE, _⟩ := env_findProj?_noEmptyKeys hne hfp
    have hciNE := hne _ (List.mem_of_find?_eq_some hfc)
    simp only [exprMapKeys, hfix sn hsnNE]
    rw [← list_getD_map_exprMapKeys, ← exprMapKeys_getAppArgs]
    have hcerts' := khmCerts_exprMapKeys hne hfix hnoSucc hnoAdd hcerts
    rw [exprMapKeys_eq_self_of_noEmptyKeys_gen hfix (exprNoEmptyKeys_instLevels _ _ hciNE.2)] at hcerts'
    exact .proj hfp (by rw [exprMapKeys_getAppFn, hfn]; simp [exprMapKeys, hfix entry.ctor hctorNE])
      hi (by rw [exprMapKeys_getAppArgs, List.length_map]; exact hlen) hus hfire hfc
      (by rw [exprMapKeys_getAppArgs]; exact hcerts')
  | _, _, _, @KhmRed.iota _ _ e recName us rcv mI rP rules maj ctorName cus ccv cnp cnf rl residual
      hfn hfr hlen hus hrmaj hmajfn hfc hrl hmajlen hfire hlvls hcmp hcmaj hcctor hres hresDeq => by
    have hrNE := hne _ (List.mem_of_find?_eq_some hfr)
    have hcNE := hne _ (List.mem_of_find?_eq_some hfc)
    have hnmR : rcv.name = recName := by simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some hfr
    have hnmC : ccv.name = ctorName := by simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some hfc
    have hrlMem := List.mem_of_find?_eq_some hrl
    have hrlNE := hrNE.2.2 rl hrlMem
    rw [exprMapKeys_mkAppN, exprMapKeys_eq_self_of_noEmptyKeys_gen hfix (exprNoEmptyKeys_instLevels _ _ hrlNE.2.1),
        List.map_append, List.map_take, List.map_drop, ← exprMapKeys_getAppArgs, ← exprMapKeys_getAppArgs]
    have hcmaj' := khmCerts_exprMapKeys hne hfix hnoSucc hnoAdd hcmaj
    rw [exprMapKeys_eq_self_of_noEmptyKeys_gen hfix (exprNoEmptyKeys_instLevels _ _ hrNE.2.1),
        List.map_append, List.map_take, List.map_singleton] at hcmaj'
    have hcctor' := khmCerts_exprMapKeys hne hfix hnoSucc hnoAdd hcctor
    rw [exprMapKeys_eq_self_of_noEmptyKeys_gen hfix (exprNoEmptyKeys_instLevels _ _ hcNE.2)] at hcctor'
    refine .iota (by rw [exprMapKeys_getAppFn, hfn]; simp only [exprMapKeys, hfix recName (hnmR ▸ hrNE.1)])
      hfr (by rw [exprMapKeys_getAppArgs, List.length_map]; exact hlen) hus
      (by rw [exprMapKeys_getAppArgs, list_getD_map_exprMapKeys]; exact khmRed_exprMapKeys hne hfix hnoSucc hnoAdd hrmaj)
      (by rw [exprMapKeys_getAppFn, hmajfn]; simp only [exprMapKeys, hfix ctorName (hnmC ▸ hcNE.1)]; rfl)
      hfc hrl (by rw [exprMapKeys_getAppArgs, List.length_map]; exact hmajlen) hfire
      (by
        have h1 : (recFireComparands rl rcv.levelParams us ccv.levelParams (exprMapKeys σ e).getAppArgs rP).1 =
            (recFireComparands rl rcv.levelParams us ccv.levelParams e.getAppArgs rP).1 := by
          unfold recFireComparands; cases rl.fire <;> rfl
        rw [h1]; exact hlvls)
      (fun hcp => by
        have h2 : (recFireComparands rl rcv.levelParams us ccv.levelParams (exprMapKeys σ e).getAppArgs rP).2 =
            (recFireComparands rl rcv.levelParams us ccv.levelParams e.getAppArgs rP).2.map (exprMapKeys σ) := by
          unfold recFireComparands
          cases hrf : rl.fire with
          | nested lvls pins =>
            simp only [exprMapKeys_getAppArgs, ← List.map_take, List.map_map]
            apply List.map_congr_left; intro p hp
            have hpNE : ExprNoEmptyKeys p := by rw [hrf] at hrlNE; exact hrlNE.2.2 p hp
            dsimp only [Function.comp]
            rw [← exprMapKeys_instSpine,
                exprMapKeys_eq_self_of_noEmptyKeys_gen hfix (exprNoEmptyKeys_instLevels _ _ hpNE)]
          | plain | inert => simp [exprMapKeys_getAppArgs, List.map_take]
        rw [h2, exprMapKeys_getAppArgs, ← List.map_take]
        exact khmDefEqList_exprMapKeys hne hfix hnoSucc hnoAdd (hcmp hcp))
      (by rw [exprMapKeys_getAppArgs]; exact hcmaj')
      (by rw [exprMapKeys_getAppArgs]; exact hcctor')
      (fun hneI => by
        rw [exprMapKeys_getAppArgs,
            ← exprMapKeys_eq_self_of_noEmptyKeys_gen hfix (exprNoEmptyKeys_instLevels _ _ hcNE.2),
            exprMapKeys_piResidual, hres hneI]; rfl)
      (fun hneI => by
        rw [exprMapKeys_getAppArgs, exprMapKeys_getAppArgs, ← List.map_drop, ← List.map_take, ← List.map_drop]
        exact khmDefEqList_exprMapKeys hne hfix hnoSucc hnoAdd (hresDeq hneI))

theorem khmDefEq_exprMapKeys {env : Env .anon} (hne : StoreNoEmptyKeys env)
    {σ : Key .anon → Key .anon}
    (hfix : ∀ k, ¬ isConIxEmptyKey k → σ k = k)
    (hnoSucc : ∀ k, isConIxEmptyKey k → σ k ≠ natSuccName)
    (hnoAdd : ∀ k, isConIxEmptyKey k → σ k ≠ natAddName) :
    ∀ {d : Nat} {a b : Expr .anon}, KhmDefEq env d a b →
      KhmDefEq env d (exprMapKeys σ a) (exprMapKeys σ b)
  | _, _, _, .refl => .refl
  | _, _, _, .symm h => .symm (khmDefEq_exprMapKeys hne hfix hnoSucc hnoAdd h)
  | _, _, _, .redL hr hd =>
    .redL (khmRed_exprMapKeys hne hfix hnoSucc hnoAdd hr)
          (khmDefEq_exprMapKeys hne hfix hnoSucc hnoAdd hd)
  | _, _, _, .sort h => .sort h
  | _, _, _, .fvar => .fvar
  | _, _, _, .const h => .const h
  | _, _, _, .natZero => by
    simp only [exprMapKeys, hfix natZeroName (not_isConIxEmptyKey_role _)]; exact .natZero
  | _, _, _, .natSucc h => by
    simp only [exprMapKeys, hfix natSuccName (not_isConIxEmptyKey_role _)]
    exact .natSucc (khmDefEq_exprMapKeys hne hfix hnoSucc hnoAdd h)
  | _, _, _, .natOffset hsup hadd hoa hob hba =>
    .natOffset hsup
      (fun hor => by rw [exprMapKeys_natOffsetAdd_eq hfix hnoSucc hnoAdd,
                         exprMapKeys_natOffsetAdd_eq hfix hnoSucc hnoAdd] at hor; exact hadd hor)
      (by rw [exprMapKeys_natOffsetOf_eq hfix hnoSucc hnoAdd, hoa]; rfl)
      (by rw [exprMapKeys_natOffsetOf_eq hfix hnoSucc hnoAdd, hob]; rfl)
      (khmDefEq_exprMapKeys hne hfix hnoSucc hnoAdd hba)
  | _, _, _, .forallE h1 h2 hpw =>
    .forallE (khmDefEq_exprMapKeys hne hfix hnoSucc hnoAdd h1)
      (by rw [show Expr.fvar _ (exprMapKeys σ _) = exprMapKeys σ (Expr.fvar _ _) from rfl,
              ← exprMapKeys_instantiate1, ← exprMapKeys_instantiate1]
          exact khmDefEq_exprMapKeys hne hfix hnoSucc hnoAdd h2) hpw
  | _, _, _, .lam h1 h2 hpw =>
    .lam (khmDefEq_exprMapKeys hne hfix hnoSucc hnoAdd h1)
      (by rw [show Expr.fvar _ (exprMapKeys σ _) = exprMapKeys σ (Expr.fvar _ _) from rfl,
              ← exprMapKeys_instantiate1, ← exprMapKeys_instantiate1]
          exact khmDefEq_exprMapKeys hne hfix hnoSucc hnoAdd h2) hpw
  | _, _, _, .app h1 h2 =>
    .app (khmDefEq_exprMapKeys hne hfix hnoSucc hnoAdd h1)
         (khmDefEq_exprMapKeys hne hfix hnoSucc hnoAdd h2)
  | _, _, _, .proj h => .proj (khmDefEq_exprMapKeys hne hfix hnoSucc hnoAdd h)
  | _, _, _, .eta hi hr ht hb hpw =>
    .eta (khmInfer_exprMapKeys hne hfix hnoSucc hnoAdd hi)
         (khmRed_exprMapKeys hne hfix hnoSucc hnoAdd hr)
         (khmDefEq_exprMapKeys hne hfix hnoSucc hnoAdd ht)
         (by rw [show Expr.fvar _ (exprMapKeys σ _) = exprMapKeys σ (Expr.fvar _ _) from rfl,
                 ← exprMapKeys_instantiate1]
             exact khmDefEq_exprMapKeys hne hfix hnoSucc hnoAdd hb) hpw
  | _, _, _, .proofFast h1 h2 =>
    .proofFast (exprMapKeys_isProofFast hne hfix h1) (exprMapKeys_isProofFast hne hfix h2)
  | _, _, _, .proofIrrel h1 h2 h3 h4 h5 h6 h7 h8 =>
    .proofIrrel (khmInfer_exprMapKeys hne hfix hnoSucc hnoAdd h1)
      (khmInfer_exprMapKeys hne hfix hnoSucc hnoAdd h2)
      (khmRed_exprMapKeys hne hfix hnoSucc hnoAdd h3) h4
      (khmInfer_exprMapKeys hne hfix hnoSucc hnoAdd h5)
      (khmInfer_exprMapKeys hne hfix hnoSucc hnoAdd h6)
      (khmRed_exprMapKeys hne hfix hnoSucc hnoAdd h7) h8
  | _, _, _, .unitLike h1 h2 h3 h4 h5 h6 =>
    .unitLike (khmInfer_exprMapKeys hne hfix hnoSucc hnoAdd h1)
      (khmRed_exprMapKeys hne hfix hnoSucc hnoAdd h2) (exprMapKeys_isUnitLikeTy hfix h3)
      (khmInfer_exprMapKeys hne hfix hnoSucc hnoAdd h4)
      (khmRed_exprMapKeys hne hfix hnoSucc hnoAdd h5) (exprMapKeys_isUnitLikeTy hfix h6)
  | _, _, _, @KhmDefEq.structEta _ _ a b tb wtb c us cvc cnP cnF T us' cvT caps
      hb htb hfnA hfc hlenA hfnW hfT heta hetaC hnrT hnrC hlenW husLen hlps htw hlvEq hcerts htake hdrop => by
    have hcNE := hne _ (List.mem_of_find?_eq_some hfc)
    have hTNE := hne _ (List.mem_of_find?_eq_some hfT)
    have hnmC : cvc.name = c := by simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some hfc
    have hnmT : cvT.name = T := by simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some hfT
    have hcerts' := khmCerts_exprMapKeys hne hfix hnoSucc hnoAdd hcerts
    rw [exprMapKeys_eq_self_of_noEmptyKeys_gen hfix (exprNoEmptyKeys_instLevels _ _ hTNE.2)] at hcerts'
    have hdrop' := khmDefEqList_exprMapKeys hne hfix hnoSucc hnoAdd hdrop
    have hprojMap : (List.map (fun j => Expr.proj T j b) (List.range caps.etaFields)).map (exprMapKeys σ) =
        (List.range caps.etaFields).map (fun j => Expr.proj T j (exprMapKeys σ b)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp, exprMapKeys, hfix T (hnmT ▸ hTNE.1)]
    rw [hprojMap, List.map_drop] at hdrop'
    exact .structEta (khmInfer_exprMapKeys hne hfix hnoSucc hnoAdd hb)
      (khmRed_exprMapKeys hne hfix hnoSucc hnoAdd htb)
      (by rw [exprMapKeys_getAppFn, hfnA]; simp [exprMapKeys, hfix c (hnmC ▸ hcNE.1)])
      hfc (by rw [exprMapKeys_getAppArgs, List.length_map]; exact hlenA)
      (by rw [exprMapKeys_getAppFn, hfnW]; simp [exprMapKeys, hfix T (hnmT ▸ hTNE.1)])
      hfT heta hetaC hnrT hnrC (by rw [exprMapKeys_getAppArgs, List.length_map]; exact hlenW)
      husLen hlps htw hlvEq
      (by rw [exprMapKeys_getAppArgs]; exact hcerts')
      (by rw [exprMapKeys_getAppArgs, exprMapKeys_getAppArgs, ← List.map_take]; exact khmDefEqList_exprMapKeys hne hfix hnoSucc hnoAdd htake)
      (by rw [exprMapKeys_getAppArgs]; exact hdrop')
  | _, _, _, @KhmDefEq.structUnit _ _ a ta wta b tb wtb T us' cvT caps
      ha hta hfnA hfT hunit hnrT hlenA husLen hb htb hdeq hcerts => by
    have hTNE := hne _ (List.mem_of_find?_eq_some hfT)
    have hnmT : cvT.name = T := by simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using List.find?_some hfT
    have hcerts' := khmCerts_exprMapKeys hne hfix hnoSucc hnoAdd hcerts
    rw [exprMapKeys_eq_self_of_noEmptyKeys_gen hfix (exprNoEmptyKeys_instLevels _ _ hTNE.2)] at hcerts'
    exact .structUnit (khmInfer_exprMapKeys hne hfix hnoSucc hnoAdd ha)
      (khmRed_exprMapKeys hne hfix hnoSucc hnoAdd hta)
      (by rw [exprMapKeys_getAppFn, hfnA]; simp [exprMapKeys, hfix T (hnmT ▸ hTNE.1)])
      hfT hunit hnrT (by rw [exprMapKeys_getAppArgs, List.length_map]; exact hlenA)
      husLen (khmInfer_exprMapKeys hne hfix hnoSucc hnoAdd hb)
      (khmRed_exprMapKeys hne hfix hnoSucc hnoAdd htb)
      (khmDefEq_exprMapKeys hne hfix hnoSucc hnoAdd hdeq)
      (by rw [exprMapKeys_getAppArgs]; exact hcerts')

theorem khmInfer_exprMapKeys {env : Env .anon} (hne : StoreNoEmptyKeys env)
    {σ : Key .anon → Key .anon}
    (hfix : ∀ k, ¬ isConIxEmptyKey k → σ k = k)
    (hnoSucc : ∀ k, isConIxEmptyKey k → σ k ≠ natSuccName)
    (hnoAdd : ∀ k, isConIxEmptyKey k → σ k ≠ natAddName) :
    ∀ {g : Grade} {d : Nat} {e t : Expr .anon}, KhmInfer env g d e t →
      KhmInfer env g d (exprMapKeys σ e) (exprMapKeys σ t)
  | _, _, _, _, .sort => .sort
  | _, _, _, _, .fvar h => .fvar h
  | _, _, _, _, @KhmInfer.const _ _ _ n us ci hf htw hlen => by
    have hciNE := hne ci (List.mem_of_find?_eq_some hf)
    have hnm : ci.name = n := beq_iff_eq.mp (by simpa using List.find?_some hf)
    have hnNE : ¬ isConIxEmptyKey n := by
      rw [← hnm]
      cases ci with
      | projInfo _ => cases htw
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | indInfo _ _ | recInfo _ _ _ _ =>
        exact hciNE.1
    have htyNE : ExprNoEmptyKeys ci.toConstantVal.type := by
      cases ci with
      | projInfo _ => cases htw
      | axiomInfo _ | ctorInfo _ _ _ | indInfo _ _ => exact hciNE.2
      | defnInfo _ _ _ | thmInfo _ _ | recInfo _ _ _ _ => exact hciNE.2.1
    simp only [exprMapKeys, hfix n hnNE]
    rw [exprMapKeys_eq_self_of_noEmptyKeys_gen hfix (exprNoEmptyKeys_instLevels _ _ htyNE)]
    exact .const hf htw hlen
  | _, _, _, _, .natLit h => by
    simp only [exprMapKeys, hfix natName (not_isConIxEmptyKey_role _)]; exact .natLit h
  | _, _, _, _, .strLit h => by
    simp only [exprMapKeys, hfix stringName (not_isConIxEmptyKey_role _)]; exact .strLit h
  | _, _, _, _, .forallE h1 h2 h3 h4 hpw =>
    .forallE (khmInfer_exprMapKeys hne hfix hnoSucc hnoAdd h1)
      (khmRed_exprMapKeys hne hfix hnoSucc hnoAdd h2)
      (by rw [show Expr.fvar _ (exprMapKeys σ _) = exprMapKeys σ (Expr.fvar _ _) from rfl,
              ← exprMapKeys_instantiate1]
          exact khmInfer_exprMapKeys hne hfix hnoSucc hnoAdd h3)
      (khmRed_exprMapKeys hne hfix hnoSucc hnoAdd h4) hpw
  | _, _, _, _, .lam h1 h2 h3 h4 h5 h6 h7 => by
    dsimp only [exprMapKeys]
    rw [exprMapKeys_abstract1]
    exact .lam (fun hg => khmInfer_exprMapKeys hne hfix hnoSucc hnoAdd (h1 hg))
      (fun hg => khmRed_exprMapKeys hne hfix hnoSucc hnoAdd (h2 hg))
      (by rw [show Expr.fvar _ (exprMapKeys σ _) = exprMapKeys σ (Expr.fvar _ _) from rfl,
              ← exprMapKeys_instantiate1]
          exact khmInfer_exprMapKeys hne hfix hnoSucc hnoAdd h3)
      (fun pwI h => h4 pwI (by rw [exprMapKeys_lamPw] at h; exact h))
      (fun h => khmInfer_exprMapKeys hne hfix hnoSucc hnoAdd (h5 (by rw [exprMapKeys_lamPw] at h; exact h)))
      (fun h => khmRed_exprMapKeys hne hfix hnoSucc hnoAdd (h6 (by rw [exprMapKeys_lamPw] at h; exact h)))
      (fun h => h7 (by rw [exprMapKeys_lamPw] at h; exact h))
  | _, _, _, _, .lamPW h1 h2 h3 h4 h5 => by
    dsimp only [exprMapKeys]
    rw [exprMapKeys_abstract1]
    exact .lamPW (fun hg => khmInfer_exprMapKeys hne hfix hnoSucc hnoAdd (h1 hg))
      (fun hg => khmRed_exprMapKeys hne hfix hnoSucc hnoAdd (h2 hg))
      (by rw [show Expr.fvar _ (exprMapKeys σ _) = exprMapKeys σ (Expr.fvar _ _) from rfl,
              ← exprMapKeys_instantiate1]
          exact khmInfer_exprMapKeys hne hfix hnoSucc hnoAdd h3)
      (by rw [exprMapKeys_lamPw]; exact h4)
      (exprMapKeys_typeSortPW hne hfix h5)
  | _, _, _, _, .app h1 h2 h3 h4 => by
    rw [exprMapKeys_instantiate1]
    exact .app (khmInfer_exprMapKeys hne hfix hnoSucc hnoAdd h1)
      (khmRed_exprMapKeys hne hfix hnoSucc hnoAdd h2)
      (khmInfer_exprMapKeys hne hfix hnoSucc hnoAdd h3)
      (khmDefEq_exprMapKeys hne hfix hnoSucc hnoAdd h4)
  | _, _, _, _, .appSkip h1 h2 h3 => by
    rw [exprMapKeys_instantiate1]
    exact .appSkip (khmInfer_exprMapKeys hne hfix hnoSucc hnoAdd h1)
      (khmRed_exprMapKeys hne hfix hnoSucc hnoAdd h2) h3
  | _, _, _, _, @KhmInfer.proj _ _ _ sn idx sub st s' us entry h1 h2 hfn hfp hlen hus hfire => by
    obtain ⟨hsnNE, _, hbodyNE⟩ := env_findProj?_noEmptyKeys hne hfp
    simp only [exprMapKeys, hfix sn hsnNE]
    have hta : exprMapKeys σ (ProjEntry.typeAt entry us s'.getAppArgs sub) =
        ProjEntry.typeAt entry us (exprMapKeys σ s').getAppArgs (exprMapKeys σ sub) := by
      unfold ProjEntry.typeAt
      rw [exprMapKeys_instantiateList, exprMapKeys_eq_self_of_noEmptyKeys_gen hfix
        (exprNoEmptyKeys_instLevels _ _ hbodyNE), List.map_cons, List.map_reverse, exprMapKeys_getAppArgs]
    rw [hta]
    exact .proj (khmInfer_exprMapKeys hne hfix hnoSucc hnoAdd h1)
      (khmRed_exprMapKeys hne hfix hnoSucc hnoAdd h2)
      (by rw [exprMapKeys_getAppFn, hfn]; simp [exprMapKeys, hfix sn hsnNE])
      hfp (by rw [exprMapKeys_getAppArgs, List.length_map]; exact hlen) hus hfire

theorem khmCerts_exprMapKeys {env : Env .anon} (hne : StoreNoEmptyKeys env)
    {σ : Key .anon → Key .anon}
    (hfix : ∀ k, ¬ isConIxEmptyKey k → σ k = k)
    (hnoSucc : ∀ k, isConIxEmptyKey k → σ k ≠ natSuccName)
    (hnoAdd : ∀ k, isConIxEmptyKey k → σ k ≠ natAddName) :
    ∀ {d : Nat} {lic : Bool} {T : Expr .anon} {args : List (Expr .anon)},
      KhmCerts env d lic T args →
      KhmCerts env d lic (exprMapKeys σ T) (args.map (exprMapKeys σ))
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .skip h1 h2 h3 =>
    .skip h1 h2 (by rw [← exprMapKeys_instantiate1]; exact khmCerts_exprMapKeys hne hfix hnoSucc hnoAdd h3)
  | _, _, _, _, .cert h1 h2 h3 =>
    .cert (khmInfer_exprMapKeys hne hfix hnoSucc hnoAdd h1)
      (khmDefEq_exprMapKeys hne hfix hnoSucc hnoAdd h2)
      (by rw [← exprMapKeys_instantiate1]; exact khmCerts_exprMapKeys hne hfix hnoSucc hnoAdd h3)

theorem khmDefEqList_exprMapKeys {env : Env .anon} (hne : StoreNoEmptyKeys env)
    {σ : Key .anon → Key .anon}
    (hfix : ∀ k, ¬ isConIxEmptyKey k → σ k = k)
    (hnoSucc : ∀ k, isConIxEmptyKey k → σ k ≠ natSuccName)
    (hnoAdd : ∀ k, isConIxEmptyKey k → σ k ≠ natAddName) :
    ∀ {d : Nat} {as bs : List (Expr .anon)},
      KhmDefEqList env d as bs →
      KhmDefEqList env d (as.map (exprMapKeys σ)) (bs.map (exprMapKeys σ))
  | _, _, _, .nil => .nil
  | _, _, _, .cons h1 h2 =>
    .cons (khmDefEq_exprMapKeys hne hfix hnoSucc hnoAdd h1)
          (khmDefEqList_exprMapKeys hne hfix hnoSucc hnoAdd h2)

end

/-! ## Section 4: `arenaInv_of_conIxEnvExt` & `workerInv_of_conIxEnvExt` -/

theorem exprDenotes_of_envExt_from {a₁ a₂ : ConIxArena} (hext : ConIxEnvExt a₁.env a₂.env)
    (hclean₁ : ConIxEnvKeysClean a₁.env)
    (hscrL : a₂.scratchLvls = a₁.scratchLvls) (hscrE : a₂.scratchExprs = a₁.scratchExprs)
    {e : ExprId} {E : Expr .anon} (hd : ExprDenotes a₁ e E) :
    ExprDenotes a₂ e (exprMapKeys (ceMapKeyFrom a₁.env a₂.env) E) := by
  induction hd with
  | @bvar e idx hr ht ha0 =>
    have ag := exprInfo_of_envExt hext hscrE hr
    exact .bvar (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0)
  | @fvar e fid ty Ty hr ht ha0 ha1 _ ih =>
    have ag := exprInfo_of_envExt hext hscrE hr
    exact .fvar (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1) ih
  | @sort e u L hr ht ha0 hu =>
    have ag := exprInfo_of_envExt hext hscrE hr
    exact .sort (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0)
      (lvlDenotes_of_envExt hext hscrL hu)
  | @const0 e cid hr ht ha0 =>
    have ag := exprInfo_of_envExt hext hscrE hr
    dsimp only [exprMapKeys]
    rw [ceMapKeyFrom_keyOfCid hext hclean₁ cid]
    exact .const0 (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0)
  | @const1 e cid u L hr ht ha0 ha1 hu =>
    have ag := exprInfo_of_envExt hext hscrE hr
    dsimp only [exprMapKeys]
    rw [ceMapKeyFrom_keyOfCid hext hclean₁ cid]
    exact .const1 (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1)
      (lvlDenotes_of_envExt hext hscrL hu)
  | @const e cid p us hr ht ha0 ha1 hsl hlen hus =>
    have ag := exprInfo_of_envExt hext hscrE hr
    dsimp only [exprMapKeys]
    rw [ceMapKeyFrom_keyOfCid hext hclean₁ cid]
    refine .const (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1)
      (liveLvlSlice_of_envExt hext hscrE hsl) hlen (fun i hi => ?_)
    have hEl : a₂.lvlSliceElemAt p i = a₁.lvlSliceElemAt p i := by
      unfold ConIxArena.lvlSliceElemAt; unfold LiveLvlSlice at hsl; dsimp only at hsl ⊢
      cases hb : Nat.ble 0x02000000 (lvlSliceStart p) with
      | true => simp [hscrE]
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hsl ⊢
        exact congrArg (· ||| 0) (hext.lvlSlicesAgree (lvlSliceStart p + i) (by omega))
    rw [hEl]; exact lvlDenotes_of_envExt hext hscrL (hus i hi)
  | @app e f x F X hr ht ha0 ha1 _ _ ih1 ih2 =>
    have ag := exprInfo_of_envExt hext hscrE hr
    exact .app (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1) ih1 ih2
  | @lam e d b D B hr ht ha0 ha1 _ _ ih1 ih2 =>
    have ag := exprInfo_of_envExt hext hscrE hr
    have hpw : a₂.exprPwCode e = a₁.exprPwCode e := by unfold ConIxArena.exprPwCode; rw [ag.1]
    rw [← hpw]
    exact .lam (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1) ih1 ih2
  | @forallE e d b D B hr ht ha0 ha1 _ _ ih1 ih2 =>
    have ag := exprInfo_of_envExt hext hscrE hr
    have hpw : a₂.exprPwCode e = a₁.exprPwCode e := by unfold ConIxArena.exprPwCode; rw [ag.1]
    rw [← hpw]
    exact .forallE (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1) ih1 ih2
  | @letE e ty ex v b Ty V B hr ht ha0 ha1 hex hx0 hx1 _ _ _ iht ihv ihb =>
    have ag := exprInfo_of_envExt hext hscrE hr
    have hEx : a₂.extra0At ex = a₁.extra0At ex ∧ a₂.extra1At ex = a₁.extra1At ex := by
      unfold LiveExtraHandle at hex; unfold ConIxArena.extra0At ConIxArena.extra1At
      cases hs : isScratchHandle ex with
      | true => simp [hscrE]
      | false =>
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hex ⊢
        have ax := hext.extraAgree ex.toNat hex.1
        exact ⟨congrArg (· ||| 0) ax.1, congrArg (· ||| 0) ax.2⟩
    exact .letE (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1)
      (liveExtra_of_envExt hext hscrE hex) (hEx.1.trans hx0) (hEx.2.trans hx1) iht ihv ihb
  | @natImm e lo hi hr ht ha0 ha1 =>
    have ag := exprInfo_of_envExt hext hscrE hr
    exact .natImm (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1)
  | @natBig e nh hr ht ha0 hnat =>
    have ag := exprInfo_of_envExt hext hscrE hr
    have hNP : a₂.natPoolAt nh = a₁.natPoolAt nh := by
      unfold LiveNatHandle at hnat; unfold ConIxArena.natPoolAt
      cases hs : isScratchHandle nh with
      | true => simp [hscrE]
      | false =>
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hnat ⊢
        exact hext.natAgree nh.toNat hnat
    dsimp only [exprMapKeys]; rw [← hNP]
    exact .natBig (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0)
      (liveNat_of_envExt hext hscrE hnat)
  | @strLit e sh len hr ht ha0 ha1 hstr =>
    have ag := exprInfo_of_envExt hext hscrE hr
    have hSS : a₂.strLitToString e = a₁.strLitToString e := by
      unfold ConIxArena.strLitToString; dsimp only
      rw [ag.2.1, ag.2.2.1, ha0, ha1]
      have hOff : a₂.strOffAt sh = a₁.strOffAt sh := by
        unfold LiveStrHandle at hstr; unfold ConIxArena.strOffAt
        cases hs : isScratchHandle sh with
        | true => simp [hscrE]
        | false =>
          simp only [hs, Bool.false_eq_true, ↓reduceIte] at hstr ⊢
          exact congrArg (· ||| 0) (hext.strOffAgree sh.toNat hstr.1)
      rw [hOff]
      have hloop : ∀ r k acc, k + r = len.toNat →
          ConIxArena.strLitBytesLoop a₂ (isScratchHandle sh) (a₁.strOffAt sh).toNat len.toNat r k acc =
          ConIxArena.strLitBytesLoop a₁ (isScratchHandle sh) (a₁.strOffAt sh).toNat len.toNat r k acc := by
        intro r; induction r with
        | zero => intro _ _ _; rfl
        | succ r ih =>
          intro k acc hkr
          unfold ConIxArena.strLitBytesLoop
          have hnb : Nat.ble len.toNat k = false := by
            cases hb : Nat.ble len.toNat k with
            | false => rfl | true => have := Nat.le_of_ble_eq_true hb; omega
          simp only [hnb, Bool.false_eq_true, ↓reduceIte]
          have hbEq : a₂.strByteAt (isScratchHandle sh) ((a₁.strOffAt sh).toNat + k) =
              a₁.strByteAt (isScratchHandle sh) ((a₁.strOffAt sh).toNat + k) := by
            unfold ConIxArena.strByteAt; unfold LiveStrHandle at hstr
            cases hs : isScratchHandle sh with
            | true => simp [hscrE]
            | false =>
              simp only [hs, Bool.false_eq_true, ↓reduceIte] at hstr ⊢
              exact congrArg (· ||| (0 : UInt8)) (hext.strBytesAgree ((a₁.strOffAt sh).toNat + k) (by omega))
          rw [hbEq]; exact ih (k + 1) _ (by omega)
      rw [hloop len.toNat 0 ByteArray.empty (Nat.zero_add _)]
    dsimp only [exprMapKeys]; rw [← hSS]
    exact .strLit (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1)
      (liveStr_of_envExt hext hscrE hstr)
  | @proj e scid ex fidx sub Sub hr ht ha0 ha1 hex hx0 hx1 _ ih =>
    have ag := exprInfo_of_envExt hext hscrE hr
    have hEx : a₂.extra0At ex = a₁.extra0At ex ∧ a₂.extra1At ex = a₁.extra1At ex := by
      unfold LiveExtraHandle at hex; unfold ConIxArena.extra0At ConIxArena.extra1At
      cases hs : isScratchHandle ex with
      | true => simp [hscrE]
      | false =>
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hex ⊢
        have ax := hext.extraAgree ex.toNat hex.1
        exact ⟨congrArg (· ||| 0) ax.1, congrArg (· ||| 0) ax.2⟩
    dsimp only [exprMapKeys]
    rw [ceMapKeyFrom_keyOfCid hext hclean₁ scid]
    exact .proj (realExpr_of_envExt hext hscrE hr)
      (by unfold ConIxArena.exprTag at ht ⊢; rw [ag.1]; exact ht) (ag.2.1.trans ha0) (ag.2.2.1.trans ha1)
      (liveExtra_of_envExt hext hscrE hex) (hEx.1.trans hx0) (hEx.2.trans hx1) ih

private theorem ofEnv_scr_counts_cfk (ce : ConIxEnv) :
    (ConIxArena.ofEnv ce 64 64).scratchExprs.extraCount.toNat = 0 ∧
    (ConIxArena.ofEnv ce 64 64).scratchExprs.lvlSliceCount.toNat = 0 ∧
    (ConIxArena.ofEnv ce 64 64).scratchExprs.natCount.toNat = 0 ∧
    (ConIxArena.ofEnv ce 64 64).scratchExprs.strOffCount.toNat = 0 := by
  unfold ConIxArena.ofEnv ScratchExprSoA.empty
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem ofEnv_liveExtra_not_scr {ce : ConIxEnv} {x : UInt32}
    (hx : LiveExtraHandle (ConIxArena.ofEnv ce 64 64) x) : isScratchHandle x = false := by
  have hc := (ofEnv_scr_counts_cfk ce).1
  unfold LiveExtraHandle at hx
  cases hs : isScratchHandle x with
  | true => simp only [hs, ↓reduceIte, hc] at hx; omega
  | false => rfl

private theorem ofEnv_liveLvlSlice_zero_if_scr {ce : ConIxEnv} {p : UInt32}
    (hp : LiveLvlSlice (ConIxArena.ofEnv ce 64 64) p)
    (hb : Nat.ble 0x02000000 (lvlSliceStart p) = true) :
    lvlSliceStart p - 0x02000000 + lvlSliceLen p = 0 := by
  have hc := (ofEnv_scr_counts_cfk ce).2.1
  unfold LiveLvlSlice at hp; dsimp only at hp
  simp only [hb, ↓reduceIte, hc] at hp; omega

private theorem ofEnv_liveNat_not_scr {ce : ConIxEnv} {x : UInt32}
    (hx : LiveNatHandle (ConIxArena.ofEnv ce 64 64) x) : isScratchHandle x = false := by
  have hc := (ofEnv_scr_counts_cfk ce).2.2.1
  unfold LiveNatHandle at hx
  cases hs : isScratchHandle x with
  | true => simp only [hs, ↓reduceIte, hc] at hx; omega
  | false => rfl

private theorem ofEnv_liveStr_not_scr {ce : ConIxEnv} {sh : UInt32} {len : Nat}
    (hx : LiveStrHandle (ConIxArena.ofEnv ce 64 64) sh len) : isScratchHandle sh = false := by
  have hc := (ofEnv_scr_counts_cfk ce).2.2.2
  unfold LiveStrHandle at hx
  cases hs : isScratchHandle sh with
  | true => simp only [hs, ↓reduceIte, hc] at hx; omega
  | false => rfl

private theorem extraAt_of_envExt_cfk {a₁ a₂ : ConIxArena} (hext : ConIxEnvExt a₁.env a₂.env)
    (hscrE : a₂.scratchExprs = a₁.scratchExprs) {ex : UInt32} (hex : LiveExtraHandle a₁ ex) :
    a₂.extra0At ex = a₁.extra0At ex ∧ a₂.extra1At ex = a₁.extra1At ex := by
  unfold LiveExtraHandle at hex; unfold ConIxArena.extra0At ConIxArena.extra1At
  cases hs : isScratchHandle ex with
  | true => simp [hscrE]
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at hex ⊢
    have ax := hext.extraAgree ex.toNat hex.1
    exact ⟨congrArg (· ||| 0) ax.1, congrArg (· ||| 0) ax.2⟩

/-- Transport `ArenaInv` across a `ConIxEnvExt` replacement of `a.env` while keeping
`scratchLvls` and `scratchExprs` untouched! -/
theorem arenaInv_of_conIxEnvExt {a : ConIxArena} {ce₂ : ConIxEnv}
    (hi : ArenaInv a) (hce₂ : EnvSoAInv ce₂)
    (hext : ConIxEnvExt a.env ce₂) (hclean₁ : ConIxEnvKeysClean a.env)
    (hem0₁ : ConIxEnvEmptyMetaZero a.env) :
    ArenaInv ⟨ConIxEnvBox.wrap ce₂, a.scratchLvls, a.scratchExprs⟩ := by
  let a₂ : ConIxArena := ⟨ConIxEnvBox.wrap ce₂, a.scratchLvls, a.scratchExprs⟩
  have ha₂Env : a₂.env = ce₂ := envBox_wrap_get ce₂
  have hextA : ConIxEnvExt a.env a₂.env := ha₂Env ▸ hext
  have hscrL : a₂.scratchLvls = a.scratchLvls := rfl
  have hscrE : a₂.scratchExprs = a.scratchExprs := rfl
  have hLC : ArenaLvlClosed a₂ := by
    intro u hu
    cases hsc : isScratchHandle u with
    | false =>
      have hu2 : LiveLvlHandle (ConIxArena.ofEnv ce₂ 64 64) u := by
        unfold LiveLvlHandle at hu ⊢; simp only [hsc, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at hu ⊢; exact hu
      have hcl := hce₂.lvlClosed u hu2
      have hTag : a₂.lvlTag u = (ConIxArena.ofEnv ce₂ 64 64).lvlTag u := by
        unfold ConIxArena.lvlTag ConIxArena.lvlInfo; simp only [hsc, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv]
      have hA0 : a₂.lvlArg0 u = (ConIxArena.ofEnv ce₂ 64 64).lvlArg0 u := by
        unfold ConIxArena.lvlArg0; simp only [hsc, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv]
      have hA1 : a₂.lvlArg1 u = (ConIxArena.ofEnv ce₂ 64 64).lvlArg1 u := by
        unfold ConIxArena.lvlArg1; simp only [hsc, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv]
      have hL2 : ∀ v, LiveLvlHandle (ConIxArena.ofEnv ce₂ 64 64) v → LiveLvlHandle a₂ v := by
        intro v hv; have ⟨hvns, hvlt⟩ := (ofEnv_liveLvl_iff 64 64 v).mp hv
        unfold LiveLvlHandle; simp [hvns, ha₂Env, hvlt]
      rw [hTag, hA0, hA1]
      exact ⟨fun h => hL2 _ (hcl.1 h), fun h => ⟨hL2 _ (hcl.2 h).1, hL2 _ (hcl.2 h).2⟩⟩
    | true =>
      have hu1 : LiveLvlHandle a u := by
        unfold LiveLvlHandle at hu ⊢; simp only [hsc, ↓reduceIte, hscrL] at hu ⊢; exact hu
      have hcl := hi.lvlInv.closed u hu1
      have hTag : a₂.lvlTag u = a.lvlTag u := by unfold ConIxArena.lvlTag ConIxArena.lvlInfo; simp [hsc, hscrL]
      have hA0 : a₂.lvlArg0 u = a.lvlArg0 u := by unfold ConIxArena.lvlArg0; simp [hsc, hscrL]
      have hA1 : a₂.lvlArg1 u = a.lvlArg1 u := by unfold ConIxArena.lvlArg1; simp [hsc, hscrL]
      rw [hTag, hA0, hA1]
      exact ⟨fun h => liveLvl_of_envExt hextA hscrL (hcl.1 h),
             fun h => ⟨liveLvl_of_envExt hextA hscrL (hcl.2 h).1, liveLvl_of_envExt hextA hscrL (hcl.2 h).2⟩⟩
  -- Every `LvlDenotes a₂ u L` on a Phase-A handle comes from `ConIxArena.ofEnv ce₂ 64 64`;
  -- on a scratch handle, it comes from `a`? Wait: scratch handles can only point to handles ALREADY in `a`!
  have hLvlBack : ∀ {u : LevelId} {L : Level}, LvlDenotes a₂ u L →
      (isScratchHandle u = false → LvlDenotes (ConIxArena.ofEnv ce₂ 64 64) u L) ∧
      (LiveLvlHandle a u → LvlDenotes a u L) := by
    intro u L hd
    induction hd with
    | @zero u hl ht =>
      refine ⟨fun hns => .zero ((ofEnv_liveLvl_iff 64 64 u).mpr ⟨hns, by unfold LiveLvlHandle at hl; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hl; exact hl⟩)
                (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ht ⊢; exact ht),
              fun hl1 => .zero hl1 (by have ag := lvlInfo_of_envExt hextA hscrL hl1; unfold ConIxArena.lvlTag at ht ⊢; rw [← ag.1]; exact ht)⟩
    | @succ u x Lx hl ht ha0 hdx ih =>
      refine ⟨fun hns => ?_, fun hl1 => ?_⟩
      · have hu2 : LiveLvlHandle (ConIxArena.ofEnv ce₂ 64 64) u :=
          (ofEnv_liveLvl_iff 64 64 u).mpr ⟨hns, by unfold LiveLvlHandle at hl; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hl; exact hl⟩
        have ht2 : (ConIxArena.ofEnv ce₂ 64 64).lvlTag u = ltagSucc := by
          unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ht ⊢; exact ht
        have ha02 : (ConIxArena.ofEnv ce₂ 64 64).lvlArg0 u = x := by
          unfold ConIxArena.lvlArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha0 ⊢; exact ha0
        have hx2 := (ofEnv_liveLvl_iff 64 64 x).mp (ha02 ▸ (hce₂.lvlClosed u hu2).1 ht2)
        exact .succ hu2 ht2 ha02 (ih.1 hx2.1)
      · have ag := lvlInfo_of_envExt hextA hscrL hl1
        have ht1 : a.lvlTag u = ltagSucc := by unfold ConIxArena.lvlTag at ht ⊢; rw [← ag.1]; exact ht
        have ha01 : a.lvlArg0 u = x := by rw [← ag.2.1]; exact ha0
        exact .succ hl1 ht1 ha01 (ih.2 (ha01 ▸ (hi.lvlInv.closed u hl1).1 ht1))
    | @max u x y Lx Ly hl ht ha0 ha1 _ _ ihx ihy =>
      refine ⟨fun hns => ?_, fun hl1 => ?_⟩
      · have hu2 : LiveLvlHandle (ConIxArena.ofEnv ce₂ 64 64) u :=
          (ofEnv_liveLvl_iff 64 64 u).mpr ⟨hns, by unfold LiveLvlHandle at hl; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hl; exact hl⟩
        have ht2 : (ConIxArena.ofEnv ce₂ 64 64).lvlTag u = ltagMax := by
          unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ht ⊢; exact ht
        have ha02 : (ConIxArena.ofEnv ce₂ 64 64).lvlArg0 u = x := by
          unfold ConIxArena.lvlArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha0 ⊢; exact ha0
        have ha12 : (ConIxArena.ofEnv ce₂ 64 64).lvlArg1 u = y := by
          unfold ConIxArena.lvlArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha1 ⊢; exact ha1
        have ⟨hx2, hy2⟩ := (hce₂.lvlClosed u hu2).2 (Or.inl ht2)
        exact .max hu2 ht2 ha02 ha12
          (ihx.1 ((ofEnv_liveLvl_iff 64 64 x).mp (ha02 ▸ hx2)).1)
          (ihy.1 ((ofEnv_liveLvl_iff 64 64 y).mp (ha12 ▸ hy2)).1)
      · have ag := lvlInfo_of_envExt hextA hscrL hl1
        have ht1 : a.lvlTag u = ltagMax := by unfold ConIxArena.lvlTag at ht ⊢; rw [← ag.1]; exact ht
        have ha01 : a.lvlArg0 u = x := by rw [← ag.2.1]; exact ha0
        have ha11 : a.lvlArg1 u = y := by rw [← ag.2.2]; exact ha1
        have ⟨hx1, hy1⟩ := (hi.lvlInv.closed u hl1).2 (Or.inl ht1)
        exact .max hl1 ht1 ha01 ha11 (ihx.2 (ha01 ▸ hx1)) (ihy.2 (ha11 ▸ hy1))
    | @imax u x y Lx Ly hl ht ha0 ha1 _ _ ihx ihy =>
      refine ⟨fun hns => ?_, fun hl1 => ?_⟩
      · have hu2 : LiveLvlHandle (ConIxArena.ofEnv ce₂ 64 64) u :=
          (ofEnv_liveLvl_iff 64 64 u).mpr ⟨hns, by unfold LiveLvlHandle at hl; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hl; exact hl⟩
        have ht2 : (ConIxArena.ofEnv ce₂ 64 64).lvlTag u = ltagIMax := by
          unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ht ⊢; exact ht
        have ha02 : (ConIxArena.ofEnv ce₂ 64 64).lvlArg0 u = x := by
          unfold ConIxArena.lvlArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha0 ⊢; exact ha0
        have ha12 : (ConIxArena.ofEnv ce₂ 64 64).lvlArg1 u = y := by
          unfold ConIxArena.lvlArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha1 ⊢; exact ha1
        have ⟨hx2, hy2⟩ := (hce₂.lvlClosed u hu2).2 (Or.inr ht2)
        exact .imax hu2 ht2 ha02 ha12
          (ihx.1 ((ofEnv_liveLvl_iff 64 64 x).mp (ha02 ▸ hx2)).1)
          (ihy.1 ((ofEnv_liveLvl_iff 64 64 y).mp (ha12 ▸ hy2)).1)
      · have ag := lvlInfo_of_envExt hextA hscrL hl1
        have ht1 : a.lvlTag u = ltagIMax := by unfold ConIxArena.lvlTag at ht ⊢; rw [← ag.1]; exact ht
        have ha01 : a.lvlArg0 u = x := by rw [← ag.2.1]; exact ha0
        have ha11 : a.lvlArg1 u = y := by rw [← ag.2.2]; exact ha1
        have ⟨hx1, hy1⟩ := (hi.lvlInv.closed u hl1).2 (Or.inr ht1)
        exact .imax hl1 ht1 ha01 ha11 (ihx.2 (ha01 ▸ hx1)) (ihy.2 (ha11 ▸ hy1))
    | @param u p hl ht ha0 =>
      refine ⟨fun hns => .param ((ofEnv_liveLvl_iff 64 64 u).mpr ⟨hns, by unfold LiveLvlHandle at hl; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hl; exact hl⟩)
                (by unfold ConIxArena.lvlTag ConIxArena.lvlInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ht ⊢; exact ht)
                (by unfold ConIxArena.lvlArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha0 ⊢; exact ha0),
              fun hl1 => .param hl1
                (by have ag := lvlInfo_of_envExt hextA hscrL hl1; unfold ConIxArena.lvlTag at ht ⊢; rw [← ag.1]; exact ht)
                (by have ag := lvlInfo_of_envExt hextA hscrL hl1; rw [← ag.2.1]; exact ha0)⟩
  have hLF : LvlFlagsSound a₂ := by
    intro u L hd
    cases hsc : isScratchHandle u with
    | false =>
      have hf := hce₂.lvlFlags ((hLvlBack hd).1 hsc)
      unfold ConIxArena.lvlIsAlwaysZero ConIxArena.lvlIsNeverZero ConIxArena.lvlHasParam ConIxArena.lvlFlags ConIxArena.lvlInfo at hf ⊢
      simp only [hsc, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at hf ⊢
      exact hf
    | true =>
      have hu1 : LiveLvlHandle a u := by
        have hl := hd.live; unfold LiveLvlHandle at hl ⊢; simp only [hsc, ↓reduceIte, hscrL] at hl ⊢; exact hl
      have hf := hi.lvlInv.flagsSound ((hLvlBack hd).2 hu1)
      unfold ConIxArena.lvlIsAlwaysZero ConIxArena.lvlIsNeverZero ConIxArena.lvlHasParam ConIxArena.lvlFlags ConIxArena.lvlInfo at hf ⊢
      simp only [hsc, ↓reduceIte, hscrL] at hf ⊢
      exact hf
  have hLI : ArenaLvlInv a₂ :=
    ⟨by rw [ha₂Env]; exact hce₂.wf.1,
     by rw [ha₂Env]; exact hce₂.lvlsMax,
     by rw [ha₂Env]; exact hce₂.wf.2.2.2.1,
     hi.lvlInv.sizesOk, hLC, hLF⟩
  have hEC : ArenaExprClosed a₂ := by
    intro e hr
    cases hsc : isScratchHandle e with
    | false =>
      have hr2 : RealExprHandle (ConIxArena.ofEnv ce₂ 64 64) e := by
        unfold RealExprHandle at hr ⊢; simp only [hsc, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at hr ⊢; exact hr
      have hcl := hce₂.exprClosed e hr2
      have hTag : a₂.exprTag e = (ConIxArena.ofEnv ce₂ 64 64).exprTag e := by unfold ConIxArena.exprTag ConIxArena.exprInfo; simp only [hsc, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv]
      have hA0 : a₂.exprArg0 e = (ConIxArena.ofEnv ce₂ 64 64).exprArg0 e := by unfold ConIxArena.exprArg0; simp only [hsc, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv]
      have hA1 : a₂.exprArg1 e = (ConIxArena.ofEnv ce₂ 64 64).exprArg1 e := by unfold ConIxArena.exprArg1; simp only [hsc, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv]
      have hR2 : ∀ x, RealExprHandle (ConIxArena.ofEnv ce₂ 64 64) x → RealExprHandle a₂ x := by
        intro x hx; have ⟨h1, h2, h3⟩ := (ofEnv_realExpr_iff 64 64 x).mp hx
        unfold RealExprHandle; simp [h1, ha₂Env, h2, h3]
      have hL2 : ∀ u, LiveLvlHandle (ConIxArena.ofEnv ce₂ 64 64) u → LiveLvlHandle a₂ u := by
        intro u hu; have ⟨h1, h2⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hu
        unfold LiveLvlHandle; simp [h1, ha₂Env, h2]
      have hSl2 : ∀ p, LiveLvlSlice (ConIxArena.ofEnv ce₂ 64 64) p → LiveLvlSlice a₂ p := by
        intro p hp
        cases hb : Nat.ble 0x02000000 (lvlSliceStart p) with
        | true =>
          have hz := ofEnv_liveLvlSlice_zero_if_scr hp hb
          unfold LiveLvlSlice; dsimp only; simp only [hb, ↓reduceIte]; omega
        | false =>
          unfold LiveLvlSlice at hp ⊢; dsimp only at hp ⊢
          simp only [hb, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at hp ⊢; exact hp
      have hEx2 : ∀ x, LiveExtraHandle (ConIxArena.ofEnv ce₂ 64 64) x → LiveExtraHandle a₂ x := by
        intro x hx
        have hs := ofEnv_liveExtra_not_scr hx
        unfold LiveExtraHandle at hx ⊢
        simp only [hs, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at hx ⊢; exact hx
      have hEx0Eq : ∀ x, LiveExtraHandle (ConIxArena.ofEnv ce₂ 64 64) x → a₂.extra0At x = (ConIxArena.ofEnv ce₂ 64 64).extra0At x := by
        intro x hx; have hs := ofEnv_liveExtra_not_scr hx
        unfold ConIxArena.extra0At; simp only [hs, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv]
      have hEx1Eq : ∀ x, LiveExtraHandle (ConIxArena.ofEnv ce₂ 64 64) x → a₂.extra1At x = (ConIxArena.ofEnv ce₂ 64 64).extra1At x := by
        intro x hx; have hs := ofEnv_liveExtra_not_scr hx
        unfold ConIxArena.extra1At; simp only [hs, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv]
      rw [hTag, hA0, hA1]
      refine ⟨fun h => hR2 _ (hcl.1 h), fun h => hL2 _ (hcl.2.1 h), fun h => hL2 _ (hcl.2.2.1 h),
              fun h => let ⟨hsl, hel⟩ := hcl.2.2.2.1 h; ⟨hSl2 _ hsl, fun i hi => by
                cases hb : Nat.ble 0x02000000 (lvlSliceStart ((ConIxArena.ofEnv ce₂ 64 64).exprArg1 e)) with
                | true =>
                  have hz := ofEnv_liveLvlSlice_zero_if_scr hsl hb; omega
                | false =>
                  have hEl : a₂.lvlSliceElemAt ((ConIxArena.ofEnv ce₂ 64 64).exprArg1 e) i =
                      (ConIxArena.ofEnv ce₂ 64 64).lvlSliceElemAt ((ConIxArena.ofEnv ce₂ 64 64).exprArg1 e) i := by
                    unfold ConIxArena.lvlSliceElemAt; simp only [hb, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv]
                  rw [hEl]; exact hL2 _ (hel i hi)⟩,
              fun h => ⟨hR2 _ (hcl.2.2.2.2.1 h).1, hR2 _ (hcl.2.2.2.2.1 h).2⟩,
              fun h => let ⟨c0, cx, cx0, cx1⟩ := hcl.2.2.2.2.2.1 h
                ⟨hR2 _ c0, hEx2 _ cx, by rw [hEx0Eq _ cx]; exact hR2 _ cx0, by rw [hEx1Eq _ cx]; exact hR2 _ cx1⟩,
              fun h => by
                have hn := hcl.2.2.2.2.2.2.1 h; have hs := ofEnv_liveNat_not_scr hn
                unfold LiveNatHandle at hn ⊢
                simp only [hs, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at hn ⊢; exact hn,
              fun h => by
                have hst := hcl.2.2.2.2.2.2.2.1 h; have hs := ofEnv_liveStr_not_scr hst
                unfold LiveStrHandle at hst ⊢
                have hOffEq : a₂.strOffAt ((ConIxArena.ofEnv ce₂ 64 64).exprArg0 e) =
                    (ConIxArena.ofEnv ce₂ 64 64).strOffAt ((ConIxArena.ofEnv ce₂ 64 64).exprArg0 e) := by
                  unfold ConIxArena.strOffAt; simp only [hs, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv]
                simp only [hs, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv, hOffEq] at hst ⊢; exact hst,
              fun h => let ⟨cx, cx1⟩ := hcl.2.2.2.2.2.2.2.2 h
                ⟨hEx2 _ cx, by rw [hEx1Eq _ cx]; exact hR2 _ cx1⟩⟩
    | true =>
      have hr1 : RealExprHandle a e := by
        unfold RealExprHandle at hr ⊢; simp only [hsc, ↓reduceIte, hscrE] at hr ⊢; exact hr
      have hcl := hi.exprClosed e hr1
      have hTag : a₂.exprTag e = a.exprTag e := by unfold ConIxArena.exprTag ConIxArena.exprInfo; simp [hsc, hscrE]
      have hA0 : a₂.exprArg0 e = a.exprArg0 e := by unfold ConIxArena.exprArg0; simp [hsc, hscrE]
      have hA1 : a₂.exprArg1 e = a.exprArg1 e := by unfold ConIxArena.exprArg1; simp [hsc, hscrE]
      rw [hTag, hA0, hA1]
      refine ⟨fun h => realExpr_of_envExt hextA hscrE (hcl.1 h),
              fun h => liveLvl_of_envExt hextA hscrL (hcl.2.1 h),
              fun h => liveLvl_of_envExt hextA hscrL (hcl.2.2.1 h),
              fun h => let ⟨hsl, hel⟩ := hcl.2.2.2.1 h; ⟨liveLvlSlice_of_envExt hextA hscrE hsl, fun i hi => by
                have hEl : a₂.lvlSliceElemAt (a.exprArg1 e) i = a.lvlSliceElemAt (a.exprArg1 e) i := by
                  unfold ConIxArena.lvlSliceElemAt; unfold LiveLvlSlice at hsl; dsimp only at hsl ⊢
                  cases hb : Nat.ble 0x02000000 (lvlSliceStart (a.exprArg1 e)) with
                  | true => simp [hscrE]
                  | false =>
                    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hsl ⊢
                    exact congrArg (· ||| 0) (hextA.lvlSlicesAgree _ (by omega))
                rw [hEl]; exact liveLvl_of_envExt hextA hscrL (hel i hi)⟩,
              fun h => ⟨realExpr_of_envExt hextA hscrE (hcl.2.2.2.2.1 h).1,
                        realExpr_of_envExt hextA hscrE (hcl.2.2.2.2.1 h).2⟩,
              fun h => let ⟨c0, cx, cx0, cx1⟩ := hcl.2.2.2.2.2.1 h
                let hEx := extraAt_of_envExt_cfk hextA hscrE cx
                ⟨realExpr_of_envExt hextA hscrE c0, liveExtra_of_envExt hextA hscrE cx,
                 by rw [hEx.1]; exact realExpr_of_envExt hextA hscrE cx0,
                 by rw [hEx.2]; exact realExpr_of_envExt hextA hscrE cx1⟩,
              fun h => liveNat_of_envExt hextA hscrE (hcl.2.2.2.2.2.2.1 h),
              fun h => liveStr_of_envExt hextA hscrE (hcl.2.2.2.2.2.2.2.1 h),
              fun h => let ⟨cx, cx1⟩ := hcl.2.2.2.2.2.2.2.2 h
                let hEx := extraAt_of_envExt_cfk hextA hscrE cx
                ⟨liveExtra_of_envExt hextA hscrE cx, by rw [hEx.2]; exact realExpr_of_envExt hextA hscrE cx1⟩⟩
  have hExprBack : ∀ {e : ExprId} {E : Expr .anon}, ExprDenotes a₂ e E →
      (isScratchHandle e = false → ExprDenotes (ConIxArena.ofEnv ce₂ 64 64) e E) ∧
      (RealExprHandle a e → ∃ E₀ : Expr .anon, ExprDenotes a e E₀ ∧ E = exprMapKeys (ceMapKeyFrom a.env ce₂) E₀) := by
    intro e E hd
    induction hd with
    | @bvar e idx hr ht ha0 =>
      refine ⟨fun hns => .bvar ((ofEnv_realExpr_iff 64 64 e).mpr ⟨hns, by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.1,
                by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.2⟩)
                (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ht ⊢; exact ht)
                (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha0 ⊢; exact ha0),
              fun hr1 => have ag := exprInfo_of_envExt hextA hscrE hr1
                ⟨.bvar idx.toNat, .bvar hr1 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht) (by rw [← ag.2.1]; exact ha0), rfl⟩⟩
    | @fvar e fid ty Ty hr ht ha0 ha1 _ ih =>
      refine ⟨fun hns => ?_, fun hr1 => ?_⟩
      · have hr2 : RealExprHandle (ConIxArena.ofEnv ce₂ 64 64) e :=
          (ofEnv_realExpr_iff 64 64 e).mpr ⟨hns, by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.1,
            by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.2⟩
        have ht2 : (ConIxArena.ofEnv ce₂ 64 64).exprTag e = etagFVar := by
          unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ht ⊢; exact ht
        have ha02 : (ConIxArena.ofEnv ce₂ 64 64).exprArg0 e = fid := by
          unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha0 ⊢; exact ha0
        have ha12 : (ConIxArena.ofEnv ce₂ 64 64).exprArg1 e = ty := by
          unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha1 ⊢; exact ha1
        have hty2 := (ofEnv_realExpr_iff 64 64 ty).mp (ha12 ▸ (hce₂.exprClosed e hr2).1 ht2)
        exact .fvar hr2 ht2 ha02 ha12 (ih.1 hty2.1)
      · have ag := exprInfo_of_envExt hextA hscrE hr1
        have ht1 : a.exprTag e = etagFVar := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
        have ha01 : a.exprArg0 e = fid := by rw [← ag.2.1]; exact ha0
        have ha11 : a.exprArg1 e = ty := by rw [← ag.2.2.1]; exact ha1
        obtain ⟨Ty₀, hTy₀, rfl⟩ := ih.2 (ha11 ▸ (hi.exprClosed e hr1).1 ht1)
        exact ⟨.fvar fid.toNat Ty₀, .fvar hr1 ht1 ha01 ha11 hTy₀, rfl⟩
    | @sort e u L hr ht ha0 hu =>
      refine ⟨fun hns => ?_, fun hr1 => ?_⟩
      · have hr2 : RealExprHandle (ConIxArena.ofEnv ce₂ 64 64) e :=
          (ofEnv_realExpr_iff 64 64 e).mpr ⟨hns, by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.1,
            by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.2⟩
        have ht2 : (ConIxArena.ofEnv ce₂ 64 64).exprTag e = etagSort := by
          unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ht ⊢; exact ht
        have ha02 : (ConIxArena.ofEnv ce₂ 64 64).exprArg0 e = u := by
          unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha0 ⊢; exact ha0
        have hu2 := (ofEnv_liveLvl_iff 64 64 u).mp (ha02 ▸ (hce₂.exprClosed e hr2).2.1 ht2)
        exact .sort hr2 ht2 ha02 ((hLvlBack hu).1 hu2.1)
      · have ag := exprInfo_of_envExt hextA hscrE hr1
        have ht1 : a.exprTag e = etagSort := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
        have ha01 : a.exprArg0 e = u := by rw [← ag.2.1]; exact ha0
        exact ⟨.sort L, .sort hr1 ht1 ha01 ((hLvlBack hu).2 (ha01 ▸ (hi.exprClosed e hr1).2.1 ht1)), rfl⟩
    | @const0 e cid hr ht ha0 =>
      refine ⟨fun hns => by
          have hkeq : a₂.env.keyOfCid cid = (ConIxArena.ofEnv ce₂ 64 64).env.keyOfCid cid := by rw [ha₂Env, env_ofEnv]
          rw [hkeq]
          exact .const0 ((ofEnv_realExpr_iff 64 64 e).mpr ⟨hns, by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.1,
            by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.2⟩)
            (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ht ⊢; exact ht)
            (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha0 ⊢; exact ha0),
        fun hr1 => by
          have ag := exprInfo_of_envExt hextA hscrE hr1
          refine ⟨.const (a.env.keyOfCid cid) [],
            .const0 hr1 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht) (by rw [← ag.2.1]; exact ha0), ?_⟩
          simp only [exprMapKeys, ceMapKeyFrom_keyOfCid hext hclean₁ cid, ha₂Env]⟩
    | @const1 e cid u L hr ht ha0 ha1 hu =>
      refine ⟨fun hns => by
          have hr2 : RealExprHandle (ConIxArena.ofEnv ce₂ 64 64) e :=
            (ofEnv_realExpr_iff 64 64 e).mpr ⟨hns, by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.1,
              by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.2⟩
          have ht2 : (ConIxArena.ofEnv ce₂ 64 64).exprTag e = etagConst1 := by
            unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ht ⊢; exact ht
          have ha02 : (ConIxArena.ofEnv ce₂ 64 64).exprArg0 e = cid := by
            unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha0 ⊢; exact ha0
          have ha12 : (ConIxArena.ofEnv ce₂ 64 64).exprArg1 e = u := by
            unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha1 ⊢; exact ha1
          have hu2 := (ofEnv_liveLvl_iff 64 64 u).mp (ha12 ▸ (hce₂.exprClosed e hr2).2.2.1 ht2)
          rw [show a₂.env.keyOfCid cid = (ConIxArena.ofEnv ce₂ 64 64).env.keyOfCid cid by rw [ha₂Env, env_ofEnv]]
          exact .const1 hr2 ht2 ha02 ha12 ((hLvlBack hu).1 hu2.1),
        fun hr1 => by
          have ag := exprInfo_of_envExt hextA hscrE hr1
          have ht1 : a.exprTag e = etagConst1 := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
          have ha11 : a.exprArg1 e = u := by rw [← ag.2.2.1]; exact ha1
          refine ⟨.const (a.env.keyOfCid cid) [L],
            .const1 hr1 ht1 (by rw [← ag.2.1]; exact ha0) ha11 ((hLvlBack hu).2 (ha11 ▸ (hi.exprClosed e hr1).2.2.1 ht1)), ?_⟩
          simp only [exprMapKeys, ceMapKeyFrom_keyOfCid hext hclean₁ cid, ha₂Env]⟩
    | @const e cid p us hr ht ha0 ha1 hsl hlen hus =>
      refine ⟨fun hns => by
          have hr2 : RealExprHandle (ConIxArena.ofEnv ce₂ 64 64) e :=
            (ofEnv_realExpr_iff 64 64 e).mpr ⟨hns, by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.1,
              by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.2⟩
          have ht2 : (ConIxArena.ofEnv ce₂ 64 64).exprTag e = etagConst := by
            unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ht ⊢; exact ht
          have ha02 : (ConIxArena.ofEnv ce₂ 64 64).exprArg0 e = cid := by
            unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha0 ⊢; exact ha0
          have ha12 : (ConIxArena.ofEnv ce₂ 64 64).exprArg1 e = p := by
            unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha1 ⊢; exact ha1
          have ⟨hsl2, hel2⟩ := (hce₂.exprClosed e hr2).2.2.2.1 ht2
          rw [ha12] at hsl2 hel2
          rw [show a₂.env.keyOfCid cid = (ConIxArena.ofEnv ce₂ 64 64).env.keyOfCid cid by rw [ha₂Env, env_ofEnv]]
          refine .const hr2 ht2 ha02 ha12 hsl2 hlen (fun i hi' => ?_)
          cases hb : Nat.ble 0x02000000 (lvlSliceStart p) with
          | true =>
            have hz := ofEnv_liveLvlSlice_zero_if_scr hsl2 hb; omega
          | false =>
            have hEl : a₂.lvlSliceElemAt p i = (ConIxArena.ofEnv ce₂ 64 64).lvlSliceElemAt p i := by
              unfold ConIxArena.lvlSliceElemAt; simp only [hb, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv]
            exact (hLvlBack (hEl ▸ hus i hi')).1 ((ofEnv_liveLvl_iff 64 64 _).mp (hel2 i (hlen ▸ hi'))).1,
        fun hr1 => by
          have ag := exprInfo_of_envExt hextA hscrE hr1
          have ht1 : a.exprTag e = etagConst := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
          have ha11 : a.exprArg1 e = p := by rw [← ag.2.2.1]; exact ha1
          have ⟨hsl1, hel1⟩ := (hi.exprClosed e hr1).2.2.2.1 ht1
          rw [ha11] at hsl1 hel1
          refine ⟨.const (a.env.keyOfCid cid) us, .const hr1 ht1 (by rw [← ag.2.1]; exact ha0) ha11 hsl1 hlen (fun i hi' => ?_), ?_⟩
          · have hEl : a₂.lvlSliceElemAt p i = a.lvlSliceElemAt p i := by
              unfold ConIxArena.lvlSliceElemAt; unfold LiveLvlSlice at hsl1
              cases hb : Nat.ble 0x02000000 (lvlSliceStart p) with
              | true => simp [hb, hscrE]
              | false =>
                simp only [hb, Bool.false_eq_true, ↓reduceIte] at hsl1 ⊢
                exact congrArg (· ||| 0) (hextA.lvlSlicesAgree _ (by omega))
            exact (hLvlBack (hEl ▸ hus i hi')).2 (hel1 i (hlen ▸ hi'))
          · simp only [exprMapKeys, ceMapKeyFrom_keyOfCid hext hclean₁ cid, ha₂Env]⟩
    | @app e f x F X hr ht ha0 ha1 _ _ ih1 ih2 =>
      refine ⟨fun hns => by
          have hr2 : RealExprHandle (ConIxArena.ofEnv ce₂ 64 64) e :=
            (ofEnv_realExpr_iff 64 64 e).mpr ⟨hns, by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.1,
              by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.2⟩
          have ht2 : (ConIxArena.ofEnv ce₂ 64 64).exprTag e = etagApp := by
            unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ht ⊢; exact ht
          have ha02 : (ConIxArena.ofEnv ce₂ 64 64).exprArg0 e = f := by
            unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha0 ⊢; exact ha0
          have ha12 : (ConIxArena.ofEnv ce₂ 64 64).exprArg1 e = x := by
            unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha1 ⊢; exact ha1
          have ⟨h1, h2⟩ := (hce₂.exprClosed e hr2).2.2.2.2.1 (Or.inl ht2)
          exact .app hr2 ht2 ha02 ha12
            (ih1.1 ((ofEnv_realExpr_iff 64 64 f).mp (ha02 ▸ h1)).1)
            (ih2.1 ((ofEnv_realExpr_iff 64 64 x).mp (ha12 ▸ h2)).1),
        fun hr1 => by
          have ag := exprInfo_of_envExt hextA hscrE hr1
          have ht1 : a.exprTag e = etagApp := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
          have ha01 : a.exprArg0 e = f := by rw [← ag.2.1]; exact ha0
          have ha11 : a.exprArg1 e = x := by rw [← ag.2.2.1]; exact ha1
          have ⟨h1, h2⟩ := (hi.exprClosed e hr1).2.2.2.2.1 (Or.inl ht1)
          obtain ⟨F₀, hF₀, rfl⟩ := ih1.2 (ha01 ▸ h1)
          obtain ⟨X₀, hX₀, rfl⟩ := ih2.2 (ha11 ▸ h2)
          exact ⟨.app F₀ X₀, .app hr1 ht1 ha01 ha11 hF₀ hX₀, rfl⟩⟩
    | @lam e d b D B hr ht ha0 ha1 _ _ ih1 ih2 =>
      refine ⟨fun hns => by
          have hr2 : RealExprHandle (ConIxArena.ofEnv ce₂ 64 64) e :=
            (ofEnv_realExpr_iff 64 64 e).mpr ⟨hns, by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.1,
              by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.2⟩
          have ht2 : (ConIxArena.ofEnv ce₂ 64 64).exprTag e = etagLam := by
            unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ht ⊢; exact ht
          have ha02 : (ConIxArena.ofEnv ce₂ 64 64).exprArg0 e = d := by
            unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha0 ⊢; exact ha0
          have ha12 : (ConIxArena.ofEnv ce₂ 64 64).exprArg1 e = b := by
            unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha1 ⊢; exact ha1
          have hpw2 : a₂.exprPwCode e = (ConIxArena.ofEnv ce₂ 64 64).exprPwCode e := by
            unfold ConIxArena.exprPwCode ConIxArena.exprInfo; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv]
          have ⟨h1, h2⟩ := (hce₂.exprClosed e hr2).2.2.2.2.1 (Or.inr (Or.inl ht2))
          rw [hpw2]
          exact .lam hr2 ht2 ha02 ha12
            (ih1.1 ((ofEnv_realExpr_iff 64 64 d).mp (ha02 ▸ h1)).1)
            (ih2.1 ((ofEnv_realExpr_iff 64 64 b).mp (ha12 ▸ h2)).1),
        fun hr1 => by
          have ag := exprInfo_of_envExt hextA hscrE hr1
          have ht1 : a.exprTag e = etagLam := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
          have ha01 : a.exprArg0 e = d := by rw [← ag.2.1]; exact ha0
          have ha11 : a.exprArg1 e = b := by rw [← ag.2.2.1]; exact ha1
          have hpw1 : a₂.exprPwCode e = a.exprPwCode e := by unfold ConIxArena.exprPwCode; rw [ag.1]
          have ⟨h1, h2⟩ := (hi.exprClosed e hr1).2.2.2.2.1 (Or.inr (Or.inl ht1))
          obtain ⟨D₀, hD₀, rfl⟩ := ih1.2 (ha01 ▸ h1)
          obtain ⟨B₀, hB₀, rfl⟩ := ih2.2 (ha11 ▸ h2)
          exact ⟨.lam D₀ B₀ { pw := decodePwCode8 (a.exprPwCode e) }, .lam hr1 ht1 ha01 ha11 hD₀ hB₀, by simp [exprMapKeys, hpw1]⟩⟩
    | @forallE e d b D B hr ht ha0 ha1 _ _ ih1 ih2 =>
      refine ⟨fun hns => by
          have hr2 : RealExprHandle (ConIxArena.ofEnv ce₂ 64 64) e :=
            (ofEnv_realExpr_iff 64 64 e).mpr ⟨hns, by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.1,
              by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.2⟩
          have ht2 : (ConIxArena.ofEnv ce₂ 64 64).exprTag e = etagForallE := by
            unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ht ⊢; exact ht
          have ha02 : (ConIxArena.ofEnv ce₂ 64 64).exprArg0 e = d := by
            unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha0 ⊢; exact ha0
          have ha12 : (ConIxArena.ofEnv ce₂ 64 64).exprArg1 e = b := by
            unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha1 ⊢; exact ha1
          have hpw2 : a₂.exprPwCode e = (ConIxArena.ofEnv ce₂ 64 64).exprPwCode e := by
            unfold ConIxArena.exprPwCode ConIxArena.exprInfo; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv]
          have ⟨h1, h2⟩ := (hce₂.exprClosed e hr2).2.2.2.2.1 (Or.inr (Or.inr ht2))
          rw [hpw2]
          exact .forallE hr2 ht2 ha02 ha12
            (ih1.1 ((ofEnv_realExpr_iff 64 64 d).mp (ha02 ▸ h1)).1)
            (ih2.1 ((ofEnv_realExpr_iff 64 64 b).mp (ha12 ▸ h2)).1),
        fun hr1 => by
          have ag := exprInfo_of_envExt hextA hscrE hr1
          have ht1 : a.exprTag e = etagForallE := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
          have ha01 : a.exprArg0 e = d := by rw [← ag.2.1]; exact ha0
          have ha11 : a.exprArg1 e = b := by rw [← ag.2.2.1]; exact ha1
          have hpw1 : a₂.exprPwCode e = a.exprPwCode e := by unfold ConIxArena.exprPwCode; rw [ag.1]
          have ⟨h1, h2⟩ := (hi.exprClosed e hr1).2.2.2.2.1 (Or.inr (Or.inr ht1))
          obtain ⟨D₀, hD₀, rfl⟩ := ih1.2 (ha01 ▸ h1)
          obtain ⟨B₀, hB₀, rfl⟩ := ih2.2 (ha11 ▸ h2)
          exact ⟨.forallE D₀ B₀ { pw := decodePwCode8 (a.exprPwCode e) }, .forallE hr1 ht1 ha01 ha11 hD₀ hB₀, by simp [exprMapKeys, hpw1]⟩⟩
    | @letE e ty ex v b Ty V B hr ht ha0 ha1 hex hx0 hx1 _ _ _ iht ihv ihb =>
      refine ⟨fun hns => by
          have hr2 : RealExprHandle (ConIxArena.ofEnv ce₂ 64 64) e :=
            (ofEnv_realExpr_iff 64 64 e).mpr ⟨hns, by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.1,
              by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.2⟩
          have ht2 : (ConIxArena.ofEnv ce₂ 64 64).exprTag e = etagLetE := by
            unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ht ⊢; exact ht
          have ha02 : (ConIxArena.ofEnv ce₂ 64 64).exprArg0 e = ty := by
            unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha0 ⊢; exact ha0
          have ha12 : (ConIxArena.ofEnv ce₂ 64 64).exprArg1 e = ex := by
            unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha1 ⊢; exact ha1
          have ⟨ct, cx, cx0, cx1⟩ := (hce₂.exprClosed e hr2).2.2.2.2.2.1 ht2
          rw [ha12] at cx cx0 cx1
          have hxs := ofEnv_liveExtra_not_scr cx
          have hEx0 : a₂.extra0At ex = (ConIxArena.ofEnv ce₂ 64 64).extra0At ex := by
            unfold ConIxArena.extra0At; simp only [hxs, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv]
          have hEx1 : a₂.extra1At ex = (ConIxArena.ofEnv ce₂ 64 64).extra1At ex := by
            unfold ConIxArena.extra1At; simp only [hxs, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv]
          exact .letE hr2 ht2 ha02 ha12 cx (hEx0 ▸ hx0) (hEx1 ▸ hx1)
            (iht.1 ((ofEnv_realExpr_iff 64 64 ty).mp (ha02 ▸ ct)).1)
            (ihv.1 ((ofEnv_realExpr_iff 64 64 v).mp ((hEx0 ▸ hx0) ▸ cx0)).1)
            (ihb.1 ((ofEnv_realExpr_iff 64 64 b).mp ((hEx1 ▸ hx1) ▸ cx1)).1),
        fun hr1 => by
          have ag := exprInfo_of_envExt hextA hscrE hr1
          have ht1 : a.exprTag e = etagLetE := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
          have ha01 : a.exprArg0 e = ty := by rw [← ag.2.1]; exact ha0
          have ha11 : a.exprArg1 e = ex := by rw [← ag.2.2.1]; exact ha1
          have ⟨ct, cx, cx0, cx1⟩ := (hi.exprClosed e hr1).2.2.2.2.2.1 ht1
          rw [ha11] at cx cx0 cx1
          have hEx := extraAt_of_envExt_cfk hextA hscrE cx
          obtain ⟨Ty₀, hTy₀, rfl⟩ := iht.2 (ha01 ▸ ct)
          obtain ⟨V₀, hV₀, rfl⟩ := ihv.2 ((hEx.1.symm.trans hx0) ▸ cx0)
          obtain ⟨B₀, hB₀, rfl⟩ := ihb.2 ((hEx.2.symm.trans hx1) ▸ cx1)
          exact ⟨.letE Ty₀ V₀ B₀ {}, .letE hr1 ht1 ha01 ha11 cx (hEx.1.symm.trans hx0) (hEx.2.symm.trans hx1) hTy₀ hV₀ hB₀, rfl⟩⟩
    | @natImm e lo hiN hr ht ha0 ha1 =>
      refine ⟨fun hns => .natImm ((ofEnv_realExpr_iff 64 64 e).mpr ⟨hns, by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.1,
                by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.2⟩)
                (by unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ht ⊢; exact ht)
                (by unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha0 ⊢; exact ha0)
                (by unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha1 ⊢; exact ha1),
              fun hr1 => have ag := exprInfo_of_envExt hextA hscrE hr1
                ⟨.lit (.natVal (lo.toNat + (hiN.toNat <<< 32))),
                 .natImm hr1 (by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht) (by rw [← ag.2.1]; exact ha0) (by rw [← ag.2.2.1]; exact ha1), rfl⟩⟩
    | @natBig e nh hr ht ha0 hnat =>
      refine ⟨fun hns => by
          have hr2 : RealExprHandle (ConIxArena.ofEnv ce₂ 64 64) e :=
            (ofEnv_realExpr_iff 64 64 e).mpr ⟨hns, by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.1,
              by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.2⟩
          have ht2 : (ConIxArena.ofEnv ce₂ 64 64).exprTag e = etagNatBig := by
            unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ht ⊢; exact ht
          have ha02 : (ConIxArena.ofEnv ce₂ 64 64).exprArg0 e = nh := by
            unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha0 ⊢; exact ha0
          have hn2 := ha02 ▸ (hce₂.exprClosed e hr2).2.2.2.2.2.2.1 ht2
          have hns2 := ofEnv_liveNat_not_scr hn2
          have hNP : a₂.natPoolAt nh = (ConIxArena.ofEnv ce₂ 64 64).natPoolAt nh := by
            unfold ConIxArena.natPoolAt; simp only [hns2, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv]
          rw [hNP]; exact .natBig hr2 ht2 ha02 hn2,
        fun hr1 => by
          have ag := exprInfo_of_envExt hextA hscrE hr1
          have ht1 : a.exprTag e = etagNatBig := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
          have ha01 : a.exprArg0 e = nh := by rw [← ag.2.1]; exact ha0
          have hn1 := ha01 ▸ (hi.exprClosed e hr1).2.2.2.2.2.2.1 ht1
          have hNP : a₂.natPoolAt nh = a.natPoolAt nh := by
            unfold ConIxArena.natPoolAt; unfold LiveNatHandle at hn1
            cases hs : isScratchHandle nh with
            | true => simp [hscrE]
            | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at hn1 ⊢; exact hextA.natAgree nh.toNat hn1
          rw [hNP]; exact ⟨.lit (.natVal (a.natPoolAt nh)), .natBig hr1 ht1 ha01 hn1, rfl⟩⟩
    | @strLit e sh len hr ht ha0 ha1 hstr =>
      refine ⟨fun hns => by
          have hr2 : RealExprHandle (ConIxArena.ofEnv ce₂ 64 64) e :=
            (ofEnv_realExpr_iff 64 64 e).mpr ⟨hns, by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.1,
              by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.2⟩
          have ht2 : (ConIxArena.ofEnv ce₂ 64 64).exprTag e = etagStrLit := by
            unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ht ⊢; exact ht
          have ha02 : (ConIxArena.ofEnv ce₂ 64 64).exprArg0 e = sh := by
            unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha0 ⊢; exact ha0
          have ha12 : (ConIxArena.ofEnv ce₂ 64 64).exprArg1 e = len := by
            unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha1 ⊢; exact ha1
          have hs2 := ha02 ▸ ha12 ▸ (hce₂.exprClosed e hr2).2.2.2.2.2.2.2.1 ht2
          have hss2 := ofEnv_liveStr_not_scr hs2
          have hSS : a₂.strLitToString e = (ConIxArena.ofEnv ce₂ 64 64).strLitToString e := by
            unfold ConIxArena.strLitToString; dsimp only
            rw [ha0, ha1, ha02, ha12, hss2]
            have hOff : a₂.strOffAt sh = (ConIxArena.ofEnv ce₂ 64 64).strOffAt sh := by
              unfold ConIxArena.strOffAt; simp only [hss2, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv]
            rw [hOff]
            have hloop : ∀ r k acc,
                ConIxArena.strLitBytesLoop a₂ false ((ConIxArena.ofEnv ce₂ 64 64).strOffAt sh).toNat len.toNat r k acc =
                ConIxArena.strLitBytesLoop (ConIxArena.ofEnv ce₂ 64 64) false ((ConIxArena.ofEnv ce₂ 64 64).strOffAt sh).toNat len.toNat r k acc := by
              intro r; induction r with
              | zero => intro _ _; rfl
              | succ r ih =>
                intro k acc; unfold ConIxArena.strLitBytesLoop; split; rfl
                have hB : a₂.strByteAt false (((ConIxArena.ofEnv ce₂ 64 64).strOffAt sh).toNat + k) =
                    (ConIxArena.ofEnv ce₂ 64 64).strByteAt false (((ConIxArena.ofEnv ce₂ 64 64).strOffAt sh).toNat + k) := by
                  unfold ConIxArena.strByteAt; simp only [Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv]
                rw [hB]; exact ih (k + 1) _
            rw [hloop]
          rw [hSS]; exact .strLit hr2 ht2 ha02 ha12 hs2,
        fun hr1 => by
          have ag := exprInfo_of_envExt hextA hscrE hr1
          have ht1 : a.exprTag e = etagStrLit := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
          have ha01 : a.exprArg0 e = sh := by rw [← ag.2.1]; exact ha0
          have ha11 : a.exprArg1 e = len := by rw [← ag.2.2.1]; exact ha1
          have hs1 := ha01 ▸ ha11 ▸ (hi.exprClosed e hr1).2.2.2.2.2.2.2.1 ht1
          have hDen1 : ExprDenotes a e (.lit (.strVal (a.strLitToString e))) := .strLit hr1 ht1 ha01 ha11 hs1
          have hDen2 := exprDenotes_of_envExt_from hextA hclean₁ hscrL hscrE hDen1
          have hEq := (ExprDenotes.strLit hr ht ha0 ha1 hstr).det hDen2
          exact ⟨.lit (.strVal (a.strLitToString e)), hDen1, hEq⟩⟩
    | @proj e scid ex fidx sub Sub hr ht ha0 ha1 hex hx0 hx1 _ ih =>
      refine ⟨fun hns => by
          have hr2 : RealExprHandle (ConIxArena.ofEnv ce₂ 64 64) e :=
            (ofEnv_realExpr_iff 64 64 e).mpr ⟨hns, by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.1,
              by unfold RealExprHandle at hr; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env] at hr; exact hr.2⟩
          have ht2 : (ConIxArena.ofEnv ce₂ 64 64).exprTag e = etagProj := by
            unfold ConIxArena.exprTag ConIxArena.exprInfo at ht ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ht ⊢; exact ht
          have ha02 : (ConIxArena.ofEnv ce₂ 64 64).exprArg0 e = scid := by
            unfold ConIxArena.exprArg0 at ha0 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha0 ⊢; exact ha0
          have ha12 : (ConIxArena.ofEnv ce₂ 64 64).exprArg1 e = ex := by
            unfold ConIxArena.exprArg1 at ha1 ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv] at ha1 ⊢; exact ha1
          have ⟨cx, cx1⟩ := (hce₂.exprClosed e hr2).2.2.2.2.2.2.2.2 ht2
          rw [ha12] at cx cx1
          have hxs := ofEnv_liveExtra_not_scr cx
          have hEx0 : a₂.extra0At ex = (ConIxArena.ofEnv ce₂ 64 64).extra0At ex := by
            unfold ConIxArena.extra0At; simp only [hxs, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv]
          have hEx1 : a₂.extra1At ex = (ConIxArena.ofEnv ce₂ 64 64).extra1At ex := by
            unfold ConIxArena.extra1At; simp only [hxs, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv]
          rw [show a₂.env.keyOfCid scid = (ConIxArena.ofEnv ce₂ 64 64).env.keyOfCid scid by rw [ha₂Env, env_ofEnv]]
          exact .proj hr2 ht2 ha02 ha12 cx (hEx0 ▸ hx0) (hEx1 ▸ hx1)
            (ih.1 ((ofEnv_realExpr_iff 64 64 sub).mp ((hEx1 ▸ hx1) ▸ cx1)).1),
        fun hr1 => by
          have ag := exprInfo_of_envExt hextA hscrE hr1
          have ht1 : a.exprTag e = etagProj := by unfold ConIxArena.exprTag at ht ⊢; rw [← ag.1]; exact ht
          have ha01 : a.exprArg0 e = scid := by rw [← ag.2.1]; exact ha0
          have ha11 : a.exprArg1 e = ex := by rw [← ag.2.2.1]; exact ha1
          have ⟨cx, cx1⟩ := (hi.exprClosed e hr1).2.2.2.2.2.2.2.2 ht1
          rw [ha11] at cx cx1
          have hEx := extraAt_of_envExt_cfk hextA hscrE cx
          obtain ⟨Sub₀, hSub₀, rfl⟩ := ih.2 ((hEx.2.symm.trans hx1) ▸ cx1)
          refine ⟨.proj (a.env.keyOfCid scid) fidx.toNat Sub₀,
            .proj hr1 ht1 ha01 ha11 cx (hEx.1.symm.trans hx0) (hEx.2.symm.trans hx1) hSub₀, ?_⟩
          simp only [exprMapKeys, ceMapKeyFrom_keyOfCid hext hclean₁ scid, ha₂Env]⟩
  have hMeta : ∀ {e E}, ExprDenotes a₂ e E → ExprMetaOk a₂ e E := by
    intro e E hd
    cases hsc : isScratchHandle e with
    | false =>
      have hm := hce₂.metaOk ((hExprBack hd).1 hsc)
      have hInfo : a₂.exprInfo e = (ConIxArena.ofEnv ce₂ 64 64).exprInfo e := by unfold ConIxArena.exprInfo; simp only [hsc, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv]
      have hLo : a₂.exprMaskLo e = (ConIxArena.ofEnv ce₂ 64 64).exprMaskLo e := by unfold ConIxArena.exprMaskLo; simp only [hsc, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv]
      have hHi : a₂.exprMaskHi e = (ConIxArena.ofEnv ce₂ 64 64).exprMaskHi e := by unfold ConIxArena.exprMaskHi; simp only [hsc, Bool.false_eq_true, ↓reduceIte, ha₂Env, env_ofEnv]
      refine ⟨by rw [hLo, hHi]; exact hm.mask,
              by unfold ConIxArena.exprBVarBound; rw [hInfo]; exact hm.bvb,
              by unfold ConIxArena.exprHasFVar; rw [hInfo]; exact hm.noFVar,
              by unfold ConIxArena.exprHasLP; rw [hInfo]; exact hm.noLP,
              fun hpf => by
                have hpf2 : (ConIxArena.ofEnv ce₂ 64 64).exprIsProofFast e = true := by
                  unfold ConIxArena.exprIsProofFast at hpf ⊢; rw [← hInfo]; exact hpf
                have hp := hm.proofFast hpf2
                rwa [env_ofEnv, ← ha₂Env] at hp⟩
    | true =>
      have hr1 : RealExprHandle a e := by
        have hr := hd.real; unfold RealExprHandle at hr ⊢; simp only [hsc, ↓reduceIte, hscrE] at hr ⊢; exact hr
      obtain ⟨E₀, hE₀, rfl⟩ := (hExprBack hd).2 hr1
      have hm := hi.metaOk hE₀
      have hInfo : a₂.exprInfo e = a.exprInfo e := by unfold ConIxArena.exprInfo; simp [hsc, hscrE]
      have hLo : a₂.exprMaskLo e = a.exprMaskLo e := by unfold ConIxArena.exprMaskLo; simp [hsc, hscrE]
      have hHi : a₂.exprMaskHi e = a.exprMaskHi e := by unfold ConIxArena.exprMaskHi; simp [hsc, hscrE]
      have hEqCE : exprMapKeys (ceMapKeyFrom a.env ce₂) E₀ = exprMapKeys (ceMapKey ce₂) E₀ := by
        have h1 := exprDenotes_of_envExt hextA hclean₁ hscrL hscrE hE₀
        have h2 := exprDenotes_of_envExt_from hextA hclean₁ hscrL hscrE hE₀
        rw [ha₂Env] at h1 h2
        exact h2.det h1
      refine ⟨by rw [hLo, hHi]; intro k hk; rw [exprMapKeys_hasLooseBVar] at hk; exact hm.mask k hk,
              by unfold ConIxArena.exprBVarBound; rw [hInfo, exprMapKeys_bvarBound]; exact hm.bvb,
              by unfold ConIxArena.exprHasFVar; rw [hInfo, exprMapKeys_hasFvar]; exact hm.noFVar,
              by unfold ConIxArena.exprHasLP; rw [hInfo]; intro h; exact exprMapKeys_noLP _ _ (hm.noLP h),
              fun hpf => by
                have hpf1 : a.exprIsProofFast e = true := by
                  unfold ConIxArena.exprIsProofFast at hpf ⊢; rw [← hInfo]; exact hpf
                rw [hEqCE, ha₂Env]
                exact proofFastSpec_of_envExt hext hclean₁ hem0₁ (hm.proofFast hpf1)⟩
  exact ⟨hLI, by change a₂.env.exprs.totalSize.toNat < maxPhaseAHandles; rw [ha₂Env]; exact hce₂.wf.2.2.2.2.2.1,
         by change a₂.env.exprs.infoAt 0 = 0; rw [ha₂Env]; exact hce₂.pagesInv.nullZero,
         hi.scrCountGe2, hi.scrSlot0Zero, hi.scrSlot1Zero, hi.sizesOk,
         by change a₂.env.wellFormed; rw [ha₂Env]; exact hce₂.wf, hEC, hMeta, hi.substMemoOk⟩

theorem capsSound_back_of_conIxEnvExt {ce₁ ce₂ : ConIxEnv} {envAt : UInt32 → Env .anon}
    {lim caps : UInt32} (hext : ConIxEnvExt ce₁ ce₂) (hclean₁ : ConIxEnvKeysClean ce₁)
    (hnatSucc : ce₂.consts.isVisibleAt cidNatSucc lim = ce₁.consts.isVisibleAt cidNatSucc lim)
    (hcs₂ : CapsSound ce₂ envAt lim caps) :
    CapsSound ce₁ envAt lim caps := by
  refine ⟨fun hn => let ⟨h1, h2⟩ := hcs₂.natLit hn; ⟨h1, hnatSucc ▸ h2⟩,
          hcs₂.strLit, hcs₂.punit, fun cid hno hhas hvis1 => ?_⟩
  have hvis1' := hvis1
  unfold ConstSoA.isVisibleAt at hvis1'
  simp only [Bool.and_eq_true] at hvis1'
  have hlt1N : cid.toNat < ce₁.consts.size := (nat_blt_eq_true _ _).mp hvis1'.1.1
  have hne1' : cmetaKind (ce₁.consts.meta0At cid) ≠ ckindEmpty := fun h => by
    have h0 := hvis1'.1.2; rw [h] at h0; exact absurd h0 (by decide)
  have hltLim1 : u32Lt (ce₁.consts.declLimitAt cid) lim = true := hvis1'.2
  have hag := hext.constsAgree cid hlt1N hne1'
  have hvis2 : ce₂.consts.isVisibleAt cid lim = true := by
    unfold ConstSoA.isVisibleAt
    have hlt2B : Nat.blt cid.toNat ce₂.consts.size = true :=
      Nat.ble_eq_true_of_le (Nat.lt_of_lt_of_le hlt1N hext.constsLe)
    rw [hag.1, hag.2.2.2.2.2]
    simp only [ConstSoA.size] at hlt2B
    simp only [hlt2B, hvis1'.1.2, hltLim1, Bool.and_self]
  have hKeyEq : ce₂.keyOfCid cid = ce₁.keyOfCid cid :=
    hext.keysAgree cid (hclean₁.instNonEmpty cid hlt1N hne1')
  rw [← hKeyEq]
  exact hcs₂.natOp cid hno hhas hvis2

/-- **Lazy-Mirror `WorkerInv` Transport (`workerInv_of_conIxEnvExt`):**
Replacing `w.arena.env` with any monotone `ConIxEnvExt` extension `ce₂` (while keeping all
scratch pools, `ScopedFVarTable`, and all 6 epoch-stamped worker caches intact!) preserves
`WorkerInv envAt` whenever `cidNatSucc`'s visibility is unchanged! -/
theorem workerInv_of_conIxEnvExt {envAt : UInt32 → Env .anon} {w : ConIxWorker} {ce₂ : ConIxEnv}
    (hw : WorkerInv envAt w)
    (hce₂ : EnvSoAInv ce₂) (hsim₂ : FastEnvSim ce₂ envAt)
    (hext : ConIxEnvExt w.arena.env ce₂)
    (hclean₁ : ConIxEnvKeysClean w.arena.env) (hem0₁ : ConIxEnvEmptyMetaZero w.arena.env)
    (hclean₂ : ConIxEnvKeysClean ce₂) (hinj₂ : GlobalKeyInj ce₂)
    (hstoreNE : ∀ lim, StoreNoEmptyKeys (envAt lim))
    (hnatSucc : ∀ lim, ce₂.consts.isVisibleAt cidNatSucc lim = w.arena.env.consts.isVisibleAt cidNatSucc lim)
    (hcaps₂ : CapsSound ce₂ envAt w.taskLimit w.taskCaps) :
    WorkerInv envAt { w with arena := ⟨ConIxEnvBox.wrap ce₂, w.arena.scratchLvls, w.arena.scratchExprs⟩ } := by
  let a₂ : ConIxArena := ⟨ConIxEnvBox.wrap ce₂, w.arena.scratchLvls, w.arena.scratchExprs⟩
  have ha₂Env : a₂.env = ce₂ := envBox_wrap_get ce₂
  have hextA : ConIxEnvExt w.arena.env a₂.env := ha₂Env ▸ hext
  let σ := ceMapKeyFrom w.arena.env a₂.env
  have hfix : ∀ k, ¬ isConIxEmptyKey k → σ k = k := fun _ hk => ceMapKeyFrom_eq_self hk
  have hnoSucc : ∀ k, isConIxEmptyKey k → σ k ≠ natSuccName := fun k hk => by
    show ceMapKeyFrom w.arena.env a₂.env k ≠ natSuccName
    rw [ha₂Env]
    exact ceMapKeyFrom_ne_pinned_role hclean₁ hclean₂ hinj₂ hk (pin := cidNatSucc) (by decide)
  have hnoAdd : ∀ k, isConIxEmptyKey k → σ k ≠ natAddName := fun k hk => by
    show ceMapKeyFrom w.arena.env a₂.env k ≠ natAddName
    rw [ha₂Env]
    exact ceMapKeyFrom_ne_pinned_role hclean₁ hclean₂ hinj₂ hk (pin := cidNatAdd) (by decide)
  have hdenE : ∀ {e E}, ExprDenotes w.arena e E → ExprDenotes a₂ e (exprMapKeys σ E) :=
    fun hd => exprDenotes_of_envExt_from hextA hclean₁ rfl rfl hd
  have hdenL : ∀ {u L}, LvlDenotes w.arena u L → LvlDenotes a₂ u L :=
    fun hd => lvlDenotes_of_envExt hextA rfl hd
  have hcsBack : ∀ lim c, CapsSound a₂.env envAt lim c → CapsSound w.arena.env envAt lim c :=
    fun lim c hcs => capsSound_back_of_conIxEnvExt hext hclean₁ (hnatSucc lim) (ha₂Env ▸ hcs)
  have hFVarEnt : FVarEntriesInv a₂ w.fvars :=
    ⟨hw.fvarEntries.activeCapLt, fun v h1 h2 =>
      let ⟨hns, Dom, hD, hE⟩ := hw.fvarEntries.entries v h1 h2
      ⟨hns, exprMapKeys σ Dom, hdenE hD, hdenE hE⟩⟩
  have hWhnf : ∀ {m : EpochMap32}, m.Inv (WhnfCacheEntry envAt w.arena w.fvars) w.curEpoch →
      m.Inv (WhnfCacheEntry envAt a₂ w.fvars) w.curEpoch := fun hinv =>
    ⟨hinv.1, hinv.2.1, fun i hi hst => by
      obtain ⟨hns, E, Out, hE, hOut, hIn, hSub, hSelf, hRed⟩ := hinv.2.2 i hi hst
      refine ⟨hns, exprMapKeys σ E, exprMapKeys σ Out, hdenE hE, hdenE hOut,
        (exprMapKeys_fVarsOrdered σ E).mpr hIn,
        fun v hv => (exprMapKeys_occFVar σ E v).mpr (hSub v ((exprMapKeys_occFVar σ Out v).mp hv)),
        (exprMapKeys_fVarsOrdered σ Out).mpr hSelf,
        fun lim c d hlim hcomp hcs hOrd => ?_⟩
      rw [exprMapKeys_renCanon] at hOrd
      rw [exprMapKeys_renCanon, exprMapKeys_renCanon]
      obtain ⟨K, hK, hKle⟩ := hRed lim c d hlim hcomp (hcsBack lim c hcs)
        ((exprMapKeys_fVarsOrdered σ _).mp hOrd)
      exact ⟨exprMapKeys σ K, khmRed_exprMapKeys (hstoreNE lim) hfix hnoSucc hnoAdd hK,
             exprMapKeys_levelEquiv σ hKle⟩⟩
  have hRawWhnf : w.rawWhnfC.Inv (WmWhnfCacheEntry envAt a₂) w.curEpoch :=
    ⟨hw.rawWhnfInv.1, hw.rawWhnfInv.2.1, fun i hi hst => by
      obtain ⟨E, W, hE, hW, hOrd, hRed⟩ := hw.rawWhnfInv.2.2 i hi hst
      refine ⟨exprMapKeys σ E, exprMapKeys σ W, hdenE hE, hdenE hW,
        fun S hSO => (exprMapKeys_fVarsOrdered σ W).mpr (hOrd S ((exprMapKeys_fVarsOrdered σ E).mp hSO)),
        fun lim caps' d hlim hcomp hcs => ?_⟩
      obtain ⟨K, hK, hKle⟩ := hRed lim caps' d hlim hcomp (hcsBack lim caps' hcs)
      exact ⟨exprMapKeys σ K, by rw [← exprMapKeys_zeta]; exact khmRed_exprMapKeys (hstoreNE lim) hfix hnoSucc hnoAdd hK,
             by rw [← exprMapKeys_zeta]; exact exprMapKeys_levelEquiv σ hKle⟩⟩
  have hDelta : w.deltaC.Inv (DeltaCacheEntry envAt a₂) w.curEpoch :=
    ⟨hw.deltaInv.1, hw.deltaInv.2.1, fun i hi hst => by
      obtain ⟨hns, Head, Body, hH, hB, hOrd, hRed⟩ := hw.deltaInv.2.2 i hi hst
      refine ⟨hns, exprMapKeys σ Head, exprMapKeys σ Body, hdenE hH, hdenE hB,
        fun S => (exprMapKeys_fVarsOrdered σ Body).mpr (hOrd S),
        fun lim d hlim => ?_⟩
      obtain ⟨K, hK, hKle⟩ := hRed lim d hlim
      exact ⟨exprMapKeys σ K, by rw [← exprMapKeys_zeta]; exact khmRed_exprMapKeys (hstoreNE lim) hfix hnoSucc hnoAdd hK,
             by rw [← exprMapKeys_zeta]; exact exprMapKeys_levelEquiv σ hKle⟩⟩
  have hInst : w.instC.Inv (InstCacheEntry a₂) w.curEpoch :=
    ⟨hw.instInv.1, hw.instInv.2.1, fun i hi hst => by
      obtain ⟨hns, cE, rE, kC, us, Raw, Out, hk, hC, hR, hO, hLE⟩ := hw.instInv.2.2 i hi hst
      exact ⟨hns, cE, rE, σ kC, us, exprMapKeys σ Raw, exprMapKeys σ Out, hk, hdenE hC, hdenE hR, hdenE hO,
        by rw [← exprMapKeys_instLevels]; exact exprMapKeys_levelEquiv σ hLE⟩⟩
  have hInf : ∀ {g : Grade} {m : EpochMap32}, m.Inv (InferCacheEntry envAt g w.arena w.fvars) w.curEpoch →
      m.Inv (InferCacheEntry envAt g a₂ w.fvars) w.curEpoch := fun hinv =>
    ⟨hinv.1, hinv.2.1, fun i hi hst => by
      obtain ⟨hns, E, T, hE, hT, hIn, hSub, hSelf, hInf⟩ := hinv.2.2 i hi hst
      refine ⟨hns, exprMapKeys σ E, exprMapKeys σ T, hdenE hE, hdenE hT,
        (exprMapKeys_fVarsOrdered σ E).mpr hIn,
        fun v hv => (exprMapKeys_occFVar σ E v).mpr (hSub v ((exprMapKeys_occFVar σ T v).mp hv)),
        (exprMapKeys_fVarsOrdered σ T).mpr hSelf,
        fun lim c d hlim hcomp hcs hOrd => ?_⟩
      rw [exprMapKeys_renCanon] at hOrd
      rw [exprMapKeys_renCanon, exprMapKeys_renCanon]
      obtain ⟨K, hK, hKle⟩ := hInf lim c d hlim hcomp (hcsBack lim c hcs)
        ((exprMapKeys_fVarsOrdered σ _).mp hOrd)
      exact ⟨exprMapKeys σ K, khmInfer_exprMapKeys (hstoreNE lim) hfix hnoSucc hnoAdd hK,
             exprMapKeys_levelEquiv σ hKle⟩⟩
  have hDefEq : w.defeqC.Inv (DefEqCacheEntry envAt a₂ w.fvars) w.curEpoch :=
    ⟨hw.defeqInv.1, hw.defeqInv.2.1, fun i hi hst hacc => by
      obtain ⟨x, y, X, Y, hk, hX, hY, hInX, hInY, hDe⟩ := hw.defeqInv.2.2 i hi hst hacc
      refine ⟨x, y, exprMapKeys σ X, exprMapKeys σ Y, hk, hdenE hX, hdenE hY,
        (exprMapKeys_fVarsOrdered σ X).mpr hInX, (exprMapKeys_fVarsOrdered σ Y).mpr hInY,
        fun lim c d hlim hcomp hcs hOrdX hOrdY => ?_⟩
      rw [exprMapKeys_renCanon] at hOrdX hOrdY
      rw [exprMapKeys_renCanon, exprMapKeys_renCanon]
      exact khmDefEq_exprMapKeys (hstoreNE lim) hfix hnoSucc hnoAdd
        (hDe lim c d hlim hcomp (hcsBack lim c hcs)
          ((exprMapKeys_fVarsOrdered σ _).mp hOrdX) ((exprMapKeys_fVarsOrdered σ _).mp hOrdY))⟩
  have hLvlC : LvlLeqCacheInv a₂ w.curEpoch w.lvlLeqC :=
    ⟨hw.lvlCacheInv.1, hw.lvlCacheInv.2.1, fun i hi hst hacc u v ku kv hcan hk => by
      obtain ⟨Lu, Lv, hu, hv, hle⟩ := hw.lvlCacheInv.2.2 i hi hst hacc u v ku kv hcan hk
      exact ⟨Lu, Lv, hdenL hu, hdenL hv, hle⟩⟩
  exact ⟨hw.epNe0, arenaInv_of_conIxEnvExt hw.arenaInv hce₂ hext hclean₁ hem0₁,
         hw.wmWF, hw.fvarValid, hw.fvarChain, hFVarEnt,
         hWhnf hw.whnfCoreInv, hWhnf hw.whnfInv, hRawWhnf, hDelta, hInst,
         hInf hw.inferInv, hInf hw.inferIOInv, hDefEq, hLvlC,
         by change FastEnvSim (ConIxEnvBox.wrap ce₂).get envAt; rw [envBox_wrap_get]; exact hsim₂,
         by change CapsSound (ConIxEnvBox.wrap ce₂).get envAt w.taskLimit w.taskCaps; rw [envBox_wrap_get]; exact hcaps₂,
         hw.readLimLe⟩

end Ix.ConIx.Verify

