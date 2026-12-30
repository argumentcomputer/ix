module

public import IxCK.ConIx.Verify.NbEPreAnnSound
public import IxCK.Kernel.Verify.NativeCore
import all IxCK.Kernel.Verify.NativeTypes
import all IxCK.Kernel.Verify.EqFast

@[expose] public section

/-!
# Shared Unannotated NbE Checker Infrastructure (`IxCK.ConIx.Verify.NbEUnannBase`)

Shared syntactic lemmas and the 11-way mutual soundness specification `NbEUnannSound`
for `NbE.lean` Section 2 (`nbeCheckUnann`, `nbeCheckUnannLamTele`, `nbeCheckUnannAppSpine`,
`nbeInferUnann`, `nbeInferUnannStep`, `nbeInferUnannForallTele`, `nbeInferUnannLamTele`,
`nbeInferUnannAppSpine`, `nbeAnnotInferUnann`, `nbeAnnotInferUnannStep`,
`nbeAnnotInferAppSpine`).

Strictly `⊆ [propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.Kernel (Mode Key Role Level LevelParam Literal BinderMeta PropWhen ReducibilityHint
  Expr ConstantVal ConstantInfo IndCaps RecRule RecRuleFire ProjEntry ProjTable
  Env EnvExt StoreClosed EnvWF
  HExpr HConstantVal HConstInfo HRecRule HRecRuleFire HProjEntry HProjTable FinalHEnv
  HConstHead HBinderParts
  FinalHEnvAgree HEnvAgree RecCtorsResolved NatOpGuardInv
  hexprEqFO levelEqFO levelListEqFO keyEqArr keyEqFO pwEqFO pwParamsDefinedFO
  fvarBoundDeep natName stringName exprHasBLP exprMetaFO exprMetaMergeBinFO
  IsFvarChain
  hIsSmallMeta hAllBVarClosed hEqInstListClosed
  hCollectAppSpineAcc hCollectAppSpineRev hExprAsConst? hExprAsForall? hExprAsSort?
  hLamPw hTypeSortPW
  hexprEqFO_toExpr keyEqArr_sound pwEqFO_eq pwParamsDefinedFO_eq
  hAllBVarClosed_iff hEqInstListClosed_sound
  hCollectAppSpineAcc_spec hCollectAppSpineRev_spec
  hLamPw_eq hTypeSortPW_sound
  constsResolve_getAppFn constsResolve_getAppArgs constsResolve_mkAppN
  constsResolve_instantiateList constsResolve_abstract1 constsResolve_abstractRange
  abstractRange_zero abstractRange_succ abstractRange_eq_self
  abstractRange_instantiateList_fvarChain
  fvarRange_le_fvarBoundDeep fvarsBelow_of_fvarRange_le)
open Ix.Kernel.Rules (Grade Red DefEq DefEqList Infer Annot)
open Ix.ConIx

local instance (priority := high) instBEqU8NbEUB : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32NbEUB : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64NbEUB : BEq UInt64 := ⟨beqU64⟩

/-! ## Section 1: `NbEUnannInOk` & `NbEStateStep` Lifting -/

/-- Unannotated input well-formedness: `e.Wf`, `letsBelow`, `fvar` leaf types resolved,
and all level parameters of `expandLets lets e` defined in `lps`. -/
def NbEUnannInOk (env : Env .anon) (lps : List LevelParam) (lets : NbELetStore)
    (e : HExpr .anon) : Prop :=
  e.Wf ∧ e.toExpr.letsBelow lets.count.toNat ∧
  NbEFVarTypesRes env (expandLets lets e.toExpr) ∧
  (expandLets lets e.toExpr).allLevelParamsDefined lps = true

theorem NbEUnannInOk.of_exprOk {env : Env .anon} {lps : List LevelParam} {lets : NbELetStore}
    {e : HExpr .anon} (h : NbEExprOk env lets e)
    (hlp : (expandLets lets e.toExpr).allLevelParamsDefined lps = true) :
    NbEUnannInOk env lps lets e :=
  ⟨h.1, h.2.1, nbEFVarTypesRes_of_constsResolve h.2.2, hlp⟩

theorem NbEStateStep.expandEq {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st₁ st₂ : NbEWorkerState}
    (hi₁ : NbEWorkerInv ctxF envAt lps st₁) (hi₂ : NbEWorkerInv ctxF envAt lps st₂)
    (hs : NbEStateStep st₁ st₂) {e : Expr .anon} (hbel : e.letsBelow st₁.lets.count.toNat) :
    expandLets st₂.lets e = expandLets st₁.lets e :=
  expandLets_ext_eq hi₁.letsInv.wf hi₂.letsInv.wf hs.letsExt hbel

theorem NbEStateStep.exprOk {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st₁ st₂ : NbEWorkerState}
    (hi₁ : NbEWorkerInv ctxF envAt lps st₁) (hi₂ : NbEWorkerInv ctxF envAt lps st₂)
    (hs : NbEStateStep st₁ st₂) {e : HExpr .anon}
    (h : NbEExprOk (envAt st₁.taskLimit) st₁.lets e) :
    NbEExprOk (envAt st₂.taskLimit) st₂.lets e :=
  ⟨h.1, h.2.1.mono hs.letsExt.countLe,
   by rw [hs.limEq, hs.expandEq hi₁ hi₂ h.2.1]; exact h.2.2⟩

theorem NbEStateStep.unannInOk {ctxF : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {st₁ st₂ : NbEWorkerState}
    (hi₁ : NbEWorkerInv ctxF envAt lps st₁) (hi₂ : NbEWorkerInv ctxF envAt lps st₂)
    (hs : NbEStateStep st₁ st₂) {e : HExpr .anon}
    (h : NbEUnannInOk (envAt st₁.taskLimit) lps st₁.lets e) :
    NbEUnannInOk (envAt st₂.taskLimit) lps st₂.lets e :=
  ⟨h.1, h.2.1.mono hs.letsExt.countLe,
   by rw [hs.limEq, hs.expandEq hi₁ hi₂ h.2.1]; exact h.2.2.1,
   by rw [hs.expandEq hi₁ hi₂ h.2.1]; exact h.2.2.2⟩

/-! ## Section 2: Syntactic Frame, `Annot`, `bvarBound`, & `allLevelParamsDefined` Helpers -/

theorem lbb_mono_u : ∀ {e : Expr .anon} {k₁ k₂ : Nat},
    k₁ ≤ k₂ → e.looseBVarsBounded k₁ = true → e.looseBVarsBounded k₂ = true := by
  intro e; induction e with
  | bvar i => intro _ _ hle h; simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h ⊢; omega
  | sort _ | const _ _ | lit _ | fvar _ _ => intro _ _ _ h; exact h
  | app _ _ ih1 ih2 =>
    intro _ _ hle h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 hle h.1, ih2 hle h.2⟩
  | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    intro _ _ hle h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 hle h.1, ih2 (Nat.add_le_add_right hle 1) h.2⟩
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro _ _ hle h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨⟨ih1 hle h.1.1, ih2 hle h.1.2⟩, ih3 (Nat.add_le_add_right hle 1) h.2⟩
  | proj _ _ _ ih => intro _ _ hle h; exact ih hle h

theorem lbb_inst1_u {v : Expr .anon} (hv : v.looseBVarsBounded 0 = true) :
    ∀ {e : Expr .anon} {k : Nat},
      e.looseBVarsBounded (k + 1) = true → (e.instantiate1 v k).looseBVarsBounded k = true := by
  intro e; induction e with
  | bvar i =>
    intro k h; simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    unfold Expr.instantiate1
    by_cases h1 : i = k
    · simp only [h1, ↓reduceIte]; exact lbb_mono_u (Nat.zero_le k) hv
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i > k
      · simp only [h2, ↓reduceIte, Expr.looseBVarsBounded, decide_eq_true_eq]; omega
      · simp only [h2, ↓reduceIte, Expr.looseBVarsBounded, decide_eq_true_eq]; omega
  | sort _ | const _ _ | lit _ | fvar _ _ => intro _ h; exact h
  | app _ _ ih1 ih2 =>
    intro k h; simp only [Expr.instantiate1, Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 h.1, ih2 h.2⟩
  | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    intro k h; simp only [Expr.instantiate1, Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 h.1, ih2 h.2⟩
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro k h; simp only [Expr.instantiate1, Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨⟨ih1 h.1.1, ih2 h.1.2⟩, ih3 h.2⟩
  | proj _ _ _ ih => intro k h; exact ih h

theorem lbb_abs1_u {d : Nat} :
    ∀ (e : Expr .anon) (k : Nat),
      e.looseBVarsBounded k = true → (e.abstract1 d k).looseBVarsBounded (k + 1) = true := by
  intro e; induction e with
  | bvar i =>
    intro k h; simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    unfold Expr.abstract1; simp only [Expr.looseBVarsBounded, decide_eq_true_eq]; omega
  | fvar idx ty =>
    intro k _; unfold Expr.abstract1
    by_cases h1 : idx = d
    · simp only [h1, ↓reduceIte, Expr.looseBVarsBounded, decide_eq_true_eq]; omega
    · simp only [h1, ↓reduceIte]; rfl
  | sort _ | const _ _ | lit _ => intro _ _; rfl
  | app _ _ ih1 ih2 =>
    intro k h; simp only [Expr.abstract1, Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k h.1, ih2 k h.2⟩
  | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    intro k h; simp only [Expr.abstract1, Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k h.1, ih2 (k + 1) h.2⟩
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro k h; simp only [Expr.abstract1, Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨⟨ih1 k h.1.1, ih2 k h.1.2⟩, ih3 (k + 1) h.2⟩
  | proj _ _ _ ih => intro k h; exact ih k h

theorem wscoped_abs1_u {d : Nat} :
    ∀ {e : Expr .anon} (k : Nat), e.WScoped (d + 1) → (e.abstract1 d k).WScoped d := by
  intro e; induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _; simp [Expr.abstract1, Expr.WScoped]
  | fvar idx ty =>
    intro k hw; simp only [Expr.WScoped] at hw; unfold Expr.abstract1
    by_cases h1 : idx = d
    · simp [h1, Expr.WScoped]
    · simp only [h1, ↓reduceIte, Expr.WScoped]; exact ⟨by omega, hw.2⟩
  | app _ _ ih1 ih2 =>
    intro k hw; simp only [Expr.WScoped] at hw
    simp only [Expr.abstract1, Expr.WScoped]; exact ⟨ih1 k hw.1, ih2 k hw.2⟩
  | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    intro k hw; simp only [Expr.WScoped] at hw
    simp only [Expr.abstract1, Expr.WScoped]; exact ⟨ih1 k hw.1, ih2 (k + 1) hw.2⟩
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro k hw; simp only [Expr.WScoped] at hw
    simp only [Expr.abstract1, Expr.WScoped]; exact ⟨ih1 k hw.1, ih2 k hw.2.1, ih3 (k + 1) hw.2.2⟩
  | proj _ _ _ ih =>
    intro k hw; simp only [Expr.WScoped] at hw
    simp only [Expr.abstract1, Expr.WScoped]; exact ih k hw

theorem leaves_lt_of_wscoped_u :
    ∀ {e : Expr .anon} {d : Nat}, e.WScoped d → ∀ l ∈ e.fvarLeaves, l.1 < d := by
  intro e; induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _ _ hl; simp [Expr.fvarLeaves] at hl
  | fvar idx ty ih =>
    intro d hw l hl; simp only [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves, List.mem_cons] at hl
    rcases hl with rfl | hm; exact hw.1; exact Nat.lt_trans (ih hw.2 l hm) hw.1
  | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    intro d hw l hl; simp only [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hm | hm; exact ih1 hw.1 l hm; exact ih2 hw.2 l hm
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro d hw l hl; simp only [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with (hm | hm) | hm; exact ih1 hw.1 l hm; exact ih2 hw.2.1 l hm; exact ih3 hw.2.2 l hm
  | proj _ _ _ ih =>
    intro d hw l hl; simp only [Expr.WScoped] at hw; simp only [Expr.fvarLeaves] at hl
    exact ih hw l hl

theorem wscoped_of_fvarBoundDeep_le :
    ∀ {e : Expr .anon} {d k : Nat}, e.WScoped d → fvarBoundDeep e ≤ k → e.WScoped k := by
  intro e; induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _ _ _; simp [Expr.WScoped]
  | fvar idx ty =>
    intro d k hw hfb; simp only [Expr.WScoped] at hw ⊢
    simp only [fvarBoundDeep, Nat.max_le] at hfb
    exact ⟨by omega, hw.2⟩
  | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    intro d k hw hfb; simp only [Expr.WScoped] at hw ⊢
    simp only [fvarBoundDeep, Nat.max_le] at hfb
    exact ⟨ih1 hw.1 hfb.1, ih2 hw.2 hfb.2⟩
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro d k hw hfb; simp only [Expr.WScoped] at hw ⊢
    simp only [fvarBoundDeep, Nat.max_le] at hfb
    exact ⟨ih1 hw.1 hfb.1.1, ih2 hw.2.1 hfb.1.2, ih3 hw.2.2 hfb.2⟩
  | proj _ _ _ ih =>
    intro d k hw hfb; simp only [Expr.WScoped] at hw ⊢
    exact ih hw hfb

theorem nbEFrame_of_fvarBoundDeep_le {d k : Nat} {e : Expr .anon}
    (h : NbEFrame d e) (hfb : fvarBoundDeep e ≤ k) : NbEFrame k e :=
  ⟨wscoped_of_fvarBoundDeep_le h.1 hfb, h.2.1, h.2.2⟩

theorem fvarBoundDeep_le_of_wscoped :
    ∀ {e : Expr .anon} {d : Nat}, e.WScoped d → fvarBoundDeep e ≤ d := by
  intro e; induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _; exact Nat.zero_le _
  | fvar idx ty ih =>
    intro d hw; simp only [Expr.WScoped] at hw
    simp only [fvarBoundDeep, Nat.max_le]
    exact ⟨hw.1, Nat.le_trans (ih hw.2) (Nat.le_of_lt hw.1)⟩
  | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    intro d hw; simp only [Expr.WScoped] at hw
    simp only [fvarBoundDeep, Nat.max_le]; exact ⟨ih1 hw.1, ih2 hw.2⟩
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro d hw; simp only [Expr.WScoped] at hw
    simp only [fvarBoundDeep, Nat.max_le]; exact ⟨⟨ih1 hw.1, ih2 hw.2.1⟩, ih3 hw.2.2⟩
  | proj _ _ _ ih => intro d hw; simp only [Expr.WScoped] at hw; exact ih hw

/-- Pointwise relation between two lists. -/
inductive ListRel {α β : Type _} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a b as bs} : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

private theorem annot_frame_binder {d : Nat} {ty body ty' body' : Expr .anon}
    (hfrT : NbEFrame d ty) (hwB : body.WScoped d) (hlbB : body.looseBVarsBounded 1 = true)
    (hlB : body.LeavesBounded)
    (ih1 : NbEFrame d ty → NbEFrame d ty' ∧ NbELeavesSub ty' ty)
    (ih2 : NbEFrame (d + 1) (body.instantiate1 (.fvar d ty') 0) →
      NbEFrame (d + 1) body' ∧ NbELeavesSub body' (body.instantiate1 (.fvar d ty') 0)) :
    (ty'.WScoped d ∧ (body'.abstract1 d 0).WScoped d) ∧
    (ty'.looseBVarsBounded 0 = true ∧ (body'.abstract1 d 0).looseBVarsBounded 1 = true) ∧
    (∀ l ∈ ty'.fvarLeaves ++ (body'.abstract1 d 0).fvarLeaves,
      l ∈ ty.fvarLeaves ++ body.fvarLeaves) := by
  obtain ⟨hfrT', hsT⟩ := ih1 hfrT
  have hfv : NbEFrame (d + 1) (.fvar d ty') :=
    ⟨by simp only [Expr.WScoped]; exact ⟨Nat.lt_succ_self d, hfrT'.1⟩, rfl, fun l h => by
      simp only [Expr.fvarLeaves, List.mem_cons] at h
      rcases h with rfl | hm; exact hfrT'.2.1; exact hfrT'.2.2 l hm⟩
  have hbo : NbEFrame (d + 1) (body.instantiate1 (.fvar d ty') 0) :=
    ⟨Expr.WScoped.instantiate1_gen hfv.1 0
       (Expr.WScoped.of_wscopedB (wscopedB_mono (Nat.le_succ d) (Expr.WScoped.to_wscopedB hwB))),
     lbb_inst1_u rfl hlbB, fun l h => by
       rcases Expr.fvarLeaves_instantiate1 body 0 h with h1 | h2
       · exact hlB l h1
       · exact hfv.2.2 l h2⟩
  obtain ⟨⟨hwB', hlbB', _⟩, hsB⟩ := ih2 hbo
  refine ⟨⟨hfrT'.1, wscoped_abs1_u 0 hwB'⟩, ⟨hfrT'.2.1, lbb_abs1_u body' 0 hlbB'⟩, fun l h => ?_⟩
  simp only [List.mem_append] at h ⊢
  rcases h with h1 | h2
  · exact Or.inl (hsT l h1)
  · obtain ⟨hl1, hne⟩ := Expr.fvarLeaves_abstract1_ne body' 0 hwB' l h2
    rcases Expr.fvarLeaves_instantiate1 body 0 (hsB l hl1) with h3 | h4
    · exact Or.inr h3
    · simp only [Expr.fvarLeaves, List.mem_cons] at h4
      rcases h4 with rfl | h5
      · exact absurd rfl hne
      · exact Or.inl (hsT l h5)

/-- Purely syntactic preservation of `NbEFrame` and `NbELeavesSub` along `Rules.Annot`. -/
theorem annot_frame :
    ∀ {d : Nat} {e ea : Expr .anon}, Annot d e ea → NbEFrame d e →
      NbEFrame d ea ∧ NbELeavesSub ea e := by
  intro d e ea h
  induction h with
  | bvar | sort | const | lit => intro hfr; exact ⟨hfr, fun _ h => h⟩
  | fvar _ => intro hfr; exact ⟨hfr, fun _ h => h⟩
  | app _ _ ih1 ih2 =>
    intro hfr
    obtain ⟨hf1, hf2⟩ := nbEFrame_app_iff.mp hfr
    obtain ⟨ha1, hs1⟩ := ih1 hf1
    obtain ⟨ha2, hs2⟩ := ih2 hf2
    refine ⟨nbEFrame_app_iff.mpr ⟨ha1, ha2⟩, fun l hl => ?_⟩
    simp only [Expr.fvarLeaves, List.mem_append] at hl ⊢
    rcases hl with hl | hl
    · exact Or.inl (hs1 l hl)
    · exact Or.inr (hs2 l hl)
  | proj _ ih =>
    intro ⟨hw, hlb, hl⟩
    simp only [Expr.WScoped] at hw
    simp only [Expr.looseBVarsBounded] at hlb
    obtain ⟨⟨hw', hlb', hl'⟩, hs⟩ := ih ⟨hw, hlb, fun l h => hl l (by simpa [Expr.fvarLeaves] using h)⟩
    exact ⟨⟨by simp only [Expr.WScoped]; exact hw', hlb',
            fun l h => hl' l (by simpa [Expr.fvarLeaves] using h)⟩,
           fun l h => by simp only [Expr.fvarLeaves] at h ⊢; exact hs l h⟩
  | forallE _ _ ih1 ih2 =>
    intro ⟨hw, hlb, hl⟩
    simp only [Expr.WScoped] at hw
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    obtain ⟨hw', hlb', hsub⟩ := annot_frame_binder
      ⟨hw.1, hlb.1, fun l h => hl l (by simp [Expr.fvarLeaves, h])⟩ hw.2 hlb.2
      (fun l h => hl l (by simp [Expr.fvarLeaves, h])) ih1 ih2
    exact ⟨⟨by simp only [Expr.WScoped]; exact hw',
            by simp only [Expr.looseBVarsBounded, Bool.and_eq_true]; exact hlb',
            fun l h => hl l (by simpa [Expr.fvarLeaves] using hsub l (by simpa [Expr.fvarLeaves] using h))⟩,
           fun l h => by simpa [Expr.fvarLeaves] using hsub l (by simpa [Expr.fvarLeaves] using h)⟩
  | lam _ _ ih1 ih2 =>
    intro ⟨hw, hlb, hl⟩
    simp only [Expr.WScoped] at hw
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    obtain ⟨hw', hlb', hsub⟩ := annot_frame_binder
      ⟨hw.1, hlb.1, fun l h => hl l (by simp [Expr.fvarLeaves, h])⟩ hw.2 hlb.2
      (fun l h => hl l (by simp [Expr.fvarLeaves, h])) ih1 ih2
    exact ⟨⟨by simp only [Expr.WScoped]; exact hw',
            by simp only [Expr.looseBVarsBounded, Bool.and_eq_true]; exact hlb',
            fun l h => hl l (by simpa [Expr.fvarLeaves] using hsub l (by simpa [Expr.fvarLeaves] using h))⟩,
           fun l h => by simpa [Expr.fvarLeaves] using hsub l (by simpa [Expr.fvarLeaves] using h)⟩
  | letE _ ih =>
    intro ⟨hw, hlb, hl⟩
    simp only [Expr.WScoped] at hw
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have hbo : NbEFrame _ (Expr.instantiate1 _ _ 0) :=
      ⟨Expr.WScoped.instantiate1_gen hw.2.1 0 hw.2.2, lbb_inst1_u hlb.1.2 hlb.2, fun l h => by
        rcases Expr.fvarLeaves_instantiate1 _ 0 h with h1 | h2
        · exact hl l (by simp [Expr.fvarLeaves, h1])
        · exact hl l (by simp [Expr.fvarLeaves, h2])⟩
    obtain ⟨hfr', hs⟩ := ih hbo
    exact ⟨hfr', fun l h => by
      rcases Expr.fvarLeaves_instantiate1 _ 0 (hs l h) with h1 | h2
      · simp [Expr.fvarLeaves, h1]
      · simp [Expr.fvarLeaves, h2]⟩
  | letE' _ _ ih1 ih2 =>
    intro ⟨hw, hlb, hl⟩
    simp only [Expr.WScoped] at hw
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have hfrV : NbEFrame _ _ := ⟨hw.2.1, hlb.1.2, fun l h => hl l (by simp [Expr.fvarLeaves, h])⟩
    obtain ⟨hfrV', hsV⟩ := ih1 hfrV
    have hbo : NbEFrame _ (Expr.instantiate1 _ _ 0) :=
      ⟨Expr.WScoped.instantiate1_gen hfrV'.1 0 hw.2.2, lbb_inst1_u hfrV'.2.1 hlb.2, fun l h => by
        rcases Expr.fvarLeaves_instantiate1 _ 0 h with h1 | h2
        · exact hl l (by simp [Expr.fvarLeaves, h1])
        · exact hfrV'.2.2 l h2⟩
    obtain ⟨hfr', hsB⟩ := ih2 hbo
    exact ⟨hfr', fun l h => by
      rcases Expr.fvarLeaves_instantiate1 _ 0 (hsB l h) with h1 | h2
      · simp [Expr.fvarLeaves, h1]
      · simp [Expr.fvarLeaves, hsV l h2]⟩

theorem annot_mkAppN {d : Nat} :
    ∀ {args argsA : List (Expr .anon)}, ListRel (Annot d) args argsA →
      ∀ {fn fnA : Expr .anon}, Annot d fn fnA →
      Annot d (Expr.mkAppN fn args) (Expr.mkAppN fnA argsA)
  | [], [], .nil, _, _, hfn => hfn
  | _ :: _, _ :: _, .cons ha hrest, _, _, hfn => annot_mkAppN hrest (.app hfn ha)

theorem abstract1_instantiate1_of_leavesSub {d : Nat} {body ty' e' : Expr .anon}
    (hwB : body.WScoped d) (hwT : ty'.WScoped d) (hlb : e'.looseBVarsBounded 0 = true)
    (hsub : NbELeavesSub e' (body.instantiate1 (.fvar d ty') 0)) :
    (e'.abstract1 d 0).instantiate1 (.fvar d ty') 0 = e' := by
  have hleaf : Expr.LeafCond d ty' e' := fun l hmem hd => by
    rcases Expr.fvarLeaves_instantiate1 body 0 (hsub l hmem) with h1 | h2
    · exact absurd hd (Nat.ne_of_lt (leaves_lt_of_wscoped_u hwB l h1))
    · simp only [Expr.fvarLeaves, List.mem_cons] at h2
      rcases h2 with rfl | h3
      · rfl
      · exact absurd hd (Nat.ne_of_lt (leaves_lt_of_wscoped_u hwT l h3))
  exact Ix.Kernel.abstract1_instantiate1 e' 0 (Expr.fvarConsistent_of_leafCond e' hleaf) hlb

theorem abstract1_lamPw (d k : Nat) :
    ∀ (e : Expr .anon), (e.abstract1 d k).lamPw = e.lamPw
  | .bvar _ | .sort _ | .const _ _ | .lit _ | .app _ _ | .lam _ _ _
  | .forallE _ _ _ | .letE _ _ _ _ | .proj _ _ _ => rfl
  | .fvar idx _ => by unfold Expr.abstract1; split <;> rfl

theorem bvarBound_le_iff_lbb :
    ∀ {e : Expr .anon} {k : Nat}, e.bvarBound ≤ k ↔ e.looseBVarsBounded k = true := by
  intro e; induction e with
  | bvar i => intro k; simp [Expr.bvarBound, Expr.looseBVarsBounded]; omega
  | fvar _ _ | sort _ | const _ _ | lit _ => intro k; simp [Expr.bvarBound, Expr.looseBVarsBounded]
  | app _ _ ih1 ih2 =>
    intro k; simp only [Expr.bvarBound, Expr.looseBVarsBounded, Nat.max_le, Bool.and_eq_true, ih1, ih2]
  | lam _ b _ ih1 ih2 | forallE _ b _ ih1 ih2 =>
    intro k; simp only [Expr.bvarBound, Expr.looseBVarsBounded, Nat.max_le, Bool.and_eq_true, ih1]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, ih2.mp (by omega)⟩
    · rintro ⟨h1, h2⟩; have := ih2.mpr h2; exact ⟨h1, by omega⟩
  | letE _ _ b _ ih1 ih2 ih3 =>
    intro k; simp only [Expr.bvarBound, Expr.looseBVarsBounded, Nat.max_le, Bool.and_eq_true, ih1, ih2]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, ih3.mp (by omega)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; have := ih3.mpr h3; exact ⟨⟨h1, h2⟩, by omega⟩
  | proj _ _ _ ih => intro k; exact ih

theorem bvarBound_eq_zero_iff_lbb0 {e : Expr .anon} :
    e.bvarBound = 0 ↔ e.looseBVarsBounded 0 = true :=
  ⟨fun h => bvarBound_le_iff_lbb.mp (Nat.le_of_eq h),
   fun h => Nat.eq_zero_of_le_zero (bvarBound_le_iff_lbb.mpr h)⟩

theorem expandLets_bvarBound_eq {env : Env .anon} {lps : List LevelParam}
    {lts : NbELetStore} (hli : NbELetInv env lps lts) :
    ∀ {e : Expr .anon}, e.letsBelow lts.count.toNat → (expandLets lts e).bvarBound = e.bvarBound := by
  intro e; induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
  | fvar idx ty _ =>
    intro hbel
    cases hgv : lts.getVal? idx with
    | none => rw [expandLets_fvar_of_getVal_none lts hgv]; rfl
    | some v =>
      rw [expandLets_fvar_of_getVal_some hli.wf hgv]
      obtain ⟨hge, hkc, hvEq⟩ := (NbELetStore.getVal?_eq_some_iff hli.wf).mp hgv
      rw [← hvEq]; exact (hli.sem _ hkc).1
  | app _ _ ih1 ih2 =>
    intro ⟨h1, h2⟩; rw [expandLets_app, Expr.bvarBound, Expr.bvarBound, ih1 h1, ih2 h2]
  | lam _ _ _ ih1 ih2 =>
    intro ⟨h1, h2⟩; rw [expandLets_lam, Expr.bvarBound, Expr.bvarBound, ih1 h1, ih2 h2]
  | forallE _ _ _ ih1 ih2 =>
    intro ⟨h1, h2⟩; rw [expandLets_forallE, Expr.bvarBound, Expr.bvarBound, ih1 h1, ih2 h2]
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro ⟨h1, h2, h3⟩; rw [expandLets_letE, Expr.bvarBound, Expr.bvarBound, ih1 h1, ih2 h2, ih3 h3]
  | proj _ _ _ ih =>
    intro h1; rw [expandLets_proj, Expr.bvarBound, Expr.bvarBound, ih h1]

/-! ### `allLevelParamsDefined` Preservation Helpers -/

theorem allLevelParamsDefined_instantiate1_gen {lps : List LevelParam} {v : Expr .anon}
    (hv : v.allLevelParamsDefined lps = true) :
    ∀ {e : Expr .anon} (k : Nat), e.allLevelParamsDefined lps = true →
      (e.instantiate1 v k).allLevelParamsDefined lps = true := by
  intro e; induction e with
  | bvar i =>
    intro k _; unfold Expr.instantiate1; split
    · exact hv
    · split <;> rfl
  | sort _ | const _ _ | lit _ | fvar _ _ => intro _ h; exact h
  | app _ _ ih1 ih2 =>
    intro k h; simp only [Expr.instantiate1, Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k h.1, ih2 k h.2⟩
  | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    intro k h; simp only [Expr.instantiate1, Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨⟨ih1 k h.1.1, ih2 (k + 1) h.1.2⟩, h.2⟩
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro k h; simp only [Expr.instantiate1, Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨⟨ih1 k h.1.1, ih2 k h.1.2⟩, ih3 (k + 1) h.2⟩
  | proj _ _ _ ih => intro k h; exact ih k h

theorem allLevelParamsDefined_instantiateList {lps : List LevelParam} :
    ∀ {vs : List (Expr .anon)} {e : Expr .anon} (k : Nat),
      e.allLevelParamsDefined lps = true → (∀ v ∈ vs, v.allLevelParamsDefined lps = true) →
      (e.instantiateList vs k).allLevelParamsDefined lps = true
  | [], e, k, he, _ => by rw [Expr.instantiateList_nil]; exact he
  | v :: vs, e, k, he, hvs => by
    rw [Expr.instantiateList_cons]
    exact allLevelParamsDefined_instantiate1_gen (hvs v (List.mem_cons_self ..)) k
      (allLevelParamsDefined_instantiateList (k + 1) he (fun x hx => hvs x (List.mem_cons_of_mem _ hx)))

theorem allLevelParamsDefined_abstract1 {lps : List LevelParam} {d : Nat} :
    ∀ {e : Expr .anon} (k : Nat), e.allLevelParamsDefined lps = true →
      (e.abstract1 d k).allLevelParamsDefined lps = true := by
  intro e; induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ h; exact h
  | fvar idx _ =>
    intro k h; unfold Expr.abstract1; split
    · rfl
    · exact h
  | app _ _ ih1 ih2 =>
    intro k h; simp only [Expr.abstract1, Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k h.1, ih2 k h.2⟩
  | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    intro k h; simp only [Expr.abstract1, Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨⟨ih1 k h.1.1, ih2 (k + 1) h.1.2⟩, h.2⟩
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro k h; simp only [Expr.abstract1, Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨⟨ih1 k h.1.1, ih2 k h.1.2⟩, ih3 (k + 1) h.2⟩
  | proj _ _ _ ih => intro k h; exact ih k h

theorem allLevelParamsDefined_mkAppN {lps : List LevelParam} {fn : Expr .anon} {args : List (Expr .anon)}
    (hfn : fn.allLevelParamsDefined lps = true) (hargs : ∀ a ∈ args, a.allLevelParamsDefined lps = true) :
    (Expr.mkAppN fn args).allLevelParamsDefined lps = true := by
  induction args generalizing fn with
  | nil => exact hfn
  | cons a rest ih =>
    exact ih (by simp only [Expr.allLevelParamsDefined, Bool.and_eq_true]; exact ⟨hfn, hargs a (List.mem_cons_self ..)⟩)
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx))

theorem hCollectAppSpineAcc_unannInOk {env : Env .anon} {lps : List LevelParam} {lts : NbELetStore} :
    ∀ {e : HExpr .anon} {acc : List (HExpr .anon)},
      NbEUnannInOk env lps lts e → (∀ a ∈ acc, NbEUnannInOk env lps lts a) →
      NbEUnannInOk env lps lts (hCollectAppSpineAcc e acc).fn ∧
      ∀ a ∈ (hCollectAppSpineAcc e acc).args, NbEUnannInOk env lps lts a
  | .app _ _ f a, acc, ⟨hw, hb, hfvr, hlp⟩, hacc => by
    unfold hCollectAppSpineAcc
    obtain ⟨hfW, haW⟩ := hw.inv_app
    simp only [HExpr.toExpr, Expr.letsBelow] at hb
    rw [HExpr.toExpr, expandLets_app, Expr.allLevelParamsDefined, Bool.and_eq_true] at hlp
    have hfvrF : NbEFVarTypesRes env (expandLets lts f.toExpr) :=
      fun l hl => hfvr l (by rw [HExpr.toExpr, expandLets_app]; simp [Expr.fvarLeaves, hl])
    have hfvrA : NbEFVarTypesRes env (expandLets lts a.toExpr) :=
      fun l hl => hfvr l (by rw [HExpr.toExpr, expandLets_app]; simp [Expr.fvarLeaves, hl])
    exact hCollectAppSpineAcc_unannInOk ⟨hfW, hb.1, hfvrF, hlp.1⟩ (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hm
      · exact ⟨haW, hb.2, hfvrA, hlp.2⟩
      · exact hacc x hm)
  | .bvar _ _ _, _, he, hacc | .fvar _ _ _ _, _, he, hacc | .sort _ _ _, _, he, hacc
  | .const _ _ _ _, _, he, hacc | .lam _ _ _ _ _, _, he, hacc | .forallE _ _ _ _ _, _, he, hacc
  | .letE _ _ _ _ _ _, _, he, hacc | .lit _ _ _, _, he, hacc | .proj _ _ _ _ _, _, he, hacc =>
    ⟨he, hacc⟩

/-! ### `hHasBVarAt` Soundness (Non-Dependent Application Spine Placeholder `Sort 0`) -/

/-- Structural absence of free `bvar k` in `e`. -/
def ExprNoBVarAt : Nat → Expr .anon → Prop
  | k, .bvar i => i ≠ k
  | _, .fvar _ _ | _, .sort _ | _, .const _ _ | _, .lit _ => True
  | k, .app f a => ExprNoBVarAt k f ∧ ExprNoBVarAt k a
  | k, .lam t b _ | k, .forallE t b _ => ExprNoBVarAt k t ∧ ExprNoBVarAt (k + 1) b
  | k, .letE t v b _ => ExprNoBVarAt k t ∧ ExprNoBVarAt k v ∧ ExprNoBVarAt (k + 1) b
  | k, .proj _ _ s => ExprNoBVarAt k s

theorem exprNoBVarAt_of_bvarBound_le :
    ∀ {e : Expr .anon} {k : Nat}, e.bvarBound ≤ k → ExprNoBVarAt k e := by
  intro e; induction e with
  | bvar i => intro k h; simp only [Expr.bvarBound] at h; show i ≠ k; omega
  | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _; trivial
  | app _ _ ih1 ih2 =>
    intro k h; simp only [Expr.bvarBound, Nat.max_le] at h; exact ⟨ih1 h.1, ih2 h.2⟩
  | lam _ b _ ih1 ih2 | forallE _ b _ ih1 ih2 =>
    intro k h; simp only [Expr.bvarBound, Nat.max_le] at h; exact ⟨ih1 h.1, ih2 (by omega)⟩
  | letE _ _ b _ ih1 ih2 ih3 =>
    intro k h; simp only [Expr.bvarBound, Nat.max_le] at h; exact ⟨ih1 h.1.1, ih2 h.1.2, ih3 (by omega)⟩
  | proj _ _ _ ih => intro k h; exact ih h

theorem hHasBVarAtGo_false :
    ∀ {fuel k : Nat} {e : HExpr .anon}, e.Wf → hHasBVarAtGo fuel k e = false → ExprNoBVarAt k e.toExpr
  | 0, _, _, _, h => nomatch h
  | fuel + 1, k, e, he, h => by
    unfold hHasBVarAtGo at h
    by_cases hle : Nat.ble (HExpr.bvarBound e) k = true
    · exact exprNoBVarAt_of_bvarBound_le (he.bvarBound_eq ▸ Nat.le_of_ble_eq_true hle)
    · rw [ite_eq_right hle] at h
      cases e with
      | bvar _ _ i =>
        dsimp only at h
        show i ≠ k
        intro heq; subst heq; rw [Nat.beq_refl] at h; exact nomatch h
      | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | lit _ _ _ => trivial
      | app _ _ f a =>
        simp only [Bool.or_eq_false_iff] at h
        exact ⟨hHasBVarAtGo_false he.inv_app.1 h.1, hHasBVarAtGo_false he.inv_app.2 h.2⟩
      | lam _ _ ty b _ =>
        simp only [Bool.or_eq_false_iff] at h
        exact ⟨hHasBVarAtGo_false he.inv_lam.1 h.1, hHasBVarAtGo_false he.inv_lam.2 h.2⟩
      | forallE _ _ ty b _ =>
        simp only [Bool.or_eq_false_iff] at h
        exact ⟨hHasBVarAtGo_false he.inv_forallE.1 h.1, hHasBVarAtGo_false he.inv_forallE.2 h.2⟩
      | letE _ _ ty v b _ =>
        simp only [Bool.or_eq_false_iff] at h
        exact ⟨hHasBVarAtGo_false he.inv_letE.1 h.1.1, hHasBVarAtGo_false he.inv_letE.2.1 h.1.2,
               hHasBVarAtGo_false he.inv_letE.2.2 h.2⟩
      | proj _ _ _ _ sub => exact hHasBVarAtGo_false (e := sub) he.inv_proj h

theorem hHasBVarAt_false {k : Nat} {e : HExpr .anon} (he : e.Wf) (h : hHasBVarAt k e = false) :
    ExprNoBVarAt k e.toExpr := by
  unfold hHasBVarAt at h
  by_cases hle : Nat.ble (HExpr.bvarBound e) k = true
  · exact exprNoBVarAt_of_bvarBound_le (he.bvarBound_eq ▸ Nat.le_of_ble_eq_true hle)
  · rw [ite_eq_right hle] at h; exact hHasBVarAtGo_false he h

theorem exprNoBVarAt_expandLets {env : Env .anon} {lps : List LevelParam} {lts : NbELetStore}
    (hli : NbELetInv env lps lts) :
    ∀ {e : Expr .anon} {k : Nat}, e.letsBelow lts.count.toNat → ExprNoBVarAt k e →
      ExprNoBVarAt k (expandLets lts e) := by
  intro e; induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _ h; exact h
  | fvar idx ty _ =>
    intro k _ _
    cases hgv : lts.getVal? idx with
    | none => rw [expandLets_fvar_of_getVal_none lts hgv]; trivial
    | some v =>
      rw [expandLets_fvar_of_getVal_some hli.wf hgv]
      obtain ⟨_, hkc, hvEq⟩ := (NbELetStore.getVal?_eq_some_iff hli.wf).mp hgv
      exact exprNoBVarAt_of_bvarBound_le (by rw [← hvEq, (hli.sem _ hkc).1]; exact Nat.zero_le k)
  | app _ _ ih1 ih2 =>
    intro k ⟨h1, h2⟩ ⟨n1, n2⟩; rw [expandLets_app]; exact ⟨ih1 h1 n1, ih2 h2 n2⟩
  | lam _ _ _ ih1 ih2 =>
    intro k ⟨h1, h2⟩ ⟨n1, n2⟩; rw [expandLets_lam]; exact ⟨ih1 h1 n1, ih2 h2 n2⟩
  | forallE _ _ _ ih1 ih2 =>
    intro k ⟨h1, h2⟩ ⟨n1, n2⟩; rw [expandLets_forallE]; exact ⟨ih1 h1 n1, ih2 h2 n2⟩
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro k ⟨h1, h2, h3⟩ ⟨n1, n2, n3⟩; rw [expandLets_letE]; exact ⟨ih1 h1 n1, ih2 h2 n2, ih3 h3 n3⟩
  | proj _ _ _ ih => intro k h1 n1; rw [expandLets_proj]; exact ih h1 n1

theorem instantiate1_eq_of_exprNoBVarAt {x y : Expr .anon} :
    ∀ {e : Expr .anon} {k : Nat}, ExprNoBVarAt k e → e.instantiate1 x k = e.instantiate1 y k := by
  intro e; induction e with
  | bvar i =>
    intro k hne; unfold Expr.instantiate1
    by_cases h1 : i = k
    · exact absurd h1 hne
    · simp only [h1, ↓reduceIte]
  | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _; rfl
  | app _ _ ih1 ih2 => intro k ⟨h1, h2⟩; simp only [Expr.instantiate1, ih1 h1, ih2 h2]
  | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    intro k ⟨h1, h2⟩; simp only [Expr.instantiate1, ih1 h1, ih2 h2]
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro k ⟨h1, h2, h3⟩; simp only [Expr.instantiate1, ih1 h1, ih2 h2, ih3 h3]
  | proj _ _ _ ih => intro k h1; simp only [Expr.instantiate1, ih h1]

theorem exprNoBVarAt_instantiate1_gt {v : Expr .anon} (hv : v.bvarBound = 0) :
    ∀ {e : Expr .anon} {k j : Nat}, k < j → ExprNoBVarAt k e → ExprNoBVarAt k (e.instantiate1 v j) := by
  intro e; induction e with
  | bvar i =>
    intro k j hlt hne; unfold Expr.instantiate1
    by_cases h1 : i = j
    · simp only [h1, ↓reduceIte]; exact exprNoBVarAt_of_bvarBound_le (by rw [hv]; exact Nat.zero_le k)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i > j
      · simp only [h2, ↓reduceIte]; show i - 1 ≠ k; omega
      · simp only [h2, ↓reduceIte]; exact hne
  | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _ _ _; trivial
  | app _ _ ih1 ih2 => intro k j hlt ⟨h1, h2⟩; exact ⟨ih1 hlt h1, ih2 hlt h2⟩
  | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    intro k j hlt ⟨h1, h2⟩; exact ⟨ih1 hlt h1, ih2 (by omega) h2⟩
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro k j hlt ⟨h1, h2, h3⟩; exact ⟨ih1 hlt h1, ih2 hlt h2, ih3 (by omega) h3⟩
  | proj _ _ _ ih => intro k j hlt h1; exact ih hlt h1

theorem exprNoBVarAt_instantiateList_gt :
    ∀ {vs : List (Expr .anon)} {e : Expr .anon} {k j : Nat},
      (∀ v ∈ vs, v.bvarBound = 0) → k < j → ExprNoBVarAt k e →
      ExprNoBVarAt k (e.instantiateList vs j)
  | [], e, _, _, _, _, he => by rw [Expr.instantiateList_nil]; exact he
  | v :: vs, e, k, j, hvs, hlt, he => by
    rw [Expr.instantiateList_cons]
    exact exprNoBVarAt_instantiate1_gt (hvs v (List.mem_cons_self ..)) hlt
      (exprNoBVarAt_instantiateList_gt (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) (by omega) he)

theorem instantiateList_cons_irrel {x y : Expr .anon} {xs : List (Expr .anon)} {e : Expr .anon}
    (hxs : ∀ s ∈ xs, s.bvarBound = 0) (hno : ExprNoBVarAt 0 e) :
    e.instantiateList (x :: xs) 0 = e.instantiateList (y :: xs) 0 := by
  rw [Expr.instantiateList_cons, Expr.instantiateList_cons]
  exact instantiate1_eq_of_exprNoBVarAt (exprNoBVarAt_instantiateList_gt hxs (Nat.zero_lt_one) hno)

/-! ### `exprHasBLP` & `hasLet` Helpers -/

theorem exprHasBLP_mkAppN_inv {fn : Expr .anon} {args : List (Expr .anon)}
    (h : exprHasBLP (Expr.mkAppN fn args) = false) :
    exprHasBLP fn = false ∧ ∀ a ∈ args, exprHasBLP a = false := by
  induction args generalizing fn with
  | nil => exact ⟨h, fun _ hm => nomatch hm⟩
  | cons a rest ih =>
    obtain ⟨hfa, hrest⟩ := ih h
    simp only [exprHasBLP, Bool.or_eq_false_iff] at hfa
    exact ⟨hfa.1, fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact hfa.2; exact hrest x hm⟩

theorem hasLet_mkAppN_inv {fn : Expr .anon} {args : List (Expr .anon)}
    (h : (exprMetaFO (Expr.mkAppN fn args)).hasLet = false) :
    (exprMetaFO fn).hasLet = false ∧ ∀ a ∈ args, (exprMetaFO a).hasLet = false := by
  induction args generalizing fn with
  | nil => exact ⟨h, fun _ hm => nomatch hm⟩
  | cons a rest ih =>
    obtain ⟨hfa, hrest⟩ := ih h
    unfold exprMetaFO exprMetaMergeBinFO at hfa
    simp only [Bool.or_eq_false_iff] at hfa
    exact ⟨hfa.1, fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact hfa.2; exact hrest x hm⟩

theorem exprHasBLP_inst1_u {v : Expr .anon} (hv : exprHasBLP v = false) :
    ∀ {e : Expr .anon} (k : Nat), exprHasBLP e = false → exprHasBLP (e.instantiate1 v k) = false
  | .bvar _, _, _ => by unfold Expr.instantiate1; split; exact hv; split <;> rfl
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, k, h => by
    simp only [exprHasBLP, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1, exprHasBLP, exprHasBLP_inst1_u hv k h.1, exprHasBLP_inst1_u hv k h.2, Bool.or_self]
  | .lam _ _ _, _, h | .forallE _ _ _, _, h | .letE _ _ _ _, _, h | .proj _ _ _, _, h => nomatch h

theorem hasLet_inst1_u {v : Expr .anon} (hv : (exprMetaFO v).hasLet = false) :
    ∀ {e : Expr .anon} (k : Nat), (exprMetaFO e).hasLet = false → (exprMetaFO (e.instantiate1 v k)).hasLet = false
  | .bvar _, _, _ => by unfold Expr.instantiate1; split; exact hv; split <;> rfl
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, k, h => by
    unfold exprMetaFO exprMetaMergeBinFO at h
    simp only [Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1]
    unfold exprMetaFO exprMetaMergeBinFO
    simp only [Bool.or_eq_false_iff]
    exact ⟨hasLet_inst1_u hv k h.1, hasLet_inst1_u hv k h.2⟩
  | .lam t b _, k, h | .forallE t b _, k, h => by
    unfold exprMetaFO exprMetaMergeBinFO at h
    simp only [Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1]
    unfold exprMetaFO exprMetaMergeBinFO
    simp only [Bool.or_eq_false_iff]
    exact ⟨hasLet_inst1_u hv k h.1, hasLet_inst1_u hv (k + 1) h.2⟩
  | .letE _ _ _ _, _, h => by simp [exprMetaFO] at h
  | .proj _ _ s, k, h => by
    simp only [Expr.instantiate1]
    exact hasLet_inst1_u hv k h

theorem exprHasBLP_instList_u :
    ∀ {vs : List (Expr .anon)} {e : Expr .anon} (k : Nat),
      (∀ v ∈ vs, exprHasBLP v = false) → exprHasBLP e = false →
      exprHasBLP (e.instantiateList vs k) = false
  | [], e, k, _, he => by rw [Expr.instantiateList_nil]; exact he
  | v :: vs, e, k, hvs, he => by
    rw [Expr.instantiateList_cons]
    exact exprHasBLP_inst1_u (hvs v (List.mem_cons_self ..)) k
      (exprHasBLP_instList_u (k + 1) (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) he)

theorem hasLet_instList_u :
    ∀ {vs : List (Expr .anon)} {e : Expr .anon} (k : Nat),
      (∀ v ∈ vs, (exprMetaFO v).hasLet = false) → (exprMetaFO e).hasLet = false →
      (exprMetaFO (e.instantiateList vs k)).hasLet = false
  | [], e, k, _, he => by rw [Expr.instantiateList_nil]; exact he
  | v :: vs, e, k, hvs, he => by
    rw [Expr.instantiateList_cons]
    exact hasLet_inst1_u (hvs v (List.mem_cons_self ..)) k
      (hasLet_instList_u (k + 1) (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) he)

theorem isFvarChain_no_blp_let {d : Nat} :
    ∀ {xs : List (Expr .anon)}, IsFvarChain d xs →
      ∀ x ∈ xs, exprHasBLP x = false ∧ (exprMetaFO x).hasLet = false
  | [], _, _, hm => nomatch hm
  | _ :: rest, ⟨⟨_, rfl⟩, hrest⟩, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact ⟨rfl, rfl⟩
    · exact isFvarChain_no_blp_let hrest y hmem

theorem isFvarChain_expandLets_of_fvs {d : Nat} {lts : NbELetStore} (hd : d ≤ nbeLetFVarBase) :
    ∀ {fvs : List (HExpr .anon)},
      d + fvs.length ≤ nbeLetFVarBase →
      IsFvarChain d (fvs.map HExpr.toExpr) →
      IsFvarChain d (fvs.map (fun s => expandLets lts s.toExpr))
  | [], _, _ => trivial
  | s :: rest, hlt, ⟨⟨ty, hto⟩, hrest⟩ => by
    have hidx : d + rest.length < nbeLetFVarBase := by simp at hlt; omega
    have hnone : lts.getVal? (d + rest.length) = none := by
      unfold NbELetStore.getVal?
      rw [ite_eq_left (show Nat.blt (d + rest.length) nbeLetFVarBase = true from Nat.ble_eq_true_of_le hidx)]
    refine ⟨⟨expandLets lts ty, ?_⟩, isFvarChain_expandLets_of_fvs hd (by simp at hlt; omega) hrest⟩
    simp only [List.length_map] at hto ⊢
    rw [hto, expandLets_fvar_of_getVal_none lts hnone]

theorem expandLets_instList_closed_u {env : Env .anon} {lps : List LevelParam}
    {lts : NbELetStore} (hli : NbELetInv env lps lts) {vs : List (HExpr .anon)}
    (hvs : ∀ v ∈ vs, v.toExpr.letsBelow lts.count.toNat ∧ v.toExpr.bvarBound = 0)
    (e : Expr .anon) (k : Nat) :
    expandLets lts (e.instantiateList (vs.map HExpr.toExpr) k) =
      (expandLets lts e).instantiateList (vs.map (fun v => expandLets lts v.toExpr)) k := by
  rw [expandLets_instantiateList hli (fun y hy => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    exact ⟨expandLets_bvarBound_zero hli (hvs v hv).1 (hvs v hv).2, (hvs v hv).2⟩), List.map_map]; rfl

theorem fvarBoundDeep_le_of_fvarBoundLe_u {e : HExpr .anon} {k : Nat}
    (he : e.Wf) (h : HExpr.fvarBoundLe k e = true) : fvarBoundDeep e.toExpr ≤ k := by
  rw [← he.fvarBound_eq]
  unfold HExpr.fvarBoundLe at h; dsimp only at h
  by_cases h0 : Nat.beq e.fvarBound 0 = true
  · have := Nat.eq_of_beq_eq_true h0; omega
  · rw [ite_eq_right h0] at h; exact Nat.le_of_ble_eq_true h

theorem hExprAsForall?_eq_some_u {e : HExpr .anon} {p : HBinderParts .anon}
    (h : hExprAsForall? e = some p) : ∃ hh mm, e = .forallE hh mm p.ty p.body p.bmeta := by
  cases e with
  | forallE hh mm ty body mb =>
    dsimp only [hExprAsForall?] at h; obtain rfl := Option.some.inj h; exact ⟨hh, mm, rfl⟩
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
  | lam _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact nomatch h

theorem hExprAsConst?_eq_some_u {e : HExpr .anon} {hd : HConstHead .anon}
    (h : hExprAsConst? e = some hd) : e.toExpr = .const hd.name hd.levels := by
  cases e with
  | const _ _ n us => dsimp only [hExprAsConst?] at h; obtain rfl := Option.some.inj h; rfl
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact nomatch h

theorem nat_lt_of_blt_u {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

/-! ## Section 3: Master 11-Way Mutual Soundness Specification (`NbEUnannSound`) -/

/-- Master mutual soundness bundle for all 11 Section 2 unannotated functions in `NbE.lean`. -/
structure NbEUnannSound (ctxF taskCtx : FinalHEnv .anon) (envAt : UInt32 → Env .anon)
    (lps : List LevelParam) (tLim fuel : Nat) : Prop where
  checkUnann :
    ∀ trustedPi baseDepth d e expTy st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEUnannInOk (envAt st.taskLimit) lps st.lets e →
      NbEFrame d (expandLets st.lets e.toExpr) →
      NbEExprOk (envAt st.taskLimit) st.lets expTy →
      NbEFrame d (expandLets st.lets expTy.toExpr) →
      (trustedPi = true →
        NbETrustedPi (envAt st.taskLimit) d 0 (expandLets st.lets expTy.toExpr) .never ∧
        (expandLets st.lets expTy.toExpr).allLevelParamsDefined lps = true) →
      (∀ retTy st', nbeCheckUnann fuel taskCtx tLim lps trustedPi baseDepth d e expTy st = .ok retTy st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
        NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
        ∃ ea tyOut, Annot d (expandLets st.lets e.toExpr) ea ∧
          ea.constsResolve (envAt st.taskLimit) = true ∧
          ea.allLevelParamsDefined lps = true ∧
          Infer (envAt st.taskLimit) .full d ea tyOut ∧
          DefEq (envAt st.taskLimit) d tyOut (expandLets st.lets expTy.toExpr) ∧
          NbECheckRetRel (expandLets st'.lets retTy.toExpr) tyOut) ∧
      (∀ st', nbeCheckUnann fuel taskCtx tLim lps trustedPi baseDepth d e expTy st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st')
  checkUnannLamTele :
    ∀ trustedPi baseDepth startDepth k lamE piE fvsRev lastPw st, startDepth + k ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      lamE.Wf → lamE.toExpr.letsBelow st.lets.count.toNat →
      piE.Wf → piE.toExpr.letsBelow st.lets.count.toNat →
      (∀ s ∈ fvsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
        NbEFrame (startDepth + k) (expandLets st.lets s.toExpr) ∧ s.toExpr.bvarBound = 0) →
      (k = 0 → (∃ h m t b bm, lamE = .lam h m t b bm) ∧ (∃ h m t b bm, piE = .forallE h m t b bm)) →
      let fvsExp := fvsRev.map (fun s => expandLets st.lets s.toExpr)
      let lamOpenE := (expandLets st.lets lamE.toExpr).instantiateList fvsExp 0
      let piOpenE  := (expandLets st.lets piE.toExpr).instantiateList fvsExp 0
      NbEFrame (startDepth + k) lamOpenE →
      NbEFVarTypesRes (envAt st.taskLimit) lamOpenE →
      lamOpenE.allLevelParamsDefined lps = true →
      NbEFrame (startDepth + k) piOpenE →
      piOpenE.constsResolve (envAt st.taskLimit) = true →
      (trustedPi = true →
        NbETrustedPi (envAt st.taskLimit) (startDepth + k) k piOpenE lastPw ∧
        piOpenE.allLevelParamsDefined lps = true) →
      (∀ retTy st', nbeCheckUnannLamTele fuel taskCtx tLim lps trustedPi baseDepth startDepth k
          lamE piE fvsRev lastPw st = .ok retTy st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        ∃ ea tyOut, Annot (startDepth + k) lamOpenE ea ∧
          ea.constsResolve (envAt st.taskLimit) = true ∧
          ea.allLevelParamsDefined lps = true ∧
          Infer (envAt st.taskLimit) .full (startDepth + k) ea tyOut ∧
          DefEq (envAt st.taskLimit) (startDepth + k) tyOut piOpenE ∧
          (k = 0 → exprForallPw tyOut = exprForallPw piOpenE) ∧
          (k ≠ 0 → NbEPwCert (envAt st.taskLimit) (startDepth + k) tyOut lastPw)) ∧
      (∀ st', nbeCheckUnannLamTele fuel taskCtx tLim lps trustedPi baseDepth startDepth k
          lamE piE fvsRev lastPw st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st')
  checkUnannAppSpine :
    ∀ baseDepth d fnRaw fnEA tySpine cSubsRev args expTy st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets tySpine →
      (∀ s ∈ cSubsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
        NbEFrame d (expandLets st.lets s.toExpr) ∧ s.toExpr.bvarBound = 0) →
      (∀ a ∈ args, NbEUnannInOk (envAt st.taskLimit) lps st.lets a ∧
        NbEFrame d (expandLets st.lets a.toExpr)) →
      NbEExprOk (envAt st.taskLimit) st.lets expTy →
      NbEFrame d (expandLets st.lets expTy.toExpr) →
      NbEFrame d fnRaw →
      Annot d fnRaw fnEA →
      fnEA.constsResolve (envAt st.taskLimit) = true →
      fnEA.allLevelParamsDefined lps = true →
      (∃ fnTy, Infer (envAt st.taskLimit) .full d fnEA fnTy ∧
        Red (envAt st.taskLimit) d fnTy
          ((expandLets st.lets tySpine.toExpr).instantiateList
            (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0) ∧
        (args = [] → fnTy = (expandLets st.lets tySpine.toExpr).instantiateList
          (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0)) →
      (∀ retTy st', nbeCheckUnannAppSpine fuel taskCtx tLim lps baseDepth d tySpine cSubsRev args expTy st = .ok retTy st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
        NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
        ∃ argsEA,
          ListRel (fun a ea =>
            Annot d (expandLets st.lets a.toExpr) ea ∧
            ea.constsResolve (envAt st.taskLimit) = true ∧
            ea.allLevelParamsDefined lps = true ∧
            (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
              ea = expandLets st.lets a.toExpr)) args argsEA ∧
          Infer (envAt st.taskLimit) .full d (Expr.mkAppN fnEA argsEA) (expandLets st'.lets retTy.toExpr) ∧
          DefEq (envAt st.taskLimit) d (expandLets st'.lets retTy.toExpr) (expandLets st.lets expTy.toExpr)) ∧
      (∀ st', nbeCheckUnannAppSpine fuel taskCtx tLim lps baseDepth d tySpine cSubsRev args expTy st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st')
  inferUnann :
    ∀ baseDepth d e st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEUnannInOk (envAt st.taskLimit) lps st.lets e →
      NbEFrame d (expandLets st.lets e.toExpr) →
      (∀ ty st', nbeInferUnann fuel taskCtx tLim lps baseDepth d e st = .ok ty st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st'.lets ty ∧
        NbEFrame d (expandLets st'.lets ty.toExpr) ∧
        ∃ ea, Annot d (expandLets st.lets e.toExpr) ea ∧
          ea.constsResolve (envAt st.taskLimit) = true ∧
          ea.allLevelParamsDefined lps = true ∧
          Infer (envAt st.taskLimit) .full d ea (expandLets st'.lets ty.toExpr) ∧
          (exprHasBLP e.toExpr = false ∧ (exprMetaFO e.toExpr).hasLet = false →
            ea = expandLets st.lets e.toExpr)) ∧
      (∀ st', nbeInferUnann fuel taskCtx tLim lps baseDepth d e st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st')
  inferUnannStep :
    ∀ baseDepth d e st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEUnannInOk (envAt st.taskLimit) lps st.lets e →
      NbEFrame d (expandLets st.lets e.toExpr) →
      (∀ ty st', nbeInferUnannStep fuel taskCtx tLim lps baseDepth d e st = .ok ty st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st'.lets ty ∧
        NbEFrame d (expandLets st'.lets ty.toExpr) ∧
        ∃ ea, Annot d (expandLets st.lets e.toExpr) ea ∧
          ea.constsResolve (envAt st.taskLimit) = true ∧
          ea.allLevelParamsDefined lps = true ∧
          Infer (envAt st.taskLimit) .full d ea (expandLets st'.lets ty.toExpr) ∧
          (exprHasBLP e.toExpr = false ∧ (exprMetaFO e.toExpr).hasLet = false →
            ea = expandLets st.lets e.toExpr)) ∧
      (∀ st', nbeInferUnannStep fuel taskCtx tLim lps baseDepth d e st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st')
  inferUnannForallTele :
    ∀ baseDepth d e fvsRev st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      e.Wf → e.toExpr.letsBelow st.lets.count.toNat →
      (∀ s ∈ fvsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
        NbEFrame d (expandLets st.lets s.toExpr) ∧ s.toExpr.bvarBound = 0) →
      let eOpen := (expandLets st.lets e.toExpr).instantiateList
        (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0
      NbEFrame d eOpen →
      NbEFVarTypesRes (envAt st.taskLimit) eOpen →
      eOpen.allLevelParamsDefined lps = true →
      (∀ u pv st', nbeInferUnannForallTele fuel taskCtx tLim lps baseDepth d e fvsRev st = .ok u pv st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        Level.zeronessOf u = pv ∧ pv.paramsDefined lps = true ∧
        ∃ ea s, Annot d eOpen ea ∧
          ea.constsResolve (envAt st.taskLimit) = true ∧
          ea.allLevelParamsDefined lps = true ∧
          Infer (envAt st.taskLimit) .full d ea s ∧ Red (envAt st.taskLimit) d s (.sort u)) ∧
      (∀ st', nbeInferUnannForallTele fuel taskCtx tLim lps baseDepth d e fvsRev st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st')
  inferUnannLamTele :
    ∀ baseDepth startDepth k e fvsRev st, startDepth + k ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      e.Wf → e.toExpr.letsBelow st.lets.count.toNat →
      IsFvarChain startDepth (fvsRev.map (fun s => expandLets st.lets s.toExpr)) →
      fvsRev.length = k →
      (∀ s ∈ fvsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
        NbEFrame (startDepth + k) (expandLets st.lets s.toExpr) ∧ s.toExpr.bvarBound = 0) →
      let eOpen := (expandLets st.lets e.toExpr).instantiateList
        (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0
      NbEFrame (startDepth + k) eOpen →
      NbEFVarTypesRes (envAt st.taskLimit) eOpen →
      eOpen.allLevelParamsDefined lps = true →
      (∀ res pw st', nbeInferUnannLamTele fuel taskCtx tLim lps baseDepth startDepth k e fvsRev st = .ok res pw st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st'.lets res ∧
        (expandLets st'.lets res.toExpr).wscopedB startDepth = true ∧
        pw.paramsDefined lps = true ∧
        ∃ ea tyOut, Annot (startDepth + k) eOpen ea ∧
          ea.constsResolve (envAt st.taskLimit) = true ∧
          ea.allLevelParamsDefined lps = true ∧
          ea.lamPw = some pw ∧
          Infer (envAt st.taskLimit) .full (startDepth + k) ea tyOut ∧
          expandLets st'.lets res.toExpr = tyOut.abstractRange startDepth k 0) ∧
      (∀ st', nbeInferUnannLamTele fuel taskCtx tLim lps baseDepth startDepth k e fvsRev st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st')
  inferUnannAppSpine :
    ∀ baseDepth d fnRaw fnEA tySpine cSubsRev args st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets tySpine →
      (∀ s ∈ cSubsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
        NbEFrame d (expandLets st.lets s.toExpr) ∧ s.toExpr.bvarBound = 0) →
      (∀ a ∈ args, NbEUnannInOk (envAt st.taskLimit) lps st.lets a ∧
        NbEFrame d (expandLets st.lets a.toExpr)) →
      NbEFrame d fnRaw →
      Annot d fnRaw fnEA →
      fnEA.constsResolve (envAt st.taskLimit) = true →
      fnEA.allLevelParamsDefined lps = true →
      (∃ fnTy, Infer (envAt st.taskLimit) .full d fnEA fnTy ∧
        Red (envAt st.taskLimit) d fnTy
          ((expandLets st.lets tySpine.toExpr).instantiateList
            (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0) ∧
        (args = [] → fnTy = (expandLets st.lets tySpine.toExpr).instantiateList
          (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0)) →
      (∀ retTy st', nbeInferUnannAppSpine fuel taskCtx tLim lps baseDepth d tySpine cSubsRev args st = .ok retTy st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st'.lets retTy ∧
        NbEFrame d (expandLets st'.lets retTy.toExpr) ∧
        ∃ argsEA,
          ListRel (fun a ea =>
            Annot d (expandLets st.lets a.toExpr) ea ∧
            ea.constsResolve (envAt st.taskLimit) = true ∧
            ea.allLevelParamsDefined lps = true ∧
            (exprHasBLP a.toExpr = false ∧ (exprMetaFO a.toExpr).hasLet = false →
              ea = expandLets st.lets a.toExpr)) args argsEA ∧
          Infer (envAt st.taskLimit) .full d (Expr.mkAppN fnEA argsEA) (expandLets st'.lets retTy.toExpr)) ∧
      (∀ st', nbeInferUnannAppSpine fuel taskCtx tLim lps baseDepth d tySpine cSubsRev args st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st')
  annotInferUnann :
    ∀ baseDepth d e st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEUnannInOk (envAt st.taskLimit) lps st.lets e →
      NbEFrame d (expandLets st.lets e.toExpr) →
      (∀ ea ty st', nbeAnnotInferUnann fuel taskCtx tLim lps baseDepth d e st = .ok ea ty st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st'.lets ea ∧
        NbEExprOk (envAt st.taskLimit) st'.lets ty ∧
        NbEFrame d (expandLets st'.lets ea.toExpr) ∧
        NbEFrame d (expandLets st'.lets ty.toExpr) ∧
        Annot d (expandLets st.lets e.toExpr) (expandLets st'.lets ea.toExpr) ∧
        (expandLets st'.lets ea.toExpr).allLevelParamsDefined lps = true ∧
        Infer (envAt st.taskLimit) .full d (expandLets st'.lets ea.toExpr) (expandLets st'.lets ty.toExpr) ∧
        (exprHasBLP e.toExpr = false ∧ (exprMetaFO e.toExpr).hasLet = false →
          expandLets st'.lets ea.toExpr = expandLets st.lets e.toExpr)) ∧
      (∀ st', nbeAnnotInferUnann fuel taskCtx tLim lps baseDepth d e st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st')
  annotInferUnannStep :
    ∀ baseDepth d e st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEUnannInOk (envAt st.taskLimit) lps st.lets e →
      NbEFrame d (expandLets st.lets e.toExpr) →
      (∀ ea ty st', nbeAnnotInferUnannStep fuel taskCtx tLim lps baseDepth d e st = .ok ea ty st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st'.lets ea ∧
        NbEExprOk (envAt st.taskLimit) st'.lets ty ∧
        NbEFrame d (expandLets st'.lets ea.toExpr) ∧
        NbEFrame d (expandLets st'.lets ty.toExpr) ∧
        Annot d (expandLets st.lets e.toExpr) (expandLets st'.lets ea.toExpr) ∧
        (expandLets st'.lets ea.toExpr).allLevelParamsDefined lps = true ∧
        Infer (envAt st.taskLimit) .full d (expandLets st'.lets ea.toExpr) (expandLets st'.lets ty.toExpr)) ∧
      (∀ st', nbeAnnotInferUnannStep fuel taskCtx tLim lps baseDepth d e st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st')
  annotInferAppSpine :
    ∀ baseDepth d fnRaw fnAcc tySpine cSubsRev args st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets fnAcc →
      NbEFrame d (expandLets st.lets fnAcc.toExpr) →
      (expandLets st.lets fnAcc.toExpr).allLevelParamsDefined lps = true →
      NbEFrame d fnRaw →
      Annot d fnRaw (expandLets st.lets fnAcc.toExpr) →
      NbEExprOk (envAt st.taskLimit) st.lets tySpine →
      (∀ s ∈ cSubsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
        NbEFrame d (expandLets st.lets s.toExpr) ∧ s.toExpr.bvarBound = 0) →
      (∀ a ∈ args, NbEUnannInOk (envAt st.taskLimit) lps st.lets a ∧
        NbEFrame d (expandLets st.lets a.toExpr)) →
      (∃ fnTy, Infer (envAt st.taskLimit) .full d (expandLets st.lets fnAcc.toExpr) fnTy ∧
        Red (envAt st.taskLimit) d fnTy
          ((expandLets st.lets tySpine.toExpr).instantiateList
            (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0) ∧
        (args = [] → fnTy = (expandLets st.lets tySpine.toExpr).instantiateList
          (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0)) →
      (∀ eOut tyOut st', nbeAnnotInferAppSpine fuel taskCtx tLim lps baseDepth d
          fnAcc tySpine cSubsRev args st = .ok eOut tyOut st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st' ∧
        NbEExprOk (envAt st.taskLimit) st'.lets eOut ∧
        NbEExprOk (envAt st.taskLimit) st'.lets tyOut ∧
        NbEFrame d (expandLets st'.lets eOut.toExpr) ∧
        NbEFrame d (expandLets st'.lets tyOut.toExpr) ∧
        Annot d (Expr.mkAppN fnRaw (args.map (fun a => expandLets st.lets a.toExpr)))
          (expandLets st'.lets eOut.toExpr) ∧
        (expandLets st'.lets eOut.toExpr).allLevelParamsDefined lps = true ∧
        Infer (envAt st.taskLimit) .full d
          (expandLets st'.lets eOut.toExpr) (expandLets st'.lets tyOut.toExpr)) ∧
      (∀ st', nbeAnnotInferAppSpine fuel taskCtx tLim lps baseDepth d
          fnAcc tySpine cSubsRev args st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbEStateStep st st')

theorem nbeUnann_zero {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim : Nat} :
    NbEUnannSound ctxF taskCtx envAt lps tLim 0 where
  checkUnann := fun _ _ _ _ _ _ _ hi _ _ _ _ _ _ =>
    ⟨(fun _ _ h => nomatch h), fun _ h => by cases h; exact ⟨hi, .refl _⟩⟩
  checkUnannLamTele := fun _ _ _ _ _ _ _ _ _ _ hi _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    ⟨(fun _ _ h => nomatch h), fun _ h => by cases h; exact ⟨hi, .refl _⟩⟩
  checkUnannAppSpine := fun _ _ _ _ _ _ _ _ _ _ hi _ _ _ _ _ _ _ _ _ _ _ =>
    ⟨(fun _ _ h => nomatch h), fun _ h => by cases h; exact ⟨hi, .refl _⟩⟩
  inferUnann := fun _ _ _ _ _ hi _ _ _ =>
    ⟨(fun _ _ h => nomatch h), fun _ h => by cases h; exact ⟨hi, .refl _⟩⟩
  inferUnannStep := fun _ _ _ _ _ hi _ _ _ =>
    ⟨(fun _ _ h => nomatch h), fun _ h => by cases h; exact ⟨hi, .refl _⟩⟩
  inferUnannForallTele := fun _ _ _ _ _ _ hi _ _ _ _ _ _ _ =>
    ⟨(fun _ _ _ h => nomatch h), fun _ h => by cases h; exact ⟨hi, .refl _⟩⟩
  inferUnannLamTele := fun _ _ _ _ _ _ _ hi _ _ _ _ _ _ _ _ _ =>
    ⟨(fun _ _ _ h => nomatch h), fun _ h => by cases h; exact ⟨hi, .refl _⟩⟩
  inferUnannAppSpine := fun _ _ _ _ _ _ _ _ _ hi _ _ _ _ _ _ _ _ _ =>
    ⟨(fun _ _ h => nomatch h), fun _ h => by cases h; exact ⟨hi, .refl _⟩⟩
  annotInferUnann := fun _ _ _ _ _ hi _ _ _ =>
    ⟨(fun _ _ _ h => nomatch h), fun _ h => by cases h; exact ⟨hi, .refl _⟩⟩
  annotInferUnannStep := fun _ _ _ _ _ hi _ _ _ =>
    ⟨(fun _ _ _ h => nomatch h), fun _ h => by cases h; exact ⟨hi, .refl _⟩⟩
  annotInferAppSpine := fun _ _ _ _ _ _ _ _ _ hi _ _ _ _ _ _ _ _ _ _ =>
    ⟨(fun _ _ _ h => nomatch h), fun _ h => by cases h; exact ⟨hi, .refl _⟩⟩

end Ix.ConIx.Verify
