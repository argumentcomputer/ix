module

public import IxCK.ConIx.NbE
public import IxCK.ConIx.Verify.NbERedSound
public import IxCK.Kernel.Rules.Inversion
public import IxCK.Kernel.Verify.Abstract
public import IxCK.Kernel.Verify.InferLeaves
import all IxCK.Kernel.Verify.NativeTypes
import all IxCK.Kernel.Verify.Level

@[expose] public section

/-!
# Soundness of Shared NbE Infrastructure & Section 1 Pre-Annotated Checker (`IxCK.ConIx.Verify.NbEPreAnnSound`)

Layer 4a of the formal ZFC model soundness proof for the zero-translation `Ix 0.7` NbE engine:
1. **Shared Syntactic Frame, LeavesSub, `ExprNoLet`, & `Infer.lam` Helpers:**
   - `NbEFrame`, `NbEFrameOpen`, `NbELeavesSub`, `NbEFVarTypesRes`, `NbEPwCert`, `NbECheckRetRel`
   - `rules_red_fl` & `rules_infer_fl` (purely syntactic `EnvWF` preservation of `NbEFrame` + `NbELeavesSub`)
   - `lam_type_roundtrip` (`(bt.abstract1 d 0).instantiate1 (.fvar d ty) 0 = bt`)
   - `ExprNoLet`, `exprNoLet_of_infer`, `annot_refl_of_noLet_wscopedB`
   - `infer_lam_of_pwProof`, `nbeVerifyLeafPw_sound`, `nbeVerifyLeafPw_ret`
2. **Mutual Fuel-Induction Soundness of `NbE.lean` Section 1 (`nbePreAnn_sound`):**
   - `nbeCheckPreAnn`, `nbeCheckPreAnnLamTele`, `nbeCheckPreAnnAppSpine`,
     `nbeInferPreAnn`, `nbeInferPreAnnStep`, `nbeInferPreAnnForallTele`, `nbeInferPreAnnLamTele`.
3. **Public Entrypoints:** `nbeCheckPreAnn_sound` and `nbeInferPreAnn_sound`.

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
  hexprEqFO levelEqFO levelListEqFO keyEqArr keyEqFO pwEqFO
  fvarBoundDeep natName stringName
  hIsSmallMeta hAllBVarClosed hEqInstListClosed
  hCollectAppSpineAcc hCollectAppSpineRev hExprAsConst? hExprAsForall? hExprAsSort?
  hLamPw hTypeSortPW
  hexprEqFO_toExpr keyEqArr_sound pwEqFO_eq
  hAllBVarClosed_iff hEqInstListClosed_sound
  hCollectAppSpineAcc_spec hCollectAppSpineRev_spec
  hLamPw_eq hTypeSortPW_sound
  constsResolve_getAppFn constsResolve_getAppArgs constsResolve_mkAppN
  constsResolve_instantiateList constsResolve_abstract1 constsResolve_abstractRange
  abstractRange_zero abstractRange_succ abstractRange_eq_self
  abstractRange_instantiateList_fvarChain
  lamPw_instantiateList_fvarChain
  fvarRange_le_fvarBoundDeep fvarsBelow_of_fvarRange_le)
open Ix.Kernel.Rules (Grade Red DefEq DefEqList Infer Annot Certs FireSem)
open Ix.ConIx

local instance (priority := high) instBEqU8NbEP : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32NbEP : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64NbEP : BEq UInt64 := ⟨beqU64⟩

/-! ## Section 1: Purely Syntactic Frame, LeavesSub, `ExprNoLet`, & `Infer.lam` Helpers -/

/-- Purely syntactic frame bundle: scoped at `d`, `bvar`-closed, and every `fvar` leaf type is `bvar`-closed. -/
def NbEFrame (d : Nat) (e : Expr .anon) : Prop :=
  e.WScoped d ∧ e.looseBVarsBounded 0 = true ∧ e.LeavesBounded

/-- Open frame bundle under `k` bound variables with free variables scoped `< d`. -/
def NbEFrameOpen (d k : Nat) (e : Expr .anon) : Prop :=
  e.WScoped d ∧ e.looseBVarsBounded k = true ∧ e.LeavesBounded

/-- Every `fvar` leaf of `e'` already appears among the `fvar` leaves of `e`. -/
def NbELeavesSub (e' e : Expr .anon) : Prop :=
  ∀ l ∈ e'.fvarLeaves, l ∈ e.fvarLeaves

/-- Every `fvar` leaf `(idx, ty)` in `e` has `ty.constsResolve env = true`. -/
def NbEFVarTypesRes (env : Env .anon) (e : Expr .anon) : Prop :=
  ∀ l ∈ e.fvarLeaves, l.2.constsResolve env = true

/-- Top-level `∀` binder `PropWhen` accessor. -/
def exprForallPw : Expr .anon → Option PropWhen
  | .forallE _ _ mb => some mb.pw
  | _ => none

/-- Certified codomain sort `PropWhen` witness for `bt` at depth `d`. -/
def NbEPwCert (env : Env .anon) (d : Nat) (bt : Expr .anon) (pw : PropWhen) : Prop :=
  Ix.Kernel.typeSortPW env.find? bt = some pw ∨
  ∃ btt v, Infer env .io d bt btt ∧ Red env d btt (.sort v) ∧ Level.zeronessOf v = pw

/-- Relationship between the expression returned by `nbeCheck*` (`retE`) and the
exact inferred type `tyOut`: either identical, or both are `∀` with the same `pw`. -/
def NbECheckRetRel (retE tyOut : Expr .anon) : Prop :=
  retE = tyOut ∨ ∃ pw, exprForallPw tyOut = some pw ∧ exprForallPw retE = some pw

/-- Structural absence of `.letE` nodes outside `.fvar` type annotations. -/
def ExprNoLet : Expr .anon → Prop
  | .bvar _ | .sort _ | .const _ _ | .lit _ | .fvar _ _ => True
  | .app f a | .lam f a _ | .forallE f a _ => ExprNoLet f ∧ ExprNoLet a
  | .letE _ _ _ _ => False
  | .proj _ _ s => ExprNoLet s

theorem nbEFrame_wscopedB {d : Nat} {e : Expr .anon} (h : NbEFrame d e) :
    e.wscopedB d = true := Expr.WScoped.to_wscopedB h.1

theorem nbEFrame_mono {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) {e : Expr .anon}
    (h : NbEFrame d₁ e) : NbEFrame d₂ e :=
  ⟨Expr.WScoped.of_wscopedB (wscopedB_mono hle (Expr.WScoped.to_wscopedB h.1)), h.2.1, h.2.2⟩

theorem nbEFrame_of_not_hasFvar {d : Nat} {e : Expr .anon}
    (hf : e.hasFvar = false) (hlb : e.looseBVarsBounded 0 = true) : NbEFrame d e :=
  ⟨Expr.WScoped.of_not_hasFvar hf, hlb, fun l hl => by
    rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hf] at hl; exact nomatch hl⟩

theorem nbEFrame_of_fvarBoundDeep_zero {d : Nat} {e : Expr .anon}
    (hf : fvarBoundDeep e = 0) (hlb : e.looseBVarsBounded 0 = true) : NbEFrame d e :=
  ⟨Expr.WScoped.of_wscopedB (wscopedB_of_fvarBoundDeep_zero d hf), hlb, fun l hl => by
    rw [fvarLeaves_empty_of_zero hf] at hl; exact nomatch hl⟩

theorem nbEFrame_app_iff {d : Nat} {f a : Expr .anon} :
    NbEFrame d (.app f a) ↔ NbEFrame d f ∧ NbEFrame d a := by
  constructor
  · rintro ⟨hw, hlb, hl⟩
    simp only [Expr.WScoped] at hw
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    exact ⟨⟨hw.1, hlb.1, fun l h => hl l (by simp [Expr.fvarLeaves, h])⟩,
           ⟨hw.2, hlb.2, fun l h => hl l (by simp [Expr.fvarLeaves, h])⟩⟩
  · rintro ⟨⟨hw1, hb1, hl1⟩, ⟨hw2, hb2, hl2⟩⟩
    refine ⟨by simp [Expr.WScoped]; exact ⟨hw1, hw2⟩,
      by simp [Expr.looseBVarsBounded, hb1, hb2], fun l h => ?_⟩
    simp only [Expr.fvarLeaves, List.mem_append] at h
    rcases h with h | h; exact hl1 l h; exact hl2 l h

theorem nbEFrame_mkAppN {d : Nat} {f : Expr .anon} {as : List (Expr .anon)}
    (hf : NbEFrame d f) (has : ∀ a ∈ as, NbEFrame d a) : NbEFrame d (Expr.mkAppN f as) := by
  induction as generalizing f with
  | nil => exact hf
  | cons a as ih =>
    exact ih (nbEFrame_app_iff.mpr ⟨hf, has a (List.mem_cons_self ..)⟩)
      (fun x hx => has x (List.mem_cons_of_mem _ hx))

theorem nbEFrame_mkAppN_inv {d : Nat} {f : Expr .anon} {as : List (Expr .anon)}
    (h : NbEFrame d (Expr.mkAppN f as)) : NbEFrame d f ∧ ∀ a ∈ as, NbEFrame d a := by
  induction as generalizing f with
  | nil => exact ⟨h, fun _ hx => nomatch hx⟩
  | cons a as ih =>
    obtain ⟨hfa, hrest⟩ := ih h
    obtain ⟨hf, ha⟩ := nbEFrame_app_iff.mp hfa
    exact ⟨hf, fun x hx => by rcases List.mem_cons.mp hx with rfl | hm; exact ha; exact hrest x hm⟩

theorem nbEFrame_getAppArgs {d : Nat} {e : Expr .anon} (h : NbEFrame d e) :
    ∀ a ∈ e.getAppArgs, NbEFrame d a := fun a ha =>
  ⟨Expr.WScoped.getAppArgs h.1 a ha, Ix.Kernel.looseBVarsBounded_getAppArgs h.2.1 a ha,
   fun l hl => h.2.2 l (Ix.Kernel.fvarLeaves_getAppArgs ha l hl)⟩

theorem nbEFVarTypesRes_of_constsResolve {env : Env .anon} :
    ∀ {e : Expr .anon}, e.constsResolve env = true → NbEFVarTypesRes env e := by
  intro e; induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _ hl; simp [Expr.fvarLeaves] at hl
  | fvar idx ty ih =>
    intro h l hl
    simp only [Expr.fvarLeaves, List.mem_cons] at hl
    rcases hl with rfl | hm
    · exact h
    · exact ih h l hm
  | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    intro h l hl
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hm | hm; exact ih1 h.1 l hm; exact ih2 h.2 l hm
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro h l hl
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with (hm | hm) | hm; exact ih1 h.1.1 l hm; exact ih2 h.1.2 l hm; exact ih3 h.2 l hm
  | proj _ _ _ ih =>
    intro h l hl
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.fvarLeaves] at hl
    exact ih h.2 l hl

theorem nbEFVarTypesRes_instantiate1 {env : Env .anon} {e v : Expr .anon} {k : Nat}
    (he : NbEFVarTypesRes env e) (hv : NbEFVarTypesRes env v) :
    NbEFVarTypesRes env (e.instantiate1 v k) := fun l hl => by
  rcases Expr.fvarLeaves_instantiate1 e k hl with h1 | h2
  · exact he l h1
  · exact hv l h2

theorem nbEFVarTypesRes_instantiateList {env : Env .anon} {e : Expr .anon} {vs : List (Expr .anon)}
    (he : NbEFVarTypesRes env e) (hvs : ∀ v ∈ vs, NbEFVarTypesRes env v) (k : Nat) :
    NbEFVarTypesRes env (e.instantiateList vs k) := by
  induction vs generalizing e k with
  | nil => rw [Expr.instantiateList_nil]; exact he
  | cons v vs ih =>
    rw [Expr.instantiateList_cons]
    exact nbEFVarTypesRes_instantiate1
      (ih he (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) (k + 1))
      (hvs v (List.mem_cons_self ..))

theorem nbEFVarTypesRes_mkAppN_inv {env : Env .anon} {f : Expr .anon} {as : List (Expr .anon)}
    (h : NbEFVarTypesRes env (Expr.mkAppN f as)) :
    NbEFVarTypesRes env f ∧ ∀ a ∈ as, NbEFVarTypesRes env a := by
  induction as generalizing f with
  | nil => exact ⟨h, fun _ hx => nomatch hx⟩
  | cons a as ih =>
    obtain ⟨hfa, hrest⟩ := ih h
    refine ⟨fun l hl => hfa l (by simp [Expr.fvarLeaves, hl]), fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hm
    · exact fun l hl => hfa l (by simp [Expr.fvarLeaves, hl])
    · exact hrest x hm

private theorem lbb_mono_p : ∀ {e : Expr .anon} {k₁ k₂ : Nat},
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

private theorem lbb_inst1_p {v : Expr .anon} (hv : v.looseBVarsBounded 0 = true) :
    ∀ {e : Expr .anon} {k : Nat},
      e.looseBVarsBounded (k + 1) = true → (e.instantiate1 v k).looseBVarsBounded k = true := by
  intro e; induction e with
  | bvar i =>
    intro k h
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    unfold Expr.instantiate1
    by_cases h1 : i = k
    · simp only [h1, ↓reduceIte]; exact lbb_mono_p (Nat.zero_le k) hv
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

private theorem lbb_abs1_p {d : Nat} :
    ∀ (e : Expr .anon) (k : Nat),
      e.looseBVarsBounded k = true → (e.abstract1 d k).looseBVarsBounded (k + 1) = true := by
  intro e; induction e with
  | bvar i =>
    intro k h
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    unfold Expr.abstract1
    by_cases h1 : i < k
    · simp only [Expr.looseBVarsBounded, decide_eq_true_eq]; omega
    · simp only [Expr.looseBVarsBounded, decide_eq_true_eq]; omega
  | fvar idx ty =>
    intro k _
    unfold Expr.abstract1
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

private theorem wscoped_abs1_p {d : Nat} :
    ∀ {e : Expr .anon} (k : Nat), e.WScoped (d + 1) → (e.abstract1 d k).WScoped d := by
  intro e; induction e with
  | bvar i =>
    intro k _; unfold Expr.abstract1
    by_cases h1 : i < k <;> simp [Expr.WScoped]
  | sort _ | const _ _ | lit _ => intro _ _; simp [Expr.abstract1, Expr.WScoped]
  | fvar idx ty =>
    intro k hw
    simp only [Expr.WScoped] at hw
    unfold Expr.abstract1
    by_cases h1 : idx = d
    · simp [h1, Expr.WScoped]
    · simp only [h1, ↓reduceIte, Expr.WScoped]
      exact ⟨by omega, hw.2⟩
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

theorem nbEFrame_instantiateList {d : Nat} {e : Expr .anon} {vs : List (Expr .anon)}
    (he : NbEFrameOpen d vs.length e) (hvs : ∀ v ∈ vs, NbEFrame d v) :
    NbEFrame d (e.instantiateList vs 0) := by
  have hgo : ∀ (vs : List (Expr .anon)) (k : Nat) (e : Expr .anon),
      e.WScoped d → e.looseBVarsBounded (k + vs.length) = true → e.LeavesBounded →
      (∀ v ∈ vs, NbEFrame d v) →
      (e.instantiateList vs k).WScoped d ∧ (e.instantiateList vs k).looseBVarsBounded k = true ∧
      (e.instantiateList vs k).LeavesBounded := by
    intro vs
    induction vs with
    | nil =>
      intro k e hw hlb hl _
      rw [Expr.instantiateList_nil]; simp only [List.length_nil, Nat.add_zero] at hlb
      exact ⟨hw, hlb, hl⟩
    | cons v vs ih =>
      intro k e hw hlb hl hvs'
      rw [Expr.instantiateList_cons]
      have hvs1 : ∀ x ∈ vs, NbEFrame d x := fun x hx => hvs' x (List.mem_cons_of_mem _ hx)
      have hv := hvs' v (List.mem_cons_self ..)
      have hlb' : e.looseBVarsBounded ((k + 1) + vs.length) = true := by
        simp only [List.length_cons] at hlb; rwa [Nat.add_right_comm]
      obtain ⟨hw1, hlb1, hl1⟩ := ih (k + 1) e hw hlb' hl hvs1
      refine ⟨Expr.WScoped.instantiate1_gen hv.1 k hw1, lbb_inst1_p hv.2.1 hlb1, fun l h => ?_⟩
      rcases Expr.fvarLeaves_instantiate1 _ k h with h1 | h2
      · exact hl1 l h1
      · exact hv.2.2 l h2
  have h1 := hgo vs 0 e he.1 (by simpa using he.2.1) he.2.2 hvs
  exact ⟨h1.1, h1.2.1, h1.2.2⟩

theorem nbELeavesSub_refl (e : Expr .anon) : NbELeavesSub e e := fun _ h => h

theorem nbELeavesSub_trans {a b c : Expr .anon}
    (h1 : NbELeavesSub a b) (h2 : NbELeavesSub b c) : NbELeavesSub a c :=
  fun l hl => h2 l (h1 l hl)

theorem nbELeavesSub_of_not_hasFvar {a b : Expr .anon} (h : a.hasFvar = false) :
    NbELeavesSub a b := fun l hl => by
  rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar h] at hl; exact nomatch hl

theorem nbELeavesSub_mkAppN {f e : Expr .anon} {as : List (Expr .anon)}
    (hf : NbELeavesSub f e) (has : ∀ a ∈ as, NbELeavesSub a e) :
    NbELeavesSub (Expr.mkAppN f as) e := by
  induction as generalizing f with
  | nil => exact hf
  | cons a as ih =>
    refine ih (fun l hl => ?_) (fun x hx => has x (List.mem_cons_of_mem _ hx))
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with h1 | h2; exact hf l h1; exact has a (List.mem_cons_self ..) l h2

theorem nbELeavesSub_getAppArgs {e : Expr .anon} :
    ∀ a ∈ e.getAppArgs, NbELeavesSub a e := fun _ ha l hl =>
  Ix.Kernel.fvarLeaves_getAppArgs ha l hl

private theorem fvarLeaves_natAddLit_sub (b : Expr .anon) (k : Nat) :
    NbELeavesSub (Ix.Kernel.Rules.natAddLit b k) b := by
  unfold Ix.Kernel.Rules.natAddLit
  split
  · exact nbELeavesSub_refl b
  · intro l hl; simp [Expr.fvarLeaves] at hl; exact hl

private theorem frame_natAddLit {d : Nat} {b : Expr .anon} (hb : NbEFrame d b) (k : Nat) :
    NbEFrame d (Ix.Kernel.Rules.natAddLit b k) := by
  unfold Ix.Kernel.Rules.natAddLit
  split
  · exact hb
  · exact nbEFrame_app_iff.mpr
      ⟨nbEFrame_app_iff.mpr ⟨nbEFrame_of_not_hasFvar rfl rfl, hb⟩, nbEFrame_of_not_hasFvar rfl rfl⟩

private theorem lbb_instLP {ks : List LevelParam} {us : List Level} {e : Expr .anon} {k : Nat}
    (h : e.looseBVarsBounded k = true) :
    (e.instantiateLevelParams ks us).looseBVarsBounded k = true := by
  induction e generalizing k with
  | bvar _ | sort _ | const _ _ | lit _ | fvar _ _ => exact h
  | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    simp only [Expr.instantiateLevelParams, Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 h.1, ih2 h.2⟩
  | letE _ _ _ _ ih1 ih2 ih3 =>
    simp only [Expr.instantiateLevelParams, Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨⟨ih1 h.1.1, ih2 h.1.2⟩, ih3 h.2⟩
  | proj _ _ _ ih => exact ih h

private theorem hasFvar_instLP {ks : List LevelParam} {us : List Level} {e : Expr .anon}
    (h : e.hasFvar = false) :
    (e.instantiateLevelParams ks us).hasFvar = false := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => rfl
  | fvar _ _ => simp [Expr.hasFvar] at h
  | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    simp only [Expr.instantiateLevelParams, Expr.hasFvar, Bool.or_eq_false_iff] at h ⊢
    exact ⟨ih1 h.1, ih2 h.2⟩
  | letE _ _ _ _ ih1 ih2 ih3 =>
    simp only [Expr.instantiateLevelParams, Expr.hasFvar, Bool.or_eq_false_iff] at h ⊢
    exact ⟨⟨ih1 h.1.1, ih2 h.1.2⟩, ih3 h.2⟩
  | proj _ _ _ ih => exact ih h

mutual

/-- Purely syntactic preservation of `NbEFrame` + `NbELeavesSub` along `Rules.Red` under `EnvWF`. -/
theorem rules_red_fl {env : Env .anon} (henv : EnvWF env) :
    ∀ {d : Nat} {e e' : Expr .anon}, Red env d e e' →
      NbEFrame d e → NbEFrame d e' ∧ NbELeavesSub e' e
  | _, _, _, .refl, hf => ⟨hf, nbELeavesSub_refl _⟩
  | _, _, _, .trans h₁ h₂, hf =>
    let ⟨hf1, hs1⟩ := rules_red_fl henv h₁ hf
    let ⟨hf2, hs2⟩ := rules_red_fl henv h₂ hf1
    ⟨hf2, nbELeavesSub_trans hs2 hs1⟩
  | _, _, _, .appFn h, hf =>
    let ⟨h1, h2⟩ := nbEFrame_app_iff.mp hf
    let ⟨h1', hs1⟩ := rules_red_fl henv h h1
    ⟨nbEFrame_app_iff.mpr ⟨h1', h2⟩, fun l hl => by
      simp only [Expr.fvarLeaves, List.mem_append] at hl ⊢
      rcases hl with hl | hl; exact Or.inl (hs1 l hl); exact Or.inr hl⟩
  | _, _, _, .projArg h, ⟨hw, hb, hl⟩ => by
    simp only [Expr.WScoped] at hw
    simp only [Expr.looseBVarsBounded] at hb
    have hl' : Expr.LeavesBounded _ := fun l h' => hl l (by simpa [Expr.fvarLeaves] using h')
    obtain ⟨⟨hw', hb', hl''⟩, hs⟩ := rules_red_fl henv h ⟨hw, hb, hl'⟩
    exact ⟨⟨by simpa [Expr.WScoped] using hw', hb', fun l h' => hl'' l (by simpa [Expr.fvarLeaves] using h')⟩,
      fun l h' => by simpa [Expr.fvarLeaves] using hs l (by simpa [Expr.fvarLeaves] using h')⟩
  | _, _, _, .appArg h, hf =>
    let ⟨h1, h2⟩ := nbEFrame_app_iff.mp hf
    let ⟨h2', hs2⟩ := rules_red_fl henv h h2
    ⟨nbEFrame_app_iff.mpr ⟨h1, h2'⟩, fun l hl => by
      simp only [Expr.fvarLeaves, List.mem_append] at hl ⊢
      rcases hl with hl | hl; exact Or.inl hl; exact Or.inr (hs2 l hl)⟩
  | _, _, _, .betaGate _, hf | _, _, _, .beta _ _, hf => by
    obtain ⟨⟨hwL, hbL, hlL⟩, ⟨hwA, hbA, hlA⟩⟩ := nbEFrame_app_iff.mp hf
    simp only [Expr.WScoped] at hwL
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hbL
    refine ⟨⟨Expr.WScoped.instantiate1_gen hwA 0 hwL.2,
      lbb_inst1_p hbA hbL.2,
      fun l hl => by
        rcases Expr.fvarLeaves_instantiate1 _ 0 hl with h | h
        · exact hlL l (by simp [Expr.fvarLeaves, h])
        · exact hlA l h⟩,
      fun l hl => by
        rcases Expr.fvarLeaves_instantiate1 _ 0 hl with h | h
        · exact by simp [Expr.fvarLeaves, h]
        · exact by simp [Expr.fvarLeaves, h]⟩
  | _, _, _, .delta hu, ⟨hw, hb, hl⟩ =>
    ⟨⟨Ix.Kernel.unfoldDefinition_WScoped henv hu hw,
      Ix.Kernel.unfoldDefinition_looseBVars henv hu hb,
      fun l h => hl l (Ix.Kernel.unfoldDefinition_fvarLeaves henv hu l h)⟩,
     fun l h => Ix.Kernel.unfoldDefinition_fvarLeaves henv hu l h⟩
  | _, _, _, .deltaThm _ _ hnf hlbb .., _ =>
    ⟨nbEFrame_of_not_hasFvar (hasFvar_instLP hnf) (lbb_instLP hlbb),
     nbELeavesSub_of_not_hasFvar (hasFvar_instLP hnf)⟩
  | _, _, _, .eqProof _ _ hp hpw hpb hpl .., ⟨_, _, hla⟩ => by
    have hfp : NbEFrame _ _ := ⟨Expr.WScoped.of_wscopedB hpw, hpb, fun l hl => hla l (hpl l hl)⟩
    obtain ⟨hft, hst⟩ := rules_infer_fl henv hp hfp
    exact ⟨(nbEFrame_app_iff.mp hft).2, fun l hl => hpl l (hst l (by simp [Expr.fvarLeaves, hl]))⟩
  | _, _, _, .defEqClosed _ _ _ hbn hbl .., _ =>
    ⟨nbEFrame_of_not_hasFvar hbn hbl, nbELeavesSub_of_not_hasFvar hbn⟩
  | _, _, _, .natLit _, _ =>
    ⟨⟨Ix.Kernel.natLitToConstructor_WScoped _, Ix.Kernel.natLitToConstructor_looseBVars _,
      fun l hl => by rw [Ix.Kernel.natLitToConstructor_fvarLeaves] at hl; exact nomatch hl⟩,
     fun l hl => by rw [Ix.Kernel.natLitToConstructor_fvarLeaves] at hl; exact nomatch hl⟩
  | _, _, _, .natZeroLit _, _ => ⟨nbEFrame_of_not_hasFvar rfl rfl, nbELeavesSub_of_not_hasFvar rfl⟩
  | _, _, _, .strLit _, _ =>
    ⟨⟨Ix.Kernel.strLitToConstructor_WScoped _ _, Ix.Kernel.strLitToConstructor_looseBVars _ 0,
      fun l hl => by rw [Ix.Kernel.strLitToConstructor_fvarLeaves] at hl; exact nomatch hl⟩,
     fun l hl => by rw [Ix.Kernel.strLitToConstructor_fvarLeaves] at hl; exact nomatch hl⟩
  | _, _, _, .strLitFold _, _ => ⟨nbEFrame_of_not_hasFvar rfl rfl, nbELeavesSub_of_not_hasFvar rfl⟩
  | _, _, _, .natSucc .., _ | _, _, _, .natPred .., _ =>
    ⟨nbEFrame_of_not_hasFvar rfl rfl, nbELeavesSub_of_not_hasFvar rfl⟩
  | _, _, _, .natOp _ _ _ _ _ _ hr, _ => by
    rcases Ix.Kernel.natOpResult_shape hr with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact ⟨nbEFrame_of_not_hasFvar rfl rfl, nbELeavesSub_of_not_hasFvar rfl⟩
  | _, _, _, .natAddSucc (k := k) .., hf => by
    have hb := (nbEFrame_app_iff.mp (nbEFrame_app_iff.mp hf).1).2
    refine ⟨nbEFrame_app_iff.mpr ⟨nbEFrame_of_not_hasFvar rfl rfl, frame_natAddLit hb k⟩, fun l hl => ?_⟩
    simp only [Expr.fvarLeaves, List.mem_append, List.not_mem_nil, false_or, or_false] at hl ⊢
    exact fvarLeaves_natAddLit_sub _ k l hl
  | _, _, _, .natAddZero .., hf =>
    ⟨(nbEFrame_app_iff.mp (nbEFrame_app_iff.mp hf).1).2, fun l hl => by
      simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl (Or.inr hl)⟩
  | _, _, _, .proj (e := e) (entry := entry) (i := i) _ _ hi hlen .., ⟨hw, hb, hl⟩ => by
    simp only [Expr.WScoped] at hw
    simp only [Expr.looseBVarsBounded] at hb
    have hl' : Expr.LeavesBounded e := fun l h' => hl l (by simpa [Expr.fvarLeaves] using h')
    have hidx : entry.numParams + i < e.getAppArgs.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    exact ⟨nbEFrame_getAppArgs ⟨hw, hb, hl'⟩ _ (List.getElem_mem hidx),
      fun l h' => by simpa [Expr.fvarLeaves] using nbELeavesSub_getAppArgs _ (List.getElem_mem hidx) l h'⟩
  | d, _, _, .iota (e := e) (cv := cv) (us := us) (rP := rP) (mI := mI) (rl := rl) _ hfind hlen _ hmaj _ _ hrf .., hf => by
    have hrmem : rl ∈ _ := List.mem_of_find?_eq_some hrf
    have hrlWf := (henv _ (List.mem_of_find?_eq_some hfind)).2.2.2.2.2.1 _ _ _ _ rfl rl hrmem
    have hfrhs : NbEFrame d (rl.rhs.instantiateLevelParams cv.levelParams us) :=
      nbEFrame_of_not_hasFvar (hasFvar_instLP hrlWf.1) (lbb_instLP hrlWf.2.2.2.1)
    have hidx : mI < e.getAppArgs.length := by omega
    have hmajMem : e.getAppArgs.getD mI (.bvar 0) ∈ e.getAppArgs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      exact List.getElem_mem hidx
    obtain ⟨hfmaj, hsmaj⟩ := rules_red_fl henv hmaj (nbEFrame_getAppArgs hf _ hmajMem)
    refine ⟨nbEFrame_mkAppN hfrhs (fun a ha => ?_),
      nbELeavesSub_mkAppN (nbELeavesSub_of_not_hasFvar (hasFvar_instLP hrlWf.1)) (fun a ha => ?_)⟩
    · rcases List.mem_append.mp ha with h1 | h2
      · exact nbEFrame_getAppArgs hf a (List.mem_of_mem_take h1)
      · exact nbEFrame_getAppArgs hfmaj a (List.mem_of_mem_drop h2)
    · rcases List.mem_append.mp ha with h1 | h2
      · exact nbELeavesSub_getAppArgs a (List.mem_of_mem_take h1)
      · exact nbELeavesSub_trans (nbELeavesSub_getAppArgs a (List.mem_of_mem_drop h2))
          (nbELeavesSub_trans hsmaj (nbELeavesSub_getAppArgs _ hmajMem))
  | _, _, _, .rescueK _ _ _ _ _ _ _ _ _ _ _ hfw hfb hfl .., ⟨_, _, hlm⟩ =>
    have hsub : NbELeavesSub _ _ := fun l hl => List.contains_iff_mem.mp ((List.all_eq_true.mp hfl) l hl)
    ⟨⟨Expr.WScoped.of_wscopedB hfw, hfb, fun l hl => hlm l (hsub l hl)⟩, hsub⟩
  | _, _, _, .rescueEta _ _ _ _ _ _ _ _ _ _ _ _ hfw hfb hfl .., ⟨_, _, hlm⟩ =>
    have hsub : NbELeavesSub _ _ := fun l hl => List.contains_iff_mem.mp ((List.all_eq_true.mp hfl) l hl)
    ⟨⟨Expr.WScoped.of_wscopedB hfw, hfb, fun l hl => hlm l (hsub l hl)⟩, hsub⟩
  | _, _, _, .rescueAnd _ _ _ _ _ _ _ _ _ _ _ hfw hfb hfl .., ⟨_, _, hlm⟩ =>
    have hsub : NbELeavesSub _ _ := fun l hl => List.contains_iff_mem.mp ((List.all_eq_true.mp hfl) l hl)
    ⟨⟨Expr.WScoped.of_wscopedB hfw, hfb, fun l hl => hlm l (hsub l hl)⟩, hsub⟩

/-- Purely syntactic preservation of `NbEFrame` + `NbELeavesSub` along `Rules.Infer` under `EnvWF`. -/
theorem rules_infer_fl {env : Env .anon} (henv : EnvWF env) :
    ∀ {g : Grade} {d : Nat} {e ty : Expr .anon}, Infer env g d e ty →
      NbEFrame d e → NbEFrame d ty ∧ NbELeavesSub ty e
  | _, _, _, _, .sort, _ => ⟨nbEFrame_of_not_hasFvar rfl rfl, nbELeavesSub_of_not_hasFvar rfl⟩
  | _, _, _, _, .fvar (idx := idx) (ty := ty) hlt, ⟨hw, _, hl⟩ => by
    simp only [Expr.WScoped] at hw
    exact ⟨⟨Expr.WScoped.of_wscopedB (wscopedB_mono (Nat.le_of_lt hlt) (Expr.WScoped.to_wscopedB hw.2)),
            hl (idx, ty) (by simp [Expr.fvarLeaves]),
            fun l h => hl l (by simp [Expr.fvarLeaves, h])⟩,
           fun l h => by simp [Expr.fvarLeaves, h]⟩
  | _, _, _, _, .const hf _ _, _ =>
    let hwf := henv _ (List.mem_of_find?_eq_some hf)
    ⟨nbEFrame_of_not_hasFvar (hasFvar_instLP hwf.1) (lbb_instLP hwf.2.2.2.1),
     nbELeavesSub_of_not_hasFvar (hasFvar_instLP hwf.1)⟩
  | _, _, _, _, .natLit _, _ => ⟨nbEFrame_of_not_hasFvar rfl rfl, nbELeavesSub_of_not_hasFvar rfl⟩
  | _, _, _, _, .strLit _, _ => ⟨nbEFrame_of_not_hasFvar rfl rfl, nbELeavesSub_of_not_hasFvar rfl⟩
  | _, _, _, _, .forallE .., _ => ⟨nbEFrame_of_not_hasFvar rfl rfl, nbELeavesSub_of_not_hasFvar rfl⟩
  | _, d, _, _, .lam (ty := ty) (body := body) (bt := bt) (mb := mb) _ _ hb .., ⟨hw, hlb, hl⟩
  | _, d, _, _, .lamPW (ty := ty) (body := body) (bt := bt) (mb := mb) _ _ hb .., ⟨hw, hlb, hl⟩ => by
    simp only [Expr.WScoped] at hw
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have hfv : NbEFrame (d + 1) (.fvar d ty) :=
      ⟨by simp only [Expr.WScoped]; exact ⟨Nat.lt_succ_self d, hw.1⟩, rfl, fun l h => by
        simp only [Expr.fvarLeaves, List.mem_cons] at h
        rcases h with rfl | h; exact hlb.1; exact hl l (by simp [Expr.fvarLeaves, h])⟩
    have hbody : NbEFrame (d + 1) (body.instantiate1 (.fvar d ty)) :=
      ⟨Expr.WScoped.instantiate1_gen hfv.1 0
         (Expr.WScoped.of_wscopedB (wscopedB_mono (Nat.le_succ d) (Expr.WScoped.to_wscopedB hw.2))),
       lbb_inst1_p rfl hlb.2, fun l h => by
         rcases Expr.fvarLeaves_instantiate1 body 0 h with h1 | h2
         · exact hl l (by simp [Expr.fvarLeaves, h1])
         · exact hfv.2.2 l h2⟩
    obtain ⟨⟨hwbt, hlbbt, hlbt⟩, hsubBt⟩ := rules_infer_fl henv hb hbody
    have hsubOut : NbELeavesSub (.forallE ty (bt.abstract1 d 0) mb) (.lam ty body mb) := fun l h => by
      simp only [Expr.fvarLeaves, List.mem_append] at h ⊢
      rcases h with h1 | h2
      · exact Or.inl h1
      · obtain ⟨hl1, hne⟩ := Expr.fvarLeaves_abstract1_ne bt 0 hwbt l h2
        rcases Expr.fvarLeaves_instantiate1 body 0 (hsubBt l hl1) with h3 | h4
        · exact Or.inr h3
        · simp only [Expr.fvarLeaves, List.mem_cons] at h4
          rcases h4 with rfl | h5
          · exact absurd rfl hne
          · exact Or.inl h5
    exact ⟨⟨by simp only [Expr.WScoped]; exact ⟨hw.1, wscoped_abs1_p 0 hwbt⟩,
            by simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
               exact ⟨hlb.1, lbb_abs1_p bt 0 hlbbt⟩,
            fun l h => hl l (hsubOut l h)⟩, hsubOut⟩
  | _, _, _, _, .app hf hred _ _, hfr | _, _, _, _, .appSkip hf hred _, hfr => by
    obtain ⟨hf1, hf2⟩ := nbEFrame_app_iff.mp hfr
    obtain ⟨hft, hst⟩ := rules_infer_fl henv hf hf1
    obtain ⟨⟨hwPi, hlbPi, hlPi⟩, hsPi⟩ := rules_red_fl henv hred hft
    simp only [Expr.WScoped] at hwPi
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbPi
    exact ⟨⟨Expr.WScoped.instantiate1_gen hf2.1 0 hwPi.2,
      lbb_inst1_p hf2.2.1 hlbPi.2,
      fun l h => by
        rcases Expr.fvarLeaves_instantiate1 _ 0 h with h1 | h2
        · exact hlPi l (by simp [Expr.fvarLeaves, h1])
        · exact hf2.2.2 l h2⟩,
      fun l h => by
        rcases Expr.fvarLeaves_instantiate1 _ 0 h with h1 | h2
        · exact by simp [Expr.fvarLeaves, hst l (hsPi l (by simp [Expr.fvarLeaves, h1]))]
        · exact by simp [Expr.fvarLeaves, h2]⟩
  | _, _, _, _, .proj (sn := sn) (i := i) (pe := pe) (te := te) (us := us) (entry := entry) hinf hred _ hent har _ _, ⟨hw, hb, hl⟩ => by
    simp only [Expr.WScoped] at hw
    simp only [Expr.looseBVarsBounded] at hb
    have hl' : Expr.LeavesBounded pe := fun l h' => hl l (by simpa [Expr.fvarLeaves] using h')
    obtain ⟨hft, hst⟩ := rules_infer_fl henv hinf ⟨hw, hb, hl'⟩
    obtain ⟨⟨hwte, hbte, hlte⟩, hste⟩ := rules_red_fl henv hred hft
    have hsub : NbELeavesSub (entry.typeAt us te.getAppArgs pe) (.proj sn i pe) := fun l h => by
      rw [Ix.Kernel.ProjEntry.typeAt_eq_instSpine entry us har pe] at h
      rcases Ix.Kernel.fvarLeaves_instSpine _ h with hty | ⟨a, ha, hla⟩
      · rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar (Ix.Kernel.projEntry_body_hasFvar henv hent us)] at hty
        exact nomatch hty
      · rcases List.mem_append.mp ha with ha | ha
        · simpa [Expr.fvarLeaves] using hst l (hste l (nbELeavesSub_getAppArgs a ha l hla))
        · rcases List.mem_singleton.mp ha with rfl
          simpa [Expr.fvarLeaves] using hla
    exact ⟨⟨Ix.Kernel.projEntry_typeAt_WScoped henv hent us har
              (fun a ha => (nbEFrame_getAppArgs ⟨hwte, hbte, hlte⟩ a ha).1) hw,
            Ix.Kernel.projEntry_typeAt_looseBVars henv hent us har
              (fun a ha => (nbEFrame_getAppArgs ⟨hwte, hbte, hlte⟩ a ha).2.1) hb,
            fun l h => hl l (hsub l h)⟩, hsub⟩

private theorem rules_defeq_fl_dummy {env : Env .anon} :
    ∀ {d : Nat} {a b : Expr .anon}, DefEq env d a b → True := fun _ => trivial
private theorem rules_certs_fl_dummy {env : Env .anon} :
    ∀ {d : Nat} {lic : Bool} {ty : Expr .anon} {args : List (Expr .anon)}, Certs env d lic ty args → True := fun _ => trivial
private theorem rules_defeqList_fl_dummy {env : Env .anon} :
    ∀ {d : Nat} {as bs : List (Expr .anon)}, DefEqList env d as bs → True := fun _ => trivial
private theorem rules_etaProj_fl_dummy {env : Env .anon} :
    ∀ {d : Nat} {T : Key .anon} {us' : List Level} {targs : List (Expr .anon)} {b : Expr .anon}
      {lpsT : List LevelParam} {idxs : List Nat},
      Ix.Kernel.Rules.EtaProjCerts env d T us' targs b lpsT idxs → True := fun _ => trivial
private theorem rules_piRed_fl_dummy {env : Env .anon} :
    ∀ {d : Nat} {e e' : Expr .anon}, Ix.Kernel.Rules.PiRed env d e e' → True := fun _ => trivial

end

private theorem leaves_lt_of_wscoped :
    ∀ {e : Expr .anon} {d : Nat}, e.WScoped d → ∀ l ∈ e.fvarLeaves, l.1 < d := by
  intro e; induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _ _ hl; simp [Expr.fvarLeaves] at hl
  | fvar idx ty ih =>
    intro d hw l hl
    simp only [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves, List.mem_cons] at hl
    rcases hl with rfl | hm; exact hw.1; exact Nat.lt_trans (ih hw.2 l hm) hw.1
  | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    intro d hw l hl
    simp only [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hm | hm; exact ih1 hw.1 l hm; exact ih2 hw.2 l hm
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro d hw l hl
    simp only [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with (hm | hm) | hm; exact ih1 hw.1 l hm; exact ih2 hw.2.1 l hm; exact ih3 hw.2.2 l hm
  | proj _ _ _ ih =>
    intro d hw l hl
    simp only [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves] at hl
    exact ih hw l hl

/-- **Exact λ-body roundtrip (`lam_type_roundtrip`):**
For any framed λ and inferred body type `bt`, closing and re-opening `bt` is the identity! -/
theorem lam_type_roundtrip {env : Env .anon} (henv : EnvWF env) {g : Grade} {d : Nat}
    {ty body bt : Expr .anon} {mb : BinderMeta}
    (hfr : NbEFrame d (.lam ty body mb))
    (hbt : Infer env g (d + 1) (body.instantiate1 (.fvar d ty) 0) bt) :
    (bt.abstract1 d 0).instantiate1 (.fvar d ty) 0 = bt := by
  obtain ⟨hw, hlb, hl⟩ := hfr
  simp only [Expr.WScoped] at hw
  simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
  have hfv : NbEFrame (d + 1) (.fvar d ty) :=
    ⟨by simp only [Expr.WScoped]; exact ⟨Nat.lt_succ_self d, hw.1⟩, rfl, fun l h => by
      simp only [Expr.fvarLeaves, List.mem_cons] at h
      rcases h with rfl | hm; exact hlb.1; exact hl l (by simp [Expr.fvarLeaves, hm])⟩
  have hbo : NbEFrame (d + 1) (body.instantiate1 (.fvar d ty) 0) :=
    ⟨Expr.WScoped.instantiate1_gen hfv.1 0
       (Expr.WScoped.of_wscopedB (wscopedB_mono (Nat.le_succ d) (Expr.WScoped.to_wscopedB hw.2))),
     lbb_inst1_p rfl hlb.2, fun l h => by
       rcases Expr.fvarLeaves_instantiate1 body 0 h with h1 | h2
       · exact hl l (by simp [Expr.fvarLeaves, h1])
       · exact hfv.2.2 l h2⟩
  obtain ⟨⟨_, hbtLb, _⟩, hsub⟩ := rules_infer_fl henv hbt hbo
  have hleaf : Expr.LeafCond d ty bt := fun l hmem hd => by
    rcases Expr.fvarLeaves_instantiate1 body 0 (hsub l hmem) with h1 | h2
    · exact absurd hd (Nat.ne_of_lt (leaves_lt_of_wscoped hw.2 l h1))
    · simp only [Expr.fvarLeaves, List.mem_cons] at h2
      rcases h2 with rfl | h3
      · rfl
      · exact absurd hd (Nat.ne_of_lt (leaves_lt_of_wscoped hw.1 l h3))
  exact Ix.Kernel.abstract1_instantiate1 bt 0 (Expr.fvarConsistent_of_leafCond bt hleaf) hbtLb

/-- `ExprNoLet` is preserved under opening by a `fvar`. -/
theorem exprNoLet_instantiate1_fvar {d : Nat} {ty : Expr .anon} :
    ∀ {e : Expr .anon} {k : Nat}, ExprNoLet (e.instantiate1 (.fvar d ty) k) → ExprNoLet e := by
  intro e; induction e with
  | bvar _ | sort _ | const _ _ | lit _ | fvar _ _ => intro _ _; trivial
  | letE _ _ _ _ => intro k h; exact h
  | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    intro k h; exact ⟨ih1 h.1, ih2 h.2⟩
  | proj _ _ _ ih => intro k h; exact ih h

theorem exprNoLet_instantiate1 {e v : Expr .anon} (he : ExprNoLet e) (hv : ExprNoLet v) :
    ∀ k : Nat, ExprNoLet (e.instantiate1 v k) := by
  induction e with
  | bvar i =>
    intro k; unfold Expr.instantiate1; split
    · exact hv
    · split <;> trivial
  | sort _ | const _ _ | lit _ | fvar _ _ => intro _; trivial
  | letE _ _ _ _ => exact False.elim he
  | app _ _ ih1 ih2 => intro k; exact ⟨ih1 he.1 k, ih2 he.2 k⟩
  | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 => intro k; exact ⟨ih1 he.1 k, ih2 he.2 (k + 1)⟩
  | proj _ _ _ ih => intro k; exact ih he k

theorem exprNoLet_of_hasLet_false :
    ∀ {e : Expr .anon}, (Ix.Kernel.exprMetaFO e).hasLet = false → ExprNoLet e := by
  intro e; induction e with
  | bvar _ | sort _ | const _ _ | lit _ | fvar _ _ => intro _; trivial
  | letE _ _ _ _ => intro h; simp [Ix.Kernel.exprMetaFO] at h
  | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    intro h
    unfold Ix.Kernel.exprMetaFO Ix.Kernel.exprMetaMergeBinFO at h
    simp only [Bool.or_eq_false_iff] at h
    exact ⟨ih1 h.1, ih2 h.2⟩
  | proj _ _ _ ih => intro h; exact ih h

private theorem exprNoLet_of_infer_go {env : Env .anon} :
    ∀ {g : Grade} {d : Nat} {e t : Expr .anon}, Infer env g d e t → g = .full → ExprNoLet e
  | _, _, _, _, .sort, _ | _, _, _, _, .fvar _, _ | _, _, _, _, .const _ _ _, _
  | _, _, _, _, .natLit _, _ | _, _, _, _, .strLit _, _ => trivial
  | _, _, _, _, .forallE h1 _ h2 _ _, hg =>
    ⟨exprNoLet_of_infer_go h1 hg, exprNoLet_instantiate1_fvar (exprNoLet_of_infer_go h2 hg)⟩
  | _, _, _, _, .lam h1 _ h2 _ _ _ _, hg =>
    ⟨exprNoLet_of_infer_go (h1 hg) rfl, exprNoLet_instantiate1_fvar (exprNoLet_of_infer_go h2 hg)⟩
  | _, _, _, _, .lamPW h1 _ h2 _ _, hg =>
    ⟨exprNoLet_of_infer_go (h1 hg) rfl, exprNoLet_instantiate1_fvar (exprNoLet_of_infer_go h2 hg)⟩
  | _, _, _, _, .app h1 _ h2 _, hg =>
    ⟨exprNoLet_of_infer_go h1 hg, exprNoLet_of_infer_go h2 hg⟩
  | _, _, _, _, .appSkip _ _ _, hg => nomatch hg
  | _, _, _, _, .proj (pe := pe) h1 _ _ _ _ _ _, hg =>
    show ExprNoLet pe from exprNoLet_of_infer_go h1 hg

theorem exprNoLet_of_infer_full {env : Env .anon} {d : Nat} {e t : Expr .anon}
    (h : Infer env .full d e t) : ExprNoLet e := exprNoLet_of_infer_go h rfl

private theorem abstract1_instantiate1_wscoped {d : Nat} {ty : Expr .anon} :
    ∀ (e : Expr .anon) (k : Nat), e.WScoped d → e.looseBVarsBounded (k + 1) = true →
      ((e.instantiate1 (.fvar d ty) k).abstract1 d k) = e := by
  intro e; induction e with
  | bvar i =>
    intro k _ hlb
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlb
    unfold Expr.instantiate1
    by_cases h1 : i = k
    · subst h1; simp [Expr.abstract1]
    · have h2 : ¬ i > k := by omega
      simp [h1, h2, Expr.abstract1]
  | sort _ | const _ _ | lit _ => intro _ _ _; rfl
  | fvar idx ty' _ =>
    intro k hw _
    simp only [Expr.WScoped] at hw
    have hne : idx ≠ d := Nat.ne_of_lt hw.1
    simp [Expr.instantiate1, Expr.abstract1, hne]
  | app _ _ ih1 ih2 =>
    intro k hw hlb
    simp only [Expr.WScoped] at hw
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.instantiate1, Expr.abstract1, ih1 k hw.1 hlb.1, ih2 k hw.2 hlb.2]
  | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    intro k hw hlb
    simp only [Expr.WScoped] at hw
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.instantiate1, Expr.abstract1, ih1 k hw.1 hlb.1, ih2 (k + 1) hw.2 hlb.2]
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro k hw hlb
    simp only [Expr.WScoped] at hw
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.instantiate1, Expr.abstract1, ih1 k hw.1 hlb.1.1, ih2 k hw.2.1 hlb.1.2, ih3 (k + 1) hw.2.2 hlb.2]
  | proj _ _ _ ih =>
    intro k hw hlb
    simp only [Expr.WScoped] at hw
    simp only [Expr.looseBVarsBounded] at hlb
    simp only [Expr.instantiate1, Expr.abstract1, ih k hw hlb]

/-- Structural size counting `.fvar _ _` as `1` (invariant under opening by `.fvar d ty`). -/
private def exprNoFVarSize : Expr .anon → Nat
  | .bvar _ | .sort _ | .const _ _ | .lit _ | .fvar _ _ => 1
  | .app f a | .lam f a _ | .forallE f a _ => 1 + exprNoFVarSize f + exprNoFVarSize a
  | .letE t v b _ => 1 + exprNoFVarSize t + exprNoFVarSize v + exprNoFVarSize b
  | .proj _ _ s => 1 + exprNoFVarSize s

private theorem exprNoFVarSize_instantiate1_fvar {d : Nat} {ty : Expr .anon} :
    ∀ (e : Expr .anon) (k : Nat),
      exprNoFVarSize (e.instantiate1 (.fvar d ty) k) = exprNoFVarSize e := by
  intro e; induction e with
  | bvar i =>
    intro k; unfold Expr.instantiate1
    by_cases h1 : i = k
    · simp [h1, exprNoFVarSize]
    · by_cases h2 : i > k <;> simp [h1, h2, exprNoFVarSize]
  | sort _ | const _ _ | lit _ | fvar _ _ => intro _; rfl
  | app _ _ ih1 ih2 => intro k; simp [Expr.instantiate1, exprNoFVarSize, ih1, ih2]
  | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    intro k; simp [Expr.instantiate1, exprNoFVarSize, ih1, ih2]
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro k; simp [Expr.instantiate1, exprNoFVarSize, ih1, ih2, ih3]
  | proj _ _ _ ih => intro k; simp [Expr.instantiate1, exprNoFVarSize, ih]

/-- **Reflexive annotation for `letE`-free closed scoped terms (`annot_refl_of_noLet_wscopedB`):**
Every `bvar`-closed `ExprNoLet` term scoped at `d` is its own valid `Rules.Annot d` annotation! -/
theorem annot_refl_of_noLet_wscopedB :
    ∀ {e : Expr .anon} {d : Nat},
      ExprNoLet e → e.wscopedB d = true → e.looseBVarsBounded 0 = true → Annot d e e := by
  have hsz : ∀ (n : Nat) (e : Expr .anon) (d : Nat), exprNoFVarSize e ≤ n →
      ExprNoLet e → e.wscopedB d = true → e.looseBVarsBounded 0 = true → Annot d e e := by
    intro n; induction n with
    | zero => intro e _ hs; cases e <;> simp [exprNoFVarSize] at hs
    | succ n ih =>
      intro e d hs hnl hws hlb
      cases e with
      | bvar _ => exact .bvar
      | sort _ => exact .sort
      | const _ _ => exact .const
      | lit _ => exact .lit
      | fvar idx ty =>
        simp only [Expr.wscopedB, Bool.and_eq_true, decide_eq_true_eq] at hws
        exact .fvar hws.1
      | app f a =>
        simp only [exprNoFVarSize] at hs
        simp only [Expr.wscopedB, Bool.and_eq_true] at hws
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
        exact .app (ih f d (by omega) hnl.1 hws.1 hlb.1) (ih a d (by omega) hnl.2 hws.2 hlb.2)
      | proj sn i s =>
        simp only [exprNoFVarSize] at hs
        simp only [Expr.wscopedB] at hws
        simp only [Expr.looseBVarsBounded] at hlb
        exact .proj (ih s d (by omega) hnl hws hlb)
      | letE _ _ _ _ => exact False.elim hnl
      | forallE ty body mb =>
        simp only [exprNoFVarSize] at hs
        simp only [Expr.wscopedB, Bool.and_eq_true] at hws
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
        have h1 := ih ty d (by omega) hnl.1 hws.1 hlb.1
        have hfvWs : (Expr.fvar d ty).wscopedB (d + 1) = true := by
          simp only [Expr.wscopedB, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨Nat.lt_succ_self d, hws.1⟩
        have hboWs : (body.instantiate1 (.fvar d ty) 0).wscopedB (d + 1) = true :=
          wscopedB_instantiate1 hfvWs 0 (wscopedB_mono (Nat.le_succ d) hws.2)
        have h2 := ih (body.instantiate1 (.fvar d ty) 0) (d + 1)
          (by rw [exprNoFVarSize_instantiate1_fvar]; omega)
          (exprNoLet_instantiate1 (v := .fvar d ty) hnl.2 trivial 0) hboWs (lbb_inst1_p rfl hlb.2)
        have habs := abstract1_instantiate1_wscoped (d := d) (ty := ty) body 0
          (Expr.WScoped.of_wscopedB hws.2) hlb.2
        have hA := Annot.forallE (mb := mb) (pw := mb.pw) h1 h2
        simpa [habs] using hA
      | lam ty body mb =>
        simp only [exprNoFVarSize] at hs
        simp only [Expr.wscopedB, Bool.and_eq_true] at hws
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
        have h1 := ih ty d (by omega) hnl.1 hws.1 hlb.1
        have hfvWs : (Expr.fvar d ty).wscopedB (d + 1) = true := by
          simp only [Expr.wscopedB, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨Nat.lt_succ_self d, hws.1⟩
        have hboWs : (body.instantiate1 (.fvar d ty) 0).wscopedB (d + 1) = true :=
          wscopedB_instantiate1 hfvWs 0 (wscopedB_mono (Nat.le_succ d) hws.2)
        have h2 := ih (body.instantiate1 (.fvar d ty) 0) (d + 1)
          (by rw [exprNoFVarSize_instantiate1_fvar]; omega)
          (exprNoLet_instantiate1 (v := .fvar d ty) hnl.2 trivial 0) hboWs (lbb_inst1_p rfl hlb.2)
        have habs := abstract1_instantiate1_wscoped (d := d) (ty := ty) body 0
          (Expr.WScoped.of_wscopedB hws.2) hlb.2
        have hA := Annot.lam (mb := mb) (pw := mb.pw) h1 h2
        simpa [habs] using hA
  intro e d hnl hws hlb
  exact hsz (exprNoFVarSize e) e d (Nat.le_refl _) hnl hws hlb

theorem constsResolve_instantiate1_p {env : Env .anon} {e v : Expr .anon} {k : Nat}
    (he : e.constsResolve env = true) (hv : v.constsResolve env = true) :
    (e.instantiate1 v k).constsResolve env = true := by
  have h := constsResolve_instantiateList [v] e k he (fun y hy => by
    rcases List.mem_singleton.mp hy with rfl; exact hv)
  simpa [Expr.instantiateList_cons, Expr.instantiateList_nil] using h

theorem constsResolve_of_instantiate1 {env : Env .anon} {v : Expr .anon} :
    ∀ {e : Expr .anon} {k : Nat},
      (e.instantiate1 v k).constsResolve env = true → e.constsResolve env = true := by
  intro e; induction e with
  | bvar _ => intro _ _; rfl
  | sort _ | const _ _ | lit _ | fvar _ _ => intro _ h; exact h
  | app _ _ ih1 ih2 | lam _ _ _ ih1 ih2 | forallE _ _ _ ih1 ih2 =>
    intro k h
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 h.1, ih2 h.2⟩
  | letE _ _ _ _ ih1 ih2 ih3 =>
    intro k h
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨⟨ih1 h.1.1, ih2 h.1.2⟩, ih3 h.2⟩
  | proj _ _ _ ih =>
    intro k h
    simp only [Expr.instantiate1, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩

theorem constsResolve_of_instantiateList {env : Env .anon} :
    ∀ {vs : List (Expr .anon)} {e : Expr .anon} {k : Nat},
      (e.instantiateList vs k).constsResolve env = true → e.constsResolve env = true
  | [], _, _, h => by rw [Expr.instantiateList_nil] at h; exact h
  | _ :: rest, e, k, h => by
    rw [Expr.instantiateList_cons] at h
    exact constsResolve_of_instantiateList (constsResolve_of_instantiate1 h)

theorem constsResolve_mkAppN_iff {env : Env .anon} :
    ∀ {f : Expr .anon} {args : List (Expr .anon)},
      (Expr.mkAppN f args).constsResolve env = true ↔
        f.constsResolve env = true ∧ ∀ a ∈ args, a.constsResolve env = true
  | f, [] => by simp [Expr.mkAppN]
  | f, a :: rest => by
    simp only [Expr.mkAppN, constsResolve_mkAppN_iff, Expr.constsResolve, Bool.and_eq_true,
      List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨⟨hf, ha⟩, hr⟩ => ⟨hf, ha, hr⟩, fun ⟨hf, ha, hr⟩ => ⟨⟨hf, ha⟩, hr⟩⟩

theorem infer_lam_shape {env : Env .anon} {g : Grade} {d : Nat}
    {ty body t : Expr .anon} {mb : BinderMeta}
    (h : Infer env g d (.lam ty body mb) t) :
    ∃ b, t = .forallE ty b mb := by
  cases h with
  | lam => exact ⟨_, rfl⟩
  | lamPW => exact ⟨_, rfl⟩

/-- **Miracle Lemma (`infer_lam_of_pwProof`):**
Any `NbEPwCert env (d + 1) bt mb.pw` uniformly certifies `Infer.lam` / `Infer.lamPW`
regardless of whether `body` is syntactically a `.lam`! -/
theorem infer_lam_of_pwProof {env : Env .anon} {d : Nat}
    {ty body s bt : Expr .anon} {u : Level} {mb : BinderMeta}
    (hty : Infer env .full d ty s) (hred : Red env d s (.sort u))
    (hbt : Infer env .full (d + 1) (body.instantiate1 (.fvar d ty) 0) bt)
    (hpw : NbEPwCert env (d + 1) bt mb.pw) :
    Infer env .full d (.lam ty body mb) (.forallE ty (bt.abstract1 d 0) mb) := by
  cases hlp : body.lamPw with
  | none =>
    rcases hpw with hts | ⟨btt, v, hi, hr, hz⟩
    · exact .lamPW (fun _ => hty) (fun _ => hred) hbt hlp hts
    · exact .lam (fun _ => hty) (fun _ => hred) hbt
        (fun _ h => by rw [hlp] at h; exact nomatch h)
        (fun _ => hi) (fun _ => hr) (fun _ => hz)
  | some pwI =>
    have hbdLam : ∃ bty bbd mb2, body = .lam bty bbd mb2 ∧ mb2.pw = pwI := by
      cases body with
      | lam bty bbd mb2 =>
        dsimp only [Expr.lamPw] at hlp; exact ⟨bty, bbd, mb2, rfl, Option.some.inj hlp⟩
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        exact nomatch hlp
    obtain ⟨bty, bbd, mb2, rfl, hmb2⟩ := hbdLam
    simp only [Expr.instantiate1] at hbt
    obtain ⟨b, rfl⟩ := infer_lam_shape hbt
    have hpwEq : mb.pw = pwI := by
      rcases hpw with hts | ⟨btt, v, hi, hr, hz⟩
      · simp only [Ix.Kernel.typeSortPW, Option.some.injEq] at hts
        exact hts.symm.trans hmb2
      · obtain ⟨_, u2, _, v2, _, _, _, _, hzv2, rfl⟩ := Ix.Kernel.Rules.Infer.forallE_inv hi
        obtain rfl := Ix.Kernel.Rules.Red.sort_eq hr
        have hzI : Level.zeronessOf (.imax u2 v2) = Level.zeronessOf v2 := rfl
        rw [hzI, hzv2, hmb2] at hz; exact hz.symm
    exact .lam (btt := .bvar 0) (v := .zero) (fun _ => hty) (fun _ => hred) hbt
      (fun pw' h => by rw [hlp] at h; obtain rfl := Option.some.inj h; exact hpwEq)
      (fun h => by rw [hlp] at h; exact nomatch h)
      (fun h => by rw [hlp] at h; exact nomatch h)
      (fun h => by rw [hlp] at h; exact nomatch h)

/-- Lifting `NbEPwCert` across `NbECheckRetRel`. -/
theorem nbEPwCert_of_checkRetRel {env : Env .anon} {d : Nat} {retE tyOut : Expr .anon} {pw : PropWhen}
    (hrel : NbECheckRetRel retE tyOut) (hcert : NbEPwCert env d retE pw) :
    NbEPwCert env d tyOut pw := by
  rcases hrel with rfl | ⟨pw', hty, hret⟩
  · exact hcert
  · cases retE with
    | forallE _ _ mbR =>
      simp only [exprForallPw, Option.some.injEq] at hret
      cases tyOut with
      | forallE _ _ mbT =>
        simp only [exprForallPw, Option.some.injEq] at hty
        have hmbEq : mbR.pw = pw := by
          rcases hcert with hts | ⟨btt, v, hi, hr, hz⟩
          · simp only [Ix.Kernel.typeSortPW, Option.some.injEq] at hts; exact hts
          · obtain ⟨_, u2, _, v2, _, _, _, _, hzv2, rfl⟩ := Ix.Kernel.Rules.Infer.forallE_inv hi
            obtain rfl := Ix.Kernel.Rules.Red.sort_eq hr
            have hzI : Level.zeronessOf (.imax u2 v2) = Level.zeronessOf v2 := rfl
            rw [hzI, hzv2] at hz; exact hz
        exact Or.inl (by show some mbT.pw = some pw; rw [hty, ← hret, hmbEq])
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        exact nomatch hty
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      exact nomatch hret

/-- What `trustedPi = true` certifies for `piE` at depth `d` and telescope position `k`:
`piE` is syntactically well-typed as a sort `u`, and if `k ≠ 0` then `zeronessOf u = lastPw`. -/
def NbETrustedPi (env : Env .anon) (d k : Nat) (piE : Expr .anon) (lastPw : PropWhen) : Prop :=
  ∃ s u, Infer env .full d piE s ∧ Red env d s (.sort u) ∧ (k ≠ 0 → Level.zeronessOf u = lastPw)

theorem nbeVerifyLeafPw_sound {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim fuel d k : Nat} {trustedPi : Bool}
    {retH expCod : HExpr .anon} {lastPw : PropWhen} {st : NbEWorkerState} {tyBody : Expr .anon}
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hdLe : d ≤ nbeLetFVarBase) (hkNe : k ≠ 0)
    (hinv : NbEWorkerInv ctxF envAt lps st) (hlim : st.taskLimit = UInt32.ofNat tLim)
    (hretOk : NbEExprOk (envAt st.taskLimit) st.lets retH)
    (hretWs : (expandLets st.lets retH.toExpr).wscopedB d = true)
    (hrel : NbECheckRetRel (expandLets st.lets retH.toExpr) tyBody)
    (htp : trustedPi = true → NbETrustedPi (envAt st.taskLimit) d k (expandLets st.lets expCod.toExpr) lastPw) :
    let r := nbeVerifyLeafPw fuel taskCtx d trustedPi retH expCod lastPw st
    NbEWorkerInv ctxF envAt lps r.2 ∧ NbERedStep st r.2 ∧
    (r.1 = true → NbEPwCert (envAt st.taskLimit) d tyBody lastPw) := by
  unfold nbeVerifyLeafPw
  by_cases hc : (trustedPi && hexprEqFO retH expCod) = true
  · rw [ite_eq_left hc]; dsimp only
    obtain ⟨htpT, heq0⟩ := (Bool.and_eq_true _ _).mp hc
    have heq := hexprEqFO_toExpr heq0
    obtain ⟨s, u, hinf, hred, hpw⟩ := htp htpT
    refine ⟨hinv, .refl _, fun _ => nbEPwCert_of_checkRetRel hrel ?_⟩
    exact Or.inr ⟨s, u, by rw [heq]; exact hinf.toIO, hred, hpw hkNe⟩
  · rw [ite_eq_right hc]; dsimp only
    have hts := nbeTypeSortPW_sound (fuel := fuel) htl htc hdLe hinv hlim hretOk hretWs
    cases hr : nbeTypeSortPW fuel taskCtx d retH st with
    | mk pwOpt st1 =>
      rw [hr] at hts; dsimp only at hts ⊢
      cases pwOpt with
      | none => exact ⟨hts.1, hts.2.1, fun h => nomatch h⟩
      | some pw =>
        dsimp only
        refine ⟨hts.1, hts.2.1, fun h => ?_⟩
        have hpwEq : pw = lastPw := beq_iff_eq.mp (pwEqFO_eq pw lastPw ▸ h)
        exact nbEPwCert_of_checkRetRel hrel (hpwEq ▸ hts.2.2 pw rfl)

/-! ## Section 2: Pre-Annotated Checker Mutual Soundness (`nbePreAnn_sound`) -/

/-- Pre-annotated input well-formedness: `e.Wf`, `letsBelow`, `fvar` leaf types resolved,
and when `chkRes = false` the whole term already has `constsResolve = true`. -/
def NbEPreInOk (env : Env .anon) (lets : NbELetStore) (chkRes : Bool) (e : HExpr .anon) : Prop :=
  e.Wf ∧ e.toExpr.letsBelow lets.count.toNat ∧
  (chkRes = false → (expandLets lets e.toExpr).constsResolve env = true) ∧
  NbEFVarTypesRes env (expandLets lets e.toExpr)

theorem NbEPreInOk.of_exprOk {env : Env .anon} {lets : NbELetStore} {chkRes : Bool}
    {e : HExpr .anon} (h : NbEExprOk env lets e) : NbEPreInOk env lets chkRes e :=
  ⟨h.1, h.2.1, fun _ => h.2.2, nbEFVarTypesRes_of_constsResolve h.2.2⟩

private theorem nat_lt_of_blt_p {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private theorem hExprAsForall?_eq_some_p {e : HExpr .anon} {p : HBinderParts .anon}
    (h : hExprAsForall? e = some p) : ∃ hh mm, e = .forallE hh mm p.ty p.body p.bmeta := by
  cases e with
  | forallE hh mm ty body mb =>
    dsimp only [hExprAsForall?] at h; obtain rfl := Option.some.inj h; exact ⟨hh, mm, rfl⟩
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
  | lam _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact nomatch h

private theorem hExprAsSort?_eq_some_p {e : HExpr .anon} {u : Level}
    (h : hExprAsSort? e = some u) : e.toExpr = .sort u := by
  cases e with
  | sort _ _ v => dsimp only [hExprAsSort?] at h; obtain rfl := Option.some.inj h; rfl
  | bvar _ _ _ | fvar _ _ _ _ | const _ _ _ _ | app _ _ _ _ | lam _ _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact nomatch h

private theorem hExprAsConst?_eq_some_p {e : HExpr .anon} {hd : HConstHead .anon}
    (h : hExprAsConst? e = some hd) : e.toExpr = .const hd.name hd.levels := by
  cases e with
  | const _ _ n us => dsimp only [hExprAsConst?] at h; obtain rfl := Option.some.inj h; rfl
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | app _ _ _ _ | lam _ _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact nomatch h

private theorem expandLets_instList_closed_p {env : Env .anon} {lps : List LevelParam}
    {lts : NbELetStore} (hli : NbELetInv env lps lts) {vs : List (HExpr .anon)}
    (hvs : ∀ v ∈ vs, v.toExpr.letsBelow lts.count.toNat ∧ v.toExpr.bvarBound = 0)
    (e : Expr .anon) (k : Nat) :
    expandLets lts (e.instantiateList (vs.map HExpr.toExpr) k) =
      (expandLets lts e).instantiateList (vs.map (fun v => expandLets lts v.toExpr)) k := by
  rw [expandLets_instantiateList hli (fun y hy => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    exact ⟨expandLets_bvarBound_zero hli (hvs v hv).1 (hvs v hv).2, (hvs v hv).2⟩), List.map_map]; rfl

private theorem instantiate1_of_bvarBound_le_p {v : Expr .anon} :
    ∀ {e : Expr .anon} {k : Nat}, e.bvarBound ≤ k → e.instantiate1 v k = e := by
  intro e; induction e with
  | bvar i =>
    intro k h; simp only [Expr.bvarBound] at h
    unfold Expr.instantiate1
    have h1 : i ≠ k := by omega
    have h2 : ¬ i > k := by omega
    simp [h1, h2]
  | sort _ | const _ _ | lit _ | fvar _ _ => intro _ _; rfl
  | app _ _ ih1 ih2 =>
    intro k h; simp only [Expr.bvarBound, Nat.max_le] at h
    simp only [Expr.instantiate1, ih1 h.1, ih2 h.2]
  | lam _ body _ ih1 ih2 | forallE _ body _ ih1 ih2 =>
    intro k h; simp only [Expr.bvarBound, Nat.max_le] at h
    have h2 : body.bvarBound ≤ k + 1 := by omega
    simp only [Expr.instantiate1, ih1 h.1, ih2 h2]
  | letE _ _ body _ ih1 ih2 ih3 =>
    intro k h; simp only [Expr.bvarBound, Nat.max_le] at h
    have h3 : body.bvarBound ≤ k + 1 := by omega
    simp only [Expr.instantiate1, ih1 h.1.1, ih2 h.1.2, ih3 h3]
  | proj _ _ _ ih => intro k h; simp only [Expr.instantiate1, ih h]

private theorem instantiateList_of_bvarBound_zero_p {vs : List (Expr .anon)} :
    ∀ (e : Expr .anon) (k : Nat), e.bvarBound = 0 → e.instantiateList vs k = e := by
  intro e k h0
  induction vs generalizing k with
  | nil => rw [Expr.instantiateList_nil]
  | cons v rest ih =>
    rw [Expr.instantiateList_cons, ih (k + 1)]
    exact instantiate1_of_bvarBound_le_p (by omega)

private theorem abstractRange_eq_self_p {d k : Nat} (e : Expr .anon) (c : Nat)
    (h : fvarBoundDeep e ≤ d) : e.abstractRange d k c = e :=
  abstractRange_eq_self (fvarsBelow_of_fvarRange_le (Nat.le_trans (fvarRange_le_fvarBoundDeep e) h))

private theorem fvarBoundDeep_le_of_fvarBoundLe_p {e : HExpr .anon} {k : Nat}
    (he : e.Wf) (h : HExpr.fvarBoundLe k e = true) : fvarBoundDeep e.toExpr ≤ k := by
  rw [← he.fvarBound_eq]
  unfold HExpr.fvarBoundLe at h; dsimp only at h
  by_cases h0 : Nat.beq e.fvarBound 0 = true
  · have := Nat.eq_of_beq_eq_true h0; omega
  · rw [ite_eq_right h0] at h; exact Nat.le_of_ble_eq_true h

private theorem hCollectAppSpineAcc_preInOk {env : Env .anon} {lts : NbELetStore} {chkRes : Bool} :
    ∀ {e : HExpr .anon} {acc : List (HExpr .anon)},
      NbEPreInOk env lts chkRes e → (∀ a ∈ acc, NbEPreInOk env lts chkRes a) →
      NbEPreInOk env lts chkRes (hCollectAppSpineAcc e acc).fn ∧
      ∀ a ∈ (hCollectAppSpineAcc e acc).args, NbEPreInOk env lts chkRes a
  | .app _ _ f a, acc, he, hacc => by
    unfold hCollectAppSpineAcc
    obtain ⟨hw, hb, hcr, hfvr⟩ := he
    obtain ⟨hfW, haW⟩ := hw.inv_app
    simp only [HExpr.toExpr, Expr.letsBelow] at hb
    have hcr' : chkRes = false →
        (expandLets lts f.toExpr).constsResolve env = true ∧
        (expandLets lts a.toExpr).constsResolve env = true := fun h => by
      have h0 := hcr h; rw [HExpr.toExpr, expandLets_app, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0
    have hfvr' : NbEFVarTypesRes env (expandLets lts f.toExpr) ∧
        NbEFVarTypesRes env (expandLets lts a.toExpr) :=
      ⟨fun l hl => hfvr l (by rw [HExpr.toExpr, expandLets_app]; simp [Expr.fvarLeaves, hl]),
       fun l hl => hfvr l (by rw [HExpr.toExpr, expandLets_app]; simp [Expr.fvarLeaves, hl])⟩
    exact hCollectAppSpineAcc_preInOk ⟨hfW, hb.1, fun h => (hcr' h).1, hfvr'.1⟩ (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hm
      · exact ⟨haW, hb.2, fun h => (hcr' h).2, hfvr'.2⟩
      · exact hacc x hm)
  | .bvar _ _ _, _, he, hacc | .fvar _ _ _ _, _, he, hacc | .sort _ _ _, _, he, hacc
  | .const _ _ _ _, _, he, hacc | .lam _ _ _ _ _, _, he, hacc | .forallE _ _ _ _ _, _, he, hacc
  | .letE _ _ _ _ _ _, _, he, hacc | .lit _ _ _, _, he, hacc | .proj _ _ _ _ _, _, he, hacc =>
    ⟨he, hacc⟩

private theorem nbEFrame_open_binder {d : Nat} {ty body : Expr .anon}
    (hws : ty.WScoped d ∧ body.WScoped d)
    (hlb : ty.looseBVarsBounded 0 = true ∧ body.looseBVarsBounded 1 = true)
    (hlT : ty.LeavesBounded) (hlB : body.LeavesBounded) :
    NbEFrame d ty ∧ NbEFrame (d + 1) (.fvar d ty) ∧
    NbEFrame (d + 1) (body.instantiate1 (.fvar d ty) 0) := by
  have hfrT : NbEFrame d ty := ⟨hws.1, hlb.1, hlT⟩
  have hfv : NbEFrame (d + 1) (.fvar d ty) :=
    ⟨by simp only [Expr.WScoped]; exact ⟨Nat.lt_succ_self d, hws.1⟩, rfl, fun l h => by
      simp only [Expr.fvarLeaves, List.mem_cons] at h
      rcases h with rfl | hm; exact hlb.1; exact hlT l hm⟩
  have hbo : NbEFrame (d + 1) (body.instantiate1 (.fvar d ty) 0) :=
    ⟨Expr.WScoped.instantiate1_gen hfv.1 0
       (Expr.WScoped.of_wscopedB (wscopedB_mono (Nat.le_succ d) (Expr.WScoped.to_wscopedB hws.2))),
     lbb_inst1_p rfl hlb.2, fun l h => by
       rcases Expr.fvarLeaves_instantiate1 body 0 h with h1 | h2
       · exact hlB l h1
       · exact hfv.2.2 l h2⟩
  exact ⟨hfrT, hfv, hbo⟩

private theorem nbEFrame_lam_inv {d : Nat} {ty body : Expr .anon} {mb : BinderMeta}
    (h : NbEFrame d (.lam ty body mb)) :
    NbEFrame d ty ∧ NbEFrame (d + 1) (.fvar d ty) ∧
    NbEFrame (d + 1) (body.instantiate1 (.fvar d ty) 0) := by
  obtain ⟨hw, hlb, hl⟩ := h
  simp only [Expr.WScoped] at hw
  simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
  exact nbEFrame_open_binder hw hlb
    (fun l h => hl l (by simp [Expr.fvarLeaves, h]))
    (fun l h => hl l (by simp [Expr.fvarLeaves, h]))

private theorem nbEFrame_forallE_inv {d : Nat} {ty body : Expr .anon} {mb : BinderMeta}
    (h : NbEFrame d (.forallE ty body mb)) :
    NbEFrame d ty ∧ NbEFrame (d + 1) (.fvar d ty) ∧
    NbEFrame (d + 1) (body.instantiate1 (.fvar d ty) 0) := by
  obtain ⟨hw, hlb, hl⟩ := h
  simp only [Expr.WScoped] at hw
  simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
  exact nbEFrame_open_binder hw hlb
    (fun l h => hl l (by simp [Expr.fvarLeaves, h]))
    (fun l h => hl l (by simp [Expr.fvarLeaves, h]))

/-- Master mutual soundness bundle for all 8 Section 1 pre-annotated functions in `NbE.lean`. -/
structure NbEPreAnnSound (ctxF taskCtx : FinalHEnv .anon) (envAt : UInt32 → Env .anon)
    (lps : List LevelParam) (tLim fuel : Nat) : Prop where
  checkPreAnn :
    ∀ chkRes trustedPi d e expTy st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEPreInOk (envAt st.taskLimit) st.lets chkRes e →
      NbEFrame d (expandLets st.lets e.toExpr) →
      NbEExprOk (envAt st.taskLimit) st.lets expTy →
      NbEFrame d (expandLets st.lets expTy.toExpr) →
      (trustedPi = true → NbETrustedPi (envAt st.taskLimit) d 0 (expandLets st.lets expTy.toExpr) .never) →
      (∀ retTy st', nbeCheckPreAnn fuel taskCtx tLim chkRes trustedPi d e expTy st = .ok retTy st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (expandLets st.lets e.toExpr).constsResolve (envAt st.taskLimit) = true ∧
        NbEExprOk (envAt st.taskLimit) st.lets retTy ∧
        NbEFrame d (expandLets st.lets retTy.toExpr) ∧
        ∃ tyOut, Infer (envAt st.taskLimit) .full d (expandLets st.lets e.toExpr) tyOut ∧
          DefEq (envAt st.taskLimit) d tyOut (expandLets st.lets expTy.toExpr) ∧
          NbECheckRetRel (expandLets st.lets retTy.toExpr) tyOut) ∧
      (∀ st', nbeCheckPreAnn fuel taskCtx tLim chkRes trustedPi d e expTy st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  checkPreAnnLamTele :
    ∀ chkRes trustedPi baseDepth k lamE piE fvsRev lastPw st, baseDepth + k ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      lamE.Wf → lamE.toExpr.letsBelow st.lets.count.toNat →
      piE.Wf → piE.toExpr.letsBelow st.lets.count.toNat →
      (∀ s ∈ fvsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
        NbEFrame (baseDepth + k) (expandLets st.lets s.toExpr) ∧ s.toExpr.bvarBound = 0) →
      let fvsExp := fvsRev.map (fun s => expandLets st.lets s.toExpr)
      let lamOpenE := (expandLets st.lets lamE.toExpr).instantiateList fvsExp 0
      let piOpenE  := (expandLets st.lets piE.toExpr).instantiateList fvsExp 0
      NbEFrame (baseDepth + k) lamOpenE →
      (chkRes = false → lamOpenE.constsResolve (envAt st.taskLimit) = true) →
      NbEFVarTypesRes (envAt st.taskLimit) lamOpenE →
      NbEFrame (baseDepth + k) piOpenE →
      piOpenE.constsResolve (envAt st.taskLimit) = true →
      (trustedPi = true → NbETrustedPi (envAt st.taskLimit) (baseDepth + k) k piOpenE lastPw) →
      (∀ retTy st', nbeCheckPreAnnLamTele fuel taskCtx tLim chkRes trustedPi baseDepth k lamE piE fvsRev lastPw st = .ok retTy st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        lamOpenE.constsResolve (envAt st.taskLimit) = true ∧
        ∃ tyOut, Infer (envAt st.taskLimit) .full (baseDepth + k) lamOpenE tyOut ∧
          DefEq (envAt st.taskLimit) (baseDepth + k) tyOut piOpenE ∧
          (k ≠ 0 → NbEPwCert (envAt st.taskLimit) (baseDepth + k) tyOut lastPw)) ∧
      (∀ st', nbeCheckPreAnnLamTele fuel taskCtx tLim chkRes trustedPi baseDepth k lamE piE fvsRev lastPw st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  checkPreAnnAppSpine :
    ∀ chkRes d fnE tySpine cSubsRev args expTy st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets tySpine →
      (∀ s ∈ cSubsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
        NbEFrame d (expandLets st.lets s.toExpr) ∧ s.toExpr.bvarBound = 0) →
      (∀ a ∈ args, NbEPreInOk (envAt st.taskLimit) st.lets chkRes a ∧
        NbEFrame d (expandLets st.lets a.toExpr)) →
      NbEExprOk (envAt st.taskLimit) st.lets expTy →
      NbEFrame d (expandLets st.lets expTy.toExpr) →
      NbEFrame d fnE →
      Infer (envAt st.taskLimit) .full d fnE
        ((expandLets st.lets tySpine.toExpr).instantiateList
          (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0) →
      (∀ retTy st', nbeCheckPreAnnAppSpine fuel taskCtx tLim chkRes d tySpine cSubsRev args expTy st = .ok retTy st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (∀ a ∈ args, (expandLets st.lets a.toExpr).constsResolve (envAt st.taskLimit) = true) ∧
        NbEExprOk (envAt st.taskLimit) st.lets retTy ∧
        NbEFrame d (expandLets st.lets retTy.toExpr) ∧
        ∃ tyOut, Infer (envAt st.taskLimit) .full d
            (Expr.mkAppN fnE (args.map (fun a => expandLets st.lets a.toExpr))) tyOut ∧
          DefEq (envAt st.taskLimit) d tyOut (expandLets st.lets expTy.toExpr) ∧
          NbECheckRetRel (expandLets st.lets retTy.toExpr) tyOut) ∧
      (∀ st', nbeCheckPreAnnAppSpine fuel taskCtx tLim chkRes d tySpine cSubsRev args expTy st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  inferPreAnn :
    ∀ chkRes d e st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEPreInOk (envAt st.taskLimit) st.lets chkRes e →
      NbEFrame d (expandLets st.lets e.toExpr) →
      (∀ out st', nbeInferPreAnn fuel taskCtx tLim chkRes d e st = .ok out st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (expandLets st.lets e.toExpr).constsResolve (envAt st.taskLimit) = true ∧
        NbEExprOk (envAt st.taskLimit) st.lets out ∧
        NbEFrame d (expandLets st.lets out.toExpr) ∧
        Infer (envAt st.taskLimit) .full d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
      (∀ st', nbeInferPreAnn fuel taskCtx tLim chkRes d e st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  inferPreAnnStep :
    ∀ chkRes d e st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEPreInOk (envAt st.taskLimit) st.lets chkRes e →
      NbEFrame d (expandLets st.lets e.toExpr) →
      (∀ out st', nbeInferPreAnnStep fuel taskCtx tLim chkRes d e st = .ok out st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (expandLets st.lets e.toExpr).constsResolve (envAt st.taskLimit) = true ∧
        NbEExprOk (envAt st.taskLimit) st.lets out ∧
        NbEFrame d (expandLets st.lets out.toExpr) ∧
        Infer (envAt st.taskLimit) .full d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
      (∀ st', nbeInferPreAnnStep fuel taskCtx tLim chkRes d e st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  inferPreAnnAppSpine :
    ∀ chkRes d fnE tySpine cSubsRev args st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets tySpine →
      (∀ s ∈ cSubsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
        NbEFrame d (expandLets st.lets s.toExpr) ∧ s.toExpr.bvarBound = 0) →
      (∀ a ∈ args, NbEPreInOk (envAt st.taskLimit) st.lets chkRes a ∧
        NbEFrame d (expandLets st.lets a.toExpr)) →
      NbEFrame d fnE →
      Infer (envAt st.taskLimit) .full d fnE
        ((expandLets st.lets tySpine.toExpr).instantiateList
          (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0) →
      (∀ out st', nbeInferPreAnnAppSpine fuel taskCtx tLim chkRes d tySpine cSubsRev args st = .ok out st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (∀ a ∈ args, (expandLets st.lets a.toExpr).constsResolve (envAt st.taskLimit) = true) ∧
        NbEExprOk (envAt st.taskLimit) st.lets out ∧
        NbEFrame d (expandLets st.lets out.toExpr) ∧
        Infer (envAt st.taskLimit) .full d
          (Expr.mkAppN fnE (args.map (fun a => expandLets st.lets a.toExpr)))
          (expandLets st.lets out.toExpr)) ∧
      (∀ st', nbeInferPreAnnAppSpine fuel taskCtx tLim chkRes d tySpine cSubsRev args st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  inferPreAnnForallTele :
    ∀ chkRes d e fvsRev st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      e.Wf → e.toExpr.letsBelow st.lets.count.toNat →
      (∀ s ∈ fvsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
        NbEFrame d (expandLets st.lets s.toExpr) ∧ s.toExpr.bvarBound = 0) →
      let eOpen := (expandLets st.lets e.toExpr).instantiateList
        (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0
      NbEFrame d eOpen →
      (chkRes = false → eOpen.constsResolve (envAt st.taskLimit) = true) →
      NbEFVarTypesRes (envAt st.taskLimit) eOpen →
      (∀ u pw st', nbeInferPreAnnForallTele fuel taskCtx tLim chkRes d e fvsRev st = .ok u pw st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        pw = Level.zeronessOf u ∧
        eOpen.constsResolve (envAt st.taskLimit) = true ∧
        ∃ sb, Infer (envAt st.taskLimit) .full d eOpen sb ∧ Red (envAt st.taskLimit) d sb (.sort u)) ∧
      (∀ st', nbeInferPreAnnForallTele fuel taskCtx tLim chkRes d e fvsRev st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')
  inferPreAnnLamTele :
    ∀ chkRes baseDepth k e fvsRev st, baseDepth + k ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      e.Wf → hHasNoLetFVar e = true →
      (∀ s ∈ fvsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
        NbEFrame (baseDepth + k) (expandLets st.lets s.toExpr) ∧ s.toExpr.bvarBound = 0) →
      fvsRev.length = k →
      Ix.Kernel.IsFvarChain baseDepth (fvsRev.map (fun s => expandLets st.lets s.toExpr)) →
      e.toExpr.wscopedB baseDepth = true → e.toExpr.bvarBound ≤ k →
      let eOpen := e.toExpr.instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0
      NbEFrame (baseDepth + k) eOpen →
      (chkRes = false → eOpen.constsResolve (envAt st.taskLimit) = true) →
      NbEFVarTypesRes (envAt st.taskLimit) eOpen →
      (∀ res st', nbeInferPreAnnLamTele fuel taskCtx tLim chkRes baseDepth k e fvsRev st = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        e.toExpr.constsResolve (envAt st.taskLimit) = true ∧
        NbEExprOk (envAt st.taskLimit) st.lets res ∧
        (expandLets st.lets res.toExpr).wscopedB baseDepth = true ∧
        ∃ rawTy, Infer (envAt st.taskLimit) .full (baseDepth + k) eOpen rawTy ∧
          expandLets st.lets res.toExpr = rawTy.abstractRange baseDepth k 0) ∧
      (∀ st', nbeInferPreAnnLamTele fuel taskCtx tLim chkRes baseDepth k e fvsRev st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st')

section PreAnnSteps

variable {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
  {lps : List LevelParam} {tLim fuel : Nat}

private theorem nbePreAnn_zero : NbEPreAnnSound ctxF taskCtx envAt lps tLim 0 where
  checkPreAnn := fun _ _ _ _ _ _ _ hi _ _ _ _ _ _ =>
    ⟨(fun _ _ h => nomatch h), fun _ h => by cases h; exact ⟨hi, .refl _⟩⟩
  checkPreAnnLamTele := fun _ _ _ _ _ _ _ _ _ _ hi _ _ _ _ _ _ _ _ _ _ _ _ =>
    ⟨(fun _ _ h => nomatch h), fun _ h => by cases h; exact ⟨hi, .refl _⟩⟩
  checkPreAnnAppSpine := fun _ _ _ _ _ _ _ _ _ hi _ _ _ _ _ _ _ _ =>
    ⟨(fun _ _ h => nomatch h), fun _ h => by cases h; exact ⟨hi, .refl _⟩⟩
  inferPreAnn := fun _ _ _ _ _ hi _ _ _ =>
    ⟨(fun _ _ h => nomatch h), fun _ h => by cases h; exact ⟨hi, .refl _⟩⟩
  inferPreAnnStep := fun _ _ _ _ _ hi _ _ _ =>
    ⟨(fun _ _ h => nomatch h), fun _ h => by cases h; exact ⟨hi, .refl _⟩⟩
  inferPreAnnAppSpine := fun _ _ _ _ _ _ _ _ hi _ _ _ _ _ _ =>
    ⟨(fun _ _ h => nomatch h), fun _ h => by cases h; exact ⟨hi, .refl _⟩⟩
  inferPreAnnForallTele := fun _ _ _ _ _ _ hi _ _ _ _ _ _ _ =>
    ⟨(fun _ _ _ h => nomatch h), fun _ h => by cases h; exact ⟨hi, .refl _⟩⟩
  inferPreAnnLamTele := fun _ _ _ _ _ _ _ hi _ _ _ _ _ _ _ _ _ _ _ =>
    ⟨(fun _ _ h => nomatch h), fun _ h => by cases h; exact ⟨hi, .refl _⟩⟩

/-! ### 1. `nbeCheckPreAnn` -/

private theorem nbeCheckPreAnn_succ (ctx : FinalHEnv .anon) (tLim : Nat) (chkRes trustedPi : Bool)
    (depth : Nat) (e expTy : HExpr .anon) (st : NbEWorkerState) :
    nbeCheckPreAnn (fuel + 1) ctx tLim chkRes trustedPi depth e expTy st =
    match e with
    | .lam _ _ _ _ lBm =>
      match expTy with
      | .forallE _ _ _ _ pBm =>
        if pwEqFO lBm.pw pBm.pw then
          match nbeCheckPreAnnLamTele fuel ctx tLim chkRes trustedPi depth 0 e expTy [] .never st with
          | .ok _ st1 => .ok expTy st1
          | .err st1 => .err st1
        else
          match nbeInferPreAnn fuel ctx tLim chkRes depth e st with
          | .err st1 => .err st1
          | .ok bt st1 =>
            if hexprEqFO bt expTy then .ok bt st1
            else
              match nbeDefEq fuel ctx depth true bt expTy st1 with
              | .ok true st2 => .ok bt st2
              | .ok false st2 => .err st2
              | .err st2 => .err st2
      | _ =>
        match nbeWhnf fuel ctx depth expTy st with
        | .err st1 => .err st1
        | .ok wExp st1 =>
          match wExp with
          | .forallE _ _ _ _ pBm =>
            if pwEqFO lBm.pw pBm.pw then
              match nbeCheckPreAnnLamTele fuel ctx tLim chkRes false depth 0 e wExp [] .never st1 with
              | .ok _ st2 => .ok wExp st2
              | .err st2 => .err st2
            else
              match nbeInferPreAnn fuel ctx tLim chkRes depth e st1 with
              | .err st2 => .err st2
              | .ok bt st2 =>
                if hexprEqFO bt wExp then .ok bt st2
                else
                  match nbeDefEq fuel ctx depth true bt wExp st2 with
                  | .ok true st3 => .ok bt st3
                  | .ok false st3 => .err st3
                  | .err st3 => .err st3
          | _ =>
            match nbeInferPreAnn fuel ctx tLim chkRes depth e st1 with
            | .err st2 => .err st2
            | .ok bt st2 =>
              if hexprEqFO bt wExp then .ok bt st2
              else
                match nbeDefEq fuel ctx depth true bt wExp st2 with
                | .ok true st3 => .ok bt st3
                | .ok false st3 => .err st3
                | .err st3 => .err st3
    | .app _ _ _ _ =>
      let k := HExpr.fvarBound e
      let crossHit : Option (HExpr .anon) :=
        if hHasNoLetFVar e && Nat.ble k depth then
          st.inferC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
        else none
      match crossHit with
      | some bt =>
        if hexprEqFO bt expTy then .ok bt st
        else
          match nbeDefEq fuel ctx depth true bt expTy st with
          | .ok true st1 => .ok bt st1
          | .ok false st1 => .err st1
          | .err st1 => .err st1
      | none =>
        let sp := hCollectAppSpineAcc e []
        match nbeInferPreAnn fuel ctx tLim chkRes depth sp.fn st with
        | .err st1 => .err st1
        | .ok tf st1 =>
          nbeCheckPreAnnAppSpine fuel ctx tLim chkRes depth tf [] sp.args expTy st1
    | _ =>
      match nbeInferPreAnn fuel ctx tLim chkRes depth e st with
      | .err st1 => .err st1
      | .ok bt st1 =>
        if hexprEqFO bt expTy then .ok bt st1
        else
          match nbeDefEq fuel ctx depth true bt expTy st1 with
          | .ok true st2 => .ok bt st2
          | .ok false st2 => .err st2
          | .err st2 => .err st2 := rfl

private theorem nbeCheckPreAnn_inferFallback
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbEPreAnnSound ctxF taskCtx envAt lps tLim fuel)
    {chkRes : Bool} {d : Nat} {e target : HExpr .anon} {st : NbEWorkerState}
    (hdLe : d ≤ nbeLetFVarBase)
    (hinv : NbEWorkerInv ctxF envAt lps st) (hlim : st.taskLimit = UInt32.ofNat tLim)
    (he : NbEPreInOk (envAt st.taskLimit) st.lets chkRes e)
    (hfrE : NbEFrame d (expandLets st.lets e.toExpr))
    (htOk : NbEExprOk (envAt st.taskLimit) st.lets target)
    (hfrT : NbEFrame d (expandLets st.lets target.toExpr)) :
    let body : NbEExprRes :=
      match nbeInferPreAnn fuel taskCtx tLim chkRes d e st with
      | .err st1 => .err st1
      | .ok bt st1 =>
        if hexprEqFO bt target then .ok bt st1
        else
          match nbeDefEq fuel taskCtx d true bt target st1 with
          | .ok true st2 => .ok bt st2
          | .ok false st2 => .err st2
          | .err st2 => .err st2
    (∀ retTy st', body = .ok retTy st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      (expandLets st.lets e.toExpr).constsResolve (envAt st.taskLimit) = true ∧
      NbEExprOk (envAt st.taskLimit) st.lets retTy ∧
      NbEFrame d (expandLets st.lets retTy.toExpr) ∧
      ∃ tyOut, Infer (envAt st.taskLimit) .full d (expandLets st.lets e.toExpr) tyOut ∧
        DefEq (envAt st.taskLimit) d tyOut (expandLets st.lets target.toExpr) ∧
        NbECheckRetRel (expandLets st.lets retTy.toExpr) tyOut) ∧
    (∀ st', body = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  dsimp only
  have hinf := ih.inferPreAnn chkRes d e st hdLe hinv hlim he hfrE
  cases hr1 : nbeInferPreAnn fuel taskCtx tLim chkRes d e st with
  | err st1 =>
    dsimp only; obtain ⟨hi1, hs1⟩ := hinf.2 st1 hr1
    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
  | ok bt st1 =>
    dsimp only; obtain ⟨hi1, hs1, hcrE, hbtOk, hfrBt, hinfBt⟩ := hinf.1 bt st1 hr1
    by_cases heq : hexprEqFO bt target = true
    · rw [ite_eq_left heq]
      have hto := hexprEqFO_toExpr heq
      exact ⟨fun retTy st' h => by
        obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
        exact ⟨hi1, hs1, hcrE, hbtOk, hfrBt, expandLets st.lets bt.toExpr, hinfBt,
          by rw [hto]; exact .refl, Or.inl rfl⟩,
        fun _ h => nomatch h⟩
    · rw [ite_eq_right heq]
      have hde := nbeDefEq_sound (fuel := fuel) (useCache := true) htl htc hdLe hi1 (hs1.limEq.trans hlim)
        (hs1.limEq ▸ hs1.letsEq ▸ hbtOk) (hs1.limEq ▸ hs1.letsEq ▸ htOk)
        (hs1.letsEq ▸ nbEFrame_wscopedB hfrBt) (hs1.letsEq ▸ nbEFrame_wscopedB hfrT)
      cases hr2 : nbeDefEq fuel taskCtx d true bt target st1 with
      | err st2 =>
        dsimp only; obtain ⟨hi2, hs2⟩ := hde.2 st2 hr2
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs1.trans hs2⟩⟩
      | ok b st2 =>
        obtain ⟨hi2, hs2, hdeq0⟩ := hde.1 b st2 hr2
        cases b with
        | false =>
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs1.trans hs2⟩⟩
        | true =>
          exact ⟨fun retTy st' h => by
            obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
            exact ⟨hi2, hs1.trans hs2, hcrE, hbtOk, hfrBt, expandLets st.lets bt.toExpr, hinfBt,
              hs1.limEq ▸ hs1.letsEq ▸ hdeq0 rfl, Or.inl rfl⟩,
            fun _ h => nomatch h⟩

private theorem step_nbeCheckPreAnn
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbEPreAnnSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ chkRes trustedPi d e expTy st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEPreInOk (envAt st.taskLimit) st.lets chkRes e →
      NbEFrame d (expandLets st.lets e.toExpr) →
      NbEExprOk (envAt st.taskLimit) st.lets expTy →
      NbEFrame d (expandLets st.lets expTy.toExpr) →
      (trustedPi = true → NbETrustedPi (envAt st.taskLimit) d 0 (expandLets st.lets expTy.toExpr) .never) →
      (∀ retTy st', nbeCheckPreAnn (fuel + 1) taskCtx tLim chkRes trustedPi d e expTy st = .ok retTy st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (expandLets st.lets e.toExpr).constsResolve (envAt st.taskLimit) = true ∧
        NbEExprOk (envAt st.taskLimit) st.lets retTy ∧
        NbEFrame d (expandLets st.lets retTy.toExpr) ∧
        ∃ tyOut, Infer (envAt st.taskLimit) .full d (expandLets st.lets e.toExpr) tyOut ∧
          DefEq (envAt st.taskLimit) d tyOut (expandLets st.lets expTy.toExpr) ∧
          NbECheckRetRel (expandLets st.lets retTy.toExpr) tyOut) ∧
      (∀ st', nbeCheckPreAnn (fuel + 1) taskCtx tLim chkRes trustedPi d e expTy st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro chkRes trustedPi d e expTy st hdLe hinv hlim he hfrE hexpOk hfrExp htp
  have htc' := htc st hlim
  rw [nbeCheckPreAnn_succ]; dsimp only
  cases e with
  | lam hh mm lDom lBody lBm =>
    dsimp only
    -- Helper for the non-forallE expTy path (whnf expTy -> wExp)
    have hwhnfBranch :
        let body : NbEExprRes :=
          match nbeWhnf fuel taskCtx d expTy st with
          | .err st1 => .err st1
          | .ok wExp st1 =>
            match wExp with
            | .forallE _ _ _ _ pBm =>
              if pwEqFO lBm.pw pBm.pw then
                match nbeCheckPreAnnLamTele fuel taskCtx tLim chkRes false d 0
                    (.lam hh mm lDom lBody lBm) wExp [] .never st1 with
                | .ok _ st2 => .ok wExp st2
                | .err st2 => .err st2
              else
                match nbeInferPreAnn fuel taskCtx tLim chkRes d (.lam hh mm lDom lBody lBm) st1 with
                | .err st2 => .err st2
                | .ok bt st2 =>
                  if hexprEqFO bt wExp then .ok bt st2
                  else
                    match nbeDefEq fuel taskCtx d true bt wExp st2 with
                    | .ok true st3 => .ok bt st3
                    | .ok false st3 => .err st3
                    | .err st3 => .err st3
            | _ =>
              match nbeInferPreAnn fuel taskCtx tLim chkRes d (.lam hh mm lDom lBody lBm) st1 with
              | .err st2 => .err st2
              | .ok bt st2 =>
                if hexprEqFO bt wExp then .ok bt st2
                else
                  match nbeDefEq fuel taskCtx d true bt wExp st2 with
                  | .ok true st3 => .ok bt st3
                  | .ok false st3 => .err st3
                  | .err st3 => .err st3
        (∀ retTy st', body = .ok retTy st' →
          NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
          (expandLets st.lets (HExpr.lam hh mm lDom lBody lBm).toExpr).constsResolve (envAt st.taskLimit) = true ∧
          NbEExprOk (envAt st.taskLimit) st.lets retTy ∧
          NbEFrame d (expandLets st.lets retTy.toExpr) ∧
          ∃ tyOut, Infer (envAt st.taskLimit) .full d
              (expandLets st.lets (HExpr.lam hh mm lDom lBody lBm).toExpr) tyOut ∧
            DefEq (envAt st.taskLimit) d tyOut (expandLets st.lets expTy.toExpr) ∧
            NbECheckRetRel (expandLets st.lets retTy.toExpr) tyOut) ∧
        (∀ st', body = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
      dsimp only
      have hw := nbeWhnf_sound (fuel := fuel) htl htc hdLe hinv hlim hexpOk (nbEFrame_wscopedB hfrExp)
      cases hr1 : nbeWhnf fuel taskCtx d expTy st with
      | err st1 =>
        dsimp only; obtain ⟨hi1, hs1⟩ := hw.2 st1 hr1
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
      | ok wExp st1 =>
        dsimp only; obtain ⟨hi1, hs1, hwOk, _, hredW⟩ := hw.1 wExp st1 hr1
        have hfrW : NbEFrame d (expandLets st.lets wExp.toExpr) := (rules_red_fl htc'.envWF hredW hfrExp).1
        have hfb := nbeCheckPreAnn_inferFallback htl htc ih hdLe hi1 (hs1.limEq.trans hlim)
          (hs1.limEq ▸ hs1.letsEq ▸ he) (hs1.letsEq ▸ hfrE)
          (hs1.limEq ▸ hs1.letsEq ▸ hwOk) (hs1.letsEq ▸ hfrW)
        let fbBody : NbEExprRes :=
          match nbeInferPreAnn fuel taskCtx tLim chkRes d (.lam hh mm lDom lBody lBm) st1 with
          | .err st2 => .err st2
          | .ok bt st2 =>
            if hexprEqFO bt wExp then .ok bt st2
            else
              match nbeDefEq fuel taskCtx d true bt wExp st2 with
              | .ok true st3 => .ok bt st3
              | .ok false st3 => .err st3
              | .err st3 => .err st3
        have hliftFb :
            (∀ retTy st', fbBody = .ok retTy st' →
              NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
              (expandLets st.lets (HExpr.lam hh mm lDom lBody lBm).toExpr).constsResolve (envAt st.taskLimit) = true ∧
              NbEExprOk (envAt st.taskLimit) st.lets retTy ∧
              NbEFrame d (expandLets st.lets retTy.toExpr) ∧
              ∃ tyOut, Infer (envAt st.taskLimit) .full d
                  (expandLets st.lets (HExpr.lam hh mm lDom lBody lBm).toExpr) tyOut ∧
                DefEq (envAt st.taskLimit) d tyOut (expandLets st.lets expTy.toExpr) ∧
                NbECheckRetRel (expandLets st.lets retTy.toExpr) tyOut) ∧
            (∀ st', fbBody = .err st' →
              NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') :=
          ⟨fun retTy st' h => by
            obtain ⟨hi', hs', hcr, hretOk, hfrRet, tyOut, hinf, hde, hrel⟩ := hfb.1 retTy st' h
            exact ⟨hi', hs1.trans hs', hs1.limEq ▸ hs1.letsEq ▸ hcr,
              hs1.limEq ▸ hs1.letsEq ▸ hretOk, hs1.letsEq ▸ hfrRet,
              tyOut, hs1.limEq ▸ hs1.letsEq ▸ hinf,
              (DefEq.redL hredW (hs1.limEq ▸ hs1.letsEq ▸ hde).symm).symm, hs1.letsEq ▸ hrel⟩,
           fun st' h => by obtain ⟨hi', hs'⟩ := hfb.2 st' h; exact ⟨hi', hs1.trans hs'⟩⟩
        cases wExp with
        | forallE wh wm pDom pCod pBm =>
          dsimp only
          by_cases hpw : pwEqFO lBm.pw pBm.pw = true
          · rw [ite_eq_left hpw]
            have hpwEq : lBm.pw = pBm.pw := beq_iff_eq.mp (pwEqFO_eq lBm.pw pBm.pw ▸ hpw)
            have hlt := ih.checkPreAnnLamTele chkRes false d 0
              (.lam hh mm lDom lBody lBm) (.forallE wh wm pDom pCod pBm) [] .never st1
              (by omega) hi1 (hs1.limEq.trans hlim)
              he.1 (hs1.letsEq ▸ he.2.1) hwOk.1 (hs1.letsEq ▸ hwOk.2.1)
              (fun _ hx => nomatch hx)
              (by rw [List.map_nil, Expr.instantiateList_nil, Nat.add_zero, hs1.letsEq]; exact hfrE)
              (by rw [List.map_nil, Expr.instantiateList_nil, hs1.limEq, hs1.letsEq]; exact he.2.2.1)
              (by rw [List.map_nil, Expr.instantiateList_nil, hs1.limEq, hs1.letsEq]; exact he.2.2.2)
              (by rw [List.map_nil, Expr.instantiateList_nil, Nat.add_zero, hs1.letsEq]; exact hfrW)
              (by rw [List.map_nil, Expr.instantiateList_nil, hs1.limEq, hs1.letsEq]; exact hwOk.2.2)
              (fun h => nomatch h)
            cases hr2 : nbeCheckPreAnnLamTele fuel taskCtx tLim chkRes false d 0
                (.lam hh mm lDom lBody lBm) (.forallE wh wm pDom pCod pBm) [] .never st1 with
            | err st2 =>
              dsimp only; obtain ⟨hi2, hs2⟩ := hlt.2 st2 hr2
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs1.trans hs2⟩⟩
            | ok _ st2 =>
              dsimp only; obtain ⟨hi2, hs2, hcrE0, tyOut, hinf0, hde0, _⟩ := hlt.1 _ st2 hr2
              simp only [List.map_nil, Expr.instantiateList_nil, Nat.add_zero, hs1.limEq, hs1.letsEq] at hcrE0 hinf0 hde0
              obtain ⟨b, rfl⟩ := infer_lam_shape (by simpa [HExpr.toExpr, expandLets_lam] using hinf0)
              exact ⟨fun retTy st' h => by
                obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
                refine ⟨hi2, hs1.trans hs2, hcrE0, hwOk, hfrW, _, hinf0,
                  (DefEq.redL hredW hde0.symm).symm, Or.inr ⟨pBm.pw, ?_, ?_⟩⟩
                · simp [exprForallPw, hpwEq]
                · rw [HExpr.toExpr, expandLets_forallE]; rfl,
                fun _ h => nomatch h⟩
          · rw [ite_eq_right hpw]; exact hliftFb
        | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
        | lam _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact hliftFb
    cases expTy with
    | forallE eh em pDom pCod pBm =>
      dsimp only
      by_cases hpw : pwEqFO lBm.pw pBm.pw = true
      · rw [ite_eq_left hpw]
        have hpwEq : lBm.pw = pBm.pw := beq_iff_eq.mp (pwEqFO_eq lBm.pw pBm.pw ▸ hpw)
        have hlt := ih.checkPreAnnLamTele chkRes trustedPi d 0
          (.lam hh mm lDom lBody lBm) (.forallE eh em pDom pCod pBm) [] .never st
          (by omega) hinv hlim he.1 he.2.1 hexpOk.1 hexpOk.2.1
          (fun _ hx => nomatch hx)
          (by rw [List.map_nil, Expr.instantiateList_nil, Nat.add_zero]; exact hfrE)
          (by rw [List.map_nil, Expr.instantiateList_nil]; exact he.2.2.1)
          (by rw [List.map_nil, Expr.instantiateList_nil]; exact he.2.2.2)
          (by rw [List.map_nil, Expr.instantiateList_nil, Nat.add_zero]; exact hfrExp)
          (by rw [List.map_nil, Expr.instantiateList_nil]; exact hexpOk.2.2)
          (by rw [List.map_nil, Expr.instantiateList_nil, Nat.add_zero]; exact htp)
        cases hr1 : nbeCheckPreAnnLamTele fuel taskCtx tLim chkRes trustedPi d 0
            (.lam hh mm lDom lBody lBm) (.forallE eh em pDom pCod pBm) [] .never st with
        | err st1 =>
          dsimp only; obtain ⟨hi1, hs1⟩ := hlt.2 st1 hr1
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
        | ok _ st1 =>
          dsimp only; obtain ⟨hi1, hs1, hcrE0, tyOut, hinf0, hde0, _⟩ := hlt.1 _ st1 hr1
          simp only [List.map_nil, Expr.instantiateList_nil, Nat.add_zero] at hcrE0 hinf0 hde0
          obtain ⟨b, rfl⟩ := infer_lam_shape (by simpa [HExpr.toExpr, expandLets_lam] using hinf0)
          exact ⟨fun retTy st' h => by
            obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
            refine ⟨hi1, hs1, hcrE0, hexpOk, hfrExp, _, hinf0, hde0, Or.inr ⟨pBm.pw, ?_, ?_⟩⟩
            · simp [exprForallPw, hpwEq]
            · rw [HExpr.toExpr, expandLets_forallE]; rfl,
            fun _ h => nomatch h⟩
      · rw [ite_eq_right hpw]
        exact nbeCheckPreAnn_inferFallback htl htc ih hdLe hinv hlim he hfrE hexpOk hfrExp
    | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
    | lam _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact hwhnfBranch
  | app hh mm f0 a0 =>
    dsimp only
    let eApp := HExpr.app hh mm f0 a0
    let k := HExpr.fvarBound eApp
    have hhitCheck : ∀ bt,
        (if (hHasNoLetFVar eApp && Nat.ble k d) = true then
          st.inferC.get? eApp k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
        else none) = some bt →
        (expandLets st.lets eApp.toExpr).constsResolve (envAt st.taskLimit) = true ∧
        NbEExprOk (envAt st.taskLimit) st.lets bt ∧
        NbEFrame d (expandLets st.lets bt.toExpr) ∧
        Infer (envAt st.taskLimit) .full d (expandLets st.lets eApp.toExpr) (expandLets st.lets bt.toExpr) := by
      intro bt hget
      by_cases hc : (hHasNoLetFVar eApp && Nat.ble k d) = true
      · rw [ite_eq_left hc] at hget
        obtain ⟨hnoE, hkd0⟩ := (Bool.and_eq_true _ _).mp hc
        have hkd : k ≤ d := Nat.le_of_ble_eq_true hkd0
        have hkLt64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans hkd hdLe) (by decide)
        have hfvK : fvarBoundDeep (expandLets st.lets eApp.toExpr) ≤ k := by
          rw [expandLets_of_hHasNoLetFVar st.lets he.1 hnoE, ← he.1.fvarBound_eq]; exact Nat.le_refl _
        obtain ⟨hW, hBel, hInf, hFv, _, hCrE, hCrB⟩ :=
          NbEWorkerInv.inferCache_hit htl hinv hinv.inferOk he.1 hkLt64 hfvK hget
        have hinfD := Ix.Kernel.Infer.lift_fvarBound (htl.storeClosed st.taskLimit) hkd hfvK hFv hInf
        exact ⟨hCrE, ⟨hW, hBel, hCrB⟩, (rules_infer_fl htc'.envWF hinfD hfrE).1, hinfD⟩
      · rw [ite_eq_right hc] at hget; exact nomatch hget
    cases hhit : (if (hHasNoLetFVar eApp && Nat.ble k d) = true then
        st.inferC.get? eApp k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps else none) with
    | some bt =>
      dsimp only
      obtain ⟨hcrE, hbtOk, hfrBt, hinfBt⟩ := hhitCheck bt hhit
      by_cases heq : hexprEqFO bt expTy = true
      · rw [ite_eq_left heq]
        have hto := hexprEqFO_toExpr heq
        exact ⟨fun retTy st' h => by
          obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
          exact ⟨hinv, .refl _, hcrE, hbtOk, hfrBt, expandLets st.lets bt.toExpr, hinfBt,
            by rw [hto]; exact .refl, Or.inl rfl⟩,
          fun _ h => nomatch h⟩
      · rw [ite_eq_right heq]
        have hde := nbeDefEq_sound (fuel := fuel) (useCache := true) htl htc hdLe hinv hlim
          hbtOk hexpOk (nbEFrame_wscopedB hfrBt) (nbEFrame_wscopedB hfrExp)
        cases hr1 : nbeDefEq fuel taskCtx d true bt expTy st with
        | err st1 =>
          dsimp only; obtain ⟨hi1, hs1⟩ := hde.2 st1 hr1
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
        | ok b st1 =>
          obtain ⟨hi1, hs1, hdeq⟩ := hde.1 b st1 hr1
          cases b with
          | false =>
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
          | true =>
            exact ⟨fun retTy st' h => by
              obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
              exact ⟨hi1, hs1, hcrE, hbtOk, hfrBt, expandLets st.lets bt.toExpr, hinfBt, hdeq rfl, Or.inl rfl⟩,
              fun _ h => nomatch h⟩
    | none =>
      dsimp only
      have hspOk := hCollectAppSpineAcc_preInOk (acc := []) he (fun _ hx => nomatch hx)
      have hspSpec := hCollectAppSpineAcc_spec he.1 (acc := []) (fun _ hx => nomatch hx)
      have hfnEq0 : (Ix.Kernel.hGetAppFn eApp).toExpr = (hCollectAppSpineAcc eApp []).fn.toExpr := by
        have hgf : ∀ x : HExpr .anon, (Ix.Kernel.hGetAppFn x).toExpr = x.toExpr.getAppFn := by
          intro x; induction x with
          | app _ _ f _ ihf _ => simpa [Ix.Kernel.hGetAppFn, HExpr.toExpr, Expr.getAppFn] using ihf
          | _ => rfl
        rw [hgf, hspSpec.2.2.1]
      have hspMk : expandLets st.lets eApp.toExpr =
          Expr.mkAppN (expandLets st.lets (hCollectAppSpineAcc eApp []).fn.toExpr)
            ((hCollectAppSpineAcc eApp []).args.map (fun a => expandLets st.lets a.toExpr)) := by
        rw [← hfnEq0]; exact expandLets_eq_mkAppN_spine st.lets he.1
      have hspFr := nbEFrame_mkAppN_inv (hspMk ▸ hfrE)
      have hinfFn := ih.inferPreAnn chkRes d (hCollectAppSpineAcc eApp []).fn st
        hdLe hinv hlim hspOk.1 hspFr.1
      cases hr1 : nbeInferPreAnn fuel taskCtx tLim chkRes d (hCollectAppSpineAcc eApp []).fn st with
      | err st1 =>
        dsimp only; obtain ⟨hi1, hs1⟩ := hinfFn.2 st1 hr1
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
      | ok tf st1 =>
        dsimp only; obtain ⟨hi1, hs1, hcrFn, htfOk, _, hinfF⟩ := hinfFn.1 tf st1 hr1
        have hrec := ih.checkPreAnnAppSpine chkRes d
          (expandLets st1.lets (hCollectAppSpineAcc eApp []).fn.toExpr) tf []
          (hCollectAppSpineAcc eApp []).args expTy st1 hdLe hi1 (hs1.limEq.trans hlim)
          (hs1.limEq ▸ hs1.letsEq ▸ htfOk) (fun _ hx => nomatch hx)
          (fun a ha => by
            rw [hs1.limEq, hs1.letsEq]
            exact ⟨hspOk.2 a ha, hspFr.2 _ (List.mem_map_of_mem ha)⟩)
          (hs1.limEq ▸ hs1.letsEq ▸ hexpOk) (hs1.letsEq ▸ hfrExp)
          (hs1.letsEq ▸ hspFr.1)
          (by rw [List.map_nil, Expr.instantiateList_nil]; exact hs1.limEq ▸ hs1.letsEq ▸ hinfF)
        exact ⟨fun retTy st' h => by
          obtain ⟨hi', hs', hcrArgs, hretOk, hfrRet, tyOut, hinfOut, hdeOut, hrel⟩ := hrec.1 retTy st' h
          refine ⟨hi', hs1.trans hs', ?_, hs1.limEq ▸ hs1.letsEq ▸ hretOk, hs1.letsEq ▸ hfrRet,
            tyOut, ?_, hs1.limEq ▸ hs1.letsEq ▸ hdeOut, hs1.letsEq ▸ hrel⟩
          · rw [hspMk, constsResolve_mkAppN_iff]
            exact ⟨hcrFn, fun x hx => by
              obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
              exact hs1.limEq ▸ hs1.letsEq ▸ hcrArgs a ha⟩
          · rw [hspMk]; exact hs1.limEq ▸ hs1.letsEq ▸ hinfOut,
          fun st' h => by obtain ⟨hi', hs'⟩ := hrec.2 st' h; exact ⟨hi', hs1.trans hs'⟩⟩
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
    exact nbeCheckPreAnn_inferFallback htl htc ih hdLe hinv hlim he hfrE hexpOk hfrExp

/-! ### 2. `nbeCheckPreAnnLamTele` -/

private theorem nbeCheckPreAnnLamTele_succ (ctx : FinalHEnv .anon) (tLim : Nat) (chkRes trustedPi : Bool)
    (baseDepth k : Nat) (lamE piE : HExpr .anon) (fvsRev : List (HExpr .anon)) (lastPw : PropWhen)
    (st : NbEWorkerState) :
    nbeCheckPreAnnLamTele (fuel + 1) ctx tLim chkRes trustedPi baseDepth k lamE piE fvsRev lastPw st =
    let curDepth := baseDepth + k
    match lamE, piE with
    | .lam _ _ lDom lBody lBm, .forallE _ _ pDom pCod pBm =>
      if hexprEqFO lDom pDom && pwEqFO lBm.pw pBm.pw &&
          (trustedPi || Nat.beq k 0 || pwEqFO pBm.pw lastPw) &&
          Nat.blt curDepth nbeLetFVarBase then
        let ⟨dom', st0⟩ := st.instListClosedS pDom fvsRev 0
        if trustedPi then
          let ⟨fv, st1⟩ := st0.internFVarS curDepth dom'
          nbeCheckPreAnnLamTele fuel ctx tLim chkRes true baseDepth (k + 1)
            lBody pCod (fv :: fvsRev) pBm.pw st1
        else
          match nbeInferPreAnn fuel ctx tLim chkRes curDepth dom' st0 with
          | .err st1 => .err st1
          | .ok sty st1 =>
            let (uOpt, st2) := nbeEnsureSort fuel ctx curDepth sty st1
            match uOpt with
            | none => .err st2
            | some _ =>
              let ⟨fv, st3⟩ := st2.internFVarS curDepth dom'
              nbeCheckPreAnnLamTele fuel ctx tLim chkRes false baseDepth (k + 1)
                lBody pCod (fv :: fvsRev) pBm.pw st3
      else
        let ⟨lamOpen, st0⟩ := st.instListClosedS lamE fvsRev 0
        let ⟨piOpen, st1⟩ := st0.instListClosedS piE fvsRev 0
        match nbeInferPreAnn fuel ctx tLim chkRes curDepth lamOpen st1 with
        | .err st2 => .err st2
        | .ok bt st2 =>
          let okEq : NbEBoolRes :=
            if hexprEqFO bt piOpen then .ok true st2
            else nbeDefEq fuel ctx curDepth true bt piOpen st2
          match okEq with
          | .err st3 => .err st3
          | .ok false st3 => .err st3
          | .ok true st3 =>
            if Nat.beq k 0 then .ok bt st3
            else
              let (pwOk, st4) := nbeVerifyLeafPw fuel ctx curDepth trustedPi bt piOpen lastPw st3
              if pwOk then .ok piOpen st4 else .err st4
    | _, _ =>
      let ⟨lamOpen, st0⟩ := st.instListClosedS lamE fvsRev 0
      let ⟨piOpen, st1⟩ := st0.instListClosedS piE fvsRev 0
      match nbeCheckPreAnn fuel ctx tLim chkRes trustedPi curDepth lamOpen piOpen st1 with
      | .err st2 => .err st2
      | .ok bt st2 =>
        if Nat.beq k 0 then .ok bt st2
        else
          let (pwOk, st3) := nbeVerifyLeafPw fuel ctx curDepth trustedPi bt piOpen lastPw st2
          if pwOk then .ok piOpen st3 else .err st3 := rfl

private theorem step_nbeCheckPreAnnLamTele
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbEPreAnnSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ chkRes trustedPi baseDepth k lamE piE fvsRev lastPw st, baseDepth + k ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      lamE.Wf → lamE.toExpr.letsBelow st.lets.count.toNat →
      piE.Wf → piE.toExpr.letsBelow st.lets.count.toNat →
      (∀ s ∈ fvsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
        NbEFrame (baseDepth + k) (expandLets st.lets s.toExpr) ∧ s.toExpr.bvarBound = 0) →
      let fvsExp := fvsRev.map (fun s => expandLets st.lets s.toExpr)
      let lamOpenE := (expandLets st.lets lamE.toExpr).instantiateList fvsExp 0
      let piOpenE  := (expandLets st.lets piE.toExpr).instantiateList fvsExp 0
      NbEFrame (baseDepth + k) lamOpenE →
      (chkRes = false → lamOpenE.constsResolve (envAt st.taskLimit) = true) →
      NbEFVarTypesRes (envAt st.taskLimit) lamOpenE →
      NbEFrame (baseDepth + k) piOpenE →
      piOpenE.constsResolve (envAt st.taskLimit) = true →
      (trustedPi = true → NbETrustedPi (envAt st.taskLimit) (baseDepth + k) k piOpenE lastPw) →
      (∀ retTy st', nbeCheckPreAnnLamTele (fuel + 1) taskCtx tLim chkRes trustedPi baseDepth k lamE piE fvsRev lastPw st = .ok retTy st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        lamOpenE.constsResolve (envAt st.taskLimit) = true ∧
        ∃ tyOut, Infer (envAt st.taskLimit) .full (baseDepth + k) lamOpenE tyOut ∧
          DefEq (envAt st.taskLimit) (baseDepth + k) tyOut piOpenE ∧
          (k ≠ 0 → NbEPwCert (envAt st.taskLimit) (baseDepth + k) tyOut lastPw)) ∧
      (∀ st', nbeCheckPreAnnLamTele (fuel + 1) taskCtx tLim chkRes trustedPi baseDepth k lamE piE fvsRev lastPw st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro chkRes trustedPi baseDepth k lamE piE fvsRev lastPw st hbkLe hinv hlim
    hlamW hlamB hpiW hpiB hfvs fvsExp lamOpenE piOpenE hfrL hcrL hfvrL hfrP hcrP htp
  have htc' := htc st hlim
  rw [nbeCheckPreAnnLamTele_succ]; dsimp only
  have hfvsC0 : ∀ s ∈ fvsRev, s.Wf ∧ s.toExpr.bvarBound = 0 := fun s hs =>
    ⟨(hfvs s hs).1.1, (hfvs s hs).2.2⟩
  -- Shared leaf helper for the `| _, _` fallback (calls `nbeCheckPreAnn`).
  have hfallbackCheck :
      let body : NbEExprRes :=
        let ⟨lamOpen, st0⟩ := st.instListClosedS lamE fvsRev 0
        let ⟨piOpen, st1⟩ := st0.instListClosedS piE fvsRev 0
        match nbeCheckPreAnn fuel taskCtx tLim chkRes trustedPi (baseDepth + k) lamOpen piOpen st1 with
        | .err st2 => .err st2
        | .ok bt st2 =>
          if Nat.beq k 0 then .ok bt st2
          else
            let (pwOk, st3) := nbeVerifyLeafPw fuel taskCtx (baseDepth + k) trustedPi bt piOpen lastPw st2
            if pwOk then .ok piOpen st3 else .err st3
      (∀ retTy st', body = .ok retTy st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        lamOpenE.constsResolve (envAt st.taskLimit) = true ∧
        ∃ tyOut, Infer (envAt st.taskLimit) .full (baseDepth + k) lamOpenE tyOut ∧
          DefEq (envAt st.taskLimit) (baseDepth + k) tyOut piOpenE ∧
          (k ≠ 0 → NbEPwCert (envAt st.taskLimit) (baseDepth + k) tyOut lastPw)) ∧
      (∀ st', body = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
    dsimp only
    have hilL := NbEWorkerState.instListClosedS_spec hinv (d := 0) hlamW hfvsC0
    have hilLL := st.instListClosedS_letsEq lamE fvsRev 0
    cases hr0 : st.instListClosedS lamE fvsRev 0 with
    | mk lamOpen st0 =>
      rw [hr0] at hilL hilLL; dsimp only at hilL hilLL ⊢
      have hs0 := NbERedStep.ofLetsEq hilL.2.2.2 hilLL
      have hilP := NbEWorkerState.instListClosedS_spec hilL.2.2.1 (d := 0) hpiW hfvsC0
      have hilPL := st0.instListClosedS_letsEq piE fvsRev 0
      cases hr1 : st0.instListClosedS piE fvsRev 0 with
      | mk piOpen st1 =>
        rw [hr1] at hilP hilPL; dsimp only at hilP hilPL ⊢
        have hs1 := NbERedStep.ofLetsEq hilP.2.2.2 hilPL
        have hs01 := hs0.trans hs1
        have hloExp : expandLets st.lets lamOpen.toExpr = lamOpenE := by
          rw [hilL.2.1, expandLets_instList_closed_p hinv.letsInv
            (fun s hs => ⟨(hfvs s hs).1.2.1, (hfvs s hs).2.2⟩)]
        have hpoExp : expandLets st.lets piOpen.toExpr = piOpenE := by
          rw [hilP.2.1, expandLets_instList_closed_p hinv.letsInv
            (fun s hs => ⟨(hfvs s hs).1.2.1, (hfvs s hs).2.2⟩)]
        have hloBel : lamOpen.toExpr.letsBelow st.lets.count.toNat := by
          rw [hilL.2.1]
          exact instantiateList_letsBelow
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.1)
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).2.2) 0 hlamB
        have hpoBel : piOpen.toExpr.letsBelow st.lets.count.toNat := by
          rw [hilP.2.1]
          exact instantiateList_letsBelow
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.1)
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).2.2) 0 hpiB
        have hloIn : NbEPreInOk (envAt st1.taskLimit) st1.lets chkRes lamOpen := by
          rw [hs01.limEq, hs01.letsEq]; exact ⟨hilL.1, hloBel, by rw [hloExp]; exact hcrL, by rw [hloExp]; exact hfvrL⟩
        have hpoOk : NbEExprOk (envAt st1.taskLimit) st1.lets piOpen := by
          rw [hs01.limEq, hs01.letsEq]; exact ⟨hilP.1, hpoBel, by rw [hpoExp]; exact hcrP⟩
        have hchk := ih.checkPreAnn chkRes trustedPi (baseDepth + k) lamOpen piOpen st1
          hbkLe hilP.2.2.1 (hs01.limEq.trans hlim) hloIn
          (by rw [hs01.letsEq, hloExp]; exact hfrL) hpoOk (by rw [hs01.letsEq, hpoExp]; exact hfrP)
          (fun ht => by
            rw [hs01.limEq, hs01.letsEq, hpoExp]
            obtain ⟨s, u, hi, hr, _⟩ := htp ht
            exact ⟨s, u, hi, hr, fun h0 => absurd rfl h0⟩)
        cases hr2 : nbeCheckPreAnn fuel taskCtx tLim chkRes trustedPi (baseDepth + k) lamOpen piOpen st1 with
        | err st2 =>
          dsimp only; obtain ⟨hi2, hs2⟩ := hchk.2 st2 hr2
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs01.trans hs2⟩⟩
        | ok bt st2 =>
          dsimp only; obtain ⟨hi2, hs2, hcr0, hbtOk0, hfrBt0, tyOut, hinf0, hde0, hrel0⟩ := hchk.1 bt st2 hr2
          have hs02 := hs01.trans hs2
          rw [hs01.limEq, hs01.letsEq, hloExp] at hcr0 hinf0
          rw [hs01.limEq, hs01.letsEq, hpoExp] at hde0
          have hbtOk := hs01.limEq ▸ hs01.letsEq ▸ hbtOk0
          have hfrBt := hs01.letsEq ▸ hfrBt0
          have hrel := hs01.letsEq ▸ hrel0
          by_cases hk0 : Nat.beq k 0 = true
          · rw [ite_eq_left hk0]
            have hkz : k = 0 := Nat.eq_of_beq_eq_true hk0
            exact ⟨fun retTy st' h => by
              obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
              exact ⟨hi2, hs02, hcr0, tyOut, hinf0, hde0, fun hne => absurd hkz hne⟩,
              fun _ h => nomatch h⟩
          · rw [ite_eq_right hk0]
            have hkNe : k ≠ 0 := fun hz => by subst hz; exact nomatch hk0
            have hvl := nbeVerifyLeafPw_sound (fuel := fuel) htl htc hbkLe hkNe hi2
              (hs02.limEq.trans hlim) (hs02.limEq ▸ hs02.letsEq ▸ hbtOk)
              (hs02.letsEq ▸ nbEFrame_wscopedB hfrBt) (hs02.letsEq ▸ hrel)
              (fun ht => by rw [hs02.limEq, hs02.letsEq, hpoExp]; exact htp ht)
            cases hr3 : nbeVerifyLeafPw fuel taskCtx (baseDepth + k) trustedPi bt piOpen lastPw st2 with
            | mk pwOk st3 =>
              rw [hr3] at hvl; dsimp only at hvl ⊢
              cases pwOk with
              | false =>
                exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hvl.1, hs02.trans hvl.2.1⟩⟩
              | true =>
                exact ⟨fun retTy st' h => by
                  obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
                  exact ⟨hvl.1, hs02.trans hvl.2.1, hcr0, tyOut, hinf0, hde0,
                    fun _ => hs02.limEq ▸ hvl.2.2 rfl⟩,
                  fun _ h => nomatch h⟩
  cases lamE with
  | lam lh lm lDom lBody lBm =>
    cases piE with
    | forallE ph pm pDom pCod pBm =>
      dsimp only
      by_cases hcond : (hexprEqFO lDom pDom && pwEqFO lBm.pw pBm.pw &&
          (trustedPi || Nat.beq k 0 || pwEqFO pBm.pw lastPw) &&
          Nat.blt (baseDepth + k) nbeLetFVarBase) = true
      · rw [ite_eq_left hcond]
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨⟨⟨hdomEq0, hpwEq0⟩, hlastOk⟩, hcurLt0⟩ := hcond
        have hdomEq : lDom.toExpr = pDom.toExpr := hexprEqFO_toExpr hdomEq0
        have hpwEq : lBm.pw = pBm.pw := beq_iff_eq.mp (pwEqFO_eq lBm.pw pBm.pw ▸ hpwEq0)
        have hcurLt : baseDepth + k < nbeLetFVarBase := nat_lt_of_blt_p hcurLt0
        have hloSplit : lamOpenE =
            .lam ((expandLets st.lets pDom.toExpr).instantiateList fvsExp 0)
                 ((expandLets st.lets lBody.toExpr).instantiateList fvsExp 1) lBm := by
          dsimp only [lamOpenE]; rw [HExpr.toExpr, expandLets_lam, hdomEq, Expr.instantiateList.eq_def]
        have hpoSplit : piOpenE =
            .forallE ((expandLets st.lets pDom.toExpr).instantiateList fvsExp 0)
                     ((expandLets st.lets pCod.toExpr).instantiateList fvsExp 1) pBm := by
          dsimp only [piOpenE]; rw [HExpr.toExpr, expandLets_forallE, Expr.instantiateList.eq_def]
        have hilD := NbEWorkerState.instListClosedS_spec hinv (d := 0) hpiW.inv_forallE.1 hfvsC0
        have hilDL := st.instListClosedS_letsEq pDom fvsRev 0
        cases hr0 : st.instListClosedS pDom fvsRev 0 with
        | mk dom' st0 =>
          rw [hr0] at hilD hilDL; dsimp only at hilD hilDL ⊢
          have hs0 := NbERedStep.ofLetsEq hilD.2.2.2 hilDL
          have hdomExp : expandLets st.lets dom'.toExpr =
              (expandLets st.lets pDom.toExpr).instantiateList fvsExp 0 := by
            rw [hilD.2.1, expandLets_instList_closed_p hinv.letsInv
              (fun s hs => ⟨(hfvs s hs).1.2.1, (hfvs s hs).2.2⟩)]
          have hdomBel : dom'.toExpr.letsBelow st.lets.count.toNat := by
            rw [hilD.2.1]
            exact instantiateList_letsBelow
              (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.1)
              (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).2.2) 0 hpiB.1
          have hpoCrSplit : (expandLets st.lets dom'.toExpr).constsResolve (envAt st.taskLimit) = true ∧
              ((expandLets st.lets pCod.toExpr).instantiateList fvsExp 1).constsResolve (envAt st.taskLimit) = true := by
            rw [hpoSplit, Expr.constsResolve, Bool.and_eq_true] at hcrP
            exact ⟨hdomExp.symm ▸ hcrP.1, hcrP.2⟩
          have hdomOk : NbEExprOk (envAt st.taskLimit) st.lets dom' := ⟨hilD.1, hdomBel, hpoCrSplit.1⟩
          obtain ⟨hfrDom, hfrFv, hfrLBody⟩ := nbEFrame_lam_inv (hloSplit ▸ hfrL)
          obtain ⟨_, _, hfrPCod⟩ := nbEFrame_forallE_inv (hpoSplit ▸ hfrP)
          -- Shared continuation after certifying domain `dom'` is a type (`Infer dom' sDom ∧ Red sDom (.sort uDom)`).
          have hcont : ∀ (stX : NbEWorkerState) (tp' : Bool) (sDom : Expr .anon) (uDom : Level),
              NbEWorkerInv ctxF envAt lps stX → NbERedStep st stX →
              Infer (envAt st.taskLimit) .full (baseDepth + k) (expandLets st.lets dom'.toExpr) sDom →
              Red (envAt st.taskLimit) (baseDepth + k) sDom (.sort uDom) →
              (k ≠ 0 → pBm.pw = lastPw) →
              (tp' = true → NbETrustedPi (envAt st.taskLimit) (baseDepth + (k + 1)) (k + 1)
                (((expandLets st.lets pCod.toExpr).instantiateList fvsExp 1).instantiate1
                  (.fvar (baseDepth + k) (expandLets st.lets dom'.toExpr)) 0) pBm.pw) →
              let ⟨fv, stF⟩ := stX.internFVarS (baseDepth + k) dom'
              (∀ retTy st', nbeCheckPreAnnLamTele fuel taskCtx tLim chkRes tp' baseDepth (k + 1)
                  lBody pCod (fv :: fvsRev) pBm.pw stF = .ok retTy st' →
                NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
                lamOpenE.constsResolve (envAt st.taskLimit) = true ∧
                ∃ tyOut, Infer (envAt st.taskLimit) .full (baseDepth + k) lamOpenE tyOut ∧
                  DefEq (envAt st.taskLimit) (baseDepth + k) tyOut piOpenE ∧
                  (k ≠ 0 → NbEPwCert (envAt st.taskLimit) (baseDepth + k) tyOut lastPw)) ∧
              (∀ st', nbeCheckPreAnnLamTele fuel taskCtx tLim chkRes tp' baseDepth (k + 1)
                  lBody pCod (fv :: fvsRev) pBm.pw stF = .err st' →
                NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
            intro stX tp' sDom uDom hiX hsX hinfD hredD hpLast htpNext
            dsimp only
            have hfvSp := NbEWorkerState.internFVarS_spec hiX (baseDepth + k) hilD.1
            have hfvL := stX.internFVarS_letsEq (baseDepth + k) dom'
            cases hrF : stX.internFVarS (baseDepth + k) dom' with
            | mk fv stF =>
              rw [hrF] at hfvSp hfvL; dsimp only at hfvSp hfvL ⊢
              have hsF := NbERedStep.ofLetsEq hfvSp.2.2.2 hfvL
              have hs0F := hsX.trans hsF
              have hfvExp : expandLets st.lets fv.toExpr = .fvar (baseDepth + k) (expandLets st.lets dom'.toExpr) := by
                rw [hfvSp.2.1, expandLets_fvar_of_getVal_none st.lets (expandLets_getVal_none_of_lt_base st.lets hcurLt)]
              have hfvOk : NbEExprOk (envAt st.taskLimit) st.lets fv :=
                ⟨hfvSp.1, by rw [hfvSp.2.1]; exact ⟨fun hge => absurd hcurLt (Nat.not_lt_of_ge hge), hdomBel⟩,
                 by rw [hfvExp]; exact hpoCrSplit.1⟩
              have hboEq : (expandLets st.lets lBody.toExpr).instantiateList
                  ((fv :: fvsRev).map (fun s => expandLets st.lets s.toExpr)) 0 =
                  ((expandLets st.lets lBody.toExpr).instantiateList fvsExp 1).instantiate1
                    (.fvar (baseDepth + k) (expandLets st.lets dom'.toExpr)) 0 := by
                simp only [List.map_cons, hfvExp, Expr.instantiateList_cons]; rfl
              have hcoEq : (expandLets st.lets pCod.toExpr).instantiateList
                  ((fv :: fvsRev).map (fun s => expandLets st.lets s.toExpr)) 0 =
                  ((expandLets st.lets pCod.toExpr).instantiateList fvsExp 1).instantiate1
                    (.fvar (baseDepth + k) (expandLets st.lets dom'.toExpr)) 0 := by
                simp only [List.map_cons, hfvExp, Expr.instantiateList_cons]; rfl
              have hcrLNext : chkRes = false →
                  ((expandLets st.lets lBody.toExpr).instantiateList
                    ((fv :: fvsRev).map (fun s => expandLets st.lets s.toExpr)) 0).constsResolve (envAt st.taskLimit) = true := by
                intro hcf; rw [hboEq]
                have h0 := hcrL hcf; rw [hloSplit, Expr.constsResolve, Bool.and_eq_true] at h0
                exact constsResolve_instantiate1_p h0.2 hpoCrSplit.1
              have hfvrLNext : NbEFVarTypesRes (envAt st.taskLimit)
                  ((expandLets st.lets lBody.toExpr).instantiateList
                    ((fv :: fvsRev).map (fun s => expandLets st.lets s.toExpr)) 0) := by
                rw [hboEq]
                refine nbEFVarTypesRes_instantiate1 ?_ (nbEFVarTypesRes_of_constsResolve (by exact hpoCrSplit.1))
                intro l hl; exact hfvrL l (by rw [hloSplit]; simp [Expr.fvarLeaves, hl])
              have hcrPNext : ((expandLets st.lets pCod.toExpr).instantiateList
                  ((fv :: fvsRev).map (fun s => expandLets st.lets s.toExpr)) 0).constsResolve (envAt st.taskLimit) = true := by
                rw [hcoEq]
                exact constsResolve_instantiate1_p hpoCrSplit.2 hpoCrSplit.1
              have hfvs' : ∀ s ∈ fv :: fvsRev, NbEExprOk (envAt stF.taskLimit) stF.lets s ∧
                  NbEFrame (baseDepth + (k + 1)) (expandLets stF.lets s.toExpr) ∧ s.toExpr.bvarBound = 0 := by
                intro s hs; rw [hs0F.limEq, hs0F.letsEq]
                rcases List.mem_cons.mp hs with rfl | hm
                · exact ⟨hfvOk, by rw [hfvExp, ← Nat.add_assoc]; exact hdomExp ▸ hfrFv, by rw [hfvSp.2.1]; rfl⟩
                · exact ⟨(hfvs s hm).1, nbEFrame_mono (by omega) (hfvs s hm).2.1, (hfvs s hm).2.2⟩
              have hrec := ih.checkPreAnnLamTele chkRes tp' baseDepth (k + 1) lBody pCod (fv :: fvsRev) pBm.pw stF
                (by omega) hfvSp.2.2.1 (hs0F.limEq.trans hlim)
                hlamW.inv_lam.2 (hs0F.letsEq ▸ hlamB.2) hpiW.inv_forallE.2 (hs0F.letsEq ▸ hpiB.2)
                hfvs'
                (by rw [hs0F.letsEq, hboEq, ← Nat.add_assoc]; exact hdomExp ▸ hfrLBody)
                (by rw [hs0F.limEq, hs0F.letsEq]; exact hcrLNext)
                (by rw [hs0F.limEq, hs0F.letsEq]; exact hfvrLNext)
                (by rw [hs0F.letsEq, hcoEq, ← Nat.add_assoc]; exact hdomExp ▸ hfrPCod)
                (by rw [hs0F.limEq, hs0F.letsEq]; exact hcrPNext)
                (fun ht => by rw [hs0F.limEq, hs0F.letsEq, hcoEq]; exact htpNext ht)
              exact ⟨fun retTy st' h => by
                obtain ⟨hi', hs', hcrB0, tyBody, hinfB0, hdeB0, hpwB0⟩ := hrec.1 retTy st' h
                rw [hs0F.limEq, hs0F.letsEq, hboEq] at hcrB0 hinfB0
                rw [hs0F.limEq, hs0F.letsEq, hcoEq] at hdeB0
                rw [← Nat.add_assoc] at hinfB0 hdeB0
                rw [hs0F.limEq, ← Nat.add_assoc] at hpwB0
                have hpwBody : NbEPwCert (envAt st.taskLimit) (baseDepth + k + 1) tyBody lBm.pw :=
                  hpwEq.symm ▸ hpwB0 (Nat.succ_ne_zero k)
                have hinfLam : Infer (envAt st.taskLimit) .full (baseDepth + k) lamOpenE
                    (.forallE (expandLets st.lets dom'.toExpr) (tyBody.abstract1 (baseDepth + k) 0) lBm) := by
                  rw [hloSplit, ← hdomExp]
                  exact infer_lam_of_pwProof hinfD hredD hinfB0 hpwBody
                have hrt := lam_type_roundtrip htc'.envWF
                  (by rw [← hdomExp] at hloSplit; exact hloSplit ▸ hfrL) hinfB0
                have hdeLam : DefEq (envAt st.taskLimit) (baseDepth + k)
                    (.forallE (expandLets st.lets dom'.toExpr) (tyBody.abstract1 (baseDepth + k) 0) lBm) piOpenE := by
                  rw [hpoSplit, ← hdomExp]
                  exact .forallE .refl (by rw [hrt]; exact hdeB0) hpwEq
                have hcrOut : lamOpenE.constsResolve (envAt st.taskLimit) = true := by
                  rw [hloSplit, ← hdomExp, Expr.constsResolve, Bool.and_eq_true]
                  exact ⟨hpoCrSplit.1, constsResolve_of_instantiate1 hcrB0⟩
                exact ⟨hi', hs0F.trans hs', hcrOut, _, hinfLam, hdeLam,
                  fun hkNe => Or.inl (by show some lBm.pw = some lastPw; rw [hpwEq, hpLast hkNe])⟩,
                fun st' h => by obtain ⟨hi', hs'⟩ := hrec.2 st' h; exact ⟨hi', hs0F.trans hs'⟩⟩
          cases trustedPi with
          | true =>
            obtain ⟨sPi, uPi, hinfPi, hredPi, hpwPi⟩ := htp rfl
            rw [hpoSplit, ← hdomExp] at hinfPi
            obtain ⟨sDom, uDom, sCod, vCod, hinfD, hredD, hinfC, hredC, hzvC, rfl⟩ :=
              Ix.Kernel.Rules.Infer.forallE_inv hinfPi
            obtain rfl := Ix.Kernel.Rules.Red.sort_eq hredPi
            have hpLast : k ≠ 0 → pBm.pw = lastPw := fun hkNe => by
              have h0 := hpwPi hkNe; change Level.zeronessOf vCod = lastPw at h0; rw [← hzvC, h0]
            have htpNext : true = true → NbETrustedPi (envAt st.taskLimit) (baseDepth + (k + 1)) (k + 1)
                (((expandLets st.lets pCod.toExpr).instantiateList fvsExp 1).instantiate1
                  (.fvar (baseDepth + k) (expandLets st.lets dom'.toExpr)) 0) pBm.pw := fun _ =>
              ⟨sCod, vCod, by rw [← Nat.add_assoc]; exact hinfC, by rw [← Nat.add_assoc]; exact hredC, fun _ => hzvC⟩
            exact hcont st0 true sDom uDom hilD.2.2.1 hs0 hinfD hredD hpLast htpNext
          | false =>
            have hpLast : k ≠ 0 → pBm.pw = lastPw := fun hkNe => by
              simp only [Bool.false_or, Bool.or_eq_true] at hlastOk
              rcases hlastOk with hk0 | hpe
              · exact absurd (Nat.eq_of_beq_eq_true hk0) hkNe
              · exact beq_iff_eq.mp (pwEqFO_eq pBm.pw lastPw ▸ hpe)
            have hinfDom := ih.inferPreAnn chkRes (baseDepth + k) dom' st0 hbkLe hilD.2.2.1
              (hs0.limEq.trans hlim) (NbEPreInOk.of_exprOk (hs0.limEq ▸ hs0.letsEq ▸ hdomOk))
              (by rw [hs0.letsEq, hdomExp]; exact hfrDom)
            cases hr1 : nbeInferPreAnn fuel taskCtx tLim chkRes (baseDepth + k) dom' st0 with
            | err st1 =>
              dsimp only; obtain ⟨hi1, hs1⟩ := hinfDom.2 st1 hr1
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs0.trans hs1⟩⟩
            | ok sty st1 =>
              dsimp only; obtain ⟨hi1, hs1, _, hstyOk, hfrSty, hinfD0⟩ := hinfDom.1 sty st1 hr1
              have hs01 := hs0.trans hs1
              have hes := nbeEnsureSort_sound (fuel := fuel) htl htc hbkLe hi1 (hs01.limEq.trans hlim)
                (hs1.limEq ▸ hs1.letsEq ▸ hstyOk) (hs1.letsEq ▸ nbEFrame_wscopedB hfrSty)
              cases hr2 : nbeEnsureSort fuel taskCtx (baseDepth + k) sty st1 with
              | mk uOpt st2 =>
                rw [hr2] at hes; dsimp only at hes ⊢
                have hs02 := hs01.trans hes.2.1
                cases uOpt with
                | none =>
                  dsimp only
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hes.1, hs02⟩⟩
                | some uDom =>
                  dsimp only
                  exact hcont st2 false (expandLets st.lets sty.toExpr) uDom hes.1 hs02
                    (hs0.limEq ▸ hs0.letsEq ▸ hinfD0) (hs01.limEq ▸ hs01.letsEq ▸ hes.2.2 uDom rfl)
                    hpLast (fun h => nomatch h)
      · rw [ite_eq_right hcond]
        -- Else branch inside `.lam, .forallE`: open both, infer `lamOpen`, `DefEq`, `nbeVerifyLeafPw`.
        have hilL := NbEWorkerState.instListClosedS_spec hinv (d := 0) hlamW hfvsC0
        have hilLL := st.instListClosedS_letsEq (.lam lh lm lDom lBody lBm) fvsRev 0
        cases hr0 : st.instListClosedS (.lam lh lm lDom lBody lBm) fvsRev 0 with
        | mk lamOpen st0 =>
          rw [hr0] at hilL hilLL; dsimp only at hilL hilLL ⊢
          have hs0 := NbERedStep.ofLetsEq hilL.2.2.2 hilLL
          have hilP := NbEWorkerState.instListClosedS_spec hilL.2.2.1 (d := 0) hpiW hfvsC0
          have hilPL := st0.instListClosedS_letsEq (.forallE ph pm pDom pCod pBm) fvsRev 0
          cases hr1 : st0.instListClosedS (.forallE ph pm pDom pCod pBm) fvsRev 0 with
          | mk piOpen st1 =>
            rw [hr1] at hilP hilPL; dsimp only at hilP hilPL ⊢
            have hs1 := NbERedStep.ofLetsEq hilP.2.2.2 hilPL
            have hs01 := hs0.trans hs1
            have hloExp : expandLets st.lets lamOpen.toExpr = lamOpenE := by
              rw [hilL.2.1, expandLets_instList_closed_p hinv.letsInv
                (fun s hs => ⟨(hfvs s hs).1.2.1, (hfvs s hs).2.2⟩)]
            have hpoExp : expandLets st.lets piOpen.toExpr = piOpenE := by
              rw [hilP.2.1, expandLets_instList_closed_p hinv.letsInv
                (fun s hs => ⟨(hfvs s hs).1.2.1, (hfvs s hs).2.2⟩)]
            have hloBel : lamOpen.toExpr.letsBelow st.lets.count.toNat := by
              rw [hilL.2.1]
              exact instantiateList_letsBelow
                (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.1)
                (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).2.2) 0 hlamB
            have hpoBel : piOpen.toExpr.letsBelow st.lets.count.toNat := by
              rw [hilP.2.1]
              exact instantiateList_letsBelow
                (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.1)
                (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).2.2) 0 hpiB
            have hloIn : NbEPreInOk (envAt st1.taskLimit) st1.lets chkRes lamOpen := by
              rw [hs01.limEq, hs01.letsEq]; exact ⟨hilL.1, hloBel, by rw [hloExp]; exact hcrL, by rw [hloExp]; exact hfvrL⟩
            have hpoOk : NbEExprOk (envAt st1.taskLimit) st1.lets piOpen := by
              rw [hs01.limEq, hs01.letsEq]; exact ⟨hilP.1, hpoBel, by rw [hpoExp]; exact hcrP⟩
            have hinfL := ih.inferPreAnn chkRes (baseDepth + k) lamOpen st1 hbkLe hilP.2.2.1
              (hs01.limEq.trans hlim) hloIn (by rw [hs01.letsEq, hloExp]; exact hfrL)
            cases hr2 : nbeInferPreAnn fuel taskCtx tLim chkRes (baseDepth + k) lamOpen st1 with
            | err st2 =>
              dsimp only; obtain ⟨hi2, hs2⟩ := hinfL.2 st2 hr2
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs01.trans hs2⟩⟩
            | ok bt st2 =>
              dsimp only; obtain ⟨hi2, hs2, hcr0, hbtOk0, hfrBt0, hinf0⟩ := hinfL.1 bt st2 hr2
              have hs02 := hs01.trans hs2
              rw [hs01.limEq, hs01.letsEq, hloExp] at hcr0 hinf0
              have hbtOk := hs01.limEq ▸ hs01.letsEq ▸ hbtOk0
              have hfrBt := hs01.letsEq ▸ hfrBt0
              have hokSpec :
                  let okEq : NbEBoolRes :=
                    if hexprEqFO bt piOpen then .ok true st2
                    else nbeDefEq fuel taskCtx (baseDepth + k) true bt piOpen st2
                  (∀ b st3, okEq = .ok b st3 →
                    NbEWorkerInv ctxF envAt lps st3 ∧ NbERedStep st2 st3 ∧
                    (b = true → DefEq (envAt st.taskLimit) (baseDepth + k) (expandLets st.lets bt.toExpr) piOpenE)) ∧
                  (∀ st3, okEq = .err st3 → NbEWorkerInv ctxF envAt lps st3 ∧ NbERedStep st2 st3) := by
                dsimp only
                by_cases heq : hexprEqFO bt piOpen = true
                · rw [ite_eq_left heq]
                  have hto := hexprEqFO_toExpr heq
                  exact ⟨fun b st3 h => by
                    obtain ⟨rfl, rfl⟩ := NbEBoolRes.ok.inj h
                    exact ⟨hi2, .refl _, fun _ => by rw [hto, hpoExp]; exact .refl⟩,
                    fun _ h => nomatch h⟩
                · rw [ite_eq_right heq]
                  have hde := nbeDefEq_sound (fuel := fuel) (useCache := true) htl htc hbkLe hi2 (hs02.limEq.trans hlim)
                    (hs02.limEq ▸ hs02.letsEq ▸ hbtOk) (hs2.limEq ▸ hs2.letsEq ▸ hpoOk)
                    (hs02.letsEq ▸ nbEFrame_wscopedB hfrBt) (by rw [hs02.letsEq, hpoExp]; exact nbEFrame_wscopedB hfrP)
                  exact ⟨fun b st3 h => by
                    obtain ⟨hi3, hs3, hdeq⟩ := hde.1 b st3 h
                    exact ⟨hi3, hs3, fun hb => by
                      have h0 := hdeq hb; rw [hs02.limEq, hs02.letsEq, hpoExp] at h0; exact h0⟩,
                    hde.2⟩
              cases hr3 : (if hexprEqFO bt piOpen = true then NbEBoolRes.ok true st2 else nbeDefEq fuel taskCtx (baseDepth + k) true bt piOpen st2) with
              | err st3 =>
                dsimp only; obtain ⟨hi3, hs3⟩ := hokSpec.2 st3 hr3
                exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi3, hs02.trans hs3⟩⟩
              | ok b st3 =>
                obtain ⟨hi3, hs3, hdeq⟩ := hokSpec.1 b st3 hr3
                have hs03 := hs02.trans hs3
                cases b with
                | false =>
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi3, hs03⟩⟩
                | true =>
                  dsimp only
                  by_cases hk0 : Nat.beq k 0 = true
                  · rw [ite_eq_left hk0]
                    have hkz : k = 0 := Nat.eq_of_beq_eq_true hk0
                    exact ⟨fun retTy st' h => by
                      obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
                      exact ⟨hi3, hs03, hcr0, expandLets st.lets bt.toExpr, hinf0, hdeq rfl, fun hne => absurd hkz hne⟩,
                      fun _ h => nomatch h⟩
                  · rw [ite_eq_right hk0]
                    have hkNe : k ≠ 0 := fun hz => by subst hz; exact nomatch hk0
                    have hvl := nbeVerifyLeafPw_sound (fuel := fuel) htl htc hbkLe hkNe hi3
                      (hs03.limEq.trans hlim) (hs03.limEq ▸ hs03.letsEq ▸ hbtOk)
                      (hs03.letsEq ▸ nbEFrame_wscopedB hfrBt) (Or.inl rfl)
                      (fun ht => by rw [hs03.limEq, hs03.letsEq, hpoExp]; exact htp ht)
                    cases hr4 : nbeVerifyLeafPw fuel taskCtx (baseDepth + k) trustedPi bt piOpen lastPw st3 with
                    | mk pwOk st4 =>
                      rw [hr4] at hvl; dsimp only at hvl ⊢
                      cases pwOk with
                      | false =>
                        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hvl.1, hs03.trans hvl.2.1⟩⟩
                      | true =>
                        exact ⟨fun retTy st' h => by
                          obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
                          exact ⟨hvl.1, hs03.trans hvl.2.1, hcr0, expandLets st.lets bt.toExpr,
                            hinf0, hdeq rfl, fun _ => hs03.limEq ▸ hs03.letsEq ▸ hvl.2.2 rfl⟩,
                          fun _ h => nomatch h⟩
    | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
    | lam _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact hfallbackCheck
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
  | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ => exact hfallbackCheck

/-! ### 3. `nbeCheckPreAnnAppSpine` -/

private theorem nbeCheckPreAnnAppSpine_succ (ctx : FinalHEnv .anon) (tLim : Nat) (chkRes : Bool)
    (depth : Nat) (tySpine : HExpr .anon) (cSubsRev args : List (HExpr .anon)) (expTy : HExpr .anon)
    (st : NbEWorkerState) :
    nbeCheckPreAnnAppSpine (fuel + 1) ctx tLim chkRes depth tySpine cSubsRev args expTy st =
    match args with
    | [] =>
      if hEqInstListClosed expTy tySpine cSubsRev 0 then .ok expTy st
      else
        let ⟨resTy, st0⟩ := st.instListClosedS tySpine cSubsRev 0
        if hexprEqFO resTy expTy then .ok resTy st0
        else
          match nbeDefEq fuel ctx depth true resTy expTy st0 with
          | .ok true st1 => .ok resTy st1
          | .ok false st1 => .err st1
          | .err st1 => .err st1
    | arg :: rest =>
      if !Nat.beq (HExpr.bvarBound arg) 0 then .err st
      else
        match hExprAsForall? tySpine with
        | some p =>
          match nbeInferPreAnn fuel ctx tLim chkRes depth arg st with
          | .err st1 => .err st1
          | .ok ta st1 =>
            if hEqInstListClosed ta p.ty cSubsRev 0 then
              nbeCheckPreAnnAppSpine fuel ctx tLim chkRes depth
                p.body (arg :: cSubsRev) rest expTy st1
            else
              let ⟨dom', st1a⟩ := st1.instListClosedS p.ty cSubsRev 0
              match nbeDefEq fuel ctx depth true ta dom' st1a with
              | .err st2 => .err st2
              | .ok false st2 => .err st2
              | .ok true st2 =>
                nbeCheckPreAnnAppSpine fuel ctx tLim chkRes depth
                  p.body (arg :: cSubsRev) rest expTy st2
        | none =>
          let ⟨sp', st0⟩ := st.instListClosedS tySpine cSubsRev 0
          match nbeWhnf fuel ctx depth sp' st0 with
          | .err st1 => .err st1
          | .ok wf st1 =>
            match hExprAsForall? wf with
            | none => .err st1
            | some p =>
              match nbeInferPreAnn fuel ctx tLim chkRes depth arg st1 with
              | .err st2 => .err st2
              | .ok ta st2 =>
                if hexprEqFO ta p.ty then
                  nbeCheckPreAnnAppSpine fuel ctx tLim chkRes depth p.body [arg] rest expTy st2
                else
                  match nbeDefEq fuel ctx depth true ta p.ty st2 with
                  | .err st3 => .err st3
                  | .ok false st3 => .err st3
                  | .ok true st3 =>
                    nbeCheckPreAnnAppSpine fuel ctx tLim chkRes depth p.body [arg] rest expTy st3 := rfl

private theorem step_nbeCheckPreAnnAppSpine
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbEPreAnnSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ chkRes d fnE tySpine cSubsRev args expTy st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets tySpine →
      (∀ s ∈ cSubsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
        NbEFrame d (expandLets st.lets s.toExpr) ∧ s.toExpr.bvarBound = 0) →
      (∀ a ∈ args, NbEPreInOk (envAt st.taskLimit) st.lets chkRes a ∧
        NbEFrame d (expandLets st.lets a.toExpr)) →
      NbEExprOk (envAt st.taskLimit) st.lets expTy →
      NbEFrame d (expandLets st.lets expTy.toExpr) →
      NbEFrame d fnE →
      Infer (envAt st.taskLimit) .full d fnE
        ((expandLets st.lets tySpine.toExpr).instantiateList
          (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0) →
      (∀ retTy st', nbeCheckPreAnnAppSpine (fuel + 1) taskCtx tLim chkRes d tySpine cSubsRev args expTy st = .ok retTy st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (∀ a ∈ args, (expandLets st.lets a.toExpr).constsResolve (envAt st.taskLimit) = true) ∧
        NbEExprOk (envAt st.taskLimit) st.lets retTy ∧
        NbEFrame d (expandLets st.lets retTy.toExpr) ∧
        ∃ tyOut, Infer (envAt st.taskLimit) .full d
            (Expr.mkAppN fnE (args.map (fun a => expandLets st.lets a.toExpr))) tyOut ∧
          DefEq (envAt st.taskLimit) d tyOut (expandLets st.lets expTy.toExpr) ∧
          NbECheckRetRel (expandLets st.lets retTy.toExpr) tyOut) ∧
      (∀ st', nbeCheckPreAnnAppSpine (fuel + 1) taskCtx tLim chkRes d tySpine cSubsRev args expTy st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro chkRes d fnE tySpine cSubsRev args expTy st hdLe hinv hlim htyOk hsubs hargs hexpOk hfrExp hfrFn hinfFn
  have htc' := htc st hlim
  have hfrSp : NbEFrame d ((expandLets st.lets tySpine.toExpr).instantiateList
      (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0) :=
    (rules_infer_fl htc'.envWF hinfFn hfrFn).1
  have hsubsC0 : ∀ s ∈ cSubsRev, s.Wf ∧ s.toExpr.bvarBound = 0 := fun s hs =>
    ⟨(hsubs s hs).1.1, (hsubs s hs).2.2⟩
  rw [nbeCheckPreAnnAppSpine_succ]; dsimp only
  cases args with
  | nil =>
    dsimp only
    by_cases heqI : hEqInstListClosed expTy tySpine cSubsRev 0 = true
    · rw [ite_eq_left heqI]
      have hto := hEqInstListClosed_sound (fun s hs => (hsubs s hs).2.2) htyOk.1 heqI
      have hresEq : expandLets st.lets expTy.toExpr =
          (expandLets st.lets tySpine.toExpr).instantiateList
            (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
        rw [hto, expandLets_instList_closed_p hinv.letsInv
          (fun s hs => ⟨(hsubs s hs).1.2.1, (hsubs s hs).2.2⟩)]
      exact ⟨fun retTy st' h => by
        obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
        exact ⟨hinv, .refl _, (fun _ hx => nomatch hx), hexpOk, hfrExp,
          expandLets st.lets expTy.toExpr, hresEq.symm ▸ hinfFn, .refl, Or.inl rfl⟩,
        fun _ h => nomatch h⟩
    · rw [ite_eq_right heqI]
      have hilSp := NbEWorkerState.instListClosedS_spec hinv (d := 0) htyOk.1 hsubsC0
      have hilL := st.instListClosedS_letsEq tySpine cSubsRev 0
      cases hr0 : st.instListClosedS tySpine cSubsRev 0 with
      | mk resTy st0 =>
        rw [hr0] at hilSp hilL; dsimp only at hilSp hilL ⊢
        have hs0 := NbERedStep.ofLetsEq hilSp.2.2.2 hilL
        have hresExp : expandLets st.lets resTy.toExpr =
            (expandLets st.lets tySpine.toExpr).instantiateList
              (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
          rw [hilSp.2.1, expandLets_instList_closed_p hinv.letsInv
            (fun s hs => ⟨(hsubs s hs).1.2.1, (hsubs s hs).2.2⟩)]
        have hresBel : resTy.toExpr.letsBelow st.lets.count.toNat := by
          rw [hilSp.2.1]
          exact instantiateList_letsBelow
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.1)
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).2.2) 0 htyOk.2.1
        have hresCr : (expandLets st.lets resTy.toExpr).constsResolve (envAt st.taskLimit) = true := by
          rw [hresExp]
          exact constsResolve_instantiateList _ _ 0 htyOk.2.2 (fun y hy => by
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.2)
        have hresOk : NbEExprOk (envAt st.taskLimit) st.lets resTy := ⟨hilSp.1, hresBel, hresCr⟩
        have hfrRes : NbEFrame d (expandLets st.lets resTy.toExpr) := hresExp ▸ hfrSp
        by_cases heq : hexprEqFO resTy expTy = true
        · rw [ite_eq_left heq]
          have hto := hexprEqFO_toExpr heq
          exact ⟨fun retTy st' h => by
            obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
            exact ⟨hilSp.2.2.1, hs0, (fun _ hx => nomatch hx), hresOk, hfrRes,
              expandLets st.lets resTy.toExpr, hresExp.symm ▸ hinfFn,
              by rw [hto]; exact .refl, Or.inl rfl⟩,
            fun _ h => nomatch h⟩
        · rw [ite_eq_right heq]
          have hde := nbeDefEq_sound (fuel := fuel) (useCache := true) htl htc hdLe hilSp.2.2.1 (hs0.limEq.trans hlim)
            (hs0.limEq ▸ hs0.letsEq ▸ hresOk) (hs0.limEq ▸ hs0.letsEq ▸ hexpOk)
            (hs0.letsEq ▸ nbEFrame_wscopedB hfrRes) (hs0.letsEq ▸ nbEFrame_wscopedB hfrExp)
          cases hr1 : nbeDefEq fuel taskCtx d true resTy expTy st0 with
          | err st1 =>
            dsimp only; obtain ⟨hi1, hs1⟩ := hde.2 st1 hr1
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs0.trans hs1⟩⟩
          | ok b st1 =>
            obtain ⟨hi1, hs1, hdeq⟩ := hde.1 b st1 hr1
            cases b with
            | false =>
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs0.trans hs1⟩⟩
            | true =>
              exact ⟨fun retTy st' h => by
                obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
                exact ⟨hi1, hs0.trans hs1, (fun _ hx => nomatch hx), hresOk, hfrRes,
                  expandLets st.lets resTy.toExpr, hresExp.symm ▸ hinfFn,
                  hs0.limEq ▸ hs0.letsEq ▸ hdeq rfl, Or.inl rfl⟩,
                fun _ h => nomatch h⟩
  | cons arg rest =>
    dsimp only
    by_cases hbb : (!Nat.beq (HExpr.bvarBound arg) 0) = true
    · rw [ite_eq_left hbb]
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
    · rw [ite_eq_right hbb]
      have hargIn := (hargs arg (List.mem_cons_self ..)).1
      have hfrArg := (hargs arg (List.mem_cons_self ..)).2
      have hargBb0 : arg.toExpr.bvarBound = 0 := by
        cases h0 : Nat.beq (HExpr.bvarBound arg) 0 with
        | false => simp [h0] at hbb
        | true => exact hargIn.1.bvarBound_eq ▸ Nat.eq_of_beq_eq_true h0
      cases hfa : hExprAsForall? tySpine with
      | some p =>
        dsimp only
        obtain ⟨hh, mm, rfl⟩ := hExprAsForall?_eq_some_p hfa
        obtain ⟨hdomOk, hcodOk⟩ := htyOk.inv_forallE
        have hinfArg := ih.inferPreAnn chkRes d arg st hdLe hinv hlim hargIn hfrArg
        cases hr1 : nbeInferPreAnn fuel taskCtx tLim chkRes d arg st with
        | err st1 =>
          dsimp only; obtain ⟨hi1, hs1⟩ := hinfArg.2 st1 hr1
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
        | ok ta st1 =>
          dsimp only; obtain ⟨hi1, hs1, hcrArg, htaOk, hfrTa, hinfTa⟩ := hinfArg.1 ta st1 hr1
          have hargOk : NbEExprOk (envAt st.taskLimit) st.lets arg := ⟨hargIn.1, hargIn.2.1, hcrArg⟩
          have hstep : ∀ (stX : NbEWorkerState),
              NbEWorkerInv ctxF envAt lps stX → NbERedStep st stX →
              DefEq (envAt st.taskLimit) d (expandLets st.lets ta.toExpr)
                ((expandLets st.lets p.ty.toExpr).instantiateList
                  (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0) →
              (∀ retTy st', nbeCheckPreAnnAppSpine fuel taskCtx tLim chkRes d p.body (arg :: cSubsRev) rest expTy stX = .ok retTy st' →
                NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
                (∀ a ∈ arg :: rest, (expandLets st.lets a.toExpr).constsResolve (envAt st.taskLimit) = true) ∧
                NbEExprOk (envAt st.taskLimit) st.lets retTy ∧
                NbEFrame d (expandLets st.lets retTy.toExpr) ∧
                ∃ tyOut, Infer (envAt st.taskLimit) .full d
                    (Expr.mkAppN fnE ((arg :: rest).map (fun a => expandLets st.lets a.toExpr))) tyOut ∧
                  DefEq (envAt st.taskLimit) d tyOut (expandLets st.lets expTy.toExpr) ∧
                  NbECheckRetRel (expandLets st.lets retTy.toExpr) tyOut) ∧
              (∀ st', nbeCheckPreAnnAppSpine fuel taskCtx tLim chkRes d p.body (arg :: cSubsRev) rest expTy stX = .err st' →
                NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
            intro stX hiX hsX hdeq
            have hinfNext : Infer (envAt st.taskLimit) .full d (.app fnE (expandLets st.lets arg.toExpr))
                ((expandLets st.lets p.body.toExpr).instantiateList
                  ((arg :: cSubsRev).map (fun s => expandLets st.lets s.toExpr)) 0) := by
              rw [HExpr.toExpr, expandLets_forallE, Expr.instantiateList.eq_def] at hinfFn
              have h0 := Infer.app hinfFn .refl hinfTa hdeq
              simpa [List.map_cons, Expr.instantiateList_cons] using h0
            have hrec := ih.checkPreAnnAppSpine chkRes d (.app fnE (expandLets st.lets arg.toExpr))
              p.body (arg :: cSubsRev) rest expTy stX hdLe hiX (hsX.limEq.trans hlim)
              (hsX.limEq ▸ hsX.letsEq ▸ hcodOk)
              (fun s hs => by
                rw [hsX.limEq, hsX.letsEq]
                rcases List.mem_cons.mp hs with rfl | hm
                · exact ⟨hargOk, hfrArg, hargBb0⟩
                · exact hsubs s hm)
              (fun a ha => by rw [hsX.limEq, hsX.letsEq]; exact hargs a (List.mem_cons_of_mem _ ha))
              (hsX.limEq ▸ hsX.letsEq ▸ hexpOk) (hsX.letsEq ▸ hfrExp)
              (nbEFrame_app_iff.mpr ⟨hfrFn, hfrArg⟩)
              (hsX.limEq ▸ hsX.letsEq ▸ hinfNext)
            exact ⟨fun retTy st' h => by
              obtain ⟨hi', hs', hcrRest, hretOk, hfrRet, tyOut, hinfOut, hdeOut, hrel⟩ := hrec.1 retTy st' h
              refine ⟨hi', hsX.trans hs', fun a ha => ?_,
                hsX.limEq ▸ hsX.letsEq ▸ hretOk, hsX.letsEq ▸ hfrRet, tyOut,
                hsX.limEq ▸ hsX.letsEq ▸ hinfOut, hsX.limEq ▸ hsX.letsEq ▸ hdeOut, hsX.letsEq ▸ hrel⟩
              rcases List.mem_cons.mp ha with rfl | hm
              · exact hcrArg
              · exact hsX.limEq ▸ hsX.letsEq ▸ hcrRest a hm,
              fun st' h => by obtain ⟨hi', hs'⟩ := hrec.2 st' h; exact ⟨hi', hsX.trans hs'⟩⟩
          by_cases heqI : hEqInstListClosed ta p.ty cSubsRev 0 = true
          · rw [ite_eq_left heqI]
            have hto := hEqInstListClosed_sound (fun s hs => (hsubs s hs).2.2) hdomOk.1 heqI
            have htaEq : expandLets st.lets ta.toExpr =
                (expandLets st.lets p.ty.toExpr).instantiateList
                  (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
              rw [hto, expandLets_instList_closed_p hinv.letsInv
                (fun s hs => ⟨(hsubs s hs).1.2.1, (hsubs s hs).2.2⟩)]
            exact hstep st1 hi1 hs1 (by rw [htaEq]; exact .refl)
          · rw [ite_eq_right heqI]
            have hilD := NbEWorkerState.instListClosedS_spec hi1 (d := 0) hdomOk.1 hsubsC0
            have hilDL := st1.instListClosedS_letsEq p.ty cSubsRev 0
            cases hr1a : st1.instListClosedS p.ty cSubsRev 0 with
            | mk dom' st1a =>
              rw [hr1a] at hilD hilDL; dsimp only at hilD hilDL ⊢
              have hs1a := NbERedStep.ofLetsEq hilD.2.2.2 hilDL
              have hs01a := hs1.trans hs1a
              have hdomExp : expandLets st.lets dom'.toExpr =
                  (expandLets st.lets p.ty.toExpr).instantiateList
                    (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
                rw [hilD.2.1, expandLets_instList_closed_p hinv.letsInv
                  (fun s hs => ⟨(hsubs s hs).1.2.1, (hsubs s hs).2.2⟩)]
              have hdomBel : dom'.toExpr.letsBelow st.lets.count.toNat := by
                rw [hilD.2.1]
                exact instantiateList_letsBelow
                  (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.1)
                  (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).2.2) 0 hdomOk.2.1
              have hdomCr : (expandLets st.lets dom'.toExpr).constsResolve (envAt st.taskLimit) = true := by
                rw [hdomExp]
                exact constsResolve_instantiateList _ _ 0 hdomOk.2.2 (fun y hy => by
                  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.2)
              have hdomOk' : NbEExprOk (envAt st.taskLimit) st.lets dom' := ⟨hilD.1, hdomBel, hdomCr⟩
              have hdomWs : (expandLets st.lets dom'.toExpr).wscopedB d = true := by
                have h0 := nbEFrame_wscopedB hfrSp
                rw [HExpr.toExpr, expandLets_forallE, Expr.instantiateList.eq_def] at h0
                simp only [Expr.wscopedB, Bool.and_eq_true] at h0
                rw [hdomExp]; exact h0.1
              have hde := nbeDefEq_sound (fuel := fuel) (useCache := true) htl htc hdLe hilD.2.2.1 (hs01a.limEq.trans hlim)
                (hs01a.limEq ▸ hs01a.letsEq ▸ htaOk) (hs01a.limEq ▸ hs01a.letsEq ▸ hdomOk')
                (hs01a.letsEq ▸ nbEFrame_wscopedB hfrTa) (hs01a.letsEq ▸ hdomWs)
              cases hr2 : nbeDefEq fuel taskCtx d true ta dom' st1a with
              | err st2 =>
                dsimp only; obtain ⟨hi2, hs2⟩ := hde.2 st2 hr2
                exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs01a.trans hs2⟩⟩
              | ok b st2 =>
                obtain ⟨hi2, hs2, hdeq⟩ := hde.1 b st2 hr2
                cases b with
                | false =>
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs01a.trans hs2⟩⟩
                | true =>
                  exact hstep st2 hi2 (hs01a.trans hs2) (by rw [← hdomExp]; exact hs01a.limEq ▸ hs01a.letsEq ▸ hdeq rfl)
      | none =>
        dsimp only
        have hilSp := NbEWorkerState.instListClosedS_spec hinv (d := 0) htyOk.1 hsubsC0
        have hilL := st.instListClosedS_letsEq tySpine cSubsRev 0
        cases hr0 : st.instListClosedS tySpine cSubsRev 0 with
        | mk sp' st0 =>
          rw [hr0] at hilSp hilL; dsimp only at hilSp hilL ⊢
          have hs0 := NbERedStep.ofLetsEq hilSp.2.2.2 hilL
          have hspExp : expandLets st.lets sp'.toExpr =
              (expandLets st.lets tySpine.toExpr).instantiateList
                (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
            rw [hilSp.2.1, expandLets_instList_closed_p hinv.letsInv
              (fun s hs => ⟨(hsubs s hs).1.2.1, (hsubs s hs).2.2⟩)]
          have hspBel : sp'.toExpr.letsBelow st.lets.count.toNat := by
            rw [hilSp.2.1]
            exact instantiateList_letsBelow
              (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.1)
              (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).2.2) 0 htyOk.2.1
          have hspCr : (expandLets st.lets sp'.toExpr).constsResolve (envAt st.taskLimit) = true := by
            rw [hspExp]
            exact constsResolve_instantiateList _ _ 0 htyOk.2.2 (fun y hy => by
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.2)
          have hspOk : NbEExprOk (envAt st.taskLimit) st.lets sp' := ⟨hilSp.1, hspBel, hspCr⟩
          have hw := nbeWhnf_sound (fuel := fuel) htl htc hdLe hilSp.2.2.1 (hs0.limEq.trans hlim)
            (hs0.limEq ▸ hs0.letsEq ▸ hspOk) (by rw [hs0.letsEq, hspExp]; exact nbEFrame_wscopedB hfrSp)
          cases hr1 : nbeWhnf fuel taskCtx d sp' st0 with
          | err st1 =>
            dsimp only; obtain ⟨hi1, hs1⟩ := hw.2 st1 hr1
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs0.trans hs1⟩⟩
          | ok wf st1 =>
            dsimp only; obtain ⟨hi1, hs1, hwfOk0, hwfWs0, hredWf0⟩ := hw.1 wf st1 hr1
            have hs01 := hs0.trans hs1
            have hwfOk := hs0.limEq ▸ hs0.letsEq ▸ hwfOk0
            have hwfWs := hs0.letsEq ▸ hwfWs0
            have hredWf : Red (envAt st.taskLimit) d
                ((expandLets st.lets tySpine.toExpr).instantiateList
                  (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0)
                (expandLets st.lets wf.toExpr) := by
              rw [← hspExp]; exact hs0.limEq ▸ hs0.letsEq ▸ hredWf0
            cases hfaW : hExprAsForall? wf with
            | none =>
              dsimp only
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs01⟩⟩
            | some p =>
              dsimp only
              obtain ⟨wh, wm, rfl⟩ := hExprAsForall?_eq_some_p hfaW
              obtain ⟨hdomOk, hcodOk⟩ := hwfOk.inv_forallE
              have hdomWs : (expandLets st.lets p.ty.toExpr).wscopedB d = true := by
                rw [HExpr.toExpr, expandLets_forallE, Expr.wscopedB, Bool.and_eq_true] at hwfWs; exact hwfWs.1
              have hinfArg := ih.inferPreAnn chkRes d arg st1 hdLe hi1 (hs01.limEq.trans hlim)
                (hs01.limEq ▸ hs01.letsEq ▸ hargIn) (hs01.letsEq ▸ hfrArg)
              cases hr2 : nbeInferPreAnn fuel taskCtx tLim chkRes d arg st1 with
              | err st2 =>
                dsimp only; obtain ⟨hi2, hs2⟩ := hinfArg.2 st2 hr2
                exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs01.trans hs2⟩⟩
              | ok ta st2 =>
                dsimp only; obtain ⟨hi2, hs2, hcrArg0, htaOk0, hfrTa0, hinfTa0⟩ := hinfArg.1 ta st2 hr2
                have hs02 := hs01.trans hs2
                have hcrArg := hs01.limEq ▸ hs01.letsEq ▸ hcrArg0
                have htaOk := hs01.limEq ▸ hs01.letsEq ▸ htaOk0
                have hfrTa := hs01.letsEq ▸ hfrTa0
                have hinfTa := hs01.limEq ▸ hs01.letsEq ▸ hinfTa0
                have hargOk : NbEExprOk (envAt st.taskLimit) st.lets arg := ⟨hargIn.1, hargIn.2.1, hcrArg⟩
                have hstepW : ∀ (stX : NbEWorkerState),
                    NbEWorkerInv ctxF envAt lps stX → NbERedStep st stX →
                    DefEq (envAt st.taskLimit) d (expandLets st.lets ta.toExpr) (expandLets st.lets p.ty.toExpr) →
                    (∀ retTy st', nbeCheckPreAnnAppSpine fuel taskCtx tLim chkRes d p.body [arg] rest expTy stX = .ok retTy st' →
                      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
                      (∀ a ∈ arg :: rest, (expandLets st.lets a.toExpr).constsResolve (envAt st.taskLimit) = true) ∧
                      NbEExprOk (envAt st.taskLimit) st.lets retTy ∧
                      NbEFrame d (expandLets st.lets retTy.toExpr) ∧
                      ∃ tyOut, Infer (envAt st.taskLimit) .full d
                          (Expr.mkAppN fnE ((arg :: rest).map (fun a => expandLets st.lets a.toExpr))) tyOut ∧
                        DefEq (envAt st.taskLimit) d tyOut (expandLets st.lets expTy.toExpr) ∧
                        NbECheckRetRel (expandLets st.lets retTy.toExpr) tyOut) ∧
                    (∀ st', nbeCheckPreAnnAppSpine fuel taskCtx tLim chkRes d p.body [arg] rest expTy stX = .err st' →
                      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
                  intro stX hiX hsX hdeq
                  have hinfNext : Infer (envAt st.taskLimit) .full d (.app fnE (expandLets st.lets arg.toExpr))
                      ((expandLets st.lets p.body.toExpr).instantiateList [expandLets st.lets arg.toExpr] 0) := by
                    rw [HExpr.toExpr, expandLets_forallE] at hredWf
                    have h0 := Infer.app hinfFn hredWf hinfTa hdeq
                    simpa [Expr.instantiateList_cons, Expr.instantiateList_nil] using h0
                  have hrec := ih.checkPreAnnAppSpine chkRes d (.app fnE (expandLets st.lets arg.toExpr))
                    p.body [arg] rest expTy stX hdLe hiX (hsX.limEq.trans hlim)
                    (hsX.limEq ▸ hsX.letsEq ▸ hcodOk)
                    (fun s hs => by
                      rcases List.mem_singleton.mp hs with rfl
                      rw [hsX.limEq, hsX.letsEq]; exact ⟨hargOk, hfrArg, hargBb0⟩)
                    (fun a ha => by rw [hsX.limEq, hsX.letsEq]; exact hargs a (List.mem_cons_of_mem _ ha))
                    (hsX.limEq ▸ hsX.letsEq ▸ hexpOk) (hsX.letsEq ▸ hfrExp)
                    (nbEFrame_app_iff.mpr ⟨hfrFn, hfrArg⟩)
                    (by rw [List.map_singleton, hsX.limEq, hsX.letsEq]; exact hinfNext)
                  exact ⟨fun retTy st' h => by
                    obtain ⟨hi', hs', hcrRest, hretOk, hfrRet, tyOut, hinfOut, hdeOut, hrel⟩ := hrec.1 retTy st' h
                    refine ⟨hi', hsX.trans hs', fun a ha => ?_,
                      hsX.limEq ▸ hsX.letsEq ▸ hretOk, hsX.letsEq ▸ hfrRet, tyOut,
                      hsX.limEq ▸ hsX.letsEq ▸ hinfOut, hsX.limEq ▸ hsX.letsEq ▸ hdeOut, hsX.letsEq ▸ hrel⟩
                    rcases List.mem_cons.mp ha with rfl | hm
                    · exact hcrArg
                    · exact hsX.limEq ▸ hsX.letsEq ▸ hcrRest a hm,
                    fun st' h => by obtain ⟨hi', hs'⟩ := hrec.2 st' h; exact ⟨hi', hsX.trans hs'⟩⟩
                by_cases heq : hexprEqFO ta p.ty = true
                · rw [ite_eq_left heq]
                  exact hstepW st2 hi2 hs02 (by rw [hexprEqFO_toExpr heq]; exact .refl)
                · rw [ite_eq_right heq]
                  have hde := nbeDefEq_sound (fuel := fuel) (useCache := true) htl htc hdLe hi2 (hs02.limEq.trans hlim)
                    (hs02.limEq ▸ hs02.letsEq ▸ htaOk) (hs02.limEq ▸ hs02.letsEq ▸ hdomOk)
                    (hs02.letsEq ▸ nbEFrame_wscopedB hfrTa) (hs02.letsEq ▸ hdomWs)
                  cases hr3 : nbeDefEq fuel taskCtx d true ta p.ty st2 with
                  | err st3 =>
                    dsimp only; obtain ⟨hi3, hs3⟩ := hde.2 st3 hr3
                    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi3, hs02.trans hs3⟩⟩
                  | ok b st3 =>
                    obtain ⟨hi3, hs3, hdeq⟩ := hde.1 b st3 hr3
                    cases b with
                    | false =>
                      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi3, hs02.trans hs3⟩⟩
                    | true =>
                      exact hstepW st3 hi3 (hs02.trans hs3) (hs02.limEq ▸ hs02.letsEq ▸ hdeq rfl)

/-! ### 4. `nbeInferPreAnn` -/

private theorem nbeInferPreAnn_succ (ctx : FinalHEnv .anon) (tLim : Nat) (chkRes : Bool)
    (depth : Nat) (e : HExpr .anon) (st : NbEWorkerState) :
    nbeInferPreAnn (fuel + 1) ctx tLim chkRes depth e st =
    match e with
    | .sort _ _ u => .ok (HExpr.mkSort (.succ u)) st
    | .fvar _ _ idx ty =>
      if Nat.blt idx depth then .ok ty st
      else if st.lets.checkLetFVar idx depth ty then .ok ty st
      else .err st
    | .const _ _ n us =>
      match ctx.findSlot? n with
      | none => .err st
      | some (slot, ci) =>
        if (chkRes && !Nat.ble slot.toNat tLim) || ci.isTowerEntry then .err st
        else
          let cv := ci.toConstantVal
          if Nat.beq us.length cv.levelParams.length then
            let ⟨ty, st1⟩ := nbeConstTyAt slot cv us st
            .ok ty st1
          else .err st
    | .lit _ _ (.natVal _) => if ctx.hasNat then .ok (HExpr.mkConst natName []) st else .err st
    | .lit _ _ (.strVal _) => if ctx.hasStr then .ok (HExpr.mkConst stringName []) st else .err st
    | .letE _ _ _ _ _ _ | .bvar _ _ _ => .err st
    | .forallE _ _ _ _ _ | .lam _ _ _ _ _ | .app _ _ _ _ | .proj _ _ _ _ _ =>
      let k := HExpr.fvarBound e
      if hHasNoLetFVar e && Nat.ble k depth then
        match st.inferC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some hit => .ok hit st
        | none =>
          match nbeInferPreAnnStep fuel ctx tLim chkRes k e st with
          | .err st1 => .err st1
          | .ok out st1 =>
            if hHasNoLetFVar out && HExpr.fvarBoundLe k out then .ok out (st1.setInfer e out k)
            else if HExpr.fvarBoundLe k out then .ok out st1
            else .err st1
      else nbeInferPreAnnStep fuel ctx tLim chkRes depth e st := rfl

private theorem nbeInferPreAnn_cached_body_sound
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbEPreAnnSound ctxF taskCtx envAt lps tLim fuel)
    (chkRes : Bool) (d : Nat) (e : HExpr .anon) (st : NbEWorkerState)
    (hdLe : d ≤ nbeLetFVarBase)
    (hinv : NbEWorkerInv ctxF envAt lps st) (hlim : st.taskLimit = UInt32.ofNat tLim)
    (he : NbEPreInOk (envAt st.taskLimit) st.lets chkRes e)
    (hfrE : NbEFrame d (expandLets st.lets e.toExpr)) :
    let k := HExpr.fvarBound e
    let body : NbEExprRes :=
      if hHasNoLetFVar e && Nat.ble k d then
        match st.inferC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some hit => .ok hit st
        | none =>
          match nbeInferPreAnnStep fuel taskCtx tLim chkRes k e st with
          | .err st1 => .err st1
          | .ok out st1 =>
            if hHasNoLetFVar out && HExpr.fvarBoundLe k out then .ok out (st1.setInfer e out k)
            else if HExpr.fvarBoundLe k out then .ok out st1
            else .err st1
      else nbeInferPreAnnStep fuel taskCtx tLim chkRes d e st
    (∀ out st', body = .ok out st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      (expandLets st.lets e.toExpr).constsResolve (envAt st.taskLimit) = true ∧
      NbEExprOk (envAt st.taskLimit) st.lets out ∧
      NbEFrame d (expandLets st.lets out.toExpr) ∧
      Infer (envAt st.taskLimit) .full d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
    (∀ st', body = .err st' → NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  dsimp only
  have htc' := htc st hlim
  let k := HExpr.fvarBound e
  have hkEq : k = fvarBoundDeep e.toExpr := he.1.fvarBound_eq
  by_cases hc : (hHasNoLetFVar e && Nat.ble k d) = true
  · rw [ite_eq_left hc]
    obtain ⟨hnoE, hkd0⟩ := (Bool.and_eq_true _ _).mp hc
    have hkd : k ≤ d := Nat.le_of_ble_eq_true hkd0
    have hkLeB : k ≤ nbeLetFVarBase := Nat.le_trans hkd hdLe
    have hkLt64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt hkLeB (by decide)
    have hexpE : expandLets st.lets e.toExpr = e.toExpr := expandLets_of_hHasNoLetFVar st.lets he.1 hnoE
    have hfvK : fvarBoundDeep (expandLets st.lets e.toExpr) ≤ k := by rw [hexpE, hkEq]; exact Nat.le_refl _
    have hfrK : NbEFrame k (expandLets st.lets e.toExpr) :=
      ⟨Expr.WScoped.of_wscopedB (wscopedB_of_fvarBoundDeep_le (nbEFrame_wscopedB hfrE) hfvK), hfrE.2.1, hfrE.2.2⟩
    cases hget : st.inferC.get? e k st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
    | some hit =>
      dsimp only
      obtain ⟨hW, hBel, hInf, hFv, _, hCrE, hCrH⟩ :=
        NbEWorkerInv.inferCache_hit htl hinv hinv.inferOk he.1 hkLt64 hfvK hget
      have hinfD := Ix.Kernel.Infer.lift_fvarBound (htl.storeClosed st.taskLimit) hkd hfvK hFv hInf
      exact ⟨fun out st' h => by
        obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
        exact ⟨hinv, .refl _, hCrE, ⟨hW, hBel, hCrH⟩, (rules_infer_fl htc'.envWF hinfD hfrE).1, hinfD⟩,
        fun _ h => nomatch h⟩
    | none =>
      dsimp only
      have hst := ih.inferPreAnnStep chkRes k e st hkLeB hinv hlim he hfrK
      cases hr1 : nbeInferPreAnnStep fuel taskCtx tLim chkRes k e st with
      | err st1 =>
        dsimp only; obtain ⟨hi1, hs1⟩ := hst.2 st1 hr1
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
      | ok out st1 =>
        dsimp only; obtain ⟨hi1, hs1, hcrE, hoOk, hfrO, hinfK⟩ := hst.1 out st1 hr1
        have hoWsK : (expandLets st.lets out.toExpr).wscopedB k = true := nbEFrame_wscopedB hfrO
        have hfvO : fvarBoundDeep (expandLets st.lets out.toExpr) ≤ k := fvarBoundDeep_le_of_wscopedB hoWsK
        have hinfD := Ix.Kernel.Infer.lift_fvarBound (htl.storeClosed st.taskLimit) hkd hfvK hfvO hinfK
        have hfrOD : NbEFrame d (expandLets st.lets out.toExpr) := nbEFrame_mono hkd hfrO
        by_cases hc1 : (hHasNoLetFVar out && HExpr.fvarBoundLe k out) = true
        · rw [ite_eq_left hc1]
          have hnoO : hHasNoLetFVar out = true := ((Bool.and_eq_true _ _).mp hc1).1
          have hexpO : expandLets st.lets out.toExpr = out.toExpr := expandLets_of_hHasNoLetFVar st.lets hoOk.1 hnoO
          have hC : (hIsCrossCacheSize e.metaW && hHasNoLetFVar e) = true →
              NbEInferCrossRel envAt .full st1.taskLimit st1.taskCaps e out := fun _ => by
            refine ⟨he.1, hoOk.1, hnoE, hnoO, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hs1.limEq, ← hkEq, ← hexpE, ← hexpO]; exact hinfK
            · rw [← hkEq, ← hexpO]; exact hfvO
            · rw [← hkEq, ← hexpO]; exact hoWsK
            · rw [hs1.limEq, ← hexpE]; exact hcrE
            · rw [hs1.limEq, ← hexpO]; exact hoOk.2.2
          have hT : (hIsCrossCacheSize e.metaW && hHasNoLetFVar e) = false →
              NbEInferTaskRel (envAt st1.taskLimit) st1.lets .full k e out := fun _ => by
            rw [hs1.limEq, hs1.letsEq]
            exact ⟨he.1, hoOk.1, he.2.1, hoOk.2.1, hinfK, hfvK, hfvO, hoWsK, hcrE, hoOk.2.2⟩
          obtain ⟨hi2, hs2⟩ := NbEWorkerInv.setInfer hi1 hkLt64 hC hT
          have hs02 := hs1.trans (NbERedStep.ofLetsEq hs2 (st1.setInfer_letsEq e out k))
          exact ⟨fun o st' h => by
            obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
            exact ⟨hi2, hs02, hcrE, hoOk, hfrOD, hinfD⟩,
            fun _ h => nomatch h⟩
        · rw [ite_eq_right hc1]
          by_cases hc2 : HExpr.fvarBoundLe k out = true
          · rw [ite_eq_left hc2]
            exact ⟨fun o st' h => by
              obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
              exact ⟨hi1, hs1, hcrE, hoOk, hfrOD, hinfD⟩,
              fun _ h => nomatch h⟩
          · rw [ite_eq_right hc2]
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
  · rw [ite_eq_right hc]
    exact ih.inferPreAnnStep chkRes d e st hdLe hinv hlim he hfrE

private theorem step_nbeInferPreAnn
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbEPreAnnSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ chkRes d e st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEPreInOk (envAt st.taskLimit) st.lets chkRes e →
      NbEFrame d (expandLets st.lets e.toExpr) →
      (∀ out st', nbeInferPreAnn (fuel + 1) taskCtx tLim chkRes d e st = .ok out st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (expandLets st.lets e.toExpr).constsResolve (envAt st.taskLimit) = true ∧
        NbEExprOk (envAt st.taskLimit) st.lets out ∧
        NbEFrame d (expandLets st.lets out.toExpr) ∧
        Infer (envAt st.taskLimit) .full d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
      (∀ st', nbeInferPreAnn (fuel + 1) taskCtx tLim chkRes d e st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro chkRes d e st hdLe hinv hlim he hfrE
  have htc' := htc st hlim
  rw [nbeInferPreAnn_succ]; dsimp only
  cases e with
  | sort _ _ u =>
    dsimp only
    exact ⟨fun out st' h => by
      obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
      refine ⟨hinv, .refl _, by rw [HExpr.toExpr, expandLets_sort]; rfl,
        ⟨.sort _, trivial, by rw [HExpr.toExpr_mkSort, expandLets_sort]; rfl⟩,
        by rw [HExpr.toExpr_mkSort, expandLets_sort]; exact nbEFrame_of_not_hasFvar rfl rfl, ?_⟩
      rw [HExpr.toExpr, expandLets_sort, HExpr.toExpr_mkSort, expandLets_sort]; exact .sort,
      fun _ h => nomatch h⟩
  | fvar hh mm idx ty =>
    dsimp only
    by_cases hlt : Nat.blt idx d = true
    · rw [ite_eq_left hlt]
      have hidxLt : idx < d := nat_lt_of_blt_p hlt
      have hexpF : expandLets st.lets (HExpr.fvar hh mm idx ty).toExpr = .fvar idx (expandLets st.lets ty.toExpr) :=
        expandLets_fvar_of_getVal_none st.lets (expandLets_getVal_none_of_lt_base st.lets (Nat.lt_of_lt_of_le hidxLt hdLe))
      have htyCr : (expandLets st.lets ty.toExpr).constsResolve (envAt st.taskLimit) = true :=
        he.2.2.2 (idx, expandLets st.lets ty.toExpr) (by rw [hexpF]; simp [Expr.fvarLeaves])
      have hinfF : Infer (envAt st.taskLimit) .full d (expandLets st.lets (HExpr.fvar hh mm idx ty).toExpr)
          (expandLets st.lets ty.toExpr) := by rw [hexpF]; exact .fvar hidxLt
      exact ⟨fun out st' h => by
        obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
        exact ⟨hinv, .refl _, by rw [hexpF]; exact htyCr, ⟨he.1.inv_fvar, he.2.1.2, htyCr⟩,
          (rules_infer_fl htc'.envWF hinfF hfrE).1, hinfF⟩,
        fun _ h => nomatch h⟩
    · rw [ite_eq_right hlt]
      by_cases hchk : st.lets.checkLetFVar idx d ty = true
      · rw [ite_eq_left hchk]
        have hchk0 := hchk; unfold NbELetStore.checkLetFVar at hchk0
        by_cases hltB : Nat.blt idx nbeLetFVarBase = true
        · rw [ite_eq_left hltB] at hchk0; exact nomatch hchk0
        · rw [ite_eq_right hltB] at hchk0
          simp only [Bool.and_eq_true] at hchk0
          obtain ⟨⟨⟨⟨hkc, hvs⟩, _⟩, hdle⟩, htyEq⟩ := hchk0
          have hkc' : idx - nbeLetFVarBase < st.lets.count.toNat := nat_lt_of_blt_p hkc
          have hdle' : st.lets.getDepth (idx - nbeLetFVarBase) ≤ d := Nat.le_of_ble_eq_true hdle
          have htyTo : ty.toExpr = (st.lets.tys.getD (idx - nbeLetFVarBase) HExpr.dummy).toExpr :=
            hexprEqFO_toExpr htyEq
          have hgv : st.lets.getVal? idx = some (st.lets.vals.getD (idx - nbeLetFVarBase) HExpr.dummy) := by
            unfold NbELetStore.getVal?; rw [ite_eq_right hltB]; dsimp only
            rw [ite_eq_left (by simp [hkc, hvs])]
          have hexpF : expandLets st.lets (HExpr.fvar hh mm idx ty).toExpr =
              expandLets st.lets (st.lets.vals.getD (idx - nbeLetFVarBase) HExpr.dummy).toExpr :=
            expandLets_fvar_of_getVal_some hinv.letsInv.wf hgv
          have hsem := hinv.letsInv.sem (idx - nbeLetFVarBase) hkc'
          have hvalCr : (expandLets st.lets (HExpr.fvar hh mm idx ty).toExpr).constsResolve (envAt st.taskLimit) = true := by
            rw [hexpF]; exact hsem.2.2.2.2.2.1
          have htyCr : (expandLets st.lets ty.toExpr).constsResolve (envAt st.taskLimit) = true := by
            rw [htyTo]; exact hsem.2.2.2.2.2.2.1
          have hinfFull : Infer (envAt st.taskLimit) .full d
              (expandLets st.lets (HExpr.fvar hh mm idx ty).toExpr) (expandLets st.lets ty.toExpr) := by
            rw [hexpF, htyTo]
            exact Ix.Kernel.Infer.lift_fvarBound (htl.storeClosed st.taskLimit) hdle'
              hsem.2.1 hsem.2.2.1 hsem.2.2.2.2.2.2.2.2
          exact ⟨fun out st' h => by
            obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
            exact ⟨hinv, .refl _, hvalCr, ⟨he.1.inv_fvar, he.2.1.2, htyCr⟩,
              (rules_infer_fl htc'.envWF hinfFull hfrE).1, hinfFull⟩,
            fun _ h => nomatch h⟩
      · rw [ite_eq_right hchk]
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
  | const hh mm n us =>
    dsimp only
    cases hfs : taskCtx.findSlot? n with
    | none =>
      dsimp only
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
    | some p =>
      rcases p with ⟨slot, ci⟩; dsimp only
      by_cases hbad : ((chkRes && !Nat.ble slot.toNat tLim) || ci.isTowerEntry) = true
      · rw [ite_eq_left hbad]
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
      · rw [ite_eq_right hbad]
        have hnt : ci.isTowerEntry = false := by cases h0 : ci.isTowerEntry <;> simp [h0] at hbad ⊢
        have hfind : (envAt st.taskLimit).find? n = some ci.toConstInfo ∧ ci.Wf := by
          cases chkRes with
          | true =>
            have hle : slot.toNat ≤ tLim := by
              cases h0 : Nat.ble slot.toNat tLim with
              | true => exact Nat.le_of_ble_eq_true h0
              | false => simp [h0] at hbad
            exact htc'.findSlot_of_le_limit hfs hle
          | false =>
            have hhis : ((envAt st.taskLimit).find? n).isSome = true := by
              have h0 := he.2.2.1 rfl; rw [HExpr.toExpr, expandLets_const] at h0; exact h0
            exact htc'.findSlot_of_isSome hfs hhis
        obtain ⟨hfe, hciWf⟩ := hfind
        by_cases hlen : Nat.beq us.length ci.toConstantVal.levelParams.length = true
        · rw [ite_eq_left hlen]
          have hct := nbeConstTyAt_spec htl htc' hinv hfs hnt hfe hciWf (us := us)
          cases hr : nbeConstTyAt slot ci.toConstantVal us st with
          | mk ty st1 =>
            rw [hr] at hct; dsimp only at hct ⊢
            have htyOk := NbEExprOk.of_noLet (lts := st.lets) hct.1 hct.2.1 hct.2.2.2.1
            have hlenE : us.length = ci.toConstInfo.toConstantVal.levelParams.length := by
              rw [← ci.toConstInfo_toConstantVal]; exact Nat.eq_of_beq_eq_true hlen
            have hinfC : Infer (envAt st.taskLimit) .full d
                (expandLets st.lets (HExpr.const hh mm n us).toExpr) (expandLets st.lets ty.toExpr) := by
              rw [HExpr.toExpr, expandLets_const, expandLets_of_hHasNoLetFVar _ hct.1 hct.2.1, hct.2.2.1]
              have hcvEq := ci.toConstInfo_toConstantVal
              have hlp : ci.toConstantVal.levelParams = ci.toConstInfo.toConstantVal.levelParams :=
                congrArg ConstantVal.levelParams hcvEq
              have hty : ci.toConstantVal.type.toExpr = ci.toConstInfo.toConstantVal.type :=
                congrArg ConstantVal.type hcvEq
              rw [hlp, hty]
              exact .const hfe (by cases ci <;> simp [HConstInfo.isTowerEntry, HConstInfo.toConstInfo, ConstantInfo.isTowerEntry] at hnt ⊢) hlenE
            exact ⟨fun out st' h => by
              obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
              exact ⟨hct.2.2.2.2.2.1, hct.2.2.2.2.2.2,
                by rw [HExpr.toExpr, expandLets_const, Expr.constsResolve, hfe]; rfl,
                htyOk, (rules_infer_fl htc'.envWF hinfC hfrE).1, hinfC⟩,
              fun _ h => nomatch h⟩
        · rw [ite_eq_right hlen]
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
  | lit hh mm l =>
    cases l with
    | natVal n =>
      dsimp only
      by_cases hn : taskCtx.hasNat = true
      · rw [ite_eq_left hn]
        have hns : Ix.Kernel.natLitSupported (envAt st.taskLimit) = true := htc'.agree.caps.1 ▸ hn
        obtain ⟨hn1, hn2, hn3⟩ := Ix.Kernel.constsResolve_natLit_of_supported hns
        exact ⟨fun out st' h => by
          obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
          refine ⟨hinv, .refl _, by rw [HExpr.toExpr, expandLets_lit]; simp [Expr.constsResolve, hn1, hn2, hn3],
            ⟨.const _ _, trivial, by rw [HExpr.toExpr_mkConst, expandLets_const]; exact hn1⟩,
            by rw [HExpr.toExpr_mkConst, expandLets_const]; exact nbEFrame_of_not_hasFvar rfl rfl, ?_⟩
          rw [HExpr.toExpr, expandLets_lit, HExpr.toExpr_mkConst, expandLets_const]; exact .natLit hns,
          fun _ h => nomatch h⟩
      · rw [ite_eq_right hn]
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
    | strVal s =>
      dsimp only
      by_cases hs : taskCtx.hasStr = true
      · rw [ite_eq_left hs]
        have hss : Ix.Kernel.strLitSupported (envAt st.taskLimit) = true := htc'.agree.caps.2.1 ▸ hs
        obtain ⟨hns, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := Ix.Kernel.constsResolve_strLit_of_supported hss
        obtain ⟨hn1, hn2, hn3⟩ := Ix.Kernel.constsResolve_natLit_of_supported hns
        exact ⟨fun out st' h => by
          obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
          refine ⟨hinv, .refl _,
            by rw [HExpr.toExpr, expandLets_lit]; simp [Expr.constsResolve, hn1, hn2, hn3, hs1, hs2, hs3, hs4, hs5, hs6, hs7],
            ⟨.const _ _, trivial, by rw [HExpr.toExpr_mkConst, expandLets_const]; exact hs1⟩,
            by rw [HExpr.toExpr_mkConst, expandLets_const]; exact nbEFrame_of_not_hasFvar rfl rfl, ?_⟩
          rw [HExpr.toExpr, expandLets_lit, HExpr.toExpr_mkConst, expandLets_const]; exact .strLit hss,
          fun _ h => nomatch h⟩
      · rw [ite_eq_right hs]
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
  | letE _ _ _ _ _ _ | bvar _ _ _ =>
    dsimp only
    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
  | forallE hh mm ty b mb =>
    exact nbeInferPreAnn_cached_body_sound htl htc ih chkRes d (HExpr.forallE hh mm ty b mb) st hdLe hinv hlim he hfrE
  | lam hh mm ty b mb =>
    exact nbeInferPreAnn_cached_body_sound htl htc ih chkRes d (HExpr.lam hh mm ty b mb) st hdLe hinv hlim he hfrE
  | app hh mm f a =>
    exact nbeInferPreAnn_cached_body_sound htl htc ih chkRes d (HExpr.app hh mm f a) st hdLe hinv hlim he hfrE
  | proj hh mm sn i pe =>
    exact nbeInferPreAnn_cached_body_sound htl htc ih chkRes d (HExpr.proj hh mm sn i pe) st hdLe hinv hlim he hfrE

/-! ### 5. `nbeInferPreAnnStep` -/

private theorem nbeInferPreAnnStep_succ (ctx : FinalHEnv .anon) (tLim : Nat) (chkRes : Bool)
    (depth : Nat) (e : HExpr .anon) (st : NbEWorkerState) :
    nbeInferPreAnnStep (fuel + 1) ctx tLim chkRes depth e st =
    match e with
    | .forallE _ _ ty body mb =>
      if !Nat.blt depth nbeLetFVarBase then .err st
      else
        match nbeInferPreAnn fuel ctx tLim chkRes depth ty st with
        | .err st1 => .err st1
        | .ok sty st1 =>
          match nbeWhnf fuel ctx depth sty st1 with
          | .err st2 => .err st2
          | .ok wty st2 =>
            match hExprAsSort? wty with
            | none => .err st2
            | some u =>
              let ⟨fv, st2a⟩ := st2.internFVarS depth ty
              match nbeInferPreAnnForallTele fuel ctx tLim chkRes (depth + 1) body [fv] st2a with
              | .err st3 => .err st3
              | .ok v pv st3 =>
                if pwEqFO pv mb.pw then .ok (HExpr.mkSort (.imax u v)) st3
                else .err st3
    | .lam _ _ ty body mb =>
      if Nat.beq (HExpr.bvarBound e) 0 && Nat.ble (HExpr.fvarBound e) depth then
        nbeInferPreAnnLamTele fuel ctx tLim chkRes depth 0 e [] st
      else if !Nat.blt depth nbeLetFVarBase then .err st
      else
        match nbeInferPreAnn fuel ctx tLim chkRes depth ty st with
        | .err st1 => .err st1
        | .ok sty st1 =>
          match nbeWhnf fuel ctx depth sty st1 with
          | .err st2 => .err st2
          | .ok wty st2 =>
            match hExprAsSort? wty with
            | none => .err st2
            | some _ =>
              let ⟨fv, st20⟩ := st2.internFVarS depth ty
              let ⟨bOpen, st2a⟩ := st20.inst1S body fv 0
              match nbeInferPreAnn fuel ctx tLim chkRes (depth + 1) bOpen st2a with
              | .err st3 => .err st3
              | .ok bt st3 =>
                let pwOkRes : Bool × NbEWorkerState :=
                  match nbeLamPw st3.lets body with
                  | some pwI => (pwEqFO mb.pw pwI, st3)
                  | none =>
                    let (pwOpt, st4) := nbeTypeSortPW fuel ctx (depth + 1) bt st3
                    match pwOpt with
                    | some pw => (pwEqFO pw mb.pw, st4)
                    | none => (false, st4)
                if pwOkRes.1 then
                  let ⟨bAbs, st5⟩ := pwOkRes.2.abstract1S bt depth 0
                  let ⟨res, st6⟩ := st5.internForallES ty bAbs mb
                  .ok res st6
                else .err pwOkRes.2
    | .app _ _ _ _ =>
      let sp := hCollectAppSpineAcc e []
      match nbeInferPreAnn fuel ctx tLim chkRes depth sp.fn st with
      | .err st1 => .err st1
      | .ok tf st1 =>
        nbeInferPreAnnAppSpine fuel ctx tLim chkRes depth tf [] sp.args st1
    | .proj _ _ sn i pe =>
      if chkRes && !ctx.hasAt tLim sn then .err st
      else
        match nbeInferPreAnn fuel ctx tLim chkRes depth pe st with
        | .err st1 => .err st1
        | .ok tpe st1 =>
          match nbeWhnf fuel ctx depth tpe st1 with
          | .err st2 => .err st2
          | .ok te st2 =>
            let sp := hCollectAppSpineRev te
            match hExprAsConst? sp.fn with
            | none => .err st2
            | some hd =>
              match ctx.findProj? hd.name i with
              | some entry =>
                if keyEqArr hd.name sn && Nat.beq sp.argsRev.length entry.numParams &&
                    Nat.beq hd.levels.length entry.levelParams.length &&
                    entry.fireOk hd.levels then
                  nbeProjEntryTypeAtClosedRevS entry hd.levels sp.argsRev pe st2
                else .err st2
              | none => .err st2
    | _ => nbeInferPreAnn fuel ctx tLim chkRes depth e st := rfl

private theorem step_nbeInferPreAnnStep
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbEPreAnnSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ chkRes d e st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEPreInOk (envAt st.taskLimit) st.lets chkRes e →
      NbEFrame d (expandLets st.lets e.toExpr) →
      (∀ out st', nbeInferPreAnnStep (fuel + 1) taskCtx tLim chkRes d e st = .ok out st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (expandLets st.lets e.toExpr).constsResolve (envAt st.taskLimit) = true ∧
        NbEExprOk (envAt st.taskLimit) st.lets out ∧
        NbEFrame d (expandLets st.lets out.toExpr) ∧
        Infer (envAt st.taskLimit) .full d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
      (∀ st', nbeInferPreAnnStep (fuel + 1) taskCtx tLim chkRes d e st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro chkRes d e st hdLe hinv hlim he hfrE
  have htc' := htc st hlim
  rw [nbeInferPreAnnStep_succ]; dsimp only
  cases e with
  | forallE hh mm ty body mb =>
    dsimp only
    by_cases hdb : (!Nat.blt d nbeLetFVarBase) = true
    · rw [ite_eq_left hdb]
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
    · rw [ite_eq_right hdb]
      have hdLt : d < nbeLetFVarBase := by
        cases hb : Nat.blt d nbeLetFVarBase with
        | true => exact nat_lt_of_blt_p hb
        | false => simp [hb] at hdb
      obtain ⟨htyW, hbdW⟩ := he.1.inv_forallE
      obtain ⟨hfrTy, hfrFv, hfrBo⟩ := nbEFrame_forallE_inv (by rw [HExpr.toExpr, expandLets_forallE] at hfrE; exact hfrE)
      have htyIn : NbEPreInOk (envAt st.taskLimit) st.lets chkRes ty :=
        ⟨htyW, he.2.1.1,
         fun h => by have h0 := he.2.2.1 h; rw [HExpr.toExpr, expandLets_forallE, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.1,
         fun l hl => he.2.2.2 l (by rw [HExpr.toExpr, expandLets_forallE]; simp [Expr.fvarLeaves, hl])⟩
      have hinfTy := ih.inferPreAnn chkRes d ty st hdLe hinv hlim htyIn hfrTy
      cases hr1 : nbeInferPreAnn fuel taskCtx tLim chkRes d ty st with
      | err st1 =>
        dsimp only; obtain ⟨hi1, hs1⟩ := hinfTy.2 st1 hr1
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
      | ok sty st1 =>
        dsimp only; obtain ⟨hi1, hs1, hcrTy, hstyOk, hfrSty, hinfT⟩ := hinfTy.1 sty st1 hr1
        have hw := nbeWhnf_sound (fuel := fuel) htl htc hdLe hi1 (hs1.limEq.trans hlim)
          (hs1.limEq ▸ hs1.letsEq ▸ hstyOk) (hs1.letsEq ▸ nbEFrame_wscopedB hfrSty)
        cases hr2 : nbeWhnf fuel taskCtx d sty st1 with
        | err st2 =>
          dsimp only; obtain ⟨hi2, hs2⟩ := hw.2 st2 hr2
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs1.trans hs2⟩⟩
        | ok wty st2 =>
          dsimp only; obtain ⟨hi2, hs2, _, _, hredW0⟩ := hw.1 wty st2 hr2
          have hs02 := hs1.trans hs2
          cases hsu : hExprAsSort? wty with
          | none =>
            dsimp only
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs02⟩⟩
          | some u =>
            dsimp only
            have hwEq := hExprAsSort?_eq_some_p hsu
            have hredU : Red (envAt st.taskLimit) d (expandLets st.lets sty.toExpr) (.sort u) := by
              have h0 := hs1.limEq ▸ hs1.letsEq ▸ hredW0; rw [hwEq, expandLets_sort] at h0; exact h0
            have hfvSp := NbEWorkerState.internFVarS_spec hi2 d htyW
            have hfvL := st2.internFVarS_letsEq d ty
            cases hr2a : st2.internFVarS d ty with
            | mk fv st2a =>
              rw [hr2a] at hfvSp hfvL; dsimp only at hfvSp hfvL ⊢
              have hs2a := NbERedStep.ofLetsEq hfvSp.2.2.2 hfvL
              have hs02a := hs02.trans hs2a
              have hfvExp : expandLets st.lets fv.toExpr = .fvar d (expandLets st.lets ty.toExpr) := by
                rw [hfvSp.2.1, expandLets_fvar_of_getVal_none st.lets (expandLets_getVal_none_of_lt_base st.lets hdLt)]
              have hfvOk : NbEExprOk (envAt st.taskLimit) st.lets fv :=
                ⟨hfvSp.1, by rw [hfvSp.2.1]; exact ⟨fun hge => absurd hdLt (Nat.not_lt_of_ge hge), he.2.1.1⟩,
                 by rw [hfvExp]; exact hcrTy⟩
              have hboEq : (expandLets st.lets body.toExpr).instantiateList ([fv].map (fun s => expandLets st.lets s.toExpr)) 0 =
                  (expandLets st.lets body.toExpr).instantiate1 (.fvar d (expandLets st.lets ty.toExpr)) 0 := by
                simp only [List.map_singleton, hfvExp, Expr.instantiateList_cons, Expr.instantiateList_nil]
              have hcrBo : chkRes = false →
                  ((expandLets st.lets body.toExpr).instantiateList ([fv].map (fun s => expandLets st.lets s.toExpr)) 0).constsResolve (envAt st.taskLimit) = true := by
                intro hcf; rw [hboEq]
                have h0 := he.2.2.1 hcf; rw [HExpr.toExpr, expandLets_forallE, Expr.constsResolve, Bool.and_eq_true] at h0
                exact constsResolve_instantiate1_p h0.2 hcrTy
              have hfvrBo : NbEFVarTypesRes (envAt st.taskLimit)
                  ((expandLets st.lets body.toExpr).instantiateList ([fv].map (fun s => expandLets st.lets s.toExpr)) 0) := by
                rw [hboEq]
                exact nbEFVarTypesRes_instantiate1
                  (fun l hl => he.2.2.2 l (by rw [HExpr.toExpr, expandLets_forallE]; simp [Expr.fvarLeaves, hl]))
                  (nbEFVarTypesRes_of_constsResolve hcrTy)
              have hft := ih.inferPreAnnForallTele chkRes (d + 1) body [fv] st2a (by omega)
                hfvSp.2.2.1 (hs02a.limEq.trans hlim) hbdW (hs02a.letsEq ▸ he.2.1.2)
                (fun s hs => by
                  rcases List.mem_singleton.mp hs with rfl
                  rw [hs02a.limEq, hs02a.letsEq]
                  exact ⟨hfvOk, by rw [hfvExp]; exact hfrFv, by rw [hfvSp.2.1]; rfl⟩)
                (by rw [hs02a.letsEq, hboEq]; exact hfrBo)
                (by rw [hs02a.limEq, hs02a.letsEq]; exact hcrBo)
                (by rw [hs02a.limEq, hs02a.letsEq]; exact hfvrBo)
              cases hr3 : nbeInferPreAnnForallTele fuel taskCtx tLim chkRes (d + 1) body [fv] st2a with
              | err st3 =>
                dsimp only; obtain ⟨hi3, hs3⟩ := hft.2 st3 hr3
                exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi3, hs02a.trans hs3⟩⟩
              | ok v pv st3 =>
                dsimp only; obtain ⟨hi3, hs3, hpvEq, hcrBo0, sb, hinfSb0, hredSb0⟩ := hft.1 v pv st3 hr3
                have hs03 := hs02a.trans hs3
                rw [hs02a.limEq, hs02a.letsEq, hboEq] at hcrBo0 hinfSb0
                rw [hs02a.limEq] at hredSb0
                by_cases hpw : pwEqFO pv mb.pw = true
                · rw [ite_eq_left hpw]
                  have hpwEq : Level.zeronessOf v = mb.pw :=
                    hpvEq ▸ beq_iff_eq.mp (pwEqFO_eq pv mb.pw ▸ hpw)
                  exact ⟨fun out st' h => by
                    obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
                    refine ⟨hi3, hs03, ?_,
                      ⟨.sort _, trivial, by rw [HExpr.toExpr_mkSort, expandLets_sort]; rfl⟩,
                      by rw [HExpr.toExpr_mkSort, expandLets_sort]; exact nbEFrame_of_not_hasFvar rfl rfl, ?_⟩
                    · rw [HExpr.toExpr, expandLets_forallE, Expr.constsResolve, Bool.and_eq_true]
                      exact ⟨hcrTy, constsResolve_of_instantiate1 hcrBo0⟩
                    · rw [HExpr.toExpr, expandLets_forallE, HExpr.toExpr_mkSort, expandLets_sort]
                      exact .forallE hinfT hredU hinfSb0 hredSb0 hpwEq,
                    fun _ h => nomatch h⟩
                · rw [ite_eq_right hpw]
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi3, hs03⟩⟩
  | lam hh mm ty body mb =>
    dsimp only
    let eLam := HExpr.lam hh mm ty body mb
    by_cases htele : (Nat.beq (HExpr.bvarBound eLam) 0 && Nat.ble (HExpr.fvarBound eLam) d) = true
    · rw [ite_eq_left htele]
      obtain ⟨hbb0, hfv0⟩ := (Bool.and_eq_true _ _).mp htele
      have hbbE : eLam.toExpr.bvarBound = 0 := he.1.bvarBound_eq ▸ Nat.eq_of_beq_eq_true hbb0
      have hfvLe : fvarBoundDeep eLam.toExpr ≤ d := he.1.fvarBound_eq ▸ Nat.le_of_ble_eq_true hfv0
      have hnoE : hHasNoLetFVar eLam = true := by
        unfold hHasNoLetFVar; exact Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true hfv0) hdLe)
      have hexpE : expandLets st.lets eLam.toExpr = eLam.toExpr := expandLets_of_hHasNoLetFVar st.lets he.1 hnoE
      have hwsE : eLam.toExpr.wscopedB d = true := hexpE ▸ nbEFrame_wscopedB hfrE
      have hlt := ih.inferPreAnnLamTele chkRes d 0 eLam [] st (by omega) hinv hlim he.1 hnoE
        (fun _ hx => nomatch hx) rfl trivial hwsE (by omega)
        (by rw [List.map_nil, Expr.instantiateList_nil, Nat.add_zero, ← hexpE]; exact hfrE)
        (by rw [List.map_nil, Expr.instantiateList_nil, ← hexpE]; exact he.2.2.1)
        (by rw [List.map_nil, Expr.instantiateList_nil, ← hexpE]; exact he.2.2.2)
      exact ⟨fun out st' h => by
        obtain ⟨hi', hs', hcrE, hoOk, _, rawTy, hinf0, hrawEq⟩ := hlt.1 out st' h
        simp only [List.map_nil, Expr.instantiateList_nil, Nat.add_zero, abstractRange_zero] at hinf0 hrawEq
        have hinfOut : Infer (envAt st.taskLimit) .full d (expandLets st.lets eLam.toExpr) (expandLets st.lets out.toExpr) := by
          rw [hexpE, hrawEq]; exact hinf0
        exact ⟨hi', hs', hexpE.symm ▸ hcrE, hoOk, (rules_infer_fl htc'.envWF hinfOut hfrE).1, hinfOut⟩,
        hlt.2⟩
    · rw [ite_eq_right htele]
      by_cases hdb : (!Nat.blt d nbeLetFVarBase) = true
      · rw [ite_eq_left hdb]
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
      · rw [ite_eq_right hdb]
        have hdLt : d < nbeLetFVarBase := by
          cases hb : Nat.blt d nbeLetFVarBase with
          | true => exact nat_lt_of_blt_p hb
          | false => simp [hb] at hdb
        obtain ⟨htyW, hbdW⟩ := he.1.inv_lam
        obtain ⟨hfrTy, hfrFv, hfrBo⟩ := nbEFrame_lam_inv (by rw [HExpr.toExpr, expandLets_lam] at hfrE; exact hfrE)
        have htyIn : NbEPreInOk (envAt st.taskLimit) st.lets chkRes ty :=
          ⟨htyW, he.2.1.1,
           fun h => by have h0 := he.2.2.1 h; rw [HExpr.toExpr, expandLets_lam, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.1,
           fun l hl => he.2.2.2 l (by rw [HExpr.toExpr, expandLets_lam]; simp [Expr.fvarLeaves, hl])⟩
        have hinfTy := ih.inferPreAnn chkRes d ty st hdLe hinv hlim htyIn hfrTy
        cases hr1 : nbeInferPreAnn fuel taskCtx tLim chkRes d ty st with
        | err st1 =>
          dsimp only; obtain ⟨hi1, hs1⟩ := hinfTy.2 st1 hr1
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
        | ok sty st1 =>
          dsimp only; obtain ⟨hi1, hs1, hcrTy, hstyOk, hfrSty, hinfT⟩ := hinfTy.1 sty st1 hr1
          have hw := nbeWhnf_sound (fuel := fuel) htl htc hdLe hi1 (hs1.limEq.trans hlim)
            (hs1.limEq ▸ hs1.letsEq ▸ hstyOk) (hs1.letsEq ▸ nbEFrame_wscopedB hfrSty)
          cases hr2 : nbeWhnf fuel taskCtx d sty st1 with
          | err st2 =>
            dsimp only; obtain ⟨hi2, hs2⟩ := hw.2 st2 hr2
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs1.trans hs2⟩⟩
          | ok wty st2 =>
            dsimp only; obtain ⟨hi2, hs2, _, _, hredW0⟩ := hw.1 wty st2 hr2
            have hs02 := hs1.trans hs2
            cases hsu : hExprAsSort? wty with
            | none =>
              dsimp only
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs02⟩⟩
            | some u =>
              dsimp only
              have hwEq := hExprAsSort?_eq_some_p hsu
              have hredU : Red (envAt st.taskLimit) d (expandLets st.lets sty.toExpr) (.sort u) := by
                have h0 := hs1.limEq ▸ hs1.letsEq ▸ hredW0; rw [hwEq, expandLets_sort] at h0; exact h0
              have hfvSp := NbEWorkerState.internFVarS_spec hi2 d htyW
              have hfvL := st2.internFVarS_letsEq d ty
              cases hr20 : st2.internFVarS d ty with
              | mk fv st20 =>
                rw [hr20] at hfvSp hfvL; dsimp only at hfvSp hfvL ⊢
                have hs20 := NbERedStep.ofLetsEq hfvSp.2.2.2 hfvL
                have hs020 := hs02.trans hs20
                have hfvExp : expandLets st.lets fv.toExpr = .fvar d (expandLets st.lets ty.toExpr) := by
                  rw [hfvSp.2.1, expandLets_fvar_of_getVal_none st.lets (expandLets_getVal_none_of_lt_base st.lets hdLt)]
                have hfvBel : fv.toExpr.letsBelow st.lets.count.toNat := by
                  rw [hfvSp.2.1]; exact ⟨fun hge => absurd hdLt (Nat.not_lt_of_ge hge), he.2.1.1⟩
                have hi1Sp := NbEWorkerState.inst1S_spec hfvSp.2.2.1 (d := 0) hbdW hfvSp.1
                have hi1L := st20.inst1S_letsEq body fv 0
                cases hr2a : st20.inst1S body fv 0 with
                | mk bOpen st2a =>
                  rw [hr2a] at hi1Sp hi1L; dsimp only at hi1Sp hi1L ⊢
                  have hs2a := NbERedStep.ofLetsEq hi1Sp.2.2.2 hi1L
                  have hs02a := hs020.trans hs2a
                  have hboExp : expandLets st.lets bOpen.toExpr =
                      (expandLets st.lets body.toExpr).instantiate1 (.fvar d (expandLets st.lets ty.toExpr)) 0 := by
                    rw [hi1Sp.2.1, expandLets_instantiate1 hinv.letsInv, hfvExp]
                  have hboBel : bOpen.toExpr.letsBelow st.lets.count.toNat := by
                    rw [hi1Sp.2.1]; exact instantiate1_letsBelow hfvBel 0 he.2.1.2
                  have hboIn : NbEPreInOk (envAt st2a.taskLimit) st2a.lets chkRes bOpen := by
                    rw [hs02a.limEq, hs02a.letsEq]
                    refine ⟨hi1Sp.1, hboBel, fun hcf => ?_, ?_⟩
                    · rw [hboExp]
                      have h0 := he.2.2.1 hcf; rw [HExpr.toExpr, expandLets_lam, Expr.constsResolve, Bool.and_eq_true] at h0
                      exact constsResolve_instantiate1_p h0.2 hcrTy
                    · rw [hboExp]
                      exact nbEFVarTypesRes_instantiate1
                        (fun l hl => he.2.2.2 l (by rw [HExpr.toExpr, expandLets_lam]; simp [Expr.fvarLeaves, hl]))
                        (nbEFVarTypesRes_of_constsResolve hcrTy)
                  have hinfB := ih.inferPreAnn chkRes (d + 1) bOpen st2a (by omega)
                    hi1Sp.2.2.1 (hs02a.limEq.trans hlim) hboIn (by rw [hs02a.letsEq, hboExp]; exact hfrBo)
                  cases hr3 : nbeInferPreAnn fuel taskCtx tLim chkRes (d + 1) bOpen st2a with
                  | err st3 =>
                    dsimp only; obtain ⟨hi3, hs3⟩ := hinfB.2 st3 hr3
                    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi3, hs02a.trans hs3⟩⟩
                  | ok bt st3 =>
                    dsimp only; obtain ⟨hi3, hs3, hcrBo0, hbtOk0, hfrBt0, hinfBt0⟩ := hinfB.1 bt st3 hr3
                    have hs03 := hs02a.trans hs3
                    rw [hs02a.limEq, hs02a.letsEq, hboExp] at hcrBo0 hinfBt0
                    have hbtOk := hs02a.limEq ▸ hs02a.letsEq ▸ hbtOk0
                    have hfrBt := hs02a.letsEq ▸ hfrBt0
                    have hcrLam : (expandLets st.lets eLam.toExpr).constsResolve (envAt st.taskLimit) = true := by
                      rw [HExpr.toExpr, expandLets_lam, Expr.constsResolve, Bool.and_eq_true]
                      exact ⟨hcrTy, constsResolve_of_instantiate1 hcrBo0⟩
                    have hpwSpec :
                        let pwOkRes : Bool × NbEWorkerState :=
                          match nbeLamPw st3.lets body with
                          | some pwI => (pwEqFO mb.pw pwI, st3)
                          | none =>
                            let (pwOpt, st4) := nbeTypeSortPW fuel taskCtx (d + 1) bt st3
                            match pwOpt with
                            | some pw => (pwEqFO pw mb.pw, st4)
                            | none => (false, st4)
                        NbEWorkerInv ctxF envAt lps pwOkRes.2 ∧ NbERedStep st3 pwOkRes.2 ∧
                        (pwOkRes.1 = true →
                          Infer (envAt st.taskLimit) .full d (expandLets st.lets eLam.toExpr)
                            (.forallE (expandLets st.lets ty.toExpr) ((expandLets st.lets bt.toExpr).abstract1 d 0) mb)) := by
                      dsimp only
                      have hlpEq : nbeLamPw st3.lets body = (expandLets st.lets body.toExpr).lamPw := by
                        rw [hs03.letsEq]; exact nbeLamPw_eq hinv.letsInv.wf he.2.1.2
                      cases hlp : nbeLamPw st3.lets body with
                      | some pwI =>
                        dsimp only
                        have hlpE : (expandLets st.lets body.toExpr).lamPw = some pwI := hlpEq.symm.trans hlp
                        refine ⟨hi3, .refl _, fun hok => ?_⟩
                        have hpwEq : mb.pw = pwI := beq_iff_eq.mp (pwEqFO_eq mb.pw pwI ▸ hok)
                        rw [HExpr.toExpr, expandLets_lam]
                        exact .lam (btt := .bvar 0) (v := .zero) (fun _ => hinfT) (fun _ => hredU) hinfBt0
                          (fun pw' h' => by rw [hlpE] at h'; obtain rfl := Option.some.inj h'; exact hpwEq)
                          (fun h' => by rw [hlpE] at h'; exact nomatch h')
                          (fun h' => by rw [hlpE] at h'; exact nomatch h')
                          (fun h' => by rw [hlpE] at h'; exact nomatch h')
                      | none =>
                        dsimp only
                        have hts := nbeTypeSortPW_sound (fuel := fuel) htl htc (by omega) hi3
                          (hs03.limEq.trans hlim) (hs03.limEq ▸ hs03.letsEq ▸ hbtOk)
                          (hs03.letsEq ▸ nbEFrame_wscopedB hfrBt)
                        cases hr4 : nbeTypeSortPW fuel taskCtx (d + 1) bt st3 with
                        | mk pwOpt st4 =>
                          rw [hr4] at hts; dsimp only at hts ⊢
                          cases pwOpt with
                          | none => exact ⟨hts.1, hts.2.1, fun h => nomatch h⟩
                          | some pw =>
                            dsimp only
                            refine ⟨hts.1, hts.2.1, fun hok => ?_⟩
                            have hpwEq : pw = mb.pw := beq_iff_eq.mp (pwEqFO_eq pw mb.pw ▸ hok)
                            have hcert : NbEPwCert (envAt st.taskLimit) (d + 1) (expandLets st.lets bt.toExpr) mb.pw := by
                              rw [← hpwEq]; exact hs03.limEq ▸ hs03.letsEq ▸ hts.2.2 pw rfl
                            rw [HExpr.toExpr, expandLets_lam]
                            exact infer_lam_of_pwProof hinfT hredU hinfBt0 hcert
                    cases hrPw : (match nbeLamPw st3.lets body with
                        | some pwI => (pwEqFO mb.pw pwI, st3)
                        | none =>
                          let (pwOpt, st4) := nbeTypeSortPW fuel taskCtx (d + 1) bt st3
                          match pwOpt with
                          | some pw => (pwEqFO pw mb.pw, st4)
                          | none => (false, st4)) with
                    | mk okPw st4 =>
                      rw [hrPw] at hpwSpec; dsimp only at hpwSpec ⊢
                      have hs04 := hs03.trans hpwSpec.2.1
                      cases okPw with
                      | false =>
                        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hpwSpec.1, hs04⟩⟩
                      | true =>
                        have hinfLam := hpwSpec.2.2 rfl
                        have habSp := NbEWorkerState.abstract1S_spec hpwSpec.1 (d := d) (k := 0)
                          hbtOk.1 (hs04.letsEq ▸ hbtOk.2.1)
                        have habL := st4.abstract1S_letsEq bt d 0
                        cases hr5 : st4.abstract1S bt d 0 with
                        | mk bAbs st5 =>
                          rw [hr5] at habSp habL; dsimp only at habSp habL ⊢
                          have hs5 := NbERedStep.ofLetsEq habSp.2.2.2.2 habL
                          have hs05 := hs04.trans hs5
                          have hifSp := NbEWorkerState.internForallES_spec habSp.2.2.2.1 htyW habSp.1 mb
                          have hifL := st5.internForallES_letsEq ty bAbs mb
                          cases hr6 : st5.internForallES ty bAbs mb with
                          | mk res st6 =>
                            rw [hr6] at hifSp hifL; dsimp only at hifSp hifL ⊢
                            have hs6 := NbERedStep.ofLetsEq hifSp.2.2.2 hifL
                            have hs06 := hs05.trans hs6
                            have hbAbsExp : expandLets st.lets bAbs.toExpr = (expandLets st.lets bt.toExpr).abstract1 d 0 := by
                              rw [expandLets_of_hHasNoLetFVar _ habSp.1 habSp.2.1, habSp.2.2.1, hs04.letsEq]
                            have hresExp : expandLets st.lets res.toExpr =
                                .forallE (expandLets st.lets ty.toExpr) ((expandLets st.lets bt.toExpr).abstract1 d 0) mb := by
                              rw [hifSp.2.1, expandLets_forallE, hbAbsExp]
                            have hresBel : res.toExpr.letsBelow st.lets.count.toNat := by
                              rw [hifSp.2.1]
                              exact ⟨he.2.1.1, (letsBelow_zero_of_hHasNoLetFVar habSp.1 habSp.2.1).mono (Nat.zero_le _)⟩
                            have hresCr : (expandLets st.lets res.toExpr).constsResolve (envAt st.taskLimit) = true := by
                              rw [hresExp, Expr.constsResolve, Bool.and_eq_true]
                              exact ⟨hcrTy, constsResolve_abstract1 d (expandLets st.lets bt.toExpr) 0 hbtOk.2.2⟩
                            exact ⟨fun out st' h => by
                              obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
                              exact ⟨hifSp.2.2.1, hs06, hcrLam, ⟨hifSp.1, hresBel, hresCr⟩,
                                (rules_infer_fl htc'.envWF (hresExp.symm ▸ hinfLam) hfrE).1, hresExp.symm ▸ hinfLam⟩,
                              fun _ h => nomatch h⟩
  | app hh mm f0 a0 =>
    dsimp only
    let eApp := HExpr.app hh mm f0 a0
    have hspOk := hCollectAppSpineAcc_preInOk (acc := []) he (fun _ hx => nomatch hx)
    have hspSpec := hCollectAppSpineAcc_spec he.1 (acc := []) (fun _ hx => nomatch hx)
    have hfnEq0 : (Ix.Kernel.hGetAppFn eApp).toExpr = (hCollectAppSpineAcc eApp []).fn.toExpr := by
      have hgf : ∀ x : HExpr .anon, (Ix.Kernel.hGetAppFn x).toExpr = x.toExpr.getAppFn := by
        intro x; induction x with
        | app _ _ f _ ihf _ => simpa [Ix.Kernel.hGetAppFn, HExpr.toExpr, Expr.getAppFn] using ihf
        | _ => rfl
      rw [hgf, hspSpec.2.2.1]
    have hspMk : expandLets st.lets eApp.toExpr =
        Expr.mkAppN (expandLets st.lets (hCollectAppSpineAcc eApp []).fn.toExpr)
          ((hCollectAppSpineAcc eApp []).args.map (fun a => expandLets st.lets a.toExpr)) := by
      rw [← hfnEq0]; exact expandLets_eq_mkAppN_spine st.lets he.1
    have hspFr := nbEFrame_mkAppN_inv (hspMk ▸ hfrE)
    have hinfFn := ih.inferPreAnn chkRes d (hCollectAppSpineAcc eApp []).fn st
      hdLe hinv hlim hspOk.1 hspFr.1
    cases hr1 : nbeInferPreAnn fuel taskCtx tLim chkRes d (hCollectAppSpineAcc eApp []).fn st with
    | err st1 =>
      dsimp only; obtain ⟨hi1, hs1⟩ := hinfFn.2 st1 hr1
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
    | ok tf st1 =>
      dsimp only; obtain ⟨hi1, hs1, hcrFn, htfOk, _, hinfF⟩ := hinfFn.1 tf st1 hr1
      have hrec := ih.inferPreAnnAppSpine chkRes d
        (expandLets st1.lets (hCollectAppSpineAcc eApp []).fn.toExpr) tf []
        (hCollectAppSpineAcc eApp []).args st1 hdLe hi1 (hs1.limEq.trans hlim)
        (hs1.limEq ▸ hs1.letsEq ▸ htfOk) (fun _ hx => nomatch hx)
        (fun a ha => by
          rw [hs1.limEq, hs1.letsEq]
          exact ⟨hspOk.2 a ha, hspFr.2 _ (List.mem_map_of_mem ha)⟩)
        (hs1.letsEq ▸ hspFr.1)
        (by rw [List.map_nil, Expr.instantiateList_nil]; exact hs1.limEq ▸ hs1.letsEq ▸ hinfF)
      exact ⟨fun out st' h => by
        obtain ⟨hi', hs', hcrArgs, hoOk, hfrO, hinfOut⟩ := hrec.1 out st' h
        refine ⟨hi', hs1.trans hs', ?_, hs1.limEq ▸ hs1.letsEq ▸ hoOk, hs1.letsEq ▸ hfrO, ?_⟩
        · rw [hspMk, constsResolve_mkAppN_iff]
          exact ⟨hcrFn, fun x hx => by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
            exact hs1.limEq ▸ hs1.letsEq ▸ hcrArgs a ha⟩
        · rw [hspMk]; exact hs1.limEq ▸ hs1.letsEq ▸ hinfOut,
        fun st' h => by obtain ⟨hi', hs'⟩ := hrec.2 st' h; exact ⟨hi', hs1.trans hs'⟩⟩
  | proj hh mm sn i pe =>
    dsimp only
    by_cases hbad : (chkRes && !taskCtx.hasAt tLim sn) = true
    · rw [ite_eq_left hbad]
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
    · rw [ite_eq_right hbad]
      have hsnIs : ((envAt st.taskLimit).find? sn).isSome = true := by
        cases chkRes with
        | true =>
          have hha : taskCtx.hasAt tLim sn = true := by
            cases h0 : taskCtx.hasAt tLim sn with
            | true => rfl
            | false => simp [h0] at hbad
          exact htc'.hasAt_isSome hha
        | false =>
          have h0 := he.2.2.1 rfl; rw [HExpr.toExpr, expandLets_proj, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.1
      have hfrPe : NbEFrame d (expandLets st.lets pe.toExpr) := by
        obtain ⟨hw, hb, hl⟩ := hfrE
        rw [HExpr.toExpr, expandLets_proj] at hw hb hl
        simp only [Expr.WScoped] at hw
        exact ⟨hw, hb, fun l h => hl l (by simpa [Expr.fvarLeaves] using h)⟩
      have hpeIn : NbEPreInOk (envAt st.taskLimit) st.lets chkRes pe :=
        ⟨he.1.inv_proj, he.2.1,
         fun h => by have h0 := he.2.2.1 h; rw [HExpr.toExpr, expandLets_proj, Expr.constsResolve, Bool.and_eq_true] at h0; exact h0.2,
         fun l hl => he.2.2.2 l (by rw [HExpr.toExpr, expandLets_proj]; simpa [Expr.fvarLeaves] using hl)⟩
      have hinfPe := ih.inferPreAnn chkRes d pe st hdLe hinv hlim hpeIn hfrPe
      cases hr1 : nbeInferPreAnn fuel taskCtx tLim chkRes d pe st with
      | err st1 =>
        dsimp only; obtain ⟨hi1, hs1⟩ := hinfPe.2 st1 hr1
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
      | ok tpe st1 =>
        dsimp only; obtain ⟨hi1, hs1, hcrPe, htpeOk, hfrTpe, hinfP⟩ := hinfPe.1 tpe st1 hr1
        have hw := nbeWhnf_sound (fuel := fuel) htl htc hdLe hi1 (hs1.limEq.trans hlim)
          (hs1.limEq ▸ hs1.letsEq ▸ htpeOk) (hs1.letsEq ▸ nbEFrame_wscopedB hfrTpe)
        cases hr2 : nbeWhnf fuel taskCtx d tpe st1 with
        | err st2 =>
          dsimp only; obtain ⟨hi2, hs2⟩ := hw.2 st2 hr2
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs1.trans hs2⟩⟩
        | ok te st2 =>
          dsimp only; obtain ⟨hi2, hs2, hteOk0, hteWs0, hredT0⟩ := hw.1 te st2 hr2
          have hs02 := hs1.trans hs2
          have hteOk := hs1.limEq ▸ hs1.letsEq ▸ hteOk0
          have hteWs := hs1.letsEq ▸ hteWs0
          have hredT := hs1.limEq ▸ hs1.letsEq ▸ hredT0
          have hspOk := hCollectAppSpineRev_exprOk hteOk
          have hspSpec := hCollectAppSpineRev_spec hteOk.1
          have hspMk := expandLets_eq_mkAppN_spineRev st.lets hteOk.1
          have hspWs := wscopedB_mkAppN_inv (hspMk ▸ hteWs)
          cases hhd : hExprAsConst? (hCollectAppSpineRev te).fn with
          | none =>
            dsimp only
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs02⟩⟩
          | some hd =>
            dsimp only
            cases hfp : taskCtx.findProj? hd.name i with
            | none =>
              dsimp only
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs02⟩⟩
            | some entry =>
              dsimp only
              by_cases hcond : (keyEqArr hd.name sn && Nat.beq (hCollectAppSpineRev te).argsRev.length entry.numParams &&
                  Nat.beq hd.levels.length entry.levelParams.length &&
                  entry.fireOk hd.levels) = true
              · rw [ite_eq_left hcond]
                simp only [Bool.and_eq_true] at hcond
                obtain ⟨⟨⟨hsnEq0, halen0⟩, hulen0⟩, hfire0⟩ := hcond
                have hsnEq : hd.name = sn := keyEqArr_sound hsnEq0
                have halen : (hCollectAppSpineRev te).argsRev.length = entry.numParams := Nat.eq_of_beq_eq_true halen0
                have hulen : hd.levels.length = entry.levelParams.length := Nat.eq_of_beq_eq_true hulen0
                have hfire : FireSem entry.toProjEntry hd.levels := HProjEntry.fireOk_sound hfire0
                have hfpE : (envAt st.taskLimit).findProj? sn i = some entry.toProjEntry := by
                  have h1 := htc'.agree.findProj_of_isSome i hsnIs
                  have hfp' : taskCtx.findProj? sn i = some entry := hsnEq ▸ hfp
                  rw [hfp'] at h1; exact h1.symm
                have hfnRaw := hExprAsConst?_eq_some_p hhd
                have hga := expandLets_getApp_of_nonLetFn st.lets te.toExpr
                  (fun _ _ hfv => by rw [← hspSpec.2.2.1, hfnRaw] at hfv; exact nomatch hfv)
                have hfnEq : (expandLets st.lets te.toExpr).getAppFn = .const sn hd.levels := by
                  rw [hga.1, ← hspSpec.2.2.1, hfnRaw, expandLets_const, hsnEq]
                have hargsE : (hCollectAppSpineRev te).argsRev.reverse.map (fun a => expandLets st.lets a.toExpr) =
                    (expandLets st.lets te.toExpr).getAppArgs := by
                  have h1 : (hCollectAppSpineRev te).argsRev.map (fun a => expandLets st.lets a.toExpr) =
                      ((hCollectAppSpineRev te).argsRev.map HExpr.toExpr).map (expandLets st.lets) := by
                    rw [List.map_map]; rfl
                  rw [hga.2, List.map_reverse, h1, hspSpec.2.2.2, ← List.map_reverse, List.reverse_reverse]
                have halenE : (expandLets st.lets te.toExpr).getAppArgs.length = entry.numParams := by
                  rw [← hargsE, List.length_map, List.length_reverse]; exact halen
                have hbodyWf : entry.body.Wf := htc'.agree.findProj_wf hsnIs (hsnEq ▸ hfp)
                have hbodyInfo : entry.body.toExpr.constsResolve (envAt st.taskLimit) = true ∧
                    fvarBoundDeep entry.body.toExpr = 0 := by
                  obtain ⟨tbl, hfTbl, hiTbl, hentEq⟩ := Ix.Kernel.Env.findProj?_some hfpE
                  obtain ⟨hsz, hb⟩ := (htc'.envWF _ (List.mem_of_find?_eq_some hfTbl)).2.2.2.2.2.2.1 tbl rfl
                  have hi' : i < tbl.bodies.size := hsz ▸ hiTbl
                  have hget : tbl.bodies[i]? = some tbl.bodies[i] := by simp [hi']
                  have hbdEq : entry.body.toExpr = tbl.bodies[i] := by
                    have h1 : entry.toProjEntry.body = (tbl.entry i).body := congrArg ProjEntry.body hentEq
                    simpa [HProjEntry.toProjEntry, ProjTable.entry, hi'] using h1
                  have hinfo := hb i _ hget
                  exact ⟨hbdEq ▸ hinfo.2.2.1, hbdEq ▸ fvarBoundDeep_of_hasFvar_false _ hinfo.1⟩
                have hpeOk : NbEExprOk (envAt st.taskLimit) st.lets pe := ⟨he.1.inv_proj, he.2.1, hcrPe⟩
                have hproj := nbeProjEntryTypeAtClosedRevS_spec (d := d) (us := hd.levels) hi2 hbodyWf
                  (hs02.limEq ▸ hbodyInfo.1) hbodyInfo.2 (hs02.limEq ▸ hs02.letsEq ▸ hpeOk)
                  (hs02.letsEq ▸ nbEFrame_wscopedB hfrPe)
                  (fun a ha => by
                    rw [hs02.limEq, hs02.letsEq]
                    exact ⟨hspOk.2 a ha, hspWs.2 _ (List.mem_map_of_mem (List.mem_reverse.mpr ha))⟩)
                exact ⟨fun out st' h => by
                  obtain ⟨hoOk0, _, hto0, hi', hs'⟩ := hproj.1 out st' h
                  have hto := hs02.letsEq ▸ hto0
                  have hinfProj : Infer (envAt st.taskLimit) .full d
                      (expandLets st.lets (HExpr.proj hh mm sn i pe).toExpr) (expandLets st.lets out.toExpr) := by
                    rw [HExpr.toExpr, expandLets_proj, hto, hargsE]
                    exact .proj hinfP hredT hfnEq hfpE halenE hulen hfire
                  exact ⟨hi', hs02.trans hs',
                    by rw [HExpr.toExpr, expandLets_proj, Expr.constsResolve, Bool.and_eq_true]; exact ⟨hsnIs, hcrPe⟩,
                    hs02.limEq ▸ hs02.letsEq ▸ hoOk0,
                    (rules_infer_fl htc'.envWF hinfProj hfrE).1, hinfProj⟩,
                  fun st' h => by obtain ⟨hi', hs'⟩ := hproj.2 st' h; exact ⟨hi', hs02.trans hs'⟩⟩
              · rw [ite_eq_right hcond]
                exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs02⟩⟩
  | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ =>
    exact ih.inferPreAnn chkRes d _ st hdLe hinv hlim he hfrE

/-! ### 6. `nbeInferPreAnnAppSpine` -/

private theorem nbeInferPreAnnAppSpine_succ (ctx : FinalHEnv .anon) (tLim : Nat) (chkRes : Bool)
    (depth : Nat) (tySpine : HExpr .anon) (cSubsRev args : List (HExpr .anon)) (st : NbEWorkerState) :
    nbeInferPreAnnAppSpine (fuel + 1) ctx tLim chkRes depth tySpine cSubsRev args st =
    match args with
    | [] =>
      let ⟨v, st0⟩ := st.instListClosedS tySpine cSubsRev 0
      .ok v st0
    | arg :: rest =>
      if !Nat.beq (HExpr.bvarBound arg) 0 then .err st
      else
        match hExprAsForall? tySpine with
        | some p =>
          match nbeInferPreAnn fuel ctx tLim chkRes depth arg st with
          | .err st1 => .err st1
          | .ok ta st1 =>
            if hEqInstListClosed ta p.ty cSubsRev 0 then
              nbeInferPreAnnAppSpine fuel ctx tLim chkRes depth p.body (arg :: cSubsRev) rest st1
            else
              let ⟨dom', st1a⟩ := st1.instListClosedS p.ty cSubsRev 0
              match nbeDefEq fuel ctx depth true ta dom' st1a with
              | .err st2 => .err st2
              | .ok false st2 => .err st2
              | .ok true st2 =>
                nbeInferPreAnnAppSpine fuel ctx tLim chkRes depth p.body (arg :: cSubsRev) rest st2
        | none =>
          let ⟨sp', st0⟩ := st.instListClosedS tySpine cSubsRev 0
          match nbeWhnf fuel ctx depth sp' st0 with
          | .err st1 => .err st1
          | .ok wf st1 =>
            match hExprAsForall? wf with
            | none => .err st1
            | some p =>
              match nbeInferPreAnn fuel ctx tLim chkRes depth arg st1 with
              | .err st2 => .err st2
              | .ok ta st2 =>
                if hexprEqFO ta p.ty then
                  nbeInferPreAnnAppSpine fuel ctx tLim chkRes depth p.body [arg] rest st2
                else
                  match nbeDefEq fuel ctx depth true ta p.ty st2 with
                  | .err st3 => .err st3
                  | .ok false st3 => .err st3
                  | .ok true st3 =>
                    nbeInferPreAnnAppSpine fuel ctx tLim chkRes depth p.body [arg] rest st3 := rfl

private theorem step_nbeInferPreAnnAppSpine
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbEPreAnnSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ chkRes d fnE tySpine cSubsRev args st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      NbEExprOk (envAt st.taskLimit) st.lets tySpine →
      (∀ s ∈ cSubsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
        NbEFrame d (expandLets st.lets s.toExpr) ∧ s.toExpr.bvarBound = 0) →
      (∀ a ∈ args, NbEPreInOk (envAt st.taskLimit) st.lets chkRes a ∧
        NbEFrame d (expandLets st.lets a.toExpr)) →
      NbEFrame d fnE →
      Infer (envAt st.taskLimit) .full d fnE
        ((expandLets st.lets tySpine.toExpr).instantiateList
          (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0) →
      (∀ out st', nbeInferPreAnnAppSpine (fuel + 1) taskCtx tLim chkRes d tySpine cSubsRev args st = .ok out st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        (∀ a ∈ args, (expandLets st.lets a.toExpr).constsResolve (envAt st.taskLimit) = true) ∧
        NbEExprOk (envAt st.taskLimit) st.lets out ∧
        NbEFrame d (expandLets st.lets out.toExpr) ∧
        Infer (envAt st.taskLimit) .full d
          (Expr.mkAppN fnE (args.map (fun a => expandLets st.lets a.toExpr)))
          (expandLets st.lets out.toExpr)) ∧
      (∀ st', nbeInferPreAnnAppSpine (fuel + 1) taskCtx tLim chkRes d tySpine cSubsRev args st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro chkRes d fnE tySpine cSubsRev args st hdLe hinv hlim htyOk hsubs hargs hfrFn hinfFn
  have htc' := htc st hlim
  have hfrSp : NbEFrame d ((expandLets st.lets tySpine.toExpr).instantiateList
      (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0) :=
    (rules_infer_fl htc'.envWF hinfFn hfrFn).1
  have hsubsC0 : ∀ s ∈ cSubsRev, s.Wf ∧ s.toExpr.bvarBound = 0 := fun s hs =>
    ⟨(hsubs s hs).1.1, (hsubs s hs).2.2⟩
  rw [nbeInferPreAnnAppSpine_succ]; dsimp only
  cases args with
  | nil =>
    dsimp only
    have hilSp := NbEWorkerState.instListClosedS_spec hinv (d := 0) htyOk.1 hsubsC0
    have hilL := st.instListClosedS_letsEq tySpine cSubsRev 0
    cases hr0 : st.instListClosedS tySpine cSubsRev 0 with
    | mk v st0 =>
      rw [hr0] at hilSp hilL; dsimp only at hilSp hilL ⊢
      have hs0 := NbERedStep.ofLetsEq hilSp.2.2.2 hilL
      have hvExp : expandLets st.lets v.toExpr =
          (expandLets st.lets tySpine.toExpr).instantiateList
            (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
        rw [hilSp.2.1, expandLets_instList_closed_p hinv.letsInv
          (fun s hs => ⟨(hsubs s hs).1.2.1, (hsubs s hs).2.2⟩)]
      have hvBel : v.toExpr.letsBelow st.lets.count.toNat := by
        rw [hilSp.2.1]
        exact instantiateList_letsBelow
          (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.1)
          (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).2.2) 0 htyOk.2.1
      have hvCr : (expandLets st.lets v.toExpr).constsResolve (envAt st.taskLimit) = true := by
        rw [hvExp]
        exact constsResolve_instantiateList _ _ 0 htyOk.2.2 (fun y hy => by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.2)
      exact ⟨fun out st' h => by
        obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
        exact ⟨hilSp.2.2.1, hs0, (fun _ hx => nomatch hx), ⟨hilSp.1, hvBel, hvCr⟩,
          hvExp ▸ hfrSp, hvExp.symm ▸ hinfFn⟩,
        fun _ h => nomatch h⟩
  | cons arg rest =>
    dsimp only
    by_cases hbb : (!Nat.beq (HExpr.bvarBound arg) 0) = true
    · rw [ite_eq_left hbb]
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
    · rw [ite_eq_right hbb]
      have hargIn := (hargs arg (List.mem_cons_self ..)).1
      have hfrArg := (hargs arg (List.mem_cons_self ..)).2
      have hargBb0 : arg.toExpr.bvarBound = 0 := by
        cases h0 : Nat.beq (HExpr.bvarBound arg) 0 with
        | false => simp [h0] at hbb
        | true => exact hargIn.1.bvarBound_eq ▸ Nat.eq_of_beq_eq_true h0
      cases hfa : hExprAsForall? tySpine with
      | some p =>
        dsimp only
        obtain ⟨hh, mm, rfl⟩ := hExprAsForall?_eq_some_p hfa
        obtain ⟨hdomOk, hcodOk⟩ := htyOk.inv_forallE
        have hinfArg := ih.inferPreAnn chkRes d arg st hdLe hinv hlim hargIn hfrArg
        cases hr1 : nbeInferPreAnn fuel taskCtx tLim chkRes d arg st with
        | err st1 =>
          dsimp only; obtain ⟨hi1, hs1⟩ := hinfArg.2 st1 hr1
          exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs1⟩⟩
        | ok ta st1 =>
          dsimp only; obtain ⟨hi1, hs1, hcrArg, htaOk, hfrTa, hinfTa⟩ := hinfArg.1 ta st1 hr1
          have hargOk : NbEExprOk (envAt st.taskLimit) st.lets arg := ⟨hargIn.1, hargIn.2.1, hcrArg⟩
          have hstep : ∀ (stX : NbEWorkerState),
              NbEWorkerInv ctxF envAt lps stX → NbERedStep st stX →
              DefEq (envAt st.taskLimit) d (expandLets st.lets ta.toExpr)
                ((expandLets st.lets p.ty.toExpr).instantiateList
                  (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0) →
              (∀ out st', nbeInferPreAnnAppSpine fuel taskCtx tLim chkRes d p.body (arg :: cSubsRev) rest stX = .ok out st' →
                NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
                (∀ a ∈ arg :: rest, (expandLets st.lets a.toExpr).constsResolve (envAt st.taskLimit) = true) ∧
                NbEExprOk (envAt st.taskLimit) st.lets out ∧
                NbEFrame d (expandLets st.lets out.toExpr) ∧
                Infer (envAt st.taskLimit) .full d
                  (Expr.mkAppN fnE ((arg :: rest).map (fun a => expandLets st.lets a.toExpr)))
                  (expandLets st.lets out.toExpr)) ∧
              (∀ st', nbeInferPreAnnAppSpine fuel taskCtx tLim chkRes d p.body (arg :: cSubsRev) rest stX = .err st' →
                NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
            intro stX hiX hsX hdeq
            have hinfNext : Infer (envAt st.taskLimit) .full d (.app fnE (expandLets st.lets arg.toExpr))
                ((expandLets st.lets p.body.toExpr).instantiateList
                  ((arg :: cSubsRev).map (fun s => expandLets st.lets s.toExpr)) 0) := by
              rw [HExpr.toExpr, expandLets_forallE, Expr.instantiateList.eq_def] at hinfFn
              have h0 := Infer.app hinfFn .refl hinfTa hdeq
              simpa [List.map_cons, Expr.instantiateList_cons] using h0
            have hrec := ih.inferPreAnnAppSpine chkRes d (.app fnE (expandLets st.lets arg.toExpr))
              p.body (arg :: cSubsRev) rest stX hdLe hiX (hsX.limEq.trans hlim)
              (hsX.limEq ▸ hsX.letsEq ▸ hcodOk)
              (fun s hs => by
                rw [hsX.limEq, hsX.letsEq]
                rcases List.mem_cons.mp hs with rfl | hm
                · exact ⟨hargOk, hfrArg, hargBb0⟩
                · exact hsubs s hm)
              (fun a ha => by rw [hsX.limEq, hsX.letsEq]; exact hargs a (List.mem_cons_of_mem _ ha))
              (nbEFrame_app_iff.mpr ⟨hfrFn, hfrArg⟩)
              (hsX.limEq ▸ hsX.letsEq ▸ hinfNext)
            exact ⟨fun out st' h => by
              obtain ⟨hi', hs', hcrRest, hoOk, hfrO, hinfOut⟩ := hrec.1 out st' h
              refine ⟨hi', hsX.trans hs', fun a ha => ?_,
                hsX.limEq ▸ hsX.letsEq ▸ hoOk, hsX.letsEq ▸ hfrO, hsX.limEq ▸ hsX.letsEq ▸ hinfOut⟩
              rcases List.mem_cons.mp ha with rfl | hm
              · exact hcrArg
              · exact hsX.limEq ▸ hsX.letsEq ▸ hcrRest a hm,
              fun st' h => by obtain ⟨hi', hs'⟩ := hrec.2 st' h; exact ⟨hi', hsX.trans hs'⟩⟩
          by_cases heqI : hEqInstListClosed ta p.ty cSubsRev 0 = true
          · rw [ite_eq_left heqI]
            have hto := hEqInstListClosed_sound (fun s hs => (hsubs s hs).2.2) hdomOk.1 heqI
            have htaEq : expandLets st.lets ta.toExpr =
                (expandLets st.lets p.ty.toExpr).instantiateList
                  (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
              rw [hto, expandLets_instList_closed_p hinv.letsInv
                (fun s hs => ⟨(hsubs s hs).1.2.1, (hsubs s hs).2.2⟩)]
            exact hstep st1 hi1 hs1 (by rw [htaEq]; exact .refl)
          · rw [ite_eq_right heqI]
            have hilD := NbEWorkerState.instListClosedS_spec hi1 (d := 0) hdomOk.1 hsubsC0
            have hilDL := st1.instListClosedS_letsEq p.ty cSubsRev 0
            cases hr1a : st1.instListClosedS p.ty cSubsRev 0 with
            | mk dom' st1a =>
              rw [hr1a] at hilD hilDL; dsimp only at hilD hilDL ⊢
              have hs1a := NbERedStep.ofLetsEq hilD.2.2.2 hilDL
              have hs01a := hs1.trans hs1a
              have hdomExp : expandLets st.lets dom'.toExpr =
                  (expandLets st.lets p.ty.toExpr).instantiateList
                    (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
                rw [hilD.2.1, expandLets_instList_closed_p hinv.letsInv
                  (fun s hs => ⟨(hsubs s hs).1.2.1, (hsubs s hs).2.2⟩)]
              have hdomBel : dom'.toExpr.letsBelow st.lets.count.toNat := by
                rw [hilD.2.1]
                exact instantiateList_letsBelow
                  (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.1)
                  (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).2.2) 0 hdomOk.2.1
              have hdomCr : (expandLets st.lets dom'.toExpr).constsResolve (envAt st.taskLimit) = true := by
                rw [hdomExp]
                exact constsResolve_instantiateList _ _ 0 hdomOk.2.2 (fun y hy => by
                  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.2)
              have hdomOk' : NbEExprOk (envAt st.taskLimit) st.lets dom' := ⟨hilD.1, hdomBel, hdomCr⟩
              have hdomWs : (expandLets st.lets dom'.toExpr).wscopedB d = true := by
                have h0 := nbEFrame_wscopedB hfrSp
                rw [HExpr.toExpr, expandLets_forallE, Expr.instantiateList.eq_def] at h0
                simp only [Expr.wscopedB, Bool.and_eq_true] at h0
                rw [hdomExp]; exact h0.1
              have hde := nbeDefEq_sound (fuel := fuel) (useCache := true) htl htc hdLe hilD.2.2.1 (hs01a.limEq.trans hlim)
                (hs01a.limEq ▸ hs01a.letsEq ▸ htaOk) (hs01a.limEq ▸ hs01a.letsEq ▸ hdomOk')
                (hs01a.letsEq ▸ nbEFrame_wscopedB hfrTa) (hs01a.letsEq ▸ hdomWs)
              cases hr2 : nbeDefEq fuel taskCtx d true ta dom' st1a with
              | err st2 =>
                dsimp only; obtain ⟨hi2, hs2⟩ := hde.2 st2 hr2
                exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs01a.trans hs2⟩⟩
              | ok b st2 =>
                obtain ⟨hi2, hs2, hdeq⟩ := hde.1 b st2 hr2
                cases b with
                | false =>
                  exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs01a.trans hs2⟩⟩
                | true =>
                  exact hstep st2 hi2 (hs01a.trans hs2) (by rw [← hdomExp]; exact hs01a.limEq ▸ hs01a.letsEq ▸ hdeq rfl)
      | none =>
        dsimp only
        have hilSp := NbEWorkerState.instListClosedS_spec hinv (d := 0) htyOk.1 hsubsC0
        have hilL := st.instListClosedS_letsEq tySpine cSubsRev 0
        cases hr0 : st.instListClosedS tySpine cSubsRev 0 with
        | mk sp' st0 =>
          rw [hr0] at hilSp hilL; dsimp only at hilSp hilL ⊢
          have hs0 := NbERedStep.ofLetsEq hilSp.2.2.2 hilL
          have hspExp : expandLets st.lets sp'.toExpr =
              (expandLets st.lets tySpine.toExpr).instantiateList
                (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
            rw [hilSp.2.1, expandLets_instList_closed_p hinv.letsInv
              (fun s hs => ⟨(hsubs s hs).1.2.1, (hsubs s hs).2.2⟩)]
          have hspBel : sp'.toExpr.letsBelow st.lets.count.toNat := by
            rw [hilSp.2.1]
            exact instantiateList_letsBelow
              (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.1)
              (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).2.2) 0 htyOk.2.1
          have hspCr : (expandLets st.lets sp'.toExpr).constsResolve (envAt st.taskLimit) = true := by
            rw [hspExp]
            exact constsResolve_instantiateList _ _ 0 htyOk.2.2 (fun y hy => by
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hsubs s hs).1.2.2)
          have hspOk : NbEExprOk (envAt st.taskLimit) st.lets sp' := ⟨hilSp.1, hspBel, hspCr⟩
          have hw := nbeWhnf_sound (fuel := fuel) htl htc hdLe hilSp.2.2.1 (hs0.limEq.trans hlim)
            (hs0.limEq ▸ hs0.letsEq ▸ hspOk) (by rw [hs0.letsEq, hspExp]; exact nbEFrame_wscopedB hfrSp)
          cases hr1 : nbeWhnf fuel taskCtx d sp' st0 with
          | err st1 =>
            dsimp only; obtain ⟨hi1, hs1⟩ := hw.2 st1 hr1
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs0.trans hs1⟩⟩
          | ok wf st1 =>
            dsimp only; obtain ⟨hi1, hs1, hwfOk0, hwfWs0, hredWf0⟩ := hw.1 wf st1 hr1
            have hs01 := hs0.trans hs1
            have hwfOk := hs0.limEq ▸ hs0.letsEq ▸ hwfOk0
            have hwfWs := hs0.letsEq ▸ hwfWs0
            have hredWf : Red (envAt st.taskLimit) d
                ((expandLets st.lets tySpine.toExpr).instantiateList
                  (cSubsRev.map (fun s => expandLets st.lets s.toExpr)) 0)
                (expandLets st.lets wf.toExpr) := by
              rw [← hspExp]; exact hs0.limEq ▸ hs0.letsEq ▸ hredWf0
            cases hfaW : hExprAsForall? wf with
            | none =>
              dsimp only
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs01⟩⟩
            | some p =>
              dsimp only
              obtain ⟨wh, wm, rfl⟩ := hExprAsForall?_eq_some_p hfaW
              obtain ⟨hdomOk, hcodOk⟩ := hwfOk.inv_forallE
              have hdomWs : (expandLets st.lets p.ty.toExpr).wscopedB d = true := by
                rw [HExpr.toExpr, expandLets_forallE, Expr.wscopedB, Bool.and_eq_true] at hwfWs; exact hwfWs.1
              have hinfArg := ih.inferPreAnn chkRes d arg st1 hdLe hi1 (hs01.limEq.trans hlim)
                (hs01.limEq ▸ hs01.letsEq ▸ hargIn) (hs01.letsEq ▸ hfrArg)
              cases hr2 : nbeInferPreAnn fuel taskCtx tLim chkRes d arg st1 with
              | err st2 =>
                dsimp only; obtain ⟨hi2, hs2⟩ := hinfArg.2 st2 hr2
                exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs01.trans hs2⟩⟩
              | ok ta st2 =>
                dsimp only; obtain ⟨hi2, hs2, hcrArg0, htaOk0, hfrTa0, hinfTa0⟩ := hinfArg.1 ta st2 hr2
                have hs02 := hs01.trans hs2
                have hcrArg := hs01.limEq ▸ hs01.letsEq ▸ hcrArg0
                have htaOk := hs01.limEq ▸ hs01.letsEq ▸ htaOk0
                have hfrTa := hs01.letsEq ▸ hfrTa0
                have hinfTa := hs01.limEq ▸ hs01.letsEq ▸ hinfTa0
                have hargOk : NbEExprOk (envAt st.taskLimit) st.lets arg := ⟨hargIn.1, hargIn.2.1, hcrArg⟩
                have hstepW : ∀ (stX : NbEWorkerState),
                    NbEWorkerInv ctxF envAt lps stX → NbERedStep st stX →
                    DefEq (envAt st.taskLimit) d (expandLets st.lets ta.toExpr) (expandLets st.lets p.ty.toExpr) →
                    (∀ out st', nbeInferPreAnnAppSpine fuel taskCtx tLim chkRes d p.body [arg] rest stX = .ok out st' →
                      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
                      (∀ a ∈ arg :: rest, (expandLets st.lets a.toExpr).constsResolve (envAt st.taskLimit) = true) ∧
                      NbEExprOk (envAt st.taskLimit) st.lets out ∧
                      NbEFrame d (expandLets st.lets out.toExpr) ∧
                      Infer (envAt st.taskLimit) .full d
                        (Expr.mkAppN fnE ((arg :: rest).map (fun a => expandLets st.lets a.toExpr)))
                        (expandLets st.lets out.toExpr)) ∧
                    (∀ st', nbeInferPreAnnAppSpine fuel taskCtx tLim chkRes d p.body [arg] rest stX = .err st' →
                      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
                  intro stX hiX hsX hdeq
                  have hinfNext : Infer (envAt st.taskLimit) .full d (.app fnE (expandLets st.lets arg.toExpr))
                      ((expandLets st.lets p.body.toExpr).instantiateList [expandLets st.lets arg.toExpr] 0) := by
                    rw [HExpr.toExpr, expandLets_forallE] at hredWf
                    have h0 := Infer.app hinfFn hredWf hinfTa hdeq
                    simpa [Expr.instantiateList_cons, Expr.instantiateList_nil] using h0
                  have hrec := ih.inferPreAnnAppSpine chkRes d (.app fnE (expandLets st.lets arg.toExpr))
                    p.body [arg] rest stX hdLe hiX (hsX.limEq.trans hlim)
                    (hsX.limEq ▸ hsX.letsEq ▸ hcodOk)
                    (fun s hs => by
                      rcases List.mem_singleton.mp hs with rfl
                      rw [hsX.limEq, hsX.letsEq]; exact ⟨hargOk, hfrArg, hargBb0⟩)
                    (fun a ha => by rw [hsX.limEq, hsX.letsEq]; exact hargs a (List.mem_cons_of_mem _ ha))
                    (nbEFrame_app_iff.mpr ⟨hfrFn, hfrArg⟩)
                    (by rw [List.map_singleton, hsX.limEq, hsX.letsEq]; exact hinfNext)
                  exact ⟨fun out st' h => by
                    obtain ⟨hi', hs', hcrRest, hoOk, hfrO, hinfOut⟩ := hrec.1 out st' h
                    refine ⟨hi', hsX.trans hs', fun a ha => ?_,
                      hsX.limEq ▸ hsX.letsEq ▸ hoOk, hsX.letsEq ▸ hfrO, hsX.limEq ▸ hsX.letsEq ▸ hinfOut⟩
                    rcases List.mem_cons.mp ha with rfl | hm
                    · exact hcrArg
                    · exact hsX.limEq ▸ hsX.letsEq ▸ hcrRest a hm,
                    fun st' h => by obtain ⟨hi', hs'⟩ := hrec.2 st' h; exact ⟨hi', hsX.trans hs'⟩⟩
                by_cases heq : hexprEqFO ta p.ty = true
                · rw [ite_eq_left heq]
                  exact hstepW st2 hi2 hs02 (by rw [hexprEqFO_toExpr heq]; exact .refl)
                · rw [ite_eq_right heq]
                  have hde := nbeDefEq_sound (fuel := fuel) (useCache := true) htl htc hdLe hi2 (hs02.limEq.trans hlim)
                    (hs02.limEq ▸ hs02.letsEq ▸ htaOk) (hs02.limEq ▸ hs02.letsEq ▸ hdomOk)
                    (hs02.letsEq ▸ nbEFrame_wscopedB hfrTa) (hs02.letsEq ▸ hdomWs)
                  cases hr3 : nbeDefEq fuel taskCtx d true ta p.ty st2 with
                  | err st3 =>
                    dsimp only; obtain ⟨hi3, hs3⟩ := hde.2 st3 hr3
                    exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi3, hs02.trans hs3⟩⟩
                  | ok b st3 =>
                    obtain ⟨hi3, hs3, hdeq⟩ := hde.1 b st3 hr3
                    cases b with
                    | false =>
                      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi3, hs02.trans hs3⟩⟩
                    | true =>
                      exact hstepW st3 hi3 (hs02.trans hs3) (hs02.limEq ▸ hs02.letsEq ▸ hdeq rfl)

/-! ### 7. `nbeInferPreAnnForallTele` -/

private theorem nbeInferPreAnnForallTele_succ (ctx : FinalHEnv .anon) (tLim : Nat) (chkRes : Bool)
    (depth : Nat) (e : HExpr .anon) (fvsRev : List (HExpr .anon)) (st : NbEWorkerState) :
    nbeInferPreAnnForallTele (fuel + 1) ctx tLim chkRes depth e fvsRev st =
    let closedHit : Option Level :=
      if !hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 &&
          hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) depth then
        match st.inferC.get? e depth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some (.sort _ _ v) => some v
        | _ => none
      else none
    match closedHit with
    | some v => .ok v (Level.zeronessOf v) st
    | none =>
      match hExprAsForall? e with
      | some p =>
        if !Nat.blt depth nbeLetFVarBase then .err st
        else
          let ⟨ty', st0⟩ := st.instListClosedS p.ty fvsRev 0
          match nbeInferPreAnn fuel ctx tLim chkRes depth ty' st0 with
          | .err st1 => .err st1
          | .ok sty st1 =>
            match nbeWhnf fuel ctx depth sty st1 with
            | .err st2 => .err st2
            | .ok wty st2 =>
              match hExprAsSort? wty with
              | none => .err st2
              | some u =>
                let ⟨fv, st2a⟩ := st2.internFVarS depth ty'
                match nbeInferPreAnnForallTele fuel ctx tLim chkRes (depth + 1) p.body (fv :: fvsRev) st2a with
                | .err st3 => .err st3
                | .ok v pv st3 =>
                  if pwEqFO pv p.bmeta.pw then .ok (.imax u v) pv st3 else .err st3
      | none =>
        let ⟨e', st0⟩ := st.instListClosedS e fvsRev 0
        match nbeInferPreAnn fuel ctx tLim chkRes depth e' st0 with
        | .err st1 => .err st1
        | .ok sb st1 =>
          match nbeWhnf fuel ctx depth sb st1 with
          | .err st2 => .err st2
          | .ok wb st2 =>
            match hExprAsSort? wb with
            | none => .err st2
            | some v => .ok v (Level.zeronessOf v) st2 := rfl

private theorem step_nbeInferPreAnnForallTele
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbEPreAnnSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ chkRes d e fvsRev st, d ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      e.Wf → e.toExpr.letsBelow st.lets.count.toNat →
      (∀ s ∈ fvsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
        NbEFrame d (expandLets st.lets s.toExpr) ∧ s.toExpr.bvarBound = 0) →
      let eOpen := (expandLets st.lets e.toExpr).instantiateList
        (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0
      NbEFrame d eOpen →
      (chkRes = false → eOpen.constsResolve (envAt st.taskLimit) = true) →
      NbEFVarTypesRes (envAt st.taskLimit) eOpen →
      (∀ u pw st', nbeInferPreAnnForallTele (fuel + 1) taskCtx tLim chkRes d e fvsRev st = .ok u pw st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        pw = Level.zeronessOf u ∧
        eOpen.constsResolve (envAt st.taskLimit) = true ∧
        ∃ sb, Infer (envAt st.taskLimit) .full d eOpen sb ∧ Red (envAt st.taskLimit) d sb (.sort u)) ∧
      (∀ st', nbeInferPreAnnForallTele (fuel + 1) taskCtx tLim chkRes d e fvsRev st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro chkRes d e fvsRev st hdLe hinv hlim heW heB hfvs eOpen hfrO hcrO hfvrO
  rw [nbeInferPreAnnForallTele_succ]; dsimp only
  have hdLt64 : d < 2 ^ 64 := Nat.lt_of_le_of_lt hdLe (by decide)
  have hfvsC0 : ∀ s ∈ fvsRev, s.Wf ∧ s.toExpr.bvarBound = 0 := fun s hs =>
    ⟨(hfvs s hs).1.1, (hfvs s hs).2.2⟩
  have hhitCheck : ∀ v,
      (if (!hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 &&
          hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) d) = true then
        match st.inferC.get? e d st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
        | some (.sort _ _ v) => some v
        | _ => none
      else none) = some v →
      eOpen.constsResolve (envAt st.taskLimit) = true ∧
      Infer (envAt st.taskLimit) .full d eOpen (.sort v) := by
    intro v hget
    by_cases hc : (!hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 &&
        hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) d) = true
    · rw [ite_eq_left hc] at hget
      simp only [Bool.and_eq_true] at hc
      have hbb0 : e.toExpr.bvarBound = 0 := heW.bvarBound_eq ▸ Nat.eq_of_beq_eq_true hc.1.1.2
      have hnoE : hHasNoLetFVar e = true := hc.1.2
      have hexpE : expandLets st.lets e.toExpr = e.toExpr := expandLets_of_hHasNoLetFVar st.lets heW hnoE
      have hfvD : fvarBoundDeep (expandLets st.lets e.toExpr) ≤ d := by
        rw [hexpE, ← heW.fvarBound_eq]; exact Nat.le_of_ble_eq_true hc.2
      have heOpenEq : eOpen = expandLets st.lets e.toExpr := by
        dsimp only [eOpen]; rw [hexpE]; exact instantiateList_of_bvarBound_zero_p _ 0 hbb0
      cases hg : st.inferC.get? e d st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
      | none => rw [hg] at hget; exact nomatch hget
      | some hit =>
        rw [hg] at hget
        cases hit with
        | sort sh sm sv =>
          dsimp only at hget; obtain rfl := Option.some.inj hget
          obtain ⟨_, _, hinf, _, _, hcrE, _⟩ :=
            NbEWorkerInv.inferCache_hit htl hinv hinv.inferOk heW hdLt64 hfvD hg
          rw [HExpr.toExpr, expandLets_sort] at hinf
          exact ⟨heOpenEq.symm ▸ hcrE, heOpenEq.symm ▸ hinf⟩
        | bvar _ _ _ | fvar _ _ _ _ | const _ _ _ _ | app _ _ _ _
        | lam _ _ _ _ _ | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
          exact nomatch hget
    · rw [ite_eq_right hc] at hget; exact nomatch hget
  cases hhit : (if (!hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 &&
      hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) d) = true then
      match st.inferC.get? e d st.curEpoch st.taskEpoch st.taskLimit st.taskCaps with
      | some (.sort _ _ v) => some v
      | _ => none
    else none) with
  | some v =>
    dsimp only
    obtain ⟨hcrE, hinfV⟩ := hhitCheck v hhit
    exact ⟨fun u' pw' st' h => by
      obtain ⟨rfl, rfl, rfl⟩ := NbELvlPwRes.ok.inj h
      exact ⟨hinv, .refl _, rfl, hcrE, .sort v, hinfV, .refl⟩,
      fun _ h => nomatch h⟩
  | none =>
    dsimp only
    cases hfa : hExprAsForall? e with
    | some p =>
      dsimp only
      obtain ⟨hh, mm, rfl⟩ := hExprAsForall?_eq_some_p hfa
      by_cases hdb : (!Nat.blt d nbeLetFVarBase) = true
      · rw [ite_eq_left hdb]
        exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
      · rw [ite_eq_right hdb]
        have hdLt : d < nbeLetFVarBase := by
          cases hb : Nat.blt d nbeLetFVarBase with
          | true => exact nat_lt_of_blt_p hb
          | false => simp [hb] at hdb
        have heoSplit : eOpen =
            .forallE ((expandLets st.lets p.ty.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0)
                     ((expandLets st.lets p.body.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 1)
                     p.bmeta := by
          dsimp only [eOpen]; rw [HExpr.toExpr, expandLets_forallE, Expr.instantiateList.eq_def]
        obtain ⟨hfrDom, hfrFv, hfrBo⟩ := nbEFrame_forallE_inv (heoSplit ▸ hfrO)
        have hilD := NbEWorkerState.instListClosedS_spec hinv (d := 0) heW.inv_forallE.1 hfvsC0
        have hilDL := st.instListClosedS_letsEq p.ty fvsRev 0
        cases hr0 : st.instListClosedS p.ty fvsRev 0 with
        | mk ty' st0 =>
          rw [hr0] at hilD hilDL; dsimp only at hilD hilDL ⊢
          have hs0 := NbERedStep.ofLetsEq hilD.2.2.2 hilDL
          have htyExp : expandLets st.lets ty'.toExpr =
              (expandLets st.lets p.ty.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
            rw [hilD.2.1, expandLets_instList_closed_p hinv.letsInv
              (fun s hs => ⟨(hfvs s hs).1.2.1, (hfvs s hs).2.2⟩)]
          have htyBel : ty'.toExpr.letsBelow st.lets.count.toNat := by
            rw [hilD.2.1]
            exact instantiateList_letsBelow
              (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.1)
              (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).2.2) 0 heB.1
          have htyIn : NbEPreInOk (envAt st0.taskLimit) st0.lets chkRes ty' := by
            rw [hs0.limEq, hs0.letsEq]
            refine ⟨hilD.1, htyBel, fun hcf => ?_, ?_⟩
            · have h0 := hcrO hcf; rw [heoSplit, Expr.constsResolve, Bool.and_eq_true] at h0; rw [htyExp]; exact h0.1
            · intro l hl; rw [htyExp] at hl; exact hfvrO l (by rw [heoSplit]; simp [Expr.fvarLeaves, hl])
          have hinfTy := ih.inferPreAnn chkRes d ty' st0 hdLe hilD.2.2.1 (hs0.limEq.trans hlim)
            htyIn (by rw [hs0.letsEq, htyExp]; exact hfrDom)
          cases hr1 : nbeInferPreAnn fuel taskCtx tLim chkRes d ty' st0 with
          | err st1 =>
            dsimp only; obtain ⟨hi1, hs1⟩ := hinfTy.2 st1 hr1
            exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h; exact ⟨hi1, hs0.trans hs1⟩⟩
          | ok sty st1 =>
            dsimp only; obtain ⟨hi1, hs1, hcrTy0, hstyOk0, hfrSty0, hinfT0⟩ := hinfTy.1 sty st1 hr1
            have hs01 := hs0.trans hs1
            have hcrTy := hs0.limEq ▸ hs0.letsEq ▸ hcrTy0
            have hinfT := hs0.limEq ▸ hs0.letsEq ▸ hinfT0
            have hw := nbeWhnf_sound (fuel := fuel) htl htc hdLe hi1 (hs01.limEq.trans hlim)
              (hs1.limEq ▸ hs1.letsEq ▸ hstyOk0) (hs1.letsEq ▸ nbEFrame_wscopedB hfrSty0)
            cases hr2 : nbeWhnf fuel taskCtx d sty st1 with
            | err st2 =>
              dsimp only; obtain ⟨hi2, hs2⟩ := hw.2 st2 hr2
              exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h; exact ⟨hi2, hs01.trans hs2⟩⟩
            | ok wty st2 =>
              dsimp only; obtain ⟨hi2, hs2, _, _, hredW0⟩ := hw.1 wty st2 hr2
              have hs02 := hs01.trans hs2
              cases hsu : hExprAsSort? wty with
              | none =>
                dsimp only
                exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h; exact ⟨hi2, hs02⟩⟩
              | some u =>
                dsimp only
                have hwEq := hExprAsSort?_eq_some_p hsu
                have hredU : Red (envAt st.taskLimit) d (expandLets st.lets sty.toExpr) (.sort u) := by
                  have h0 := hs01.limEq ▸ hs01.letsEq ▸ hredW0; rw [hwEq, expandLets_sort] at h0; exact h0
                have hfvSp := NbEWorkerState.internFVarS_spec hi2 d hilD.1
                have hfvL := st2.internFVarS_letsEq d ty'
                cases hr2a : st2.internFVarS d ty' with
                | mk fv st2a =>
                  rw [hr2a] at hfvSp hfvL; dsimp only at hfvSp hfvL ⊢
                  have hs2a := NbERedStep.ofLetsEq hfvSp.2.2.2 hfvL
                  have hs02a := hs02.trans hs2a
                  have hfvExp : expandLets st.lets fv.toExpr = .fvar d (expandLets st.lets ty'.toExpr) := by
                    rw [hfvSp.2.1, expandLets_fvar_of_getVal_none st.lets (expandLets_getVal_none_of_lt_base st.lets hdLt)]
                  have hfvOk : NbEExprOk (envAt st.taskLimit) st.lets fv :=
                    ⟨hfvSp.1, by rw [hfvSp.2.1]; exact ⟨fun hge => absurd hdLt (Nat.not_lt_of_ge hge), htyBel⟩,
                     by rw [hfvExp]; exact hcrTy⟩
                  have hboEq : (expandLets st.lets p.body.toExpr).instantiateList
                      ((fv :: fvsRev).map (fun s => expandLets st.lets s.toExpr)) 0 =
                      ((expandLets st.lets p.body.toExpr).instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 1).instantiate1
                        (.fvar d (expandLets st.lets ty'.toExpr)) 0 := by
                    simp only [List.map_cons, hfvExp, Expr.instantiateList_cons]
                  have hcrBo : chkRes = false →
                      ((expandLets st.lets p.body.toExpr).instantiateList
                        ((fv :: fvsRev).map (fun s => expandLets st.lets s.toExpr)) 0).constsResolve (envAt st.taskLimit) = true := by
                    intro hcf; rw [hboEq]
                    have h0 := hcrO hcf; rw [heoSplit, Expr.constsResolve, Bool.and_eq_true] at h0
                    exact constsResolve_instantiate1_p h0.2 hcrTy
                  have hfvrBo : NbEFVarTypesRes (envAt st.taskLimit)
                      ((expandLets st.lets p.body.toExpr).instantiateList
                        ((fv :: fvsRev).map (fun s => expandLets st.lets s.toExpr)) 0) := by
                    rw [hboEq]
                    exact nbEFVarTypesRes_instantiate1
                      (fun l hl => hfvrO l (by rw [heoSplit]; simp [Expr.fvarLeaves, hl]))
                      (nbEFVarTypesRes_of_constsResolve hcrTy)
                  have hrec := ih.inferPreAnnForallTele chkRes (d + 1) p.body (fv :: fvsRev) st2a (by omega)
                    hfvSp.2.2.1 (hs02a.limEq.trans hlim) heW.inv_forallE.2 (hs02a.letsEq ▸ heB.2)
                    (fun s hs => by
                      rw [hs02a.limEq, hs02a.letsEq]
                      rcases List.mem_cons.mp hs with rfl | hm
                      · exact ⟨hfvOk, by rw [hfvExp, htyExp]; exact hfrFv, by rw [hfvSp.2.1]; rfl⟩
                      · exact ⟨(hfvs s hm).1, nbEFrame_mono (Nat.le_succ d) (hfvs s hm).2.1, (hfvs s hm).2.2⟩)
                    (by rw [hs02a.letsEq, hboEq, htyExp]; exact hfrBo)
                    (by rw [hs02a.limEq, hs02a.letsEq]; exact hcrBo)
                    (by rw [hs02a.limEq, hs02a.letsEq]; exact hfvrBo)
                  cases hr3 : nbeInferPreAnnForallTele fuel taskCtx tLim chkRes (d + 1) p.body (fv :: fvsRev) st2a with
                  | err st3 =>
                    dsimp only; obtain ⟨hi3, hs3⟩ := hrec.2 st3 hr3
                    exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h; exact ⟨hi3, hs02a.trans hs3⟩⟩
                  | ok v pv st3 =>
                    dsimp only; obtain ⟨hi3, hs3, hpvEq, hcrBo0, sb, hinfSb0, hredSb0⟩ := hrec.1 v pv st3 hr3
                    have hs03 := hs02a.trans hs3
                    rw [hs02a.limEq, hs02a.letsEq, hboEq] at hcrBo0 hinfSb0
                    rw [hs02a.limEq] at hredSb0
                    by_cases hpw : pwEqFO pv p.bmeta.pw = true
                    · rw [ite_eq_left hpw]
                      have hpwEq : Level.zeronessOf v = p.bmeta.pw :=
                        hpvEq ▸ beq_iff_eq.mp (pwEqFO_eq pv p.bmeta.pw ▸ hpw)
                      exact ⟨fun u' pw' st' h => by
                        obtain ⟨rfl, rfl, rfl⟩ := NbELvlPwRes.ok.inj h
                        refine ⟨hi3, hs03, hpvEq, ?_, .sort (.imax u v), ?_, .refl⟩
                        · rw [heoSplit, ← htyExp, Expr.constsResolve, Bool.and_eq_true]
                          exact ⟨hcrTy, constsResolve_of_instantiate1 hcrBo0⟩
                        · rw [heoSplit, ← htyExp]
                          exact .forallE hinfT hredU hinfSb0 hredSb0 hpwEq,
                        fun _ h => nomatch h⟩
                    · rw [ite_eq_right hpw]
                      exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h; exact ⟨hi3, hs03⟩⟩
    | none =>
      dsimp only
      have hilE := NbEWorkerState.instListClosedS_spec hinv (d := 0) heW hfvsC0
      have hilEL := st.instListClosedS_letsEq e fvsRev 0
      cases hr0 : st.instListClosedS e fvsRev 0 with
      | mk e' st0 =>
        rw [hr0] at hilE hilEL; dsimp only at hilE hilEL ⊢
        have hs0 := NbERedStep.ofLetsEq hilE.2.2.2 hilEL
        have he'Exp : expandLets st.lets e'.toExpr = eOpen := by
          rw [hilE.2.1, expandLets_instList_closed_p hinv.letsInv
            (fun s hs => ⟨(hfvs s hs).1.2.1, (hfvs s hs).2.2⟩)]
        have he'Bel : e'.toExpr.letsBelow st.lets.count.toNat := by
          rw [hilE.2.1]
          exact instantiateList_letsBelow
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.1)
            (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).2.2) 0 heB
        have he'In : NbEPreInOk (envAt st0.taskLimit) st0.lets chkRes e' := by
          rw [hs0.limEq, hs0.letsEq]
          exact ⟨hilE.1, he'Bel, by rw [he'Exp]; exact hcrO, by rw [he'Exp]; exact hfvrO⟩
        have hinfE := ih.inferPreAnn chkRes d e' st0 hdLe hilE.2.2.1 (hs0.limEq.trans hlim)
          he'In (by rw [hs0.letsEq, he'Exp]; exact hfrO)
        cases hr1 : nbeInferPreAnn fuel taskCtx tLim chkRes d e' st0 with
        | err st1 =>
          dsimp only; obtain ⟨hi1, hs1⟩ := hinfE.2 st1 hr1
          exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h; exact ⟨hi1, hs0.trans hs1⟩⟩
        | ok sb st1 =>
          dsimp only; obtain ⟨hi1, hs1, hcrE0, hsbOk0, hfrSb0, hinfSb0⟩ := hinfE.1 sb st1 hr1
          have hs01 := hs0.trans hs1
          rw [hs0.limEq, hs0.letsEq, he'Exp] at hcrE0 hinfSb0
          have hw := nbeWhnf_sound (fuel := fuel) htl htc hdLe hi1 (hs01.limEq.trans hlim)
            (hs1.limEq ▸ hs1.letsEq ▸ hsbOk0) (hs1.letsEq ▸ nbEFrame_wscopedB hfrSb0)
          cases hr2 : nbeWhnf fuel taskCtx d sb st1 with
          | err st2 =>
            dsimp only; obtain ⟨hi2, hs2⟩ := hw.2 st2 hr2
            exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h; exact ⟨hi2, hs01.trans hs2⟩⟩
          | ok wb st2 =>
            dsimp only; obtain ⟨hi2, hs2, _, _, hredW0⟩ := hw.1 wb st2 hr2
            have hs02 := hs01.trans hs2
            cases hsu : hExprAsSort? wb with
            | none =>
              dsimp only
              exact ⟨(fun _ _ _ h => nomatch h), fun st' h => by obtain rfl := NbELvlPwRes.err.inj h; exact ⟨hi2, hs02⟩⟩
            | some v =>
              dsimp only
              have hwEq := hExprAsSort?_eq_some_p hsu
              have hredV : Red (envAt st.taskLimit) d (expandLets st.lets sb.toExpr) (.sort v) := by
                have h0 := hs01.limEq ▸ hs01.letsEq ▸ hredW0; rw [hwEq, expandLets_sort] at h0; exact h0
              exact ⟨fun u' pw' st' h => by
                obtain ⟨rfl, rfl, rfl⟩ := NbELvlPwRes.ok.inj h
                exact ⟨hi2, hs02, rfl, hcrE0, expandLets st.lets sb.toExpr, hinfSb0, hredV⟩,
                fun _ h => nomatch h⟩

/-! ### 8. `nbeInferPreAnnLamTele` -/

private theorem nbeInferPreAnnLamTele_succ (ctx : FinalHEnv .anon) (tLim : Nat) (chkRes : Bool)
    (baseDepth k : Nat) (e : HExpr .anon) (fvsRev : List (HExpr .anon)) (st : NbEWorkerState) :
    nbeInferPreAnnLamTele (fuel + 1) ctx tLim chkRes baseDepth k e fvsRev st =
    let closedHit : Option (HExpr .anon) :=
      if !Nat.beq k 0 && !hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 &&
          hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) baseDepth then
        st.inferC.get? e baseDepth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
      else none
    match closedHit with
    | some hit => .ok hit st
    | none =>
      match e with
      | .lam _ _ ty body mb =>
        let curDepth := baseDepth + k
        if !Nat.blt curDepth nbeLetFVarBase then .err st
        else
          let ⟨ty', st0⟩ := st.instListClosedS ty fvsRev 0
          match nbeInferPreAnn fuel ctx tLim chkRes curDepth ty' st0 with
          | .err st1 => .err st1
          | .ok sty st1 =>
            match nbeWhnf fuel ctx curDepth sty st1 with
            | .err st2 => .err st2
            | .ok wty st2 =>
              match hExprAsSort? wty with
              | none => .err st2
              | some _ =>
                let ⟨fv, st20⟩ := st2.internFVarS curDepth ty'
                let fvsRev' := fv :: fvsRev
                match hLamPw body with
                | some pwI =>
                  if pwEqFO mb.pw pwI then
                    match nbeInferPreAnnLamTele fuel ctx tLim chkRes baseDepth (k + 1) body fvsRev' st20 with
                    | .err st3 => .err st3
                    | .ok resBody st3 =>
                      let ⟨res, st4⟩ := st3.internForallES ty resBody mb
                      .ok res st4
                  else .err st20
                | none =>
                  let ⟨bOpen, st2a⟩ := st20.instListClosedS body fvsRev' 0
                  match nbeInferPreAnn fuel ctx tLim chkRes (curDepth + 1) bOpen st2a with
                  | .err st3 => .err st3
                  | .ok bt st3 =>
                    let (pwOpt, st4) := nbeTypeSortPW fuel ctx (curDepth + 1) bt st3
                    match pwOpt with
                    | some pw =>
                      if pwEqFO pw mb.pw then
                        let ⟨bAbs, st5⟩ := st4.abstractRangeS bt baseDepth (k + 1) 0
                        let ⟨res, st6⟩ := st5.internForallES ty bAbs mb
                        .ok res st6
                      else .err st4
                    | none => .err st4
      | _ => .err st := rfl

private theorem step_nbeInferPreAnnLamTele
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (ih : NbEPreAnnSound ctxF taskCtx envAt lps tLim fuel) :
    ∀ chkRes baseDepth k e fvsRev st, baseDepth + k ≤ nbeLetFVarBase →
      NbEWorkerInv ctxF envAt lps st → st.taskLimit = UInt32.ofNat tLim →
      e.Wf → hHasNoLetFVar e = true →
      (∀ s ∈ fvsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
        NbEFrame (baseDepth + k) (expandLets st.lets s.toExpr) ∧ s.toExpr.bvarBound = 0) →
      fvsRev.length = k →
      Ix.Kernel.IsFvarChain baseDepth (fvsRev.map (fun s => expandLets st.lets s.toExpr)) →
      e.toExpr.wscopedB baseDepth = true → e.toExpr.bvarBound ≤ k →
      let eOpen := e.toExpr.instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0
      NbEFrame (baseDepth + k) eOpen →
      (chkRes = false → eOpen.constsResolve (envAt st.taskLimit) = true) →
      NbEFVarTypesRes (envAt st.taskLimit) eOpen →
      (∀ res st', nbeInferPreAnnLamTele (fuel + 1) taskCtx tLim chkRes baseDepth k e fvsRev st = .ok res st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
        e.toExpr.constsResolve (envAt st.taskLimit) = true ∧
        NbEExprOk (envAt st.taskLimit) st.lets res ∧
        (expandLets st.lets res.toExpr).wscopedB baseDepth = true ∧
        ∃ rawTy, Infer (envAt st.taskLimit) .full (baseDepth + k) eOpen rawTy ∧
          expandLets st.lets res.toExpr = rawTy.abstractRange baseDepth k 0) ∧
      (∀ st', nbeInferPreAnnLamTele (fuel + 1) taskCtx tLim chkRes baseDepth k e fvsRev st = .err st' →
        NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') := by
  intro chkRes baseDepth k e fvsRev st hbkLe hinv hlim heW hnoE hfvs hlen hchain hwsE hbbE eOpen hfrO hcrO hfvrO
  rw [nbeInferPreAnnLamTele_succ]; dsimp only
  have hbaseLt64 : baseDepth < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega : baseDepth ≤ nbeLetFVarBase) (by decide)
  have hexpE : expandLets st.lets e.toExpr = e.toExpr := expandLets_of_hHasNoLetFVar st.lets heW hnoE
  have hfvsC0 : ∀ s ∈ fvsRev, s.Wf ∧ s.toExpr.bvarBound = 0 := fun s hs =>
    ⟨(hfvs s hs).1.1, (hfvs s hs).2.2⟩
  have hhitCheck : ∀ hit,
      (if (!Nat.beq k 0 && !hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 &&
          hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) baseDepth) = true then
        st.inferC.get? e baseDepth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
      else none) = some hit →
      e.toExpr.constsResolve (envAt st.taskLimit) = true ∧
      NbEExprOk (envAt st.taskLimit) st.lets hit ∧
      (expandLets st.lets hit.toExpr).wscopedB baseDepth = true ∧
      ∃ rawTy, Infer (envAt st.taskLimit) .full (baseDepth + k) eOpen rawTy ∧
        expandLets st.lets hit.toExpr = rawTy.abstractRange baseDepth k 0 := by
    intro hit hget
    by_cases hcond : (!Nat.beq k 0 && !hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 &&
        hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) baseDepth) = true
    · rw [ite_eq_left hcond] at hget
      simp only [Bool.and_eq_true] at hcond
      have hbb0 : e.toExpr.bvarBound = 0 := heW.bvarBound_eq ▸ Nat.eq_of_beq_eq_true hcond.1.1.2
      have hfvB : fvarBoundDeep (expandLets st.lets e.toExpr) ≤ baseDepth := by
        rw [hexpE, ← heW.fvarBound_eq]; exact Nat.le_of_ble_eq_true hcond.2
      have hinstEq : eOpen = e.toExpr := instantiateList_of_bvarBound_zero_p _ 0 hbb0
      obtain ⟨hW, hBel, hInf, hFvH, hWsH, hCrE, hCrH⟩ :=
        NbEWorkerInv.inferCache_hit htl hinv hinv.inferOk heW hbaseLt64 hfvB hget
      rw [hexpE] at hInf hfvB hCrE
      have hinfLift := Ix.Kernel.Infer.lift_fvarBound (htl.storeClosed st.taskLimit)
        (Nat.le_add_right baseDepth k) hfvB hFvH hInf
      exact ⟨hCrE, ⟨hW, hBel, hCrH⟩, hWsH, expandLets st.lets hit.toExpr, hinstEq.symm ▸ hinfLift,
        (abstractRange_eq_self_p _ 0 hFvH).symm⟩
    · rw [ite_eq_right hcond] at hget; exact nomatch hget
  cases hhit : (if (!Nat.beq k 0 && !hIsSmallMeta e.metaW && Nat.beq (HExpr.bvarBound e) 0 &&
      hHasNoLetFVar e && Nat.ble (HExpr.fvarBound e) baseDepth) = true then
      st.inferC.get? e baseDepth st.curEpoch st.taskEpoch st.taskLimit st.taskCaps
    else none) with
  | some hit =>
    dsimp only
    obtain ⟨hCrE, hOk, hWs, hRaw⟩ := hhitCheck hit hhit
    exact ⟨fun res st' h => by
      obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
      exact ⟨hinv, .refl _, hCrE, hOk, hWs, hRaw⟩,
      fun _ h => nomatch h⟩
  | none =>
    dsimp only
    cases e with
    | lam hh mm ty body mb =>
      dsimp only
      by_cases hdb : (!Nat.blt (baseDepth + k) nbeLetFVarBase) = true
      · rw [ite_eq_left hdb]
        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩
      · rw [ite_eq_right hdb]
        have hcurLt : baseDepth + k < nbeLetFVarBase := by
          cases hb : Nat.blt (baseDepth + k) nbeLetFVarBase with
          | true => exact nat_lt_of_blt_p hb
          | false => simp [hb] at hdb
        obtain ⟨htyW, hbdW⟩ := heW.inv_lam
        have hnoSub : hHasNoLetFVar ty = true ∧ hHasNoLetFVar body = true := by
          unfold hHasNoLetFVar at hnoE ⊢
          rw [heW.fvarBound_eq, HExpr.toExpr, fvarBoundDeep] at hnoE
          have hle := Nat.le_of_ble_eq_true hnoE
          rw [htyW.fvarBound_eq, hbdW.fvarBound_eq]
          exact ⟨Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_max_left _ _) hle),
                 Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_max_right _ _) hle)⟩
        have hexpTy : expandLets st.lets ty.toExpr = ty.toExpr := expandLets_of_hHasNoLetFVar st.lets htyW hnoSub.1
        have hexpBd : expandLets st.lets body.toExpr = body.toExpr := expandLets_of_hHasNoLetFVar st.lets hbdW hnoSub.2
        have htyBel0 : ty.toExpr.letsBelow st.lets.count.toNat :=
          (letsBelow_zero_of_hHasNoLetFVar htyW hnoSub.1).mono (Nat.zero_le _)
        have hbdBel0 : body.toExpr.letsBelow st.lets.count.toNat :=
          (letsBelow_zero_of_hHasNoLetFVar hbdW hnoSub.2).mono (Nat.zero_le _)
        simp only [HExpr.toExpr, Expr.wscopedB, Bool.and_eq_true] at hwsE
        simp only [HExpr.toExpr, Expr.bvarBound, Nat.max_le] at hbbE
        have hfvTyLe : ty.toExpr.fvarRange ≤ baseDepth :=
          Nat.le_trans (fvarRange_le_fvarBoundDeep _) (fvarBoundDeep_le_of_wscopedB hwsE.1)
        have hdom : (ty.toExpr.instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0).abstractRange baseDepth k 0 = ty.toExpr := by
          have hlm : (fvsRev.map (fun s => expandLets st.lets s.toExpr)).length = k := by rw [List.length_map, hlen]
          rw [← hlm]
          exact abstractRange_instantiateList_fvarChain hchain ty.toExpr 0 hfvTyLe (by omega)
        have heoSplit : eOpen =
            .lam (ty.toExpr.instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0)
                 (body.toExpr.instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 1) mb := by
          dsimp only [eOpen]; rw [HExpr.toExpr, Expr.instantiateList.eq_def]
        obtain ⟨hfrDom, hfrFv, hfrBo⟩ := nbEFrame_lam_inv (heoSplit ▸ hfrO)
        have hilD := NbEWorkerState.instListClosedS_spec hinv (d := 0) htyW hfvsC0
        have hilDL := st.instListClosedS_letsEq ty fvsRev 0
        cases hr0 : st.instListClosedS ty fvsRev 0 with
        | mk ty' st0 =>
          rw [hr0] at hilD hilDL; dsimp only at hilD hilDL ⊢
          have hs0 := NbERedStep.ofLetsEq hilD.2.2.2 hilDL
          have htyExp : expandLets st.lets ty'.toExpr =
              ty.toExpr.instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 0 := by
            rw [hilD.2.1, expandLets_instList_closed_p hinv.letsInv
              (fun s hs => ⟨(hfvs s hs).1.2.1, (hfvs s hs).2.2⟩), hexpTy]
          have hty'Bel : ty'.toExpr.letsBelow st.lets.count.toNat := by
            rw [hilD.2.1]
            exact instantiateList_letsBelow
              (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).1.2.1)
              (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs s hs).2.2) 0 htyBel0
          have htyIn : NbEPreInOk (envAt st0.taskLimit) st0.lets chkRes ty' := by
            rw [hs0.limEq, hs0.letsEq]
            refine ⟨hilD.1, hty'Bel, fun hcf => ?_, ?_⟩
            · have h0 := hcrO hcf; rw [heoSplit, Expr.constsResolve, Bool.and_eq_true] at h0; rw [htyExp]; exact h0.1
            · intro l hl; rw [htyExp] at hl; exact hfvrO l (by rw [heoSplit]; simp [Expr.fvarLeaves, hl])
          have hinfTy := ih.inferPreAnn chkRes (baseDepth + k) ty' st0 hbkLe hilD.2.2.1
            (hs0.limEq.trans hlim) htyIn (by rw [hs0.letsEq, htyExp]; exact hfrDom)
          cases hr1 : nbeInferPreAnn fuel taskCtx tLim chkRes (baseDepth + k) ty' st0 with
          | err st1 =>
            dsimp only; obtain ⟨hi1, hs1⟩ := hinfTy.2 st1 hr1
            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi1, hs0.trans hs1⟩⟩
          | ok sty st1 =>
            dsimp only; obtain ⟨hi1, hs1, hcrTy0, hstyOk0, hfrSty0, hinfT0⟩ := hinfTy.1 sty st1 hr1
            have hs01 := hs0.trans hs1
            have hcrTy' := hs0.limEq ▸ hs0.letsEq ▸ hcrTy0
            have hcrTyRaw : ty.toExpr.constsResolve (envAt st.taskLimit) = true :=
              constsResolve_of_instantiateList (htyExp ▸ hcrTy')
            have hinfT := hs0.limEq ▸ hs0.letsEq ▸ hinfT0
            have hw := nbeWhnf_sound (fuel := fuel) htl htc hbkLe hi1 (hs01.limEq.trans hlim)
              (hs1.limEq ▸ hs1.letsEq ▸ hstyOk0) (hs1.letsEq ▸ nbEFrame_wscopedB hfrSty0)
            cases hr2 : nbeWhnf fuel taskCtx (baseDepth + k) sty st1 with
            | err st2 =>
              dsimp only; obtain ⟨hi2, hs2⟩ := hw.2 st2 hr2
              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs01.trans hs2⟩⟩
            | ok wty st2 =>
              dsimp only; obtain ⟨hi2, hs2, _, _, hredW0⟩ := hw.1 wty st2 hr2
              have hs02 := hs01.trans hs2
              cases hsu : hExprAsSort? wty with
              | none =>
                dsimp only
                exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi2, hs02⟩⟩
              | some u =>
                dsimp only
                have hwEq := hExprAsSort?_eq_some_p hsu
                have hredU : Red (envAt st.taskLimit) (baseDepth + k) (expandLets st.lets sty.toExpr) (.sort u) := by
                  have h0 := hs01.limEq ▸ hs01.letsEq ▸ hredW0; rw [hwEq, expandLets_sort] at h0; exact h0
                have hfvSp := NbEWorkerState.internFVarS_spec hi2 (baseDepth + k) hilD.1
                have hfvL := st2.internFVarS_letsEq (baseDepth + k) ty'
                cases hr20 : st2.internFVarS (baseDepth + k) ty' with
                | mk fv st20 =>
                  rw [hr20] at hfvSp hfvL; dsimp only at hfvSp hfvL ⊢
                  have hs20 := NbERedStep.ofLetsEq hfvSp.2.2.2 hfvL
                  have hs020 := hs02.trans hs20
                  have hfvExp : expandLets st.lets fv.toExpr = .fvar (baseDepth + k) (expandLets st.lets ty'.toExpr) := by
                    rw [hfvSp.2.1, expandLets_fvar_of_getVal_none st.lets (expandLets_getVal_none_of_lt_base st.lets hcurLt)]
                  have hfvBel : fv.toExpr.letsBelow st.lets.count.toNat := by
                    rw [hfvSp.2.1]; exact ⟨fun hge => absurd hcurLt (Nat.not_lt_of_ge hge), hty'Bel⟩
                  have hfvOk : NbEExprOk (envAt st.taskLimit) st.lets fv := ⟨hfvSp.1, hfvBel, by rw [hfvExp]; exact hcrTy'⟩
                  have hboEq : body.toExpr.instantiateList ((fv :: fvsRev).map (fun s => expandLets st.lets s.toExpr)) 0 =
                      (body.toExpr.instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 1).instantiate1
                        (.fvar (baseDepth + k) (expandLets st.lets ty'.toExpr)) 0 := by
                    simp only [List.map_cons, hfvExp, Expr.instantiateList_cons]
                  have hcrBo : chkRes = false →
                      (body.toExpr.instantiateList ((fv :: fvsRev).map (fun s => expandLets st.lets s.toExpr)) 0).constsResolve (envAt st.taskLimit) = true := by
                    intro hcf; rw [hboEq]
                    have h0 := hcrO hcf; rw [heoSplit, Expr.constsResolve, Bool.and_eq_true] at h0
                    exact constsResolve_instantiate1_p h0.2 hcrTy'
                  have hfvrBo : NbEFVarTypesRes (envAt st.taskLimit)
                      (body.toExpr.instantiateList ((fv :: fvsRev).map (fun s => expandLets st.lets s.toExpr)) 0) := by
                    rw [hboEq]
                    exact nbEFVarTypesRes_instantiate1
                      (fun l hl => hfvrO l (by rw [heoSplit]; simp [Expr.fvarLeaves, hl]))
                      (nbEFVarTypesRes_of_constsResolve hcrTy')
                  have hfvs' : ∀ s ∈ fv :: fvsRev, NbEExprOk (envAt st.taskLimit) st.lets s ∧
                      NbEFrame (baseDepth + (k + 1)) (expandLets st.lets s.toExpr) ∧ s.toExpr.bvarBound = 0 := by
                    intro s hs
                    rcases List.mem_cons.mp hs with rfl | hm
                    · exact ⟨hfvOk, by rw [hfvExp, htyExp, ← Nat.add_assoc]; exact hfrFv, by rw [hfvSp.2.1]; rfl⟩
                    · exact ⟨(hfvs s hm).1, nbEFrame_mono (by omega) (hfvs s hm).2.1, (hfvs s hm).2.2⟩
                  have hchain' : Ix.Kernel.IsFvarChain baseDepth ((fv :: fvsRev).map (fun s => expandLets st.lets s.toExpr)) := by
                    simp only [List.map_cons, hfvExp]
                    exact ⟨⟨_, by rw [List.length_map, hlen]⟩, hchain⟩
                  cases hlpw : hLamPw body with
                  | some pwI =>
                    dsimp only
                    rw [hLamPw_eq] at hlpw
                    have hlpw' : (body.toExpr.instantiateList (fvsRev.map (fun s => expandLets st.lets s.toExpr)) 1).lamPw = some pwI :=
                      (lamPw_instantiateList_fvarChain hchain body.toExpr 1).trans hlpw
                    by_cases hpw : pwEqFO mb.pw pwI = true
                    · rw [ite_eq_left hpw]
                      have hrec := ih.inferPreAnnLamTele chkRes baseDepth (k + 1) body (fv :: fvsRev) st20
                        (by omega) hfvSp.2.2.1 (hs020.limEq.trans hlim) hbdW hnoSub.2
                        (fun s hs => hs020.limEq ▸ hs020.letsEq ▸ hfvs' s hs)
                        (by simp [hlen]) (hs020.letsEq ▸ hchain') hwsE.2 (by omega)
                        (by rw [hs020.letsEq, hboEq, htyExp, ← Nat.add_assoc]; exact hfrBo)
                        (by rw [hs020.limEq, hs020.letsEq]; exact hcrBo)
                        (by rw [hs020.limEq, hs020.letsEq]; exact hfvrBo)
                      cases hr3 : nbeInferPreAnnLamTele fuel taskCtx tLim chkRes baseDepth (k + 1) body (fv :: fvsRev) st20 with
                      | err st3 =>
                        dsimp only; obtain ⟨hi3, hs3⟩ := hrec.2 st3 hr3
                        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi3, hs020.trans hs3⟩⟩
                      | ok resBody st3 =>
                        dsimp only; obtain ⟨hi3, hs3, hcrBd0, hrbOk0, hrbWs0, bt, hbt0, hrbEq0⟩ := hrec.1 resBody st3 hr3
                        have hs03 := hs020.trans hs3
                        have hcrBd := hs020.limEq ▸ hcrBd0
                        have hrbOk := hs020.limEq ▸ hs020.letsEq ▸ hrbOk0
                        have hrbWs := hs020.letsEq ▸ hrbWs0
                        have hbt := hs020.limEq ▸ hs020.letsEq ▸ hbt0
                        have hrbEq := hs020.letsEq ▸ hrbEq0
                        have hifSp := NbEWorkerState.internForallES_spec hi3 htyW hrbOk.1 mb
                        have hifL := st3.internForallES_letsEq ty resBody mb
                        cases hr4 : st3.internForallES ty resBody mb with
                        | mk res st4 =>
                          rw [hr4] at hifSp hifL; dsimp only at hifSp hifL ⊢
                          have hs4 := NbERedStep.ofLetsEq hifSp.2.2.2 hifL
                          have hs04 := hs03.trans hs4
                          have hresExp : expandLets st.lets res.toExpr =
                              .forallE ty.toExpr (expandLets st.lets resBody.toExpr) mb := by
                            rw [hifSp.2.1, expandLets_forallE, hexpTy]
                          have hresBel : res.toExpr.letsBelow st.lets.count.toNat := by
                            rw [hifSp.2.1]; exact ⟨htyBel0, hrbOk.2.1⟩
                          have hresCr : (expandLets st.lets res.toExpr).constsResolve (envAt st.taskLimit) = true := by
                            rw [hresExp, Expr.constsResolve, Bool.and_eq_true]; exact ⟨hcrTyRaw, hrbOk.2.2⟩
                          have hresWs : (expandLets st.lets res.toExpr).wscopedB baseDepth = true := by
                            rw [hresExp, Expr.wscopedB, Bool.and_eq_true]; exact ⟨hwsE.1, hrbWs⟩
                          rw [hboEq, ← Nat.add_assoc] at hbt
                          exact ⟨fun out st' h => by
                            obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
                            refine ⟨hifSp.2.2.1, hs04,
                              by rw [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true]; exact ⟨hcrTyRaw, hcrBd⟩,
                              ⟨hifSp.1, hresBel, hresCr⟩, hresWs,
                              .forallE (expandLets st.lets ty'.toExpr) (bt.abstract1 (baseDepth + k) 0) mb, ?_, ?_⟩
                            · rw [heoSplit, ← htyExp]
                              exact .lam (btt := .bvar 0) (v := .zero) (fun _ => hinfT) (fun _ => hredU) hbt
                                (fun pw' h' => by rw [hlpw'] at h'; obtain rfl := Option.some.inj h'; exact beq_iff_eq.mp (pwEqFO_eq mb.pw pwI ▸ hpw))
                                (fun h' => by rw [hlpw'] at h'; exact nomatch h')
                                (fun h' => by rw [hlpw'] at h'; exact nomatch h')
                                (fun h' => by rw [hlpw'] at h'; exact nomatch h')
                            · rw [hresExp]
                              simp only [Expr.abstractRange, htyExp, hdom, ← abstractRange_succ bt baseDepth k 0, ← hrbEq],
                            fun _ h => nomatch h⟩
                    · rw [ite_eq_right hpw]
                      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hfvSp.2.2.1, hs020⟩⟩
                  | none =>
                    dsimp only
                    have hfvs'C0 : ∀ s ∈ fv :: fvsRev, s.Wf ∧ s.toExpr.bvarBound = 0 := fun s hs =>
                      ⟨(hfvs' s hs).1.1, (hfvs' s hs).2.2⟩
                    have hilB := NbEWorkerState.instListClosedS_spec hfvSp.2.2.1 (d := 0) hbdW hfvs'C0
                    have hilBL := st20.instListClosedS_letsEq body (fv :: fvsRev) 0
                    cases hr2a : st20.instListClosedS body (fv :: fvsRev) 0 with
                    | mk bOpen st2a =>
                      rw [hr2a] at hilB hilBL; dsimp only at hilB hilBL ⊢
                      have hs2a := NbERedStep.ofLetsEq hilB.2.2.2 hilBL
                      have hs02a := hs020.trans hs2a
                      have hboOpenExp : expandLets st.lets bOpen.toExpr =
                          body.toExpr.instantiateList ((fv :: fvsRev).map (fun s => expandLets st.lets s.toExpr)) 0 := by
                        rw [hilB.2.1, expandLets_instList_closed_p hinv.letsInv
                          (fun s hs => ⟨(hfvs' s hs).1.2.1, (hfvs' s hs).2.2⟩), hexpBd]
                      have hboOpenBel : bOpen.toExpr.letsBelow st.lets.count.toNat := by
                        rw [hilB.2.1]
                        exact instantiateList_letsBelow
                          (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs' s hs).1.2.1)
                          (fun y hy => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy; exact (hfvs' s hs).2.2) 0 hbdBel0
                      have hboIn : NbEPreInOk (envAt st2a.taskLimit) st2a.lets chkRes bOpen := by
                        rw [hs02a.limEq, hs02a.letsEq]
                        exact ⟨hilB.1, hboOpenBel, by rw [hboOpenExp]; exact hcrBo, by rw [hboOpenExp]; exact hfvrBo⟩
                      have hinfB := ih.inferPreAnn chkRes (baseDepth + k + 1) bOpen st2a (by omega)
                        hilB.2.2.1 (hs02a.limEq.trans hlim) hboIn
                        (by rw [hs02a.letsEq, hboOpenExp, hboEq, htyExp]; exact hfrBo)
                      cases hr3 : nbeInferPreAnn fuel taskCtx tLim chkRes (baseDepth + k + 1) bOpen st2a with
                      | err st3 =>
                        dsimp only; obtain ⟨hi3, hs3⟩ := hinfB.2 st3 hr3
                        exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hi3, hs02a.trans hs3⟩⟩
                      | ok bt st3 =>
                        dsimp only; obtain ⟨hi3, hs3, hcrBo0, hbtOk0, hfrBt0, hinfBt0⟩ := hinfB.1 bt st3 hr3
                        have hs03 := hs02a.trans hs3
                        rw [hs02a.limEq, hs02a.letsEq, hboOpenExp] at hcrBo0 hinfBt0
                        have hbtOk := hs02a.limEq ▸ hs02a.letsEq ▸ hbtOk0
                        have hfrBt := hs02a.letsEq ▸ hfrBt0
                        have hcrBdRaw : body.toExpr.constsResolve (envAt st.taskLimit) = true :=
                          constsResolve_of_instantiateList hcrBo0
                        have hts := nbeTypeSortPW_sound (fuel := fuel) htl htc (by omega) hi3
                          (hs03.limEq.trans hlim) (hs03.limEq ▸ hs03.letsEq ▸ hbtOk)
                          (hs03.letsEq ▸ nbEFrame_wscopedB hfrBt)
                        cases hr4 : nbeTypeSortPW fuel taskCtx (baseDepth + k + 1) bt st3 with
                        | mk pwOpt st4 =>
                          rw [hr4] at hts; dsimp only at hts ⊢
                          have hs04 := hs03.trans hts.2.1
                          cases pwOpt with
                          | none =>
                            dsimp only
                            exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hts.1, hs04⟩⟩
                          | some pw =>
                            dsimp only
                            by_cases hpw : pwEqFO pw mb.pw = true
                            · rw [ite_eq_left hpw]
                              have hpwEq : pw = mb.pw := beq_iff_eq.mp (pwEqFO_eq pw mb.pw ▸ hpw)
                              have hcert : NbEPwCert (envAt st.taskLimit) (baseDepth + k + 1) (expandLets st.lets bt.toExpr) mb.pw := by
                                rw [← hpwEq]; exact hs03.limEq ▸ hs03.letsEq ▸ hts.2.2 pw rfl
                              have habSp := NbEWorkerState.abstractRangeS_spec hts.1 (d := baseDepth) (k := k + 1) (ch := 0)
                                hbtOk.1 (hs04.letsEq ▸ hbtOk.2.1)
                              have habL := st4.abstractRangeS_letsEq bt baseDepth (k + 1) 0
                              cases hr5 : st4.abstractRangeS bt baseDepth (k + 1) 0 with
                              | mk bAbs st5 =>
                                rw [hr5] at habSp habL; dsimp only at habSp habL ⊢
                                have hs5 := NbERedStep.ofLetsEq habSp.2.2.2.2 habL
                                have hs05 := hs04.trans hs5
                                have hifSp := NbEWorkerState.internForallES_spec habSp.2.2.2.1 htyW habSp.1 mb
                                have hifL := st5.internForallES_letsEq ty bAbs mb
                                cases hr6 : st5.internForallES ty bAbs mb with
                                | mk res st6 =>
                                  rw [hr6] at hifSp hifL; dsimp only at hifSp hifL ⊢
                                  have hs6 := NbERedStep.ofLetsEq hifSp.2.2.2 hifL
                                  have hs06 := hs05.trans hs6
                                  have hbAbsNo := habSp.2.1 (Nat.succ_pos k)
                                  have hbAbsExp : expandLets st.lets bAbs.toExpr =
                                      (expandLets st.lets bt.toExpr).abstractRange baseDepth (k + 1) 0 := by
                                    have h0 := habSp.2.2.1; rw [hs05.letsEq, hs04.letsEq] at h0; exact h0
                                  have hresExp : expandLets st.lets res.toExpr =
                                      .forallE ty.toExpr ((expandLets st.lets bt.toExpr).abstractRange baseDepth (k + 1) 0) mb := by
                                    rw [hifSp.2.1, expandLets_forallE, hexpTy, hbAbsExp]
                                  have hresBel : res.toExpr.letsBelow st.lets.count.toNat := by
                                    rw [hifSp.2.1]
                                    exact ⟨htyBel0, (letsBelow_zero_of_hHasNoLetFVar habSp.1 hbAbsNo).mono (Nat.zero_le _)⟩
                                  have hresCr : (expandLets st.lets res.toExpr).constsResolve (envAt st.taskLimit) = true := by
                                    rw [hresExp, Expr.constsResolve, Bool.and_eq_true]
                                    exact ⟨hcrTyRaw, constsResolve_abstractRange baseDepth (k + 1) _ 0 hbtOk.2.2⟩
                                  have hresWs : (expandLets st.lets res.toExpr).wscopedB baseDepth = true := by
                                    rw [hresExp, Expr.wscopedB, Bool.and_eq_true]
                                    exact ⟨hwsE.1, wscopedB_abstractRange 0 (by rw [Nat.add_assoc] at hfrBt; exact nbEFrame_wscopedB hfrBt)⟩
                                  rw [hboEq] at hinfBt0
                                  exact ⟨fun out st' h => by
                                    obtain ⟨rfl, rfl⟩ := NbEExprRes.ok.inj h
                                    refine ⟨hifSp.2.2.1, hs06,
                                      by rw [HExpr.toExpr, Expr.constsResolve, Bool.and_eq_true]; exact ⟨hcrTyRaw, hcrBdRaw⟩,
                                      ⟨hifSp.1, hresBel, hresCr⟩, hresWs,
                                      .forallE (expandLets st.lets ty'.toExpr)
                                        ((expandLets st.lets bt.toExpr).abstract1 (baseDepth + k) 0) mb, ?_, ?_⟩
                                    · rw [heoSplit, ← htyExp]
                                      exact infer_lam_of_pwProof hinfT hredU hinfBt0 hcert
                                    · rw [hresExp]
                                      simp only [Expr.abstractRange, htyExp, hdom,
                                        ← abstractRange_succ (expandLets st.lets bt.toExpr) baseDepth k 0],
                                    fun _ h => nomatch h⟩
                            · rw [ite_eq_right hpw]
                              exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hts.1, hs04⟩⟩
    | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _ _
    | forallE _ _ _ _ _ | letE _ _ _ _ _ _ | lit _ _ _ | proj _ _ _ _ _ =>
      dsimp only
      exact ⟨(fun _ _ h => nomatch h), fun st' h => by obtain rfl := NbEExprRes.err.inj h; exact ⟨hinv, .refl _⟩⟩

end PreAnnSteps

/-- Master fuel-induction soundness for all 8 Section 1 pre-annotated functions in `NbE.lean`. -/
theorem nbePreAnn_sound {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim : Nat}
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim) :
    ∀ fuel : Nat, NbEPreAnnSound ctxF taskCtx envAt lps tLim fuel
  | 0 => nbePreAnn_zero
  | fuel + 1 =>
    let ih := nbePreAnn_sound htl htc fuel
    { checkPreAnn := step_nbeCheckPreAnn htl htc ih
      checkPreAnnLamTele := step_nbeCheckPreAnnLamTele htl htc ih
      checkPreAnnAppSpine := step_nbeCheckPreAnnAppSpine htl htc ih
      inferPreAnn := step_nbeInferPreAnn htl htc ih
      inferPreAnnStep := step_nbeInferPreAnnStep htl htc ih
      inferPreAnnAppSpine := step_nbeInferPreAnnAppSpine htl htc ih
      inferPreAnnForallTele := step_nbeInferPreAnnForallTele htl htc ih
      inferPreAnnLamTele := step_nbeInferPreAnnLamTele htl htc ih }

/-! ## Section 3: Public Entrypoints for `NbESound.lean` -/

theorem nbeCheckPreAnn_sound {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim fuel d : Nat} {chkRes trustedPi : Bool}
    {e expTy : HExpr .anon} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hdLe : d ≤ nbeLetFVarBase)
    (hinv : NbEWorkerInv ctxF envAt lps st) (hlim : st.taskLimit = UInt32.ofNat tLim)
    (he : NbEPreInOk (envAt st.taskLimit) st.lets chkRes e)
    (hfrE : NbEFrame d (expandLets st.lets e.toExpr))
    (hexpOk : NbEExprOk (envAt st.taskLimit) st.lets expTy)
    (hfrExp : NbEFrame d (expandLets st.lets expTy.toExpr))
    (htp : trustedPi = true → NbETrustedPi (envAt st.taskLimit) d 0 (expandLets st.lets expTy.toExpr) .never) :
    (∀ retTy st', nbeCheckPreAnn fuel taskCtx tLim chkRes trustedPi d e expTy st = .ok retTy st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      (expandLets st.lets e.toExpr).constsResolve (envAt st.taskLimit) = true ∧
      NbEExprOk (envAt st.taskLimit) st.lets retTy ∧
      NbEFrame d (expandLets st.lets retTy.toExpr) ∧
      ∃ tyOut, Infer (envAt st.taskLimit) .full d (expandLets st.lets e.toExpr) tyOut ∧
        DefEq (envAt st.taskLimit) d tyOut (expandLets st.lets expTy.toExpr) ∧
        NbECheckRetRel (expandLets st.lets retTy.toExpr) tyOut) ∧
    (∀ st', nbeCheckPreAnn fuel taskCtx tLim chkRes trustedPi d e expTy st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') :=
  (nbePreAnn_sound htl htc fuel).checkPreAnn chkRes trustedPi d e expTy st hdLe hinv hlim
    he hfrE hexpOk hfrExp htp

theorem nbeInferPreAnn_sound {ctxF taskCtx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {lps : List LevelParam} {tLim fuel d : Nat} {chkRes : Bool}
    {e : HExpr .anon} {st : NbEWorkerState}
    (htl : NbETimeline ctxF envAt)
    (htc : ∀ st : NbEWorkerState, st.taskLimit = UInt32.ofNat tLim →
      NbETaskCtx ctxF taskCtx (envAt st.taskLimit) tLim)
    (hdLe : d ≤ nbeLetFVarBase)
    (hinv : NbEWorkerInv ctxF envAt lps st) (hlim : st.taskLimit = UInt32.ofNat tLim)
    (he : NbEPreInOk (envAt st.taskLimit) st.lets chkRes e)
    (hfrE : NbEFrame d (expandLets st.lets e.toExpr)) :
    (∀ out st', nbeInferPreAnn fuel taskCtx tLim chkRes d e st = .ok out st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st' ∧
      (expandLets st.lets e.toExpr).constsResolve (envAt st.taskLimit) = true ∧
      NbEExprOk (envAt st.taskLimit) st.lets out ∧
      NbEFrame d (expandLets st.lets out.toExpr) ∧
      Infer (envAt st.taskLimit) .full d (expandLets st.lets e.toExpr) (expandLets st.lets out.toExpr)) ∧
    (∀ st', nbeInferPreAnn fuel taskCtx tLim chkRes d e st = .err st' →
      NbEWorkerInv ctxF envAt lps st' ∧ NbERedStep st st') :=
  (nbePreAnn_sound htl htc fuel).inferPreAnn chkRes d e st hdLe hinv hlim he hfrE

end Ix.ConIx.Verify
