import IxVM_A_Refinement.Assembly.FamilyArm
import IxVM_A_Refinement.Assembly.RecBlockArm
import IxVM_A_Refinement.Binding.FamilyReconWrap
import IxVM_A_Refinement.Callees.Modeled
import IxVM_A_Refinement.Decl.ModeledTele
import IxVM_A_Refinement.Decl.FamilyMentions
import IxVM_A_Refinement.Decl.LevelRenLift
import IxVM_A_Refinement.Decl.PrefixInv
import IxVM_A_Refinement.Decl.DeclSpecs
import IxVM_A_Refinement.Decl.LateWrapRel
import IxVM_A.Obs.KernelModeled
import IxVM_A.Obs.KernelCheck
import IxVM_A.Obs.KernelRoles

/-! # Observation inversion for modeled recursor families (`check_family` and `check_recs`)

Inverts `KernelModeled::check_family` and its callees (`family_recs`, `muts_recr_count`,
`assert_no_role`, `check_modeled_block_info`, `check_recs`, `check_rec_motive`,
`check_carriers`, `check_carriers_go`, `KernelCheck::check_rec_rules_wellscoped`,
`assert_safety`, `assert_safety_rules`, `check_recursor_canonical_at`,
`canonical_rules_at_pos`, `check_rec_header_lets`) into the exact hypotheses consumed by
the uniform recursor acceptance layer (`ModeledRecsSpec`). -/

namespace IxVM.Refinement.Decl

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM_A (F)
open IxVM.Consistency
open IxVM.Refinement.Core
open IxVM.Refinement.KernelLevels (RepKLevel RepKLevelList repKLevel_heapMono₂)
open IxVM.Refinement.Binding.FamilyFlat
open IxVM.Refinement.Binding.FamilyRecon
open IxVM.Refinement.Typing (FamBlockRecord FamRecRecord ModeledBlockCallAtLim FamilyCallAtLim)
open Ix.Kernel (Expr Level LevelParam ConstantVal ConstantInfo RecRule BinderMeta Env)
open Ix.Kernel.Rules (Annot Red DefEq Infer)
open Ix.Kernel.Semantics (ConstantValCheckJ WrapRel WrapDom letFree)
open Ix.Kernel.Model (rulesJ)

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

private theorem mem_of_eq {α : Type*} {x : α} {l₁ l₂ : List α} (heq : l₁ = l₂) (h : x ∈ l₂) :
    x ∈ l₁ :=
  heq ▸ h

local syntax "mro_call_mem" : tactic
local macro_rules
  | `(tactic| mro_call_mem) =>
    `(tactic| repeat first
      | assumption
      | exact List.mem_cons_self
      | exact List.mem_append_left _ (by assumption)
      | exact List.mem_append_left _ List.mem_cons_self
      | apply List.mem_cons_of_mem
      | apply List.mem_append_right)

/-! ## Section 1: Recursor level parameters and `invPosOf` helpers -/

/-- Recursor level parameter list for block level count `bnl` and elimination offset `off ≤ 1`:
`bnl :: List.range bnl` when `off = 1` (large elimination), else `List.range bnl`. -/
def recLevelParams (bnl off : Nat) : List LevelParam :=
  if off = 1 then bnl :: List.range bnl else List.range bnl

theorem recLevelParams_length {bnl off : Nat} (hoff : off ≤ 1) :
    (recLevelParams bnl off).length = bnl + off := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hoff with rfl | rfl <;>
    simp [recLevelParams]

theorem recLevelParams_perm {bnl off : Nat} (hoff : off ≤ 1) :
    (recLevelParams bnl off).Perm (List.range (recLevelParams bnl off).length) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hoff with rfl | rfl
  · simp [recLevelParams]
  · simp only [recLevelParams, ↓reduceIte, List.length_cons, List.length_range, List.range_succ]
    exact (List.perm_append_singleton bnl (List.range bnl)).symm

theorem invPosLevel_param_lt {lps : List LevelParam} {i : Nat} (hi : i < lps.length) :
    invPosLevel lps (.param i) = .param (lps[i]'hi) := by
  have hi_len : i < (lps.map Level.param).length := by simpa using hi
  have hget := InferAux.getElem?_eq_subst_go_range (us := lps.map Level.param) hi_len
  rw [List.length_map, List.getElem?_map, List.getElem?_eq_getElem hi] at hget
  exact (Option.some.inj hget).symm

theorem invPosLevel_elimLevel {bnl off : Nat} (hoff : off ≤ 1) :
    invPosLevel (recLevelParams bnl off) (elimLevel off) =
      if off = 1 then .param bnl else .zero := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hoff with rfl | rfl
  · rfl
  · simp only [elimLevel, ↓reduceIte]
    have h0 : 0 < (recLevelParams bnl 1).length := by simp [recLevelParams]
    rw [invPosLevel_param_lt h0]
    simp [recLevelParams]

theorem invPosLevel_blockParam {bnl off i : Nat} (hoff : off ≤ 1) (hi : i < bnl) :
    invPosLevel (recLevelParams bnl off) (.param (off + i)) = .param i := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hoff with rfl | rfl
  · have hlt : i < (recLevelParams bnl 0).length := by simp [recLevelParams, hi]
    simp only [Nat.zero_add]
    rw [invPosLevel_param_lt hlt]
    simp [recLevelParams]
  · have hlt : 1 + i < (recLevelParams bnl 1).length := by simp [recLevelParams]; omega
    rw [invPosLevel_param_lt hlt]
    simp [recLevelParams, Nat.add_comm 1 i]

theorem invPosOf_allLevelParamsDefined {lps : List LevelParam} {e : KExpr}
    (h : e.allLevelParamsDefined (List.range lps.length) = true) :
    (invPosOf lps e).allLevelParamsDefined lps = true := by
  apply allLevelParamsDefined_instantiateLevelParams
  · intro u hu
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    simp [Level.allParamsDefined, hp]
  · simp
  · exact h

theorem invPosLevel_allParamsDefined {lps : List LevelParam} {u : KLevel}
    (h : u.allParamsDefined (List.range lps.length) = true) :
    (invPosLevel lps u).allParamsDefined lps = true := by
  have he := invPosOf_allLevelParamsDefined (lps := lps) (e := .sort u) h
  simpa [invPosOf, invPosLevel, Expr.instantiateLevelParams, Expr.allLevelParamsDefined] using he

theorem invPosOf_hasFvar (lps : List LevelParam) (e : KExpr) :
    (invPosOf lps e).hasFvar = e.hasFvar :=
  Expr.hasFvar_instantiateLevelParams _ _ _

theorem invPosOf_looseBVarsBounded (lps : List LevelParam) (e : KExpr) (k : Nat) :
    (invPosOf lps e).looseBVarsBounded k = e.looseBVarsBounded k := by
  unfold invPosOf
  induction e generalizing k with
  | bvar _ | sort _ | const _ _ | lit _ => rfl
  | fvar _ _ _ => simp [Expr.instantiateLevelParams, Expr.looseBVarsBounded]
  | app _ _ ihf iha => simp [Expr.instantiateLevelParams, Expr.looseBVarsBounded, ihf, iha]
  | lam _ _ _ iht ihb => simp [Expr.instantiateLevelParams, Expr.looseBVarsBounded, iht, ihb]
  | forallE _ _ _ iht ihb => simp [Expr.instantiateLevelParams, Expr.looseBVarsBounded, iht, ihb]
  | letE _ _ _ _ iht ihv ihb =>
    simp [Expr.instantiateLevelParams, Expr.looseBVarsBounded, iht, ihv, ihb]
  | proj _ _ _ ih => exact ih k

theorem invPosOf_constsResolve (env : Env .anon) (lps : List LevelParam) (e : KExpr) :
    (invPosOf lps e).constsResolve env = e.constsResolve env := by
  unfold invPosOf
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => rfl
  | fvar _ _ iht => simp [Expr.instantiateLevelParams, Expr.constsResolve, iht]
  | app _ _ ihf iha => simp [Expr.instantiateLevelParams, Expr.constsResolve, ihf, iha]
  | lam _ _ _ iht ihb => simp [Expr.instantiateLevelParams, Expr.constsResolve, iht, ihb]
  | forallE _ _ _ iht ihb => simp [Expr.instantiateLevelParams, Expr.constsResolve, iht, ihb]
  | letE _ _ _ _ iht ihv ihb =>
    simp [Expr.instantiateLevelParams, Expr.constsResolve, iht, ihv, ihb]
  | proj _ _ _ ih => simp [Expr.instantiateLevelParams, Expr.constsResolve, ih]

theorem invPosOf_letFree (lps : List LevelParam) {e : KExpr} (h : letFree e = true) :
    letFree (invPosOf lps e) = true :=
  letFree_instantiateLevelParams _ _ h

theorem getAppFn_instantiateLevelParams (ks : List LevelParam) (us : List KLevel) :
    ∀ e : KExpr,
      (e.instantiateLevelParams ks us).getAppFn = e.getAppFn.instantiateLevelParams ks us
  | .app f _ => by
    simp only [Expr.instantiateLevelParams, Expr.getAppFn]
    exact getAppFn_instantiateLevelParams ks us f
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

theorem getAppArgs_instantiateLevelParams (ks : List LevelParam) (us : List KLevel) :
    ∀ e : KExpr,
      (e.instantiateLevelParams ks us).getAppArgs =
        e.getAppArgs.map (·.instantiateLevelParams ks us)
  | .app f a => by
    simp only [Expr.instantiateLevelParams, Expr.getAppArgs, List.map_append, List.map_singleton]
    rw [getAppArgs_instantiateLevelParams ks us f]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

/-! ## Section 2: `WrapRel` transport, `RuleFollows` lifting, wrapper resolution, and firing pins -/

private theorem getAppFn_liftLooseBVars (s c : Nat) :
    ∀ e : KExpr, (e.liftLooseBVars s c).getAppFn = e.getAppFn.liftLooseBVars s c
  | .app f _ => by
    simp only [Expr.liftLooseBVars, Expr.getAppFn]
    exact getAppFn_liftLooseBVars s c f
  | .bvar i => by simp only [Expr.liftLooseBVars, Expr.getAppFn]; split <;> rfl
  | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

private theorem getAppArgs_liftLooseBVars (s c : Nat) :
    ∀ e : KExpr, (e.liftLooseBVars s c).getAppArgs = e.getAppArgs.map (·.liftLooseBVars s c)
  | .app f a => by
    simp only [Expr.liftLooseBVars, Expr.getAppArgs, List.map_append, List.map_singleton]
    rw [getAppArgs_liftLooseBVars s c f]
  | .bvar i => by simp only [Expr.liftLooseBVars, Expr.getAppArgs]; split <;> rfl
  | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

theorem consumeWrapper_liftLooseBVars {find? : KKey → Option (ConstantInfo .anon)}
    (s c : Nat) {t a : KExpr}
    (h : Ix.Kernel.Semantics.consumeWrapper find? t = some a) :
    Ix.Kernel.Semantics.consumeWrapper find? (t.liftLooseBVars s c) =
      some (a.liftLooseBVars s c) := by
  unfold Ix.Kernel.Semantics.consumeWrapper at h ⊢
  rw [getAppFn_liftLooseBVars, getAppArgs_liftLooseBVars]
  cases hfn : t.getAppFn with
  | const w ws =>
    rw [hfn] at h
    cases hargs : t.getAppArgs with
    | nil => rw [hargs] at h; cases h
    | cons hd tl =>
      rw [hargs] at h
      simp only [Expr.liftLooseBVars, List.map_cons, List.length_map] at h ⊢
      split at h
      · rename_i hwa
        simp only [hwa, ↓reduceIte]
        injection h with hhd; subst hhd; rfl
      · cases h
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _
  | proj _ _ _ =>
    rw [hfn] at h; cases h

theorem lvEq_subst_mro (ks : List LevelParam) (us : List KLevel) {u v : KLevel}
    (h : ∀ φ, u.eval φ = v.eval φ) :
    ∀ φ, (Level.subst ks us u).eval φ = (Level.subst ks us v).eval φ := by
  intro φ
  rw [Level.eval_subst, Level.eval_subst]
  exact h _

theorem forall₂_lvEq_subst (ks : List LevelParam) (us : List KLevel) :
    ∀ {ls₁ ls₂ : List KLevel},
      Ix.Kernel.Semantics.Forall₂ (fun u v => ∀ φ, u.eval φ = v.eval φ) ls₁ ls₂ →
      Ix.Kernel.Semantics.Forall₂ (fun u v => ∀ φ, u.eval φ = v.eval φ)
        (ls₁.map (Level.subst ks us)) (ls₂.map (Level.subst ks us))
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hl => .cons (lvEq_subst_mro ks us h) (forall₂_lvEq_subst ks us hl)

private theorem instantiateLevelParams_instantiate1Lift_mro (ks : List LevelParam) (us : List KLevel)
    (v : KExpr) :
    ∀ (b : KExpr) (j : Nat),
      (b.instantiate1Lift v j).instantiateLevelParams ks us =
        (b.instantiateLevelParams ks us).instantiate1Lift (v.instantiateLevelParams ks us) j := by
  intro b
  induction b with
  | bvar i =>
    intro j
    simp only [Expr.instantiate1Lift, Expr.instantiateLevelParams]
    split
    · exact instantiateLevelParams_liftLooseBVars ks us v j 0
    · split <;> rfl
  | fvar _ _ ih => intro j; simp [Expr.instantiate1Lift, Expr.instantiateLevelParams, ih]
  | sort _ | const _ _ | lit _ => intro _; rfl
  | app _ _ ihf iha => intro j; simp [Expr.instantiate1Lift, Expr.instantiateLevelParams, ihf, iha]
  | lam _ _ _ iht ihb => intro j; simp [Expr.instantiate1Lift, Expr.instantiateLevelParams, iht, ihb]
  | forallE _ _ _ iht ihb =>
    intro j; simp [Expr.instantiate1Lift, Expr.instantiateLevelParams, iht, ihb]
  | letE _ _ _ _ iht ihv ihb =>
    intro j; simp [Expr.instantiate1Lift, Expr.instantiateLevelParams, iht, ihv, ihb]
  | proj _ _ _ ih => intro j; simp [Expr.instantiate1Lift, Expr.instantiateLevelParams, ih]

mutual

theorem wrapRel_instantiateLevelParams {find? : KKey → Option (ConstantInfo .anon)}
    (ks : List LevelParam) (us : List KLevel) {g d : KExpr} :
    WrapRel find? g d →
    WrapRel find? (g.instantiateLevelParams ks us) (d.instantiateLevelParams ks us)
  | .bvar i => .bvar i
  | .fvar ht => .fvar (wrapRel_instantiateLevelParams ks us ht)
  | .sort hu => .sort (lvEq_subst_mro ks us hu)
  | .const hus => .const (forall₂_lvEq_subst ks us hus)
  | .lit l => .lit l
  | .app hf ha =>
    .app (wrapRel_instantiateLevelParams ks us hf) (wrapRel_instantiateLevelParams ks us ha)
  | .lam hpw hd hb =>
    .lam (by simp [hpw]) (wrapDom_instantiateLevelParams ks us hd)
      (wrapRel_instantiateLevelParams ks us hb)
  | .forallE hpw hd hb =>
    .forallE (by simp [hpw]) (wrapDom_instantiateLevelParams ks us hd)
      (wrapRel_instantiateLevelParams ks us hb)
  | .letE ht hv hb =>
    .letE (wrapRel_instantiateLevelParams ks us ht)
      (wrapRel_instantiateLevelParams ks us hv) (wrapRel_instantiateLevelParams ks us hb)
  | .proj he => .proj (wrapRel_instantiateLevelParams ks us he)
  | .zeta hb => by
    simp only [Expr.instantiateLevelParams]
    apply WrapRel.zeta
    have h := wrapRel_instantiateLevelParams ks us hb
    rwa [instantiateLevelParams_instantiate1Lift_mro] at h

theorem wrapDom_instantiateLevelParams {find? : KKey → Option (ConstantInfo .anon)}
    (ks : List LevelParam) (us : List KLevel) {g d : KExpr} :
    WrapDom find? g d →
    WrapDom find? (g.instantiateLevelParams ks us) (d.instantiateLevelParams ks us)
  | .keep hr => .keep (wrapRel_instantiateLevelParams ks us hr)
  | .consume hc hd =>
    .consume (consumeWrapper_instantiateLevelParams hc ks us)
      (wrapDom_instantiateLevelParams ks us hd)

end

theorem wrapRel_invPosOf {find? : KKey → Option (ConstantInfo .anon)}
    (lps : List LevelParam) {g d : KExpr} (h : WrapRel find? g d) :
    WrapRel find? (invPosOf lps g) (invPosOf lps d) :=
  wrapRel_instantiateLevelParams (List.range lps.length) (lps.map .param) h

private theorem liftLooseBVars_comm_gen (e : KExpr) (a b : Nat) :
    ∀ (lo c : Nat), lo ≤ c →
      (e.liftLooseBVars a lo).liftLooseBVars b (a + c) =
        (e.liftLooseBVars b c).liftLooseBVars a lo := by
  induction e with
  | bvar i =>
    intro lo c hle
    simp only [Expr.liftLooseBVars]
    by_cases h1 : lo ≤ i
    · by_cases h2 : c ≤ i
      · have h3 : a + c ≤ i + a := by omega
        have h4 : lo ≤ i + b := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte, Expr.liftLooseBVars]
        congr 1; omega
      · have h3 : ¬ a + c ≤ i + a := by omega
        simp [h1, h2, h3, Expr.liftLooseBVars]
    · have h2 : ¬ c ≤ i := by omega
      have h3 : ¬ a + c ≤ i := by omega
      simp [h1, h2, h3, Expr.liftLooseBVars]
  | fvar _ _ _ => intro _ _ _; rfl
  | sort _ | const _ _ | lit _ => intro _ _ _; rfl
  | app _ _ ihf iha =>
    intro lo c hle; simp [Expr.liftLooseBVars, ihf lo c hle, iha lo c hle]
  | lam _ _ _ iht ihb =>
    intro lo c hle
    simp only [Expr.liftLooseBVars, iht lo c hle]
    have h1 := ihb (lo + 1) (c + 1) (by omega)
    rw [show a + (c + 1) = a + c + 1 by omega] at h1
    rw [h1]
  | forallE _ _ _ iht ihb =>
    intro lo c hle
    simp only [Expr.liftLooseBVars, iht lo c hle]
    have h1 := ihb (lo + 1) (c + 1) (by omega)
    rw [show a + (c + 1) = a + c + 1 by omega] at h1
    rw [h1]
  | letE _ _ _ _ iht ihv ihb =>
    intro lo c hle
    simp only [Expr.liftLooseBVars, iht lo c hle, ihv lo c hle]
    have h1 := ihb (lo + 1) (c + 1) (by omega)
    rw [show a + (c + 1) = a + c + 1 by omega] at h1
    rw [h1]
  | proj _ _ _ ih => intro lo c hle; simp [Expr.liftLooseBVars, ih lo c hle]

private theorem liftLooseBVars_instantiate1Lift_zero (s c : Nat) (b v : KExpr) :
    (b.instantiate1Lift v 0).liftLooseBVars s c =
      (b.liftLooseBVars s (c + 1)).instantiate1Lift (v.liftLooseBVars s c) 0 := by
  have hgo : ∀ (b : KExpr) (j k : Nat),
      (b.instantiate1Lift v j).liftLooseBVars s (j + k) =
        (b.liftLooseBVars s (j + k + 1)).instantiate1Lift (v.liftLooseBVars s k) j := by
    intro b
    induction b with
    | bvar i =>
      intro j k
      simp only [Expr.instantiate1Lift, Expr.liftLooseBVars]
      by_cases heq : i = j
      · subst heq
        have h1 : ¬ i + k + 1 ≤ i := by omega
        simp only [↓reduceIte, h1, Expr.instantiate1Lift]
        exact liftLooseBVars_comm_gen v i s 0 k (Nat.zero_le k)
      · by_cases hgt : j < i
        · by_cases hge : j + k + 1 ≤ i
          · have hge2 : j + k ≤ i - 1 := by omega
            have hne' : i + s ≠ j := by omega
            have hgt' : j < i + s := by omega
            simp only [heq, hgt, hge, hge2, hne', hgt', ↓reduceIte, Expr.liftLooseBVars,
              Expr.instantiate1Lift]
            congr 1; omega
          · have hge2 : ¬ j + k ≤ i - 1 := by omega
            simp [heq, hgt, hge, hge2, Expr.liftLooseBVars, Expr.instantiate1Lift]
        · have hge : ¬ j + k + 1 ≤ i := by omega
          have hge2 : ¬ j + k ≤ i := by omega
          simp [heq, hgt, hge, hge2, Expr.liftLooseBVars, Expr.instantiate1Lift]
    | fvar _ _ _ => intro _ _; rfl
    | sort _ | const _ _ | lit _ => intro _ _; rfl
    | app _ _ ihf iha => intro j k; simp [Expr.instantiate1Lift, Expr.liftLooseBVars, ihf, iha]
    | lam _ _ _ iht ihb =>
      intro j k
      simp only [Expr.instantiate1Lift, Expr.liftLooseBVars, iht j k]
      congr 1
      have h1 := ihb (j + 1) k
      rwa [show j + 1 + k = j + k + 1 by omega] at h1
    | forallE _ _ _ iht ihb =>
      intro j k
      simp only [Expr.instantiate1Lift, Expr.liftLooseBVars, iht j k]
      congr 1
      have h1 := ihb (j + 1) k
      rwa [show j + 1 + k = j + k + 1 by omega] at h1
    | letE _ _ _ _ iht ihv ihb =>
      intro j k
      simp only [Expr.instantiate1Lift, Expr.liftLooseBVars, iht j k, ihv j k]
      congr 1
      have h1 := ihb (j + 1) k
      rwa [show j + 1 + k = j + k + 1 by omega] at h1
    | proj _ _ _ ih => intro j k; simp [Expr.instantiate1Lift, Expr.liftLooseBVars, ih]
  simpa using hgo b 0 c

mutual

theorem wrapRel_liftLooseBVars {find? : KKey → Option (ConstantInfo .anon)}
    (s c : Nat) {g d : KExpr} :
    WrapRel find? g d →
    WrapRel find? (g.liftLooseBVars s c) (d.liftLooseBVars s c)
  | .bvar i => by simp only [Expr.liftLooseBVars]; split <;> exact .bvar _
  | .fvar ht => .fvar ht
  | .sort hu => .sort hu
  | .const hus => .const hus
  | .lit l => .lit l
  | .app hf ha => .app (wrapRel_liftLooseBVars s c hf) (wrapRel_liftLooseBVars s c ha)
  | .lam hpw hd hb =>
    .lam hpw (wrapDom_liftLooseBVars s c hd) (wrapRel_liftLooseBVars s (c + 1) hb)
  | .forallE hpw hd hb =>
    .forallE hpw (wrapDom_liftLooseBVars s c hd) (wrapRel_liftLooseBVars s (c + 1) hb)
  | .letE ht hv hb =>
    .letE (wrapRel_liftLooseBVars s c ht) (wrapRel_liftLooseBVars s c hv)
      (wrapRel_liftLooseBVars s (c + 1) hb)
  | .proj he => .proj (wrapRel_liftLooseBVars s c he)
  | .zeta hb => by
    simp only [Expr.liftLooseBVars]
    apply WrapRel.zeta
    have h := wrapRel_liftLooseBVars s c hb
    rwa [liftLooseBVars_instantiate1Lift_zero] at h

theorem wrapDom_liftLooseBVars {find? : KKey → Option (ConstantInfo .anon)}
    (s c : Nat) {g d : KExpr} :
    WrapDom find? g d →
    WrapDom find? (g.liftLooseBVars s c) (d.liftLooseBVars s c)
  | .keep hr => .keep (wrapRel_liftLooseBVars s c hr)
  | .consume hc hd => .consume (consumeWrapper_liftLooseBVars s c hc) (wrapDom_liftLooseBVars s c hd)

end

private theorem forall₂_trans_lvEqList :
    ∀ {ls₁ ls₂ ls₃ : List KLevel},
      Ix.Kernel.Semantics.Forall₂ (fun u v => ∀ φ, u.eval φ = v.eval φ) ls₁ ls₂ →
      LvEqList ls₂ ls₃ →
      Ix.Kernel.Semantics.Forall₂ (fun u v => ∀ φ, u.eval φ = v.eval φ) ls₁ ls₃
  | [], [], [], .nil, _ => .nil
  | [], [], _ :: _, .nil, h2 => nomatch (h2 fun _ => 0)
  | _ :: _, _ :: _, [], .cons _ _, h2 => nomatch (h2 fun _ => 0)
  | _ :: _, _ :: _, _ :: _, .cons h1 hl1, h2 =>
    .cons
      (fun φ => (h1 φ).trans (h2 φ).1)
      (forall₂_trans_lvEqList hl1 (fun φ => (h2 φ).2))

private theorem exprLvEq_liftLooseBVars (s : Nat) :
    ∀ {e₁ e₂ : KExpr} (c : Nat), ExprLvEq e₁ e₂ →
      ExprLvEq (e₁.liftLooseBVars s c) (e₂.liftLooseBVars s c)
  | _, _, c, .bvar => by simp only [Expr.liftLooseBVars]; split <;> exact .bvar
  | _, _, _, .fvar ht => .fvar ht
  | _, _, _, .sort h => .sort h
  | _, _, _, .const h => .const h
  | _, _, _, .lit => .lit
  | _, _, c, .app hf ha => .app (exprLvEq_liftLooseBVars s c hf) (exprLvEq_liftLooseBVars s c ha)
  | _, _, c, .lam hd hb =>
    .lam (exprLvEq_liftLooseBVars s c hd) (exprLvEq_liftLooseBVars s (c + 1) hb)
  | _, _, c, .forallE hd hb =>
    .forallE (exprLvEq_liftLooseBVars s c hd) (exprLvEq_liftLooseBVars s (c + 1) hb)
  | _, _, c, .letE ht hv hb =>
    .letE (exprLvEq_liftLooseBVars s c ht) (exprLvEq_liftLooseBVars s c hv)
      (exprLvEq_liftLooseBVars s (c + 1) hb)
  | _, _, c, .proj he => .proj (exprLvEq_liftLooseBVars s c he)

private theorem exprLvEq_instantiate1Lift_mro {v₁ v₂ : KExpr} (hv : ExprLvEq v₁ v₂) :
    ∀ {b₁ b₂ : KExpr} (j : Nat), ExprLvEq b₁ b₂ →
      ExprLvEq (b₁.instantiate1Lift v₁ j) (b₂.instantiate1Lift v₂ j)
  | _, _, j, .bvar => by
    simp only [Expr.instantiate1Lift]
    split
    · exact exprLvEq_liftLooseBVars j 0 hv
    · split <;> exact .bvar
  | _, _, _, .fvar ht => .fvar ht
  | _, _, _, .sort h => .sort h
  | _, _, _, .const h => .const h
  | _, _, _, .lit => .lit
  | _, _, j, .app hf ha =>
    .app (exprLvEq_instantiate1Lift_mro hv j hf) (exprLvEq_instantiate1Lift_mro hv j ha)
  | _, _, j, .lam hd hb =>
    .lam (exprLvEq_instantiate1Lift_mro hv j hd) (exprLvEq_instantiate1Lift_mro hv (j + 1) hb)
  | _, _, j, .forallE hd hb =>
    .forallE (exprLvEq_instantiate1Lift_mro hv j hd) (exprLvEq_instantiate1Lift_mro hv (j + 1) hb)
  | _, _, j, .letE ht hv' hb =>
    .letE (exprLvEq_instantiate1Lift_mro hv j ht) (exprLvEq_instantiate1Lift_mro hv j hv')
      (exprLvEq_instantiate1Lift_mro hv (j + 1) hb)
  | _, _, j, .proj he => .proj (exprLvEq_instantiate1Lift_mro hv j he)

mutual

theorem wrapRel_trans_exprLvEq {find? : KKey → Option (ConstantInfo .anon)}
    {g d d' : KExpr} :
    WrapRel find? g d → ExprLvEq d d' → WrapRel find? g d'
  | .bvar i, heq => by cases heq; exact .bvar i
  | .fvar ht, heq => by cases heq with | fvar h => exact .fvar (wrapRel_trans_exprLvEq ht h)
  | .sort hu, heq => by cases heq with | sort h => exact .sort (fun φ => (hu φ).trans (h φ))
  | .const hus, heq => by
    cases heq with | const h => exact .const (forall₂_trans_lvEqList hus h)
  | .lit l, heq => by cases heq; exact .lit l
  | .app hf ha, heq => by
    cases heq with | app hf' ha' =>
      exact .app (wrapRel_trans_exprLvEq hf hf') (wrapRel_trans_exprLvEq ha ha')
  | .lam hpw hd hb, heq => by
    cases heq with | lam hd' hb' =>
      exact .lam hpw (wrapDom_trans_exprLvEq hd hd') (wrapRel_trans_exprLvEq hb hb')
  | .forallE hpw hd hb, heq => by
    cases heq with | forallE hd' hb' =>
      exact .forallE hpw (wrapDom_trans_exprLvEq hd hd') (wrapRel_trans_exprLvEq hb hb')
  | .letE ht hv hb, heq => by
    cases heq with | letE ht' hv' hb' =>
      exact .letE (wrapRel_trans_exprLvEq ht ht') (wrapRel_trans_exprLvEq hv hv')
        (wrapRel_trans_exprLvEq hb hb')
  | .proj he, heq => by cases heq with | proj h => exact .proj (wrapRel_trans_exprLvEq he h)
  | .zeta hb, heq => by
    cases heq with | letE _ hv' hb' =>
      exact .zeta (wrapRel_trans_exprLvEq hb (exprLvEq_instantiate1Lift_mro hv' 0 hb'))

theorem wrapDom_trans_exprLvEq {find? : KKey → Option (ConstantInfo .anon)}
    {g d d' : KExpr} :
    WrapDom find? g d → ExprLvEq d d' → WrapDom find? g d'
  | .keep hr, heq => .keep (wrapRel_trans_exprLvEq hr heq)
  | .consume hc hd, heq => .consume hc (wrapDom_trans_exprLvEq hd heq)

end

/-- Build a `λ`-wrapped term taking `n` leading binder domains from `P`, with binder metadata
`bmeta elim`, around a body `body`. -/
def wrapLamsAlong (elim : KLevel) : Nat → KExpr → KExpr → Option KExpr
  | 0, _, body => some body
  | n + 1, .forallE d b _, body =>
    (wrapLamsAlong elim n b body).map fun rest => .lam d rest (bmeta elim)
  | _ + 1, _, _ => none

/-- Full generated rule term at positional level parameters from a reconstructed recursor type
`Rty` and rule body `cb`: wraps `cb` in the first `nP + nMot + nMin` binder domains of `Rty` and
then the first `nf` binder domains of `Rty`'s `minor`-th minor premise (lifted by
`nMin - minor`). -/
def ruleGenPos (Rty : KExpr) (nP nMot nMin minor nf : Nat) (elim : KLevel) (cb : KExpr) :
    Option KExpr := do
  let .forallE mdom _ _ ← peelForalls (nP + nMot + minor) Rty | none
  let inner ← wrapLamsAlong elim nf (mdom.liftLooseBVars (nMin - minor) 0) cb
  wrapLamsAlong elim (nP + nMot + nMin) Rty inner

private theorem wrapDom_forallE_keep {find? : KKey → Option (ConstantInfo .anon)}
    {d b d' : KExpr} {m : BinderMeta} (h : WrapDom find? (.forallE d b m) d') :
    WrapRel find? (.forallE d b m) d' := by
  cases h with
  | keep hr => exact hr
  | consume hc _ => simp [Ix.Kernel.Semantics.consumeWrapper, Expr.getAppFn] at hc

private theorem wrapRel_forallE_inv_letFree {find? : KKey → Option (ConstantInfo .anon)}
    {d b D : KExpr} {m : BinderMeta}
    (h : WrapRel find? (.forallE d b m) D) (hlf : letFree D = true) :
    ∃ d' b' m', D = .forallE d' b' m' ∧ m.pw = m'.pw ∧ WrapDom find? d d' ∧ WrapRel find? b b' := by
  cases h with
  | forallE hpw hd hb => exact ⟨_, _, _, rfl, hpw, hd, hb⟩
  | zeta _ => simp [letFree] at hlf

private theorem wrapRel_peelForalls {find? : KKey → Option (ConstantInfo .anon)} :
    ∀ (n : Nat) {G D G' D' : KExpr},
      WrapRel find? G D → letFree D = true →
      peelForalls n G = some G' → peelForalls n D = some D' →
      WrapRel find? G' D' ∧ letFree D' = true
  | 0, _, _, _, _, hr, hlf, hg, hd => by
    cases hg; cases hd; exact ⟨hr, hlf⟩
  | n + 1, .forallE _ _ _, D, G', D', hr, hlf, hg, hd => by
    obtain ⟨_, _, _, rfl, -, -, hrb⟩ := wrapRel_forallE_inv_letFree hr hlf
    simp only [letFree, Bool.and_eq_true] at hlf
    exact wrapRel_peelForalls n hrb hlf.2 hg hd
  | _ + 1, .bvar _, _, _, _, _, _, hg, _ | _ + 1, .fvar _ _, _, _, _, _, _, hg, _
  | _ + 1, .sort _, _, _, _, _, _, hg, _ | _ + 1, .const _ _, _, _, _, _, _, hg, _
  | _ + 1, .app _ _, _, _, _, _, _, hg, _ | _ + 1, .lam _ _ _, _, _, _, _, _, hg, _
  | _ + 1, .letE _ _ _ _, _, _, _, _, _, hg, _ | _ + 1, .lit _, _, _, _, _, _, hg, _
  | _ + 1, .proj _ _ _, _, _, _, _, _, hg, _ => by
    simp [peelForalls] at hg

private theorem wrapRel_of_lamsAlong {find? : KKey → Option (ConstantInfo .anon)} {elim : KLevel} :
    ∀ (n : Nat) {L P_G P_D R genR gen : KExpr},
      WrapRel find? P_G P_D → letFree P_D = true →
      LamsAlong elim n L P_D R →
      wrapLamsAlong elim n P_G genR = some gen →
      WrapRel find? genR R →
      WrapRel find? gen L
  | 0, _, _, _, _, _, _, _, _, hl, hwg, hr => by
    cases hl; cases hwg; exact hr
  | n + 1, _, P_G, P_D, R, genR, gen, hwp, hlf, hl, hwg, hr => by
    cases hl with
    | @succ _ dl bl dp bp _ m mp hpw heq hl' =>
      cases P_G with
      | forallE dg bg mg =>
        simp only [wrapLamsAlong, Option.map_eq_some_iff] at hwg
        obtain ⟨rest, hwg', rfl⟩ := hwg
        obtain ⟨_, _, _, heqD, -, hd, hb⟩ := wrapRel_forallE_inv_letFree hwp hlf
        injection heqD with hdp hbp _
        subst hdp hbp
        simp only [letFree, Bool.and_eq_true] at hlf
        refine .lam ?_ (wrapDom_trans_exprLvEq hd heq.symm)
          (wrapRel_of_lamsAlong n hb hlf.2 hl' hwg' hr)
        simpa [bmeta] using hpw.symm
      | _ => simp [wrapLamsAlong] at hwg

/-- **Rule `WrapRel` lifting**: if `WrapRel find? Rty ty_pos` (with `letFree ty_pos = true`) and
`RuleFollows ty_pos nP nMot nMin minor nf elim rhs_pos cb`, then `ruleGenPos` succeeds and
`WrapRel find? gen rhs_pos`. -/
theorem wrapRel_of_ruleFollows {find? : KKey → Option (ConstantInfo .anon)}
    {Rty ty_pos rhs_pos cb : KExpr} {nP nMot nMin minor nf : Nat} {elim : KLevel}
    (hwr : WrapRel find? Rty ty_pos) (hlf : letFree ty_pos = true)
    (hRty_peel : ∃ mdomG restG mmG, peelForalls (nP + nMot + minor) Rty = some (.forallE mdomG restG mmG) ∧
      (nf > 0 → ∃ fd fb fm, mdomG = .forallE fd fb fm) ∧
      (peelForalls nf (mdomG.liftLooseBVars (nMin - minor) 0)).isSome = true ∧
      (peelForalls (nP + nMot + nMin) Rty).isSome = true)
    (hrf : RuleFollows ty_pos nP nMot nMin minor nf elim rhs_pos cb) :
    ∃ gen, ruleGenPos Rty nP nMot nMin minor nf elim cb = some gen ∧ WrapRel find? gen rhs_pos := by
  obtain ⟨afterPre, mdomD, restD, sb, mmD, hlams1, hpeelD, hlams2, hsb⟩ := hrf
  obtain ⟨mdomG, restG, mmG, hpeelG, hmdomG_fa, hpeel_nf, hpeel_pre⟩ := hRty_peel
  have hwrap_ex : ∀ (k : Nat) (P body : KExpr), (peelForalls k P).isSome = true →
      ∃ res, wrapLamsAlong elim k P body = some res := by
    intro k
    induction k with
    | zero => intro P body _; exact ⟨body, rfl⟩
    | succ k ih =>
      intro P body h
      cases P with
      | forallE d b m =>
        obtain ⟨res, hres⟩ := ih b body h
        exact ⟨.lam d res (bmeta elim), by simp [wrapLamsAlong, hres]⟩
      | _ => simp [peelForalls] at h
  obtain ⟨inner, hinner⟩ := hwrap_ex nf (mdomG.liftLooseBVars (nMin - minor) 0) cb hpeel_nf
  obtain ⟨gen, hgen⟩ := hwrap_ex (nP + nMot + nMin) Rty inner hpeel_pre
  have hrg : ruleGenPos Rty nP nMot nMin minor nf elim cb = some gen := by
    simp [ruleGenPos, hpeelG, hinner, hgen]
  refine ⟨gen, hrg, ?_⟩
  have hinner_wr : WrapRel find? inner afterPre := by
    cases nf with
    | zero =>
      cases hlams2; cases hinner
      exact exprLvEq_wrapRel find? hsb.symm
    | succ nf' =>
      obtain ⟨fd, fb, fm, hmg⟩ := hmdomG_fa (Nat.succ_pos _)
      obtain ⟨hpeel_wr, hlf_peel⟩ := wrapRel_peelForalls (nP + nMot + minor) hwr hlf hpeelG hpeelD
      obtain ⟨_, _, _, heqD, -, hdom_m, -⟩ := wrapRel_forallE_inv_letFree hpeel_wr hlf_peel
      injection heqD with hmd _ _
      subst hmd
      rw [hmg] at hdom_m
      have hrel_m : WrapRel find? mdomG mdomD := by
        rw [hmg]; exact wrapDom_forallE_keep hdom_m
      simp only [letFree, Bool.and_eq_true] at hlf_peel
      exact wrapRel_of_lamsAlong (nf' + 1)
        (wrapRel_liftLooseBVars (nMin - minor) 0 hrel_m)
        (letFree_liftLooseBVars (nMin - minor) 0 hlf_peel.1)
        hlams2 hinner (exprLvEq_wrapRel find? hsb.symm)
  exact wrapRel_of_lamsAlong (nP + nMot + nMin) hwr hlf hlams1 hgen hinner_wr

/-! ### Wrapper resolution from `ScopedLoadFacts` + `constsResolve` -/

private theorem constsResolve_getAppFn {env : Env .anon} :
    ∀ {e : KExpr}, e.constsResolve env = true → e.getAppFn.constsResolve env = true
  | .app f _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    exact constsResolve_getAppFn (e := f) h.1
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .lam _ _ _, h
  | .forallE _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h => h

private theorem constsResolve_getAppArgs {env : Env .anon} :
    ∀ {e a : KExpr}, e.constsResolve env = true → a ∈ e.getAppArgs → a.constsResolve env = true
  | .app f x, a, h, ha => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at ha
    rcases ha with hf | rfl
    · exact constsResolve_getAppArgs (e := f) h.1 hf
    · exact h.2
  | .bvar _, _, _, ha | .fvar _ _, _, _, ha | .sort _, _, _, ha | .const _ _, _, _, ha
  | .lam _ _ _, _, _, ha | .forallE _ _ _, _, _, ha | .letE _ _ _ _, _, _, ha | .lit _, _, _, ha
  | .proj _ _ _, _, _, ha => by simp [Expr.getAppArgs] at ha

private theorem lamFirstArity_instantiateLevelParams (ks : List LevelParam) (us : List KLevel) :
    ∀ {e : KExpr} {n k : Nat},
      Ix.Kernel.Semantics.lamFirstArity (e.instantiateLevelParams ks us) n = some k →
      (∀ p, Level.subst.go ks us p = .param p ∨ ∃ q, Level.subst.go ks us p = .param q) →
      Ix.Kernel.Semantics.lamFirstArity e n = some k
  | .lam _ b m, n, k, h, hren => by
    simp only [Expr.instantiateLevelParams, Ix.Kernel.Semantics.lamFirstArity] at h ⊢
    have hnev : m.pw.isNever = true := by
      by_cases hsn : (Level.substPW ks us m.pw).isNever = true
      · have hsn_eq : Level.substPW ks us m.pw = .never :=
          Ix.Kernel.PropWhen.isNever_iff.mp hsn
        have h0 := Level.holds_substPW (φ := fun _ => 0) ks us m.pw
        rw [hsn_eq] at h0
        have hsf0 : Level.substFn (fun _ => 0) ks us = fun _ => 0 := by
          funext p
          rw [← Level.eval_subst_go]
          rcases hren p with he | ⟨q, he⟩ <;> rw [he] <;> rfl
        rw [hsf0] at h0
        cases hpw : m.pw with
        | never => exact Ix.Kernel.PropWhen.isNever_never
        | ifAllZero ls =>
          rw [hpw] at h0
          have htrue : Ix.Kernel.PropWhen.holds (fun _ => 0) (.ifAllZero ls) = true := by
            rw [Ix.Kernel.PropWhen.holds_ifAllZero]
            simp
          rw [htrue, Ix.Kernel.PropWhen.holds_never] at h0
          cases h0
      · simp [hsn] at h
    have hnev' : (Level.substPW ks us m.pw).isNever = true := by
      rw [Ix.Kernel.PropWhen.isNever_iff.mp hnev]
      simp [Level.substPW]
    rw [hnev'] at h
    simp only [hnev, ↓reduceIte] at h ⊢
    exact lamFirstArity_instantiateLevelParams ks us h hren
  | .bvar i, n, k, h, _ => h
  | .fvar _ _, _, _, h, _ | .sort _, _, _, h, _ | .const _ _, _, _, h, _ | .app _ _, _, _, h, _
  | .forallE _ _ _, _, _, h, _ | .letE _ _ _ _, _, _, h, _ | .lit _, _, _, h, _
  | .proj _ _ _, _, _, h, _ => h

private theorem tm_lam_descent_mro {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {E : KExpr} {p w20 xb xm : SourceValue F} {steps : Nat}
    (hE : Tm κ d Γ h k E p)
    (ld : loadValue h p = .ok (.construct kexprEnum "Lam" [w20, xb, xm]))
    (hdesc : RomBound.HeapDescent h (.enum kexprEnum) xb steps) :
    RomBound.HeapDescent h (.enum kexprEnum) p (steps + 1) := by
  cases hE with
  | lam cell _ _ _ =>
    obtain ⟨_, hxs⟩ := load_cell cell ld
    injection hxs with _ hxs; injection hxs with h2 _; subst h2
    exact .down cell (by simp [Value.type]) (by simp [RomBound.cellArgs]) hdesc
  | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ _ | const cell _ _ _
  | app cell _ _ | forallE cell _ _ _ | letE cell _ _ _ | litNat cell _ _
  | litStr cell _ _ | proj cell _ _ =>
    exact (load_cell_ne cell ld (by decide)).elim

private theorem tm_ptr_descent_zero_mro {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {E : KExpr} {p : SourceValue F} (hE : Tm κ d Γ h k E p) :
    RomBound.HeapDescent h (.enum kexprEnum) p 0 := by
  cases hE with
  | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ _ | const cell _ _ _
  | app cell _ _ | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _
  | litNat cell _ _ | litStr cell _ _ | proj cell _ _ =>
    exact .here cell (by simp [Value.type])

private theorem lam_first_arity_tm_mro {κ : _root_.Address → KKey} {Γ : Nat → KExpr} :
    ∀ (fname : String) (args : List (SourceValue F)) (h : Heap F) (r : SourceValue F)
      (h' : Heap F) (cs : List (Call F)),
      ObsFn W fname args h r h' cs → fname = "KernelCheck::lam_first_arity" →
      ∀ (n : Nat) (E : KExpr) (xv xk : SourceValue F),
        args = [xv, .field (n : F)] → r = .tuple [.field 1, xk] →
        (∀ steps, RomBound.HeapDescent h (.enum kexprEnum) xv steps → n + steps < 549755813888) →
        Tm κ 0 Γ h n E xv →
        ∃ k_out : Nat, xk = .field (k_out : F) ∧ k_out < 549755813888 ∧
          Ix.Kernel.Semantics.lamFirstArity E n = some k_out :=
  ObsFn.strong_induction (world := W)
    (fun fname args h r h' cs => fname = "KernelCheck::lam_first_arity" →
      ∀ (n : Nat) (E : KExpr) (xv xk : SourceValue F),
        args = [xv, .field (n : F)] → r = .tuple [.field 1, xk] →
        (∀ steps, RomBound.HeapDescent h (.enum kexprEnum) xv steps → n + steps < 549755813888) →
        Tm κ 0 Γ h n E xv →
        ∃ k_out : Nat, xk = .field (k_out : F) ∧ k_out < 549755813888 ∧
          Ix.Kernel.Semantics.lamFirstArity E n = some k_out)
    (fun fname args h r h' cs ev ih hfn n E xv xk hargs hr hbnd_desc hE => by
      subst hfn hargs hr
      match Obs.«KernelCheck::lam_first_arity».obs ev with
      | .Lam_Succ_other (he118 := he) .. | .Lam_other (he141 := he) ..
      | .BVar_n0 (he186 := he) .. | .BVar_other_other (he264 := he) ..
      | .other (he287 := he) .. =>
        injection he with hxs; injection hxs with h01 _
        exact absurd (Value.field.inj h01) one_ne_zero
      | .Lam_Succ_Zero (x_b := xb) (ld12 := ld12) (ld47 := ld47) (ld71 := ld71)
          (op107 := op107) (ev84 := ev84) (hc109 := hc109) .. =>
        subst hc109
        obtain ⟨T, B, ℓ, rfl, _, hB, hℓ⟩ := hE.lam_of_load ld12
        obtain ⟨u, rfl, hu⟩ := Levels.rep_succ_of_load hℓ ld47
        obtain rfl := Levels.rep_zero_of_load hu ld71
        obtain rfl := binop_add_one_nat op107
        have hbnd_b : ∀ steps, RomBound.HeapDescent h (.enum kexprEnum) xb steps →
            (n + 1) + steps < 549755813888 := fun steps hdb => by
          have := hbnd_desc (steps + 1) (tm_lam_descent_mro hE ld12 hdb); omega
        obtain ⟨ko, hxk, hkolt, hlam⟩ :=
          ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega)
            ev84 rfl (n + 1) B xb xk rfl rfl hbnd_b hB
        exact ⟨ko, hxk, hkolt, by simpa [Ix.Kernel.Semantics.lamFirstArity, bmeta, Level.zeronessOf] using hlam⟩
      | .BVar_other_n0 (x_i := xi) (y215 := y215) (ld12 := ld12) (hne201 := hne201)
          (op230 := op230) (op221 := op221) (he240 := he240) .. =>
        injection he240 with hxs; injection hxs with _ hxs; injection hxs with hxk _
        cases n with
        | zero => exact (hne201 rfl).elim
        | succ m =>
          have hy215 : y215 = .field (m : F) := by
            have := binop_sub_one_nat (a := m + 1) (by omega) op230
            simpa using this
          obtain ⟨i_f, rfl, _, hbvar⟩ := hE.bvar_of_load ld12
          rcases hbvar with ⟨hi_lt, rfl⟩ | ⟨_, hbad, _⟩
          · rw [hy215] at op221
            simp only [evalBinOp, bind, Except.bind, pure, Except.pure, Option.some.injEq,
              Except.ok.injEq, Value.field.injEq] at op221
            have hif : i_f = (m : F) := sub_eq_zero.mp op221
            have hn_lt : m + 1 < 549755813888 := by
              have := hbnd_desc 0 (tm_ptr_descent_zero_mro hE); omega
            have hval_i : ZMod.val i_f = m := by
              rw [hif]; exact fval_natCast (by omega)
            refine ⟨m + 1, hxk, hn_lt, ?_⟩
            simp [Ix.Kernel.Semantics.lamFirstArity, hval_i]
          · omega)

private theorem subst_go_posLevels_isParam (ps : List LevelParam) :
    ∀ p : LevelParam,
      Level.subst.go ps (posLevels ps) p = .param p ∨
        ∃ q, Level.subst.go ps (posLevels ps) p = .param q := by
  have hgo : ∀ (ks : List LevelParam) (qs : List LevelParam) (p : LevelParam),
      Level.subst.go ks (qs.map .param) p = .param p ∨
        ∃ q, Level.subst.go ks (qs.map .param) p = .param q := by
    intro ks
    induction ks with
    | nil => intro qs p; cases qs <;> exact Or.inl rfl
    | cons k ks ih =>
      intro qs p
      cases qs with
      | nil => exact Or.inl rfl
      | cons q qs =>
        by_cases hkp : k = p
        · exact Or.inr ⟨q, by simp [Level.subst.go, hkp]⟩
        · simpa [Level.subst.go, hkp] using ih qs p
  exact hgo ps (List.range ps.length)

/-- Any observed wrapper key `w` that is stored in `env` has matching `wrapperArity env.find? w`. -/
theorem wrapperArity_of_wrapperObserved {E₀ : Ixon.Env} {t : Ix.Kernel.RoleTable}
    {lim : Option Nat} {env : Env .anon} {calls : List (Call F)} {w : KKey} {n : Nat}
    (hlf : ScopedLoadFacts (Ctx.stored ⟨E₀, env, t, lim⟩))
    (hgood : Good ⟨E₀, env, t, lim⟩ calls)
    (hstored : (env.find? w).isSome = true)
    (hobs : WrapperObserved calls t w n) :
    Ix.Kernel.Semantics.wrapperArity env.find? w = some n := by
  obtain ⟨a, addr, ptr, nl, ty, val, saf, hint, h0, h_ci, h_la, cs_ci, cs_la,
    hkw, ha, ev_ci, hs_ci, hld, hcl_la, ev_la, hs_la, hn⟩ := hobs
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hstored
  have hκ : (Ctx.stored ⟨E₀, env, t, lim⟩).κ (ixAddr a) = w := by
    rw [← hkw]
    exact Ctx.stored_key_of_find (c := ⟨E₀, env, t, lim⟩) (hkw.symm ▸ hci)
  have hres : (Ctx.stored ⟨E₀, env, t, lim⟩).κ (ixAddr a) ≠ unresolvedKey := by
    rw [hκ, ← hkw]; exact Resolved.ne
  have hgood_ci : CoreGood (Ctx.stored ⟨E₀, env, t, lim⟩) cs_ci :=
    CoreGood.ofRaw (hgood.sub hs_ci) (fun _ _ => trivial)
  obtain ⟨ci', hci', v, hv, hrep⟩ := hlf.getCI addr ptr h0 h_ci cs_ci a ev_ci trivial hres hgood_ci ha
  rw [hκ] at hci'
  have hci_eq : ci' = ci := Option.some.inj (hci'.symm.trans hci)
  subst hci_eq
  rw [hld] at hv; injection hv with hv; subst hv
  obtain ⟨cvD, valD, _, rfl, _, hval_tm⟩ := CIRep.defn_inv hrep
  have hdesc_lt : ∀ steps, RomBound.HeapDescent h_ci (.enum kexprEnum) val steps →
      0 + steps < 549755813888 := fun steps hd => by
    have hlt := RomBound.bounded_descent_lt hgood.2 hcl_la List.mem_cons_self hd
    omega
  obtain ⟨k_out, hxk, hkolt, hlfa⟩ :=
    lam_first_arity_tm_mro _ _ _ _ _ _ ev_la rfl 0 (posOf cvD.levelParams valD) val (.field (n : F))
      (by simp) rfl hdesc_lt (hval_tm 0 (fun _ => default))
  have hkn : n = k_out := by
    have hv := congrArg ZMod.val (Value.field.inj hxk)
    rw [fval_natCast (by omega), fval_natCast (by omega)] at hv
    exact hv
  subst hkn
  have hlfa' := lamFirstArity_instantiateLevelParams cvD.levelParams (posLevels cvD.levelParams)
    hlfa (subst_go_posLevels_isParam cvD.levelParams)
  simp [Ix.Kernel.Semantics.wrapperArity, hci, hlfa']

private theorem consumeAt_some_some_inv_mro {W : KKey → Option (Option Nat)} {t a : KExpr}
    (h : consumeAt W t = some (some a)) :
    ∃ w us rest, t.getAppFn = .const w us ∧ t.getAppArgs = a :: rest ∧
      W w = some (some (rest.length + 1)) := by
  unfold consumeAt consumeOf appHead at h
  cases hfn : t.getAppFn with
  | const w us =>
    cases hargs : t.getAppArgs with
    | nil => simp [hfn, hargs] at h
    | cons hd tl =>
      simp only [hfn, hargs] at h
      cases hw : W w with
      | none => simp [hw] at h
      | some opt =>
        simp only [hw] at h
        cases opt with
        | none => simp at h
        | some n =>
          simp only [Option.map_some, Option.some.injEq] at h
          split at h
          · rename_i heq
            injection h with h2; subst h2
            exact ⟨w, us, tl, rfl, rfl, by rw [hw, heq]⟩
          · cases h
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _
  | proj _ _ _ =>
    simp [hfn] at h

/-- Convert `ConsumesObs` to `WrapDom env.find?` directly whenever `t.constsResolve env = true`. -/
theorem consumesObs_toWrapDom_resolved {E₀ E_load : Ixon.Env} {t : Ix.Kernel.RoleTable}
    {lim : Option Nat} {env : Env .anon} {calls : List (Call F)}
    (hlf : ScopedLoadFacts (Ctx.stored ⟨E_load, env, t, lim⟩))
    (hgood : Good ⟨E_load, env, t, lim⟩ calls)
    {e c : KExpr} (hcr : e.constsResolve env = true)
    (h : ConsumesObs (wrapAt t E₀) (WrapperObserved calls t) e c) :
    c.constsResolve env = true ∧
      ∀ {e' : KExpr}, WrapRel env.find? c e' → WrapDom env.find? e e' := by
  induction h with
  | refl _ => exact ⟨hcr, fun hr => .keep hr⟩
  | @step u a c w n hc hd hw ho _ ih =>
    obtain ⟨w', us, rest, hfn, hargs, hw'⟩ := consumeAt_some_some_inv_mro hc
    have hweq : w' = w := by
      unfold appHead at hd; rw [hfn] at hd; exact Option.some.inj hd
    subst hweq
    have hneq : rest.length + 1 = n := Option.some.inj (Option.some.inj (hw'.symm.trans hw))
    subst hneq
    have hw_stored : (env.find? w').isSome = true := by
      have hfn_cr := constsResolve_getAppFn hcr
      rw [hfn] at hfn_cr
      simpa [Expr.constsResolve] using hfn_cr
    have ha_cr : a.constsResolve env = true :=
      constsResolve_getAppArgs hcr (by rw [hargs]; simp)
    have hwa := wrapperArity_of_wrapperObserved hlf hgood hw_stored ho
    have hcw : Ix.Kernel.Semantics.consumeWrapper env.find? u = some a := by
      simp [Ix.Kernel.Semantics.consumeWrapper, hfn, hargs, hwa]
    obtain ⟨hc_cr, hdom⟩ := ih ha_cr
    exact ⟨hc_cr, fun hr => .consume hcw (hdom hr)⟩

/-- Convert `WrapConsObs` to `WrapRel env.find?` whenever the generated left side resolves in `env`. -/
theorem wrapConsObs_toWrapRel_resolved {E₀ E_load : Ixon.Env} {t : Ix.Kernel.RoleTable}
    {lim : Option Nat} {env : Env .anon} {calls : List (Call F)}
    (hlf : ScopedLoadFacts (Ctx.stored ⟨E_load, env, t, lim⟩))
    (hgood : Good ⟨E_load, env, t, lim⟩ calls)
    {g d : KExpr} (hcr : g.constsResolve env = true)
    (h : WrapConsObs (wrapAt t E₀) (WrapperObserved calls t) g d) :
    WrapRel env.find? g d := by
  induction h with
  | bvar i => exact .bvar i
  | fvar ht => exact .fvar (exprLvEq_wrapRel env.find? ht)
  | sort hu => exact .sort hu
  | const hus => exact .const (wrapLevels_of_lvEqList hus)
  | lit l => exact .lit l
  | app _ _ ihf iha =>
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr
    exact .app (ihf hcr.1) (iha hcr.2)
  | lam hpw hcs _ _ ihd ihb =>
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr
    obtain ⟨hc_cr, hdom⟩ := consumesObs_toWrapDom_resolved hlf hgood hcr.1 hcs
    exact .lam hpw (hdom (ihd hc_cr)) (ihb hcr.2)
  | forallE hpw hcs _ _ ihd ihb =>
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr
    obtain ⟨hc_cr, hdom⟩ := consumesObs_toWrapDom_resolved hlf hgood hcr.1 hcs
    exact .forallE hpw (hdom (ihd hc_cr)) (ihb hcr.2)
  | letE _ _ _ iht ihv ihb =>
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr
    exact .letE (iht hcr.1.1) (ihv hcr.1.2) (ihb hcr.2)
  | proj _ ihe =>
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr
    exact .proj (ihe hcr.2)

/-- `WrapConsEqObs` on a member recursor type preserves the exact major-domain constant head,
literal level list, and literal parameter `bvar` spine, certifying `Expr.recRulePlain = true`
after inverse positional level renaming. -/
theorem recRulePlain_of_wrapConsEqObs {W : KKey → Option (Option Nat)} {ObsW : KKey → Nat → Prop}
    {Rty ty_pos : KExpr} {mI rP nP : Nat} {I : KKey} {us_g : List KLevel}
    {lpsR cjLps : List LevelParam}
    (hnP_le : nP ≤ rP) (hrP_le : rP ≤ mI)
    (hI_not_wrap : W I = some none)
    (hwr : WrapConsEqObs W ObsW Rty ty_pos)
    (hRty_maj : ∃ bsG domG bodyG mG,
      Rty.stripPis mI = some (bsG, .forallE domG bodyG mG) ∧
      domG.getAppFn = .const I us_g ∧
      domG.getAppArgs.take nP = (List.range nP).map (fun k => Expr.bvar (mI - 1 - k)))
    (hus_eq : us_g.map (invPosLevel lpsR) = cjLps.map .param) :
    Expr.recRulePlain (invPosOf lpsR ty_pos) mI rP nP cjLps = true := by
  obtain ⟨bsG, domG, bodyG, mG, hstripG, hfnG, htakeG⟩ := hRty_maj
  have hpeel : ∀ (k : Nat) {G D : KExpr} {bs : List (KExpr × BinderMeta)} {rest : KExpr},
      WrapConsEqObs W ObsW G D → G.stripPis k = some (bs, rest) →
      ∃ bsD restD, D.stripPis k = some (bsD, restD) ∧ WrapConsEqObs W ObsW rest restD := by
    intro k
    induction k with
    | zero =>
      intro G D bs rest h hst
      simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      exact ⟨[], D, rfl, h⟩
    | succ k ih =>
      intro G D bs rest h hst
      cases G with
      | forallE dg bg mg =>
        simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
        obtain ⟨⟨bs', rest'⟩, hst', hpair⟩ := hst
        injection hpair with hbs hrest; subst hbs hrest
        obtain ⟨c, dd, bd, md, rfl, -, -, -, hrb⟩ := h.forallE_inv
        obtain ⟨bsD, restD, hstD, hr⟩ := ih hrb hst'
        exact ⟨(dd, md) :: bsD, restD, by simp [Expr.stripPis, hstD], hr⟩
      | _ => simp [Expr.stripPis] at hst
  obtain ⟨bsD, restD, hstripD, hrest_wr⟩ := hpeel mI hwr hstripG
  obtain ⟨c, domD, bodyD, mD, rfl, -, hcs, hcd, -⟩ := hrest_wr.forallE_inv
  have hdom_wr : WrapConsEqObs W ObsW domG domD := by
    have hce : c = domG := by
      cases hcs with
      | refl _ => rfl
      | step hc hd hw _ _ =>
        unfold appHead at hd
        rw [hfnG] at hd
        injection hd with hwI; subst hwI
        rw [hI_not_wrap] at hw; cases hw
    subst hce; exact hcd
  have hfnD : domD.getAppFn = .const I us_g := (hdom_wr.getAppFn_const_eq hfnG).1
  have hargs_wr : ∀ {e₁ e₂ : KExpr}, WrapConsEqObs W ObsW e₁ e₂ →
      ∀ {k : Nat}, e₁.getAppArgs.take k = (List.range k).map (fun j => Expr.bvar (mI - 1 - j)) →
        e₂.getAppArgs.take k = (List.range k).map (fun j => Expr.bvar (mI - 1 - j)) := by
    have hlist : ∀ {e₁ e₂ : KExpr}, WrapConsEqObs W ObsW e₁ e₂ →
        e₁.getAppArgs.length = e₂.getAppArgs.length ∧
        ∀ i (h₁ : i < e₁.getAppArgs.length) (h₂ : i < e₂.getAppArgs.length),
          WrapConsEqObs W ObsW (e₁.getAppArgs[i]'h₁) (e₂.getAppArgs[i]'h₂) := by
      intro e₁ e₂ h
      induction e₁ generalizing e₂ with
      | app f₁ a₁ ihf _ =>
        obtain ⟨f₂, a₂, rfl, hf, ha⟩ := h.app_inv
        obtain ⟨hlen, hget⟩ := ihf hf
        refine ⟨by simp [Expr.getAppArgs, hlen], fun i h₁ h₂ => ?_⟩
        simp only [Expr.getAppArgs] at h₁ h₂ ⊢
        by_cases hi : i < f₁.getAppArgs.length
        · have hi2 : i < f₂.getAppArgs.length := by omega
          rw [List.getElem_append_left hi, List.getElem_append_left hi2]
          exact hget i hi hi2
        · have hi_eq : i = f₁.getAppArgs.length := by simp at h₁; omega
          subst hi_eq
          have h1' : f₁.getAppArgs.length = f₂.getAppArgs.length := hlen
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem_cons_zero]
          rw [List.getElem_append_right (by omega)]
          simp [h1', ha]
      | bvar _ => cases h.bvar_inv; exact ⟨rfl, fun _ h₁ => nomatch h₁⟩
      | fvar _ _ => cases h; exact ⟨rfl, fun _ h₁ => nomatch h₁⟩
      | sort _ => cases h.sort_inv; exact ⟨rfl, fun _ h₁ => nomatch h₁⟩
      | const _ _ => cases h.const_inv; exact ⟨rfl, fun _ h₁ => nomatch h₁⟩
      | lam _ _ _ => cases h; exact ⟨rfl, fun _ h₁ => nomatch h₁⟩
      | forallE _ _ _ => cases h; exact ⟨rfl, fun _ h₁ => nomatch h₁⟩
      | letE _ _ _ _ => cases h; exact ⟨rfl, fun _ h₁ => nomatch h₁⟩
      | lit _ => cases h; exact ⟨rfl, fun _ h₁ => nomatch h₁⟩
      | proj _ _ _ => cases h; exact ⟨rfl, fun _ h₁ => nomatch h₁⟩
    intro e₁ e₂ h k htk
    obtain ⟨hlen, hget⟩ := hlist h
    apply List.ext_getElem
    · have hlt := congrArg List.length htk
      simp only [List.length_take, List.length_map, List.length_range] at hlt ⊢
      omega
    · intro i h1 h2
      simp only [List.getElem_take, List.getElem_map, List.getElem_range]
      have h1' : i < e₁.getAppArgs.length := by simp at h1; omega
      have h2' : i < e₂.getAppArgs.length := by simp at h1; omega
      have hbv1 : e₁.getAppArgs[i]'h1' = .bvar (mI - 1 - i) := by
        have hg := congrArg (fun l => l[i]?) htk
        simp only [List.getElem?_take, show i < k by simp at h2; exact h2, ↓reduceIte,
          List.getElem?_eq_getElem h1', List.getElem?_map,
          List.getElem?_range (by simp at h2; exact h2)] at hg
        exact Option.some.inj hg
      have hwr_i := hget i h1' h2'
      rw [hbv1] at hwr_i
      exact hwr_i.bvar_inv
  have htakeD := hargs_wr hdom_wr htakeG
  have hstrip_inv : (invPosOf lpsR ty_pos).stripPis mI =
      some (bsD.map (fun p => (invPosOf lpsR p.1,
        { p.2 with pw := Level.substPW (List.range lpsR.length) (lpsR.map .param) p.2.pw })),
        .forallE (invPosOf lpsR domD) (invPosOf lpsR bodyD)
          { mD with pw := Level.substPW (List.range lpsR.length) (lpsR.map .param) mD.pw }) := by
    have h := stripPis_instantiateLevelParams_full (List.range lpsR.length) (lpsR.map .param)
      mI ty_pos
    rw [hstripD] at h
    simpa [invPosOf, Expr.instantiateLevelParams] using h
  unfold Expr.recRulePlain
  rw [hstrip_inv]
  simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, hnP_le, hrP_le, true_and]
  rw [invPosOf, getAppFn_instantiateLevelParams, hfnD, getAppArgs_instantiateLevelParams]
  simp only [Expr.instantiateLevelParams, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · exact hus_eq
  · rw [← List.map_take, htakeD]
    simp [Expr.instantiateLevelParams]

/-- **Auxiliary `.nested lvls pins` firing condition** (`BlockChecked.lean:537-550`) directly
from `rec_major_pins` and `lower_pins`, transported by `invPosOf lpsR`. -/
theorem nested_fire_of_rec_major_pins {env : Env .anon} {lpsR : List LevelParam}
    {ty_pos dom_pos body_pos : KExpr} {bs_pos : List (KExpr × BinderMeta)} {m_maj : BinderMeta}
    {D : KKey} {lvls_p : List KLevel} {args_p : List KExpr} {rP ni inp : Nat}
    (hty_lps : ty_pos.allLevelParamsDefined (List.range lpsR.length) = true)
    (hty_cr : ty_pos.constsResolve env = true)
    (hstrip : ty_pos.stripPis (rP + ni) = some (bs_pos, .forallE dom_pos body_pos m_maj))
    (hfn : dom_pos.getAppFn = .const D lvls_p)
    (hargs : dom_pos.getAppArgs = args_p)
    (hlen : args_p.length = inp + ni)
    (hdrop : args_p.drop inp = (List.range ni).map fun m => .bvar (ni - 1 - m))
    (hno : ∀ P ∈ args_p.take inp, noLooseIn 0 ni P = true)
    (hpins_fv : ∀ P ∈ (args_p.take inp).map (Expr.lowerBVars ni 0),
      P.hasFvar = false ∧ P.looseBVarsBounded rP = true) :
    let lvls := lvls_p.map (invPosLevel lpsR)
    let pins := ((args_p.take inp).map (Expr.lowerBVars ni 0)).map (invPosOf lpsR)
    rP ≤ rP + ni ∧
    pins.length = inp ∧
    (∀ l ∈ lvls, l.allParamsDefined lpsR = true) ∧
    (∀ pin ∈ pins, pin.hasFvar = false ∧
      pin.allLevelParamsDefined lpsR = true ∧
      pin.constsResolve env = true ∧
      pin.looseBVarsBounded rP = true) ∧
    ∃ pre dom body bm,
      (invPosOf lpsR ty_pos).stripPis (rP + ni) = some (pre, .forallE dom body bm) ∧
      dom.getAppFn = .const D lvls ∧
      dom.getAppArgs =
        pins.map (Expr.liftLooseBVars ni 0) ++
          (List.range ni).map (fun i => Expr.bvar (ni - 1 - i)) := by
  have hdom_props : ∀ (k : Nat) {E : KExpr} {bs : List (KExpr × BinderMeta)} {rest : KExpr},
      E.stripPis k = some (bs, rest) →
      E.allLevelParamsDefined (List.range lpsR.length) = true →
      E.constsResolve env = true →
      rest.allLevelParamsDefined (List.range lpsR.length) = true ∧ rest.constsResolve env = true := by
    intro k
    induction k with
    | zero =>
      intro E bs rest hst hl hc
      simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst; exact ⟨hl, hc⟩
    | succ k ih =>
      intro E bs rest hst hl hc
      cases E with
      | forallE d b m =>
        simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
        obtain ⟨⟨bs', rest'⟩, hst', hpair⟩ := hst
        injection hpair with hbs hrest; subst hbs hrest
        simp only [Expr.allLevelParamsDefined, Expr.constsResolve, Bool.and_eq_true] at hl hc
        exact ih hst' hl.1.2 hc.2
      | _ => simp [Expr.stripPis] at hst
  obtain ⟨hfa_lps, hfa_cr⟩ := hdom_props (rP + ni) hstrip hty_lps hty_cr
  simp only [Expr.allLevelParamsDefined, Expr.constsResolve, Bool.and_eq_true] at hfa_lps hfa_cr
  have hdom_lps : dom_pos.allLevelParamsDefined (List.range lpsR.length) = true := hfa_lps.1.1
  have hdom_cr : dom_pos.constsResolve env = true := hfa_cr.1
  have hlps_fn : ∀ {e : KExpr}, e.allLevelParamsDefined (List.range lpsR.length) = true →
      e.getAppFn.allLevelParamsDefined (List.range lpsR.length) = true := by
    intro e; induction e with
    | app f _ ihf _ =>
      intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h; exact ihf h.1
    | _ => intro h; exact h
  have hlps_args : ∀ {e a : KExpr}, e.allLevelParamsDefined (List.range lpsR.length) = true →
      a ∈ e.getAppArgs → a.allLevelParamsDefined (List.range lpsR.length) = true := by
    intro e a; induction e with
    | app f x ihf _ =>
      intro h ha
      simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
      simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at ha
      rcases ha with hf | rfl
      · exact ihf h.1 hf
      · exact h.2
    | _ => intro _ ha; simp [Expr.getAppArgs] at ha
  have hcr_lower : ∀ (k : Nat) (e : KExpr) (c : Nat),
      e.constsResolve env = true → (e.lowerBVars k c).constsResolve env = true := by
    intro k e
    induction e with
    | bvar i => intro c _; simp only [Expr.lowerBVars]; split <;> rfl
    | fvar _ _ _ => intro _ h; exact h
    | sort _ | const _ _ | lit _ => intro _ h; exact h
    | app _ _ ihf iha =>
      intro c h; simp only [Expr.lowerBVars, Expr.constsResolve, Bool.and_eq_true] at h ⊢
      exact ⟨ihf c h.1, iha c h.2⟩
    | lam _ _ _ iht ihb =>
      intro c h; simp only [Expr.lowerBVars, Expr.constsResolve, Bool.and_eq_true] at h ⊢
      exact ⟨iht c h.1, ihb (c + 1) h.2⟩
    | forallE _ _ _ iht ihb =>
      intro c h; simp only [Expr.lowerBVars, Expr.constsResolve, Bool.and_eq_true] at h ⊢
      exact ⟨iht c h.1, ihb (c + 1) h.2⟩
    | letE _ _ _ _ iht ihv ihb =>
      intro c h; simp only [Expr.lowerBVars, Expr.constsResolve, Bool.and_eq_true] at h ⊢
      exact ⟨⟨iht c h.1.1, ihv c h.1.2⟩, ihb (c + 1) h.2⟩
    | proj _ _ _ ih =>
      intro c h; simp only [Expr.lowerBVars, Expr.constsResolve, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih c h.2⟩
  refine ⟨Nat.le_add_right rP ni, ?_, ?_, ?_, ?_⟩
  · simp [List.length_take, hlen]
  · intro l hl
    obtain ⟨lp, hlp, rfl⟩ := List.mem_map.mp hl
    have hfn_lps := hlps_fn hdom_lps
    rw [hfn] at hfn_lps
    simp only [Expr.allLevelParamsDefined, List.all_eq_true] at hfn_lps
    exact invPosLevel_allParamsDefined (hfn_lps lp hlp)
  · intro pin hpin
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpin
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hq
    have hP_in : P ∈ dom_pos.getAppArgs := hargs ▸ List.mem_of_mem_take hP
    obtain ⟨hfv, hlbd⟩ := hpins_fv _ (List.mem_map_of_mem hP)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [invPosOf_hasFvar]; exact hfv
    · apply invPosOf_allLevelParamsDefined
      rw [allLevelParamsDefined_lowerBVars ni (List.range lpsR.length) P 0]
      exact hlps_args hdom_lps hP_in
    · rw [invPosOf_constsResolve]
      exact hcr_lower ni P 0 (constsResolve_getAppArgs hdom_cr hP_in)
    · rw [invPosOf_looseBVarsBounded]; exact hlbd
  · have hstrip_inv := stripPis_instantiateLevelParams_full
      (List.range lpsR.length) (lpsR.map .param) (rP + ni) ty_pos
    rw [hstrip] at hstrip_inv
    refine ⟨_, invPosOf lpsR dom_pos, invPosOf lpsR body_pos,
      { m_maj with pw := Level.substPW (List.range lpsR.length) (lpsR.map .param) m_maj.pw },
      by simpa [invPosOf, Expr.instantiateLevelParams] using hstrip_inv, ?_, ?_⟩
    · rw [invPosOf, getAppFn_instantiateLevelParams, hfn]
      simp [Expr.instantiateLevelParams, invPosLevel]
    · rw [invPosOf, getAppArgs_instantiateLevelParams, hargs]
      conv_lhs => rw [← List.take_append_drop inp args_p, hdrop]
      rw [List.map_append]
      congr 1
      · simp only [List.map_map]
        apply List.map_congr_left
        intro P hP
        simp only [Function.comp_apply, invPosOf]
        rw [← instantiateLevelParams_liftLooseBVars,
          liftLooseBVars_lowerBVars_of_noLooseIn (hno P hP)]
      · simp [Expr.instantiateLevelParams]

/-! ## Section 3: Small Obs inversion specs for `KernelModeled` and `KernelCheck` -/

/-- Predicate for a mutual constant being a recursor. -/
def isRecrMut : Ixon.MutConst → Bool
  | .recr _ => true
  | _ => false

/-- **`KernelModeled::muts_recr_count`** counts the `.recr` members of a `MutConst` list. -/
theorem muts_recr_count_spec :
    ∀ {ms : List Ixon.MutConst} {x_members r : SourceValue F} {h h' : Heap F}
      {calls : List (Call F)},
      Core.Specs.Callees.MembersRep h ms x_members →
      ObsFn W "KernelModeled::muts_recr_count" [x_members] h r h' calls →
      r = .field ((ms.filter isRecrMut).length : F) ∧ h' = h := by
  intro ms
  induction ms with
  | nil =>
    intro x_members r h h' calls hms ev
    cases Obs.«KernelModeled::muts_recr_count».obs ev with
    | Nil _ hr hh _ => subst hr hh; simp
    | Cons_Recr _ _ _ _ _ ld12 _ _ _ _ | Cons_other _ _ _ ld12 _ _ _ =>
      obtain ⟨_, _, he, -, -⟩ := Lib.rep_cons_of_load hms ld12; cases he
  | cons m rest ih =>
    intro x_members r h h' calls hms ev
    cases Obs.«KernelModeled::muts_recr_count».obs ev with
    | Nil ld12 _ _ _ => cases Lib.rep_nil_of_load hms ld12
    | Cons_Recr x_rest w56 x62 m64 cs73 ld12 ev75 hm64 op69 _ =>
      subst hm64
      obtain ⟨z, zs, he, ⟨x, hmc⟩, hzs⟩ := Lib.rep_cons_of_load hms ld12
      injection he with he1 he2; subst he1 he2
      obtain ⟨rfl, rfl⟩ := ih hzs ev75
      have hr : r = .field (((rest.filter isRecrMut).length : F) + 1) := by
        simp only [evalBinOp, Except.ok.injEq] at op69; exact op69.symm
      subst hr
      cases m with
      | recr _ =>
        have hi : isRecrMut (.recr ‹_›) = true := rfl
        rw [List.filter_cons_of_pos hi, List.length_cons, Nat.cast_add, Nat.cast_one]
        exact ⟨rfl, rfl⟩
      | defn _ | indc _ =>
        rw [Core.Specs.Callees.mutCtor] at hmc
        injection hmc with _ hc _; exact absurd hc (by decide)
    | Cons_other x_m x_rest cs93 ld12 hne86 ev95 _ =>
      obtain ⟨z, zs, he, ⟨x, hmc⟩, hzs⟩ := Lib.rep_cons_of_load hms ld12
      injection he with he1 he2; subst he1 he2
      obtain ⟨rfl, rfl⟩ := ih hzs ev95
      cases m with
      | recr _ => exact (hne86 [x] rfl hmc).elim
      | defn _ =>
        rw [List.filter_cons_of_neg (fun h => Bool.noConfusion h)]; exact ⟨rfl, rfl⟩
      | indc _ =>
        rw [List.filter_cons_of_neg (fun h => Bool.noConfusion h)]; exact ⟨rfl, rfl⟩

/-- **`KernelModeled::block_nparams`** witnesses the first inductive member and returns its
parameter count `< 2^56`. -/
theorem block_nparams_obs {ms : List Ixon.MutConst} {x_members r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hms : RepList Ingress.mutConstListEnum Ingress.RepMutConst h ms x_members)
    (ev : ObsFn W "KernelModeled::block_nparams" [x_members] h r h' cs) :
    ∃ (ind₀ : Ixon.Inductive) (rest : List Ixon.MutConst),
      ms = .indc ind₀ :: rest ∧
      ind₀.params.toNat < 72057594037927936 ∧
      r = .field (ind₀.params.toNat : F) := by
  match Obs.«KernelModeled::block_nparams».obs ev with
  | .run (x_params := x_params) (ld12 := ld12) (ev115 := ev115) (he173 := hr) .. =>
    subst hr
    obtain ⟨m0, rest, hms_eq, hm0, -⟩ := Lib.rep_cons_of_load hms ld12
    subst hms_eq
    cases m0 with
    | indc ind₀ =>
      obtain ⟨iv, hval, hind⟩ := hm0
      obtain ⟨_, _, hiv, -, -⟩ := hind
      rw [hiv] at hval
      injection hval with _ _ hargs
      injection hargs with hind_eq _
      injection hind_eq with _ _ hfields
      injection hfields with _ hf2
      injection hf2 with _ hf3
      injection hf3 with hpx _
      subst hpx
      obtain ⟨hlt, hret, -⟩ := Lib.u64_to_field_spec (Deserialize.repU64_u64Value h ind₀.params) ev115
      exact ⟨ind₀, rest, rfl, hlt, hret⟩
    | defn _ | recr _ =>
      obtain ⟨_, hval, -⟩ := hm0
      exact absurd (Value.construct.inj hval).2.1 (by decide)

private theorem level_is_not_zero_bit_aux :
    ∀ (fname : String) (args : List (SourceValue F)) (h : Heap F) (r : SourceValue F)
      (h' : Heap F) (cs : List (Call F)),
      ObsFn W fname args h r h' cs → fname = "KernelLevels::level_is_not_zero" →
      r = .field 0 ∨ r = .field 1 :=
  ObsFn.strong_induction (world := W)
    (fun fname _ _ r _ _ => fname = "KernelLevels::level_is_not_zero" → r = .field 0 ∨ r = .field 1)
    (fun fname args h r h' cs ev ih hfn => by
      subst hfn
      have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.KernelLevels.level_is_not_zero.lookup
        (by simp [IxVM_A.KernelLevels.level_is_not_zero, ControlLower.hasControl]) ev
      simp only [IxVM_A.KernelLevels.level_is_not_zero] at d0
      obtain ⟨_, _, _, _, _, _, _, sel, dArm, rfl⟩ := d0.matchValue_inv
      rcases selectArm_cons_inv sel with ⟨_, rfl⟩ | ⟨_, sel⟩
      · obtain ⟨rfl, -, -⟩ := dArm.literal_inv; exact Or.inl rfl
      · rcases selectArm_cons_inv sel with ⟨_, rfl⟩ | ⟨_, sel⟩
        · obtain ⟨rfl, -, -⟩ := dArm.literal_inv; exact Or.inl rfl
        · rcases selectArm_cons_inv sel with ⟨_, rfl⟩ | ⟨_, sel⟩
          · obtain ⟨rfl, -, -⟩ := dArm.literal_inv; exact Or.inr rfl
          · rcases selectArm_cons_inv sel with ⟨_, rfl⟩ | ⟨_, sel⟩
            · obtain ⟨_, _, _, _, _, _, _, sel2, dArm2, -⟩ := dArm.matchValue_inv
              rcases selectArm_cons_inv sel2 with ⟨_, rfl⟩ | ⟨_, sel2⟩
              · obtain ⟨rfl, -, -⟩ := dArm2.literal_inv; exact Or.inl rfl
              · rcases selectArm_cons_inv sel2 with ⟨_, rfl⟩ | ⟨_, sel2⟩
                · obtain ⟨rfl, -, -⟩ := dArm2.literal_inv; exact Or.inr rfl
                · exact (selectArm_nil_inv sel2).elim
            · rcases selectArm_cons_inv sel with ⟨_, rfl⟩ | ⟨_, sel⟩
              · obtain ⟨_, _, _, cs', a', ev', hc'⟩ := dArm.call_inv
                rw [instanceName_plain_some] at ev'
                obtain ⟨_, _, _, _, _, rfl, dv, a'', hc_a⟩ := a'.cons_inv
                obtain ⟨_, rfl, hc_v⟩ := dv.var_inv
                obtain ⟨rfl, rfl, hc_n⟩ := a''.nil_inv
                subst hc_v hc_n hc_a hc'
                exact ih _ _ _ _ _ _ (by simp only [List.length_append, List.length_cons]; omega) ev' rfl
              · exact (selectArm_nil_inv sel).elim)

/-- **`KernelLevels::level_is_not_zero`** always returns either `0` or `1`. -/
theorem level_is_not_zero_bit {xl r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelLevels::level_is_not_zero" [xl] h r h' cs) :
    r = .field 0 ∨ r = .field 1 :=
  level_is_not_zero_bit_aux _ _ _ _ _ _ ev rfl

/-- **`KernelModeled::assert_no_role`**: no address in `as` is bound to any role in `t`, so every
key `Core.keyOf t (ixAddr a)` is `.id (ixAddr a)` (a base, unreserved, non-proj-shaped key). -/
theorem assert_no_role_spec {t : Ix.Kernel.RoleTable} {bAddr : _root_.Address} {lim : Option Nat}
    {x_rc : SourceValue F} (hwf : t.wf = true) :
    ∀ {as : List Bytes.Address} {xs r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      Claim.RCLimRep t bAddr lim h x_rc →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h as xs →
      ObsFn W "KernelModeled::assert_no_role" [x_rc, xs] h r h' cs →
      h' = h ∧ ∀ a ∈ as,
        (∀ ro, t.addressOf? ro ≠ some (ixAddr a)) ∧
        Core.keyOf t (ixAddr a) = Ix.Kernel.Key.id (ixAddr a) ∧
        Ix.Kernel.reservedBasisNames.contains (Core.keyOf t (ixAddr a)) = false ∧
        (Core.keyOf t (ixAddr a)).isProjFnShape = false ∧
        isBaseKey (Core.keyOf t (ixAddr a)) = true := by
  intro as
  induction as with
  | nil =>
    intro xs r h h' cs _ has ev
    cases Obs.«KernelModeled::assert_no_role».obs ev with
    | Nil _ _ hh _ => exact ⟨hh, fun _ hm => nomatch hm⟩
    | Cons _ _ _ _ _ _ ld _ _ _ _ =>
      obtain ⟨_, _, he, -, -⟩ := Lib.rep_cons_of_load has ld; cases he
  | cons a rest ih =>
    intro xs r h h' cs hrc has ev
    cases Obs.«KernelModeled::assert_no_role».obs ev with
    | Nil ld _ _ _ => cases Lib.rep_nil_of_load has ld
    | Cons x_x x_rest v_idx m_op cs_1 cs_2 ld ev_idx hv0 ev_rest _ =>
      obtain ⟨a', rest', heq, ra, hrest⟩ := Lib.rep_cons_of_load has ld
      injection heq with h1 h2; subst h1 h2
      subst hv0
      obtain ⟨hm_eq, hres⟩ := Claim.role_index_of_lim_spec hrc ⟨a, ra, rfl⟩ ev_idx
      subst m_op
      have hno : ∀ ro, t.addressOf? ro ≠ some (ixAddr a) := by
        rcases hres with ⟨-, hnone⟩ | ⟨ro, hne, _⟩
        · exact hnone
        · exact absurd (Value.field.inj hne).symm (RolesAux.roleNum_add_one_ne_zero ro)
      have hkey : Core.keyOf t (ixAddr a) = Ix.Kernel.Key.id (ixAddr a) :=
        Core.keyOf_of_unbound hwf hno
      obtain ⟨hh', hrest_out⟩ := ih hrc hrest ev_rest
      refine ⟨hh', fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · refine ⟨hno, hkey, ?_, ?_, ?_⟩
        · rw [hkey]; unfold Ix.Kernel.reservedBasisNames; simp
        · rw [hkey]; rfl
        · rw [hkey]; rfl
      · exact hrest_out x hx'

/-- **`KernelModeled::family_recs`**: returns either a `Muts` block's recursor-only member
addresses (length `rs.size`, every member a `.recr`), or a singleton list `[bR]` (length `1`). -/
theorem family_recs_spec {calls : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hbd : Bounded calls)
    {bR : Bytes.Address} {xrb r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (hbR : Bytes.RepAddressRef addrTy h bR xrb)
    (ev : ObsFn W "KernelModeled::family_recs" [xrb] h r h' cs) :
    ∃ as_r : List Bytes.Address,
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h' as_r r ∧
      ((as_r = [bR] ∧ ∀ cr rs, recordOf E₀ (ixAddr bR) = some cr → cr.info ≠ .muts rs) ∨
        ∃ (cr : Ixon.Constant) (rs : Array Ixon.MutConst),
          recordOf E₀ (ixAddr bR) = some cr ∧
          cr.info = .muts rs ∧
          (∀ m ∈ rs.toList, ∃ rc, m = .recr rc) ∧
          as_r.length = rs.size ∧
          (∀ i a, as_r[i]? = some a →
            ∃ rc, rs[i]? = some (.recr rc) ∧ ixAddr a = IxVM.V05.memberAddr (ixAddr bR) i (.recr rc))) := by
  match Obs.«KernelModeled::family_recs».obs ev with
  | .Recr (m2 := m2) (cs12 := cs12) (m197 := m197) (ev14 := evld) (he183 := hr) (hm182 := hh')
      (hm205 := hm197) (hc209 := hc) .. =>
    subst hr hh' hm197
    have ext1 : Heap.Extends h m2 := evld.heap_extends
    have ext2 : Heap.Extends m2 (m2 ++ [Value.construct addrListEnum "Nil" []]) :=
      Heap.Extends.snoc _ _
    have ext3 := Heap.Extends.snoc (m2 ++ [Value.construct addrListEnum "Nil" []])
      (Value.construct addrListEnum "Cons" [xrb, Value.ptr (.enum addrListEnum) m2.length])
    have hnil : RepList addrListEnum (Bytes.RepAddressRef addrTy)
        (m2 ++ [Value.construct addrListEnum "Nil" []]) []
        (.ptr (.enum addrListEnum) m2.length) :=
      Lib.rep_store_nil m2
    have hnot_muts : ∀ cr rs, recordOf E₀ (ixAddr bR) = some cr → cr.info ≠ .muts rs := by
      intro cr rs hcrE hmuts
      obtain ⟨-, bytes, c, hh, ha, hex, -, -, -, -, -, -, rep⟩ :=
        Ingress.load_verified_constant_decode hbR evld
      have hsub12 : ∀ cl ∈ cs12, cl ∈ calls := fun cl hcl => hsub cl (mem_of_eq hc (by mro_call_mem))
      have hcEq : c = cr :=
        hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hcrE)
          (Core.hashed_mono hsub12 hh) ha hex
      subst hcEq
      obtain ⟨iv, _, _, _, _, hv, hinfo⟩ := rep.toConstShapeRep
      injection hv with _ _ hl; injection hl with hm _
      rw [hmuts] at hinfo
      obtain ⟨xm, hshape, -⟩ := hinfo
      rw [hshape] at hm
      simp [Core.Specs.Callees.ixInfoEnum] at hm
    refine ⟨[bR], ?_, Or.inl ⟨rfl, hnot_muts⟩⟩
    exact .cons (by simp [List.getElem?_append_right])
      (Bytes.repAddressRef_heapMono₂ addrTy (ext1.trans (ext2.trans ext3)) hbR)
      (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ext3 hnil)
  | .Muts (m2 := m2) (cs12 := cs12) (x_members := xm) (v100 := v100) (v101 := v101)
      (m103 := m103) (cs111 := cs111) (m123 := m123) (cs131 := cs131) (cs146 := cs146)
      (ev14 := evld) (ev113 := evcnt) (ev133 := evlen) (heq142 := heq_cnt) (ev148 := evbra)
      (hc165 := hc) .. =>
    have hsub12 : ∀ cl ∈ cs12, cl ∈ calls := fun cl hcl => hsub cl (mem_of_eq hc (by mro_call_mem))
    obtain ⟨cr, rs, hbl, hrep⟩ := Claim.load_block_head hbR evld
    obtain ⟨hcrE, hmuts⟩ := (hbl.mono hsub12).stored hH
    have hmem_rep : Core.Specs.Callees.MembersRep m2 rs.toList xm :=
      Route.membersRep_of_repMutConstList hrep
    obtain ⟨hcnt, hm103⟩ := muts_recr_count_spec hmem_rep evcnt
    subst m103
    have evlen' : ObsFn W (Instance.mk "Lists::length" [.named "Ixon::MutConst" []]).symbol
        [xm] m2 v101 m123 cs131 := by
      rw [Obs.Names.«Lists::length<Ixon::MutConst>».symbol]; exact evlen
    have hrep' : RepList (Instance.mk "Lists::Node" [.named "Ixon::MutConst" []]).symbol
        Ingress.RepMutConst m2 rs.toList xm := by
      rw [Obs.Names.«Lists::Node<Ixon::MutConst>».symbol]; exact hrep
    obtain ⟨hlen_v, hm123⟩ := Lib.Lists.length_spec evlen' hrep'
    subst m123
    have hrs_lt : rs.toList.length < 2 ^ 39 := by
      have hmem_len : (⟨Obs.Names.«Lists::length<Ixon::MutConst>», [xm], m2⟩ : Call F) ∈ calls :=
        hsub _ (mem_of_eq hc (by mro_call_mem))
      exact RomBound.bounded_length_lt hbd hmem_len List.mem_cons_self hrep
    have hfilt_len : (rs.toList.filter isRecrMut).length = rs.toList.length := by
      have he : ((rs.toList.filter isRecrMut).length : F) = (rs.toList.length : F) :=
        Value.field.inj (hcnt.symm.trans (heq_cnt.trans hlen_v))
      have hle := List.length_filter_le isRecrMut rs.toList
      exact Core.ModeledAux.natCast_inj_lt (by omega) (by omega) he
    have hall_recr : ∀ m ∈ rs.toList, ∃ rc, m = .recr rc := by
      intro m hm
      have hfl := List.filter_eq_self.mpr
        ((List.length_filter_eq_length_iff (p := isRecrMut) (l := rs.toList)).mp hfilt_len)
      have hm' : isRecrMut m = true := (List.mem_filter.mp (hfl ▸ hm)).2
      cases m with
      | recr rc => exact ⟨rc, rfl⟩
      | defn _ | indc _ => simp [isRecrMut] at hm'
    obtain ⟨_, as_r, has_r, hmap⟩ := Ingress.build_recur_addrs_spec hmem_rep
      (Bytes.repAddressRef_heapMono₂ addrTy evld.heap_extends hbR) evbra
    have hlen_as : as_r.length = rs.size := by
      have := congrArg List.length hmap
      simpa using this
    refine ⟨as_r, has_r, Or.inr ⟨cr, rs, hcrE, hmuts, hall_recr, hlen_as, fun i a hi => ?_⟩⟩
    have hi_lt : i < rs.size := by
      have := (List.getElem?_eq_some_iff.mp hi).1; omega
    have hget : rs[i]? = some (rs[i]'hi_lt) := Array.getElem?_eq_getElem hi_lt
    obtain ⟨rc, hrc⟩ := hall_recr (rs[i]'hi_lt) (Array.mem_toList_iff.mpr (Array.getElem_mem hi_lt))
    rw [hrc] at hget
    refine ⟨rc, hget, ?_⟩
    have hm_i := congrArg (fun l => l[i]?) hmap
    simp only [List.getElem?_map, hi, Option.map_some, List.getElem?_mapIdx] at hm_i
    have htl : rs.toList[i]? = some (.recr rc) := by rwa [Array.getElem?_toList]
    rw [htl] at hm_i
    simp only [Option.map_some, Option.some.injEq] at hm_i
    rw [hm_i]
    exact (LoadedReads.memberAddr_eq_projAddr (ixAddr bR) i (.recr rc)).symm

private theorem validate_expr_well_scoped_bvars_aux {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {h₀ : Heap F} :
    ∀ (fname : String) (args : List (SourceValue F)) (h : Heap F) (r : SourceValue F)
      (h' : Heap F) (cs : List (Call F)),
      ObsFn W fname args h r h' cs → fname = "KernelCheck::validate_expr_well_scoped" →
      ∀ (k depth nl : Nat) (E : KExpr) (pe : SourceValue F),
        args = [pe, .field (depth : F), .field (nl : F)] →
        Heap.Extends h₀ h →
        (∀ steps, RomBound.HeapDescent h₀ (.enum kexprEnum) pe steps → depth + steps < 549755813888) →
        TmExact κ 0 Γ h₀ k E pe →
        E.looseBVarsBounded depth = true :=
  ObsFn.strong_induction (world := W)
    (fun fname args h _ _ _ => fname = "KernelCheck::validate_expr_well_scoped" →
      ∀ (k depth nl : Nat) (E : KExpr) (pe : SourceValue F),
        args = [pe, .field (depth : F), .field (nl : F)] →
        Heap.Extends h₀ h →
        (∀ steps, RomBound.HeapDescent h₀ (.enum kexprEnum) pe steps → depth + steps < 549755813888) →
        TmExact κ 0 Γ h₀ k E pe →
        E.looseBVarsBounded depth = true)
    (fun fname args h r h' cs ev ih hfn k depth nl E pe hargs ext hbnd hE => by
      subst hfn hargs
      have hld_down : ∀ {v : SourceValue F},
          loadValue h pe = .ok v → loadValue h₀ pe = .ok v := by
        intro v ld
        have hptr : ∃ idx, idx < h₀.length ∧ pe = .ptr (.enum kexprEnum) idx := by
          cases hE.toTm with
          | bvarLocal h _ => exact ⟨_, (List.getElem?_eq_some_iff.mp h).1, rfl⟩
          | bvarFree h _ _ => exact ⟨_, (List.getElem?_eq_some_iff.mp h).1, rfl⟩
          | sort h _ => exact ⟨_, (List.getElem?_eq_some_iff.mp h).1, rfl⟩
          | const h _ _ => exact ⟨_, (List.getElem?_eq_some_iff.mp h).1, rfl⟩
          | app h _ _ => exact ⟨_, (List.getElem?_eq_some_iff.mp h).1, rfl⟩
          | lam h _ _ _ => exact ⟨_, (List.getElem?_eq_some_iff.mp h).1, rfl⟩
          | forallE h _ _ _ => exact ⟨_, (List.getElem?_eq_some_iff.mp h).1, rfl⟩
          | letE h _ _ _ => exact ⟨_, (List.getElem?_eq_some_iff.mp h).1, rfl⟩
          | litNat h _ => exact ⟨_, (List.getElem?_eq_some_iff.mp h).1, rfl⟩
          | litStr h _ => exact ⟨_, (List.getElem?_eq_some_iff.mp h).1, rfl⟩
          | proj h _ _ => exact ⟨_, (List.getElem?_eq_some_iff.mp h).1, rfl⟩
        obtain ⟨idx, hlt, rfl⟩ := hptr
        have hget0 : h₀[idx]? = some (h₀[idx]'hlt) := List.getElem?_eq_getElem hlt
        have hget := ext.getElem?_eq hget0
        simp only [loadValue, hget] at ld
        simp only [loadValue, hget0]
        exact ld
      have hsub_desc : ∀ {tag : String} {xs : List (SourceValue F)} {child : SourceValue F} {steps : Nat},
          loadValue h₀ pe = .ok (.construct kexprEnum tag xs) →
          child ∈ xs →
          RomBound.HeapDescent h₀ (.enum kexprEnum) child steps →
          RomBound.HeapDescent h₀ (.enum kexprEnum) pe (steps + 1) := by
        intro tag xs child steps ld hmem hd
        cases pe with
        | ptr ty idx =>
          simp only [loadValue] at ld
          cases hcell : h₀[idx]? with
          | none => rw [hcell] at ld; cases ld
          | some cv =>
            rw [hcell] at ld
            have hcv : cv = .construct kexprEnum tag xs := by
              by_cases hne : Value.type cv ≠ ty
              · simp [hne, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ld
              · simp [hne, bind, Except.bind, pure, Except.pure] at ld; exact ld
            subst hcv
            have hty : ty = .enum kexprEnum := by
              cases hE.toTm <;> rfl
            subst hty
            exact .down hcell (by simp [Value.type]) (by simp [RomBound.cellArgs, hmem]) hd
        | field _ | tuple _ | construct _ _ _ => simp [loadValue] at ld
      rcases Obs.«KernelCheck::validate_expr_well_scoped».obs ev with
        ⟨x_i, v_lt, m_lt, cs_lt, ld12, ev_lt, hv1, _, _, _⟩ |
        ⟨_, _, ld12, _, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _, _, _⟩ |
        ⟨x_f, x_a, _, _, _, _, ld12, ev_f, ev_a, hc⟩ |
        ⟨x_t, x_b, _, _, _, _, _, _, _, _, v_d1, ld12, ev_l, ev_t, op_d1, ev_b, hc⟩ |
        ⟨x_t, x_b, _, _, _, _, _, _, _, _, v_d1, ld12, ev_l, ev_t, op_d1, ev_b, hc⟩ |
        ⟨x_t, x_v, x_b, _, _, _, _, _, _, _, v_d1, ld12, ev_t, ev_v, op_d1, ev_b, hc⟩ |
        ⟨_, ld12, _, _, _⟩ |
        ⟨_, _, x_e1, _, ld12, ev_e1, hc⟩
      · have ld0 := hld_down ld12
        obtain ⟨i_f, rfl, _, ⟨hi_lt, rfl⟩ | ⟨_, hd, _⟩⟩ := hE.bvar_of_load ld0
        · subst hv1
          obtain ⟨a, b, ha, hb, ha32, hb32, hres, _⟩ := Lib.less_than_fields_spec ev_lt
          injection ha with ha; injection hb with hb; subst ha hb
          have hlt : i_f.val < ((depth : F)).val := by
            by_cases h : i_f.val < ((depth : F)).val
            · exact h
            · simp [h] at hres; exact (h hres).elim
          have hd_lt : depth < 549755813888 := by
            have := hbnd 0 (tm_ptr_descent_zero_mro hE.toTm); omega
          have hb_val : ((depth : F)).val = depth := fval_natCast (by omega)
          rw [hb_val] at hlt
          simp [Expr.looseBVarsBounded, hlt]
        · omega
      · obtain ⟨_, rfl, _⟩ := hE.sort_of_load (hld_down ld12); rfl
      · obtain ⟨_, _, rfl, _, _⟩ := hE.const_of_load (hld_down ld12); rfl
      · have ld0 := hld_down ld12
        obtain ⟨Ef, Ea, rfl, hf, ha⟩ := hE.app_of_load ld0
        subst hc
        have hbf : ∀ steps, RomBound.HeapDescent h₀ (.enum kexprEnum) x_f steps →
            depth + steps < 549755813888 := fun s hd => by
          have := hbnd (s + 1) (hsub_desc ld0 (by simp) hd); omega
        have hba : ∀ steps, RomBound.HeapDescent h₀ (.enum kexprEnum) x_a steps →
            depth + steps < 549755813888 := fun s hd => by
          have := hbnd (s + 1) (hsub_desc ld0 (by simp) hd); omega
        simp [Expr.looseBVarsBounded,
          ih _ _ _ _ _ _ (by simp [List.length_append, List.length_cons]) ev_f rfl k depth nl Ef x_f rfl ext hbf hf,
          ih _ _ _ _ _ _ (by simp [List.length_append, List.length_cons]; omega) ev_a rfl k depth nl Ea x_a rfl
            (ext.trans ev_f.heap_extends) hba ha]
      · have ld0 := hld_down ld12
        obtain ⟨T, B, _, rfl, ht, hb, _⟩ := hE.lam_of_load ld0
        subst hc
        obtain rfl := binop_add_one_nat op_d1
        have hbt : ∀ steps, RomBound.HeapDescent h₀ (.enum kexprEnum) x_t steps →
            depth + steps < 549755813888 := fun s hd => by
          have := hbnd (s + 1) (hsub_desc ld0 (by simp) hd); omega
        have hbb : ∀ steps, RomBound.HeapDescent h₀ (.enum kexprEnum) x_b steps →
            (depth + 1) + steps < 549755813888 := fun s hd => by
          have := hbnd (s + 1) (hsub_desc ld0 (by simp) hd); omega
        simp [Expr.looseBVarsBounded,
          ih _ _ _ _ _ _ (by simp [List.length_append]; omega) ev_t rfl k depth nl T x_t rfl
            (ext.trans ev_l.heap_extends) hbt ht,
          ih _ _ _ _ _ _ (by simp [List.length_append]; omega) ev_b rfl (k + 1) (depth + 1) nl B x_b rfl
            (ext.trans (ev_l.heap_extends.trans ev_t.heap_extends)) hbb hb]
      · have ld0 := hld_down ld12
        obtain ⟨T, B, _, rfl, ht, hb, _⟩ := hE.forallE_of_load ld0
        subst hc
        obtain rfl := binop_add_one_nat op_d1
        have hbt : ∀ steps, RomBound.HeapDescent h₀ (.enum kexprEnum) x_t steps →
            depth + steps < 549755813888 := fun s hd => by
          have := hbnd (s + 1) (hsub_desc ld0 (by simp) hd); omega
        have hbb : ∀ steps, RomBound.HeapDescent h₀ (.enum kexprEnum) x_b steps →
            (depth + 1) + steps < 549755813888 := fun s hd => by
          have := hbnd (s + 1) (hsub_desc ld0 (by simp) hd); omega
        simp [Expr.looseBVarsBounded,
          ih _ _ _ _ _ _ (by simp [List.length_append]; omega) ev_t rfl k depth nl T x_t rfl
            (ext.trans ev_l.heap_extends) hbt ht,
          ih _ _ _ _ _ _ (by simp [List.length_append]; omega) ev_b rfl (k + 1) (depth + 1) nl B x_b rfl
            (ext.trans (ev_l.heap_extends.trans ev_t.heap_extends)) hbb hb]
      · have ld0 := hld_down ld12
        obtain ⟨T, V, B, rfl, _, hv, hb⟩ := hE.letE_of_load ld0
        subst hc
        obtain rfl := binop_add_one_nat op_d1
        have hbv : ∀ steps, RomBound.HeapDescent h₀ (.enum kexprEnum) x_v steps →
            depth + steps < 549755813888 := fun s hd => by
          have := hbnd (s + 1) (hsub_desc ld0 (by simp) hd); omega
        have hbb : ∀ steps, RomBound.HeapDescent h₀ (.enum kexprEnum) x_b steps →
            (depth + 1) + steps < 549755813888 := fun s hd => by
          have := hbnd (s + 1) (hsub_desc ld0 (by simp) hd); omega
        have hv_lbd := ih _ _ _ _ _ _ (by simp [List.length_append]; omega) ev_v rfl k depth nl V x_v rfl
          (ext.trans ev_t.heap_extends) hbv hv
        have hb_lbd := ih _ _ _ _ _ _ (by simp [List.length_append]; omega) ev_b rfl (k + 1) (depth + 1) nl B x_b rfl
          (ext.trans (ev_t.heap_extends.trans ev_v.heap_extends)) hbb hb
        have hlift : ∀ {e : KExpr} (s c d0 : Nat),
            e.looseBVarsBounded d0 = true →
            (e.liftLooseBVars s c).looseBVarsBounded (d0 + s) = true := by
          intro e
          induction e with
          | bvar m =>
            intro s c d0 hm
            simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hm
            simp only [Expr.liftLooseBVars]; split <;>
              (simp only [Expr.looseBVarsBounded, decide_eq_true_eq]; omega)
          | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _ _ _; rfl
          | app _ _ i1 i2 =>
            intro s c d0 h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
            simp [Expr.liftLooseBVars, Expr.looseBVarsBounded, i1 s c d0 h.1, i2 s c d0 h.2]
          | lam _ _ _ i1 i2 =>
            intro s c d0 h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
            have h2 := i2 s (c + 1) (d0 + 1) h.2
            simp only [Expr.liftLooseBVars, Expr.looseBVarsBounded, Bool.and_eq_true]
            exact ⟨i1 s c d0 h.1, by rwa [show d0 + 1 + s = d0 + s + 1 by omega] at h2⟩
          | forallE _ _ _ i1 i2 =>
            intro s c d0 h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
            have h2 := i2 s (c + 1) (d0 + 1) h.2
            simp only [Expr.liftLooseBVars, Expr.looseBVarsBounded, Bool.and_eq_true]
            exact ⟨i1 s c d0 h.1, by rwa [show d0 + 1 + s = d0 + s + 1 by omega] at h2⟩
          | letE _ _ _ _ i1 i2 i3 =>
            intro s c d0 h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
            have h3 := i3 s (c + 1) (d0 + 1) h.2
            simp only [Expr.liftLooseBVars, Expr.looseBVarsBounded, Bool.and_eq_true]
            exact ⟨⟨i1 s c d0 h.1.1, i2 s c d0 h.1.2⟩, by rwa [show d0 + 1 + s = d0 + s + 1 by omega] at h3⟩
          | proj _ _ _ i1 => intro s c d0 h; exact i1 s c d0 h
        have hinst : ∀ {b : KExpr} (j : Nat),
            b.looseBVarsBounded (depth + 1 + j) = true →
            (b.instantiate1Lift V j).looseBVarsBounded (depth + j) = true := by
          intro b
          induction b with
          | bvar i =>
            intro j hb_b
            simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb_b
            simp only [Expr.instantiate1Lift]
            split
            · exact hlift j 0 depth hv_lbd
            · split <;> (simp only [Expr.looseBVarsBounded, decide_eq_true_eq]; omega)
          | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _; rfl
          | app _ _ i1 i2 =>
            intro j hb_b; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb_b
            simp [Expr.instantiate1Lift, Expr.looseBVarsBounded, i1 j hb_b.1, i2 j hb_b.2]
          | lam _ _ _ i1 i2 =>
            intro j hb_b; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb_b
            have h2 := i2 (j + 1) (by rw [show depth + 1 + (j + 1) = depth + 1 + j + 1 by omega]; exact hb_b.2)
            simp only [Expr.instantiate1Lift, Expr.looseBVarsBounded, Bool.and_eq_true]
            exact ⟨i1 j hb_b.1, by rwa [show depth + (j + 1) = depth + j + 1 by omega] at h2⟩
          | forallE _ _ _ i1 i2 =>
            intro j hb_b; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb_b
            have h2 := i2 (j + 1) (by rw [show depth + 1 + (j + 1) = depth + 1 + j + 1 by omega]; exact hb_b.2)
            simp only [Expr.instantiate1Lift, Expr.looseBVarsBounded, Bool.and_eq_true]
            exact ⟨i1 j hb_b.1, by rwa [show depth + (j + 1) = depth + j + 1 by omega] at h2⟩
          | letE _ _ _ _ i1 i2 i3 =>
            intro j hb_b; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb_b
            have h3 := i3 (j + 1) (by rw [show depth + 1 + (j + 1) = depth + 1 + j + 1 by omega]; exact hb_b.2)
            simp only [Expr.instantiate1Lift, Expr.looseBVarsBounded, Bool.and_eq_true]
            exact ⟨⟨i1 j hb_b.1.1, i2 j hb_b.1.2⟩, by rwa [show depth + (j + 1) = depth + j + 1 by omega] at h3⟩
          | proj _ _ _ i1 => intro j hb_b; exact i1 j hb_b
        simpa using hinst 0 (by simpa using hb_lbd)
      · rcases hE.lit_of_load (hld_down ld12) with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _, _⟩ <;> rfl
      · have ld0 := hld_down ld12
        obtain ⟨_, _, E1, _, rfl, _, he1⟩ := hE.proj_of_load ld0
        subst hc
        have hb1 : ∀ steps, RomBound.HeapDescent h₀ (.enum kexprEnum) x_e1 steps →
            depth + steps < 549755813888 := fun s hd => by
          have := hbnd (s + 1) (hsub_desc ld0 (by simp) hd); omega
        exact ih _ _ _ _ _ _ (by simp [List.length_append, List.length_cons]) ev_e1 rfl k depth nl E1 x_e1 rfl ext hb1 he1)

/-- **`KernelCheck::check_rec_rules_wellscoped`** on a `RecRulesRep` list certifies that every
rule's RHS is closed (`hasFvar = false`, `looseBVarsBounded 0 = true`), `letFree = true`, and
mentions only level parameters in `List.range nl`. -/
theorem check_rec_rules_wellscoped_spec {calls : List (Call F)} {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    {S : _root_.Address → Prop} {rb : _root_.Address} {crb : Ixon.Constant}
    {rs : Array Ixon.MutConst} {nl : Nat} {base : F} {xod : SourceValue F}
    (hbd : Bounded calls) (hnl : nl < 4294967296) :
    ∀ {rus : List Ixon.RecursorRule} {pos : Nat} {xrls r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
      (∀ cl ∈ cs, cl ∈ calls) →
      RecRulesRep t E₀ S rb crb rs nl base h pos rus xrls →
      ObsFn W "KernelCheck::check_rec_rules_wellscoped" [xrls, xod, .field (nl : F)] h r h' cs →
      Heap.Extends h h' ∧ ∀ (i : Nat) (ru : Ixon.RecursorRule), rus[i]? = some ru →
        ∃ rhs,
          loadedAt t (fun x => E₀.blobs.get? x) crb (blockSelf t rb rs) nl
            (base + 1 + ((pos + i : Nat) : F)) ru.rhs = some rhs ∧
          rhs.hasFvar = false ∧
          rhs.looseBVarsBounded 0 = true ∧
          rhs.allLevelParamsDefined (List.range nl) = true ∧
          letFree rhs = true := by
  intro rus
  induction rus with
  | nil =>
    intro pos xrls r h h' cs _ _ ev
    cases Obs.«KernelCheck::check_rec_rules_wellscoped».obs ev with
    | Nil _ _ hh _ => exact ⟨hh ▸ Heap.Extends.refl h, fun _ _ hi => by cases hi⟩
    | Cons _ _ _ _ _ _ _ _ ld _ _ _ =>
      cases ‹RecRulesRep _ _ _ _ _ _ _ _ _ _ [] _› with
      | nil cell => exact absurd (Core.load_cell cell ld).1 (by decide)
  | cons ru rest ih =>
    intro pos xrls r h h' cs hsub hrrep ev
    cases Obs.«KernelCheck::check_rec_rules_wellscoped».obs ev with
    | Nil ld _ _ _ =>
      cases hrrep with
      | cons cell _ _ => exact absurd (Core.load_cell cell ld).1 (by decide)
    | Cons x_rest w58 x_nf x_rhs v74 m75 cs85 cs114 ld ev_ws ev_rest hc =>
      cases hrrep with
      | cons cell hhead htail =>
        obtain ⟨_, hxs⟩ := Core.load_cell cell ld
        injection hxs with hv_eq hxs; injection hxs with hrest_eq _
        subst hrest_eq
        obtain ⟨rhs, rhsPtr, hv_mk, _, hloaded, hrhs_tm, -⟩ := hhead
        rw [hv_mk] at hv_eq
        injection hv_eq with _ _ hmk_args
        injection hmk_args with _ hmk_args
        injection hmk_args with _ hmk_args
        injection hmk_args with hrhs_eq _
        subst hrhs_eq
        obtain ⟨kr, htm_ex⟩ := hrhs_tm
        have hlpd : rhs.allLevelParamsDefined (List.range nl) = true :=
          validate_expr_well_scoped_spec hnl htm_ex ev_ws
        have hcl_ws : (⟨"KernelCheck::validate_expr_well_scoped",
            [rhsPtr, .field ((0 : Nat) : F), .field (nl : F)], h⟩ : Call F) ∈ calls := by
          simpa using hsub _ (mem_of_eq hc (by mro_call_mem))
        have hlbd : rhs.looseBVarsBounded 0 = true :=
          validate_expr_well_scoped_bvars_aux _ _ _ _ _ _ ev_ws rfl kr 0 nl rhs rhsPtr
            (by simp) (Heap.Extends.refl h)
            (fun steps hd => by
              have := RomBound.bounded_descent_lt hbd hcl_ws List.mem_cons_self hd; omega)
            htm_ex
        have hsub_rest : ∀ cl ∈ cs114, cl ∈ calls :=
          fun cl hcl => hsub cl (mem_of_eq hc (by mro_call_mem))
        obtain ⟨ext_rest, hrest_out⟩ := ih hsub_rest (htail.mono ev_ws.heap_extends) ev_rest
        refine ⟨ev_ws.heap_extends.trans ext_rest, fun i ru' hi => ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          refine ⟨rhs, by simpa using hloaded, ?_, hlbd, hlpd, TmExact.letFree htm_ex⟩
          have hfv := tm_fvarIdxLt htm_ex.toTm
          clear hlpd hlbd hrest_out ev_ws ev_rest hloaded htm_ex
          induction rhs with
          | fvar _ _ => simp [fvarIdxLt] at hfv
          | bvar _ | sort _ | const _ _ | lit _ => rfl
          | app _ _ ih1 ih2 =>
            simp only [fvarIdxLt, Bool.and_eq_true] at hfv
            simp [Expr.hasFvar, ih1 hfv.1, ih2 hfv.2]
          | lam _ _ _ ih1 ih2 =>
            simp only [fvarIdxLt, Bool.and_eq_true] at hfv
            simp [Expr.hasFvar, ih1 hfv.1, ih2 hfv.2]
          | forallE _ _ _ ih1 ih2 =>
            simp only [fvarIdxLt, Bool.and_eq_true] at hfv
            simp [Expr.hasFvar, ih1 hfv.1, ih2 hfv.2]
          | letE _ _ _ _ ih1 ih2 ih3 =>
            simp only [fvarIdxLt, Bool.and_eq_true] at hfv
            simp [Expr.hasFvar, ih1 hfv.1.1, ih2 hfv.1.2, ih3 hfv.2]
          | proj _ _ _ ih1 => exact ih1 hfv
        | succ i =>
          simp only [List.getElem?_cons_succ] at hi
          obtain ⟨rhs', hld', hfv', hlbd', hlp', hlf'⟩ := hrest_out i ru' hi
          rw [show pos + 1 + i = pos + (i + 1) by omega] at hld'
          exact ⟨rhs', hld', hfv', hlbd', hlp', hlf'⟩

/-- **`KernelCheck::assert_safety`** at `self_unsafe = 0` observes `safe_refs_only = 1`. -/
theorem assert_safety_zero_obs {x_e r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelCheck::assert_safety" [.field 0, x_e] h r h' cs) :
    ∃ cs_s, (∀ cl ∈ cs_s, cl ∈ cs) ∧
      ObsFn W "KernelCheck::safe_refs_only" [x_e] h (.field 1) h' cs_s := by
  cases Obs.«KernelCheck::assert_safety».obs ev with
  | n1 h01 _ _ _ => exact absurd (Value.field.inj h01) zero_ne_one
  | other v35 m38 cs46 _ evs hv1 _ hh hc =>
    subst hv1 hh
    exact ⟨cs46, fun cl hcl => mem_of_eq hc (by mro_call_mem), evs⟩

private theorem mutShape_heapMono₂_mro {h h' : Heap F} (_ : Heap.Extends h h')
    {m : Ixon.MutConst} {v : SourceValue F}
    (hm : Core.Specs.Callees.MutShape h m v) :
    Core.Specs.Callees.MutShape h' m v := hm

/-- Every member projection serialized by `Ingress::build_recur_addrs` is hashed in its call trace. -/
private theorem build_recur_addrs_walk_hashed {ms : List Ixon.MutConst} {b : Bytes.Address} :
    ∀ {cur : List Ixon.MutConst} {k : Nat} {x_all x_blk x_cur r : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)},
      k + cur.length ≤ 72057594037927936 →
      Core.Specs.Callees.MembersRep h ms x_all →
      Bytes.RepAddressRef addrTy h b x_blk →
      Core.Specs.Callees.MembersRep h cur x_cur →
      (∀ j m, cur[j]? = some m → ms[k + j]? = some m) →
      ObsFn W "Ingress::build_recur_addrs_walk" [x_all, x_blk, x_cur, .field (k : F)] h r h' cs →
      ∀ j m, cur[j]? = some m →
        k + j < 72057594037927936 ∧
        Hashed cs (Ixon.serConstant (memberProjection (ixAddr b) (k + j) m))
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _ => fun _ _ h => by cases h
  | m :: rest, k, x_all, x_blk, x_cur, r, h, h', cs, hk, hms, hb, hcur, hsuf, ev => by
    rcases Obs.«Ingress::build_recur_addrs_walk».obs ev with
      ⟨ld12, _, _, _⟩ |
      ⟨_, x_rest, _, _, m58, cs66, m94, cs102, v108, ld12, _, _, ev68, op143, ev104, allCalls⟩
    · cases Lib.rep_nil_of_load hcur ld12
    · obtain ⟨m', rest', he, _, hrest⟩ := Lib.rep_cons_of_load hcur ld12
      injection he with hm_eq hrest_eq; subst m' rest'
      obtain ⟨ext1, hk_lt, _, mc, _, hget_mc, _, _, hhash_mc⟩ :=
        Ingress.projection_addr_hashed_spec hms hb ev68
      have hk_val : ((k : F)).val = k :=
        fval_natCast (by simp at hk; omega)
      rw [hk_val] at hk_lt hget_mc hhash_mc
      have hmc_eq : mc = m := by
        have h0 := hsuf 0 m rfl
        rw [Nat.add_zero, hget_mc] at h0
        exact Option.some.inj h0
      subst mc
      simp only [evalBinOp, Except.ok.injEq] at op143
      have hv108 : v108 = .field (((k + 1 : Nat) : F)) := by
        rw [← op143]; push_cast; rfl
      rw [hv108] at ev104
      have htl := build_recur_addrs_walk_hashed (by simp at hk; omega)
        (hms.mono (fun _ _ _ _ _ hm => hm) ext1)
        (Bytes.repAddressRef_heapMono₂ addrTy ext1 hb)
        (hrest.mono (fun _ _ _ _ _ hm => hm) ext1)
        (fun j m' hj => by
          have hstep := hsuf (j + 1) m' hj
          have hadd : k + 1 + j = k + (j + 1) := by omega
          rwa [hadd])
        ev104
      intro j m' hj
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        refine ⟨by omega, ?_⟩
        rw [Nat.add_zero]
        have hsub66 : ∀ cl ∈ cs66, cl ∈ cs := fun cl hcl => mem_of_eq allCalls (by mro_call_mem)
        have hrun := Core.hashed_mono hsub66 hhash_mc
        cases m <;> exact hrun
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hj
        obtain ⟨hj_lt, hhash_j⟩ := htl j' m' hj
        have hadd : k + 1 + j' = k + (j' + 1) := by omega
        rw [hadd] at hj_lt hhash_j
        refine ⟨hj_lt, Core.hashed_mono (fun cl hcl => mem_of_eq allCalls (by mro_call_mem)) hhash_j⟩

private theorem build_recur_addrs_hashed_spec {ms : List Ixon.MutConst} {b : Bytes.Address}
    {x_members x_blk r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hlen : ms.length ≤ 72057594037927936)
    (hms : Core.Specs.Callees.MembersRep h ms x_members)
    (hb : Bytes.RepAddressRef addrTy h b x_blk)
    (ev : ObsFn W "Ingress::build_recur_addrs" [x_members, x_blk] h r h' cs) :
    ∀ i m, ms[i]? = some m →
      i < 72057594037927936 ∧
      Hashed cs (Ixon.serConstant (memberProjection (ixAddr b) i m)) := by
  obtain ⟨cs4, ev6, allCalls⟩ := Obs.«Ingress::build_recur_addrs».obs ev
  have ev6' : ObsFn W "Ingress::build_recur_addrs_walk"
      [x_members, x_blk, x_members, .field ((0 : Nat) : F)] h r h' cs4 := by
    simpa using ev6
  intro i m hi
  obtain ⟨hlt, hh⟩ := build_recur_addrs_walk_hashed (by omega) hms hb hms
    (fun j m' hj => by simpa using hj) ev6' i m hi
  simp only [Nat.zero_add] at hlt hh
  exact ⟨hlt, Core.hashed_mono (fun cl hcl => mem_of_eq allCalls (by mro_call_mem)) hh⟩

private theorem tag0Bytes_size_le9_mro (v : UInt64) :
    (Ixon.Verify.Codec.tag0Bytes v).size ≤ 9 := by
  unfold Ixon.Verify.Codec.tag0Bytes
  rw [Ixon.Verify.Codec.tagNBytes_size]
  unfold Ixon.tagNByteWidth
  repeat' split
  all_goals omega

private theorem serConstant_iprj_size_lt_mro (i : UInt64) (b : Bytes.Address) :
    (Ixon.serConstant ⟨.iPrj ⟨i, ixAddr b⟩, #[], #[], #[], #[]⟩).size < 4294967296 := by
  have hb : IxVM.V05.Ixon.AddressWireWF (ixAddr b) := by
    show (ixAddr b).hash.size = 32
    exact b.size_toArray
  have hcwf : IxVM.V05.Ixon.NonrecursiveConstantWireWF
      ⟨.iPrj ⟨i, ixAddr b⟩, #[], #[], #[], #[]⟩ :=
    { info := .iPrj hb
      sharingCount := by show (#[] : Array Ixon.Expr).size < UInt64.size; decide
      sharingEntries := by simp
      refsCount := by show (#[] : Array _root_.Address).size < UInt64.size; decide
      refsEntries := by simp
      univsCount := by show (#[] : Array Ixon.Univ).size < UInt64.size; decide
      univsEntries := by simp
      binders := by simp [Ixon.bindersWireWF] }
  have hser : Ixon.serConstant ⟨.iPrj ⟨i, ixAddr b⟩, #[], #[], #[], #[]⟩ =
      Ixon.Verify.Codec.NonrecursiveConstant.nonrecursiveConstantBytes
        ⟨.iPrj ⟨i, ixAddr b⟩, #[], #[], #[], #[]⟩ := by
    unfold Ixon.serConstant
    exact (IxVM.V05.Ixon.putConstant_writes_nonrecursive _ hcwf).runPut
  have hbytes : Ixon.Verify.Codec.NonrecursiveConstant.nonrecursiveConstantBytes
        ⟨.iPrj ⟨i, ixAddr b⟩, #[], #[], #[], #[]⟩ =
      Ixon.Verify.Codec.tag4Bytes Ixon.Constant.FLAG Ixon.ConstantInfo.CONST_IPRJ ++
        (Ixon.Verify.Codec.tag0Bytes i ++ (ixAddr b).hash) ++
        Ixon.Verify.Codec.tag0Bytes 0 ++ ByteArray.empty ++
        Ixon.Verify.Codec.tag0Bytes 0 ++ ByteArray.empty ++
        Ixon.Verify.Codec.tag0Bytes 0 ++ ByteArray.empty ++
        Ixon.Verify.Codec.ConstantTables.bindersBytes #[] := rfl
  rw [hser, hbytes]
  have h1 := tag0Bytes_size_le9_mro i
  have ht4 : (Ixon.Verify.Codec.tag4Bytes Ixon.Constant.FLAG Ixon.ConstantInfo.CONST_IPRJ).size = 1 := by
    decide
  have ht0 : (Ixon.Verify.Codec.tag0Bytes 0).size = 1 := by decide
  have hbd0 : (Ixon.Verify.Codec.ConstantTables.bindersBytes #[]).size = 1 := by decide
  have hh : (ixAddr b).hash.size = 32 := hb
  simp only [ByteArray.size_append, ByteArray.size_empty]
  omega

/-- Minimal inductive-block record data consumed inside `ModeledRecsObs` (the record, its `.muts`
members, that all members are `.indc`, and that their member projections are stored in `E₀`). -/
private structure FamBlockBase (E₀ : Ixon.Env) (B : _root_.Address) (cb : Ixon.Constant)
    (ms : Array Ixon.MutConst) : Prop where
  record : recordOf E₀ B = some cb
  muts : cb.info = .muts ms
  indcs : ∀ m ∈ ms.toList, ∃ ind, m = .indc ind
  members : ∀ i m, ms[i]? = some m →
    recordOf E₀ (IxVM.V05.memberAddr B i m) = some (memberProjection B i m)

/-- **`KernelModeled::check_modeled_block_info`** extracts the block's inductive record, member
addresses `as_t`, shared parameter count `np`, level count `bnl`, and elimination offset
`off ≤ 1`. -/
theorem check_modeled_block_info_obs {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} {lim : Option Nat}
    {bB : Bytes.Address} {xrc xb x_ta x_np x_bnl x_uo : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hwf : t.wf = true)
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hbd : Bounded calls)
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (hrc : Claim.RCLimRep t bAddr lim h xrc)
    (hbB : Bytes.RepAddressRef addrTy h bB xb)
    (ev : ObsFn W "KernelModeled::check_modeled_block_info" [xrc, xb] h
      (.tuple [x_ta, x_np, x_bnl, x_uo]) h' cs) :
    ∃ (cb : Ixon.Constant) (msB : Array Ixon.MutConst) (ind₀ : Ixon.Inductive)
      (as_t : List Bytes.Address) (np bnl off : Nat),
      recordOf E₀ (ixAddr bB) = some cb ∧
      cb.info = .muts msB ∧
      msB[0]? = some (.indc ind₀) ∧
      (∀ m ∈ msB.toList, ∃ ind, m = .indc ind) ∧
      (∀ i m, msB[i]? = some m →
        recordOf E₀ (IxVM.V05.memberAddr (ixAddr bB) i m) = some (memberProjection (ixAddr bB) i m)) ∧
      as_t.length = msB.size ∧
      (∀ i a, as_t[i]? = some a →
        ∃ ind, msB[i]? = some (.indc ind) ∧ ixAddr a = IxVM.V05.memberAddr (ixAddr bB) i (.indc ind)) ∧
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h' as_t x_ta ∧
      np = ind₀.params.toNat ∧ np < 72057594037927936 ∧ x_np = .field (np : F) ∧
      bnl = ind₀.lvls.toNat ∧ bnl < 4294967296 ∧ x_bnl = .field (bnl : F) ∧
      off ≤ 1 ∧ x_uo = .field (off : F) := by
  match Obs.«KernelModeled::check_modeled_block_info».obs ev with
  | .run (m_vcemfqfp := m_rc) (cs_dmmrylgp := cs_rc)
      (m_afqjvoue := m_ld) (cs_zfwouujj := cs_ld)
      (x_members := x_members) (v_razqqveu := v_nt) (m_rcjyjksk := m_nt) (cs_xvtaqrzk := cs_nt)
      (v_gywskakg := v_ic) (m_ejrkqvie := m_ic) (cs_wpgrgauw := cs_ic)
      (v_zukmueku := v_sf) (m_gclqxlrn := m_sf) (cs_zvedlqfd := cs_sf)
      (v_bldrrwkf := v_np) (m_aavhifcd := m_np) (cs_ucavvicr := cs_np)
      (v_dltcraum := v_ta) (m_inabqoih := m_ta) (cs_aidmtodn := cs_ta)
      (m_qvdvjtit := m_nr) (cs_fintoksh := cs_nr)
      (x_t0 := x_t0) (m_oboepkcl := m_ci) (p_nebavmrz := p_ci) (cs_ypcwahso := cs_ci)
      (x_nl0 := x_nl0) (x_ty0 := x_ty0) (x_np0 := x_np0) (x_ni0 := x_ni0)
      (v_ywhophab := v_lvl0) (m_hnyutsky := m_lvl0) (cs_kerhcwsv := cs_lvl0)
      (v_oorkzlnd := v_uo) (m_rqgnrbeu := m_uo) (cs_ytkfojhg := cs_uo)
      (m_lunvbxkl := m_pt) (m_wgzuehmw := m_pa) (m_ywzggzta := m_bo) (m_otgvuzrb := m_nw)
      (m_tumhqaoe := m_pc) (m_ltjrupnm := m_au)
      (ev_wsivmatu := ev_rc) (ev_umbxnhbp := ev_ld) (ev_vlwrvtjz := ev_len)
      (ev_gywpkved := ev_ic) (heq_kmjssnhi := heq_ic) (ev_szjpobev := ev_sf)
      (ev_jjftcwbx := ev_np) (ev_xzrpvmzs := ev_bra) (ev_srfmazjk := ev_nr)
      (ld_nvygzhvf := ld_ta) (ev_xpezvxad := ev_ci) (ld_ytbtqrco := ld_ci)
      (hm_lptwtarh := hm_op) (ev_qspufrzu := ev_gsl) (ev_fjmokgyz := ev_lnz)
      (hm_ypbaqcdh := hm_ms) (ev_aivzbkoe := ev_pt) (ev_lufpnzjf := ev_pa)
      (ev_cqkjandv := ev_bo) (ev_zlwskexd := ev_nw)
      (ev_rshtqdit := ev_plr) (hm_sjucvmap := hm_r1) (hm_ydwwdutu := hm_r2)
      (ev_seqshmbs := ev_brh) (ev_exvlyasx := ev_tlen)
      (ev_bwecdrbs := ev_pc)
      (ev_tnyoqnyd := ev_au) (he_xnwfxhtv := hr) (he_aosuzxec := hh')
      (hc_sgljalbe := hc) .. =>
    subst hh'
    injection hr with hlist
    injection hlist with hta hlist
    injection hlist with hnp hlist
    injection hlist with hbnl hlist
    injection hlist with huo _
    subst hta hnp hbnl huo
    have hsub_ld : ∀ cl ∈ cs_ld, cl ∈ calls := fun cl hcl => hsub cl (mem_of_eq hc (by mro_call_mem))
    obtain ⟨cb, msB, hbl, hrep⟩ := Claim.load_block_head
      (Bytes.repAddressRef_heapMono₂ addrTy ev_rc.heap_extends hbB) ev_ld
    obtain ⟨hcbE, hmuts⟩ := (hbl.mono hsub_ld).stored hH
    have evlen' : ObsFn W (Instance.mk "Lists::length" [.named "Ixon::MutConst" []]).symbol
        [x_members] m_ld v_nt m_nt cs_nt := by
      rw [Obs.Names.«Lists::length<Ixon::MutConst>».symbol]; exact ev_len
    have hrep' : RepList (Instance.mk "Lists::Node" [.named "Ixon::MutConst" []]).symbol
        Ingress.RepMutConst m_ld msB.toList x_members := by
      rw [Obs.Names.«Lists::Node<Ixon::MutConst>».symbol]; exact hrep
    obtain ⟨hnt_v, hm_nt⟩ := Lib.Lists.length_spec evlen' hrep'
    subst m_nt
    have hmem_rep : Core.Specs.Callees.MembersRep m_ld msB.toList x_members :=
      Route.membersRep_of_repMutConstList hrep
    obtain ⟨hic_v, hm_ic⟩ := Core.ModeledAux.muts_indc_count_spec hmem_rep ev_ic
    subst m_ic
    have hmsB_lt : msB.toList.length < 2 ^ 39 := by
      have hmem_len : (⟨Obs.Names.«Lists::length<Ixon::MutConst>», [x_members], m_ld⟩ : Call F) ∈ calls :=
        hsub _ (mem_of_eq hc (by mro_call_mem))
      exact RomBound.bounded_length_lt hbd hmem_len List.mem_cons_self hrep
    have hfilt_len : (msB.toList.filter Core.Specs.Callees.isIndc).length = msB.toList.length := by
      have he : ((msB.toList.filter Core.Specs.Callees.isIndc).length : F) = (msB.toList.length : F) :=
        Value.field.inj (hic_v.symm.trans (heq_ic.trans hnt_v))
      have hle := List.length_filter_le Core.Specs.Callees.isIndc msB.toList
      exact Core.ModeledAux.natCast_inj_lt (by omega) (by omega) he
    have hall_indc : ∀ m ∈ msB.toList, ∃ ind, m = .indc ind := by
      intro m hm
      have hfl := List.filter_eq_self.mpr
        ((List.length_filter_eq_length_iff (p := Core.Specs.Callees.isIndc) (l := msB.toList)).mp hfilt_len)
      have hm' : Core.Specs.Callees.isIndc m = true := (List.mem_filter.mp (hfl ▸ hm)).2
      cases m with
      | indc ind => exact ⟨ind, rfl⟩
      | defn _ | recr _ => simp [Core.Specs.Callees.isIndc, Core.isIndc] at hm'
    obtain ⟨ind₀, rest, hms_cons, hnp_lt, hnp_v⟩ := block_nparams_obs
      (RepLinkedList.mono Ingress.repMutConst_heapMono₂ ev_sf.heap_extends hrep) ev_np
    have hms0 : msB[0]? = some (.indc ind₀) := by
      rw [← Array.getElem?_toList, hms_cons]; rfl
    have ext_ld_np : Heap.Extends m_ld m_np := ev_sf.heap_extends.trans ev_np.heap_extends
    have hmem_np : Core.Specs.Callees.MembersRep m_np msB.toList x_members :=
      Route.membersRep_of_repMutConstList (RepLinkedList.mono Ingress.repMutConst_heapMono₂ ext_ld_np hrep)
    have hbB_np : Bytes.RepAddressRef addrTy m_np bB xb :=
      Bytes.repAddressRef_heapMono₂ addrTy (ev_rc.heap_extends.trans (ev_ld.heap_extends.trans ext_ld_np)) hbB
    obtain ⟨ext_bra, as_t, has_t, hmap⟩ := Ingress.build_recur_addrs_spec hmem_np hbB_np ev_bra
    have hhash_t0_bra := (build_recur_addrs_hashed_spec (by omega) hmem_np hbB_np ev_bra 0 (.indc ind₀)
      (by rw [hms_cons]; rfl)).2
    have hlen_t : as_t.length = msB.size := by
      have := congrArg List.length hmap; simpa using this
    have has_t_mem : ∀ i a, as_t[i]? = some a →
        ∃ ind, msB[i]? = some (.indc ind) ∧ ixAddr a = IxVM.V05.memberAddr (ixAddr bB) i (.indc ind) := by
      intro i a hi
      have hi_lt : i < msB.size := by have := (List.getElem?_eq_some_iff.mp hi).1; omega
      have hget : msB[i]? = some (msB[i]'hi_lt) := Array.getElem?_eq_getElem hi_lt
      obtain ⟨ind, hind⟩ := hall_indc (msB[i]'hi_lt) (Array.mem_toList_iff.mpr (Array.getElem_mem hi_lt))
      rw [hind] at hget
      refine ⟨ind, hget, ?_⟩
      have hm_i := congrArg (fun l => l[i]?) hmap
      simp only [List.getElem?_map, hi, Option.map_some, List.getElem?_mapIdx] at hm_i
      have htl : msB.toList[i]? = some (.indc ind) := by rwa [Array.getElem?_toList]
      rw [htl] at hm_i
      simp only [Option.map_some, Option.some.injEq] at hm_i
      rw [hm_i]
      exact (LoadedReads.memberAddr_eq_projAddr (ixAddr bB) i (.indc ind)).symm
    -- Extract bnl = ind₀.lvls.toNat and < 2^32 from get_ci(t0)
    have has_t_nr := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
      ev_nr.heap_extends has_t
    obtain ⟨t0, trest, ht0_cons, rt0, -⟩ := Lib.rep_cons_of_load has_t_nr ld_ta
    have ht0_mem : ixAddr t0 = IxVM.V05.memberAddr (ixAddr bB) 0 (.indc ind₀) := by
      obtain ⟨ind', hind', ha0⟩ := has_t_mem 0 t0 (by rw [ht0_cons]; rfl)
      have heq := Option.some.inj (hind'.symm.trans hms0)
      cases heq
      exact ha0
    have hsub_ci : ∀ cl ∈ cs_ci, cl ∈ calls := fun cl hcl => hsub cl (mem_of_eq hc (by mro_call_mem))
    have hsub_ta : ∀ cl ∈ cs_ta, cl ∈ calls := fun cl hcl => hsub cl (mem_of_eq hc (by mro_call_mem))
    have hbd_ci : Bounded cs_ci := RomBound.bounded_mono hbd hsub_ci
    obtain ⟨-, bytes, E_ld, hhash, hblake, hload_ld, hL1⟩ :=
      Ingress.get_ci_loadedRecords_spec hbd_ci rt0 ev_ci
    obtain ⟨c_t0, hrec_t0⟩ := LoadedReads.recordAt_of_get_ci hH ⟨t0, rt0, rfl⟩ ev_ci hsub_ci
    have hdx_t0 := IxVM.V05.Ixon.deConstantExact_serConstant _ (Ingress.projConstant_wireWF_iPrj (0 : Nat).toUInt64 bB)
    have hhashed_t0 : Hashed calls (Ixon.serConstant (memberProjection (ixAddr bB) 0 (.indc ind₀))) :=
      Core.hashed_mono hsub_ta hhash_t0_bra
    have hrec_t0' : Ix.Cert.recordAt E₀ (IxVM.V05.memberAddr (ixAddr bB) 0 (.indc ind₀)) = some c_t0 := by
      rwa [← ht0_mem]
    have hc_t0_eq : memberProjection (ixAddr bB) 0 (.indc ind₀) = c_t0 :=
      hS.record_eq hrec_t0' hhashed_t0 rfl hdx_t0
    have hrecP' : Ix.Cert.recordAt E₀ (ixAddr t0) = some (memberProjection (ixAddr bB) 0 (.indc ind₀)) := by
      rw [hc_t0_eq]; exact hrec_t0
    have hrecB' : Ix.Cert.recordAt E₀ (ixAddr bB) = some cb :=
      (hS.recordOf_eq_recordAt _).symm.trans hcbE
    obtain ⟨-, -, v_ci, hld_ci', hraw_ci⟩ :=
      LoadedReads.loadedRecords_record hS hsub_ci hhash hblake hL1 hrecP'
    have hinfo_t0 : (memberProjection (ixAddr bB) 0 (.indc ind₀)).info = .iPrj ⟨(0 : Nat).toUInt64, ixAddr bB⟩ := rfl
    unfold Ingress.RawCIRep at hraw_ci
    rw [hinfo_t0] at hraw_ci
    obtain ⟨-, lcB, cb', ms', ind', blobs, hgetB, -, -, hexB, -, hcb', hms', -, raw_ind⟩ := hraw_ci
    obtain ⟨hhB, haB⟩ := hload_ld.1 _ lcB hgetB
    have hcb_eq : cb' = cb := hS.record_eq hrecB' (Core.hashed_mono hsub_ci hhB) haB hexB
    subst cb'
    have hms_eq : ms' = msB := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hmuts)
    subst ms'
    have hind_eq : ind' = ind₀ := by
      have h0 : msB.toList[0]? = some (.indc ind₀) := by rw [hms_cons]; rfl
      have h0' : (0 : Nat).toUInt64.toNat = 0 := by decide
      rw [h0'] at hms'
      exact Ixon.MutConst.indc.inj (Option.some.inj (hms'.symm.trans h0))
    subst ind'
    obtain ⟨hlvls_lt, -, -, -, -, _, _, _, -, -, hv_ci_eq, -⟩ := raw_ind
    have hv_eq := Except.ok.inj (hld_ci'.symm.trans ld_ci)
    rw [hv_ci_eq] at hv_eq
    injection hv_eq with _ _ hargs_ci
    injection hargs_ci with hnl0_eq _
    -- Heap monotonicity of `as_t` through the rest of `check_modeled_block_info`
    have ext_op : Heap.Extends m_ci _ := hm_op ▸ Heap.Extends.snoc _ _
    have ext_ms : Heap.Extends m_uo _ := hm_ms ▸ Heap.Extends.snoc _ _
    have ext_r1 : Heap.Extends _ _ := hm_r1 ▸ Heap.Extends.snoc _ _
    have ext_r2 : Heap.Extends _ _ := hm_r2 ▸ Heap.Extends.snoc _ _
    have ext_ta_end : Heap.Extends m_ta h' :=
      ev_nr.heap_extends.trans <| ev_ci.heap_extends.trans <| ext_op.trans <|
        ev_gsl.heap_extends.trans <| ev_lnz.heap_extends.trans <| ext_ms.trans <|
          ev_pt.heap_extends.trans <| ev_pa.heap_extends.trans <| ev_bo.heap_extends.trans <|
            ev_nw.heap_extends.trans <| ev_plr.heap_extends.trans <| ext_r1.trans <| ext_r2.trans <|
              ev_brh.heap_extends.trans <| ev_tlen.heap_extends.trans <|
                ev_pc.heap_extends.trans ev_au.heap_extends
    have hmembers_B : ∀ i m, msB[i]? = some m →
        recordOf E₀ (IxVM.V05.memberAddr (ixAddr bB) i m) = some (memberProjection (ixAddr bB) i m) := by
      intro i m hi
      obtain ⟨ind, rfl⟩ := hall_indc m (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi))
      have hhash_i := Core.hashed_mono hsub_ta
        (build_recur_addrs_hashed_spec (by omega) hmem_np hbB_np ev_bra i (.indc ind)
          (by rwa [Array.getElem?_toList])).2
      have hdx_i := IxVM.V05.Ixon.deConstantExact_serConstant _
        (Ingress.projConstant_wireWF_iPrj i.toUInt64 bB)
      have hsz_i := serConstant_iprj_size_lt_mro i.toUInt64 bB
      exact Claim.recordOf_of_hashed hH hhash_i hsz_i hdx_i
    have has_t_end := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ext_ta_end has_t
    rcases level_is_not_zero_bit ev_lnz with huo0 | huo1
    · exact ⟨cb, msB, ind₀, as_t, ind₀.params.toNat, ind₀.lvls.toNat, 0,
        hcbE, hmuts, hms0, hall_indc, hmembers_B, hlen_t, has_t_mem, has_t_end,
        rfl, hnp_lt, hnp_v, rfl, hlvls_lt, hnl0_eq.symm, Nat.zero_le 1, huo0⟩
    · exact ⟨cb, msB, ind₀, as_t, ind₀.params.toNat, ind₀.lvls.toNat, 1,
        hcbE, hmuts, hms0, hall_indc, hmembers_B, hlen_t, has_t_mem, has_t_end,
        rfl, hnp_lt, hnp_v, rfl, hlvls_lt, hnl0_eq.symm, Nat.le_refl 1, huo1⟩

/-! ## Section 4: `check_rec_motive`, `check_carriers`, `addRecBlockStore`, `prim = B`, and `check_recs` -/

/-- **`KernelModeled::check_rec_motive`** on a `TmOExact` recursor type certifies that peeling
`depth` leading `∀` binders produces a term whose spine head is `.bvar (depth - 1 - motive_pos)`
(and also produces the corresponding `HeapForalls` chain ending in a non-`Forall` node). -/
theorem check_rec_motive_spec {κ : _root_.Address → KKey} {ty : KExpr}
    {depth motive_pos : Nat} {xty r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hdepth : depth < 9223372036854775808) (hmot : motive_pos < depth)
    (hTy : TmOExact κ h ty xty)
    (ev : ObsFn W "KernelModeled::check_rec_motive"
      [xty, .field (depth : F), .field (motive_pos : F)] h r h' cs) :
    Heap.Extends h h' ∧
      ∃ body : KExpr,
        peelForalls depth ty = some body ∧
        body.getAppFn = .bvar (depth - 1 - motive_pos) ∧
        (∃ q v_q, HeapForalls h' depth xty q ∧ loadValue h' q = .ok v_q ∧
          ∀ d b l, v_q ≠ .construct kexprEnum "Forall" [d, b, l]) := by
  match Obs.«KernelModeled::check_rec_motive».obs ev with
  | .run (v1 := v1) (m2 := m2) (x_head := x_head) (x_j := x_j) (v103 := v103) (x117 := x117)
      (ev14 := ev_peel) (ev44 := ev_sp) (ld78 := ld_bv)
      (op132 := op1) (op124 := op2) (heq135 := heq_j) (he139 := hh') .. =>
    subst hh'
    have hpeel_hf : ∀ (n : Nat) {E : KExpr} {p q : SourceValue F} {m m' : Heap F} {csp : List (Call F)},
        n < 9223372036854775808 → TmOExact κ m E p →
        ObsFn W "KernelCheck::peel_n_foralls" [p, .field (n : F)] m q m' csp →
        HeapForalls m' n p q := by
      intro n
      induction n with
      | zero =>
        intro E p q m m' csp _ _ evp
        match Obs.«KernelCheck::peel_n_foralls».obs evp with
        | .n0 (he16 := hr0) (he17 := hm0) .. => subst hr0 hm0; exact .zero _
        | .other (hne19 := hne) .. => exact (hne rfl).elim
      | succ n ih =>
        intro E p q m m' csp hn hE evp
        match Obs.«KernelCheck::peel_n_foralls».obs evp with
        | .n0 (hv14 := h0) .. =>
          have h1 := congrArg ZMod.val (Value.field.inj h0)
          rw [fval_natCast (by omega), ZMod.val_zero] at h1; omega
        | .other (x_body := xb) (v66 := vn) (ld34 := ld) (op87 := op) (ev64 := evr) .. =>
          have hvn : vn = .field (n : F) := by
            have := binop_sub_one_nat (a := n + 1) (by omega) op; simpa using this
          rw [hvn] at evr
          obtain ⟨k, hEk⟩ := hE
          obtain ⟨_, B, _, rfl, _, hB, _⟩ := hEk.forallE_of_load ld
          have hfr := ih (by omega) ⟨k + 1, hB⟩ evr
          exact .succ (loadValue_mono evr.heap_extends ld) hfr
    have hhf := hpeel_hf depth hdepth hTy ev_peel
    obtain ⟨rfl, body, hpeel, hbody⟩ := peel_n_foralls_tmOExact depth (by omega) ev_peel hTy
    obtain ⟨xhd', _, hd, args, hr_sp, hhd, _, hmk_eq, _⟩ := collect_spine_tmOExact ev_sp hbody
    injection hr_sp with hsp; injection hsp with hx_eq _; subst hx_eq
    obtain ⟨kh, hhd_ex⟩ := hhd
    obtain ⟨i_f, rfl, _, ⟨_, rfl⟩ | ⟨_, hbad, _⟩⟩ := hhd_ex.bvar_of_load ld_bv
    · have h117 : x117 = .field ((depth - 1 : Nat) : F) := by
        have := binop_sub_one_nat (a := depth) (by omega) op1; simpa using this
      rw [h117] at op2
      have h103 : v103 = .field ((depth - 1 - motive_pos : Nat) : F) := by
        simp only [evalBinOp, Except.ok.injEq] at op2
        rw [← op2]
        have hsub : ((depth - 1 : Nat) : F) - (motive_pos : F) = ((depth - 1 - motive_pos : Nat) : F) := by
          have hle : motive_pos ≤ depth - 1 := by omega
          rw [Nat.cast_sub hle]
        exact congrArg Value.field hsub
      rw [h103] at heq_j
      have hif : i_f.val = depth - 1 - motive_pos := by
        rw [Value.field.inj heq_j, fval_natCast (by omega)]
      have hfn_eq : body.getAppFn = .bvar (depth - 1 - motive_pos) := by
        rw [← hmk_eq, Ix.Kernel.Expr.getAppFn_mkAppN]
        simp [Ix.Kernel.Expr.getAppFn, hif]
      -- `v1` cannot be a `Forall` because `body.getAppFn = .bvar _`
      obtain ⟨_, hchain, -, -⟩ := Core.collect_spine_chain_tup ev_sp
      obtain ⟨vq, hld_q, hne_q⟩ : ∃ vq, loadValue m2 v1 = .ok vq ∧
          ∀ d b l, vq ≠ .construct kexprEnum "Forall" [d, b, l] := by
        cases hchain with
        | app ld_app _ =>
          exact ⟨_, ld_app, fun d b l he => by simp [kexprEnum] at he⟩
        | head ld_hd _ =>
          have hld_hd' := loadValue_mono ev_sp.heap_extends ld_hd
          have heq := Except.ok.inj (hld_hd'.symm.trans ld_bv)
          exact ⟨_, ld_hd, fun d b l he => by rw [heq] at he; simp [kexprEnum] at he⟩
      refine ⟨ev_peel.heap_extends.trans ev_sp.heap_extends, body, hpeel, hfn_eq,
        v1, vq, hhf.mono ev_sp.heap_extends, loadValue_mono ev_sp.heap_extends hld_q, hne_q⟩
    · omega

/-- **`KernelModeled::check_carriers_go`** certifies that for every address `a_j` in `as_t`,
motive `j` has `HeapMotiveCarrier` at `ixAddr a_j`. -/
theorem check_carriers_go_spec {κ : _root_.Address → KKey} :
    ∀ {as_t : List Bytes.Address} {E : KExpr} {xe xta r : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)},
      TmOExact κ h E xe →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h as_t xta →
      ObsFn W "KernelModeled::check_carriers_go" [xe, xta] h r h' cs →
      Heap.Extends h h' ∧
        ∀ j a, as_t[j]? = some a →
          ∃ q dp bp lp,
            HeapForalls h' j xe q ∧
            loadValue h' q = .ok (.construct kexprEnum "Forall" [dp, bp, lp]) ∧
            HeapMotiveCarrier h' dp (ixAddr a) := by
  intro as_t
  induction as_t with
  | nil =>
    intro E xe xta r h h' cs _ hta ev
    cases Obs.«KernelModeled::check_carriers_go».obs ev with
    | Nil _ _ hh _ => exact ⟨hh ▸ Heap.Extends.refl h, fun _ _ hi => by cases hi⟩
    | Cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ld _ _ _ _ _ _ _ _ =>
      obtain ⟨_, _, he, -, -⟩ := Lib.rep_cons_of_load hta ld; cases he
  | cons a rest ih =>
    intro E xe xta r h h' cs hE hta ev
    cases Obs.«KernelModeled::check_carriers_go».obs ev with
    | Nil ld _ _ _ => cases Lib.rep_nil_of_load hta ld
    | Cons x_t x_rest x_mdom x_body w61 m78 cs88 v91 m93 cs101 x_head w115 x_c w145 v167
        m170 cs178 cs207 ld_ta ld_fa ev_lbd ev_sp ld_c ev_aeq hv1 ev_rec _ =>
      obtain ⟨a', rest', heq, ra, hrest⟩ := Lib.rep_cons_of_load hta ld_ta
      injection heq with h1 h2; subst h1 h2
      obtain ⟨k, hEk⟩ := hE
      obtain ⟨D, B, _, rfl, hD, hB, _⟩ := hEk.forallE_of_load ld_fa
      have ext1 := ev_lbd.heap_extends
      have ext2 := ev_sp.heap_extends
      have ext3 := ev_aeq.heap_extends
      have ext_step := ext1.trans (ext2.trans ext3)
      obtain ⟨ext_rec, hrec⟩ := ih ⟨k + 1, hB.mono ext_step⟩
        (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ext_step hrest) ev_rec
      have ext_all := ext_step.trans ext_rec
      -- Extract `TmOExact` for `v91` through `last_binder_dom`
      have hlbd_tm : ∀ (fname : String) (args : List (SourceValue F)) (m0 : Heap F)
          (res : SourceValue F) (m1 : Heap F) (csl : List (Call F)),
          ObsFn W fname args m0 res m1 csl → fname = "KernelModeled::last_binder_dom" →
          ∀ {D0 : KExpr} {p : SourceValue F},
            args = [p] → TmOExact κ m0 D0 p →
            ∃ D1, TmOExact κ m1 D1 res ∧
              ∀ {m2 : Heap F} {addr : _root_.Address},
                Heap.Extends m1 m2 → HeapAppConst m2 res addr → HeapMotiveCarrier m2 p addr :=
        ObsFn.strong_induction (world := W)
          (fun fname args m0 res m1 _ => fname = "KernelModeled::last_binder_dom" →
            ∀ {D0 : KExpr} {p : SourceValue F},
              args = [p] → TmOExact κ m0 D0 p →
              ∃ D1, TmOExact κ m1 D1 res ∧
                ∀ {m2 : Heap F} {addr : _root_.Address},
                  Heap.Extends m1 m2 → HeapAppConst m2 res addr → HeapMotiveCarrier m2 p addr)
          (fun fname args m0 res m1 csl evl ihl hfn D0 p hargs hD0 => by
            subst hfn hargs
            match Obs.«KernelModeled::last_binder_dom».obs evl with
            | .Forall (x_b := xb) (ld12 := ld1) (ld47 := ld2) (ev78 := evr) (hc87 := hcl) .. =>
              obtain ⟨k0, hD0k⟩ := hD0
              obtain ⟨_, B0, _, rfl, _, hB0, _⟩ := hD0k.forallE_of_load ld1
              obtain ⟨D1, hD1, hmc⟩ := ihl _ _ _ _ _ _ (by simp [hcl]) evr rfl rfl ⟨k0 + 1, hB0⟩
              refine ⟨D1, hD1, fun extm hac => ?_⟩
              have ext02 := evr.heap_extends.trans extm
              exact .step (loadValue_mono ext02 ld1) (loadValue_mono ext02 ld2) (hmc extm hac)
            | .other (ld12 := ld1) (ld47 := ld2) (hne88 := hne) (he93 := hres) (he94 := hm1) .. =>
              subst hres hm1
              obtain ⟨k0, hD0k⟩ := hD0
              obtain ⟨D1, _, _, rfl, hD1, _, _⟩ := hD0k.forallE_of_load ld1
              exact ⟨D1, ⟨k0, hD1⟩, fun extm hac =>
                .last (loadValue_mono extm ld1) (loadValue_mono extm ld2)
                  (fun d b l he => hne [d, b, l] rfl he) hac⟩)
      obtain ⟨D1, hD1, hmc_from⟩ := hlbd_tm _ _ _ _ _ _ ev_lbd rfl rfl ⟨k, hD⟩
      obtain ⟨xhd', _, _, _, hr_sp, hhd, -, -, -⟩ := collect_spine_tmOExact ev_sp hD1
      injection hr_sp with hsp; injection hsp with hx_eq _; subst hx_eq
      obtain ⟨kh, hhdk⟩ := hhd
      obtain ⟨ac, _, _, rac, _⟩ := hhdk.const_of_load ld_c
      have ra78 := Bytes.repAddressRef_heapMono₂ addrTy (ext1.trans ext2) ra
      obtain ⟨haeq_res, _⟩ := Lib.address_eq_spec ev_aeq rac ra78
      have hac_eq_a : ac = a := by
        rw [hv1] at haeq_res
        by_contra hne
        rw [ite_eq_right hne] at haeq_res
        exact absurd (Value.field.inj haeq_res) one_ne_zero
      subst hac_eq_a
      have hac_v91 : HeapAppConst m78 v91 (ixAddr ac) := by
        obtain ⟨ps, hch, -, -⟩ := Core.collect_spine_chain_tup ev_sp
        have hup : ∀ {p xh' : SourceValue F} {ps : List (SourceValue F)},
            Core.SpineChain m93 p xh' ps →
            loadValue m78 xh' = .ok (.construct kexprEnum "Const" [x_c, w145]) →
            HeapAppConst m78 p (ixAddr ac) := by
          intro p xh' ps sc
          induction sc with
          | head _ _ => intro ldc; exact .const ldc rac
          | app ld_app _ ihsc => intro ldc; exact .app (loadValue_mono ext2 ld_app) (ihsc ldc)
        exact hup hch ld_c
      have hmc0 := (hmc_from ext2 hac_v91).mono (ext3.trans ext_rec)
      refine ⟨ext_all, fun j a' hj => ?_⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
        exact ⟨xe, x_mdom, x_body, w61, .zero xe, loadValue_mono ext_all ld_fa, hmc0⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj
        obtain ⟨q, dp, bp, lp, hfq, hldq, hmcq⟩ := hrec j a' hj
        exact ⟨q, dp, bp, lp, .succ (loadValue_mono ext_all ld_fa) hfq, hldq, hmcq⟩

/-- **`KernelModeled::check_carriers`** extracts `HeapForalls` + `HeapMotiveCarrier` at position
`np + j` for every `a_j` in `as_t`. -/
theorem check_carriers_spec {κ : _root_.Address → KKey} {ty : KExpr}
    {np : Nat} {as_t : List Bytes.Address} {xty xta r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hnp : np < 9223372036854775808)
    (hTy : TmOExact κ h ty xty)
    (hta : RepList addrListEnum (Bytes.RepAddressRef addrTy) h as_t xta)
    (ev : ObsFn W "KernelModeled::check_carriers" [xty, .field (np : F), xta] h r h' cs) :
    Heap.Extends h h' ∧
      ∀ j a, as_t[j]? = some a →
        ∃ q dp bp lp,
          HeapForalls h' (np + j) xty q ∧
          loadValue h' q = .ok (.construct kexprEnum "Forall" [dp, bp, lp]) ∧
          HeapMotiveCarrier h' dp (ixAddr a) := by
  match Obs.«KernelModeled::check_carriers».obs ev with
  | .run (v7 := v7) (m10 := m10) (ev20 := ev_peel) (ev6 := ev_go) .. =>
    have hpeel_hf : ∀ (n : Nat) {E : KExpr} {p q : SourceValue F} {m m' : Heap F} {csp : List (Call F)},
        n < 9223372036854775808 → TmOExact κ m E p →
        ObsFn W "KernelCheck::peel_n_foralls" [p, .field (n : F)] m q m' csp →
        HeapForalls m' n p q := by
      intro n
      induction n with
      | zero =>
        intro E p q m m' csp _ _ evp
        match Obs.«KernelCheck::peel_n_foralls».obs evp with
        | .n0 (he16 := hr0) (he17 := hm0) .. => subst hr0 hm0; exact .zero _
        | .other (hne19 := hne) .. => exact (hne rfl).elim
      | succ n ih =>
        intro E p q m m' csp hn hE evp
        match Obs.«KernelCheck::peel_n_foralls».obs evp with
        | .n0 (hv14 := h0) .. =>
          have h1 := congrArg ZMod.val (Value.field.inj h0)
          rw [fval_natCast (by omega), ZMod.val_zero] at h1; omega
        | .other (x_body := xb) (v66 := vn) (ld34 := ld) (op87 := op) (ev64 := evr) .. =>
          have hvn : vn = .field (n : F) := by
            have := binop_sub_one_nat (a := n + 1) (by omega) op; simpa using this
          rw [hvn] at evr
          obtain ⟨k, hEk⟩ := hE
          obtain ⟨_, B, _, rfl, _, hB, _⟩ := hEk.forallE_of_load ld
          exact .succ (loadValue_mono evr.heap_extends ld) (ih (by omega) ⟨k + 1, hB⟩ evr)
    have hhf_np := hpeel_hf np hnp hTy ev_peel
    obtain ⟨rfl, E_np, _, hEnp⟩ := peel_n_foralls_tmOExact np (by omega) ev_peel hTy
    obtain ⟨ext_go, hgo⟩ := check_carriers_go_spec hEnp hta ev_go
    refine ⟨ext_go, fun j a hj => ?_⟩
    obtain ⟨q, dp, bp, lp, hfj, hldq, hmcq⟩ := hgo j a hj
    exact ⟨q, dp, bp, lp, (hhf_np.mono ext_go).trans hfj, hldq, hmcq⟩

/-- **`KernelCheck::assert_safety_rules`** at `self_unsafe = 0` observes `safe_refs_only = 1`
on every rule RHS in a `RecRulesRep` list. -/
theorem assert_safety_rules_zero_obs {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    {S : _root_.Address → Prop} {rb : _root_.Address} {crb : Ixon.Constant}
    {rs : Array Ixon.MutConst} {nl : Nat} {base : F} :
    ∀ {rus : List Ixon.RecursorRule} {pos : Nat} {xrls r : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)},
      RecRulesRep t E₀ S rb crb rs nl base h pos rus xrls →
      ObsFn W "KernelCheck::assert_safety_rules" [.field 0, xrls] h r h' cs →
      Heap.Extends h h' ∧
        ∀ (i : Nat) (ru : Ixon.RecursorRule), rus[i]? = some ru →
          ∃ rhs rhsPtr h_i h_i' cs_s,
            Heap.Extends h h_i ∧
            loadedAt t (fun x => E₀.blobs.get? x) crb (blockSelf t rb rs) nl
              (base + 1 + ((pos + i : Nat) : F)) ru.rhs = some rhs ∧
            TmOExact (Core.keyOf t) h_i rhs rhsPtr ∧
            (∀ cl ∈ cs_s, cl ∈ cs) ∧
            ObsFn W "KernelCheck::safe_refs_only" [rhsPtr] h_i (.field 1) h_i' cs_s := by
  intro rus
  induction rus with
  | nil =>
    intro pos xrls r h h' cs _ ev
    cases Obs.«KernelCheck::assert_safety_rules».obs ev with
    | Nil _ _ hh _ => exact ⟨hh ▸ Heap.Extends.refl h, fun _ _ hi => by cases hi⟩
    | Cons _ _ _ _ _ _ _ _ ld _ _ _ =>
      cases ‹RecRulesRep _ _ _ _ _ _ _ _ _ _ [] _› with
      | nil cell => exact absurd (Core.load_cell cell ld).1 (by decide)
  | cons ru rest ih =>
    intro pos xrls r h h' cs hrrep ev
    cases Obs.«KernelCheck::assert_safety_rules».obs ev with
    | Nil ld _ _ _ =>
      cases hrrep with
      | cons cell _ _ => exact absurd (Core.load_cell cell ld).1 (by decide)
    | Cons x_rest w54 w55 x_rhs v71 m72 cs82 cs104 ld ev_sf ev_rest hc =>
      cases hrrep with
      | cons cell hhead htail =>
        obtain ⟨_, hxs⟩ := Core.load_cell cell ld
        injection hxs with hv_eq hxs; injection hxs with hrest_eq _
        subst hrest_eq
        obtain ⟨rhs, rhsPtr, hv_mk, _, hloaded, hrhs_tm, -⟩ := hhead
        rw [hv_mk] at hv_eq
        injection hv_eq with _ _ hmk_args
        injection hmk_args with _ hmk_args
        injection hmk_args with _ hmk_args
        injection hmk_args with hrhs_eq _
        subst hrhs_eq
        obtain ⟨cs_s, hsub_s, ev_sro⟩ := assert_safety_zero_obs ev_sf
        obtain ⟨ext_rest, hrest_out⟩ := ih (htail.mono ev_sf.heap_extends) ev_rest
        refine ⟨ev_sf.heap_extends.trans ext_rest, fun i ru' hi => ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
          exact ⟨rhs, rhsPtr, h, m72, cs_s, Heap.Extends.refl h, by simpa using hloaded,
            hrhs_tm, fun cl hcl => mem_of_eq hc (by have := hsub_s cl hcl; mro_call_mem), ev_sro⟩
        | succ i =>
          simp only [List.getElem?_cons_succ] at hi
          obtain ⟨rhs', rp', hi', hi'', css', exti, hld', htm', hsub', ev'⟩ := hrest_out i ru' hi
          rw [show pos + 1 + i = pos + (i + 1) by omega] at hld'
          exact ⟨rhs', rp', hi', hi'', css', ev_sf.heap_extends.trans exti, hld', htm',
            fun cl hcl => mem_of_eq hc (by have := hsub' cl hcl; mro_call_mem), ev'⟩

/-! ### Extending a closed store `R` with a checked recursor family record -/

/-- Insert the recursor block `crb` at `rb` and all of its `.rPrj` member projections into `R`,
preserving `UsedClosed`, `StoreLevelsOk`, and `StoreIndParamsOk`. -/
theorem addRecBlockStore {t : Ix.Kernel.RoleTable} {E₀ R : Ixon.Env}
    {rb : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    (hRagree : ∀ y c c', recordOf R y = some c → recordOf E₀ y = some c' → c = c')
    (hcl : UsedClosed R)
    (hlv : StoreLevelsOk t E₀ (Held R))
    (hpar : StoreIndParamsOk E₀ (Held R))
    (hRec : FamRecRecord E₀ rb crb rs)
    (hRefsHeld : ∀ y, Typing.UsedRef E₀ rb y → Held R y)
    (hRecLvls : ∀ (k : Nat) (r : Ixon.Recursor), rs[k]? = some (.recr r) →
      r.lvls.toNat < 4294967296 ∧
      (∀ E_rd, (exprReader t (fun x => E₀.blobs.get? x) crb id
          (blockSelf t rb rs)).read r.typ = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range r.lvls.toNat) = true) ∧
      (∀ (j : Nat) (ru : Ixon.RecursorRule) (E_rd : KExpr), r.rules[j]? = some ru →
        (exprReader t (fun x => E₀.blobs.get? x) crb id
          (blockSelf t rb rs)).read ru.rhs = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range r.lvls.toNat) = true)) :
    ∃ R' : Ixon.Env,
      R'.blobs = R.blobs ∧
      (∀ y c, recordOf R y = some c → recordOf R' y = some c) ∧
      (∀ y c, recordOf R' y = some c →
        recordOf R y = some c ∨
        (y = rb ∧ c = crb) ∨
        ∃ i m, rs[i]? = some m ∧ y = IxVM.V05.memberAddr rb i m ∧ c = memberProjection rb i m) ∧
      (∀ x, Held R x → Held R' x) ∧
      Held R' rb ∧
      (∀ i m, rs[i]? = some m → Held R' (IxVM.V05.memberAddr rb i m)) ∧
      (∀ y c c', recordOf R' y = some c → recordOf E₀ y = some c' → c = c') ∧
      UsedClosed R' ∧
      StoreLevelsOk t E₀ (Held R') ∧
      StoreIndParamsOk E₀ (Held R') := by
  let addrs : List _root_.Address :=
    rb :: (List.range rs.size).filterMap fun i => (rs[i]?).map (IxVM.V05.memberAddr rb i)
  let step : Std.HashMap _root_.Address Ixon.LazyConstant → _root_.Address →
      Std.HashMap _root_.Address Ixon.LazyConstant :=
    fun acc a => match E₀.consts.get? a with | some lc => acc.insert a lc | none => acc
  let consts' : Std.HashMap _root_.Address Ixon.LazyConstant := addrs.foldl step R.consts
  let R' : Ixon.Env := { R with consts := consts' }
  have haddrs_E₀ : ∀ a ∈ addrs,
      (a = rb ∧ recordOf E₀ a = some crb) ∨
      ∃ i m, rs[i]? = some m ∧ a = IxVM.V05.memberAddr rb i m ∧
        recordOf E₀ a = some (memberProjection rb i m) := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact Or.inl ⟨rfl, hRec.record⟩
    · rw [List.mem_filterMap] at ha'
      obtain ⟨i, _, hi⟩ := ha'
      cases hmi : rs[i]? with
      | none => rw [hmi] at hi; cases hi
      | some m =>
        rw [hmi] at hi; simp only [Option.map_some, Option.some.injEq] at hi; subst hi
        exact Or.inr ⟨i, m, hmi, rfl, hRec.members i m hmi⟩
  have haddrs_get : ∀ a ∈ addrs, ∃ lc, E₀.consts.get? a = some lc := by
    intro a ha
    have hsome : (recordOf E₀ a).isSome = true := by
      rcases haddrs_E₀ a ha with ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;> simp [h]
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
    unfold recordOf at hc
    cases hg : E₀.consts.get? a with
    | none => rw [hg] at hc; cases hc
    | some lc => exact ⟨lc, rfl⟩
  have hfold_get : ∀ (xs : List _root_.Address)
      (m : Std.HashMap _root_.Address Ixon.LazyConstant) (y : _root_.Address),
      (∀ a ∈ xs, ∃ lc, E₀.consts.get? a = some lc) →
      (xs.foldl step m).get? y = if y ∈ xs then E₀.consts.get? y else m.get? y := by
    intro xs
    induction xs with
    | nil => intro m y _; simp
    | cons a rest ih =>
      intro m y hxs
      rw [List.foldl_cons, ih (step m a) y (fun b hb => hxs b (List.mem_cons_of_mem _ hb))]
      by_cases hyr : y ∈ rest
      · simp [hyr]
      · simp only [List.mem_cons, hyr, or_false]
        obtain ⟨lc, hlc⟩ := hxs a List.mem_cons_self
        have hstep : step m a = m.insert a lc := by dsimp only [step]; rw [hlc]
        rw [hstep]
        by_cases hya : y = a
        · subst hya
          simp only [↓reduceIte, hlc, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert_self]
        · simp only [hya, ↓reduceIte, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
          have hbeq : (a == y) = false := beq_false_of_ne (Ne.symm hya)
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, ← Std.HashMap.get?_eq_getElem?]
  have hrecR' : ∀ y, recordOf R' y = if y ∈ addrs then recordOf E₀ y else recordOf R y := by
    intro y
    unfold recordOf
    change (consts'.get? y).bind _ = _
    rw [hfold_get addrs R.consts y haddrs_get]
    split <;> rfl
  have hrec_mono : ∀ y c, recordOf R y = some c → recordOf R' y = some c := by
    intro y c hRy
    rw [hrecR' y]
    by_cases hy : y ∈ addrs
    · simp only [hy, ↓reduceIte]
      rcases haddrs_E₀ y hy with ⟨_, hE⟩ | ⟨_, _, _, _, hE⟩
      · rw [hE]; exact congrArg some (hRagree y c _ hRy hE).symm
      · rw [hE]; exact congrArg some (hRagree y c _ hRy hE).symm
    · simp only [hy, ↓reduceIte]; exact hRy
  have hrec_cases : ∀ y c, recordOf R' y = some c →
      recordOf R y = some c ∨
      (y = rb ∧ c = crb) ∨
      ∃ i m, rs[i]? = some m ∧ y = IxVM.V05.memberAddr rb i m ∧ c = memberProjection rb i m := by
    intro y c hR'y
    rw [hrecR' y] at hR'y
    by_cases hy : y ∈ addrs
    · simp only [hy, ↓reduceIte] at hR'y
      rcases haddrs_E₀ y hy with ⟨rfl, hE⟩ | ⟨i, m, hmi, rfl, hE⟩
      · have he := Option.some.inj (hE.symm.trans hR'y); subst he
        exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · have he := Option.some.inj (hE.symm.trans hR'y); subst he
        exact Or.inr (Or.inr ⟨i, m, hmi, rfl, rfl⟩)
    · simp only [hy, ↓reduceIte] at hR'y
      exact Or.inl hR'y
  have hHeld_mono : ∀ x, Held R x → Held R' x := by
    intro x hx
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hx
    exact Option.isSome_iff_exists.mpr ⟨c, hrec_mono x c hc⟩
  have hrec_rb : recordOf R' rb = some crb := by
    have hmem : rb ∈ addrs := List.mem_cons_self
    rw [hrecR' rb, ite_eq_left hmem]; exact hRec.record
  have hHeld_rb : Held R' rb := Option.isSome_iff_exists.mpr ⟨crb, hrec_rb⟩
  have hrec_mem : ∀ i m, rs[i]? = some m →
      recordOf R' (IxVM.V05.memberAddr rb i m) = some (memberProjection rb i m) := by
    intro i m hmi
    have hi_lt : i < rs.size := (Array.getElem?_eq_some_iff.mp hmi).1
    have hmem : IxVM.V05.memberAddr rb i m ∈ addrs :=
      List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi_lt, by rw [hmi]; rfl⟩)
    rw [hrecR' (IxVM.V05.memberAddr rb i m), ite_eq_left hmem]
    exact hRec.members i m hmi
  have hHeld_mem : ∀ i m, rs[i]? = some m → Held R' (IxVM.V05.memberAddr rb i m) :=
    fun i m hmi => Option.isSome_iff_exists.mpr ⟨_, hrec_mem i m hmi⟩
  have hR'agree : ∀ y c c', recordOf R' y = some c → recordOf E₀ y = some c' → c = c' := by
    intro y c c' hR'y hEy
    rcases hrec_cases y c hR'y with hRy | ⟨rfl, rfl⟩ | ⟨i, m, hmi, rfl, rfl⟩
    · exact hRagree y c c' hRy hEy
    · exact Option.some.inj (hRec.record.symm.trans hEy)
    · exact Option.some.inj ((hRec.members i m hmi).symm.trans hEy)
  have hHeld_cases : ∀ a, Held R' a →
      Held R a ∨ a = rb ∨ ∃ i m, rs[i]? = some m ∧ a = IxVM.V05.memberAddr rb i m := by
    intro a ha
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ha
    rcases hrec_cases a c hc with hRa | ⟨rfl, _⟩ | ⟨i, m, hmi, rfl, _⟩
    · exact Or.inl (Option.isSome_iff_exists.mpr ⟨c, hRa⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨i, m, hmi, rfl⟩)
  have hRec_not_ind : ∀ (i : Nat) (ind : Ixon.Inductive), rs[i]? = some (.indc ind) → False := by
    intro i ind hi
    have hmem : .indc ind ∈ rs.toList := List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using hi)
    obtain ⟨r, hr⟩ := hRec.recrs _ hmem
    cases hr
  have hcl' : UsedClosed R' := by
    refine ⟨?_, ?_⟩
    · intro a c ha
      rcases hrec_cases a c ha with hRa | ⟨ha_rb, hc_crb⟩ | ⟨i, m, hmi, ha_m, hc_m⟩
      · obtain ⟨hown, hrefs⟩ := hcl.1 a c hRa
        exact ⟨hHeld_mono _ hown, fun i hi x hx => hHeld_mono _ (hrefs i hi x hx)⟩
      · subst a; subst c
        refine ⟨?_, fun i hi x hx => hHeld_mono _ (hRefsHeld x ⟨crb, i, hRec.record, hi, hx⟩)⟩
        have hown : Ix.Cert.ownerOf rb crb = rb := by simp [Ix.Cert.ownerOf, hRec.muts]
        rw [hown]; exact hHeld_rb
      · subst a; subst c
        obtain ⟨r, rfl⟩ := hRec.recrs m (List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using hmi))
        refine ⟨?_, fun j _ x hx => by simp [memberProjection] at hx⟩
        have hown : Ix.Cert.ownerOf (IxVM.V05.memberAddr rb i (.recr r)) (memberProjection rb i (.recr r)) = rb := by
          simp [Ix.Cert.ownerOf, memberProjection]
        rw [hown]; exact hHeld_rb
    · intro B c ms hB hmuts i m hmi
      rcases hrec_cases B c hB with hRB | ⟨hB_rb, hc_crb⟩ | ⟨i0, m0, hmi0, hB_m, hc_m⟩
      · obtain ⟨hmem, hct⟩ := hcl.2 B c ms hRB hmuts i m hmi
        exact ⟨hrec_mono _ _ hmem, fun ind hm j hj => hrec_mono _ _ (hct ind hm j hj)⟩
      · subst B; subst c
        rw [hRec.muts] at hmuts
        injection hmuts with hrs; subst hrs
        exact ⟨hrec_mem i m hmi, fun ind hm _ _ => (hRec_not_ind i ind (hm ▸ hmi)).elim⟩
      · subst B; subst c
        obtain ⟨r0, rfl⟩ := hRec.recrs m0 (List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using hmi0))
        simp [memberProjection] at hmuts
  have hlv' : StoreLevelsOk t E₀ (Held R') := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a c d ha hc hci hkind
      rcases hHeld_cases a ha with hRa | rfl | ⟨i, m, hmi, rfl⟩
      · exact hlv.defnVal a c d hRa hc hci hkind
      · have he := Option.some.inj (hc.symm.trans hRec.record); subst he
        rw [hRec.muts] at hci; cases hci
      · obtain ⟨r, rfl⟩ := hRec.recrs m (List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using hmi))
        have he := Option.some.inj (hc.symm.trans (hRec.members i (.recr r) hmi)); subst he
        simp [memberProjection] at hci
    · intro a c p cb ms d ha hc hci hcb hmuts hm hkind
      rcases hHeld_cases a ha with hRa | rfl | ⟨i, m, hmi, rfl⟩
      · exact hlv.dPrjVal a c p cb ms d hRa hc hci hcb hmuts hm hkind
      · have he := Option.some.inj (hc.symm.trans hRec.record); subst he
        rw [hRec.muts] at hci; cases hci
      · obtain ⟨r, rfl⟩ := hRec.recrs m (List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using hmi))
        have he := Option.some.inj (hc.symm.trans (hRec.members i (.recr r) hmi)); subst he
        simp [memberProjection] at hci
    · intro a c p cb ms ind ha hc hci hcb hmuts hm
      rcases hHeld_cases a ha with hRa | rfl | ⟨i, m, hmi, rfl⟩
      · exact hlv.indTy a c p cb ms ind hRa hc hci hcb hmuts hm
      · have he := Option.some.inj (hc.symm.trans hRec.record); subst he
        rw [hRec.muts] at hci; cases hci
      · obtain ⟨r, rfl⟩ := hRec.recrs m (List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using hmi))
        have he := Option.some.inj (hc.symm.trans (hRec.members i (.recr r) hmi)); subst he
        simp [memberProjection] at hci
    · intro b cb ms i ind j ct hb hcb hmuts hm hct
      rcases hHeld_cases b hb with hRb | rfl | ⟨i0, m0, hmi0, rfl⟩
      · exact hlv.ctorTy b cb ms i ind j ct hRb hcb hmuts hm hct
      · have he := Option.some.inj (hcb.symm.trans hRec.record); subst he
        rw [hRec.muts] at hmuts; injection hmuts with hrs; subst hrs
        exact (hRec_not_ind i ind hm).elim
      · obtain ⟨r0, rfl⟩ := hRec.recrs m0 (List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using hmi0))
        have he := Option.some.inj (hcb.symm.trans (hRec.members i0 (.recr r0) hmi0)); subst he
        simp [memberProjection] at hmuts
    · intro rb' crb' rs' k r hrb' hcrb' hmuts hk
      rcases hHeld_cases rb' hrb' with hRrb | rfl | ⟨i0, m0, hmi0, rfl⟩
      · exact hlv.recr rb' crb' rs' k r hRrb hcrb' hmuts hk
      · have he := Option.some.inj (hcrb'.symm.trans hRec.record); subst he
        rw [hRec.muts] at hmuts; injection hmuts with hrs; subst hrs
        exact hRecLvls k r hk
      · obtain ⟨r0, rfl⟩ := hRec.recrs m0 (List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using hmi0))
        have he := Option.some.inj (hcrb'.symm.trans (hRec.members i0 (.recr r0) hmi0)); subst he
        simp [memberProjection] at hmuts
    · intro a c d w ha hc hci hkind hld
      rcases hHeld_cases a ha with hRa | rfl | ⟨i, m, hmi, rfl⟩
      · exact hlv.defnValLoaded a c d w hRa hc hci hkind hld
      · have he := Option.some.inj (hc.symm.trans hRec.record); subst he
        rw [hRec.muts] at hci; cases hci
      · obtain ⟨r, rfl⟩ := hRec.recrs m (List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using hmi))
        have he := Option.some.inj (hc.symm.trans (hRec.members i (.recr r) hmi)); subst he
        simp [memberProjection] at hci
    · intro a c p cb ms d w ha hc hci hcb hmuts hm hkind hld
      rcases hHeld_cases a ha with hRa | rfl | ⟨i, m, hmi, rfl⟩
      · exact hlv.dPrjValLoaded a c p cb ms d w hRa hc hci hcb hmuts hm hkind hld
      · have he := Option.some.inj (hc.symm.trans hRec.record); subst he
        rw [hRec.muts] at hci; cases hci
      · obtain ⟨r, rfl⟩ := hRec.recrs m (List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using hmi))
        have he := Option.some.inj (hc.symm.trans (hRec.members i (.recr r) hmi)); subst he
        simp [memberProjection] at hci
  have hpar' : StoreIndParamsOk E₀ (Held R') := by
    refine ⟨?_, ?_⟩
    · intro b cb ms i ind j ct hb hcb hmuts hm hct
      rcases hHeld_cases b hb with hRb | rfl | ⟨i0, m0, hmi0, rfl⟩
      · exact hpar.ctorParams b cb ms i ind j ct hRb hcb hmuts hm hct
      · have he := Option.some.inj (hcb.symm.trans hRec.record); subst he
        rw [hRec.muts] at hmuts; injection hmuts with hrs; subst hrs
        exact (hRec_not_ind i ind hm).elim
      · obtain ⟨r0, rfl⟩ := hRec.recrs m0 (List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using hmi0))
        have he := Option.some.inj (hcb.symm.trans (hRec.members i0 (.recr r0) hmi0)); subst he
        simp [memberProjection] at hmuts
    · intro b cb ms i₁ i₂ ind₁ ind₂ hb hcb hmuts hm₁ hm₂
      rcases hHeld_cases b hb with hRb | rfl | ⟨i0, m0, hmi0, rfl⟩
      · exact hpar.blockParams b cb ms i₁ i₂ ind₁ ind₂ hRb hcb hmuts hm₁ hm₂
      · have he := Option.some.inj (hcb.symm.trans hRec.record); subst he
        rw [hRec.muts] at hmuts; injection hmuts with hrs; subst hrs
        exact (hRec_not_ind i₁ ind₁ hm₁).elim
      · obtain ⟨r0, rfl⟩ := hRec.recrs m0 (List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using hmi0))
        have he := Option.some.inj (hcb.symm.trans (hRec.members i0 (.recr r0) hmi0)); subst he
        simp [memberProjection] at hmuts
  exact ⟨R', rfl, hrec_mono, hrec_cases, hHeld_mono, hHeld_rb, hHeld_mem, hR'agree, hcl', hlv', hpar'⟩

/-! ### Minimal heap-level `prim = B` pinning from `build_rec_type` at motive 0 -/

private theorem heapForalls_eq_count {rootCalls : List (Call F)} :
    ∀ {n₁ n₂ : Nat} {h : Heap F} {p₁ q₁ p₂ q₂ v₁ v₂ : SourceValue F},
      HeapForalls h n₁ p₁ q₁ →
      loadValue h q₁ = .ok v₁ → (∀ d b l, v₁ ≠ .construct kexprEnum "Forall" [d, b, l]) →
      HeapForalls h n₂ p₂ q₂ →
      loadValue h q₂ = .ok v₂ → (∀ d b l, v₂ ≠ .construct kexprEnum "Forall" [d, b, l]) →
      HeapEqOrWrap rootCalls h p₁ p₂ →
      n₁ = n₂ := by
  intro n₁
  induction n₁ with
  | zero =>
    intro n₂ h p₁ q₁ p₂ q₂ v₁ v₂ hf₁ lq₁ hne₁ hf₂ lq₂ hne₂ hrel
    cases hf₁
    cases hf₂ with
    | zero => rfl
    | succ ld₂ _ =>
      obtain ⟨v₂', hld₂', hne₂'⟩ := heapEqOrWrap_not_forall hrel lq₁ hne₁
      have heq := Except.ok.inj (ld₂.symm.trans hld₂')
      exact (hne₂' _ _ _ heq.symm).elim
  | succ n₁ ih =>
    intro n₂ h p₁ q₁ p₂ q₂ v₁ v₂ hf₁ lq₁ hne₁ hf₂ lq₂ hne₂ hrel
    cases hf₁ with
    | succ ld₁ hf₁' =>
      obtain ⟨dp₂, bp₂, lp₂, _, h_b, _, ext_b, ld₂, _, hrel_b⟩ := heapEqOrWrap_forall_step hrel ld₁
      cases hf₂ with
      | zero =>
        have heq := Except.ok.inj (lq₂.symm.trans ld₂)
        exact (hne₂ _ _ _ heq).elim
      | succ ld₂' hf₂' =>
        have hv := Except.ok.inj (ld₂.symm.trans ld₂')
        simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv
        obtain ⟨_, rfl, _⟩ := hv
        exact congrArg Nat.succ (ih (hf₁'.mono ext_b) (loadValue_mono ext_b lq₁) hne₁
          (hf₂'.mono ext_b) (loadValue_mono ext_b lq₂) hne₂ hrel_b)

private theorem heapEqOrWrap_peel_n {rootCalls : List (Call F)} :
    ∀ {n : Nat} {h : Heap F} {p₁ q₁ p₂ q₂ : SourceValue F},
      HeapForalls h n p₁ q₁ → HeapForalls h n p₂ q₂ →
      HeapEqOrWrap rootCalls h p₁ p₂ →
      ∃ h', Heap.Extends h h' ∧ HeapEqOrWrap rootCalls h' q₁ q₂ := by
  intro n
  induction n with
  | zero =>
    intro h p₁ q₁ p₂ q₂ hf₁ hf₂ hrel
    cases hf₁; cases hf₂
    exact ⟨h, Heap.Extends.refl h, hrel⟩
  | succ n ih =>
    intro h p₁ q₁ p₂ q₂ hf₁ hf₂ hrel
    cases hf₁ with
    | succ ld₁ hf₁' =>
      cases hf₂ with
      | succ ld₂ hf₂' =>
        obtain ⟨dp₂, bp₂, lp₂, _, h_b, _, ext_b, ld₂', _, hrel_b⟩ := heapEqOrWrap_forall_step hrel ld₁
        have hv := Except.ok.inj (ld₂.symm.trans ld₂')
        simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv
        obtain ⟨_, rfl, _⟩ := hv
        obtain ⟨h', ext', hrel'⟩ := ih (hf₁'.mono ext_b) (hf₂'.mono ext_b) hrel_b
        exact ⟨h', ext_b.trans ext', hrel'⟩

private theorem heapDomRel_to_heapEqOrWrap_of_forall {rootCalls : List (Call F)} {h : Heap F}
    {xg xd dp bp lp : SourceValue F}
    (ld : loadValue h xg = .ok (.construct kexprEnum "Forall" [dp, bp, lp]))
    (hrel : HeapDomRel rootCalls h xg xd) :
    ∃ h', Heap.Extends h h' ∧ HeapEqOrWrap rootCalls h' xg xd := by
  rcases hrel with heq | ⟨xsm, h', cs, hsub, ev⟩
  · exact ⟨h, Heap.Extends.refl h, heq⟩
  · match Obs.«KernelCheck::wrap_dom».obs ev with
    | .Let (ld12 := ld_l) .. =>
      have hv := Except.ok.inj (ld.symm.trans ld_l); simp [kexprEnum] at hv
    | .other_n0_n1 (ev_teknbelh := ev_wr) (hc_mhrqvtgu := hc) .. =>
      exact ⟨h, Heap.Extends.refl h, Or.inr ⟨_, _, _, fun cl hcl => hsub cl (mem_of_eq hc (by mro_call_mem)), ev_wr⟩⟩
    | .other_n0_other_n1_bind (ev_teknbelh := ev_wr) (ev_tyrbnlfr := ev_cw) .. =>
      exact (consume_wrapper_not_one_of_forall (loadValue_mono ev_wr.heap_extends ld) ev_cw).elim
    | .other_n0_other_other (he_vjzsmrqa := h01) .. =>
      exact absurd (Value.field.inj h01) one_ne_zero
    | .other_other_n1_bind (ev121 := ev_cw) .. =>
      exact (consume_wrapper_not_one_of_forall ld ev_cw).elim
    | .other_other_other (ev121 := ev_cw) (ev_sarmpwvb := ev_wr) (hc176 := hc) .. =>
      exact ⟨_, ev_cw.heap_extends,
        Or.inr ⟨_, _, _, fun cl hcl => hsub cl (mem_of_eq hc (by mro_call_mem)), ev_wr⟩⟩

private theorem heapAppConst_eq_of_heapEqOrWrap {rootCalls : List (Call F)} :
    ∀ {h : Heap F} {p₁ p₂ : SourceValue F} {a₁ a₂ : _root_.Address},
      HeapAppConst h p₁ a₁ → HeapAppConst h p₂ a₂ →
      HeapEqOrWrap rootCalls h p₁ p₂ → a₁ = a₂ := by
  intro h p₁ p₂ a₁ a₂ hac₁
  induction hac₁ generalizing p₂ with
  | @const p₁ xa₁ xus₁ da₁ ld₁ ra₁ =>
    intro hac₂ hrel
    have hconst_eq : ∀ {h' : Heap F} {cs : List (Call F)},
        ObsFn W "KernelCheck::kexpr_struct_eq" [p₁, p₂] h (.field 1) h' cs → ixAddr da₁ = a₂ := by
      intro h' cs ev
      match Obs.«KernelCheck::kexpr_struct_eq».obs ev with
      | .Const_Const_n1 (ld12 := ld12) (ld183 := ld183) (ev215 := ev215) .. =>
        have hv1 := Except.ok.inj (ld₁.symm.trans ld12)
        simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv1
        obtain ⟨rfl, rfl⟩ := hv1
        cases hac₂ with
        | app ld2 _ =>
          have hv2 := Except.ok.inj (ld2.symm.trans ld183); simp [kexprEnum] at hv2
        | const ld2 ra2 =>
          have hv2 := Except.ok.inj (ld2.symm.trans ld183)
          simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv2
          obtain ⟨rfl, rfl⟩ := hv2
          obtain ⟨hres, _⟩ := Lib.address_eq_spec ev215 ra₁ ra2
          by_contra hne
          have hda_ne : da₁ ≠ _ := fun h => hne (congrArg ixAddr h)
          rw [ite_eq_right hda_ne] at hres
          exact absurd (Value.field.inj hres) one_ne_zero
      | .Const_Const_other (he263 := he) .. | .Const_other (he270 := he) .. =>
        exact absurd (Value.field.inj he) one_ne_zero
      | .BVar_BVar_n0 (ld12 := ld12) .. | .BVar_BVar_other (ld12 := ld12) .. | .BVar_other (ld12 := ld12) ..
      | .Srt_Srt (ld12 := ld12) .. | .Srt_other (ld12 := ld12) ..
      | .App_App_n1 (ld12 := ld12) .. | .App_App_other (ld12 := ld12) .. | .App_other (ld12 := ld12) ..
      | .Lam_Lam (ld12 := ld12) .. | .Lam_other (ld12 := ld12) ..
      | .Forall_Forall (ld12 := ld12) .. | .Forall_other (ld12 := ld12) ..
      | .Let_Let_n1_n1 (ld12 := ld12) .. | .Let_Let_n1_other (ld12 := ld12) ..
      | .Let_Let_other (ld12 := ld12) .. | .Let_other (ld12 := ld12) ..
      | .Lit_Lit (ld12 := ld12) .. | .Lit_other (ld12 := ld12) ..
      | .Proj_Proj_n1_n0 (ld12 := ld12) .. | .Proj_Proj_n1_other (ld12 := ld12) ..
      | .Proj_Proj_other (ld12 := ld12) .. | .Proj_other (ld12 := ld12) .. =>
        have hv := Except.ok.inj (ld₁.symm.trans ld12); simp [kexprEnum] at hv
    rcases hrel with ⟨h', cs, _, ev⟩ | ⟨xsm, h', cs, _, ev⟩
    · exact hconst_eq ev
    · match Obs.«KernelCheck::wrap_rel».obs ev with
      | .other_other_other (ev765 := ev_eq) .. => exact hconst_eq ev_eq
      | .Let_Let_n1_n1 (ld12 := ld12) .. | .Let_Let_n1_other (ld12 := ld12) ..
      | .Let_Let_other (ld12 := ld12) .. | .Let_other (ld12 := ld12) ..
      | .other_other_App_App_n1 (ld242 := ld12) .. | .other_other_App_App_other (ld242 := ld12) ..
      | .other_other_App_other (ld242 := ld12) .. | .other_other_Lam_Lam (ld242 := ld12) ..
      | .other_other_Lam_other (ld242 := ld12) .. | .other_other_Forall_Forall (ld242 := ld12) ..
      | .other_other_Forall_other (ld242 := ld12) .. | .other_other_Proj_Proj_n1 (ld242 := ld12) ..
      | .other_other_Proj_Proj_other (ld242 := ld12) .. | .other_other_Proj_other (ld242 := ld12) .. =>
        have hv := Except.ok.inj (ld₁.symm.trans ld12); simp [kexprEnum] at hv
      | .other_Let (ld198 := ld198) .. =>
        cases hac₂ with
        | const ld2 _ | app ld2 _ =>
          have hv := Except.ok.inj (ld2.symm.trans ld198); simp [kexprEnum] at hv
  | @app p₁ fp₁ ap₁ a₁ ld₁ hac₁_f ih =>
    intro hac₂ hrel
    rcases hrel with ⟨h', cs, hsub, ev⟩ | ⟨xsm, h', cs, hsub, ev⟩
    · match Obs.«KernelCheck::kexpr_struct_eq».obs ev with
      | .App_App_n1 (x_fa := fa) (x_fb := fb) (ld12 := ld12) (ld301 := ld301) (ev333 := ev_f) (hc376 := hc) .. =>
        have hv1 := Except.ok.inj (ld₁.symm.trans ld12)
        simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv1
        obtain ⟨rfl, rfl⟩ := hv1
        cases hac₂ with
        | const ld2 _ =>
          have hv2 := Except.ok.inj (ld2.symm.trans ld301); simp [kexprEnum] at hv2
        | app ld2 hac₂_f =>
          have hv2 := Except.ok.inj (ld2.symm.trans ld301)
          simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv2
          obtain ⟨rfl, rfl⟩ := hv2
          exact ih hac₂_f (Or.inl ⟨_, _, fun cl hcl => hsub cl (mem_of_eq hc (by mro_call_mem)), ev_f⟩)
      | .App_App_other (he381 := he) .. | .App_other (he388 := he) .. =>
        exact absurd (Value.field.inj he) one_ne_zero
      | .BVar_BVar_n0 (ld12 := ld12) .. | .BVar_BVar_other (ld12 := ld12) .. | .BVar_other (ld12 := ld12) ..
      | .Srt_Srt (ld12 := ld12) .. | .Srt_other (ld12 := ld12) ..
      | .Const_Const_n1 (ld12 := ld12) .. | .Const_Const_other (ld12 := ld12) .. | .Const_other (ld12 := ld12) ..
      | .Lam_Lam (ld12 := ld12) .. | .Lam_other (ld12 := ld12) ..
      | .Forall_Forall (ld12 := ld12) .. | .Forall_other (ld12 := ld12) ..
      | .Let_Let_n1_n1 (ld12 := ld12) .. | .Let_Let_n1_other (ld12 := ld12) ..
      | .Let_Let_other (ld12 := ld12) .. | .Let_other (ld12 := ld12) ..
      | .Lit_Lit (ld12 := ld12) .. | .Lit_other (ld12 := ld12) ..
      | .Proj_Proj_n1_n0 (ld12 := ld12) .. | .Proj_Proj_n1_other (ld12 := ld12) ..
      | .Proj_Proj_other (ld12 := ld12) .. | .Proj_other (ld12 := ld12) .. =>
        have hv := Except.ok.inj (ld₁.symm.trans ld12); simp [kexprEnum] at hv
    · match Obs.«KernelCheck::wrap_rel».obs ev with
      | .other_other_App_App_n1 (x_f := fa) (x_f2 := fb) (ld242 := ld242) (ld271 := ld271)
          (ev303 := ev_f) (hc346 := hc) .. =>
        have hv1 := Except.ok.inj (ld₁.symm.trans ld242)
        simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv1
        obtain ⟨rfl, rfl⟩ := hv1
        cases hac₂ with
        | const ld2 _ =>
          have hv2 := Except.ok.inj (ld2.symm.trans ld271); simp [kexprEnum] at hv2
        | app ld2 hac₂_f =>
          have hv2 := Except.ok.inj (ld2.symm.trans ld271)
          simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv2
          obtain ⟨rfl, rfl⟩ := hv2
          exact ih hac₂_f (Or.inr ⟨_, _, _, fun cl hcl => hsub cl (mem_of_eq hc (by mro_call_mem)), ev_f⟩)
      | .other_other_App_App_other (he351 := he) .. | .other_other_App_other (he358 := he) .. =>
        exact absurd (Value.field.inj he) one_ne_zero
      | .other_other_other (cs763 := cs763) (ev765 := ev_eq) (hc782 := hc) .. =>
        match Obs.«KernelCheck::kexpr_struct_eq».obs ev_eq with
        | .App_App_n1 (x_fa := fa) (x_fb := fb) (ld12 := ld12) (ld301 := ld301) (ev333 := ev_f) (hc376 := hc2) .. =>
          have hv1 := Except.ok.inj (ld₁.symm.trans ld12)
          simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv1
          obtain ⟨rfl, rfl⟩ := hv1
          cases hac₂ with
          | const ld2 _ =>
            have hv2 := Except.ok.inj (ld2.symm.trans ld301); simp [kexprEnum] at hv2
          | app ld2 hac₂_f =>
            have hv2 := Except.ok.inj (ld2.symm.trans ld301)
            simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv2
            obtain ⟨rfl, rfl⟩ := hv2
            exact ih hac₂_f (Or.inl ⟨_, _, fun cl hcl =>
              hsub cl (mem_of_eq hc (by have hcl' : cl ∈ cs763 := mem_of_eq hc2 (by mro_call_mem); mro_call_mem)), ev_f⟩)
        | .App_App_other (he381 := he) .. | .App_other (he388 := he) .. =>
          exact absurd (Value.field.inj he) one_ne_zero
        | .BVar_BVar_n0 (ld12 := ld12) .. | .BVar_BVar_other (ld12 := ld12) .. | .BVar_other (ld12 := ld12) ..
        | .Srt_Srt (ld12 := ld12) .. | .Srt_other (ld12 := ld12) ..
        | .Const_Const_n1 (ld12 := ld12) .. | .Const_Const_other (ld12 := ld12) .. | .Const_other (ld12 := ld12) ..
        | .Lam_Lam (ld12 := ld12) .. | .Lam_other (ld12 := ld12) ..
        | .Forall_Forall (ld12 := ld12) .. | .Forall_other (ld12 := ld12) ..
        | .Let_Let_n1_n1 (ld12 := ld12) .. | .Let_Let_n1_other (ld12 := ld12) ..
        | .Let_Let_other (ld12 := ld12) .. | .Let_other (ld12 := ld12) ..
        | .Lit_Lit (ld12 := ld12) .. | .Lit_other (ld12 := ld12) ..
        | .Proj_Proj_n1_n0 (ld12 := ld12) .. | .Proj_Proj_n1_other (ld12 := ld12) ..
        | .Proj_Proj_other (ld12 := ld12) .. | .Proj_other (ld12 := ld12) .. =>
          have hv := Except.ok.inj (ld₁.symm.trans ld12); simp [kexprEnum] at hv
      | .Let_Let_n1_n1 (ld12 := ld12) .. | .Let_Let_n1_other (ld12 := ld12) ..
      | .Let_Let_other (ld12 := ld12) .. | .Let_other (ld12 := ld12) ..
      | .other_other_Lam_Lam (ld242 := ld12) .. | .other_other_Lam_other (ld242 := ld12) ..
      | .other_other_Forall_Forall (ld242 := ld12) .. | .other_other_Forall_other (ld242 := ld12) ..
      | .other_other_Proj_Proj_n1 (ld242 := ld12) .. | .other_other_Proj_Proj_other (ld242 := ld12) ..
      | .other_other_Proj_other (ld242 := ld12) .. =>
        have hv := Except.ok.inj (ld₁.symm.trans ld12); simp [kexprEnum] at hv
      | .other_Let (ld198 := ld198) .. =>
        cases hac₂ with
        | const ld2 _ | app ld2 _ =>
          have hv := Except.ok.inj (ld2.symm.trans ld198); simp [kexprEnum] at hv

private theorem heapMotiveCarrier_eq_of_heapDomRel {rootCalls : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore rootCalls E₀) (hH : LoadedReads.HashedRecordsStored rootCalls E₀)
    (hbd : Bounded rootCalls)
    {a₁ a₂ : _root_.Address} {ca₁ : Ixon.Constant} {pr₁ : Ixon.InductiveProj}
    (hcE : recordOf E₀ a₁ = some ca₁) (hi : ca₁.info = .iPrj pr₁) :
    ∀ {h : Heap F} {p₁ p₂ : SourceValue F},
      HeapMotiveCarrier h p₁ a₁ → HeapMotiveCarrier h p₂ a₂ →
      HeapDomRel rootCalls h p₁ p₂ → a₁ = a₂ := by
  suffices hgen : ∀ {h : Heap F} {p₁ : SourceValue F},
      HeapMotiveCarrier h p₁ a₁ →
      ∀ {h' : Heap F} {p₂ : SourceValue F}, Heap.Extends h h' →
        HeapMotiveCarrier h' p₂ a₂ → HeapDomRel rootCalls h' p₁ p₂ → a₁ = a₂ by
    intro h p₁ p₂ hmc₁ hmc₂ hrel
    exact hgen hmc₁ (Heap.Extends.refl h) hmc₂ hrel
  intro h p₁ hmc₁
  induction hmc₁ with
  | last ld₁ ldb₁ hne₁ hac₁ =>
    intro h' p₂ ext hmc₂ hrel
    obtain ⟨h1, ext1, heq1⟩ := heapDomRel_to_heapEqOrWrap_of_forall (loadValue_mono ext ld₁) hrel
    obtain ⟨dp₂, bp₂, lp₂, h_d, h_b, ext_d, ext_b, ld₂, hdom_d, hrel_b⟩ :=
      heapEqOrWrap_forall_step heq1 (loadValue_mono (ext.trans ext1) ld₁)
    obtain ⟨vb₂, ldb₂, hneb₂⟩ :=
      heapEqOrWrap_not_forall hrel_b (loadValue_mono (ext.trans (ext1.trans ext_b)) ldb₁) hne₁
    cases hmc₂ with
    | step ld₂' ldb₂' _ =>
      have hv := Except.ok.inj ((loadValue_mono ext1 ld₂').symm.trans ld₂)
      simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv
      obtain ⟨_, rfl, _⟩ := hv
      have hvb := Except.ok.inj ((loadValue_mono (ext1.trans ext_b) ldb₂').symm.trans ldb₂)
      exact (hneb₂ _ _ _ hvb.symm).elim
    | last ld₂' _ _ hac₂ =>
      have hv := Except.ok.inj ((loadValue_mono ext1 ld₂').symm.trans ld₂)
      simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv
      obtain ⟨rfl, _, _⟩ := hv
      have hac₁_d := hac₁.mono (ext.trans (ext1.trans ext_d))
      have hac₂_d := hac₂.mono (ext1.trans ext_d)
      rcases hdom_d with heq_d | ⟨xsm, h_w, cs_w, hsub_w, ev_wd⟩
      · exact heapAppConst_eq_of_heapEqOrWrap hac₁_d hac₂_d heq_d
      · match Obs.«KernelCheck::wrap_dom».obs ev_wd with
        | .Let (ld12 := ld_l) .. =>
          cases hac₁_d with
          | const ld0 _ | app ld0 _ =>
            have hv0 := Except.ok.inj (ld0.symm.trans ld_l); simp [kexprEnum] at hv0
        | .other_n0_n1 (ev_teknbelh := ev_wr) (hc_mhrqvtgu := hc) .. =>
          exact heapAppConst_eq_of_heapEqOrWrap hac₁_d hac₂_d
            (Or.inr ⟨_, _, _, fun cl hcl => hsub_w cl (mem_of_eq hc (by mro_call_mem)), ev_wr⟩)
        | .other_n0_other_n1_bind (ev_teknbelh := ev_wr) (ev_tyrbnlfr := ev_cw) (hc_uuoaavue := hc) .. =>
          exact (consume_wrapper_not_one_of_iprj hS hH hbd hcE hi
            (fun cl hcl => hsub_w cl (mem_of_eq hc (by mro_call_mem)))
            (hac₁_d.mono ev_wr.heap_extends) ev_cw).elim
        | .other_n0_other_other (he_vjzsmrqa := h01) .. =>
          exact absurd (Value.field.inj h01) one_ne_zero
        | .other_other_n1_bind (ev121 := ev_cw) (hc170 := hc) .. =>
          exact (consume_wrapper_not_one_of_iprj hS hH hbd hcE hi
            (fun cl hcl => hsub_w cl (mem_of_eq hc (by mro_call_mem))) hac₁_d ev_cw).elim
        | .other_other_other (ev121 := ev_cw) (ev_sarmpwvb := ev_wr) (hc176 := hc) .. =>
          exact heapAppConst_eq_of_heapEqOrWrap (hac₁_d.mono ev_cw.heap_extends)
            (hac₂_d.mono ev_cw.heap_extends)
            (Or.inr ⟨_, _, _, fun cl hcl => hsub_w cl (mem_of_eq hc (by mro_call_mem)), ev_wr⟩)
  | step ld₁ ldb₁ hmc₁' ih =>
    intro h' p₂ ext hmc₂ hrel
    obtain ⟨h1, ext1, heq1⟩ := heapDomRel_to_heapEqOrWrap_of_forall (loadValue_mono ext ld₁) hrel
    obtain ⟨dp₂, bp₂, lp₂, _, h_b, _, ext_b, ld₂, _, hrel_b⟩ :=
      heapEqOrWrap_forall_step heq1 (loadValue_mono (ext.trans ext1) ld₁)
    obtain ⟨_, _, _, _, _, _, _, ldb₂, _, _⟩ :=
      heapEqOrWrap_forall_step hrel_b (loadValue_mono (ext.trans (ext1.trans ext_b)) ldb₁)
    cases hmc₂ with
    | last ld₂' ldb₂' hne₂' _ =>
      have hv := Except.ok.inj ((loadValue_mono ext1 ld₂').symm.trans ld₂)
      simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv
      obtain ⟨_, rfl, _⟩ := hv
      have hvb := Except.ok.inj ((loadValue_mono (ext1.trans ext_b) ldb₂').symm.trans ldb₂)
      exact (hne₂' _ _ _ hvb).elim
    | step ld₂' _ hmc₂' =>
      have hv := Except.ok.inj ((loadValue_mono ext1 ld₂').symm.trans ld₂)
      simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv
      obtain ⟨_, rfl, _⟩ := hv
      exact ih hcE (ext.trans (ext1.trans ext_b)) (hmc₂'.mono (ext1.trans ext_b)) (Or.inl hrel_b)

/-! ### Heap-level motive-0 shape of `build_rec_type` (for `prim = B` before `FlatEntryParamsOk`) -/

private theorem build_major_params_heapAppConst {addr : _root_.Address} :
    ∀ {xh xn xd xi r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      HeapAppConst h xh addr →
      ObsFn W "KernelCheck::build_major_params" [xh, xn, xd, xi] h r h' cs →
      HeapAppConst h' r addr := by
  have hgen : ∀ (fname : String) (args : List (SourceValue F)) (h : Heap F)
      (r : SourceValue F) (h' : Heap F) (cs : List (Call F)),
      ObsFn W fname args h r h' cs → fname = "KernelCheck::build_major_params" →
      ∀ xh xn xd xi, args = [xh, xn, xd, xi] → HeapAppConst h xh addr → HeapAppConst h' r addr :=
    ObsFn.strong_induction (world := W)
      (fun fname args h r h' _ => fname = "KernelCheck::build_major_params" →
        ∀ xh xn xd xi, args = [xh, xn, xd, xi] → HeapAppConst h xh addr → HeapAppConst h' r addr)
      (fun fname args h r h' cs ev ih hfn xh xn xd xi hargs hac => by
        subst hfn hargs
        rcases Obs.«KernelCheck::build_major_params».obs ev with
          ⟨_, rfl, rfl, -⟩ |
          ⟨_, m33, _, _, _, cs84, _, m92, _, _, hm43, _, _, _, hm100, _, ev86, hc⟩
        · exact hac
        · have ext1 : Heap.Extends h m33 := by rw [hm43]; exact Heap.Extends.snoc _ _
          have ext2 : Heap.Extends m33 m92 := by rw [hm100]; exact Heap.Extends.snoc _ _
          have hac_app : HeapAppConst m92 (.ptr (.enum kexprEnum) m33.length) addr :=
            .app (ap := .ptr (.enum kexprEnum) h.length) (by rw [hm100]; simp [loadValue])
              (hac.mono (ext1.trans ext2))
          exact ih _ _ _ _ _ _ (by rw [hc]; simp) ev86 rfl _ _ _ _ rfl hac_app)
  intro xh xn xd xi r h h' cs hac ev
  exact hgen _ _ _ _ _ _ ev rfl xh xn xd xi rfl hac

private theorem build_major_indices_heapAppConst {addr : _root_.Address} :
    ∀ {xh xn xi r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      HeapAppConst h xh addr →
      ObsFn W "KernelCheck::build_major_indices" [xh, xn, xi] h r h' cs →
      HeapAppConst h' r addr := by
  have hgen : ∀ (fname : String) (args : List (SourceValue F)) (h : Heap F)
      (r : SourceValue F) (h' : Heap F) (cs : List (Call F)),
      ObsFn W fname args h r h' cs → fname = "KernelCheck::build_major_indices" →
      ∀ xh xn xi, args = [xh, xn, xi] → HeapAppConst h xh addr → HeapAppConst h' r addr :=
    ObsFn.strong_induction (world := W)
      (fun fname args h r h' _ => fname = "KernelCheck::build_major_indices" →
        ∀ xh xn xi, args = [xh, xn, xi] → HeapAppConst h xh addr → HeapAppConst h' r addr)
      (fun fname args h r h' cs ev ih hfn xh xn xi hargs hac => by
        subst hfn hargs
        rcases Obs.«KernelCheck::build_major_indices».obs ev with
          ⟨_, rfl, rfl, -⟩ |
          ⟨_, m33, _, _, cs75, _, m82, _, _, hm43, _, _, hm90, _, ev77, hc⟩
        · exact hac
        · have ext1 : Heap.Extends h m33 := by rw [hm43]; exact Heap.Extends.snoc _ _
          have ext2 : Heap.Extends m33 m82 := by rw [hm90]; exact Heap.Extends.snoc _ _
          have hac_app : HeapAppConst m82 (.ptr (.enum kexprEnum) m33.length) addr :=
            .app (ap := .ptr (.enum kexprEnum) h.length) (by rw [hm90]; simp [loadValue])
              (hac.mono (ext1.trans ext2))
          exact ih _ _ _ _ _ _ (by rw [hc]; simp) ev77 rfl _ _ _ rfl hac_app)
  intro xh xn xi r h h' cs hac ev
  exact hgen _ _ _ _ _ _ ev rfl xh xn xi rfl hac

private theorem heapMotiveCarrier_is_forall {h : Heap F} {p : SourceValue F} {addr : _root_.Address}
    (hmc : HeapMotiveCarrier h p addr) :
    ∃ dp bp lp, loadValue h p = .ok (.construct kexprEnum "Forall" [dp, bp, lp]) := by
  cases hmc with
  | last ld _ _ _ => exact ⟨_, _, _, ld⟩
  | step ld _ _ => exact ⟨_, _, _, ld⟩

private theorem wrap_foralls_heapMotiveCarrier {addr : _root_.Address} :
    ∀ (m : Nat) {xb xds xdl r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      RepList kexprListEnum (fun _ (_ : Unit) _ => True) h (List.replicate m ()) xds →
      HeapMotiveCarrier h xb addr →
      ObsFn W "KernelCheck::wrap_foralls" [xb, xds, xdl] h r h' cs →
      HeapMotiveCarrier h' r addr := by
  intro m
  induction m with
  | zero =>
    intro xb xds xdl r h h' cs hds hmc ev
    rcases Obs.«KernelCheck::wrap_foralls».obs ev with
      ⟨_, rfl, rfl, -⟩ | ⟨_, _, _, _, _, ld, -, -, -, -⟩
    · exact hmc
    · obtain ⟨_, _, hcons, -, -⟩ := Core.RepList.cons_of_load hds ld; cases hcons
  | succ m ih =>
    intro xb xds xdl r h h' cs hds hmc ev
    rcases Obs.«KernelCheck::wrap_foralls».obs ev with
      ⟨ld, -, -, -⟩ | ⟨x_dom, x_rest, v, m1, cs', ld, rfl, rfl, ev', -⟩
    · cases Core.RepList.nil_of_load hds ld
    · obtain ⟨_, _, hcons, _, hrest⟩ := Core.RepList.cons_of_load hds ld
      simp only [List.replicate_succ, List.cons.injEq] at hcons
      obtain ⟨_, rfl⟩ := hcons
      have hmc_v := ih hrest hmc ev'
      obtain ⟨dp, bp, lp, ldv⟩ := heapMotiveCarrier_is_forall hmc_v
      have ext' : Heap.Extends m1 (m1 ++ [.construct kexprEnum "Forall" [x_dom, v, xdl]]) :=
        Heap.Extends.snoc _ _
      exact .step (dp := x_dom) (lp := xdl) (by simp [loadValue])
        (loadValue_mono ext' ldv) (hmc_v.mono ext')

private theorem wrap_foralls_heapForalls :
    ∀ (m : Nat) {xb xds xdl r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      RepList kexprListEnum (fun _ (_ : Unit) _ => True) h (List.replicate m ()) xds →
      ObsFn W "KernelCheck::wrap_foralls" [xb, xds, xdl] h r h' cs →
      HeapForalls h' m r xb ∧
        (∀ m', m = m' + 1 → ∀ xd0 xrest,
          loadValue h xds = .ok (.construct kexprListEnum "Cons" [xd0, xrest]) →
          ∃ bp, loadValue h' r = .ok (.construct kexprEnum "Forall" [xd0, bp, xdl])) := by
  intro m
  induction m with
  | zero =>
    intro xb xds xdl r h h' cs hds ev
    rcases Obs.«KernelCheck::wrap_foralls».obs ev with
      ⟨_, rfl, rfl, -⟩ | ⟨_, _, _, _, _, ld, -, -, -, -⟩
    · exact ⟨.zero _, fun _ hm => by omega⟩
    · obtain ⟨_, _, hcons, -, -⟩ := Core.RepList.cons_of_load hds ld; cases hcons
  | succ m ih =>
    intro xb xds xdl r h h' cs hds ev
    rcases Obs.«KernelCheck::wrap_foralls».obs ev with
      ⟨ld, -, -, -⟩ | ⟨x_dom, x_rest, v, m1, cs', ld, rfl, rfl, ev', -⟩
    · cases Core.RepList.nil_of_load hds ld
    · obtain ⟨_, _, hcons, _, hrest⟩ := Core.RepList.cons_of_load hds ld
      simp only [List.replicate_succ, List.cons.injEq] at hcons
      obtain ⟨_, rfl⟩ := hcons
      obtain ⟨hf_v, _⟩ := ih hrest ev'
      have ext' : Heap.Extends m1 (m1 ++ [.construct kexprEnum "Forall" [x_dom, v, xdl]]) :=
        Heap.Extends.snoc _ _
      refine ⟨.succ (dp := x_dom) (lp := xdl) (by simp [loadValue]) (hf_v.mono ext'),
        fun m' _ xd0 xrest ld_hd => ?_⟩
      have hv := Except.ok.inj (ld.symm.trans ld_hd)
      simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv
      obtain ⟨rfl, _⟩ := hv
      exact ⟨v, by simp [loadValue]⟩

private theorem collect_n_doms_whnf_rawLen :
    ∀ (n : Nat) {xrc xty xtys xl xa : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      n < 9223372036854775808 →
      ObsFn W "KernelCheck::collect_n_doms_whnf" [xrc, xty, .field (n : F), xtys]
        h (.tuple [xl, xa]) h' cs →
      ∃ m ≤ n, RepList kexprListEnum (fun _ (_ : Unit) _ => True) h' (List.replicate m ()) xl := by
  intro n
  induction n with
  | zero =>
    intro xrc xty xtys xl xa h h' cs _ ev
    rcases Obs.«KernelCheck::collect_n_doms_whnf».obs ev with
      ⟨_, _, hres, hm, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hne, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hne, -⟩ | ⟨_, _, _, _, _, _, hne, -⟩
    · subst hm
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, _⟩ := hres
      exact ⟨0, Nat.le_refl 0, Lib.rep_store_nil h⟩
    all_goals exact (hne (by simp)).elim
  | succ n ih =>
    intro xrc xty xtys xl xa h h' cs hn ev
    rcases Obs.«KernelCheck::collect_n_doms_whnf».obs ev with
      ⟨_, hv, -, -, -, -⟩ |
      ⟨x_dom, _, _, m8, _, _, m13, x_rest, x_after, m18, _, _, op, hm1, ev1, hres, hm2, rfl, -⟩ |
      ⟨_, m2, _, _, x_dom, _, _, m28, _, _, m33, x_rest, x_after, m38, _, _, _, _, _, op, hm1,
        ev1, hres, hm2, rfl, -⟩ |
      ⟨_, _, m2, _, _, _, _, _, _, _, _, _, hres, hm, rfl, -⟩
    · exact absurd (field_natCast_eq_zero (by omega) hv) (by omega)
    · subst hm1 hm2
      obtain rfl := binop_sub_one_nat (by omega) op
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, _⟩ := hres
      obtain ⟨m, hm_le, hrep⟩ := ih (by omega) (by simpa using ev1)
      exact ⟨m + 1, Nat.succ_le_succ hm_le,
        Lib.rep_store_cons (fun _ _ _ _ _ t => t) trivial hrep⟩
    · subst hm1 hm2
      obtain rfl := binop_sub_one_nat (by omega) op
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, _⟩ := hres
      obtain ⟨m, hm_le, hrep⟩ := ih (by omega) (by simpa using ev1)
      exact ⟨m + 1, Nat.succ_le_succ hm_le,
        Lib.rep_store_cons (fun _ _ _ _ _ t => t) trivial hrep⟩
    · subst hm
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, _⟩ := hres
      exact ⟨0, Nat.zero_le _, Lib.rep_store_nil m2⟩

private theorem collect_index_doms_rawLen :
    ∀ (n : Nat) {xrc xty xtys r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      n < 9223372036854775808 →
      ObsFn W "KernelCheck::collect_index_doms" [xrc, xty, .field (n : F), xtys] h r h' cs →
      ∃ m ≤ n, RepList kexprListEnum (fun _ (_ : Unit) _ => True) h' (List.replicate m ()) r := by
  intro n
  induction n with
  | zero =>
    intro xrc xty xtys r h h' cs _ ev
    rcases Obs.«KernelCheck::collect_index_doms».obs ev with
      ⟨_, rfl, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, hne, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, hne, -⟩ | ⟨_, _, _, _, _, hne, -⟩
    · exact ⟨0, Nat.le_refl 0, Lib.rep_store_nil h⟩
    all_goals exact (hne (by simp)).elim
  | succ n ih =>
    intro xrc xty xtys r h h' cs hn ev
    rcases Obs.«KernelCheck::collect_index_doms».obs ev with
      ⟨hv, -, -, -⟩ |
      ⟨x_dom, _, _, _, m8, _, _, _, _, _, rfl, rfl, op, hm, ev1, -⟩ |
      ⟨_, m1, _, _, x_dom, _, _, _, m24, _, _, _, _, _, _, _, _, rfl, rfl, op, hm, ev1, -⟩ |
      ⟨_, _, m1, _, _, _, _, _, _, _, _, rfl, rfl, -⟩
    · exact absurd (field_natCast_eq_zero (by omega) hv) (by omega)
    · subst hm
      obtain rfl := binop_sub_one_nat (by omega) op
      obtain ⟨m, hm_le, hrep⟩ := ih (by omega) (by simpa using ev1)
      exact ⟨m + 1, Nat.succ_le_succ hm_le,
        Lib.rep_store_cons (fun _ _ _ _ _ t => t) trivial hrep⟩
    · subst hm
      obtain rfl := binop_sub_one_nat (by omega) op
      obtain ⟨m, hm_le, hrep⟩ := ih (by omega) (by simpa using ev1)
      exact ⟨m + 1, Nat.succ_le_succ hm_le,
        Lib.rep_store_cons (fun _ _ _ _ _ t => t) trivial hrep⟩
    · exact ⟨0, Nat.zero_le _, Lib.rep_store_nil m1⟩

private theorem list_lift_indices_rawLen :
    ∀ (m : Nat) {xds xs xi r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      RepList kexprListEnum (fun _ (_ : Unit) _ => True) h (List.replicate m ()) xds →
      ObsFn W "KernelCheck::list_lift_indices" [xds, xs, xi] h r h' cs →
      RepList kexprListEnum (fun _ (_ : Unit) _ => True) h' (List.replicate m ()) r := by
  intro m
  induction m with
  | zero =>
    intro xds xs xi r h h' cs hds ev
    rcases Obs.«KernelCheck::list_lift_indices».obs ev with
      ⟨_, rfl, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, ld, -⟩
    · exact Lib.rep_store_nil h
    · obtain ⟨_, _, hcons, -, -⟩ := Core.RepList.cons_of_load hds ld; cases hcons
  | succ m ih =>
    intro xds xs xi r h h' cs hds ev
    rcases Obs.«KernelCheck::list_lift_indices».obs ev with
      ⟨ld, -, -, -⟩ | ⟨_, _, _, _, _, _, _, _, _, ld, rfl, rfl, ev67, _, ev103, -⟩
    · cases Core.RepList.nil_of_load hds ld
    · obtain ⟨_, _, hcons, _, hrest⟩ := Core.RepList.cons_of_load hds ld
      simp only [List.replicate_succ, List.cons.injEq] at hcons
      obtain ⟨_, rfl⟩ := hcons
      have hrest' := ih (repList_heapMono₂ kexprListEnum (fun _ _ _ _ _ t => t) ev67.heap_extends hrest) ev103
      exact Lib.rep_store_cons (fun _ _ _ _ _ t => t) trivial hrest'

private theorem build_all_motives_walk_rawLen_m0 {rootCalls : List (Call F)}
    {t : Ix.Kernel.RoleTable} {E₀ R : Ixon.Env}
    (ht : t.check = .ok ()) (hwf : t.wf = true)
    (hS : LoadedReads.RunStore rootCalls E₀) (hH : LoadedReads.HashedRecordsStored rootCalls E₀)
    (hbd : Bounded rootCalls)
    (hRagree : ∀ y c c', recordOf R y = some c → recordOf E₀ y = some c' → c = c')
    (hcl : UsedClosed R) (hlv : StoreLevelsOk t E₀ (Held R)) :
    ∀ (es : List FlatEntry) {xrc xflat xelim xnrp xj xpt r : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)},
      (∀ cl ∈ cs, cl ∈ rootCalls) →
      RepList flatListEnum (FlatEntryRepExact (Core.keyOf t)) h es xflat →
      (∀ e ∈ es, Held R e.addr ∧ ∃ info, indDataAt t E₀ e.addr = some (some info)) →
      ObsFn W "KernelCheck::build_all_motives_walk" [xrc, xflat, xelim, xnrp, xj, xpt] h r h' cs →
      RepList kexprListEnum (fun _ (_ : Unit) _ => True) h' (List.replicate es.length ()) r ∧
        (∀ e0 rest, es = e0 :: rest → e0.aux = false → xj = .field 0 →
          ∃ xd0 xrest,
            loadValue h' r = .ok (.construct kexprListEnum "Cons" [xd0, xrest]) ∧
            HeapMotiveCarrier h' xd0 e0.addr) := by
  have hIA : IndAnswers rootCalls (Held R) (Core.keyOf t) (ReconView.ofStore t E₀) :=
    indAnswers_ofStore ht hwf hS hH hbd hRagree hcl hlv
  intro es
  induction es with
  | nil =>
    intro xrc xflat xelim xnrp xj xpt r h h' cs _ hes _ ev
    match Obs.«KernelCheck::build_all_motives_walk».obs ev with
    | .Nil (he24 := hr0) (hm23 := hm0) .. =>
      cases hr0; cases hm0
      exact ⟨Lib.rep_store_nil h, fun _ _ hc => by cases hc⟩
    | .Cons_Induct (ld12 := ld) .. | .Cons_other (ld12 := ld) .. =>
      obtain ⟨_, _, hcons, -, -⟩ := Core.RepList.cons_of_load hes ld; cases hcons
  | cons e rest ih =>
    intro xrc xflat xelim xnrp xj xpt r h h' cs hsub hes hall ev
    have sub : ∀ {cs' : List (Call F)}, (∀ cl ∈ cs', cl ∈ cs) → ∀ cl ∈ cs', cl ∈ rootCalls :=
      fun hs cl hcl' => hsub cl (hs cl hcl')
    match Obs.«KernelCheck::build_all_motives_walk».obs ev with
    | .Nil (ld12 := ld) .. => cases Core.RepList.nil_of_load hes ld
    | .Cons_other (x_member_addr := xa) (m83 := m1) (p90 := pci) (cs96 := cs1)
        (ld12 := ld) (ev98 := evci) (ld92 := ldci) (hne393 := hne) (hc451 := hcs) .. =>
      obtain ⟨e', _, h1, he', -⟩ := Core.RepList.cons_of_load hes ld
      injection h1 with h1e _; subst h1e
      obtain ⟨_, _, _, ae, htup, rae, hae, -, -⟩ := he'
      injection htup with hl; injection hl with hxa _; subst hxa
      obtain ⟨hSe, ⟨_, hinfo0⟩⟩ := hall e List.mem_cons_self
      rw [← hae] at hSe hinfo0
      obtain ⟨-, hOther⟩ := hIA (sub fun cl hcl' => by rw [hcs]; simp [hcl']) hSe rae evci ldci
      have hnone := hOther hne
      change indDataAt t E₀ (ixAddr ae) = some none at hnone
      rw [hinfo0] at hnone; cases hnone
    | .Cons_Induct (x_rest := xrest) (x_member_addr := xa) (x_is_aux := xaux)
        (x_spec_params := xsp) (x_occ_us := xus) (m83 := m1) (p90 := pci) (cs96 := cs1)
        (x_m_ind_ty := xty) (x_m_own_params := xnp) (x_m_n_indices := xni)
        (v168 := vmt) (m169 := m2) (cs179 := cs2) (v270 := vmtL) (m271 := m3) (cs281 := cs3)
        (v316 := vrest) (m325 := m4) (cs333 := cs4) (v340 := vj1)
        (ld12 := ld) (ev98 := evci) (ld92 := ldci) (ev181 := evmt) (ev283 := evlift)
        (he311 := hr0) (hm310 := hm0) (ev335 := evrec) (hc392 := hcs) .. =>
      cases hr0; cases hm0
      obtain ⟨e', rest', h1, he', hrest⟩ := Core.RepList.cons_of_load hes ld
      injection h1 with h1e h1r; subst h1e h1r
      obtain ⟨xa', xsp', xus', ae, htup, rae, hae, -, -⟩ := he'
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htup
      obtain ⟨rfl, rfl, rfl, rfl⟩ := htup
      obtain ⟨hSe, -⟩ := hall e List.mem_cons_self
      have hSe' : Held R (ixAddr ae) := hae ▸ hSe
      obtain ⟨hInd, -⟩ := hIA (sub fun cl hcl' => by rw [hcs]; simp [hcl']) hSe' rae evci ldci
      obtain ⟨info, _, _, -, -, hni56, -, -, -, -, -, -, -, hniEq, -⟩ := hInd _ _ _ _ _ _ _ _ rfl
      subst hniEq
      have ext03 := evci.heap_extends.trans (evmt.heap_extends.trans evlift.heap_extends)
      obtain ⟨hrep_rest, _⟩ := ih (sub fun cl hcl' => by rw [hcs]; simp [hcl'])
        (flatList_mono ext03 hrest) (fun x hx => hall x (List.mem_cons_of_mem _ hx)) evrec
      refine ⟨Lib.rep_store_cons (fun _ _ _ _ _ t => t) trivial hrep_rest,
        fun e0 rest0 hcons he0_aux hxj0 => ?_⟩
      injection hcons with he0_eq _; subst he0_eq hxj0
      -- `expr_lift` at shift `0` is identity (`vmtL = vmt`)
      have hmtL_eq : vmtL = vmt ∧ m3 = m2 := by
        match Obs.«KernelSubst::expr_lift».obs evlift with
        | .n0 (he16 := hr1) (he17 := hm1) .. => exact ⟨hr1, hm1⟩
        | .other_n0 (hne19 := hne) .. | .other_n1_BVar (hne19 := hne) ..
        | .other_n1_App (hne19 := hne) .. | .other_n1_Lam (hne19 := hne) ..
        | .other_n1_Forall (hne19 := hne) .. | .other_n1_Let (hne19 := hne) ..
        | .other_n1_Proj (hne19 := hne) .. | .other_n1_other (hne19 := hne) .. =>
          exact (hne rfl).elim
      obtain ⟨rfl, rfl⟩ := hmtL_eq
      -- Unpack `build_motive_type_flat` for `e0.aux = false`
      have hmc_vmt : HeapMotiveCarrier m3 vmtL (ixAddr ae) := by
        match Obs.«KernelCheck::build_motive_type_flat».obs evmt with
        | .run (m2 := mm1) (m32 := mm2) (v92 := vidxD) (m93 := mm3) (m139 := mm4)
            (v169 := vargs) (m170 := mm5) (v223 := vmaj) (m224 := mm6)
            (m261 := mm7) (m284 := mm9) (m300 := mm8) (m313 := mm10)
            (ev14 := evinst) (ev44 := evpeel) (ev105 := evidx) (hm149 := hm4)
            (ev182 := evma) (ev236 := evmi) (hm271 := hm7) (hm294 := hm9)
            (hm308 := hm8) (hm323 := hm10) (ev356 := evwrap) .. =>
          obtain ⟨lenI, _, hidxU⟩ := collect_index_doms_rawLen info.ni (by omega) evidx
          have ext04 : Heap.Extends m1 mm4 :=
            evinst.heap_extends.trans (evpeel.heap_extends.trans
              (evidx.heap_extends.trans (by rw [hm4]; exact Heap.Extends.snoc _ _)))
          have hac_hd : HeapAppConst mm4 (.ptr (.enum kexprEnum) mm3.length) (ixAddr ae) :=
            .const (xus := xus) (by rw [hm4]; simp [loadValue])
              (Bytes.repAddressRef_heapMono₂ addrTy (evci.heap_extends.trans ext04) rae)
          have hac_args : HeapAppConst mm5 vargs (ixAddr ae) := by
            match Obs.«KernelCheck::build_major_args_for_member».obs evma with
            | .n0 (ev20 := evp) .. => exact build_major_params_heapAppConst hac_hd evp
            | .other (hne53 := hne) .. => exact (hne (by simp [auxVal, he0_aux])).elim
          have hac_maj : HeapAppConst mm6 vmaj (ixAddr ae) :=
            build_major_indices_heapAppConst hac_args evmi
          have ext67 : Heap.Extends mm6 mm7 := by rw [hm7]; exact Heap.Extends.snoc _ _
          have ext78 : Heap.Extends mm7 mm8 := by rw [hm8]; exact Heap.Extends.snoc _ _
          have ext89 : Heap.Extends mm8 mm9 := by rw [hm9]; exact Heap.Extends.snoc _ _
          have ext9_10 : Heap.Extends mm9 mm10 := by rw [hm10]; exact Heap.Extends.snoc _ _
          have ext6_10 := ext67.trans (ext78.trans (ext89.trans ext9_10))
          have hmc_body : HeapMotiveCarrier mm10 (.ptr (.enum kexprEnum) mm9.length) (ixAddr ae) :=
            .last (dp := vmaj) (bp := .ptr (.enum kexprEnum) mm6.length)
              (lp := .ptr (.enum klevelEnum) mm8.length)
              (v := .construct kexprEnum "Srt" [xelim])
              (by rw [hm10]; simp [loadValue])
              (loadValue_mono (ext78.trans (ext89.trans ext9_10)) (by rw [hm7]; simp [loadValue]))
              (fun d b l he => by simp [kexprEnum] at he)
              (hac_maj.mono ext6_10)
          have ext3_10 : Heap.Extends mm3 mm10 :=
            (by rw [hm4]; exact Heap.Extends.snoc _ _ : Heap.Extends mm3 mm4).trans
              (evma.heap_extends.trans (evmi.heap_extends.trans ext6_10))
          exact wrap_foralls_heapMotiveCarrier lenI
            (repList_heapMono₂ kexprListEnum (fun _ _ _ _ _ t => t) ext3_10 hidxU) hmc_body evwrap
      have ext_m3_end : Heap.Extends m3 (m4 ++ [.construct kexprListEnum "Cons" [vmtL, vrest]]) :=
        evrec.heap_extends.trans (Heap.Extends.snoc _ _)
      refine ⟨vmtL, vrest, by simp [loadValue], hae ▸ hmc_vmt.mono ext_m3_end⟩

/-- Heap-level shape of `KernelCheck::build_rec_type` at motive 0 (before `FlatEntryParamsOk`
is known), sufficient to pin `prim = B` via `heapForalls_eq_count` + `heapMotiveCarrier_eq_of_heapDomRel`. -/
private theorem build_rec_type_motive0_shape {rootCalls : List (Call F)}
    {t : Ix.Kernel.RoleTable} {E₀ R : Ixon.Env}
    (ht : t.check = .ok ()) (hwf : t.wf = true)
    (hS : LoadedReads.RunStore rootCalls E₀) (hH : LoadedReads.HashedRecordsStored rootCalls E₀)
    (hbd : Bounded rootCalls)
    (hRagree : ∀ y c c', recordOf R y = some c → recordOf E₀ y = some c' → c = c')
    (hcl : UsedClosed R) (hlv : StoreLevelsOk t E₀ (Held R))
    {es : List FlatEntry} {e0 : FlatEntry} {nP nI : Nat}
    {xrc xity xindnl xelim xoff xflat xfop xk r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hnP : nP < 72057594037927936) (hnI : nI < 72057594037927936)
    (he0 : es[0]? = some e0) (he0_aux : e0.aux = false)
    (hsub : ∀ cl ∈ cs, cl ∈ rootCalls)
    (hes : RepList flatListEnum (FlatEntryRepExact (Core.keyOf t)) h es xflat)
    (hall : ∀ e ∈ es, Held R e.addr ∧ ∃ info, indDataAt t E₀ e.addr = some (some info))
    (ev : ObsFn W "KernelCheck::build_rec_type"
      [xrc, xity, xindnl, .field (nP : F), .field (nI : F),
        xelim, xoff, xflat, xfop, xk] h r h' cs) :
    ∃ (lenP lenI tot : Nat) (q_concl v_concl q_m0 xd0 bp0 lp0 : SourceValue F),
      lenP ≤ nP ∧ lenI ≤ nI ∧
      flatTotalCtors (ReconView.ofStore t E₀) es = some tot ∧ tot < 2 ^ 39 ∧
      HeapForalls h' (lenP + es.length + tot + lenI + 1) r q_concl ∧
      loadValue h' q_concl = .ok v_concl ∧
      (∀ d b l, v_concl ≠ .construct kexprEnum "Forall" [d, b, l]) ∧
      HeapForalls h' lenP r q_m0 ∧
      loadValue h' q_m0 = .ok (.construct kexprEnum "Forall" [xd0, bp0, lp0]) ∧
      HeapMotiveCarrier h' xd0 e0.addr := by
  have sub : ∀ {cs' : List (Call F)}, (∀ cl ∈ cs', cl ∈ cs) → ∀ cl ∈ cs', cl ∈ rootCalls :=
    fun hs cl hcl' => hsub cl (hs cl hcl')
  have hI : IndAnswers rootCalls (Held R) (Core.keyOf t) (ReconView.ofStore t E₀) :=
    indAnswers_ofStore ht hwf hS hH hbd hRagree hcl hlv
  match Obs.«KernelCheck::build_rec_type».obs ev with
  | .other (m2 := m1) (cs13 := cs1) (x_prim_addr := xpa) (x__pia := xpia)
      (x__pisp := xpisp) (x__piou := xpiou) (m58 := m2) (p66 := pci) (cs72 := cs2)
      (ev15 := evfma) (ev74 := evci) (ld68 := ldci) (hne238 := hne) (hc344 := hc) .. =>
    have evfma' : ObsFn W "KernelCheck::flat_member_at" [xflat, .field ((0 : Nat) : F)]
        h (.tuple [xpa, xpia, xpisp, xpiou]) m1 cs1 := by simpa using evfma
    have h0lt : 0 < es.length := (List.getElem?_eq_some_iff.mp he0).1
    obtain ⟨hm1, e0', he0', hrep0⟩ := flat_member_at_spec es 0 h0lt (by decide) evfma' hes
    subst m1
    have heq := Option.some.inj (he0'.symm.trans he0); subst e0'
    obtain ⟨_, _, _, pa, htup, rpa, hpa, -, -⟩ := hrep0
    injection htup with hl; injection hl with h1 _; subst h1
    obtain ⟨hSe0, ⟨_, hinfo0⟩⟩ := hall e0 (List.mem_of_getElem? he0)
    rw [← hpa] at hSe0 hinfo0
    obtain ⟨-, hOther⟩ := hI (sub fun c hc' => by rw [hc]; simp [hc']) hSe0 rpa evci ldci
    have hnone := hOther hne
    change indDataAt t E₀ (ixAddr pa) = some none at hnone
    rw [hinfo0] at hnone; cases hnone
  | .Induct (cs138 := cs3) (ev15 := evfma) (ev74 := evci) (ev140 := evfrom) (hc237 := hc_top) .. =>
    have ext_top : Heap.Extends h _ := evfma.heap_extends.trans evci.heap_extends
    have hes_top := flatList_mono ext_top hes
    have hsub_from : ∀ cl ∈ cs3, cl ∈ rootCalls := sub fun c hc' => by rw [hc_top]; simp [hc']
    match Obs.«KernelCheck::build_rec_type_from».obs evfrom with
    | .run (m2 := m1) (cs12 := cs1) (m33 := m2) (m70 := m4) (cs81 := cs4)
        (m96 := m3) (m131 := m3a) (x_param_doms := xpdoms) (v159 := vmotD) (m160 := m5) (cs170 := cs5)
        (v205 := vminD) (m206 := m6) (cs216 := cs6) (m276 := m7) (cs286 := cs7)
        (m298 := m8) (m351 := m9) (m425 := m10) (m455 := m11)
        (v515 := vidxRaw) (m516 := m13) (m555 := m12) (v574 := vidxL) (m575 := m14)
        (m621 := m15) (m688 := m16) (v775 := vmaj) (m776 := m17) (m865 := m18) (v887 := vconclI) (m888 := m19)
        (m925 := m21) (m949 := m20) (m969 := m22) (v1007 := vw1) (m1008 := m23)
        (v1045 := vw2) (m1046 := m24) (v1083 := vw3) (m1084 := m25)
        (ev14 := evlenF) (ev45 := evplvls) (ev106 := evinst1) (hm139 := hm3a) (ev83 := evcolP)
        (ev172 := evmots) (ev218 := evmins) (ev288 := evlenM) (ev310 := evfma2)
        (ev366 := evci2) (ev437 := evinst2) (ev467 := evpeel) (ev565 := evrev)
        (ev528 := evcolI) (ev587 := evli) (hm631 := hm15) (ev700 := evselfA)
        (ev788 := evmajI) (hm875 := hm18) (ev900 := evconcl)
        (hm935 := hm21) (hm957 := hm20) (hm979 := hm22)
        (ev1020 := evw1) (ev1058 := evw2) (ev1096 := evw3) (ev1126 := evw4) (hc1151 := hc) .. =>
      have ext0_3a : Heap.Extends _ m3a :=
        evlenF.heap_extends.trans (evplvls.heap_extends.trans
          (evinst1.heap_extends.trans (by rw [hm3a]; exact Heap.Extends.snoc _ _)))
      obtain ⟨lenP, hlenP_le, hpdomsU⟩ := collect_n_doms_whnf_rawLen nP (by omega) evcolP
      have ext04 := ext0_3a.trans evcolP.heap_extends
      -- Motives: `build_all_motives` gives length `es.length` + `HeapMotiveCarrier` on `xd0`
      obtain ⟨es_rest, hes_cons⟩ : ∃ rest, es = e0 :: rest := by
        cases es with
        | nil => simp at he0
        | cons x xs => simp only [List.getElem?_cons_zero, Option.some.injEq] at he0; subst he0; exact ⟨xs, rfl⟩
      obtain ⟨hmotU, xd0, xrest0, hld_m0, hmc0⟩ :
          RepList kexprListEnum (fun _ (_ : Unit) _ => True) m5 (List.replicate es.length ()) vmotD ∧
          ∃ xd0 xrest0,
            loadValue m5 vmotD = .ok (.construct kexprListEnum "Cons" [xd0, xrest0]) ∧
            HeapMotiveCarrier m5 xd0 e0.addr := by
        match Obs.«KernelCheck::build_all_motives».obs evmots with
        | .run (cs4 := cs5w) (ev58 := evrpc) (ev6 := evw) (hc83 := hc5) .. =>
          obtain ⟨hU, h0⟩ := build_all_motives_walk_rawLen_m0 ht hwf hS hH hbd hRagree hcl hlv es
            (fun cl hcl' => hsub_from cl (mem_of_eq hc (by
              have : cl ∈ cs5 := mem_of_eq hc5 (by mro_call_mem); mro_call_mem)))
            (flatList_mono (ext04.trans evrpc.heap_extends) hes_top) hall evw
          obtain ⟨xd0, xrest0, hld, hmc⟩ := h0 e0 es_rest hes_cons he0_aux rfl
          exact ⟨hU, xd0, xrest0, hld, hmc⟩
      have ext05 := ext04.trans evmots.heap_extends
      -- Minors: `build_all_minors_walk_rawLen`
      obtain ⟨tot, htot, hminU⟩ :
          ∃ tot, flatTotalCtors (ReconView.ofStore t E₀) es = some tot ∧
            RepList kexprListEnum (fun _ (_ : Unit) _ => True) m6 (List.replicate tot ()) vminD := by
        match Obs.«KernelCheck::build_all_minors».obs evmins with
        | .run (cs4 := cs6w) (ev6 := evmw) (hc85 := hc6) .. =>
          exact build_all_minors_walk_rawLen ht hwf hS hH hbd hRagree hcl hlv es
            (fun cl hcl' => hsub_from cl (mem_of_eq hc (by
              have : cl ∈ cs6 := mem_of_eq hc6 (by mro_call_mem); mro_call_mem)))
            (flatList_mono ext05 hes_top) hall evmw
      have htot_lt : tot < 2 ^ 39 := by
        have hmem_len : (⟨Obs.Names.«Lists::length<&KernelTypes::KExprNode>», [vminD], m6⟩ : Call F) ∈ rootCalls :=
          hsub_from _ (mem_of_eq hc (by mro_call_mem))
        have hlt := RomBound.bounded_length_lt hbd hmem_len List.mem_cons_self hminU
        simpa using hlt
      -- Indices
      obtain ⟨lenI, hlenI_le, hidxRawU⟩ := collect_index_doms_rawLen nI (by omega) evcolI
      have hidxLU := list_lift_indices_rawLen lenI hidxRawU evli
      have ext14_22 : Heap.Extends m14 m22 :=
        (by rw [hm15]; exact Heap.Extends.snoc _ _ : Heap.Extends m14 m15).trans <|
        evselfA.heap_extends.trans <| evmajI.heap_extends.trans <|
        (by rw [hm18]; exact Heap.Extends.snoc _ _ : Heap.Extends m17 m18).trans <|
        evconcl.heap_extends.trans <|
        (by rw [hm20]; exact Heap.Extends.snoc _ _ : Heap.Extends m19 m20).trans <|
        (by rw [hm21]; exact Heap.Extends.snoc _ _ : Heap.Extends m20 m21).trans
        (by rw [hm22]; exact Heap.Extends.snoc _ _)
      have ext6_22 : Heap.Extends m6 m22 :=
        evlenM.heap_extends.trans <| evfma2.heap_extends.trans <| evci2.heap_extends.trans <|
        evinst2.heap_extends.trans <| evpeel.heap_extends.trans <| evrev.heap_extends.trans <|
        evcolI.heap_extends.trans <| evli.heap_extends.trans ext14_22
      have ext5_22 := evmins.heap_extends.trans ext6_22
      have ext4_22 := evmots.heap_extends.trans ext5_22
      -- Innermost `Forall` at `m22` wraps `App` at `m21`
      have hhf_core : HeapForalls m22 1 (.ptr (.enum kexprEnum) m21.length) (.ptr (.enum kexprEnum) m20.length) :=
        .succ (dp := vmaj) (lp := xelim) (by rw [hm22]; simp [loadValue]) (.zero _)
      have hld_concl22 : loadValue m22 (.ptr (.enum kexprEnum) m20.length) =
          .ok (.construct kexprEnum "App" [vconclI, .ptr (.enum kexprEnum) m19.length]) := by
        have hld21 : loadValue m21 (.ptr (.enum kexprEnum) m20.length) =
            .ok (.construct kexprEnum "App" [vconclI, .ptr (.enum kexprEnum) m19.length]) := by
          rw [hm21]; simp [loadValue]
        exact loadValue_mono (by rw [hm22]; exact Heap.Extends.snoc _ _) hld21
      -- Wrap 1..4
      obtain ⟨hhf_w1, _⟩ := wrap_foralls_heapForalls lenI
        (repList_heapMono₂ kexprListEnum (fun _ _ _ _ _ t => t) ext14_22 hidxLU) evw1
      obtain ⟨hhf_w2, _⟩ := wrap_foralls_heapForalls tot
        (repList_heapMono₂ kexprListEnum (fun _ _ _ _ _ t => t) (ext6_22.trans evw1.heap_extends) hminU) evw2
      obtain ⟨hhf_w3, hm0_w3⟩ := wrap_foralls_heapForalls es.length
        (repList_heapMono₂ kexprListEnum (fun _ _ _ _ _ t => t)
          (ext5_22.trans (evw1.heap_extends.trans evw2.heap_extends)) hmotU) evw3
      obtain ⟨hhf_w4, _⟩ := wrap_foralls_heapForalls lenP
        (repList_heapMono₂ kexprListEnum (fun _ _ _ _ _ t => t)
          (ext4_22.trans (evw1.heap_extends.trans (evw2.heap_extends.trans evw3.heap_extends))) hpdomsU) evw4
      have ext22_end := evw1.heap_extends.trans (evw2.heap_extends.trans
        (evw3.heap_extends.trans evw4.heap_extends))
      have ext5_m24 := ext5_22.trans (evw1.heap_extends.trans evw2.heap_extends)
      have ext5_end := ext5_m24.trans (evw3.heap_extends.trans evw4.heap_extends)
      obtain ⟨bp0, hld_vw3⟩ := hm0_w3 es_rest.length (by rw [hes_cons]; simp) xd0 xrest0
        (loadValue_mono ext5_m24 hld_m0)
      have hhf_all : HeapForalls h' (lenP + es.length + tot + lenI + 1) r
          (.ptr (.enum kexprEnum) m20.length) := by
        have h1 := hhf_w4.trans (hhf_w3.mono evw4.heap_extends)
        have h2 := h1.trans (hhf_w2.mono (evw3.heap_extends.trans evw4.heap_extends))
        have h3 := h2.trans (hhf_w1.mono (evw2.heap_extends.trans (evw3.heap_extends.trans evw4.heap_extends)))
        have h4 := h3.trans (hhf_core.mono ext22_end)
        simpa [Nat.add_assoc] using h4
      exact ⟨lenP, lenI, tot, .ptr (.enum kexprEnum) m20.length,
        .construct kexprEnum "App" [vconclI, .ptr (.enum kexprEnum) m19.length], vw3, xd0, bp0, xelim,
        hlenP_le, hlenI_le, htot, htot_lt, hhf_all,
        loadValue_mono ext22_end hld_concl22,
        (fun d b l he => by simp [kexprEnum] at he),
        hhf_w4, loadValue_mono evw4.heap_extends hld_vw3, hmc0.mono ext5_end⟩

/-! ### Pass 1A: raw level-parameter well-scopedness of every recursor in `rb` (before `addRecBlockStore`) -/

private theorem raw_check_rec_rules_wellscoped_lvls {calls : List (Call F)}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    {rb : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {blobs : List (_root_.Address × ByteArray)} {nl : Nat}
    (hbd : Bounded calls) (hnl : nl < 4294967296) :
    ∀ {rus : List Ixon.RecursorRule} {j : Nat} {xrules xd r : SourceValue F}
      {h₀ h h' : Heap F} {cs : List (Call F)},
      Heap.Extends h₀ h →
      (∀ cl ∈ cs, cl ∈ calls) →
      Ingress.RawRulesRep crb.refs.toList (Ingress.blockRecurAddrs rb rs.toList)
        crb.univs.toList crb.sharing.toList blobs h₀ j rus xrules →
      ObsFn W "KernelCheck::check_rec_rules_wellscoped" [xrules, xd, .field (nl : F)] h r h' cs →
      ∀ (i : Nat) (ru : Ixon.RecursorRule) (E_rd : KExpr), rus[i]? = some ru →
        (exprReader t (fun x => E₀.blobs.get? x) crb id (blockSelf t rb rs)).read ru.rhs = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range nl) = true := by
  intro rus
  induction rus with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ i _ _ hi; cases hi
  | cons ru rest ih =>
    intro j xrules xd r h₀ h h' cs ext0 hsub hraw ev i ru' E_rd hi hread
    cases hraw with
    | cons cell hhead htail =>
      match Obs.«KernelCheck::check_rec_rules_wellscoped».obs ev with
      | .Nil (ld12 := ld) .. =>
        exact absurd (Core.load_cell (ext0.getElem?_eq cell) ld).1 (by decide)
      | .Cons (x_rest := xrest) (x_rhs := xrhs) (m75 := m75) (cs85 := cs85) (cs114 := cs114)
          (ld12 := ld) (ev87 := ev_ws) (ev116 := ev_rest) (hc141 := hc) .. =>
        obtain ⟨_, hxs⟩ := Core.load_cell (ext0.getElem?_eq cell) ld
        injection hxs with hv_eq hxs; injection hxs with hrest_eq _
        subst hrest_eq
        obtain ⟨_, rhsPtr, hv_mk, hrhs_raw⟩ := hhead
        rw [hv_mk] at hv_eq
        injection hv_eq with _ _ hmk_args
        injection hmk_args with _ hmk_args
        injection hmk_args with _ hmk_args
        injection hmk_args with hrhs_eq _
        subst hrhs_eq
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
          have hcl_ws : (⟨"KernelCheck::validate_expr_well_scoped",
              [rhsPtr, .field 0, .field (nl : F)], h⟩ : Call F) ∈ calls :=
            hsub _ (mem_of_eq hc (by mro_call_mem))
          exact (Assembly.validate_expr_well_scoped_spec
            (cx := readCtx t (fun x => E₀.blobs.get? x))
            (self := blockSelf t rb rs) hbd hnl hrhs_raw ext0 hread ev_ws hcl_ws).2.2
        | succ i =>
          simp only [List.getElem?_cons_succ] at hi
          exact ih (ext0.trans ev_ws.heap_extends)
            (fun cl hcl => hsub cl (mem_of_eq hc (by mro_call_mem)))
            htail ev_rest i ru' E_rd hi hread

/-- Pass 1A: raw `Ingress.RawRecrValRep` + `validate_expr_well_scoped` +
`check_rec_rules_wellscoped` across `KernelModeled::check_recs`, proving `hRecLvls` for every
recursor member of `rb` before extending `R` via `addRecBlockStore`. -/
private theorem check_recs_raw_lvls {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ : Ixon.Env} {rb : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hbd : Bounded calls)
    (hRec : FamRecRecord E₀ rb crb rs)
    (hrs_lt : rs.size < 2 ^ 39) :
    ∀ (as_r : List Bytes.Address) (pos : Nat)
      {xrc xta xblk xrecs xnrecs xnp xoff xbnl xfam xform r_out : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)},
      pos + as_r.length = rs.size →
      (∀ i a, as_r[i]? = some a → ∃ rc, rs[pos + i]? = some (.recr rc) ∧
        ixAddr a = IxVM.V05.memberAddr rb (pos + i) (.recr rc)) →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h as_r xrecs →
      (∀ cl ∈ cs, cl ∈ calls) →
      ObsFn W "KernelModeled::check_recs"
        [xrc, xta, xblk, xrecs, xnrecs, .field (pos : F), xnp, xoff, xbnl, xfam, xform] h r_out h' cs →
      ∀ (k : Nat) (rc : Ixon.Recursor), pos ≤ k → rs[k]? = some (.recr rc) →
        rc.lvls.toNat < 4294967296 ∧
        (∀ E_rd, (exprReader t (fun x => E₀.blobs.get? x) crb id
            (blockSelf t rb rs)).read rc.typ = .ok E_rd →
          E_rd.allLevelParamsDefined (List.range rc.lvls.toNat) = true) ∧
        (∀ (j : Nat) (ru : Ixon.RecursorRule) (E_rd : KExpr), rc.rules[j]? = some ru →
          (exprReader t (fun x => E₀.blobs.get? x) crb id
            (blockSelf t rb rs)).read ru.rhs = .ok E_rd →
          E_rd.allLevelParamsDefined (List.range rc.lvls.toNat) = true) := by
  intro as_r
  induction as_r with
  | nil =>
    intro pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlen _ _ _ _ k rc hk_ge hk
    have hk_lt : k < rs.size := (Array.getElem?_eq_some_iff.mp hk).1
    simp at hlen; omega
  | cons a_k rest ih =>
    intro pos xrc xta xblk xrecs xnrecs xnp xoff xbnl xfam xform r_out h h' cs
      hlen has hrecs hsub ev
    match Obs.«KernelModeled::check_recs».obs ev with
    | .Nil (ld12 := ld) .. => cases Core.RepList.nil_of_load hrecs ld
    | .Cons (x_r := xr) (x_rest := xrest) (m67 := m_ci) (p74 := p_ci) (cs80 := cs_ci)
        (x_nl := xnl) (x_ty := xty) (x_rules := xrules)
        (m288 := m288) (m335 := m335) (m349 := m349) (m391 := m391) (m473 := m473)
        (m511 := m511) (m561 := m561) (m_oajaqiwd := m_oa) (m_obmhbjvc := m_ob)
        (m_mikvzltr := m_mk) (m_hpdecwvj := m_hp) (m_johtagmj := m_jt) (m627 := m627)
        (ld12 := ld_recs) (ev82 := ev_ci) (ld76 := ld_ci)
        (ev298 := ev298) (ev359 := ev359) (ev345 := ev345) (ev403 := ev_mot)
        (ev485 := ev_car) (ev523 := ev_ws) (ev_zqwtniwv := ev_rws)
        (ev571 := ev571) (hm_odcsfbbr := hm_oa) (ev_uprevpxl := ev_pc)
        (hm_exrhfszm := hm_exrhfszm) (hm_wdtsgliw := hm_wdtsgliw) (ev_sfakrgkh := ev_mb)
        (ev_xvmydjee := ev_mp) (ev_akrqpecc := ev_lp) (ev_bgsurhuf := ev_pci)
        (ev_ajwnqivv := ev_rlen) (hm635 := hm635) (ev608 := ev_sort)
        (ev652 := ev_sf) (ev681 := ev_sfr) (ev_tjosvhyt := ev_can)
        (ev850 := ev_hl) (op_htzqleeg := op_k1) (ev1016 := ev_next) (hc1137 := hc_cr) .. =>
      obtain ⟨a_k', rest', hlist, ra_k, hrest_rep⟩ := Core.RepList.cons_of_load hrecs ld_recs
      injection hlist with h1 h2; subst h1 h2
      obtain ⟨rc0, hrc0, ha_k⟩ := has 0 a_k rfl
      simp only [Nat.add_zero] at hrc0 ha_k
      have hpos_lt : pos < rs.size := (Array.getElem?_eq_some_iff.mp hrc0).1
      have hrec_ak : recordOf E₀ (ixAddr a_k) = some (memberProjection rb pos (.recr rc0)) := by
        rw [ha_k]; exact hRec.members pos (.recr rc0) hrc0
      have hsub_ci : ∀ cl ∈ cs_ci, cl ∈ calls := fun cl hcl => hsub cl (mem_of_eq hc_cr (by mro_call_mem))
      obtain ⟨-, hraw_rprj⟩ := Typing.get_ci_of_rec_raw_uncond hS hH ra_k ev_ci hsub_ci ld_ci hrec_ak
      obtain ⟨cb, ms, rc', blobs, hcb, hms, hrc'_get, hraw⟩ := hraw_rprj pos.toUInt64 rb rfl
      have hcb_eq : cb = crb := Option.some.inj (hcb.symm.trans hRec.record); subst hcb_eq
      rw [hRec.muts] at hms; injection hms with hms_eq; subst hms_eq
      have hpos64 : pos.toUInt64.toNat = pos := by
        change (UInt64.ofNat pos).toNat = pos
        rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      rw [hpos64] at hrc'_get
      have hrc'_eq : rc' = rc0 := Ixon.MutConst.recr.inj (Option.some.inj (hrc'_get.symm.trans hrc0))
      subst hrc'_eq
      obtain ⟨hnl_lt, -, -, -, -, -, tyPtr, rulesPtr, _, _, -, -, hv_shape, hraw_ty, hraw_rules⟩ := hraw
      simp only [kciEnum, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv_shape
      obtain ⟨rfl, rfl, -, -, -, -, rfl, -, -, -, -⟩ := hv_shape
      have ext_ci_ws : Heap.Extends m_ci m473 :=
        ev298.heap_extends.trans <| ev359.heap_extends.trans <| ev345.heap_extends.trans <|
          ev_mot.heap_extends.trans ev_car.heap_extends
      have ext_ci_rws : Heap.Extends m_ci m511 := ext_ci_ws.trans ev_ws.heap_extends
      have ext_oa : Heap.Extends m561 m_oa := by rw [hm_oa]; exact Heap.Extends.snoc _ _
      have ext_mk : Heap.Extends m_ob m_mk := by rw [hm_wdtsgliw]; exact Heap.Extends.snoc _ _
      have ext_hp : Heap.Extends m_mk m_hp := by rw [hm_exrhfszm]; exact Heap.Extends.snoc _ _
      have ext_627 : Heap.Extends m_jt m627 := by rw [hm635]; exact Heap.Extends.snoc _ _
      have ext_h_next : Heap.Extends h _ :=
        ev_ci.heap_extends.trans <| ext_ci_rws.trans <| ev_rws.heap_extends.trans <|
        ev571.heap_extends.trans <| ext_oa.trans <| ev_pc.heap_extends.trans <|
        ext_mk.trans <| ext_hp.trans <| ev_mb.heap_extends.trans <|
        ev_mp.heap_extends.trans <| ev_lp.heap_extends.trans <| ev_pci.heap_extends.trans <|
        ev_rlen.heap_extends.trans <| ext_627.trans <| ev_sort.heap_extends.trans <|
        ev_sf.heap_extends.trans <| ev_sfr.heap_extends.trans <|
        ev_can.heap_extends.trans ev_hl.heap_extends
      obtain rfl := binop_add_one_nat op_k1
      intro k rc hk_ge hk
      by_cases hkeq : k = pos
      · subst k
        have hrc_eq := Ixon.MutConst.recr.inj (Option.some.inj (hk.symm.trans hrc0)); subst hrc_eq
        refine ⟨hnl_lt, fun E_rd hread => ?_, fun j ru E_rd hj hread => ?_⟩
        · have hcl_ws : (⟨"KernelCheck::validate_expr_well_scoped",
              [xty, .field 0, .field (rc.lvls.toNat : F)], m473⟩ : Call F) ∈ calls :=
            hsub _ (mem_of_eq hc_cr (by mro_call_mem))
          exact (Assembly.validate_expr_well_scoped_spec
            (cx := readCtx t (fun x => E₀.blobs.get? x))
            (self := blockSelf t rb rs) hbd hnl_lt hraw_ty ext_ci_ws hread ev_ws hcl_ws).2.2
        · have hj' : rc.rules.toList[j]? = some ru := by simpa only [Array.getElem?_toList] using hj
          exact raw_check_rec_rules_wellscoped_lvls hbd hnl_lt ext_ci_rws
            (fun cl hcl => hsub cl (mem_of_eq hc_cr (by mro_call_mem)))
            hraw_rules ev_rws j ru E_rd hj' hread
      · exact ih (pos + 1) (by simp at hlen; omega)
          (fun i a hi => by
            have := has (i + 1) a (by simpa using hi)
            rwa [show pos + (i + 1) = pos + 1 + i by omega] at this)
          (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ext_h_next hrest_rep)
          (fun cl hcl => hsub cl (mem_of_eq hc_cr (by mro_call_mem)))
          ev_next k rc (by omega) hk

/-! ### Pure `KExpr` lemmas for `WrapConsEqObs` and `FlatEntryParamsOk` -/

private theorem peelForalls_wrapForalls (B : KExpr) (l : KLevel) :
    ∀ (Ds : List KExpr), peelForalls Ds.length (wrapForalls B Ds l) = some B
  | [] => rfl
  | d :: Ds => by
    show peelForalls (Ds.length + 1) (.forallE d (wrapForalls B Ds l) (bmeta l)) = some B
    simp only [peelForalls]
    exact peelForalls_wrapForalls B l Ds

private theorem peelForalls_add :
    ∀ (m n : Nat) (E B : KExpr),
      peelForalls m E = some B →
      peelForalls (m + n) E = peelForalls n B := by
  intro m
  induction m with
  | zero => intro n E B h; simp [peelForalls] at h; subst h; simp
  | succ m ih =>
    intro n E B h
    cases E with
    | forallE d b m' =>
      simp only [peelForalls] at h
      rw [show m + 1 + n = (m + n) + 1 by omega]
      simp only [peelForalls]
      exact ih n b B h
    | _ => simp [peelForalls] at h

private theorem wrapConsEqObs_peelForalls {W : KKey → Option (Option Nat)}
    {ObsW : KKey → Nat → Prop} :
    ∀ (n₁ n₂ : Nat) {A B body₁ body₂ : KExpr},
      WrapConsEqObs W ObsW A B →
      peelForalls n₁ A = some body₁ → (∀ d b m, body₁ ≠ .forallE d b m) →
      peelForalls n₂ B = some body₂ → (∀ d b m, body₂ ≠ .forallE d b m) →
      n₁ = n₂ ∧ WrapConsEqObs W ObsW body₁ body₂ := by
  intro n₁
  induction n₁ with
  | zero =>
    intro n₂ A B body₁ body₂ hrel hp₁ hnf₁ hp₂ hnf₂
    simp only [peelForalls, Option.some.injEq] at hp₁; subst hp₁
    cases n₂ with
    | zero =>
      simp only [peelForalls, Option.some.injEq] at hp₂; subst hp₂
      exact ⟨rfl, hrel⟩
    | succ n₂ =>
      cases B with
      | forallE _ _ _ => cases hrel with | forallE _ _ _ _ => exact (hnf₁ _ _ _ rfl).elim
      | _ => simp [peelForalls] at hp₂
  | succ n₁ ih =>
    intro n₂ A B body₁ body₂ hrel hp₁ hnf₁ hp₂ hnf₂
    cases A with
    | forallE _ b₁ _ =>
      simp only [peelForalls] at hp₁
      cases hrel with
      | forallE _ _ _ hrel_b =>
        cases n₂ with
        | zero =>
          simp only [peelForalls, Option.some.injEq] at hp₂
          exact (hnf₂ _ _ _ hp₂.symm).elim
        | succ n₂ =>
          simp only [peelForalls] at hp₂
          obtain ⟨heq, hrb⟩ := ih n₂ hrel_b hp₁ hnf₁ hp₂ hnf₂
          exact ⟨congrArg Nat.succ heq, hrb⟩
    | _ => simp [peelForalls] at hp₁

private theorem wrapConsEqObs_getAppFn_bvar {W : KKey → Option (Option Nat)}
    {ObsW : KKey → Nat → Prop} :
    ∀ {A B : KExpr} {i : Nat},
      WrapConsEqObs W ObsW A B → A.getAppFn = .bvar i → B.getAppFn = .bvar i := by
  intro A B i hrel
  induction hrel with
  | bvar j => intro h; exact h
  | app hf _ ihf _ => intro h; simpa [Ix.Kernel.Expr.getAppFn] using ihf h
  | _ => intro h; simp [Ix.Kernel.Expr.getAppFn] at h

private theorem wrapConsEqObs_getAppFn_const {W : KKey → Option (Option Nat)}
    {ObsW : KKey → Nat → Prop} :
    ∀ {A B : KExpr} {k : KKey} {us : List KLevel},
      WrapConsEqObs W ObsW A B → A.getAppFn = .const k us → B.getAppFn = .const k us := by
  intro A B k us hrel
  induction hrel with
  | const n ls => intro h; exact h
  | app hf _ ihf _ => intro h; simpa [Ix.Kernel.Expr.getAppFn] using ihf h
  | _ => intro h; simp [Ix.Kernel.Expr.getAppFn] at h

private theorem wrapAt_iprj_none {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    (hwf : t.wf = true) {a : _root_.Address} {info : IndInfo}
    (hi : indInfoAt E₀ a = some (some info)) :
    wrapAt t E₀ (Core.keyOf t a) = some none := by
  obtain ⟨ca, p, cb, ms, ind, hca, hci, -, -, -, -⟩ := indInfoAt_inv hi
  unfold wrapAt defnAt
  rw [show Core.keyOf t a = IxVM.Consistency.keyOf t a from rfl, keyAddr_keyOf hwf]
  simp [hca, hci]

private theorem wrapConsEqObs_binderDomAfter_const {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    {ObsW : KKey → Nat → Prop} (hwf : t.wf = true) :
    ∀ (n : Nat) {A B dA dB : KExpr} {a : _root_.Address} {us : List KLevel} {info : IndInfo},
      WrapConsEqObs (wrapAt t E₀) ObsW A B →
      binderDomAfter n A = some dA →
      binderDomAfter n B = some dB →
      dA.getAppFn = .const (Core.keyOf t a) us →
      indInfoAt E₀ a = some (some info) →
      dB.getAppFn = .const (Core.keyOf t a) us := by
  intro n
  induction n with
  | zero =>
    intro A B dA dB a us info hrel hA hB hfn hinfo
    cases A with
    | forallE tA bA mA =>
      simp only [binderDomAfter, peelForalls, Option.some.injEq] at hA; subst hA
      cases hrel with
      | forallE _ hcons hrel_d _ =>
        simp only [binderDomAfter, peelForalls, Option.some.injEq] at hB; subst hB
        cases hcons with
        | refl => exact wrapConsEqObs_getAppFn_const hrel_d hfn
        | step _ hhd hwrap _ _ =>
          have hhd_eq : appHead tA = some (Core.keyOf t a) := by
            unfold appHead; rw [hfn]
          have hw_eq := Option.some.inj (hhd.symm.trans hhd_eq); subst hw_eq
          have hnone := wrapAt_iprj_none hwf hinfo
          rw [hnone] at hwrap; cases hwrap
    | _ => simp [binderDomAfter, peelForalls] at hA
  | succ n ih =>
    intro A B dA dB a us info hrel hA hB hfn hinfo
    cases A with
    | forallE _ bA _ =>
      cases hrel with
      | forallE _ _ _ hrel_b =>
        exact ih hrel_b
          (by simpa [binderDomAfter, peelForalls] using hA)
          (by simpa [binderDomAfter, peelForalls] using hB) hfn hinfo
    | _ => simp [binderDomAfter, peelForalls] at hA

/-- Every auxiliary entry in `buildFlatAuxStep` came from some recursor `rs[j]` with
`info.blk ≠ prim` and `e.params` of length `min info.np d.getAppArgs.length`. -/
private theorem buildFlatAuxStep_aux_origin {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    {rb prim : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst} :
    ∀ (cur : List Ixon.MutConst) (pos : Nat) (acc res : List FlatEntry),
      buildFlatAuxStep t E₀ rb crb rs prim pos cur acc = some res →
      (∀ e ∈ acc, e.aux = false) →
      ∀ e ∈ res, e.aux = true →
        ∃ (j : Nat) (r : Ixon.Recursor) (ty d : KExpr) (k : KKey) (info : IndInfo),
          cur[j]? = some (.recr r) ∧
          loadedAt t (fun x => E₀.blobs.get? x) crb (blockSelf t rb rs) r.lvls.toNat
            (mutsRoot rs (pos + j)) r.typ = some ty ∧
          binderDomAfter (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat)
            ty = some d ∧
          d.getAppFn = .const k e.levels ∧
          keyAddr t k = some e.addr ∧
          indInfoAt E₀ e.addr = some (some info) ∧
          info.blk ≠ prim ∧
          e.params = ((d.getAppArgs).take info.np).map
            (Ix.Kernel.Expr.lowerBVars (r.motives.toNat + r.minors.toNat + r.indices.toNat) 0) := by
  have hgen : ∀ (P : FlatEntry → Prop) (cur : List Ixon.MutConst) (pos : Nat) (acc res : List FlatEntry),
      buildFlatAuxStep t E₀ rb crb rs prim pos cur acc = some res →
      (∀ e ∈ acc, e.aux = true → P e) →
      (∀ (j : Nat) (r : Ixon.Recursor) (ty d : KExpr) (k : KKey) (us : List KLevel)
          (paddr : _root_.Address) (info : IndInfo),
        cur[j]? = some (.recr r) →
        loadedAt t (fun x => E₀.blobs.get? x) crb (blockSelf t rb rs) r.lvls.toNat
          (mutsRoot rs (pos + j)) r.typ = some ty →
        binderDomAfter (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat)
          ty = some d →
        d.getAppFn = .const k us → keyAddr t k = some paddr →
        indInfoAt E₀ paddr = some (some info) → info.blk ≠ prim →
        P ⟨paddr, true, ((d.getAppArgs).take info.np).map
          (Ix.Kernel.Expr.lowerBVars (r.motives.toNat + r.minors.toNat + r.indices.toNat) 0), us⟩) →
      ∀ e ∈ res, e.aux = true → P e := by
    intro P cur
    induction cur with
    | nil =>
      intro pos acc res hstep hacc _ e he haux
      simp only [buildFlatAuxStep, Option.some.injEq] at hstep; subst hstep
      exact hacc e he haux
    | cons m rest ih =>
      intro pos acc res hstep hacc hP e he haux
      have hP' : ∀ (j : Nat) (r : Ixon.Recursor) (ty d : KExpr) (k : KKey) (us : List KLevel)
          (paddr : _root_.Address) (info : IndInfo),
          rest[j]? = some (.recr r) →
          loadedAt t (fun x => E₀.blobs.get? x) crb (blockSelf t rb rs) r.lvls.toNat
            (mutsRoot rs (pos + 1 + j)) r.typ = some ty →
          binderDomAfter (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat)
            ty = some d →
          d.getAppFn = .const k us → keyAddr t k = some paddr →
          indInfoAt E₀ paddr = some (some info) → info.blk ≠ prim →
          P ⟨paddr, true, ((d.getAppArgs).take info.np).map
            (Ix.Kernel.Expr.lowerBVars (r.motives.toNat + r.minors.toNat + r.indices.toNat) 0), us⟩ := by
        intro j r ty d k us paddr info hj hty
        rw [show pos + 1 + j = pos + (j + 1) by omega] at hty
        exact hP (j + 1) r ty d k us paddr info hj hty
      cases m with
      | defn _ | indc _ =>
        exact ih (pos + 1) acc res hstep hacc hP' e he haux
      | recr r =>
        unfold buildFlatAuxStep at hstep
        cases hty : loadedAt t (fun x => E₀.blobs.get? x) crb (blockSelf t rb rs) r.lvls.toNat
            (mutsRoot rs pos) r.typ with
        | none => rw [hty] at hstep; cases hstep
        | some ty =>
          rw [hty] at hstep; dsimp only at hstep
          cases hd : binderDomAfter (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat) ty with
          | none => rw [hd] at hstep; cases hstep
          | some d =>
            rw [hd] at hstep; dsimp only at hstep
            cases hfn : d.getAppFn with
            | const k us =>
              rw [hfn] at hstep; dsimp only at hstep
              cases hka : keyAddr t k with
              | none => rw [hka] at hstep; cases hstep
              | some paddr =>
                rw [hka] at hstep; dsimp only at hstep
                cases hinfo : indInfoAt E₀ paddr with
                | none => rw [hinfo] at hstep; cases hstep
                | some opt =>
                  rw [hinfo] at hstep
                  cases opt with
                  | none =>
                    exact ih (pos + 1) acc res hstep hacc hP' e he haux
                  | some info =>
                    by_cases hblk : info.blk = prim
                    · simp only [beq_iff_eq.mpr hblk, ↓reduceIte] at hstep
                      exact ih (pos + 1) acc res hstep hacc hP' e he haux
                    · simp only [beq_eq_false_iff_ne.mpr hblk, Bool.false_eq_true, ↓reduceIte] at hstep
                      set sp := ((d.getAppArgs).take info.np).map
                        (Ix.Kernel.Expr.lowerBVars (r.motives.toNat + r.minors.toNat + r.indices.toNat) 0)
                      by_cases hin : auxEntryIn acc paddr sp us = true
                      · simp only [hin, ↓reduceIte] at hstep
                        exact ih (pos + 1) acc res hstep hacc hP' e he haux
                      · simp only [hin, Bool.false_eq_true, ↓reduceIte] at hstep
                        refine ih (pos + 1) _ res hstep (fun x hx hxaux => ?_) hP' e he haux
                        rcases List.mem_append.mp hx with hxa | hxs
                        · exact hacc x hxa hxaux
                        · simp only [List.mem_singleton] at hxs; subst hxs
                          exact hP 0 r ty d k us paddr info rfl (by simpa using hty) hd hfn hka hinfo hblk
            | _ => rw [hfn] at hstep; cases hstep
  intro cur pos acc res hstep hacc
  exact hgen _ cur pos acc res hstep (fun e he haux => by rw [hacc e he] at haux; cases haux)
    (fun j r ty d k us paddr info hj hty hd hfn hka hinfo hne =>
      ⟨j, r, ty, d, k, info, hj, hty, hd, hfn, hka, hinfo, hne, rfl⟩)

private theorem indInfoAt_of_indDataAt_mro {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    {a : _root_.Address} {d : IndData}
    (h : indDataAt t E₀ a = some (some d)) :
    indInfoAt E₀ a = some (some ⟨d.nl, d.np, d.nctors, d.blk, d.idx⟩) := by
  unfold indDataAt at h
  unfold indInfoAt
  cases hc : recordOf E₀ a with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h; dsimp only at h ⊢
    cases hci : c.info with
    | iPrj p =>
      rw [hci] at h; dsimp only at h ⊢
      cases hcb : recordOf E₀ p.block with
      | none => rw [hcb] at h; cases h
      | some cb =>
        rw [hcb] at h; dsimp only at h ⊢
        cases hcbi : cb.info with
        | muts ms =>
          rw [hcbi] at h; dsimp only at h ⊢
          cases hm : ms[p.idx.toNat]? with
          | none => rw [hm] at h; cases h
          | some mc =>
            rw [hm] at h
            cases mc with
            | indc ind =>
              dsimp only at h ⊢
              cases hld : loadedAt t (fun x => E₀.blobs.get? x) cb (blockSelf t p.block ms)
                  ind.lvls.toNat (mutsRoot ms p.idx.toNat) ind.typ with
              | none => rw [hld] at h; cases h
              | some ty =>
                rw [hld] at h; simp only [Option.some.injEq] at h; subst h; rfl
            | _ => cases h
        | _ => rw [hcbi] at h; cases h
    | _ => rw [hci] at h; cases h

/-- Parameter coherence `FlatEntryParamsOk` for every `e ∈ flat` once `prim = B` and every
recursor's major premise supplies at least `info.np` arguments. -/
private theorem flatEntryParamsOk_of_buildFlatAuxStep {t : Ix.Kernel.RoleTable} {E₀ R : Ixon.Env}
    {B rb : _root_.Address} {cb crb : Ixon.Constant} {msB rs : Array Ixon.MutConst}
    {np : Nat} {os flat : List FlatEntry}
    (hpar : StoreIndParamsOk E₀ (Held R))
    (hBlock : FamBlockBase E₀ B cb msB)
    (hSB : Held R B)
    (hnp0 : ∀ (idx : Nat) (ind : Ixon.Inductive), msB[idx]? = some (.indc ind) → ind.params.toNat = np)
    (hos_props : ∀ e ∈ os, e.aux = false ∧ e.params = [] ∧ Held R e.addr ∧
      ∃ idx ind, msB[idx]? = some (.indc ind) ∧ e.addr = IxVM.V05.memberAddr B idx (.indc ind))
    (haux : buildFlatAuxStep t E₀ rb crb rs B 0 rs.toList os = some flat)
    (hrec_args : ∀ (j : Nat) (r : Ixon.Recursor) (ty d : KExpr) (info : IndInfo),
      rs[j]? = some (.recr r) →
      loadedAt t (fun x => E₀.blobs.get? x) crb (blockSelf t rb rs) r.lvls.toNat
        (mutsRoot rs j) r.typ = some ty →
      binderDomAfter (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat)
        ty = some d →
      (∃ k us paddr, d.getAppFn = .const k us ∧ keyAddr t k = some paddr ∧
        indInfoAt E₀ paddr = some (some info)) →
      info.np ≤ d.getAppArgs.length)
    (hflat_held : ∀ e ∈ flat, Held R e.addr)
    (hRagree : ∀ y c c', recordOf R y = some c → recordOf E₀ y = some c' → c = c')
    (hcl : UsedClosed R) :
    ∀ e ∈ flat, FlatEntryParamsOk (ReconView.ofStore t E₀) np e := by
  intro e he d hd
  have hinfo_d : indInfoAt E₀ e.addr = some (some ⟨d.nl, d.np, d.nctors, d.blk, d.idx⟩) :=
    indInfoAt_of_indDataAt_mro hd
  obtain ⟨ca, pr, cb', ms', ind', hca, hci, hcb', hms', hidx', hinfo_eq'⟩ :=
    indInfoAt_inv hinfo_d
  have hd_np' : d.np = ind'.params.toNat := by
    have := congrArg IndInfo.np hinfo_eq'; simpa using this
  have hblk_eq' : d.blk = pr.block := by
    have := congrArg IndInfo.blk hinfo_eq'; simpa using this
  have hidx_eq' : d.idx = pr.idx.toNat := by
    have := congrArg IndInfo.idx hinfo_eq'; simpa using this
  refine ⟨fun hfalse => ?_, fun htrue => ?_, fun c cty cnp hctor => ?_⟩
  · -- Original member `e ∈ os`
    have hmem_os : e ∈ os := by
      have hfilt := buildFlatAuxStep_filter_nonAux haux
      have he_f : e ∈ flat.filter (fun x => !x.aux) :=
        List.mem_filter.mpr ⟨he, by simp [hfalse]⟩
      rw [hfilt] at he_f
      exact List.mem_of_mem_filter he_f
    obtain ⟨-, -, -, idx, ind, hget, had⟩ := hos_props e hmem_os
    have hnp_eq := hnp0 idx ind hget
    have hca_eq : ca = memberProjection B idx (.indc ind) :=
      Option.some.inj (hca.symm.trans (had ▸ hBlock.members idx (.indc ind) hget))
    subst hca_eq
    simp only [memberProjection] at hci
    injection hci with hpr_eq; subst hpr_eq
    have hcb_eq : cb' = cb := Option.some.inj (hcb'.symm.trans hBlock.record)
    rw [hcb_eq, hBlock.muts] at hms'; injection hms' with hms_eq
    have hpar_eq : ind'.params = ind.params :=
      hpar.blockParams B cb msB _ idx ind' ind hSB hBlock.record hBlock.muts (hms_eq ▸ hidx') hget
    rw [hd_np', hpar_eq, hnp_eq]
  · -- Auxiliary member: comes from some `rs[j]` via `buildFlatAuxStep_aux_origin`
    obtain ⟨j, r, ty, dom, k, info, hj, hty, hdom, hfn, hka, hinfo, -, hparams⟩ :=
      buildFlatAuxStep_aux_origin rs.toList 0 os flat haux (fun x hx => (hos_props x hx).1) e he htrue
    have hinfo_eq : info = ⟨d.nl, d.np, d.nctors, d.blk, d.idx⟩ :=
      Option.some.inj (Option.some.inj (hinfo.symm.trans hinfo_d))
    subst hinfo_eq
    have hj_arr : rs[j]? = some (.recr r) := by rwa [← Array.getElem?_toList]
    have hle := hrec_args j r ty dom _ hj_arr (by simpa using hty) hdom ⟨k, e.levels, e.addr, hfn, hka, hinfo⟩
    dsimp only at hle
    rw [hparams, List.length_map, List.length_take]
    dsimp only; omega
  · -- Constructor parameter count agrees with parent inductive via `hpar.ctorParams`
    have hHeld_e : Held R e.addr := hflat_held e he
    obtain ⟨cR, hcR⟩ := Option.isSome_iff_exists.mp hHeld_e
    have hcReq : cR = ca := hRagree e.addr cR ca hcR hca
    rw [hcReq] at hcR
    have hHeld_blk : Held R d.blk := by
      have hown := (hcl.1 e.addr ca hcR).1
      simpa [Ix.Cert.ownerOf, hci, hblk_eq'] using hown
    unfold ReconView.ofStore ctorAt at hctor
    simp only [hblk_eq', hcb', hms', hidx_eq', hidx'] at hctor
    cases hct : ind'.ctors[c]? with
    | none => rw [hct] at hctor; cases hctor
    | some ct =>
      rw [hct] at hctor; dsimp only at hctor
      cases hld : loadedAt t (fun x => E₀.blobs.get? x) cb' (blockSelf t pr.block ms') ct.lvls.toNat
          (mutsRoot ms' pr.idx.toNat + 1 + ((c : Nat) : F)) ct.typ with
      | none => rw [hld] at hctor; cases hctor
      | some cty' =>
        rw [hld] at hctor; simp only [Option.some.injEq, Prod.mk.injEq] at hctor
        obtain ⟨-, rfl⟩ := hctor
        have hcp := hpar.ctorParams pr.block cb' ms' pr.idx.toNat ind' c ct
          (hblk_eq' ▸ hHeld_blk) hcb' hms' hidx' hct
        rw [hcp, ← hd_np']

/-! ### Section 4B.2: Helpers, Pass-1 `check_recs` inversion, `prim = B`, and Pass-2 reconstruction -/

/-- `KernelRoles::role_ctx_without_axioms` preserves `Claim.RCLimRep` and produces `RCRep` with
unchanged heap and zero subcalls. -/
private theorem role_ctx_without_axioms_lim_mro {t : Ix.Kernel.RoleTable} {bAddr : _root_.Address}
    {lim : Option Nat} {x_rc r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hrc : Claim.RCLimRep t bAddr lim h x_rc)
    (ev : ObsFn W "KernelRoles::role_ctx_without_axioms" [x_rc] h r h' cs) :
    r = x_rc ∧ h' = h ∧ cs = [] ∧ Claim.RCLimRep t bAddr lim h' r ∧ RCRep t lim h' r := by
  obtain ⟨tbl, _, hcases⟩ := hrc.cases
  rcases hcases with ⟨n, rfl, _, hld⟩ | ⟨rfl, hld⟩
  · match Obs.«KernelRoles::role_ctx_without_axioms».obs ev with
    | .Mk_Nil _ _ hld' hr hh hcs =>
      subst hr hh hcs
      exact ⟨rfl, rfl, rfl, hrc, hrc.toRCRep⟩
    | .Mk_Node _ _ _ _ _ _ _ hld' .. =>
      rw [hld] at hld'; injection hld' with h1; injection h1 with _ _ h2
      simp only [List.cons.injEq, and_true] at h2
      injection h2.2.2 with _ htag _
      exact absurd htag (by decide)
    | .Assumed_Nil _ hld' .. | .Assumed_Node _ _ _ _ _ _ hld' ..
    | .MkEval _ _ _ _ hld' .. | .AssumedEval _ _ _ hld' .. =>
      rw [hld] at hld'; injection hld' with h1; injection h1 with _ htag _
      exact absurd htag (by decide)
  · match Obs.«KernelRoles::role_ctx_without_axioms».obs ev with
    | .Assumed_Nil _ hld' hr hh hcs =>
      subst hr hh hcs
      exact ⟨rfl, rfl, rfl, hrc, hrc.toRCRep⟩
    | .Assumed_Node _ _ _ _ _ _ hld' .. =>
      rw [hld] at hld'; injection hld' with h1; injection h1 with _ _ h2
      simp only [List.cons.injEq, and_true] at h2
      injection h2.2 with _ htag _
      exact absurd htag (by decide)
    | .Mk_Nil _ _ hld' .. | .Mk_Node _ _ _ _ _ _ _ hld' ..
    | .MkEval _ _ _ _ hld' .. | .AssumedEval _ _ _ hld' .. =>
      rw [hld] at hld'; injection hld' with h1; injection h1 with _ htag _
      exact absurd htag (by decide)

private theorem natCast_inj_mod {a b : Nat}
    (ha : a < 18446744069414584321) (hb : b < 18446744069414584321)
    (heq : (a : F) = (b : F)) : a = b := by
  have h := congrArg ZMod.val heq
  rwa [fval_natCast ha, fval_natCast hb] at h

private theorem buildFlatAuxStep_prefix {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    {rb prim : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst} :
    ∀ (cur : List Ixon.MutConst) (pos : Nat) (acc res : List FlatEntry),
      buildFlatAuxStep t E₀ rb crb rs prim pos cur acc = some res →
      ∃ suf, res = acc ++ suf ∧ ∀ e ∈ suf, e.aux = true := by
  intro cur
  induction cur with
  | nil =>
    intro pos acc res h
    simp only [buildFlatAuxStep, Option.some.injEq] at h; subst h
    exact ⟨[], by simp, fun _ hm => nomatch hm⟩
  | cons mc rest ih =>
    intro pos acc res h
    cases mc with
    | defn _ | indc _ => exact ih (pos + 1) acc res h
    | recr r =>
      dsimp only [buildFlatAuxStep] at h
      cases hld : loadedAt t (fun x => E₀.blobs.get? x) crb (blockSelf t rb rs) r.lvls.toNat
          (mutsRoot rs pos) r.typ with
      | none => rw [hld] at h; cases h
      | some ty =>
        rw [hld] at h; dsimp only at h
        cases hbd : binderDomAfter
            (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat) ty with
        | none => rw [hbd] at h; cases h
        | some d =>
          rw [hbd] at h; dsimp only at h
          cases hfn : d.getAppFn with
          | const k us =>
            rw [hfn] at h; dsimp only at h
            cases hka : keyAddr t k with
            | none => rw [hka] at h; cases h
            | some paddr =>
              rw [hka] at h; dsimp only at h
              cases hinfo : indInfoAt E₀ paddr with
              | none => rw [hinfo] at h; cases h
              | some o =>
                rw [hinfo] at h
                cases o with
                | none => exact ih (pos + 1) acc res h
                | some info =>
                  by_cases hblk : info.blk == prim
                  · simp only [hblk, ↓reduceIte] at h
                    exact ih (pos + 1) acc res h
                  · have hblk' : (info.blk == prim) = false := Bool.eq_false_iff.mpr hblk
                    simp only [hblk', Bool.false_eq_true, ↓reduceIte] at h
                    set sp := (d.getAppArgs.take info.np).map
                      (Ix.Kernel.Expr.lowerBVars (r.motives.toNat + r.minors.toNat + r.indices.toNat) 0)
                    set ent : FlatEntry := ⟨paddr, true, sp, us⟩
                    by_cases hal : auxEntryIn acc paddr sp us = true
                    · simp only [hal, ↓reduceIte] at h
                      exact ih (pos + 1) acc res h
                    · have hal' : auxEntryIn acc paddr sp us = false :=
                        Bool.eq_false_iff.mpr hal
                      simp only [hal', Bool.false_eq_true, ↓reduceIte] at h
                      obtain ⟨suf, hres, hsuf⟩ := ih (pos + 1) (acc ++ [ent]) res h
                      refine ⟨ent :: suf, by rw [hres, List.append_assoc]; rfl, ?_⟩
                      intro e he
                      rcases List.mem_cons.mp he with rfl | hmem
                      · rfl
                      · exact hsuf e hmem
          | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
          | letE _ _ _ _ | lit _ | proj _ _ _ =>
            rw [hfn] at h; cases h

private theorem indDataAt_ne_some_none_of_indInfoAt {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    {a : _root_.Address} {info : IndInfo} (hinfo : indInfoAt E₀ a = some (some info)) :
    indDataAt t E₀ a ≠ some none := by
  obtain ⟨c, p, cb, ms, ind, hc, hci, hcb, hms, hm, -⟩ := indInfoAt_inv hinfo
  unfold indDataAt
  rw [hc]; dsimp only
  rw [hci]; dsimp only
  rw [hcb]; dsimp only
  rw [hms]; dsimp only
  rw [hm]; dsimp only
  cases loadedAt t (fun x => E₀.blobs.get? x) cb (blockSelf t p.block ms)
      ind.lvls.toNat (mutsRoot ms p.idx.toNat) ind.typ <;> simp

private theorem build_flat_block_indInfoAt {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    {rb prim : _root_.Address} {crb cprim : Ixon.Constant} {rs msp : Array Ixon.MutConst}
    {os flat : List FlatEntry}
    (hcprim : recordOf E₀ prim = some cprim) (hmsp : cprim.info = .muts msp)
    (hsz : msp.size < UInt64.size)
    (hmem_os : ∀ e ∈ os, e.aux = false ∧
      ∃ idx ind, msp[idx]? = some (.indc ind) ∧ e.addr = IxVM.V05.memberAddr prim idx (.indc ind) ∧
        recordOf E₀ e.addr = some (memberProjection prim idx (.indc ind)))
    (haux : buildFlatAuxStep t E₀ rb crb rs prim 0 rs.toList os = some flat) :
    ∀ e ∈ flat, ∃ info, indInfoAt E₀ e.addr = some (some info) := by
  obtain ⟨suf, hflat_eq, hsuf⟩ := buildFlatAuxStep_prefix rs.toList 0 os flat haux
  intro e he
  rw [hflat_eq] at he
  rcases List.mem_append.mp he with he_os | he_suf
  · obtain ⟨-, idx, ind, hget, had, hrec⟩ := hmem_os e he_os
    refine ⟨⟨ind.lvls.toNat, ind.params.toNat, ind.ctors.size, prim, idx⟩, ?_⟩
    unfold indInfoAt
    rw [hrec]; dsimp only
    simp only [memberProjection]
    rw [hcprim]; dsimp only
    rw [hmsp]; dsimp only
    have hlt : idx < UInt64.size := Nat.lt_trans (Array.getElem?_eq_some_iff.mp hget).1 hsz
    have hidx : (UInt64.ofNat idx).toNat = idx := UInt64.toNat_ofNat_of_lt hlt
    rw [hidx, hget]
  · have haux_e : e.aux = true := hsuf e he_suf
    have he' : e ∈ flat := hflat_eq ▸ List.mem_append_right _ he_suf
    obtain ⟨_, _, _, _, _, info, -, -, -, -, -, hinfo, -, -⟩ :=
      buildFlatAuxStep_aux_origin rs.toList 0 os flat haux (fun x hx => (hmem_os x hx).1) e he' haux_e
    exact ⟨info, hinfo⟩

private theorem flat_entries_indDataAt_of_build_flat_own_params {rootCalls : List (Call F)}
    {t : Ix.Kernel.RoleTable} {E₀ R : Ixon.Env}
    (ht : t.check = .ok ()) (hwf : t.wf = true)
    (hS : LoadedReads.RunStore rootCalls E₀) (hH : LoadedReads.HashedRecordsStored rootCalls E₀)
    (hbd : Bounded rootCalls)
    (hRagree : ∀ y c c', recordOf R y = some c → recordOf E₀ y = some c' → c = c')
    (hcl : UsedClosed R) (hlv : StoreLevelsOk t E₀ (Held R)) :
    ∀ (es : List FlatEntry) {xflat r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      (∀ c ∈ cs, c ∈ rootCalls) →
      RepList flatListEnum (FlatEntryRepExact (Core.keyOf t)) h es xflat →
      (∀ e ∈ es, Held R e.addr ∧ ∃ info, indInfoAt E₀ e.addr = some (some info)) →
      ObsFn W "KernelCheck::build_flat_own_params" [xflat] h r h' cs →
      ∀ e ∈ es, ∃ d, indDataAt t E₀ e.addr = some (some d) := by
  have hIA : IndAnswers rootCalls (Held R) (Core.keyOf t) (ReconView.ofStore t E₀) :=
    indAnswers_ofStore ht hwf hS hH hbd hRagree hcl hlv
  intro es
  induction es with
  | nil => intro _ _ _ _ _ _ _ _ _ e hm; cases hm
  | cons e rest ih =>
    intro xflat r h h' cs hsub hes hall ev
    match Obs.«KernelCheck::build_flat_own_params».obs ev with
    | .Nil (ld12 := ld) .. => cases Core.RepList.nil_of_load hes ld
    | .Cons (x_rest := xrest) (x_member_addr := xa) (v82 := vci) (m83 := m1) (p90 := pci)
        (cs96 := cs1) (m182 := m2) (cs216 := cs3)
        (ld12 := ld) (ev98 := evci) (ld92 := ldci) (sg189 := sg)
        (ev218 := evrec) (hc227 := hc) .. =>
      obtain ⟨e', rest', h1, he', hrest⟩ := Core.RepList.cons_of_load hes ld
      injection h1 with h1e h1r; subst h1e h1r
      obtain ⟨_, _, _, ae, htup, rae, hae, -, -⟩ := he'
      injection htup with hl; injection hl with hxa _; subst hxa
      obtain ⟨hSe, info0, hinfo0⟩ := hall e List.mem_cons_self
      rw [← hae] at hSe hinfo0
      obtain ⟨hInd, hOther⟩ := hIA
        (fun c hc' => hsub c (mem_of_eq hc (by mro_call_mem))) hSe rae evci ldci
      have ⟨hd_e, hm2⟩ : (∃ d, indDataAt t E₀ (ixAddr ae) = some (some d)) ∧ m2 = m1 := by
        cases sg with
        | Induct _ _ _ _ _ _ _ _ hv _ hh _ =>
          obtain ⟨d, _, hia, -⟩ := hInd _ _ _ _ _ _ _ _ hv
          exact ⟨⟨d, hia⟩, hh⟩
        | other hne _ _ _ =>
          have hnone := hOther hne
          change indDataAt t E₀ (ixAddr ae) = some none at hnone
          exact (indDataAt_ne_some_none_of_indInfoAt hinfo0 hnone).elim
      subst hm2
      have hrest_ind := ih
        (fun c hc' => hsub c (mem_of_eq hc (by mro_call_mem)))
        (flatList_mono evci.heap_extends hrest)
        (fun x hx => hall x (List.mem_cons_of_mem _ hx)) evrec
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxtl
      · rw [← hae]; exact hd_e
      · exact hrest_ind x hxtl

private theorem peel_n_foralls_heap_eq :
    ∀ (n : Nat) {p r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      n < 9223372036854775808 →
      ObsFn W "KernelCheck::peel_n_foralls" [p, .field (n : F)] h r h' cs →
      h' = h := by
  intro n
  induction n with
  | zero =>
    intro p r h h' cs _ ev
    match Obs.«KernelCheck::peel_n_foralls».obs ev with
    | .n0 (he17 := hh) .. => exact hh
    | .other (hne19 := hne) .. => exact (hne rfl).elim
  | succ n ih =>
    intro p r h h' cs hn ev
    match Obs.«KernelCheck::peel_n_foralls».obs ev with
    | .n0 (hv14 := h0) .. =>
      have h1 := congrArg ZMod.val (Value.field.inj h0)
      rw [fval_natCast (by omega), ZMod.val_zero] at h1; omega
    | .other (v66 := vn) (op87 := op) (ev64 := evr) .. =>
      have hvn : vn = .field (n : F) := by
        have := binop_sub_one_nat (a := n + 1) (by omega) op; simpa using this
      rw [hvn] at evr
      exact ih (by omega) evr

private theorem majorSpineIsConst_of_rec_major_pins {xty r : SourceValue F}
    {rp ni : Nat} {h h' : Heap F} {cs : List (Call F)}
    (hsum : rp + ni < 9223372036854775808)
    (ev : ObsFn W "KernelModeled::rec_major_pins"
      [xty, .field (rp : F), .field (ni : F)] h r h' cs) :
    ∃ h₁, Heap.Extends h₁ h' ∧ MajorSpineIsConst h₁ xty (rp + ni) := by
  match Obs.«KernelModeled::rec_major_pins».obs ev with
  | .run (m2 := m2) (v16 := v16) (m77 := m77) (op37 := op37)
      (ev14 := ev14) (ld51 := ld51) (ev89 := ev89) (ld122 := ld122)
      (ev157 := ev157) (ev270 := ev270) (ev324 := ev324) (ev309 := ev309)
      (ev399 := ev399) (ev385 := ev385) (he423 := hh') .. =>
    subst hh'
    have hv16 : v16 = .field ((rp + ni : Nat) : F) := by
      have := binop_add_nat op37; simpa using this
    rw [hv16] at ev14
    have hm2 : m2 = h := peel_n_foralls_heap_eq (rp + ni) hsum ev14
    rcases hm2 with rfl
    have ext_rest : Heap.Extends m77 _ :=
      ev157.heap_extends.trans (ev270.heap_extends.trans (ev324.heap_extends.trans
        (ev309.heap_extends.trans (ev399.heap_extends.trans ev385.heap_extends))))
    exact ⟨m77, ext_rest, _, _, _, _, _, _, _, _, m2, _, _,
      ev89.heap_extends, ev14, ld51, ev89, ld122⟩

private theorem assert_index_vars_go_wide :
    ∀ (rem : Nat) {κ : _root_.Address → KKey} {Γ : Nat → KExpr} {k : Nat}
      {As : List KExpr} {args_ptr r : SourceValue F} {ni idx : F}
      {h h' : Heap F} {cs : List (Call F)},
      ZMod.val idx + rem = ZMod.val ni →
      ZMod.val ni < 72057594037927936 →
      As.length = rem →
      ObsFn W "KernelModeled::assert_index_vars" [args_ptr, .field ni, .field idx] h r h' cs →
      RepList kexprListEnum (fun h E p => TmExact κ 0 Γ h k E p) h As args_ptr →
      As = ((List.range rem).map fun m => .bvar (ZMod.val ni - 1 - (ZMod.val idx + m))) ∧
        h' = h := by
  intro rem
  induction rem with
  | zero =>
    intro κ Γ k As args_ptr r ni idx h h' cs hrem hni hlen ev hAs
    have hmod : Aiur.Library.U32.Goldilocks.modulus = 18446744069414584321 := rfl
    match Obs.«KernelModeled::assert_index_vars».obs ev with
    | .n0 (he27 := hh) .. =>
      subst hh
      cases As with
      | nil => exact ⟨rfl, rfl⟩
      | cons _ _ => simp at hlen
    | .other (op17 := op17) (hne29 := hne) .. =>
      rw [SubstAux.sub_ok op17] at hne
      have hv : ZMod.val (ni - idx) = 0 := by rw [SubstAux.val_sub (by omega)]; omega
      have hcz : ni - idx = 0 := ZMod.val_injective _ (by simpa using hv)
      exact absurd (congrArg Value.field hcz) hne
  | succ rem ih =>
    intro κ Γ k As args_ptr r ni idx h h' cs hrem hni hlen ev hAs
    have hmod : Aiur.Library.U32.Goldilocks.modulus = 18446744069414584321 := rfl
    have hval1 : ZMod.val (1 : F) = 1 := rfl
    match Obs.«KernelModeled::assert_index_vars».obs ev with
    | .n0 (op17 := op17) .. =>
      have hsub := SubstAux.sub_ok op17
      injection hsub with h0
      have hv : ZMod.val (ni - idx) = rem + 1 := by rw [SubstAux.val_sub (by omega)]; omega
      rw [← h0, ZMod.val_zero] at hv; omega
    | .other (ld43 := ld_cons) (ld69 := ld_bv) (op123 := op_ni1) (op115 := op_sub)
        (heq126 := heq_j) (op163 := op_inc) (ev132 := ev_rec) .. =>
      obtain ⟨A, As', hcons_eq, hA, hAs'⟩ := Lib.rep_cons_of_load hAs ld_cons
      subst hcons_eq
      obtain ⟨j, hj_eq, _, hbc⟩ := hA.bvar_of_load ld_bv
      subst hj_eq
      rw [SubstAux.sub_ok op_ni1] at op_sub
      rw [SubstAux.sub_ok op_sub] at heq_j
      injection heq_j with hj_val
      rw [SubstAux.add_ok op_inc] at ev_rec
      have hni1 : ZMod.val (ni - 1) = ZMod.val ni - 1 := SubstAux.val_sub (by omega)
      have hj_nat : ZMod.val j = ZMod.val ni - 1 - ZMod.val idx := by
        rw [hj_val, SubstAux.val_sub (by omega), hni1]
      have hA_eq : A = .bvar (ZMod.val ni - 1 - ZMod.val idx) := by
        rcases hbc with ⟨_, rfl⟩ | ⟨_, hd, _⟩
        · rw [hj_nat]
        · exact nomatch hd
      have hi1 : ZMod.val (idx + 1) = ZMod.val idx + 1 := SubstAux.val_add (by omega)
      obtain ⟨htail, hh⟩ := ih (ni := ni) (idx := idx + 1)
        (by omega) hni (by simp at hlen; omega) ev_rec hAs'
      refine ⟨?_, hh⟩
      rw [hA_eq, htail, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro m _; simp only [Function.comp_apply, hi1]; congr 1; omega

private theorem rec_major_pins_spec_wide {κ : _root_.Address → KKey} {Γ : Nat → KExpr} {E : KExpr}
    {ty_ptr r : SourceValue F} {rp ni : F} {h h' : Heap F} {cs : List (Call F)}
    (bd : Bounded cs)
    (hrp : ZMod.val rp < 288230376151711744)
    (hni : ZMod.val ni < 72057594037927936)
    (ev : ObsFn W "KernelModeled::rec_major_pins" [ty_ptr, .field rp, .field ni] h r h' cs)
    (hE : TmExact κ 0 Γ h 0 E ty_ptr) :
    ∃ iaddr ilvls_ptr pins_ptr a_ind, ∃ (inp : F), ∃ bs dom body m_maj lvls_pos As,
      r = .tuple [iaddr, ilvls_ptr, pins_ptr] ∧
      Bytes.RepAddressRef addrTy h' a_ind iaddr ∧
      RepKLevelList h' lvls_pos ilvls_ptr ∧
      E.stripPis (ZMod.val rp + ZMod.val ni) = some (bs, .forallE dom body m_maj) ∧
      dom.getAppFn = .const (κ (ixAddr a_ind)) lvls_pos ∧
      dom.getAppArgs = As ∧
      ZMod.val inp ≤ As.length ∧
      As.drop (ZMod.val inp) =
        ((List.range (ZMod.val ni)).map fun m => .bvar (ZMod.val ni - 1 - m)) ∧
      (∀ P ∈ As.take (ZMod.val inp), noLooseIn 0 (ZMod.val ni) P = true) ∧
      RepList kexprListEnum (fun h P p => TmExact κ 0 Γ h (ZMod.val rp) P p) h'
        ((As.take (ZMod.val inp)).map (Expr.lowerBVars (ZMod.val ni) 0)) pins_ptr ∧
      As.length = ZMod.val inp + ZMod.val ni ∧
      (∃ p149 m77 m141 cs155 w172 w173 w174 w175 w176 w177,
        Heap.Extends h m77 ∧ Heap.Extends m141 h' ∧
        Bytes.RepAddressRef addrTy m77 a_ind iaddr ∧
        (∀ cl ∈ cs155, cl ∈ cs) ∧
        ObsFn W "Ingress::get_ci" [iaddr] m77 p149 m141 cs155 ∧
        loadValue m141 p149 = .ok (.construct kciEnum "Induct"
          [w172, w173, .field inp, .field ni, w174, w175, w176, w177])) := by
  have hmod : Aiur.Library.U32.Goldilocks.modulus = 18446744069414584321 := rfl
  match Obs.«KernelModeled::rec_major_pins».obs ev with
  | .run (x_args := x_args) (x_iaddr := iaddr) (x_ilvls := ilvls_ptr) (m141 := m141)
      (x_inp := x_inp) (v358 := pins_ptr)
      (op37 := op_mi) (ev14 := ev_peel) (ld51 := ld_fa) (ev89 := ev_sp) (ld122 := ld_c)
      (ev157 := ev_ci) (ld151 := ld_ind) (heq245 := heq_ini) (ev270 := ev_len)
      (op292 := op_add_inp) (heq295 := heq_len) (ev324 := ev_drop) (ev309 := ev_idx)
      (he359 := hr) (ev399 := ev_take) (ev385 := ev_low) (he423 := hh) (hc424 := hc) .. =>
    subst hc hr hh heq_ini
    rw [SubstAux.add_ok op_mi] at ev_peel
    have hmi_val : ZMod.val (rp + ni) = ZMod.val rp + ZMod.val ni := SubstAux.val_add (by omega)
    obtain ⟨bs, rem, hstrip, hrem, rfl⟩ :=
      peel_n_foralls_exact (ZMod.val rp + ZMod.val ni) hmi_val ev_peel hE
    rw [Nat.zero_add] at hrem
    obtain ⟨dom, body, ℓ_maj, rfl, hdom, _, _⟩ := hrem.forallE_of_load ld_fa
    obtain ⟨hd, sp, H, As, htup, hH, hAs, hdom_eq⟩ := collect_spine_exact ev_sp hdom
    injection htup with hl; injection hl with h1 hl; injection hl with h2; subst h1 h2
    obtain ⟨a_ind, lvls_pos, rfl, ra_ind, rlvls⟩ := hH.const_of_load ld_c
    have hfn_dom : dom.getAppFn = .const (κ (ixAddr a_ind)) lvls_pos := by
      rw [hdom_eq, Expr.getAppFn_mkAppN]; rfl
    have hargs_dom : dom.getAppArgs = As := by
      rw [hdom_eq, Expr.getAppArgs_mkAppN]; rfl
    cases x_inp with
    | field inp =>
      rw [SubstAux.add_ok op_add_inp] at heq_len
      have ext_ci := ev_ci.heap_extends
      have hAs1 := RepLinkedList.mono (fun _ _ _ _ e x => x.mono e) ext_ci hAs
      have hAs_lt : As.length < 2 ^ 39 :=
        RomBound.bounded_length_lt bd
          (c := ⟨Obs.Names.«Lists::length<&KernelTypes::KExprNode>», [x_args], m141⟩)
          (by simp) (by simp) hAs1
      obtain ⟨hv257, rfl⟩ := tele_klength ev_len hAs1
      rw [hv257] at heq_len
      injection heq_len with hlen_f
      obtain ⟨hinp_le, hdrop, rfl⟩ := tele_kdrop ev_drop hAs1
      have hAs_len : As.length = ZMod.val inp + ZMod.val ni := by
        have hv := congrArg ZMod.val hlen_f
        rw [SubstAux.val_natCast (by omega), SubstAux.val_add (by omega)] at hv
        exact hv
      obtain ⟨hdrop_eq, rfl⟩ :=
        assert_index_vars_go_wide (ZMod.val ni) (ni := ni) (idx := 0) (by simp) hni
          (by simp [hAs_len]) ev_idx hdrop
      simp only [ZMod.val_zero, Nat.zero_add] at hdrop_eq
      obtain ⟨_, htake⟩ := tele_ktake (fun _ _ _ _ e x => x.mono e) ev_take hAs1
      obtain ⟨hno_take, hpins⟩ := lower_pins_spec (rp := ZMod.val rp)
        (RomBound.bounded_mono bd (fun _ hx => by simp [hx])) (by omega) ev_low htake
      have ext_tail := ev_take.heap_extends.trans ev_low.heap_extends
      have ext_sp_end := ext_ci.trans ext_tail
      exact ⟨iaddr, ilvls_ptr, pins_ptr, a_ind, inp, bs, dom, body, bmeta ℓ_maj, lvls_pos, As,
        rfl,
        Bytes.repAddressRef_heapMono₂ addrTy ext_sp_end ra_ind,
        rlvls.mono ext_sp_end,
        hstrip, hfn_dom, hargs_dom, hinp_le, hdrop_eq, hno_take, hpins, hAs_len,
        ⟨_, _, _, _, _, _, _, _, _, _, ev_sp.heap_extends, ext_tail, ra_ind,
          (fun _ hx => by simp [hx]), ev_ci, ld_ind⟩⟩
    | tuple _ | ptr _ _ | construct _ _ _ => cases op_add_inp

private theorem tmExact_hasFvar_false {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {h : Heap F} :
    ∀ {k : Nat} {E : KExpr} {p : SourceValue F},
      TmExact κ 0 Γ h k E p → E.hasFvar = false := by
  intro k E p hE
  induction hE with
  | bvarLocal _ _ _ | sort _ _ | const _ _ _ | litNat _ _ _ | litStr _ _ _ => rfl
  | bvarFree _ _ _ hd => omega
  | app _ _ _ ihf iha => simp [Expr.hasFvar, ihf, iha]
  | lam _ _ _ _ iht ihb => simp [Expr.hasFvar, iht, ihb]
  | forallE _ _ _ _ iht ihb => simp [Expr.hasFvar, iht, ihb]
  | letE _ _ _ _ _ ihv ihb =>
    have hlift : ∀ (e : KExpr) (s c : Nat),
        e.hasFvar = false → (e.liftLooseBVars s c).hasFvar = false := by
      intro e
      induction e with
      | bvar m => intro s c _; simp only [Expr.liftLooseBVars]; split <;> rfl
      | fvar _ _ => intro _ _ h; simp [Expr.hasFvar] at h
      | sort _ | const _ _ | lit _ => intro _ _ _; rfl
      | app _ _ i1 i2 =>
        intro s c h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
        simp [Expr.liftLooseBVars, Expr.hasFvar, i1 s c h.1, i2 s c h.2]
      | lam _ _ _ i1 i2 | forallE _ _ _ i1 i2 =>
        intro s c h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
        simp [Expr.liftLooseBVars, Expr.hasFvar, i1 s c h.1, i2 s (c + 1) h.2]
      | letE _ _ _ _ i1 i2 i3 =>
        intro s c h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
        simp [Expr.liftLooseBVars, Expr.hasFvar, i1 s c h.1.1, i2 s c h.1.2, i3 s (c + 1) h.2]
      | proj _ _ _ i1 => intro s c h; exact i1 s c h
    have hinst : ∀ (e v : KExpr) (j : Nat),
        e.hasFvar = false → v.hasFvar = false → (e.instantiate1Lift v j).hasFvar = false := by
      intro e v
      induction e with
      | bvar m =>
        intro j _ hv
        simp only [Expr.instantiate1Lift]
        split
        · exact hlift v j 0 hv
        · split <;> rfl
      | fvar _ _ => intro _ he _; simp [Expr.hasFvar] at he
      | sort _ | const _ _ | lit _ => intro _ _ _; rfl
      | app _ _ i1 i2 =>
        intro j he hv; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at he
        simp [Expr.instantiate1Lift, Expr.hasFvar, i1 j he.1 hv, i2 j he.2 hv]
      | lam _ _ _ i1 i2 | forallE _ _ _ i1 i2 =>
        intro j he hv; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at he
        simp [Expr.instantiate1Lift, Expr.hasFvar, i1 j he.1 hv, i2 (j + 1) he.2 hv]
      | letE _ _ _ _ i1 i2 i3 =>
        intro j he hv; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at he
        simp [Expr.instantiate1Lift, Expr.hasFvar, i1 j he.1.1 hv, i2 j he.1.2 hv, i3 (j + 1) he.2 hv]
      | proj _ _ _ i1 => intro j he hv; exact i1 j he hv
    exact hinst _ _ 0 ihb ihv
  | proj _ _ _ ihe => exact ihe

private theorem validate_expr_well_scoped_tmExact_depth {κ : _root_.Address → KKey}
    {Γ₀ Γ₁ : Nat → KExpr} {h₀ : Heap F} {d₁ : Nat} :
    ∀ {k₀ : Nat} {E : KExpr} {pe : SourceValue F},
      TmExact κ 0 Γ₀ h₀ k₀ E pe →
      ∀ {depth nl : Nat} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)},
        (∀ steps, RomBound.HeapDescent h₀ (.enum kexprEnum) pe steps → depth + steps < 549755813888) →
        Heap.Extends h₀ h →
        ObsFn W "KernelCheck::validate_expr_well_scoped"
          [pe, .field (depth : F), .field (nl : F)] h r h' cs →
        TmExact κ d₁ Γ₁ h₀ depth E pe := by
  have hsub_desc : ∀ {addr : Nat} {tag : String} {fs : List (SourceValue F)} {child : SourceValue F}
      {steps : Nat},
      h₀[addr]? = some (.construct kexprEnum tag fs) → child ∈ fs →
      RomBound.HeapDescent h₀ (.enum kexprEnum) child steps →
      RomBound.HeapDescent h₀ (.enum kexprEnum) (.ptr (.enum kexprEnum) addr) (steps + 1) := by
    intro addr tag fs child steps hcell hmem hd
    exact .down hcell (by simp [Value.type]) (by simp [RomBound.cellArgs, hmem]) hd
  intro k₀ E pe hE
  induction hE with
  | @bvarLocal _ addr i cell hs hi =>
    intro depth nl h h' r cs hdep ext ev
    have hld0 : loadValue h (.ptr (.enum kexprEnum) addr) =
        .ok (.construct kexprEnum "BVar" [.field i]) := by
      simp [loadValue, ext.getElem?_eq cell]
    have hd_lt : depth < 549755813888 := by
      have := hdep 0 (.here cell (by simp [Value.type])); omega
    match Obs.«KernelCheck::validate_expr_well_scoped».obs ev with
    | .BVar (ld12 := ld) (ev49 := ev_lt) (heq72 := heq1) .. =>
      have hv := Except.ok.inj (hld0.symm.trans ld)
      simp only [kexprEnum, Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv
      subst hv
      rw [heq1] at ev_lt
      obtain ⟨-, -, hiff, -, -⟩ := Lib.less_than_fields_field ev_lt
      have hlt := hiff.mp rfl
      rw [fval_natCast (by omega)] at hlt
      exact .bvarLocal cell hs hlt
    | .Srt (ld12 := ld) .. | .Const (ld12 := ld) .. | .App (ld12 := ld) ..
    | .Lam (ld12 := ld) .. | .Forall (ld12 := ld) .. | .Let (ld12 := ld) ..
    | .Lit (ld12 := ld) .. | .Proj (ld12 := ld) .. =>
      have hv := Except.ok.inj (hld0.symm.trans ld); simp [kexprEnum] at hv
  | bvarFree _ _ _ hd => omega
  | sort cell rl => intro _ _ _ _ _ _ _ _ _; exact .sort cell rl
  | const cell ra rls => intro _ _ _ _ _ _ _ _ _; exact .const cell ra rls
  | @app _ addr fp ap _ _ cell _ _ ihf iha =>
    intro depth nl h h' r cs hdep ext ev
    have hld0 : loadValue h (.ptr (.enum kexprEnum) addr) =
        .ok (.construct kexprEnum "App" [fp, ap]) := by
      simp [loadValue, ext.getElem?_eq cell]
    match Obs.«KernelCheck::validate_expr_well_scoped».obs ev with
    | .App (ld12 := ld) (ev271 := ev_f) (ev301 := ev_a) .. =>
      have hv := Except.ok.inj (hld0.symm.trans ld)
      simp only [kexprEnum, Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact .app cell
        (ihf (fun s hd => by have := hdep (s + 1) (hsub_desc cell (by simp) hd); omega) ext ev_f)
        (iha (fun s hd => by have := hdep (s + 1) (hsub_desc cell (by simp) hd); omega)
          (ext.trans ev_f.heap_extends) ev_a)
    | .BVar (ld12 := ld) .. | .Srt (ld12 := ld) .. | .Const (ld12 := ld) ..
    | .Lam (ld12 := ld) .. | .Forall (ld12 := ld) .. | .Let (ld12 := ld) ..
    | .Lit (ld12 := ld) .. | .Proj (ld12 := ld) .. =>
      have hv := Except.ok.inj (hld0.symm.trans ld); simp [kexprEnum] at hv
  | @lam _ addr tp bp lp _ _ _ cell _ _ rl iht ihb =>
    intro depth nl h h' r cs hdep ext ev
    have hld0 : loadValue h (.ptr (.enum kexprEnum) addr) =
        .ok (.construct kexprEnum "Lam" [tp, bp, lp]) := by
      simp [loadValue, ext.getElem?_eq cell]
    match Obs.«KernelCheck::validate_expr_well_scoped».obs ev with
    | .Lam (ld12 := ld) (ev362 := ev_l) (ev392 := ev_t) (op446 := op1) (ev422 := ev_b) .. =>
      have hv := Except.ok.inj (hld0.symm.trans ld)
      simp only [kexprEnum, Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      have hd1 : _ = Value.field ((depth + 1 : Nat) : F) := Decl.evalBinOp_add_one depth op1
      rw [hd1] at ev_b
      exact .lam cell
        (iht (fun s hd => by have := hdep (s + 1) (hsub_desc cell (by simp) hd); omega)
          (ext.trans ev_l.heap_extends) ev_t)
        (ihb (fun s hd => by have := hdep (s + 1) (hsub_desc cell (by simp) hd); omega)
          (ext.trans (ev_l.heap_extends.trans ev_t.heap_extends)) ev_b) rl
    | .BVar (ld12 := ld) .. | .Srt (ld12 := ld) .. | .Const (ld12 := ld) .. | .App (ld12 := ld) ..
    | .Forall (ld12 := ld) .. | .Let (ld12 := ld) .. | .Lit (ld12 := ld) .. | .Proj (ld12 := ld) .. =>
      have hv := Except.ok.inj (hld0.symm.trans ld); simp [kexprEnum] at hv
  | @forallE _ addr tp bp lp _ _ _ cell _ _ rl iht ihb =>
    intro depth nl h h' r cs hdep ext ev
    have hld0 : loadValue h (.ptr (.enum kexprEnum) addr) =
        .ok (.construct kexprEnum "Forall" [tp, bp, lp]) := by
      simp [loadValue, ext.getElem?_eq cell]
    match Obs.«KernelCheck::validate_expr_well_scoped».obs ev with
    | .Forall (ld12 := ld) (ev491 := ev_l) (ev521 := ev_t) (op575 := op1) (ev551 := ev_b) .. =>
      have hv := Except.ok.inj (hld0.symm.trans ld)
      simp only [kexprEnum, Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      have hd1 : _ = Value.field ((depth + 1 : Nat) : F) := Decl.evalBinOp_add_one depth op1
      rw [hd1] at ev_b
      exact .forallE cell
        (iht (fun s hd => by have := hdep (s + 1) (hsub_desc cell (by simp) hd); omega)
          (ext.trans ev_l.heap_extends) ev_t)
        (ihb (fun s hd => by have := hdep (s + 1) (hsub_desc cell (by simp) hd); omega)
          (ext.trans (ev_l.heap_extends.trans ev_t.heap_extends)) ev_b) rl
    | .BVar (ld12 := ld) .. | .Srt (ld12 := ld) .. | .Const (ld12 := ld) .. | .App (ld12 := ld) ..
    | .Lam (ld12 := ld) .. | .Let (ld12 := ld) .. | .Lit (ld12 := ld) .. | .Proj (ld12 := ld) .. =>
      have hv := Except.ok.inj (hld0.symm.trans ld); simp [kexprEnum] at hv
  | @letE _ addr tp vp bp _ _ _ cell _ _ _ iht ihv ihb =>
    intro depth nl h h' r cs hdep ext ev
    have hld0 : loadValue h (.ptr (.enum kexprEnum) addr) =
        .ok (.construct kexprEnum "Let" [tp, vp, bp]) := by
      simp [loadValue, ext.getElem?_eq cell]
    match Obs.«KernelCheck::validate_expr_well_scoped».obs ev with
    | .Let (ld12 := ld) (ev620 := ev_t) (ev658 := ev_v) (op712 := op1) (ev688 := ev_b) .. =>
      have hv := Except.ok.inj (hld0.symm.trans ld)
      simp only [kexprEnum, Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      have hd1 : _ = Value.field ((depth + 1 : Nat) : F) := Decl.evalBinOp_add_one depth op1
      rw [hd1] at ev_b
      exact .letE cell
        (iht (fun s hd => by have := hdep (s + 1) (hsub_desc cell (by simp) hd); omega) ext ev_t)
        (ihv (fun s hd => by have := hdep (s + 1) (hsub_desc cell (by simp) hd); omega)
          (ext.trans ev_t.heap_extends) ev_v)
        (ihb (fun s hd => by have := hdep (s + 1) (hsub_desc cell (by simp) hd); omega)
          (ext.trans (ev_t.heap_extends.trans ev_v.heap_extends)) ev_b)
    | .BVar (ld12 := ld) .. | .Srt (ld12 := ld) .. | .Const (ld12 := ld) .. | .App (ld12 := ld) ..
    | .Lam (ld12 := ld) .. | .Forall (ld12 := ld) .. | .Lit (ld12 := ld) .. | .Proj (ld12 := ld) .. =>
      have hv := Except.ok.inj (hld0.symm.trans ld); simp [kexprEnum] at hv
  | litNat cell rl hc => intro _ _ _ _ _ _ _ _ _; exact .litNat cell rl hc
  | litStr cell rb hs => intro _ _ _ _ _ _ _ _ _; exact .litStr cell rb hs
  | @proj _ addr ap ep _ i _ _ _ cell ra _ ihe =>
    intro depth nl h h' r cs hdep ext ev
    have hld0 : loadValue h (.ptr (.enum kexprEnum) addr) =
        .ok (.construct kexprEnum "Proj" [ap, .field i, ep]) := by
      simp [loadValue, ext.getElem?_eq cell]
    match Obs.«KernelCheck::validate_expr_well_scoped».obs ev with
    | .Proj (ld12 := ld) (ev769 := ev_e) .. =>
      have hv := Except.ok.inj (hld0.symm.trans ld)
      simp only [kexprEnum, Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv
      obtain ⟨_, _, rfl⟩ := hv
      exact .proj cell ra
        (ihe (fun s hd => by have := hdep (s + 1) (hsub_desc cell (by simp) hd); omega) ext ev_e)
    | .BVar (ld12 := ld) .. | .Srt (ld12 := ld) .. | .Const (ld12 := ld) .. | .App (ld12 := ld) ..
    | .Lam (ld12 := ld) .. | .Forall (ld12 := ld) .. | .Let (ld12 := ld) .. | .Lit (ld12 := ld) .. =>
      have hv := Except.ok.inj (hld0.symm.trans ld); simp [kexprEnum] at hv

private theorem tmCExact_of_validate_ws {κ : _root_.Address → KKey} {h : Heap F}
    {E : KExpr} {p r : SourceValue F} {nl : Nat} {h' : Heap F} {cs : List (Call F)}
    (hE : TmOExact κ h E p)
    (hdep : ∀ steps, RomBound.HeapDescent h (.enum kexprEnum) p steps → 0 + steps < 549755813888)
    (ev : ObsFn W "KernelCheck::validate_expr_well_scoped"
      [p, .field ((0 : Nat) : F), .field (nl : F)] h r h' cs) :
    TmCExact κ h E p := by
  obtain ⟨k, hEk⟩ := hE
  intro d Γ
  exact validate_expr_well_scoped_tmExact_depth hEk hdep (Heap.Extends.refl h) ev

private theorem peelForalls_of_stripPis :
    ∀ (n : Nat) {E rem : KExpr} {bs : List (KExpr × BinderMeta)},
      E.stripPis n = some (bs, rem) → peelForalls n E = some rem
  | 0, E, rem, bs, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    simp [peelForalls, h.2]
  | n + 1, .forallE d b m, rem, bs, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', rem'⟩, h', heq⟩ := h
    injection heq with _ hr; subst hr
    simpa [peelForalls] using peelForalls_of_stripPis n h'
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _ _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h =>
    nomatch h

private theorem binderDomAfter_of_stripPis {n : Nat} {E dom body : KExpr}
    {bs : List (KExpr × BinderMeta)} {m : BinderMeta}
    (h : E.stripPis n = some (bs, .forallE dom body m)) :
    binderDomAfter n E = some dom := by
  unfold binderDomAfter
  rw [peelForalls_of_stripPis n h]

private theorem build_all_minors_rawLen {rootCalls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ R : Ixon.Env}
    (ht : t.check = .ok ()) (hwf : t.wf = true)
    (hS : LoadedReads.RunStore rootCalls E₀) (hH : LoadedReads.HashedRecordsStored rootCalls E₀)
    (hbd : Bounded rootCalls)
    (hRagree : ∀ y c c', recordOf R y = some c → recordOf E₀ y = some c' → c = c')
    (hcl : UsedClosed R) (hlv : StoreLevelsOk t E₀ (Held R))
    {es : List FlatEntry} {xrc xflat xfop xnrp xnmot xmb xelim r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hsub : ∀ cl ∈ cs, cl ∈ rootCalls)
    (hes : RepList flatListEnum (FlatEntryRepExact (Core.keyOf t)) h es xflat)
    (hall : ∀ e ∈ es, Held R e.addr ∧ ∃ info, indDataAt t E₀ e.addr = some (some info))
    (ev : ObsFn W "KernelCheck::build_all_minors"
      [xrc, xflat, xfop, xnrp, xnmot, xmb, xelim] h r h' cs) :
    ∃ tot : Nat,
      flatTotalCtors (ReconView.ofStore t E₀) es = some tot ∧
      RepList kexprListEnum (fun _ (_ : Unit) _ => True) h' (List.replicate tot ()) r := by
  match Obs.«KernelCheck::build_all_minors».obs ev with
  | .run (cs4 := cs1) (ev6 := evw) (hc85 := hc) .. =>
    exact build_all_minors_walk_rawLen ht hwf hS hH hbd hRagree hcl hlv es
      (fun cl hcl' => hsub cl (mem_of_eq hc (by mro_call_mem))) hes hall evw

private theorem compare_rules_nfields_spec {rootCalls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ R : Ixon.Env}
    (ht : t.check = .ok ()) (hwf : t.wf = true)
    (hS : LoadedReads.RunStore rootCalls E₀) (hH : LoadedReads.HashedRecordsStored rootCalls E₀)
    (hbd : Bounded rootCalls)
    (hRagree : ∀ y c c', recordOf R y = some c → recordOf E₀ y = some c' → c = c')
    (hcl : UsedClosed R) (hlv : StoreLevelsOk t E₀ (Held R))
    {rb : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {nl : Nat} {base : F}
    {ba : Bytes.Address} {idx numCtors nP nMot nMin minorOff : Nat}
    {xblk xelim xty : SourceValue F}
    (hidx : idx < 18446744069414584321) (hSba : Held R (ixAddr ba)) :
    ∀ (rus : List Ixon.RecursorRule) (cbs : List KExpr) (pos : Nat)
      {xst xcan r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      rus.length ≤ cbs.length →
      pos + rus.length < 18446744069414584321 →
      (∀ cl ∈ cs, cl ∈ rootCalls) →
      Bytes.RepAddressRef addrTy h ba xblk →
      RecRulesRep t E₀ (Held R) rb crb rs nl base h pos rus xst →
      RepList kexprListEnum (TmOExact (Core.keyOf t)) h cbs xcan →
      ObsFn W "KernelCheck::compare_rules"
        [xst, xcan, .field (nP : F), .field (nMot : F), .field (nMin : F),
          xblk, .field (idx : F), .field (numCtors : F), .field (pos : F), xelim, xty,
          .field (minorOff : F)] h r h' cs →
      ∀ (i : Nat) (ru : Ixon.RecursorRule), rus[i]? = some ru →
        ∃ cb' ms' ind' ct cty cnp,
          recordOf E₀ (ixAddr ba) = some cb' ∧
          cb'.info = .muts ms' ∧
          ms'[idx]? = some (.indc ind') ∧
          ind'.ctors[pos + i]? = some ct ∧
          ru.fields.toNat = ct.fields.toNat ∧
          ctorAt t E₀ (ixAddr ba) idx (pos + i) = some (cty, cnp) ∧
          ∃ (h₁ h₂ : Heap F) (b_b : Bytes.Address) (bp ptr : SourceValue F)
            (cs₁ : List (Call F)) (cnl cnf : Nat) (xty xblk' xcidx xuns : SourceValue F),
            (∀ cl ∈ cs₁, cl ∈ rootCalls) ∧
            Bytes.RepAddressRef addrTy h₁ b_b bp ∧
            ixAddr b_b = ixAddr ba ∧
            pos + i < 18446744069414584321 ∧
            ObsFn W "Ingress::get_ci_cprj" [bp, .field (idx : F), .field ((pos + i : Nat) : F)]
              h₁ ptr h₂ cs₁ ∧
            loadValue h₂ ptr = .ok (.construct kciEnum "Ctor"
              [.field (cnl : F), xty, xblk', .field (idx : F), xcidx, .field (cnp : F),
                .field (cnf : F), xuns]) ∧
            TmOExact (Core.keyOf t) h₂ cty xty := by
  intro rus
  induction rus with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi; cases hi
  | cons ru rest ih =>
    intro cbs pos xst xcan r h h' cs hlen hpos_lt hsub rba hrrep hcbs ev
    match Obs.«KernelCheck::compare_rules».obs ev with
    | .Nil (ld12 := ld12) .. =>
      cases hrrep with
      | cons cell _ _ => exact absurd (Core.load_cell cell ld12).1 (by decide)
    | .Cons_Nil (ld302 := ld302) (ev125 := ev125) (ev165 := ev165) .. =>
      have e0 := ev125.heap_extends.trans ev165.heap_extends
      have hcbs_nil := Core.RepList.nil_of_load
        (repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext hx => hx.mono ext) e0 hcbs) ld302
      subst hcbs_nil
      simp at hlen
    | .Cons_Cons (x_cidx := xcidx) (x_nf := xnf) (x_c_nf := xcnf)
        (m115 := m115) (cs123 := cs123) (m150 := m150) (p157 := p157) (cs163 := cs163)
        (v648 := v648) (m600 := m600) (cs637 := cs637)
        (ld12 := ld12) (heq100 := heq_cidx) (ev125 := ev125)
        (ev165 := ev165) (ld159 := ld159) (heq288 := heq_nf) (ld302 := ld302)
        (ev390 := ev390) (ev439 := ev439) (ev507 := ev507)
        (ev553 := ev553) (ev610 := ev610)
        (op721 := op721) (ev639 := ev639) (hc744 := hc) .. =>
      cases hrrep with
      | cons cell hhead htail =>
        obtain ⟨_, hxs⟩ := Core.load_cell cell ld12
        injection hxs with hv_eq hxs; injection hxs with hrest_eq _
        subst hrest_eq
        obtain ⟨rhs, rhsPtr, hv_mk, hnf_lt, -, -, -⟩ := hhead
        rw [hv_mk] at hv_eq
        injection hv_eq with _ _ hmk_args
        injection hmk_args with hcidx_eq hmk_args
        injection hmk_args with hnf_eq hmk_args
        subst hcidx_eq hnf_eq
        have rba115 := Bytes.repAddressRef_heapMono₂ addrTy ev125.heap_extends rba
        have hsub163 : ∀ cl ∈ cs163, cl ∈ rootCalls :=
          fun cl hcl' => hsub cl (by rw [hc]; simp [hcl'])
        have hbd163 : Bounded cs163 := RomBound.bounded_mono hbd hsub163
        have hpos_lt' : pos < 18446744069414584321 := by simp at hpos_lt; omega
        obtain ⟨cty, cnl, cnp, cnf, xty_c, xblk_c, _, xcidx_c, xuns_c, hci_shape, hctAt, -, -, -, hcnf_lt, htm_cty, -, -, -⟩ :=
          ctorLoad_ofStore ht hwf hS hH hbd hRagree hcl hlv hidx hpos_lt' hsub163 hSba rba115
            ev165 ld159
        obtain ⟨-, -, -, blkBytes, cb', ms', ind', ct, _, v, hhB, haB, hexB, -, hcb', hms', hct',
          -, hld_v, hrawC, _, _, _, _, -⟩ :=
          Ingress.get_ci_cprj_origin_spec hbd163 rba115 ev165
        obtain ⟨cb'', _, _, hbl, -⟩ := Claim.get_ci_cprj_head rba115 ev165
        have hcbE' : recordOf E₀ (ixAddr ba) = some cb'' := ((hbl.mono hsub163).stored hH).1
        have hcbEq : cb' = cb'' :=
          hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hcbE')
            (Core.hashed_mono hsub163 hhB) haB hexB
        subst hcbEq
        have hcbE : recordOf E₀ (ixAddr ba) = some cb' := hcbE'
        have hms_arr : ms'[idx]? = some (.indc ind') := by
          rw [← Array.getElem?_toList, ← fval_natCast hidx]; exact hms'
        have hct_arr : ind'.ctors[pos]? = some ct := by
          rw [← Array.getElem?_toList, ← fval_natCast hpos_lt']; exact hct'
        have hv_eq2 := Except.ok.inj (hld_v.symm.trans ld159)
        have hnf_eq_ct : ru.fields.toNat = ct.fields.toNat := by
          obtain ⟨_, _, _, hnf_ct, -, _, _, _, _, _, hv_raw, -⟩ := hrawC
          rw [hv_raw] at hv_eq2
          simp only [kciEnum, Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv_eq2
          obtain ⟨_, _, _, _, _, _, h7, _⟩ := hv_eq2
          exact natCast_inj_mod (by omega) (by omega) (Value.field.inj (heq_nf.trans h7.symm))
        have e_150 : Heap.Extends h m150 := ev125.heap_extends.trans ev165.heap_extends
        obtain ⟨_, cbs_rest, rfl, -, hcbs_rest⟩ := Core.RepList.cons_of_load
          (repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext hx => hx.mono ext) e_150 hcbs) ld302
        have ext_150_600 : Heap.Extends m150 m600 :=
          ev390.heap_extends.trans (ev439.heap_extends.trans (ev507.heap_extends.trans
            (ev553.heap_extends.trans ev610.heap_extends)))
        have ext_600 : Heap.Extends h m600 := e_150.trans ext_150_600
        have hv648 : v648 = .field (((pos + 1 : Nat) : F)) := Decl.evalBinOp_add_one pos op721
        rw [hv648] at ev639
        have hrest_res := ih cbs_rest (pos + 1) (by simp at hlen; omega)
          (by simp at hpos_lt ⊢; omega)
          (fun cl hcl' => hsub cl (by rw [hc]; simp [hcl']))
          (Bytes.repAddressRef_heapMono₂ addrTy ext_600 rba)
          (htail.mono ext_600)
          (repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext hx => hx.mono ext) ext_150_600 hcbs_rest)
          ev639
        intro i ru' hi
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
          refine ⟨cb', ms', ind', ct, cty, cnp, hcbE, hcb', hms_arr, hct_arr, hnf_eq_ct, hctAt,
            m115, m150, ba, xblk, p157, cs163, cnl, cnf, xty_c, xblk_c, xcidx_c, xuns_c,
            hsub163, rba115, rfl, hpos_lt', ?_, hci_shape ▸ ld159, htm_cty⟩
          simpa using ev165
        | succ i =>
          simp only [List.getElem?_cons_succ] at hi
          have hres := hrest_res i ru' hi
          simpa only [show pos + 1 + i = pos + (i + 1) by omega] using hres

/-- Pass-1 per-member payload extracted from `KernelModeled::check_recs` over `R'`. -/
private structure Pass1RecData (rootCalls : List (Call F)) (t : Ix.Kernel.RoleTable)
    (E₀ R' : Ixon.Env) (rb : _root_.Address) (crb : Ixon.Constant) (rs : Array Ixon.MutConst)
    (as_t : List Bytes.Address) (np bnl off : Nat) (lim : Option Nat)
    (k : Nat) (rc : Ixon.Recursor) : Type where
  k_false : rc.k = false
  unsafe_false : rc.isUnsafe = false
  params_eq : rc.params.toNat = np
  motives_eq : rc.motives.toNat = rs.size
  motives_gt_one : 1 < rs.size
  ta_le_mot : as_t.length ≤ rs.size
  lvls_eq : rc.lvls.toNat = bnl + off
  lvls_lt : rc.lvls.toNat < 4294967296
  params_lt : rc.params.toNat < 72057594037927936
  indices_lt : rc.indices.toNat < 72057594037927936
  motives_lt : rc.motives.toNat < 72057594037927936
  minors_lt : rc.minors.toNat < 72057594037927936
  ty : KExpr
  ty_loaded : loadedAt t (fun x => E₀.blobs.get? x) crb (blockSelf t rb rs) rc.lvls.toNat
    (mutsRoot rs k) rc.typ = some ty
  ty_hasFvar : ty.hasFvar = false
  ty_loose : ty.looseBVarsBounded 0 = true
  ty_lvls : ty.allLevelParamsDefined (List.range (bnl + off)) = true
  ty_letFree : letFree ty = true
  ty_no_self_fam : ∀ i rc', rs[i]? = some (.recr rc') →
    ty.mentionsConst (Core.keyOf t (IxVM.V05.memberAddr rb i (.recr rc'))) = false
  motive_body : KExpr
  motive_peel : peelForalls (np + rs.size + rc.minors.toNat + rc.indices.toNat + 1) ty =
    some motive_body
  motive_fn : motive_body.getAppFn =
    .bvar (np + rs.size + rc.minors.toNat + rc.indices.toNat - (np + k))
  rules_ws : ∀ (j : Nat) (ru : Ixon.RecursorRule), rc.rules[j]? = some ru →
    ∃ rhs,
      loadedAt t (fun x => E₀.blobs.get? x) crb (blockSelf t rb rs) rc.lvls.toNat
        (mutsRoot rs k + 1 + ((j : Nat) : F)) ru.rhs = some rhs ∧
      rhs.hasFvar = false ∧
      rhs.looseBVarsBounded 0 = true ∧
      rhs.allLevelParamsDefined (List.range (bnl + off)) = true ∧
      letFree rhs = true
  paddr : _root_.Address
  pInfo : IndData
  pInfo_at : indDataAt t E₀ paddr = some (some pInfo)
  paddr_held : Held R' paddr
  pblk_held : Held R' pInfo.blk
  paddr_load_obs : ∃ (h₁ h₂ : Heap F) (a_b : Bytes.Address) (ap ptr : SourceValue F)
      (cs₁ : List (Call F)) (nl ty_p np_v ni_v nc_v u_v blk_v idx_v : SourceValue F),
    (∀ cl ∈ cs₁, cl ∈ rootCalls) ∧
    Bytes.RepAddressRef addrTy h₁ a_b ap ∧
    ixAddr a_b = paddr ∧
    ObsFn W "Ingress::get_ci" [ap] h₁ ptr h₂ cs₁ ∧
    loadValue h₂ ptr = .ok (.construct kciEnum "Induct"
      [nl, ty_p, np_v, ni_v, nc_v, u_v, blk_v, idx_v]) ∧
    TmOExact (Core.keyOf t) h₂ pInfo.ty ty_p
  pnp_lt : pInfo.np < 72057594037927936
  pnctors_lt : pInfo.nctors < 72057594037927936
  pidx_lt : pInfo.idx < 72057594037927936
  indices_eq : rc.indices.toNat = pInfo.ni
  rules_len : rc.rules.size = pInfo.nctors
  maj_bs : List (KExpr × BinderMeta)
  maj_dom : KExpr
  maj_body : KExpr
  maj_bm : BinderMeta
  maj_lvls : List KLevel
  maj_args : List KExpr
  maj_strip : ty.stripPis (np + rs.size + rc.minors.toNat + pInfo.ni) =
    some (maj_bs, .forallE maj_dom maj_body maj_bm)
  maj_fn : maj_dom.getAppFn = .const (Core.keyOf t paddr) maj_lvls
  maj_args_eq : maj_dom.getAppArgs = maj_args
  maj_args_len : maj_args.length = pInfo.np + pInfo.ni
  maj_args_drop : maj_args.drop pInfo.np =
    (List.range pInfo.ni).map (fun m => .bvar (pInfo.ni - 1 - m))
  maj_pins_noLoose : ∀ P ∈ maj_args.take pInfo.np,
    noLooseIn 0 pInfo.ni P = true ∧
    noLooseIn 0 (rs.size + rc.minors.toNat) (P.lowerBVars pInfo.ni 0) = true
  sort_obs : ∃ (xrc xty r_ws r_sort : SourceValue F) (h_ws h_ws' h_s h_s' : Heap F)
      (cs_ws cs_s : List (Call F)),
    Heap.Extends h_ws h_s ∧
    (∀ cl ∈ cs_ws, cl ∈ rootCalls) ∧ (∀ cl ∈ cs_s, cl ∈ rootCalls) ∧
    TmCExact (Core.keyOf t) h_ws ty xty ∧
    (∀ a, Core.AddrIn h_ws xty a →
      ∃ i ∈ usedRefIdxs crb, crb.refs.toList[i]? = some (ixAddr a)) ∧
    ObsFn W "KernelCheck::validate_expr_well_scoped"
      [xty, .field 0, .field ((bnl + off : Nat) : F)] h_ws r_ws h_ws' cs_ws ∧
    RCRep t lim h_s xrc ∧
    ∃ typesPtr, TypesRep (Core.keyOf t) (fun _ => .sort .zero) h_s 0 typesPtr ∧
      ObsFn W "KernelInfer::k_ensure_sort" [xrc, xty, typesPtr] h_s r_sort h_s' cs_s
  header_lets_obs : ∃ (h_pre h_ci h_ws h_ws' h_rws h_hl h_hl' : Heap F) (a_r : Bytes.Address)
      (xr_a ptr xty xod r_ws r_rws r_hl : SourceValue F)
      (cs_ci cs_ws cs_rws cs_hl : List (Call F))
      (xnl xrnp xni xnmot xnmin xrules xkf xruns xrb xk : SourceValue F),
    Heap.Extends h_ci h_ws ∧
    Heap.Extends h_ci h_ws' ∧
    Heap.Extends h_ci h_hl ∧
    (∀ cl ∈ cs_ci, cl ∈ rootCalls) ∧
    (⟨"KernelCheck::validate_expr_well_scoped",
      [xty, .field 0, .field (rc.lvls.toNat : F)], h_ws⟩ : Call F) ∈ rootCalls ∧
    (∀ cl ∈ cs_rws, cl ∈ rootCalls) ∧
    (∀ cl ∈ cs_hl, cl ∈ rootCalls) ∧
    Bytes.RepAddressRef addrTy h_pre a_r xr_a ∧
    ixAddr a_r = IxVM.V05.memberAddr rb k (.recr rc) ∧
    ObsFn W "Ingress::get_ci" [xr_a] h_pre ptr h_ci cs_ci ∧
    loadValue h_ci ptr = .ok (.construct kciEnum "Rec"
      [xnl, xty, xrnp, xni, xnmot, xnmin, xrules, xkf, xruns, xrb, xk]) ∧
    ObsFn W "KernelCheck::validate_expr_well_scoped"
      [xty, .field 0, .field (rc.lvls.toNat : F)] h_ws r_ws h_ws' cs_ws ∧
    ObsFn W "KernelCheck::check_rec_rules_wellscoped"
      [xrules, xod, .field (rc.lvls.toNat : F)] h_ws' r_rws h_rws cs_rws ∧
    ObsFn W "KernelCheck::check_rec_header_lets"
      [xty, .field (rc.params.toNat : F), .field (rc.motives.toNat : F),
        .field (rc.minors.toNat : F), .field (rc.indices.toNat : F)] h_hl r_hl h_hl' cs_hl
  /-- Exact `check_recursor_canonical_at` event bundled with its heap witnesses (for `prim = B`
  and Pass-2 reconstruction). -/
  canon_raw : ∃ (xrc xty xrules xblk xr_a xpty xp_uns xpb_a xi_a xform r_c : SourceValue F)
      (h_c h_c' : Heap F) (cs_c : List (Call F))
      (a_r ba_r a_p ba_p : Bytes.Address) (h_maj : Heap F)
      (q_concl v_concl : SourceValue F),
    (∀ cl ∈ cs_c, cl ∈ rootCalls) ∧
    ixAddr a_r = IxVM.V05.memberAddr rb k (.recr rc) ∧
    ixAddr ba_r = rb ∧
    ixAddr a_p = paddr ∧
    ixAddr ba_p = pInfo.blk ∧
    Bytes.RepAddressRef addrTy h_c a_r xr_a ∧
    Bytes.RepAddressRef addrTy h_c ba_r xblk ∧
    Bytes.RepAddressRef addrTy h_c a_p xi_a ∧
    Bytes.RepAddressRef addrTy h_c ba_p xpb_a ∧
    TmOExact (Core.keyOf t) h_c ty xty ∧
    AddrIn (Held R') (Core.keyOf t) ty ∧
    RecRulesRep t E₀ (Held R') rb crb rs rc.lvls.toNat (mutsRoot rs k) h_c 0 rc.rules.toList
      xrules ∧
    Heap.Extends h_maj h_c ∧
    MajorSpineIsConst h_maj xty (np + rs.size + rc.minors.toNat + pInfo.ni) ∧
    HeapForalls h_c (np + rs.size + rc.minors.toNat + pInfo.ni + 1) xty q_concl ∧
    loadValue h_c q_concl = .ok v_concl ∧
    (∀ d b l, v_concl ≠ .construct kexprEnum "Forall" [d, b, l]) ∧
    (∀ a_t0, as_t[0]? = some a_t0 →
      ∃ q_m0 xd0 bp0 lp0,
        HeapForalls h_c np xty q_m0 ∧
        loadValue h_c q_m0 = .ok (.construct kexprEnum "Forall" [xd0, bp0, lp0]) ∧
        HeapMotiveCarrier h_c xd0 (ixAddr a_t0)) ∧
    ObsFn W "KernelCheck::check_recursor_canonical_at"
      [xrc,
        .construct kciEnum "Rec"
          [.field (rc.lvls.toNat : F), xty, .field (np : F), .field (pInfo.ni : F),
            .field (rs.size : F), .field (rc.minors.toNat : F), xrules,
            .field 0, .field 0, xblk, .field (k : F)],
        xr_a,
        .construct kciEnum "Induct"
          [.field (pInfo.nl : F), xpty, .field (pInfo.np : F), .field (pInfo.ni : F),
            .field (pInfo.nctors : F), xp_uns, xpb_a, .field (pInfo.idx : F)],
        xi_a, .field (off : F), .field (bnl : F), xform] h_c r_c h_c' cs_c

private theorem recRulesRep_toRepList {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    {S : _root_.Address → Prop} {rb : _root_.Address} {crb : Ixon.Constant}
    {rs : Array Ixon.MutConst} {nl : Nat} {base : F} {h : Heap F} :
    ∀ {j : Nat} {rus : List Ixon.RecursorRule} {p : SourceValue F},
      RecRulesRep t E₀ S rb crb rs nl base h j rus p →
      RepList krrListEnum (fun _ _ _ => True) h rus p
  | _, _, _, .nil cell => .nil cell
  | _, _, _, .cons cell _ tail => .cons cell trivial (recRulesRep_toRepList tail)

private theorem check_recs_pass1 {rootCalls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ R' : Ixon.Env} {rb : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {as_t as_fam : List Bytes.Address} {np bnl off : Nat} {lim : Option Nat}
    {xrc xta xblk xfam : SourceValue F}
    (ht : t.check = .ok ()) (hwf : t.wf = true)
    (hS : LoadedReads.RunStore rootCalls E₀) (hH : LoadedReads.HashedRecordsStored rootCalls E₀)
    (hbd : Bounded rootCalls)
    (hR'agree : ∀ y c c', recordOf R' y = some c → recordOf E₀ y = some c' → c = c')
    (hcl' : UsedClosed R') (hlv' : StoreLevelsOk t E₀ (Held R'))
    (hSrb : Held R' rb) (hcrbE : recordOf E₀ rb = some crb) (hmuts : crb.info = .muts rs)
    (hnp_lt : np < 72057594037927936) (hbnl_lt : bnl < 4294967296) (hoff_le : off ≤ 1)
    (hsz_lt : rs.size < 2 ^ 39)
    (hfam_len : as_fam.length = rs.size)
    (hfam_mem : ∀ i a, as_fam[i]? = some a →
      ∃ rc, rs[i]? = some (.recr rc) ∧ ixAddr a = IxVM.V05.memberAddr rb i (.recr rc)) :
    ∀ (as_rem : List Bytes.Address) (k : Nat) {xrem xform r : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)},
      k + as_rem.length = rs.size →
      (∀ i a, as_rem[i]? = some a →
        ∃ rc, rs[k + i]? = some (.recr rc) ∧ ixAddr a = IxVM.V05.memberAddr rb (k + i) (.recr rc)) →
      (∀ cl ∈ cs, cl ∈ rootCalls) →
      RCRep t lim h xrc →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h as_t xta →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h as_fam xfam →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h as_rem xrem →
      ObsFn W "KernelModeled::check_recs"
        [xrc, xta, xblk, xrem, .field (rs.size : F), .field (k : F),
          .field (np : F), .field (off : F), .field (bnl : F), xfam, xform] h r h' cs →
      ∀ (i : Nat) (rc : Ixon.Recursor), i < as_rem.length → rs[k + i]? = some (.recr rc) →
        Nonempty (Pass1RecData rootCalls t E₀ R' rb crb rs as_t np bnl off lim (k + i) rc) := by
  have hIA : IndAnswers rootCalls (Held R') (Core.keyOf t) (ReconView.ofStore t E₀) :=
    indAnswers_ofStore ht hwf hS hH hbd hR'agree hcl' hlv'
  intro as_rem
  induction as_rem with
  | nil => intro k _ _ _ _ _ _ _ _ _ _ _ _ _ ev i _ hi; cases hi
  | cons a_r rest ih =>
    intro k xrem xform r h h' cs hlen hrem_mem hsub hrc hta hfam hrem ev
    have sub : ∀ {cs' : List (Call F)}, (∀ cl ∈ cs', cl ∈ cs) → ∀ cl ∈ cs', cl ∈ rootCalls :=
      fun hs cl hcl => hsub cl (hs cl hcl)
    match Obs.«KernelModeled::check_recs».obs ev with
    | .Nil (ld12 := ld) .. => cases Lib.rep_nil_of_load hrem ld
    | .Cons (x_r := xr_a) (x_rest := xrest) (m67 := m67) (p74 := p74) (cs80 := cs80)
        (x_nl := xnl) (x_ty := xty) (x_rnp := xrnp) (x_ni := xni) (x_nmot := xnmot)
        (x_nmin := xnmin) (x_rules := xrules) (x_kf := xkf) (x_r_uns := xruns)
        (w107 := xrb_a) (w108 := xk_rec)
        (v285 := v_lt1) (m288 := m288) (cs296 := cs296)
        (v332 := v_lt2) (m335 := m335) (cs343 := cs343)
        (v346 := v_tlen) (v347 := v_nm1) (m349 := m349) (cs357 := cs357)
        (m391 := m391) (cs401 := cs401)
        (v405 := v_depth) (v406 := v_mpos) (x420 := x420) (x428 := x428) (x436 := x436)
        (m473 := m473) (cs483 := cs483)
        (m511 := m511) (cs521 := cs521)
        (m_wsvwyafg := m_rws) (cs_nokjmeif := cs_rws)
        (v_hffpnpbu := v_od) (x_xhailznc := x_od1)
        (v558 := v_ma) (m561 := m561) (cs569 := cs569)
        (m_obmhbjvc := m_pc) (cs_hmmloamm := cs_pc) (m_oajaqiwd := m_oaj)
        (m_xgyjekry := m_mb) (cs_hraazcrl := cs_mb)
        (m_hpdecwvj := m_hpd) (m_mikvzltr := m_mik)
        (m_wxdsgvlb := m_mp) (cs_mlhsfugq := cs_mp)
        (v_jxkqsnpb := v_rp) (x_vdnomkpm := x_rp1)
        (x_iaddr := xi_a) (w_xmlgugon := x_ilvls) (x_pins := x_pins)
        (m_akkqvxxx := m_lp) (cs_kxcowfqz := cs_lp) (v_lywxstel := v_nm_add)
        (m_aablljpu := m_pci) (p_yfvzeuzl := p_pci) (cs_dwdhcktd := cs_pci)
        (w_dyltzsam := xp_nl) (w_lxmkbkgz := xp_ty) (w_dhvajmbu := xp_np)
        (w_wxwrszrl := xp_ni) (x_inct := x_inct) (w_ftqqqexs := xp_uns)
        (w_njmsbowk := xp_blk) (w_unwmawkh := xp_idx)
        (v_vdievcmt := v_rlen) (m_johtagmj := m_rlen) (cs_rkjqgbmt := cs_rlen)
        (v595 := v_sort) (m596 := m_sort) (cs606 := cs_sort) (m627 := m_nil)
        (m640 := m_saf) (cs650 := cs_saf)
        (m669 := m_srl) (cs679 := cs_srl)
        (v_lawpuqwl := v_form2) (m_pzqbkmwo := m_can) (cs_fcqxjgjw := cs_can)
        (m838 := m_hl) (cs848 := cs_hl) (cs1014 := cs_rec) (v_wkmluxrm := v_k1)
        (ld12 := ld_rem) (ev82 := ev_ci) (ld76 := ld_rci)
        (heq190 := heq_kf) (heq217 := heq_uns) (heq245 := heq_rnp) (heq273 := heq_nmot)
        (ev298 := ev_lt1) (heq320 := heq_lt1)
        (ev359 := ev_tlen) (op381 := op_nm1) (ev345 := ev_lt2) (heq389 := heq_lt2)
        (op451 := op_d1) (op443 := op_d2) (op435 := op_d3) (op427 := op_d4) (op469 := op_mp)
        (ev403 := ev_cmot) (ev485 := ev_ccar) (ev523 := ev_ws)
        (op_hzstcrez := op_rws1) (op_ykeyepfr := op_rws2) (ev_zqwtniwv := ev_rws)
        (ev571 := ev_ema) (heq594 := heq_ema)
        (hm_odcsfbbr := hm_oaj) (ev_uprevpxl := ev_pc)
        (hm_wdtsgliw := hm_mik) (hm_exrhfszm := hm_hpd) (ev_sfakrgkh := ev_mb)
        (op_jjpvabtl := op_rp1) (op_hpbbohdj := op_rp2) (ev_xvmydjee := ev_mp)
        (op_dynlujbu := op_lp) (ev_akrqpecc := ev_lp)
        (ev_bgsurhuf := ev_pci) (ld_lmcprext := ld_pci)
        (ev_ajwnqivv := ev_rlen) (heq_urywaebj := heq_rlen)
        (hm635 := hm_nil) (ev608 := ev_sort)
        (ev652 := ev_saf) (ev681 := ev_srl)
        (ev_tjosvhyt := ev_can) (ev850 := ev_hl)
        (op_htzqleeg := op_k1) (ev1016 := ev_rec) (hc1137 := hc) .. =>
      obtain ⟨a_r', rest', h1, ra_r, hrest⟩ := Lib.rep_cons_of_load hrem ld_rem
      injection h1 with h1a h1r; subst h1a h1r
      obtain ⟨rc, hrc_mem, ha_r_addr⟩ := hrem_mem 0 a_r rfl
      rw [Nat.add_zero] at hrc_mem ha_r_addr
      -- Unpack `get_ci` on `a_r` via `recrLoad_ofStore`
      obtain ⟨ty, tyPtr, rulesPtr, blkPtr, ba_r, hci_eq, hlv_lt, hrnp_lt, hni_lt, hnmot_lt,
        hnmin_lt, hk_lt, hty_ld, hty_tm, hty_in, hba_r, rba_r, hrls_rep⟩ :=
        recrLoad_ofStore ht hwf hS hH hbd hR'agree hcl' hlv'
          (sub fun cl hcl => mem_of_eq hc (by mro_call_mem)) hSrb hcrbE hmuts hrc_mem
          ha_r_addr ra_r ev_ci ld_rci
      simp only [kciEnum, Value.construct.injEq, List.cons.injEq, true_and, and_true] at hci_eq
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hci_eq
      have hk_false : rc.k = false := by
        cases hk : rc.k with
        | false => rfl
        | true => rw [hk] at heq_kf; simp [Ingress.repBoolField] at heq_kf
      have huns_false : rc.isUnsafe = false := by
        cases hu : rc.isUnsafe with
        | false => rfl
        | true => rw [hu] at heq_uns; simp [Ingress.repBoolField] at heq_uns
      have hrnp_eq : rc.params.toNat = np :=
        natCast_inj_mod (by omega) (by omega) (Value.field.inj heq_rnp)
      have hnmot_eq : rc.motives.toNat = rs.size :=
        natCast_inj_mod (by omega) (by omega) (Value.field.inj heq_nmot)
      -- `1 < rs.size` from `UInt32::less_than_fields(1, rs.size) = 1`
      have hnmot_gt1 : 1 < rs.size := by
        rw [heq_lt1] at ev_lt1
        obtain ⟨-, -, hiff, -, -⟩ := Lib.less_than_fields_field ev_lt1
        have hlt := hiff.mp rfl
        rw [show ((1 : F)).val = 1 from rfl, fval_natCast (by omega)] at hlt
        omega
      -- `as_t.length ≤ rs.size`
      have hta_m288 := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
        (ev_ci.heap_extends.trans ev_lt1.heap_extends) hta
      have hta_lt : as_t.length < 2 ^ 39 :=
        RomBound.bounded_length_lt hbd
          (c := ⟨Obs.Names.«Lists::length<&[Field; 32]>», [xta], m288⟩)
          (hsub _ (by rw [hc]; simp)) List.mem_cons_self hta_m288
      have ev_tlen' : ObsFn W (Instance.mk "Lists::length" [.ptr (.array .field 32)]).symbol
          [xta] m288 v_tlen m349 cs357 := by
        rw [Obs.Names.«Lists::length<&[Field; 32]>».symbol]; exact ev_tlen
      have hta_m288' : RepList (Instance.mk "Lists::Node" [.ptr (.array .field 32)]).symbol
          (Bytes.RepAddressRef addrTy) m288 as_t xta := by
        rw [Obs.Names.«Lists::Node<&[Field; 32]>».symbol]; exact hta_m288
      obtain ⟨htlen_v, hm_tlen⟩ := Lib.Lists.length_spec ev_tlen' hta_m288'
      subst m349
      have hv_nm1 : v_nm1 = .field ((rs.size + 1 : Nat) : F) := by
        have := Decl.evalBinOp_add_one rc.motives.toNat op_nm1; rw [hnmot_eq] at this; exact this
      have hta_le : as_t.length ≤ rs.size := by
        rw [htlen_v, hv_nm1, heq_lt2] at ev_lt2
        obtain ⟨-, -, hiff, -, -⟩ := Lib.less_than_fields_field ev_lt2
        have hlt := hiff.mp rfl
        rw [fval_natCast (by omega), fval_natCast (by omega)] at hlt
        omega
      -- `check_rec_motive`
      have hsum_d : np + rs.size + rc.minors.toNat + rc.indices.toNat + 1 < 9223372036854775808 := by
        omega
      have hx436 : x436 = .field ((np + rs.size : Nat) : F) := by
        have := binop_add_nat op_d1; rw [hrnp_eq, hnmot_eq] at this; exact this
      rw [hx436] at op_d2
      have hx428 : x428 = .field ((np + rs.size + rc.minors.toNat : Nat) : F) := by
        have := binop_add_nat op_d2; simpa using this
      rw [hx428] at op_d3
      have hx420 : x420 = .field ((np + rs.size + rc.minors.toNat + rc.indices.toNat : Nat) : F) := by
        have := binop_add_nat op_d3; simpa using this
      rw [hx420] at op_d4
      have hv_depth : v_depth = .field ((np + rs.size + rc.minors.toNat + rc.indices.toNat + 1 : Nat) : F) := by
        have := Decl.evalBinOp_add_one (np + rs.size + rc.minors.toNat + rc.indices.toNat) op_d4
        exact this
      have hv_mpos : v_mpos = .field ((np + k : Nat) : F) := by
        have := binop_add_nat op_mp; rw [hrnp_eq] at this; exact this
      rw [hv_depth, hv_mpos] at ev_cmot
      have ext_m335 : Heap.Extends m67 m335 := ev_lt1.heap_extends.trans ev_lt2.heap_extends
      have hk_lt_rs : k < rs.size := by simp only [List.length_cons] at hlen; omega
      obtain ⟨ext_cmot, mbody, hmpeel, hmfn, q_concl, v_concl, hhf_concl, hld_concl, hne_concl⟩ :=
        check_rec_motive_spec hsum_d (by omega) (hty_tm.mono ext_m335) ev_cmot
      -- `check_carriers`
      have ext_m391 : Heap.Extends m67 m391 := ext_m335.trans ext_cmot
      have hta_m391 := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
        (ev_ci.heap_extends.trans ext_m391) hta
      rw [hrnp_eq] at ev_ccar
      obtain ⟨ext_ccar, hcar⟩ := check_carriers_spec (by omega) (hty_tm.mono ext_m391) hta_m391 ev_ccar
      -- `validate_expr_well_scoped(ty, 0, nl)`
      have ext_m473 : Heap.Extends m67 m473 := ext_m391.trans ext_ccar
      have hty_m473 := hty_tm.mono ext_m473
      have hty_hasFvar : ty.hasFvar = false := by
        obtain ⟨k_t, hEk⟩ := hty_m473; exact tmExact_hasFvar_false hEk
      have hty_letFree : letFree ty = true := by
        obtain ⟨k_t, hEk⟩ := hty_m473; exact hEk.letFree
      have hws_mem : (⟨"KernelCheck::validate_expr_well_scoped",
          [xty, .field 0, .field (rc.lvls.toNat : F)], m473⟩ : Call F) ∈ rootCalls :=
        hsub _ (by rw [hc]; simp)
      have hdesc : ∀ steps, RomBound.HeapDescent m473 (.enum kexprEnum) xty steps →
          0 + steps < 549755813888 := fun steps hd => by
        have := RomBound.bounded_descent_lt hbd hws_mem List.mem_cons_self hd; omega
      have hty_loose : ty.looseBVarsBounded 0 = true := by
        obtain ⟨k_t, hEk⟩ := hty_m473
        exact validate_expr_well_scoped_bvars_aux _ _ _ _ _ _ ev_ws rfl k_t 0 rc.lvls.toNat
          ty xty rfl (Heap.Extends.refl m473) hdesc hEk
      have hty_tmC : TmCExact (Core.keyOf t) m473 ty xty :=
        tmCExact_of_validate_ws hty_m473 hdesc (by simpa using ev_ws)
      have hty_addrIn_used : ∀ a, Core.AddrIn m473 xty a →
          ∃ i ∈ usedRefIdxs crb, crb.refs.toList[i]? = some (ixAddr a) := by
        obtain ⟨blobs_r, hraw_r⟩ := recrLoad_rawConvExpr hS hH hbd hR'agree hcl'
          (sub fun cl hcl => mem_of_eq hc (by mro_call_mem)) hSrb hcrbE hmuts hrc_mem
          ha_r_addr ra_r ev_ci ld_rci rfl
        have hraw_473 := Ingress.RawConvExpr.mono ext_m473 (fun _ h => h) hraw_r
        intro a ha
        have hcu := hraw_473.addrIn_used a ha
        rcases hcu with ⟨i, hi | ⟨s, hs, his⟩, href⟩ | hrec
        · refine ⟨i, ?_, href⟩
          simp only [usedRefIdxs, hmuts, List.mem_append]
          right
          refine List.mem_flatMap.mpr ⟨.recr rc, ?_, ?_⟩
          · exact List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hrc_mem)
          · exact List.mem_append_left _ hi
        · refine ⟨i, ?_, href⟩
          simp only [usedRefIdxs, List.mem_append]
          left
          exact List.mem_flatMap.mpr ⟨s, hs, his⟩
        · cases hrec
      have hty_lvls : ty.allLevelParamsDefined (List.range rc.lvls.toNat) = true := by
        obtain ⟨k_t, hEk⟩ := hty_m473
        exact validate_expr_well_scoped_spec hlv_lt hEk ev_ws
      -- `check_rec_rules_wellscoped`
      have ext_m511 : Heap.Extends m67 m511 := ext_m473.trans ev_ws.heap_extends
      obtain ⟨ext_rws, hrws⟩ := check_rec_rules_wellscoped_spec hbd hlv_lt
        (sub fun cl hcl => mem_of_eq hc (by mro_call_mem)) (hrls_rep.mono ext_m511) ev_rws
      -- `expr_mentions_addrs(ty, fam) = 0`
      have ext_mrws : Heap.Extends m67 m_rws := ext_m511.trans ext_rws
      have hfam_mrws := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
        (ev_ci.heap_extends.trans ext_mrws) hfam
      have hty_no_fam : ∀ i rc', rs[i]? = some (.recr rc') →
          ty.mentionsConst (Core.keyOf t (IxVM.V05.memberAddr rb i (.recr rc'))) = false := by
        intro i rc' hrc'
        have hi_lt : i < as_fam.length := by
          have := (Array.getElem?_eq_some_iff.mp hrc').1; omega
        have ha_i : as_fam[i]? = some (as_fam[i]'hi_lt) := List.getElem?_eq_getElem hi_lt
        obtain ⟨rc'', hrc'', haddr_i⟩ := hfam_mem i (as_fam[i]'hi_lt) ha_i
        have heq_rc : rc'' = rc' := Ixon.MutConst.recr.inj (Option.some.inj (hrc''.symm.trans hrc'))
        subst heq_rc
        rw [heq_ema] at ev_ema
        exact expr_mentions_addrs_zero_spec (κ := Core.keyOf t) (Γ := fun _ => .sort .zero)
          (as := as_fam) (T := Core.keyOf t (IxVM.V05.memberAddr rb i (.recr rc'')))
          (fun a ha => ⟨as_fam[i]'hi_lt, List.getElem_mem hi_lt,
            haddr_i.trans (Core.keyOf_inj hwf ha).symm⟩)
          ((hty_tmC.mono (ev_ws.heap_extends.trans ext_rws)) 0 (fun _ => .sort .zero))
          hfam_mrws ev_ema
      -- `peel_collect` + `list_any_mentions_block` heap extensions
      have ext_oaj : Heap.Extends m561 m_oaj := hm_oaj ▸ Heap.Extends.snoc m561 _
      have ext_mik : Heap.Extends m_pc m_mik := hm_mik ▸ Heap.Extends.snoc m_pc _
      have ext_hpd : Heap.Extends m_mik m_hpd := hm_hpd ▸ Heap.Extends.snoc m_mik _
      have ext_m561_mb : Heap.Extends m561 m_mb :=
        ext_oaj.trans (ev_pc.heap_extends.trans (ext_mik.trans (ext_hpd.trans ev_mb.heap_extends)))
      have ext_m473_mb : Heap.Extends m473 m_mb :=
        ev_ws.heap_extends.trans (ext_rws.trans (ev_ema.heap_extends.trans ext_m561_mb))
      have ext_m67_mb : Heap.Extends m67 m_mb := ext_m473.trans ext_m473_mb
      -- `rec_major_pins(ty, (rnp + nmot) + nmin, ni)`
      have hx_rp1 : x_rp1 = .field ((np + rs.size : Nat) : F) := by
        have := binop_add_nat op_rp1; rw [hrnp_eq, hnmot_eq] at this; exact this
      rw [hx_rp1] at op_rp2
      have hv_rp : v_rp = .field ((np + rs.size + rc.minors.toNat : Nat) : F) := by
        have := binop_add_nat op_rp2; simpa using this
      rw [hv_rp] at ev_mp
      have hsub_mp : ∀ cl ∈ cs_mp, cl ∈ rootCalls :=
        sub fun cl hcl => mem_of_eq hc (by mro_call_mem)
      have hrp_lt_w : ZMod.val ((np + rs.size + rc.minors.toNat : Nat) : F) < 288230376151711744 := by
        rw [fval_natCast (by omega)]; omega
      have hni_lt_w : ZMod.val ((rc.indices.toNat : Nat) : F) < 72057594037927936 := by
        rw [fval_natCast (by omega)]; omega
      obtain ⟨h_maj, ext_maj_mp, hmaj_spine⟩ :=
        majorSpineIsConst_of_rec_major_pins (by omega) ev_mp
      obtain ⟨xi_a', x_ilvls', x_pins', a_p, inp_f, maj_bs, maj_dom, maj_body, maj_bm,
          maj_lvls, maj_args, htup_mp, ra_p, -, hmaj_strip, hmaj_fn, hmaj_args_eq,
          hinp_le, hmaj_drop, hmaj_no_ni, hpins_rep, hmaj_len, hci_mp⟩ :=
        rec_major_pins_spec_wide (RomBound.bounded_mono hbd hsub_mp) hrp_lt_w hni_lt_w ev_mp
          ((hty_tmC.mono ext_m473_mb) 0 (fun _ => .sort .zero))
      simp only [Value.tuple.injEq, List.cons.injEq, true_and, and_true] at htup_mp
      obtain ⟨rfl, rfl, rfl⟩ := htup_mp
      have hv_rp_val : ZMod.val ((np + rs.size + rc.minors.toNat : Nat) : F) =
          np + rs.size + rc.minors.toNat := fval_natCast (by omega)
      have hv_ni_val : ZMod.val ((rc.indices.toNat : Nat) : F) = rc.indices.toNat :=
        fval_natCast (by omega)
      rw [hv_rp_val, hv_ni_val] at hmaj_strip hpins_rep
      rw [hv_ni_val] at hmaj_drop hmaj_no_ni hmaj_len
      -- `lower_pins(pins, nmot + nmin)`
      have hv_nm_add : v_nm_add = .field ((rs.size + rc.minors.toNat : Nat) : F) := by
        have := binop_add_nat op_lp; rw [hnmot_eq] at this; exact this
      rw [hv_nm_add] at ev_lp
      have hsub_lp : ∀ cl ∈ cs_lp, cl ∈ rootCalls :=
        sub fun cl hcl => mem_of_eq hc (by mro_call_mem)
      have hpins_rep' : RepList kexprListEnum
          (fun h P p => TmExact (Core.keyOf t) 0 (fun _ => .sort .zero) h
            (np + ZMod.val ((rs.size + rc.minors.toNat : Nat) : F)) P p)
          m_mp ((maj_args.take (ZMod.val inp_f)).map (Expr.lowerBVars rc.indices.toNat 0)) x_pins := by
        rw [fval_natCast (by omega)]
        simpa [Nat.add_assoc] using hpins_rep
      obtain ⟨hno_nm, -⟩ := lower_pins_spec (RomBound.bounded_mono hbd hsub_lp)
        (by rw [fval_natCast (by omega)]; omega) ev_lp hpins_rep'
      rw [fval_natCast (by omega)] at hno_nm
      -- `paddr = ixAddr a_p` is in `Held R'` because `ty` has `AddrIn (Held R')`!
      have hpaddr_held : Held R' (ixAddr a_p) := by
        have hpeel_in : ∀ (n : Nat) {E rem : KExpr},
            AddrIn (Held R') (Core.keyOf t) E → peelForalls n E = some rem →
            AddrIn (Held R') (Core.keyOf t) rem := by
          intro n
          induction n with
          | zero => intro E rem hE hp; simp only [peelForalls, Option.some.injEq] at hp; exact hp ▸ hE
          | succ n ihn =>
            intro E rem hE hp
            cases E with
            | forallE d b m => exact ihn hE.2 hp
            | _ => simp [peelForalls] at hp
        have hfn_in : ∀ {E : KExpr}, AddrIn (Held R') (Core.keyOf t) E →
            AddrIn (Held R') (Core.keyOf t) E.getAppFn := by
          intro E hE
          induction E with
          | app f a ihf _ => exact ihf hE.1
          | _ => exact hE
        have hrem_in := hpeel_in _ hty_in (peelForalls_of_stripPis _ hmaj_strip)
        have hdom_in : AddrIn (Held R') (Core.keyOf t) maj_dom := hrem_in.1
        have hhead_in := hfn_in hdom_in
        rw [hmaj_fn] at hhead_in
        exact hhead_in (ixAddr a_p) rfl
      -- `get_ci(iaddr)` at `ev_pci` via `indAnswers_ofStore`
      have ra_p_lp := Bytes.repAddressRef_heapMono₂ addrTy ev_lp.heap_extends ra_p
      obtain ⟨hInd_p, -⟩ := hIA (sub fun cl hcl => mem_of_eq hc (by mro_call_mem))
        hpaddr_held ra_p_lp ev_pci ld_pci
      obtain ⟨pInfo, ba_p, hpInfo_at, hp_nl_lt, hp_np_lt, hp_ni_lt, hp_nc_lt, hp_idx_lt,
          h_pnl, h_pty, -, hpblk_held, h_pnp, h_pni, h_pnc, hba_p, rba_p, h_pidx⟩ :=
        hInd_p xp_nl xp_ty xp_np xp_ni x_inct xp_uns xp_blk xp_idx rfl
      -- Link `inp_f = pInfo.np` and `rc.indices.toNat = pInfo.ni` via `rec_major_pins`'s `get_ci`
      obtain ⟨p149, m77_p, m141_p, cs155_p, w172, w173, w174, w175, w176, w177,
          -, -, ra_p_77, hsub_155, ev_ci_mp, ld_ind_mp⟩ := hci_mp
      obtain ⟨hInd_mp, -⟩ := hIA (fun cl hcl => hsub_mp cl (hsub_155 cl hcl))
        hpaddr_held ra_p_77 ev_ci_mp ld_ind_mp
      obtain ⟨pInfo2, _, hpInfo2_at, -, hp2_np_lt, hp2_ni_lt, -, -, -, -, -, -,
          h_inp_eq, h_ini_eq, -, -, -, -⟩ :=
        hInd_mp w172 w173 (.field inp_f) (.field (rc.indices.toNat : F)) w174 w175 w176 w177 rfl
      have hpInfo_eq : pInfo2 = pInfo :=
        Option.some.inj (Option.some.inj (hpInfo2_at.symm.trans hpInfo_at))
      rw [hpInfo_eq] at h_inp_eq h_ini_eq
      have hinp_eq : ZMod.val inp_f = pInfo.np := by
        rw [Value.field.inj h_inp_eq, fval_natCast (by omega)]
      have hni_eq : rc.indices.toNat = pInfo.ni :=
        natCast_inj_mod (by omega) (by omega) (Value.field.inj h_ini_eq)
      -- `length(rules) = inct`
      have ext_m67_pci : Heap.Extends m67 m_pci :=
        ext_m67_mb.trans (ev_mp.heap_extends.trans (ev_lp.heap_extends.trans ev_pci.heap_extends))
      have hrls_pci := hrls_rep.mono ext_m67_pci
      have hrls_list := recRulesRep_toRepList hrls_pci
      have hrls_lt : rc.rules.toList.length < 2 ^ 39 :=
        RomBound.bounded_length_lt hbd
          (c := ⟨Obs.Names.«Lists::length<KernelTypes::KRecRule>», [xrules], m_pci⟩)
          (hsub _ (by rw [hc]; simp)) List.mem_cons_self hrls_list
      have ev_rlen' : ObsFn W (Instance.mk "Lists::length" [.named "KernelTypes::KRecRule" []]).symbol
          [xrules] m_pci v_rlen m_rlen cs_rlen := by
        rw [Obs.Names.«Lists::length<KernelTypes::KRecRule>».symbol]; exact ev_rlen
      have hrls_list' : RepList (Instance.mk "Lists::Node" [.named "KernelTypes::KRecRule" []]).symbol
          (fun _ _ _ => True) m_pci rc.rules.toList xrules := by
        rw [Obs.Names.«Lists::Node<KernelTypes::KRecRule>».symbol]; exact hrls_list
      obtain ⟨hrlen_v, hm_rlen⟩ := Lib.Lists.length_spec ev_rlen' hrls_list'
      rcases hm_rlen.symm with rfl
      have hrules_len : rc.rules.size = pInfo.nctors := by
        have heq_f : (rc.rules.toList.length : F) = (pInfo.nctors : F) :=
          Value.field.inj (hrlen_v.symm.trans (heq_rlen.trans h_pnc))
        have hlen_nat := natCast_inj_mod (by omega) (by omega) heq_f
        simpa using hlen_nat
      -- `k_ensure_sort`
      have ext_m_nil : Heap.Extends m_pci m_nil := hm_nil ▸ Heap.Extends.snoc m_pci _
      have ext_m473_nil : Heap.Extends m473 m_nil :=
        ext_m473_mb.trans (ev_mp.heap_extends.trans (ev_lp.heap_extends.trans
          (ev_pci.heap_extends.trans (ev_rlen.heap_extends.trans ext_m_nil))))
      have hrc_nil : RCRep t lim m_nil xrc :=
        hrc.mono (ev_ci.heap_extends.trans (ext_m473.trans ext_m473_nil))
      have htypes_nil : TypesRep (Core.keyOf t) (fun _ => .sort .zero) m_nil 0
          (.ptr (.enum kexprListEnum) m_pci.length) := by
        refine .nil ?_
        rw [hm_nil]; simp
      -- `check_recursor_canonical_at` gives `rc.lvls.toNat = bnl + off`
      have hlvls_eq : rc.lvls.toNat = bnl + off := by
        match Obs.«KernelCheck::check_recursor_canonical_at».obs ev_can with
        | .Induct_n1_bind (hv15 := hv_r) (op162 := op_lv) (heq165 := heq_lv) ..
        | .Induct_other (hv15 := hv_r) (op162 := op_lv) (heq165 := heq_lv) .. =>
          simp only [kciEnum, Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv_r
          obtain ⟨rfl, -⟩ := hv_r
          have hv141 := binop_add_nat op_lv
          rw [hv141] at heq_lv
          exact natCast_inj_mod (by omega) (by omega) (Value.field.inj heq_lv)
        | .other (hne944 := hne) .. =>
          exact (hne _ (by simp) rfl).elim
      -- `check_recs` recursive step
      have ext_step : Heap.Extends h m_hl :=
        ev_ci.heap_extends.trans (ext_m473.trans (ext_m473_nil.trans
          (ev_sort.heap_extends.trans (ev_saf.heap_extends.trans (ev_srl.heap_extends.trans
            (ev_can.heap_extends.trans ev_hl.heap_extends))))))
      have hv_k1 : v_k1 = .field ((k + 1 : Nat) : F) := Decl.evalBinOp_add_one k op_k1
      rw [hv_k1] at ev_rec
      have hih := ih (k + 1) (by simp at hlen ⊢; omega)
        (fun i a hi => by
          have := hrem_mem (i + 1) a (by simpa using hi)
          simpa only [show k + (i + 1) = (k + 1) + i by omega] using this)
        (sub fun cl hcl => mem_of_eq hc (by mro_call_mem))
        (hrc.mono ext_step)
        (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ext_step hta)
        (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ext_step hfam)
        (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ext_step hrest)
        ev_rec
      intro i rc_i hi hrc_i
      cases i with
      | zero =>
        rw [Nat.add_zero] at hrc_i ⊢
        have heq_rc : rc_i = rc := Ixon.MutConst.recr.inj (Option.some.inj (hrc_i.symm.trans hrc_mem))
        rcases heq_rc.symm with rfl
        have ext_to_srl : Heap.Extends m67 m_srl :=
          ext_m67_pci.trans (ext_m_nil.trans (ev_sort.heap_extends.trans
            (ev_saf.heap_extends.trans ev_srl.heap_extends)))
        have ext_m391_srl : Heap.Extends m391 m_srl :=
          ext_ccar.trans (ext_m473_mb.trans (ev_mp.heap_extends.trans (ev_lp.heap_extends.trans
            (ev_pci.heap_extends.trans (ext_m_nil.trans (ev_sort.heap_extends.trans
              (ev_saf.heap_extends.trans ev_srl.heap_extends)))))))
        have ext_m473_srl : Heap.Extends m473 m_srl :=
          ext_m473_mb.trans (ev_mp.heap_extends.trans (ev_lp.heap_extends.trans
            (ev_pci.heap_extends.trans (ext_m_nil.trans (ev_sort.heap_extends.trans
              (ev_saf.heap_extends.trans ev_srl.heap_extends))))))
        have ext_mp_srl : Heap.Extends m_mp m_srl :=
          ev_lp.heap_extends.trans (ev_pci.heap_extends.trans (ext_m_nil.trans
            (ev_sort.heap_extends.trans (ev_saf.heap_extends.trans ev_srl.heap_extends))))
        have ext_pci_srl : Heap.Extends m_pci m_srl :=
          ext_m_nil.trans (ev_sort.heap_extends.trans
            (ev_saf.heap_extends.trans ev_srl.heap_extends))
        refine ⟨{
            k_false := hk_false
            unsafe_false := huns_false
            params_eq := hrnp_eq
            motives_eq := hnmot_eq
            motives_gt_one := hnmot_gt1
            ta_le_mot := hta_le
            lvls_eq := hlvls_eq
            lvls_lt := hlv_lt
            params_lt := hrnp_lt
            indices_lt := hni_lt
            motives_lt := hnmot_lt
            minors_lt := hnmin_lt
            ty := ty
            ty_loaded := hty_ld
            ty_hasFvar := hty_hasFvar
            ty_loose := hty_loose
            ty_lvls := hlvls_eq ▸ hty_lvls
            ty_letFree := hty_letFree
            ty_no_self_fam := hty_no_fam
            motive_body := mbody
            motive_peel := hmpeel
            motive_fn := by
              have hsub_eq : np + rs.size + rc.minors.toNat + rc.indices.toNat + 1 - 1 - (np + k) =
                  np + rs.size + rc.minors.toNat + rc.indices.toNat - (np + k) := by omega
              simpa [hsub_eq] using hmfn
            rules_ws := fun j ru hru => by
              have hru' : rc.rules.toList[j]? = some ru := by rwa [Array.getElem?_toList]
              obtain ⟨rhs, hld, hfv, hlb, hlv, hlf⟩ := hrws j ru hru'
              exact ⟨rhs, by simpa using hld, hfv, hlb, hlvls_eq ▸ hlv, hlf⟩
            paddr := ixAddr a_p
            pInfo := pInfo
            pInfo_at := hpInfo_at
            paddr_held := hpaddr_held
            pblk_held := hpblk_held
            paddr_load_obs := ⟨m_lp, m_pci, a_p, xi_a, p_pci, cs_pci,
              xp_nl, xp_ty, xp_np, xp_ni, x_inct, xp_uns, xp_blk, xp_idx,
              sub fun cl hcl => mem_of_eq hc (by mro_call_mem),
              ra_p_lp, rfl, ev_pci, ld_pci, h_pty⟩
            pnp_lt := hp_np_lt
            pnctors_lt := hp_nc_lt
            pidx_lt := hp_idx_lt
            indices_eq := hni_eq
            rules_len := hrules_len
            maj_bs := maj_bs
            maj_dom := maj_dom
            maj_body := maj_body
            maj_bm := maj_bm
            maj_lvls := maj_lvls
            maj_args := maj_args
            maj_strip := hni_eq ▸ hmaj_strip
            maj_fn := hmaj_fn
            maj_args_eq := hmaj_args_eq
            maj_args_len := by rw [hmaj_len, hinp_eq, hni_eq]
            maj_args_drop := by rw [← hinp_eq, ← hni_eq]; exact hmaj_drop
            maj_pins_noLoose := fun P hP => by
              rw [← hinp_eq] at hP
              refine ⟨hni_eq ▸ hmaj_no_ni P hP, ?_⟩
              rw [← hni_eq]
              exact hno_nm _ (List.mem_map.mpr ⟨P, hP, rfl⟩)
            sort_obs := ⟨xrc, xty, _, v_sort, m473, m511, m_nil, m_sort, cs521, cs_sort,
              ext_m473_nil,
              sub fun cl hcl => mem_of_eq hc (by mro_call_mem),
              sub fun cl hcl => mem_of_eq hc (by mro_call_mem),
              hty_tmC, hty_addrIn_used, hlvls_eq ▸ ev_ws, hrc_nil,
              _, htypes_nil, ev_sort⟩
            canon_raw := ⟨xrc, xty, xrules, xrb_a, xr_a, xp_ty, xp_uns, xp_blk, xi_a,
              xform, v_form2, m_srl, m_can, cs_can, a_r, ba_r, a_p, ba_p, h_maj, q_concl, v_concl,
              sub fun cl hcl => mem_of_eq hc (by mro_call_mem),
              ha_r_addr, hba_r, rfl, hba_p,
              Bytes.repAddressRef_heapMono₂ addrTy (ev_ci.heap_extends.trans ext_to_srl) ra_r,
              Bytes.repAddressRef_heapMono₂ addrTy ext_to_srl rba_r,
              Bytes.repAddressRef_heapMono₂ addrTy ext_mp_srl ra_p,
              Bytes.repAddressRef_heapMono₂ addrTy ext_pci_srl rba_p,
              hty_tm.mono ext_to_srl, hty_in, hrls_rep.mono ext_to_srl,
              ext_maj_mp.trans ext_mp_srl, hni_eq ▸ hmaj_spine,
              hni_eq ▸ hhf_concl.mono ext_m391_srl,
              loadValue_mono ext_m391_srl hld_concl, hne_concl,
              fun a_t0 ha0 => by
                obtain ⟨q_m0, xd0, bp0, lp0, hhf0, hld0, hmc0⟩ := hcar 0 a_t0 ha0
                rw [Nat.add_zero] at hhf0
                exact ⟨q_m0, xd0, bp0, lp0, hhf0.mono ext_m473_srl,
                  loadValue_mono ext_m473_srl hld0, hmc0.mono ext_m473_srl⟩,
              by
                rw [hrnp_eq, hnmot_eq, hni_eq, hk_false, huns_false,
                  h_pnl, h_pnp, h_pni, h_pnc, h_pidx] at ev_can
                simpa [Ingress.repBoolField] using ev_can⟩
            header_lets_obs := ⟨h, m67, m473, m511, m_rws, m_can, m_hl, a_r, xr_a, p74, xty,
              v_od, _, _, _, cs80, cs521, cs_rws, cs_hl,
              _, _, _, _, _, xrules, _, _, _, _,
              ext_m473, ext_m511, ext_to_srl.trans ev_can.heap_extends,
              sub fun cl hcl => mem_of_eq hc (by mro_call_mem),
              hws_mem,
              sub fun cl hcl => mem_of_eq hc (by mro_call_mem),
              sub fun cl hcl => mem_of_eq hc (by mro_call_mem),
              ra_r, ha_r_addr, ev_ci, ld_rci, ev_ws, ev_rws, ev_hl⟩ }⟩
      | succ i =>
        have hi' : i < rest.length := by simp at hi; omega
        have hres := hih i rc_i hi' (by simpa only [show k + 1 + i = k + (i + 1) by omega] using hrc_i)
        simpa only [show k + 1 + i = k + (i + 1) by omega] using hres

/-! ### Pure `recTypeAt` / `originals` / `posOf` helpers for `prim = B` and Pass-2 -/

private theorem collectDoms_len_le {V : ReconView} {f : Nat} :
    ∀ (n : Nat) {e rem : KExpr} {ds : List KExpr},
      collectDoms V f n e = some (ds, rem) → ds.length ≤ n
  | 0, _, _, _, h => by
    simp only [collectDoms, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact Nat.le_refl 0
  | n + 1, e, rem, ds, h => by
    simp only [collectDoms] at h
    cases hb : binderOf V f e with
    | none => rw [hb] at h; cases h
    | some o =>
      rw [hb] at h
      cases o with
      | none =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]; exact Nat.zero_le _
      | some t =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨ds', rem'⟩, h', heq⟩ := h
        injection heq with hds _
        rw [← hds]
        exact Nat.succ_le_succ (collectDoms_len_le n h')

private theorem allMotives_len {V : ReconView} {f : Nat} {elim : KLevel} {nrp : Nat} :
    ∀ (es : List FlatEntry) (j : Nat) {ms : List KExpr},
      allMotives V f elim nrp es j = some ms → ms.length = es.length
  | [], _, _, h => by simp only [allMotives, Option.some.injEq] at h; rw [← h]; rfl
  | e :: rest, j, ms, h => by
    simp only [allMotives] at h
    cases hi : V.ind e.addr with
    | none => rw [hi] at h; cases h
    | some o =>
      rw [hi] at h
      cases o with
      | none => cases h
      | some ind =>
        dsimp only at h
        cases hm : motiveType V f e.addr ind.ty ind.np ind.ni e.levels elim nrp e.aux e.params with
        | none => rw [hm] at h; cases h
        | some mt =>
          rw [hm] at h
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨ms', h', rfl⟩ := h
          simp [allMotives_len rest (j + 1) h']

private theorem minorDoms_len {V : ReconView} {f : Nat} {es : List FlatEntry} {fop : List Nat}
    {aux : Bool} {sp : List KExpr} {us : List KLevel}
    {nrp nMot motiveBase selfMemIdx : Nat} {blk : _root_.Address} {idx : Nat} {elim : KLevel} :
    ∀ (cs : List Nat) (prev : Nat) {ms : List KExpr},
      minorDoms V f es fop aux sp us nrp nMot motiveBase selfMemIdx blk idx elim prev cs = some ms →
      ms.length = cs.length
  | [], _, _, h => by simp only [minorDoms, Option.some.injEq] at h; rw [← h]; rfl
  | c :: cs, prev, ms, h => by
    simp only [minorDoms] at h
    cases hc : V.ctor blk idx c with
    | none => rw [hc] at h; cases h
    | some p =>
      rw [hc] at h; dsimp only at h
      cases hm : minorAt V f es fop (V.key (V.ctorAddr blk idx c)) p.1 p.2 aux sp us nrp nMot prev
          motiveBase selfMemIdx elim with
      | none => rw [hm] at h; cases h
      | some m =>
        rw [hm] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨ms', h', rfl⟩ := h
        simp [minorDoms_len cs (prev + 1) h']

private theorem allMinors_len {V : ReconView} {f : Nat} {fullEs : List FlatEntry} {fop : List Nat}
    {nrp nMot motiveBase : Nat} {elim : KLevel} :
    ∀ (es : List FlatEntry) (prev pos : Nat) {ms : List KExpr} {tot : Nat},
      allMinors V f fullEs fop nrp nMot motiveBase elim es prev pos = some ms →
      flatTotalCtors V es = some tot →
      ms.length = tot
  | [], _, _, ms, tot, h, ht => by
    simp only [allMinors, Option.some.injEq] at h
    simp only [flatTotalCtors, Option.some.injEq] at ht
    rw [← h, ← ht]; rfl
  | e :: rest, prev, pos, ms, tot, h, ht => by
    simp only [allMinors] at h
    simp only [flatTotalCtors] at ht
    cases hi : V.ind e.addr with
    | none => rw [hi] at h; cases h
    | some o =>
      rw [hi] at h ht
      cases o with
      | none => cases h
      | some ind =>
        dsimp only at h ht
        cases hm : minorDoms V f fullEs fop e.aux e.params e.levels nrp nMot motiveBase pos
            ind.blk ind.idx elim prev (List.range ind.nctors) with
        | none => rw [hm] at h; cases h
        | some ms1 =>
          rw [hm] at h
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨ms2, h2, rfl⟩ := h
          cases ht2 : flatTotalCtors V rest with
          | none => rw [ht2] at ht; cases ht
          | some tot2 =>
            rw [ht2] at ht; simp only [Option.some.injEq] at ht; subst ht
            have h1 : ms1.length = ind.nctors := by
              have := minorDoms_len (List.range ind.nctors) prev hm
              simpa using this
            rw [List.length_append, h1, allMinors_len rest (prev + ms1.length) (pos + 1) h2 ht2]

private theorem getAppFn_appSpine (head : KExpr) (args : List KExpr) :
    (appSpine head args).getAppFn = head.getAppFn := by
  unfold appSpine
  induction args generalizing head with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, Expr.getAppFn]

private theorem getAppArgs_appSpine (head : KExpr) (args : List KExpr) :
    (appSpine head args).getAppArgs = head.getAppArgs ++ args := by
  unfold appSpine
  induction args generalizing head with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, Expr.getAppArgs, List.append_assoc, List.singleton_append]

private theorem stripPis_wrapForalls (B : KExpr) (l : KLevel) :
    ∀ (ds : List KExpr),
      (wrapForalls B ds l).stripPis ds.length = some (ds.map (fun d => (d, bmeta l)), B)
  | [] => rfl
  | d :: ds => by
    change (Expr.forallE d (wrapForalls B ds l) (bmeta l)).stripPis (ds.length + 1) = _
    simp only [Expr.stripPis, stripPis_wrapForalls B l ds, Option.map_some, List.map_cons]

/-- From `recTypeAt V f es off nP k = some Rty` and `WrapConsEqObs Rty ty` with `ty`'s conclusion
after `nP + es.length + tot + self.ni + 1` foralls headed by `.bvar j`, deduce the exact peel
length, major-domain shape, and `j = es.length + tot + self.ni - k`. -/
private theorem recTypeAt_shape_and_motive {V : ReconView} {f off nP k tot : Nat}
    {es : List FlatEntry} {ek : FlatEntry} {self : IndData} {Rty : KExpr}
    (hrec : recTypeAt V f es off nP k = some Rty)
    (hek : es[k]? = some ek) (hself : V.ind ek.addr = some (some self))
    (htot : flatTotalCtors V es = some tot) :
    ∃ (lenP lenI : Nat) (bs : List (KExpr × BinderMeta)) (majDom concl : KExpr),
      lenP ≤ nP ∧ lenI ≤ self.ni ∧
      Rty.stripPis (lenP + es.length + tot + lenI) =
        some (bs, .forallE majDom concl (bmeta (elimLevel off))) ∧
      peelForalls (lenP + es.length + tot + lenI + 1) Rty = some concl ∧
      (∀ d b bm, concl ≠ .forallE d b bm) ∧
      concl.getAppFn = .bvar (nP + es.length + tot + self.ni - (nP + k)) ∧
      majDom.getAppFn = .const (V.key ek.addr) ek.levels ∧
      (ek.aux = false →
        majDom.getAppArgs.take nP =
          (List.range nP).map (fun i => .bvar (nP + es.length + tot + self.ni - 1 - i))) := by
  unfold recTypeAt at hrec
  cases h0 : es[0]? with
  | none => rw [h0] at hrec; cases hrec
  | some e0 =>
    rw [h0, hek] at hrec; dsimp only at hrec
    cases hi0 : V.ind e0.addr with
    | none => rw [hi0] at hrec; cases hrec
    | some o0 =>
      rw [hi0, hself] at hrec
      cases o0 with
      | none => cases hrec
      | some prim =>
        dsimp only at hrec
        cases hcd : collectDoms V f nP (exprInstLevels
            ((List.range prim.nl).map fun i => Level.param (off + i)) prim.ty) with
        | none => rw [hcd] at hrec; cases hrec
        | some pP =>
          rw [hcd] at hrec; dsimp only at hrec
          cases hmot : allMotives V f (elimLevel off) nP es 0 with
          | none => rw [hmot] at hrec; cases hrec
          | some motDoms =>
            rw [hmot] at hrec
            cases hfop : flatOwnParams V es with
            | none => rw [hfop] at hrec; cases hrec
            | some fop =>
              rw [hfop] at hrec; dsimp only at hrec
              cases hmin : allMinors V f es fop nP es.length nP (elimLevel off) es 0 0 with
              | none => rw [hmin] at hrec; cases hrec
              | some minDoms =>
                rw [hmin] at hrec; dsimp only at hrec
                cases hpm : peelMotiveParams nP ek.aux ek.params self.np 0
                    (exprInstLevels ek.levels self.ty) with
                | none => rw [hpm] at hrec; cases hrec
                | some selfAfter =>
                  rw [hpm] at hrec; dsimp only at hrec
                  cases hci : collectDoms V f self.ni selfAfter with
                  | none => rw [hci] at hrec; cases hrec
                  | some pI =>
                    rw [hci] at hrec
                    simp only [Option.some.injEq] at hrec
                    have hlenP : pP.1.length ≤ nP := collectDoms_len_le nP hcd
                    have hlenM : motDoms.length = es.length := allMotives_len es 0 hmot
                    have hlenMin : minDoms.length = tot := allMinors_len es 0 0 hmin htot
                    have hlenI : (liftIndices pI.1 (es.length + minDoms.length)).length ≤ self.ni := by
                      simpa [liftIndices] using collectDoms_len_le self.ni hci
                    have hpre_eq : nP + es.length + minDoms.length + self.ni =
                        nP + es.length + tot + self.ni := by omega
                    set elim := elimLevel off
                    set pre := nP + es.length + minDoms.length + self.ni
                    set head : KExpr := .const (V.key ek.addr) ek.levels
                    set withArgs := if ek.aux then specParamsLifted head ek.params
                        (es.length + minDoms.length + self.ni)
                      else appBVarsDec head nP (pre - 1)
                    set majDom := appBVarsDown withArgs self.ni
                    set concl := Expr.app (conclIndices (.bvar (pre - (nP + k))) self.ni) (.bvar 0)
                    have hst1 := stripPis_wrapForalls
                      (wrapForalls (wrapForalls (wrapForalls (.forallE majDom concl (bmeta elim))
                        (liftIndices pI.1 (es.length + minDoms.length)) elim) minDoms elim)
                        motDoms elim) elim pP.1
                    have hst2 := stripPis_wrapForalls
                      (wrapForalls (wrapForalls (.forallE majDom concl (bmeta elim))
                        (liftIndices pI.1 (es.length + minDoms.length)) elim) minDoms elim)
                      elim motDoms
                    have hst3 := stripPis_wrapForalls
                      (wrapForalls (.forallE majDom concl (bmeta elim))
                        (liftIndices pI.1 (es.length + minDoms.length)) elim) elim minDoms
                    have hst4 := stripPis_wrapForalls
                      (.forallE majDom concl (bmeta elim)) elim
                      (liftIndices pI.1 (es.length + minDoms.length))
                    have hst12 := stripPis_add _ _ hst1 hst2
                    have hst123 := stripPis_add _ _ hst12 hst3
                    have hstAll := stripPis_add _ _ hst123 hst4
                    rw [hrec] at hstAll
                    rw [hlenM, hlenMin] at hstAll
                    have hpeel : peelForalls
                        (pP.1.length + es.length + tot + (liftIndices pI.1 (es.length + tot)).length + 1)
                        Rty = some concl := by
                      have hp := peelForalls_of_stripPis _ hstAll
                      rw [peelForalls_add _ 1 Rty _ hp]
                      rfl
                    refine ⟨pP.1.length, (liftIndices pI.1 (es.length + tot)).length,
                      _, majDom, concl, hlenP, hlenMin ▸ hlenI, hstAll, hpeel,
                      (fun d b bm he => nomatch he), ?_, ?_, ?_⟩
                    · simp only [concl, Expr.getAppFn, conclIndices, getAppFn_appSpine, hpre_eq]
                    · simp only [majDom, appBVarsDown, getAppFn_appSpine, withArgs]
                      split <;> simp [specParamsLifted, appBVarsDec, getAppFn_appSpine, head, Expr.getAppFn]
                    · intro hfalse
                      simp only [majDom, appBVarsDown, withArgs, hfalse, Bool.false_eq_true,
                        ↓reduceIte, appBVarsDec, getAppArgs_appSpine, head, Expr.getAppArgs,
                        List.nil_append, hpre_eq]
                      rw [List.take_append_of_le_length (by simp)]
                      simp

private theorem originals_length {V : FlatView} {off : Nat} :
    ∀ {as : List _root_.Address} {os : List FlatEntry},
      originals V off as = some os → os.length = as.length
  | [], _, h => by simp only [originals, Option.some.injEq] at h; rw [← h]; rfl
  | a :: as, os, h => by
    simp only [originals] at h
    cases hci : V.ci a with
    | none => rw [hci] at h; cases h
    | some o =>
      rw [hci] at h
      cases o with
      | none => cases h
      | some info =>
        cases hr : originals V off as with
        | none => rw [hr] at h; cases h
        | some es =>
          rw [hr] at h; simp only [Option.some.injEq] at h; subst h
          simp [originals_length hr]

private theorem indcAddrs_len_of_all_indc (B : _root_.Address) :
    ∀ (ms : List Ixon.MutConst) (pos : Nat),
      (∀ m ∈ ms, ∃ ind, m = .indc ind) →
      (indcAddrs B pos ms).length = ms.length
  | [], _, _ => rfl
  | m :: rest, pos, hall => by
    obtain ⟨ind, rfl⟩ := hall m List.mem_cons_self
    simp [indcAddrs, indcAddrs_len_of_all_indc B rest (pos + 1)
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))]

private theorem indcAddrs_getElem?_of_all_indc (B : _root_.Address) :
    ∀ (ms : List Ixon.MutConst) (pos i : Nat) (ind : Ixon.Inductive),
      (∀ m ∈ ms, ∃ ind', m = .indc ind') →
      ms[i]? = some (.indc ind) →
      (indcAddrs B pos ms)[i]? = some (IxVM.V05.memberAddr B (pos + i) (.indc ind))
  | [], _, _, _, _, hi => by cases hi
  | m :: rest, pos, 0, ind, _, hi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
    simp [indcAddrs]
  | m :: rest, pos, i + 1, ind, hall, hi => by
    obtain ⟨ind0, rfl⟩ := hall m List.mem_cons_self
    simp only [indcAddrs, List.getElem?_cons_succ]
    have hres := indcAddrs_getElem?_of_all_indc B rest (pos + 1) i ind
      (fun x hx => hall x (List.mem_cons_of_mem _ hx)) (by simpa using hi)
    rwa [show pos + 1 + i = pos + (i + 1) by omega] at hres

private theorem indcAddrs_nonempty_of_indc (B : _root_.Address) :
    ∀ (ms : List Ixon.MutConst) (pos i : Nat) (ind : Ixon.Inductive),
      ms[i]? = some (.indc ind) → 0 < (indcAddrs B pos ms).length
  | [], _, _, _, hi => by cases hi
  | m :: rest, pos, 0, ind, hi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
    simp [indcAddrs]
  | m :: rest, pos, i + 1, ind, hi => by
    cases m with
    | indc _ => simp [indcAddrs]
    | defn _ | recr _ =>
      simp only [indcAddrs]
      exact indcAddrs_nonempty_of_indc B rest (pos + 1) i ind (by simpa using hi)

private theorem originals_getElem? {V : FlatView} {off : Nat} :
    ∀ {as : List _root_.Address} {os : List FlatEntry} {i : Nat} {a : _root_.Address},
      originals V off as = some os → as[i]? = some a →
      ∃ info, V.ci a = some (some info) ∧
        os[i]? = some ⟨a, false, [], (List.range info.nl).map fun j => .param (off + j)⟩
  | [], _, _, _, _, hi => by cases hi
  | a0 :: as, os, i, a, h, hi => by
    simp only [originals] at h
    cases hci : V.ci a0 with
    | none => rw [hci] at h; cases h
    | some o =>
      rw [hci] at h
      cases o with
      | none => cases h
      | some info0 =>
        cases hr : originals V off as with
        | none => rw [hr] at h; cases h
        | some es =>
          rw [hr] at h; simp only [Option.some.injEq] at h; subst h
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
            exact ⟨info0, hci, rfl⟩
          | succ i =>
            exact originals_getElem? hr (i := i) (by simpa using hi)

private theorem level_subst_go_not_mem :
    ∀ {ks : List LevelParam} {vs : List KLevel} {p : LevelParam},
      p ∉ ks → Level.subst.go ks vs p = .param p
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | k :: ks, v :: vs, p, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [Level.subst.go, Ne.symm h.1, ↓reduceIte]
    exact level_subst_go_not_mem h.2

private theorem level_subst_go_nth :
    ∀ {ks : List LevelParam} {vs : List KLevel} {i : Nat} {k : LevelParam} {v : KLevel},
      ks.Nodup → ks[i]? = some k → vs[i]? = some v →
      Level.subst.go ks vs k = v
  | [], _, _, _, _, _, hk, _ => by cases hk
  | _, [], _, _, _, _, _, hv => by cases hv
  | k0 :: ks, v0 :: vs, 0, k, v, _, hk, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk hv; subst hk hv
    simp [Level.subst.go]
  | k0 :: ks, v0 :: vs, i + 1, k, v, hnd, hk, hv => by
    simp only [List.nodup_cons] at hnd
    simp only [List.getElem?_cons_succ] at hk hv
    have hne : k0 ≠ k := fun heq => hnd.1 (heq ▸ List.mem_of_getElem? hk)
    simp only [Level.subst.go, hne, ↓reduceIte]
    exact level_subst_go_nth hnd.2 hk hv

private theorem subst_invPosLevel_mro {ps : List LevelParam}
    (hperm : ps.Perm (List.range ps.length)) :
    ∀ u : KLevel, Level.subst ps (posLevels ps) (invPosLevel ps u) = u := by
  have hnodup : ps.Nodup := hperm.nodup_iff.mpr List.nodup_range
  intro u
  induction u with
  | zero => rfl
  | succ l ih => exact congrArg Level.succ ih
  | max a b iha ihb => exact congrArg₂ Level.max iha ihb
  | imax a b iha ihb => exact congrArg₂ Level.imax iha ihb
  | param p =>
    by_cases hp : p < ps.length
    · rw [invPosLevel_param_lt hp]
      have hps : ps[p]? = some ps[p] := List.getElem?_eq_getElem hp
      have hvs : (posLevels ps)[p]? = some (.param p) := by
        simp [posLevels, List.getElem?_map, List.getElem?_range hp]
      exact level_subst_go_nth hnodup hps hvs
    · have hnotin : p ∉ List.range ps.length := by simp [hp]
      have hnotin_ps : p ∉ ps := fun hmem => hnotin (hperm.subset hmem)
      have h1 : invPosLevel ps (.param p) = .param p :=
        level_subst_go_not_mem hnotin
      rw [h1]
      exact level_subst_go_not_mem hnotin_ps

private theorem substPW_invPos_mro {ps : List LevelParam}
    (hperm : ps.Perm (List.range ps.length)) (pw : Ix.Kernel.PropWhen) :
    Level.substPW ps (posLevels ps)
      (Level.substPW (List.range ps.length) (ps.map .param) pw) = pw := by
  apply Ix.Kernel.PropWhen.eq_of_holds
  intro φ
  rw [Level.holds_substPW, Level.holds_substPW]
  congr 1
  funext p
  change Level.eval (Level.substFn (Level.substFn φ ps (posLevels ps))
      (List.range ps.length) (ps.map .param)) (.param p) = Level.eval φ (.param p)
  rw [← Level.eval_subst, ← Level.eval_subst]
  exact congrArg (Level.eval φ) (subst_invPosLevel_mro hperm (.param p))

private theorem posOf_invPosOf_mro {ps : List LevelParam}
    (hperm : ps.Perm (List.range ps.length)) :
    ∀ e : KExpr, posOf ps (invPosOf ps e) = e := by
  intro e
  unfold posOf invPosOf
  induction e with
  | bvar _ | lit _ => rfl
  | fvar _ _ ih => simp [Expr.instantiateLevelParams, ih]
  | sort u =>
    simp only [Expr.instantiateLevelParams]
    exact congrArg Expr.sort (subst_invPosLevel_mro hperm u)
  | const n us =>
    simp only [Expr.instantiateLevelParams, List.map_map]
    congr 1
    have hmap : us.map (Level.subst ps (posLevels ps) ∘
        Level.subst (List.range ps.length) (ps.map .param)) = us.map id :=
      List.map_congr_left fun u _ => subst_invPosLevel_mro hperm u
    simpa using hmap
  | app _ _ ihf iha => simp [Expr.instantiateLevelParams, ihf, iha]
  | lam _ _ m iht ihb =>
    simp only [Expr.instantiateLevelParams, iht, ihb, substPW_invPos_mro hperm m.pw]
  | forallE _ _ m iht ihb =>
    simp only [Expr.instantiateLevelParams, iht, ihb, substPW_invPos_mro hperm m.pw]
  | letE _ _ _ _ iht ihv ihb => simp [Expr.instantiateLevelParams, iht, ihv, ihb]
  | proj _ _ _ ih => simp [Expr.instantiateLevelParams, ih]

private theorem seg_dckjugtb_heapEqOrWrap {rootCalls : List (Call F)}
    {v59 x_is_aux x_sp x_us x_rc x_flat x_pos x_nc x_pba x_pidx x_np x_nmot x_nmin
      x_rl x_pr x_fop x_rls x_ty x_pty x_pnl x_pni x_el x_uo x_form r : SourceValue F}
    {m60 m_out : Heap F} {cs_sg : List (Call F)}
    (hsub : ∀ cl ∈ cs_sg, cl ∈ rootCalls)
    (sg : Obs.«KernelCheck::canonical_rules_at_pos».Seg_dckjugtb
      v59 x_is_aux x_sp x_us x_rc x_flat x_pos x_nc x_pba x_pidx x_np x_nmot x_nmin
      x_rl x_pr x_fop x_rls x_ty x_pty x_pnl x_pni x_el x_uo x_form m60 r m_out cs_sg) :
    Heap.Extends m60 m_out ∧
      ∃ h1, Heap.Extends m60 h1 ∧ HeapEqOrWrap rootCalls h1 v59 x_ty := by
  cases sg with
  | n1_n1 _ _ ev_eq _ _ hh hc =>
    subst hh
    exact ⟨ev_eq.heap_extends, m60, Heap.Extends.refl m60,
      Or.inl ⟨_, _, fun cl hcl => hsub cl (by rw [hc]; simp [hcl]), ev_eq⟩⟩
  | n1_other_n1 _ _ _ _ ev_eq _ ev_wr _ hh hc =>
    subst hh
    exact ⟨ev_eq.heap_extends.trans ev_wr.heap_extends,
      m60, Heap.Extends.refl m60,
      Or.inl ⟨_, _, fun cl hcl => hsub cl (by rw [hc]; simp [hcl]), ev_eq⟩⟩
  | n1_other_other _ _ _ _ _ ev_eq _ ev_wr _ _ _ hh hc =>
    subst hh
    exact ⟨ev_eq.heap_extends.trans ev_wr.heap_extends,
      m60, Heap.Extends.refl m60,
      Or.inl ⟨_, _, fun cl hcl => hsub cl (by rw [hc]; simp [hcl]), ev_eq⟩⟩
  | other _ _ _ _ _ _ _ _ _ _ _ _ _ ev_eq _ ev_rc _ ev_wr heq_wr _ ev_iz _ _ hh hc =>
    subst hh
    rw [heq_wr] at ev_wr
    exact ⟨ev_eq.heap_extends.trans (ev_rc.heap_extends.trans (ev_wr.heap_extends.trans ev_iz.heap_extends)),
      _, ev_eq.heap_extends.trans ev_rc.heap_extends,
      Or.inr ⟨.field 1, _, _, fun cl hcl => hsub cl (by rw [hc]; simp [hcl]), ev_wr⟩⟩

private theorem seg_dckjugtb_wrapConsEqObs {rootCalls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ R' : Ixon.Env}
    (ht : t.check = .ok ()) (hwf : t.wf = true)
    (hS : LoadedReads.RunStore rootCalls E₀) (hH : LoadedReads.HashedRecordsStored rootCalls E₀)
    (hbd : Bounded rootCalls)
    (hR'agree : ∀ y c c', recordOf R' y = some c → recordOf E₀ y = some c' → c = c')
    (hcl' : UsedClosed R') (hlv' : StoreLevelsOk t E₀ (Held R'))
    {Rty ty : KExpr}
    {v59 x_is_aux x_sp x_us x_rc x_flat x_pos x_nc x_pba x_pidx x_np x_nmot x_nmin
      x_rl x_pr x_fop x_rls x_ty x_pty x_pnl x_pni x_el x_uo x_form r : SourceValue F}
    {m60 m_out : Heap F} {cs_sg : List (Call F)}
    (hsub : ∀ cl ∈ cs_sg, cl ∈ rootCalls)
    (hRty : TmOExact (Core.keyOf t) m60 Rty v59)
    (hRtyIn : AddrIn (Held R') (Core.keyOf t) Rty)
    (hty : TmOExact (Core.keyOf t) m60 ty x_ty)
    (sg : Obs.«KernelCheck::canonical_rules_at_pos».Seg_dckjugtb
      v59 x_is_aux x_sp x_us x_rc x_flat x_pos x_nc x_pba x_pidx x_np x_nmot x_nmin
      x_rl x_pr x_fop x_rls x_ty x_pty x_pnl x_pni x_el x_uo x_form m60 r m_out cs_sg) :
    Heap.Extends m60 m_out ∧
      WrapConsEqObs (wrapAt t E₀) (WrapperObserved rootCalls t) Rty ty := by
  cases sg with
  | n1_n1 _ _ ev_eq _ _ hh _ =>
    subst hh
    have heq := kexpr_struct_eq_oexact hRty hty ev_eq
    subst heq
    exact ⟨ev_eq.heap_extends, WrapConsEqObs.refl Rty⟩
  | n1_other_n1 _ _ _ _ ev_eq _ ev_wr _ hh _ =>
    subst hh
    have heq := kexpr_struct_eq_oexact hRty hty ev_eq
    subst heq
    exact ⟨ev_eq.heap_extends.trans ev_wr.heap_extends, WrapConsEqObs.refl Rty⟩
  | n1_other_other _ _ _ _ _ ev_eq _ ev_wr _ _ _ hh _ =>
    subst hh
    have heq := kexpr_struct_eq_oexact hRty hty ev_eq
    subst heq
    exact ⟨ev_eq.heap_extends.trans ev_wr.heap_extends, WrapConsEqObs.refl Rty⟩
  | other _ _ _ _ _ _ _ _ _ _ _ _ _ ev_eq _ ev_rc _ ev_wr heq_wr _ ev_iz _ _ hh hc =>
    subst hh
    rw [heq_wr] at ev_wr
    have ext1 := ev_eq.heap_extends.trans ev_rc.heap_extends
    have hwr := wrap_rel_one_oexact ht hwf hS hH hbd hR'agree hcl' hlv'
      (fun cl hcl => hsub cl (by rw [hc]; simp [hcl]))
      (hRty.mono ext1) (hty.mono ext1) hRtyIn ev_wr
    exact ⟨ext1.trans (ev_wr.heap_extends.trans ev_iz.heap_extends), hwr⟩

private theorem seg1_elim_spec {e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18
    e19 e20 e21 e22 e24 e25 : SourceValue F} {off : Nat} {h m : Heap F} {r : SourceValue F}
    {cs : List (Call F)} (hoff : off ≤ 1)
    (sg : Obs.«KernelCheck::check_recursor_canonical_at».Seg1 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
      e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 (.field (off : F)) e24 e25 h r m cs) :
    Heap.Extends h m ∧ cs = [] ∧ RepKLevel m (elimLevel off) r := by
  cases sg with
  | n1 hv hr hm hcs =>
    subst hr hm hcs
    have hoff1 : off = 1 := natCast_inj_mod (by omega) (by decide) (Value.field.inj hv)
    subst hoff1
    refine ⟨Heap.Extends.snoc h _, rfl, ?_⟩
    exact .param (by decide) (by simp [KernelLevels.klevelEnum])
  | other hne hr hm hcs =>
    subst hr hm hcs
    have hoff0 : off = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hoff with h0 | h1
      · exact h0
      · subst h1; exact (hne rfl).elim
    subst hoff0
    refine ⟨Heap.Extends.snoc h _, rfl, ?_⟩
    exact .zero (by simp [KernelLevels.klevelEnum])

private theorem build_flat_block_indInfoAt_of_originals {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    {rb prim : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {as : List _root_.Address} {off : Nat} {os flat : List FlatEntry}
    (hos : originals (FlatView.ofStore t E₀) off as = some os)
    (haux : buildFlatAuxStep t E₀ rb crb rs prim 0 rs.toList os = some flat) :
    ∀ e ∈ flat, ∃ info, indInfoAt E₀ e.addr = some (some info) := by
  have hos_info : ∀ e ∈ os, e.aux = false ∧ ∃ info, indInfoAt E₀ e.addr = some (some info) := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have hi_as : i < as.length := by rw [← originals_length hos]; exact hi
    obtain ⟨info, hci, hget⟩ := originals_getElem? hos (List.getElem?_eq_getElem hi_as)
    have he_eq : os[i] = ⟨as[i], false, [], (List.range info.nl).map fun j => .param (off + j)⟩ :=
      Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hget)
    rw [he_eq]
    exact ⟨rfl, info, hci⟩
  obtain ⟨suf, hflat_eq, hsuf⟩ := buildFlatAuxStep_prefix rs.toList 0 os flat haux
  intro e he
  rw [hflat_eq] at he
  rcases List.mem_append.mp he with he_os | he_suf
  · exact (hos_info e he_os).2
  · have haux_e : e.aux = true := hsuf e he_suf
    have he' : e ∈ flat := hflat_eq ▸ List.mem_append_right _ he_suf
    obtain ⟨_, _, _, _, _, info, -, -, -, -, -, hinfo, -, -⟩ :=
      buildFlatAuxStep_aux_origin rs.toList 0 os flat haux (fun x hx => (hos_info x hx).1) e he' haux_e
    exact ⟨info, hinfo⟩

/-- At step `k = 0`, `build_rec_type_motive0_shape` + `check_rec_motive` + `check_carriers` pins
`prim = B`, identifying the flattened family built by `build_flat_block` with `B`'s block. -/
private theorem prim_eq_B_of_step0 {rootCalls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ R' : Ixon.Env} {B rb : _root_.Address} {cb crb : Ixon.Constant}
    {msB rs : Array Ixon.MutConst} {ind₀ : Ixon.Inductive} {r₀ : Ixon.Recursor}
    {as_t : List Bytes.Address} {a_t0 : Bytes.Address} {np bnl off : Nat} {lim : Option Nat}
    (ht : t.check = .ok ()) (hwf : t.wf = true)
    (hS : LoadedReads.RunStore rootCalls E₀) (hH : LoadedReads.HashedRecordsStored rootCalls E₀)
    (hbd : Bounded rootCalls)
    (hR'agree : ∀ y c c', recordOf R' y = some c → recordOf E₀ y = some c' → c = c')
    (hcl' : UsedClosed R') (hlv' : StoreLevelsOk t E₀ (Held R'))
    (hBlock : FamBlockBase E₀ B cb msB)
    (hSrb : Held R' rb) (hcrbE : recordOf E₀ rb = some crb) (hmuts : crb.info = .muts rs)
    (hms0 : msB[0]? = some (.indc ind₀))
    (hat0 : as_t[0]? = some a_t0)
    (hat0_addr : ixAddr a_t0 = IxVM.V05.memberAddr B 0 (.indc ind₀))
    (hnp_lt : np < 72057594037927936) (hoff_le : off ≤ 1) (hsz_lt : rs.size < 2 ^ 39)
    (hr0 : rs[0]? = some (.recr r₀))
    (d0 : Pass1RecData rootCalls t E₀ R' rb crb rs as_t np bnl off lim 0 r₀) :
    d0.pInfo.blk = B ∧
      firstRecrParentBlock t E₀ rb crb rs B 0 rs.toList = some B ∧
      (∀ fb, firstRecrParentBlock t E₀ rb crb rs fb 0 rs.toList = some B) ∧
      (∀ os flat,
        originals (FlatView.ofStore t E₀) off (indcAddrs B 0 msB.toList) = some os →
        buildFlatAuxStep t E₀ rb crb rs B 0 rs.toList os = some flat →
        ∀ e ∈ flat, ∃ d, indDataAt t E₀ e.addr = some (some d)) := by
  have hinfo0 : indInfoAt E₀ d0.paddr = some (some
      ⟨d0.pInfo.nl, d0.pInfo.np, d0.pInfo.nctors, d0.pInfo.blk, d0.pInfo.idx⟩) :=
    indInfoAt_of_indDataAt_mro d0.pInfo_at
  have hfrp_indep : ∀ fb,
      firstRecrParentBlock t E₀ rb crb rs fb 0 rs.toList = some d0.pInfo.blk := by
    intro fb
    have hdom0 : binderDomAfter
        (r₀.params.toNat + r₀.motives.toNat + r₀.minors.toNat + r₀.indices.toNat) d0.ty =
        some d0.maj_dom := by
      rw [d0.params_eq, d0.motives_eq, d0.indices_eq]
      exact binderDomAfter_of_stripPis d0.maj_strip
    exact (firstRecrParentBlock_indep_fallback (fb₁ := fb) (fb₂ := B) (prim := d0.pInfo.blk)
      hr0 d0.ty_loaded hdom0 d0.maj_fn (keyAddr_keyOf hwf d0.paddr) hinfo0).1
  obtain ⟨c_pb, p_pb, cb_pb, ms_pb, ind_pb, -, -, hcb_pb, hms_pb, hms_pb_get, hinf_pb⟩ :=
    indInfoAt_inv hinfo0
  have hpb_blk_eq : p_pb.block = d0.pInfo.blk := by
    have := congrArg IndInfo.blk hinf_pb; simpa using this.symm
  rw [hpb_blk_eq] at hcb_pb
  obtain ⟨xrc, xty, xrules, xblk, xr_a, xpty, xp_uns, xpb_a, xi_a, xform, r_c,
      h_c, h_c', cs_c, a_r, ba_r, a_p, ba_p, h_maj, q_concl, v_concl,
      hsub_c, ha_r, hba_r, ha_p, hba_p, ra_r, rba_r, ra_p, rba_p, hty_tm, hty_in, hrls_rep,
      ext_maj, hmaj_sp, hhf_concl, hld_concl, hne_concl, hcar0, ev_can⟩ := d0.canon_raw
  obtain ⟨q_m0, xd0, bp0, lp0, hhf_m0, hld_m0, hmc_m0⟩ := hcar0 a_t0 hat0
  have hprim_eq_B :
      ∀ {v209 v218 v247 v285 v323 x_self_pos : SourceValue F}
        {m210 m219 m248 m286 m324 m_can_in : Heap F}
        {cs229 cs258 cs296 cs334 cs_can_in : List (Call F)},
        Heap.Extends h_c m210 → Heap.Extends m324 m_can_in →
        (∀ cl ∈ cs258, cl ∈ rootCalls) → (∀ cl ∈ cs334, cl ∈ rootCalls) →
        (∀ cl ∈ cs_can_in, cl ∈ rootCalls) →
        ObsFn W "KernelCheck::build_rec_lvls_list" [.field (r₀.lvls.toNat : F), .field 0]
          m210 v218 m219 cs229 →
        ObsFn W "KernelCheck::build_flat_block" [xblk, xpb_a, .field (off : F)]
          m219 v247 m248 cs258 →
        ObsFn W "KernelCheck::build_peer_recs" [v247, xblk, xr_a] m248 v285 m286 cs296 →
        ObsFn W "KernelCheck::build_flat_own_params" [v247] m286 v323 m324 cs334 →
        ObsFn W "KernelCheck::canonical_rules_at_pos"
          [xrc, v247, x_self_pos, .field (d0.pInfo.nctors : F), xpb_a,
            .field (d0.pInfo.idx : F), .field (np : F), .field (rs.size : F),
            .field (r₀.minors.toNat : F), v218, v285, v323, xrules, xty, xpty,
            .field (d0.pInfo.nl : F), .field (d0.pInfo.ni : F), v209, .field (off : F), xform]
          m_can_in r_c h_c' cs_can_in →
        d0.pInfo.blk = B ∧
          (∀ os flat,
            originals (FlatView.ofStore t E₀) off (indcAddrs B 0 msB.toList) = some os →
            buildFlatAuxStep t E₀ rb crb rs B 0 rs.toList os = some flat →
            ∀ e ∈ flat, ∃ d, indDataAt t E₀ e.addr = some (some d)) := by
    intro v209 v218 v247 v285 v323 x_self_pos m210 m219 m248 m286 m324 m_can_in
      cs229 cs258 cs296 cs334 cs_can_in ext210 ext_mid hsub258 hsub334 hsub_can
      ev231 ev260 ev298 ev336 ev_crp
    have ext219 := ext210.trans ev231.heap_extends
    obtain ⟨prim, cprim, msp, os, flat, hfrp, hSp, hcprim, hmsp, hos, hflat, hfilt,
        hos_props, hrep_flat, hflatS⟩ :=
      build_flat_block_spec ht hwf hS hH hbd hR'agree hcl' hlv' hoff_le hsub258
        (hba_r ▸ hSrb) (hba_r ▸ hcrbE) hmuts
        (hba_p ▸ d0.pblk_held) (hba_p ▸ hcb_pb) hms_pb
        (Bytes.repAddressRef_heapMono₂ addrTy ext219 rba_r)
        (Bytes.repAddressRef_heapMono₂ addrTy ext219 rba_p) ev260
    rw [hba_r] at hfrp hflat; rw [hba_p] at hfrp
    have hprim_eq : prim = d0.pInfo.blk :=
      Option.some.inj (hfrp.symm.trans (hfrp_indep d0.pInfo.blk))
    subst prim
    have hcprim_eq : cprim = cb_pb := Option.some.inj (hcprim.symm.trans hcb_pb)
    subst cprim
    rw [hms_pb] at hmsp; injection hmsp with hmsp_eq; subst hmsp_eq
    have hflat_indInfo : ∀ e ∈ flat, ∃ info, indInfoAt E₀ e.addr = some (some info) :=
      build_flat_block_indInfoAt_of_originals hos hflat
    have hflat_indData : ∀ e ∈ flat, ∃ d, indDataAt t E₀ e.addr = some (some d) :=
      flat_entries_indDataAt_of_build_flat_own_params ht hwf hS hH hbd hR'agree hcl' hlv'
        flat hsub334 (flatList_mono ev298.heap_extends hrep_flat)
        (fun e he => ⟨(hflatS e he).1, hflat_indInfo e he⟩) ev336
    have hall_flat : ∀ e ∈ flat, Held R' e.addr ∧ ∃ info, indDataAt t E₀ e.addr = some (some info) :=
      fun e he => ⟨(hflatS e he).1, hflat_indData e he⟩
    have hos_pos : 0 < os.length := by
      rw [originals_length hos]
      exact indcAddrs_nonempty_of_indc d0.pInfo.blk ms_pb.toList 0 p_pb.idx.toNat ind_pb
        (by simpa [Array.getElem?_toList] using hms_pb_get)
    obtain ⟨e0, he0_os_get⟩ : ∃ e0, os[0]? = some e0 :=
      ⟨os[0], List.getElem?_eq_getElem hos_pos⟩
    have he0_os_mem : e0 ∈ os := List.mem_of_getElem? he0_os_get
    obtain ⟨he0_aux, -, -, idx0, ind_e0, hget_e0, had_e0⟩ := hos_props e0 he0_os_mem
    obtain ⟨suf, hflat_app, -⟩ := buildFlatAuxStep_prefix rs.toList 0 os flat hflat
    have he0_flat : flat[0]? = some e0 := by
      rw [hflat_app, List.getElem?_append_left hos_pos]; exact he0_os_get
    match Obs.«KernelCheck::canonical_rules_at_pos».obs ev_crp with
    | .run (v59 := v59) (m2 := m2) (m60 := m60) (cs70 := cs_brt)
        (m_uszksxrg := m_sg) (cs_vcbgkffy := cs_sg)
        (v223 := v223) (m224 := m224) (cs234 := cs234)
        (v259 := v259) (m261 := m261) (cs269 := cs_bm)
        (v245 := v245) (m246 := m246) (cs256 := cs_lenM)
        (ev15 := ev15) (ev72 := ev_brt) (sg_xtajopni := sg_wrap)
        (ev236 := ev_lenF) (ev271 := ev_bm) (ev258 := ev_lenM)
        (heq355 := heq_nmot) (heq383 := heq_nmin) (hc671 := hc_crp) .. =>
      have ext248_m2 : Heap.Extends m248 m2 :=
        ev298.heap_extends.trans (ev336.heap_extends.trans (ext_mid.trans ev15.heap_extends))
      have hflat_m2 := flatList_mono ext248_m2 hrep_flat
      have hsub_brt : ∀ cl ∈ cs_brt, cl ∈ rootCalls :=
        fun cl hcl => hsub_can cl (mem_of_eq hc_crp (by mro_call_mem))
      have hsub_sg : ∀ cl ∈ cs_sg, cl ∈ rootCalls :=
        fun cl hcl => hsub_can cl (mem_of_eq hc_crp (by mro_call_mem))
      have hsub_bm : ∀ cl ∈ cs_bm, cl ∈ rootCalls :=
        fun cl hcl => hsub_can cl (mem_of_eq hc_crp (by mro_call_mem))
      obtain ⟨ext_sg, h1, ext60_1, hrel1⟩ := seg_dckjugtb_heapEqOrWrap hsub_sg sg_wrap
      have hflat_sg := flatList_mono (ev_brt.heap_extends.trans ext_sg) hflat_m2
      have hflat_lt : flat.length < 2 ^ 39 :=
        RomBound.bounded_length_lt hbd
          (c := ⟨Obs.Names.«Lists::length<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»,
            [v247], m_sg⟩)
          (hsub_can _ (mem_of_eq hc_crp (by mro_call_mem))) List.mem_cons_self hflat_sg
      obtain ⟨hv223, hm224⟩ := flat_length_spec ev_lenF hflat_sg
      subst hm224
      have hflat_len : flat.length = rs.size :=
        natCast_inj_mod (by omega) (by omega) (Value.field.inj (hv223.symm.trans heq_nmot.symm))
      obtain ⟨tot_bm, htot_bm, hminU_bm⟩ :=
        build_all_minors_rawLen ht hwf hS hH hbd hR'agree hcl' hlv' hsub_bm hflat_sg hall_flat ev_bm
      have htot_bm_lt : tot_bm < 2 ^ 39 := by
        have hlt := RomBound.bounded_length_lt hbd
          (c := ⟨Obs.Names.«Lists::length<&KernelTypes::KExprNode>», [v259], m261⟩)
          (hsub_can _ (mem_of_eq hc_crp (by mro_call_mem))) List.mem_cons_self hminU_bm
        simpa using hlt
      have ev_lenM' : ObsFn W (Instance.mk "Lists::length" [.ptr (.named "KernelTypes::KExprNode" [])]).symbol
          [v259] m261 v245 m246 cs_lenM := by
        rw [Obs.Names.«Lists::length<&KernelTypes::KExprNode>».symbol]; exact ev_lenM
      have hminU_bm' : RepList (Instance.mk "Lists::Node" [.ptr (.named "KernelTypes::KExprNode" [])]).symbol
          (fun _ (_ : Unit) _ => True) m261 (List.replicate tot_bm ()) v259 := by
        rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol]; exact hminU_bm
      obtain ⟨hv245, -⟩ := Lib.Lists.length_spec ev_lenM' hminU_bm'
      have hminors_eq_bm : r₀.minors.toNat = tot_bm := by
        have heq_f : (r₀.minors.toNat : F) = (tot_bm : F) := by
          have := Value.field.inj (heq_nmin.trans hv245)
          simpa using this
        have := d0.minors_lt
        exact natCast_inj_mod (by omega) (by omega) heq_f
      have hni_lt : d0.pInfo.ni < 72057594037927936 := by
        rw [← d0.indices_eq]; exact d0.indices_lt
      obtain ⟨lenP, lenI, tot_brt, q_c_brt, v_c_brt, q_m0_brt, xd0_brt, bp0_brt, lp0_brt,
          hlenP_le, hlenI_le, htot_brt, -, hhf_c_brt, hld_c_brt, hne_c_brt,
          hhf_m0_brt, hld_m0_brt, hmc_brt⟩ :=
        build_rec_type_motive0_shape ht hwf hS hH hbd hR'agree hcl' hlv'
          hnp_lt hni_lt he0_flat he0_aux hsub_brt hflat_m2 hall_flat ev_brt
      have htot_eq : tot_brt = tot_bm := Option.some.inj (htot_brt.symm.trans htot_bm)
      subst htot_eq
      have ext_hc_h1 : Heap.Extends h_c h1 :=
        ext219.trans (ev260.heap_extends.trans (ext248_m2.trans (ev_brt.heap_extends.trans ext60_1)))
      have hcount := heapForalls_eq_count
        (hhf_c_brt.mono ext60_1) (loadValue_mono ext60_1 hld_c_brt) hne_c_brt
        (hhf_concl.mono ext_hc_h1) (loadValue_mono ext_hc_h1 hld_concl) hne_concl hrel1
      have hlenP_eq : lenP = np := by omega
      subst hlenP_eq
      obtain ⟨h2, ext12, hrel_m0⟩ :=
        heapEqOrWrap_peel_n (hhf_m0_brt.mono ext60_1) (hhf_m0.mono ext_hc_h1) hrel1
      obtain ⟨dp2, bp2, lp2, h_d, -, ext_d, -, ld2, hdom_d, -⟩ :=
        heapEqOrWrap_forall_step hrel_m0 (loadValue_mono (ext60_1.trans ext12) hld_m0_brt)
      have hv_m0 := Except.ok.inj ((loadValue_mono (ext_hc_h1.trans ext12) hld_m0).symm.trans ld2)
      simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv_m0
      obtain ⟨rfl, _, _⟩ := hv_m0
      obtain ⟨info_e0, hinfo_e0⟩ := hflat_indInfo e0 (List.mem_of_getElem? he0_flat)
      obtain ⟨ca_e0, pr_e0, -, -, -, hca_e0, hci_e0, -, -, -, -⟩ := indInfoAt_inv hinfo_e0
      have he0_eq_at0 : e0.addr = ixAddr a_t0 :=
        heapMotiveCarrier_eq_of_heapDomRel hS hH hbd hca_e0 hci_e0
          (hmc_brt.mono (ext60_1.trans (ext12.trans ext_d)))
          (hmc_m0.mono (ext_hc_h1.trans (ext12.trans ext_d))) hdom_d
      rw [hat0_addr] at he0_eq_at0
      have hrecR_blk : recordOf R' d0.pInfo.blk = some cb_pb := by
        obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hSp
        have := hR'agree _ _ _ hc' hcb_pb; subst this; exact hc'
      have hrecR_e0 : recordOf R' (IxVM.V05.memberAddr d0.pInfo.blk idx0 (.indc ind_e0)) =
          some (memberProjection d0.pInfo.blk idx0 (.indc ind_e0)) :=
        (hcl'.2 d0.pInfo.blk cb_pb ms_pb hrecR_blk hms_pb idx0 (.indc ind_e0) hget_e0).1
      rw [← had_e0, he0_eq_at0] at hrecR_e0
      have hrecE_B0 : recordOf E₀ (IxVM.V05.memberAddr B 0 (.indc ind₀)) =
          some (memberProjection B 0 (.indc ind₀)) :=
        hBlock.members 0 (.indc ind₀) hms0
      have hproj := hR'agree _ _ _ hrecR_e0 hrecE_B0
      simp only [memberProjection, Ixon.Constant.mk.injEq, Ixon.ConstantInfo.iPrj.injEq,
        Ixon.InductiveProj.mk.injEq] at hproj
      have hblk_B : d0.pInfo.blk = B := hproj.1.2
      refine ⟨hblk_B, fun os_in flat_in hos_in hflat_in => ?_⟩
      rw [hblk_B] at hcb_pb hos hflat
      have hcb_eqB : cb_pb = cb := Option.some.inj (hcb_pb.symm.trans hBlock.record)
      rw [hcb_eqB, hBlock.muts] at hms_pb
      injection hms_pb with hms_eqB
      rw [← hms_eqB] at hos
      have hos_eq := Option.some.inj (hos_in.symm.trans hos); subst os_in
      have hflat_eq := Option.some.inj (hflat_in.symm.trans hflat); subst flat_in
      exact hflat_indData
  have ⟨hblk_eq, hflat_indData_all⟩ :
      d0.pInfo.blk = B ∧
      (∀ os flat,
        originals (FlatView.ofStore t E₀) off (indcAddrs B 0 msB.toList) = some os →
        buildFlatAuxStep t E₀ rb crb rs B 0 rs.toList os = some flat →
        ∀ e ∈ flat, ∃ d, indDataAt t E₀ e.addr = some (some d)) := by
    match Obs.«KernelCheck::check_recursor_canonical_at».obs ev_can with
    | .Induct_n1_bind (hv15 := hv15) (hv86 := hv86) (sg217 := sg1) (ev231 := ev231)
        (ev260 := ev260) (ev298 := ev298) (ev336 := ev336) (ev374 := ev374) (ev388 := ev388)
        (m346 := m346) (m478 := m478) (m_yrbnuuwu := m_yr) (m487 := m487)
        (ev410 := ev410) (sg485 := sg2) (sg_berdancy := sg3) (ev499 := ev499) (ev572 := ev572)
        (hc725 := hc) .. =>
      simp only [kciEnum, Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv15 hv86
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv15
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv86
      obtain ⟨ext210, -, -⟩ := seg1_elim_spec hoff_le sg1
      have ext_sg2 : Heap.Extends m346 m478 := by
        cases sg2 with
        | n1 _ _ ev _ => exact ev.heap_extends
        | other _ _ hm _ => rw [hm]; exact Heap.Extends.snoc _ _
      have ext_sg3 : Heap.Extends m478 m_yr := by
        cases sg3 with
        | n1 _ _ ev _ => exact ev.heap_extends
        | other _ _ hm _ => rw [hm]; exact Heap.Extends.snoc _ _
      have ext_mid : Heap.Extends _ m487 :=
        ev374.heap_extends.trans (ev388.heap_extends.trans (ev410.heap_extends.trans
          (ext_sg2.trans (ext_sg3.trans ev499.heap_extends))))
      exact hprim_eq_B ext210 ext_mid
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        ev231 ev260 ev298 ev336 ev572
    | .Induct_other (hv15 := hv15) (hv86 := hv86) (sg217 := sg1) (ev231 := ev231)
        (ev260 := ev260) (ev298 := ev298) (ev336 := ev336) (ev374 := ev374) (ev388 := ev388)
        (m346 := m346) (m478 := m478) (m_yrbnuuwu := m_yr) (m730 := m730)
        (ev410 := ev410) (sg485 := sg2) (sg_berdancy := sg3) (ev499 := ev499) (ev743 := ev743)
        (ev790 := ev790) (hc943 := hc) .. =>
      simp only [kciEnum, Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv15 hv86
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv15
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv86
      obtain ⟨ext210, -, -⟩ := seg1_elim_spec hoff_le sg1
      have ext_sg2 : Heap.Extends m346 m478 := by
        cases sg2 with
        | n1 _ _ ev _ => exact ev.heap_extends
        | other _ _ hm _ => rw [hm]; exact Heap.Extends.snoc _ _
      have ext_sg3 : Heap.Extends m478 m_yr := by
        cases sg3 with
        | n1 _ _ ev _ => exact ev.heap_extends
        | other _ _ hm _ => rw [hm]; exact Heap.Extends.snoc _ _
      have ext_mid : Heap.Extends _ m730 :=
        ev374.heap_extends.trans (ev388.heap_extends.trans (ev410.heap_extends.trans
          (ext_sg2.trans (ext_sg3.trans (ev499.heap_extends.trans ev743.heap_extends)))))
      exact hprim_eq_B ext210 ext_mid
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        ev231 ev260 ev298 ev336 ev790
    | .other (hne944 := hne) .. => exact (hne _ (by simp) rfl).elim
  refine ⟨hblk_eq, hblk_eq ▸ hfrp_indep B, fun fb => hblk_eq ▸ hfrp_indep fb, hflat_indData_all⟩

/-! ### Pure `buildFlatAuxStep` length / exact-position lemmas (for `RecordFlatAux`) -/

private theorem buildFlatAuxStep_length_le {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    {rb prim : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst} :
    ∀ (cur : List Ixon.MutConst) (pos : Nat) (acc res : List FlatEntry),
      buildFlatAuxStep t E₀ rb crb rs prim pos cur acc = some res →
      res.length ≤ acc.length + cur.length
  | [], _, acc, res, h => by
    simp only [buildFlatAuxStep, Option.some.injEq] at h; subst h; simp
  | m :: rest, pos, acc, res, h => by
    cases m with
    | defn _ | indc _ =>
      have hle := buildFlatAuxStep_length_le rest (pos + 1) acc res h
      simp at hle ⊢; omega
    | recr r =>
      dsimp only [buildFlatAuxStep] at h
      cases hld : loadedAt t (fun x => E₀.blobs.get? x) crb (blockSelf t rb rs) r.lvls.toNat
          (mutsRoot rs pos) r.typ with
      | none => rw [hld] at h; cases h
      | some ty =>
        rw [hld] at h; dsimp only at h
        cases hbd : binderDomAfter
            (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat) ty with
        | none => rw [hbd] at h; cases h
        | some d =>
          rw [hbd] at h; dsimp only at h
          cases hfn : d.getAppFn with
          | const k us =>
            rw [hfn] at h; dsimp only at h
            cases hka : keyAddr t k with
            | none => rw [hka] at h; cases h
            | some paddr =>
              rw [hka] at h; dsimp only at h
              cases hinfo : indInfoAt E₀ paddr with
              | none => rw [hinfo] at h; cases h
              | some o =>
                rw [hinfo] at h
                cases o with
                | none =>
                  have hle := buildFlatAuxStep_length_le rest (pos + 1) acc res h
                  simp at hle ⊢; omega
                | some info =>
                  by_cases hblk : info.blk == prim
                  · simp only [hblk, ↓reduceIte] at h
                    have hle := buildFlatAuxStep_length_le rest (pos + 1) acc res h
                    simp at hle ⊢; omega
                  · have hblk' : (info.blk == prim) = false := Bool.eq_false_iff.mpr hblk
                    simp only [hblk', Bool.false_eq_true, ↓reduceIte] at h
                    set sp := (d.getAppArgs.take info.np).map
                      (Ix.Kernel.Expr.lowerBVars (r.motives.toNat + r.minors.toNat + r.indices.toNat) 0)
                    by_cases hal : auxEntryIn acc paddr sp us = true
                    · simp only [hal, ↓reduceIte] at h
                      have hle := buildFlatAuxStep_length_le rest (pos + 1) acc res h
                      simp at hle ⊢; omega
                    · have hal' : auxEntryIn acc paddr sp us = false := Bool.eq_false_iff.mpr hal
                      simp only [hal', Bool.false_eq_true, ↓reduceIte] at h
                      have hle := buildFlatAuxStep_length_le rest (pos + 1) _ res h
                      simp at hle ⊢; omega
          | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
          | letE _ _ _ _ | lit _ | proj _ _ _ => rw [hfn] at h; cases h

private theorem buildFlatAuxStep_exact_at_pos {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    {rb prim : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst} :
    ∀ (cur : List Ixon.MutConst) (pos : Nat) (acc res : List FlatEntry),
      buildFlatAuxStep t E₀ rb crb rs prim pos cur acc = some res →
      res.length = acc.length + cur.length →
      ∀ (j : Nat) (r : Ixon.Recursor) (ty d : KExpr) (k : KKey) (us : List KLevel)
        (paddr : _root_.Address) (info : IndInfo),
        cur[j]? = some (.recr r) →
        loadedAt t (fun x => E₀.blobs.get? x) crb (blockSelf t rb rs) r.lvls.toNat
          (mutsRoot rs (pos + j)) r.typ = some ty →
        binderDomAfter (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat)
          ty = some d →
        d.getAppFn = .const k us → keyAddr t k = some paddr →
        indInfoAt E₀ paddr = some (some info) →
        res[acc.length + j]? = some ⟨paddr, true,
          (d.getAppArgs.take info.np).map
            (Ix.Kernel.Expr.lowerBVars (r.motives.toNat + r.minors.toNat + r.indices.toNat) 0), us⟩
  | [], _, _, _, _, _ => fun _ _ _ _ _ _ _ _ hj => by cases hj
  | m :: rest, pos, acc, res, h, hlen => by
    cases m with
    | defn _ | indc _ =>
      have hle := buildFlatAuxStep_length_le rest (pos + 1) acc res h
      simp at hlen; omega
    | recr r0 =>
      dsimp only [buildFlatAuxStep] at h
      cases hld : loadedAt t (fun x => E₀.blobs.get? x) crb (blockSelf t rb rs) r0.lvls.toNat
          (mutsRoot rs pos) r0.typ with
      | none => rw [hld] at h; cases h
      | some ty0 =>
        rw [hld] at h; dsimp only at h
        cases hbd : binderDomAfter
            (r0.params.toNat + r0.motives.toNat + r0.minors.toNat + r0.indices.toNat) ty0 with
        | none => rw [hbd] at h; cases h
        | some d0 =>
          rw [hbd] at h; dsimp only at h
          cases hfn : d0.getAppFn with
          | const k0 us0 =>
            rw [hfn] at h; dsimp only at h
            cases hka : keyAddr t k0 with
            | none => rw [hka] at h; cases h
            | some paddr0 =>
              rw [hka] at h; dsimp only at h
              cases hinfo : indInfoAt E₀ paddr0 with
              | none => rw [hinfo] at h; cases h
              | some o0 =>
                rw [hinfo] at h
                cases o0 with
                | none =>
                  have hle := buildFlatAuxStep_length_le rest (pos + 1) acc res h
                  simp at hlen; omega
                | some info0 =>
                  by_cases hblk : info0.blk == prim
                  · simp only [hblk, ↓reduceIte] at h
                    have hle := buildFlatAuxStep_length_le rest (pos + 1) acc res h
                    simp at hlen; omega
                  · have hblk' : (info0.blk == prim) = false := Bool.eq_false_iff.mpr hblk
                    simp only [hblk', Bool.false_eq_true, ↓reduceIte] at h
                    set sp0 := (d0.getAppArgs.take info0.np).map
                      (Ix.Kernel.Expr.lowerBVars (r0.motives.toNat + r0.minors.toNat + r0.indices.toNat) 0)
                    by_cases hal : auxEntryIn acc paddr0 sp0 us0 = true
                    · simp only [hal, ↓reduceIte] at h
                      have hle := buildFlatAuxStep_length_le rest (pos + 1) acc res h
                      simp at hlen; omega
                    · have hal' : auxEntryIn acc paddr0 sp0 us0 = false := Bool.eq_false_iff.mpr hal
                      simp only [hal', Bool.false_eq_true, ↓reduceIte] at h
                      set ent0 : FlatEntry := ⟨paddr0, true, sp0, us0⟩
                      have hlen' : res.length = (acc ++ [ent0]).length + rest.length := by
                        simp at hlen ⊢; omega
                      intro j r ty d k us paddr info hj hty hd hfn' hka' hinfo'
                      cases j with
                      | zero =>
                        simp only [List.getElem?_cons_zero, Option.some.injEq,
                          Ixon.MutConst.recr.injEq] at hj; subst hj
                        simp only [Nat.add_zero] at hty ⊢
                        have := Option.some.inj (hty.symm.trans hld); subst this
                        have := Option.some.inj (hd.symm.trans hbd); subst this
                        have hfc := hfn'.symm.trans hfn
                        injection hfc with hk_eq hus_eq; subst hk_eq hus_eq
                        have := Option.some.inj (hka'.symm.trans hka); subst this
                        have := Option.some.inj (Option.some.inj (hinfo'.symm.trans hinfo)); subst this
                        obtain ⟨suf, hres_eq, -⟩ := buildFlatAuxStep_prefix rest (pos + 1) (acc ++ [ent0]) res h
                        rw [hres_eq, List.getElem?_append_left (by simp)]
                        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
                        rfl
                      | succ j =>
                        simp only [List.getElem?_cons_succ] at hj
                        have hih := buildFlatAuxStep_exact_at_pos rest (pos + 1) (acc ++ [ent0]) res h hlen'
                          j r ty d k us paddr info hj
                          (by rwa [show pos + 1 + j = pos + (j + 1) by omega]) hd hfn' hka' hinfo'
                        have hidx_eq : (acc ++ [ent0]).length + j = acc.length + (j + 1) := by
                          simp; omega
                        rwa [hidx_eq] at hih
          | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
          | letE _ _ _ _ | lit _ | proj _ _ _ => rw [hfn] at h; cases h

private theorem buildFlatAuxStep_skip_orig {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    {rb prim : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst} :
    ∀ (n : Nat) (acc : List FlatEntry),
      n ≤ rs.size →
      (∀ j < n, ∃ r ty d k us paddr info,
        rs[j]? = some (.recr r) ∧
        loadedAt t (fun x => E₀.blobs.get? x) crb (blockSelf t rb rs) r.lvls.toNat
          (mutsRoot rs j) r.typ = some ty ∧
        binderDomAfter (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat)
          ty = some d ∧
        d.getAppFn = .const k us ∧ keyAddr t k = some paddr ∧
        indInfoAt E₀ paddr = some (some info) ∧ info.blk = prim) →
      buildFlatAuxStep t E₀ rb crb rs prim 0 rs.toList acc =
        buildFlatAuxStep t E₀ rb crb rs prim n (rs.toList.drop n) acc
  | 0, _, _, _ => by simp
  | n + 1, acc, hle, hall => by
    rw [buildFlatAuxStep_skip_orig n acc (by omega) (fun j hj => hall j (by omega))]
    obtain ⟨r, ty, d, k, us, paddr, info, hget, hty, hd, hfn, hka, hinfo, hblk⟩ :=
      hall n (by omega)
    have hdrop : rs.toList.drop n = .recr r :: rs.toList.drop (n + 1) := by
      have hlt : n < rs.toList.length := by simpa using Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hle
      rw [List.drop_eq_getElem_cons hlt]
      congr 1
      have h1 : rs.toList[n]? = some (.recr r) := by rwa [Array.getElem?_toList]
      rw [List.getElem?_eq_getElem hlt] at h1
      exact Option.some.inj h1
    rw [hdrop]
    simp only [buildFlatAuxStep, hty, hd, hfn, hka, hinfo, beq_iff_eq.mpr hblk, ↓reduceIte]

/-! ### Pass 2A & Pass 2B: `recTypeAt`, `RecordFlatAux`, `ruleBodies`, `RuleFollows`, and `nfields` -/

private structure Pass2ARecData (rootCalls : List (Call F)) (t : Ix.Kernel.RoleTable)
    (E₀ R' : Ixon.Env) (B rb : _root_.Address) (cb crb : Ixon.Constant)
    (msB rs : Array Ixon.MutConst) (as_t : List Bytes.Address) (np bnl off : Nat)
    (lim : Option Nat) (flat : List FlatEntry) (k : Nat) (rc : Ixon.Recursor)
    (dk : Pass1RecData rootCalls t E₀ R' rb crb rs as_t np bnl off lim k rc) : Type where
  ek : FlatEntry
  ek_at : flat[k]? = some ek
  ek_addr : ek.addr = dk.paddr
  ek_levels : ek.levels = dk.maj_lvls
  tot : Nat
  tot_eq : flatTotalCtors (ReconView.ofStore t E₀) flat = some tot
  tot_lt : tot < 2 ^ 39
  minors_eq_tot : rc.minors.toNat = tot
  Rty : KExpr
  Rty_ev : Eventually (fun f => recTypeAt (ReconView.ofStore t E₀) f flat off np k = some Rty)
  Rty_wrap : WrapConsEqObs (wrapAt t E₀) (WrapperObserved rootCalls t) Rty dk.ty
  Rty_addrIn : AddrIn (Held R') (Core.keyOf t) Rty

private theorem check_recs_pass2a {rootCalls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ R' : Ixon.Env} {B rb : _root_.Address} {cb crb : Ixon.Constant}
    {msB rs : Array Ixon.MutConst} {as_t : List Bytes.Address} {np bnl off : Nat}
    {lim : Option Nat} {os flat : List FlatEntry}
    (ht : t.check = .ok ()) (hwf : t.wf = true)
    (hS : LoadedReads.RunStore rootCalls E₀) (hH : LoadedReads.HashedRecordsStored rootCalls E₀)
    (hbd : Bounded rootCalls)
    (hR'agree : ∀ y c c', recordOf R' y = some c → recordOf E₀ y = some c' → c = c')
    (hcl' : UsedClosed R') (hlv' : StoreLevelsOk t E₀ (Held R'))
    (hM : ModeledAnswers rootCalls (Held R') (ReconView.ofStore t E₀))
    (hBlock : FamBlockBase E₀ B cb msB) (hRec : FamRecRecord E₀ rb crb rs)
    (hSrb : Held R' rb) (hSB : Held R' B)
    (hnp_lt : np < 72057594037927936) (hoff_le : off ≤ 1) (hsz_lt : rs.size < 2 ^ 39)
    (hfrp_B : ∀ fb, firstRecrParentBlock t E₀ rb crb rs fb 0 rs.toList = some B)
    (hos : originals (FlatView.ofStore t E₀) off (indcAddrs B 0 msB.toList) = some os)
    (hflat : buildFlatAuxStep t E₀ rb crb rs B 0 rs.toList os = some flat)
    (hflat_len : flat.length = rs.size)
    (hflat_all : ∀ e ∈ flat, Held R' e.addr ∧ (∃ info, indDataAt t E₀ e.addr = some (some info)) ∧
      (∀ p ∈ e.params, AddrIn (Held R') (Core.keyOf t) p) ∧
      FlatEntryParamsOk (ReconView.ofStore t E₀) np e)
    (he0_flat : ∃ e0, flat[0]? = some e0 ∧ ∃ ind0, indDataAt t E₀ e0.addr = some (some ind0))
    {k : Nat} {rc : Ixon.Recursor}
    (hrc : rs[k]? = some (.recr rc))
    (dk : Pass1RecData rootCalls t E₀ R' rb crb rs as_t np bnl off lim k rc) :
    Nonempty (Pass2ARecData rootCalls t E₀ R' B rb cb crb msB rs as_t np bnl off lim flat k rc dk) := by
  have hinj : Function.Injective (Core.keyOf t) := fun _ _ h => Core.keyOf_inj hwf h
  have hinfo_k : indInfoAt E₀ dk.paddr = some (some
      ⟨dk.pInfo.nl, dk.pInfo.np, dk.pInfo.nctors, dk.pInfo.blk, dk.pInfo.idx⟩) :=
    indInfoAt_of_indDataAt_mro dk.pInfo_at
  obtain ⟨-, p_pb, cb_pb, ms_pb, ind_pb, -, -, hcb_pb, hms_pb, hms_pb_get, hinf_pb⟩ :=
    indInfoAt_inv hinfo_k
  have hpb_blk_eq : p_pb.block = dk.pInfo.blk := by
    have := congrArg IndInfo.blk hinf_pb; simpa using this.symm
  rw [hpb_blk_eq] at hcb_pb
  have hrb_ne_pblk : rb ≠ dk.pInfo.blk := by
    intro heq
    rw [← heq] at hcb_pb
    have hcb_eq := Option.some.inj (hcb_pb.symm.trans hRec.record); subst hcb_eq
    rw [hRec.muts] at hms_pb; injection hms_pb with hms_eq; subst hms_eq
    have hmem : Ixon.MutConst.indc ind_pb ∈ rs.toList :=
      List.mem_of_getElem? (by rwa [Array.getElem?_toList])
    obtain ⟨_, hcontra⟩ := hRec.recrs _ hmem
    cases hcontra
  have hdom_k : binderDomAfter
      (np + rs.size + rc.minors.toNat + dk.pInfo.ni) dk.ty = some dk.maj_dom :=
    binderDomAfter_of_stripPis dk.maj_strip
  obtain ⟨e0, he0_get, ind0, hind0_at⟩ := he0_flat
  obtain ⟨xrc, xty, xrules, xblk, xr_a, xpty, xp_uns, xpb_a, xi_a, xform, r_c,
      h_c, h_c', cs_c, a_r, ba_r, a_p, ba_p, h_maj, q_concl, v_concl,
      hsub_c, ha_r, hba_r, ha_p, hba_p, ra_r, rba_r, ra_p, rba_p, hty_tm, hty_in, hrls_rep,
      ext_maj, hmaj_sp, hhf_concl, hld_concl, hne_concl, -, ev_can⟩ := dk.canon_raw
  have finish :
      ∀ {sp : Nat} {e_sp : FlatEntry} {v209 v218 v247 v285 v323 : SourceValue F}
        {m210 m219 m248 m286 m324 m_can_in : Heap F}
        {cs229 cs258 cs296 cs334 cs_can_in : List (Call F)},
        Heap.Extends h_c m210 → Heap.Extends m324 m_can_in →
        (∀ cl ∈ cs258, cl ∈ rootCalls) → (∀ cl ∈ cs334, cl ∈ rootCalls) →
        (∀ cl ∈ cs_can_in, cl ∈ rootCalls) →
        RepKLevel m210 (elimLevel off) v209 →
        ObsFn W "KernelCheck::build_rec_lvls_list" [.field (rc.lvls.toNat : F), .field 0]
          m210 v218 m219 cs229 →
        ObsFn W "KernelCheck::build_flat_block" [xblk, xpb_a, .field (off : F)]
          m219 v247 m248 cs258 →
        ObsFn W "KernelCheck::build_peer_recs" [v247, xblk, xr_a] m248 v285 m286 cs296 →
        ObsFn W "KernelCheck::build_flat_own_params" [v247] m286 v323 m324 cs334 →
        flat[sp]? = some e_sp → e_sp.addr = dk.paddr →
        ObsFn W "KernelCheck::canonical_rules_at_pos"
          [xrc, v247, .field (sp : F), .field (dk.pInfo.nctors : F), xpb_a,
            .field (dk.pInfo.idx : F), .field (np : F), .field (rs.size : F),
            .field (rc.minors.toNat : F), v218, v285, v323, xrules, xty, xpty,
            .field (dk.pInfo.nl : F), .field (dk.pInfo.ni : F), v209, .field (off : F), xform]
          m_can_in r_c h_c' cs_can_in →
        Nonempty (Pass2ARecData rootCalls t E₀ R' B rb cb crb msB rs as_t np bnl off lim flat k rc dk) := by
    intro sp e_sp v209 v218 v247 v285 v323 m210 m219 m248 m286 m324 m_can_in
      cs229 cs258 cs296 cs334 cs_can_in ext210 ext_mid hsub258 hsub334 hsub_can helim ev231 ev260 ev298 ev336
      hsp_get hsp_addr ev_crp
    have ext219 := ext210.trans ev231.heap_extends
    obtain ⟨prim', cprim', msp', os', flat', hfrp', -, hcprim', hmsp', hos', hflat', -, -,
        hrep_flat', -⟩ :=
      build_flat_block_spec ht hwf hS hH hbd hR'agree hcl' hlv' hoff_le hsub258
        (hba_r ▸ hSrb) (hba_r ▸ hRec.record) hRec.muts
        (hba_p ▸ dk.pblk_held) (hba_p ▸ hcb_pb) hms_pb
        (Bytes.repAddressRef_heapMono₂ addrTy ext219 rba_r)
        (Bytes.repAddressRef_heapMono₂ addrTy ext219 rba_p) ev260
    rw [hba_r] at hfrp' hflat'; rw [hba_p] at hfrp'
    have hprim_eq : prim' = B := Option.some.inj (hfrp'.symm.trans (hfrp_B dk.pInfo.blk))
    subst prim'
    have hcprim_eq : cprim' = cb := Option.some.inj (hcprim'.symm.trans hBlock.record)
    subst hcprim_eq
    rw [hBlock.muts] at hmsp'; injection hmsp' with hmsp_eq; subst hmsp_eq
    have hos_eq : os' = os := Option.some.inj (hos'.symm.trans hos); subst os'
    have hflat_eq : flat' = flat := Option.some.inj (hflat'.symm.trans hflat); subst flat'
    obtain ⟨fop, hfop, hfop_len, hfop56, hrep_fop⟩ :=
      build_flat_own_params_spec ht hwf hS hH hbd hR'agree hcl' hlv' flat hsub334
        (flatList_mono ev298.heap_extends hrep_flat')
        (fun e he => ⟨(hflat_all e he).1, (hflat_all e he).2.1⟩) ev336
    match Obs.«KernelCheck::canonical_rules_at_pos».obs ev_crp with
    | .run (v59 := v59) (m2 := m2) (m60 := m60) (cs70 := cs_brt)
        (m_uszksxrg := m_sg) (cs_vcbgkffy := cs_sg)
        (v259 := v259) (m261 := m261) (cs269 := cs_bm)
        (v245 := v245) (m246 := m246) (cs256 := cs_lenM)
        (ev15 := ev15) (ev72 := ev_brt) (sg_xtajopni := sg_wrap)
        (ev236 := ev_lenF) (ev271 := ev_bm) (ev258 := ev_lenM) (heq383 := heq_nmin) (hc671 := hc_crp) .. =>
      have ext248_m2 : Heap.Extends m248 m2 :=
        ev298.heap_extends.trans (ev336.heap_extends.trans (ext_mid.trans ev15.heap_extends))
      have ext210_m2 : Heap.Extends m210 m2 :=
        ev231.heap_extends.trans (ev260.heap_extends.trans ext248_m2)
      have ext_hc_m60 : Heap.Extends h_c m60 :=
        ext210.trans (ext210_m2.trans ev_brt.heap_extends)
      have hsub_brt : ∀ cl ∈ cs_brt, cl ∈ rootCalls :=
        fun cl hcl => hsub_can cl (mem_of_eq hc_crp (by mro_call_mem))
      have hsub_sg : ∀ cl ∈ cs_sg, cl ∈ rootCalls :=
        fun cl hcl => hsub_can cl (mem_of_eq hc_crp (by mro_call_mem))
      have hsub_bm : ∀ cl ∈ cs_bm, cl ∈ rootCalls :=
        fun cl hcl => hsub_can cl (mem_of_eq hc_crp (by mro_call_mem))
      have hni_lt : dk.pInfo.ni < 72057594037927936 := by
        rw [← dk.indices_eq]; exact dk.indices_lt
      obtain ⟨Rty, tot, htot, htot_lt, hRty_ev, hRty_tm, hRty_in⟩ :=
        build_rec_type_spec ht hwf hS hH hbd hR'agree hcl' hlv' hM hoff_le hnp_lt hni_lt rfl
          he0_get hsp_get hind0_at (hsp_addr ▸ dk.pInfo_at) hfop hfop_len hfop56 hsub_brt
          (repKLevel_heapMono₂ ext210_m2 helim)
          (flatList_mono ext248_m2 hrep_flat')
          (fieldList_mono (ext_mid.trans ev15.heap_extends) hrep_fop) hflat_all ev_brt
      obtain ⟨ext_sg, hwrap⟩ :=
        seg_dckjugtb_wrapConsEqObs ht hwf hS hH hbd hR'agree hcl' hlv' hsub_sg
          hRty_tm hRty_in (hty_tm.mono ext_hc_m60) sg_wrap
      have hflat_sg := flatList_mono
        (ext248_m2.trans (ev_brt.heap_extends.trans (ext_sg.trans ev_lenF.heap_extends))) hrep_flat'
      obtain ⟨tot_bm, htot_bm, hminU_bm⟩ :=
        build_all_minors_rawLen ht hwf hS hH hbd hR'agree hcl' hlv' hsub_bm hflat_sg
          (fun e he => ⟨(hflat_all e he).1, (hflat_all e he).2.1⟩) ev_bm
      have htot_eq : tot_bm = tot := Option.some.inj (htot_bm.symm.trans htot)
      subst tot_bm
      have ev_lenM' : ObsFn W (Instance.mk "Lists::length" [.ptr (.named "KernelTypes::KExprNode" [])]).symbol
          [v259] m261 v245 m246 cs_lenM := by
        rw [Obs.Names.«Lists::length<&KernelTypes::KExprNode>».symbol]; exact ev_lenM
      have hminU_bm' : RepList (Instance.mk "Lists::Node" [.ptr (.named "KernelTypes::KExprNode" [])]).symbol
          (fun _ (_ : Unit) _ => True) m261 (List.replicate tot ()) v259 := by
        rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol]; exact hminU_bm
      obtain ⟨hv245, -⟩ := Lib.Lists.length_spec ev_lenM' hminU_bm'
      have hminors_eq : rc.minors.toNat = tot := by
        have heq_f : (rc.minors.toNat : F) = (tot : F) := by
          have := Value.field.inj (heq_nmin.trans hv245); simpa using this
        have := dk.minors_lt
        exact natCast_inj_mod (by omega) (by omega) heq_f
      have ⟨f0, hf0⟩ := hRty_ev
      have hrec_f0 := hf0 f0 (Nat.le_refl f0)
      obtain ⟨lenP, lenI, bs_r, majDom_r, concl_r, hlenP_le, hlenI_le, hst_r, hpeel_r,
          hne_concl_r, hfn_concl_r, hfn_maj_r, -⟩ :=
        recTypeAt_shape_and_motive hrec_f0 hsp_get (hsp_addr ▸ dk.pInfo_at) htot
      have hpeel_ty : peelForalls (np + rs.size + rc.minors.toNat + dk.pInfo.ni + 1) dk.ty =
          some dk.motive_body := dk.indices_eq ▸ dk.motive_peel
      have hne_mbody : ∀ d b bm, dk.motive_body ≠ .forallE d b bm := by
        intro d b bm heq
        have hfn := dk.motive_fn
        rw [heq] at hfn; simp [Expr.getAppFn] at hfn
      obtain ⟨hdepth_eq, hwrap_concl⟩ :=
        wrapConsEqObs_peelForalls _ _ hwrap hpeel_r hne_concl_r hpeel_ty hne_mbody
      have hlenP_eq : lenP = np := by omega
      have hlenI_eq : lenI = dk.pInfo.ni := by omega
      subst lenP; subst lenI
      have hfn_bvar := wrapConsEqObs_getAppFn_bvar hwrap_concl hfn_concl_r
      have hmfn_k : dk.motive_body.getAppFn =
          .bvar (np + rs.size + rc.minors.toNat + dk.pInfo.ni - (np + k)) :=
        dk.indices_eq ▸ dk.motive_fn
      have hbvar_eq := Expr.bvar.inj (hfn_bvar.symm.trans hmfn_k)
      have hsp_lt : sp < flat.length := (List.getElem?_eq_some_iff.mp hsp_get).1
      have hk_lt : k < rs.size := (Array.getElem?_eq_some_iff.mp hrc).1
      have hsp_eq_k : sp = k := by omega
      subst sp
      have hdom_r : binderDomAfter (np + flat.length + tot + dk.pInfo.ni) Rty = some majDom_r :=
        binderDomAfter_of_stripPis hst_r
      have hdom_k' : binderDomAfter (np + flat.length + tot + dk.pInfo.ni) dk.ty = some dk.maj_dom := by
        rwa [hflat_len, ← hminors_eq]
      have hfn_maj_k := wrapConsEqObs_binderDomAfter_const hwf _ hwrap hdom_r hdom_k' hfn_maj_r
        (hsp_addr ▸ hinfo_k)
      have heq_const := hfn_maj_k.symm.trans dk.maj_fn
      injection heq_const with _ hlvls_eq
      exact ⟨{
        ek := e_sp
        ek_at := hsp_get
        ek_addr := hsp_addr
        ek_levels := hlvls_eq
        tot := tot
        tot_eq := htot
        tot_lt := htot_lt
        minors_eq_tot := hminors_eq
        Rty := Rty
        Rty_ev := hRty_ev
        Rty_wrap := hwrap
        Rty_addrIn := hRty_in
      }⟩
  have unpack_aux_segs :
      ∀ {m324 m363 m355 m346 m478 m_yr : Heap F}
        {x361 y362 x353 y398 y354 v345 v477 v_us v209 v218 v247 v285 v323 : SourceValue F}
        {cs372 cs386 cs408 cs480 cs_jqu : List (Call F)},
        Heap.Extends h_c m324 →
        (∀ cl ∈ cs372, cl ∈ rootCalls) → (∀ cl ∈ cs386, cl ∈ rootCalls) →
        (∀ cl ∈ cs480, cl ∈ rootCalls) →
        ObsFn W "KernelCheck::is_muts_block" [xblk] m324 x361 m363 cs372 →
        ObsFn W "KernelCheck::is_muts_block" [xpb_a] m363 y362 m355 cs386 →
        evalBinOp .mul x361 y362 = .ok x353 →
        ObsFn W "Bytes::address_eq" [xblk, xpb_a] m355 y398 m346 cs408 →
        evalBinOp .sub (.field 1) y398 = .ok y354 →
        evalBinOp .mul x353 y354 = .ok v345 →
        Obs.«KernelCheck::check_recursor_canonical_at».Seg2 v345 v323 v285 v247 v218 v209
          (.field (dk.pInfo.nl : F)) xpty (.field (dk.pInfo.np : F)) (.field (dk.pInfo.ni : F))
          (.field (dk.pInfo.nctors : F)) xpb_a (.field (dk.pInfo.idx : F))
          (.field (rc.lvls.toNat : F)) xty (.field (np : F)) (.field (dk.pInfo.ni : F))
          (.field (rs.size : F)) (.field (rc.minors.toNat : F)) xrules (.field 0) (.field 0)
          xblk (.field (k : F)) xrc
          (.construct kciEnum "Rec" [.field (rc.lvls.toNat : F), xty, .field (np : F),
            .field (dk.pInfo.ni : F), .field (rs.size : F), .field (rc.minors.toNat : F), xrules,
            .field 0, .field 0, xblk, .field (k : F)])
          xr_a
          (.construct kciEnum "Induct" [.field (dk.pInfo.nl : F), xpty, .field (dk.pInfo.np : F),
            .field (dk.pInfo.ni : F), .field (dk.pInfo.nctors : F), xp_uns, xpb_a,
            .field (dk.pInfo.idx : F)])
          xi_a (.field (off : F)) (.field (bnl : F)) xform m346 v477 m478 cs480 →
        Obs.«KernelCheck::check_recursor_canonical_at».Seg_aowwkmcx v477 v345 v323 v285 v247 v218 v209
          (.field (dk.pInfo.nl : F)) xpty (.field (dk.pInfo.np : F)) (.field (dk.pInfo.ni : F))
          (.field (dk.pInfo.nctors : F)) xpb_a (.field (dk.pInfo.idx : F))
          (.field (rc.lvls.toNat : F)) xty (.field (np : F)) (.field (dk.pInfo.ni : F))
          (.field (rs.size : F)) (.field (rc.minors.toNat : F)) xrules (.field 0) (.field 0)
          xblk (.field (k : F)) xrc
          (.construct kciEnum "Rec" [.field (rc.lvls.toNat : F), xty, .field (np : F),
            .field (dk.pInfo.ni : F), .field (rs.size : F), .field (rc.minors.toNat : F), xrules,
            .field 0, .field 0, xblk, .field (k : F)])
          xr_a
          (.construct kciEnum "Induct" [.field (dk.pInfo.nl : F), xpty, .field (dk.pInfo.np : F),
            .field (dk.pInfo.ni : F), .field (dk.pInfo.nctors : F), xp_uns, xpb_a,
            .field (dk.pInfo.idx : F)])
          xi_a (.field (off : F)) (.field (bnl : F)) xform m478 v_us m_yr cs_jqu →
        v345 = auxVal true ∧ Heap.Extends m324 m_yr ∧
          RepList kexprListEnum (TmOExact (Core.keyOf t)) m_yr
            ((dk.maj_dom.getAppArgs.take dk.pInfo.np).map
              (Ix.Kernel.Expr.lowerBVars (rs.size + rc.minors.toNat + dk.pInfo.ni) 0)) v477 ∧
          RepKLevelList m_yr dk.maj_lvls v_us := by
    intro m324 m363 m355 m346 m478 m_yr x361 y362 x353 y398 y354 v345 v477 v_us v209 v218
      v247 v285 v323 cs372 cs386 cs408 cs480 cs_jqu ext324 hsub372 hsub386 hsub480
      ev374 ev388 op368 ev410 op404 op360 sg2 sg3
    have hx361 := is_muts_block_spec hS hsub372 (hba_r ▸ hRec.record)
      (Bytes.repAddressRef_heapMono₂ addrTy ext324 rba_r) ev374
    rw [hRec.muts] at hx361; dsimp only at hx361
    have hy362 := is_muts_block_spec hS hsub386 (hba_p ▸ hcb_pb)
      (Bytes.repAddressRef_heapMono₂ addrTy (ext324.trans ev374.heap_extends) rba_p) ev388
    rw [hms_pb] at hy362; dsimp only at hy362
    have ext355 := ext324.trans (ev374.heap_extends.trans ev388.heap_extends)
    obtain ⟨hy398, hm346⟩ := Lib.address_eq_spec ev410
      (Bytes.repAddressRef_heapMono₂ addrTy ext355 rba_r)
      (Bytes.repAddressRef_heapMono₂ addrTy ext355 rba_p)
    have hba_ne : ba_r ≠ ba_p := fun heq =>
      hrb_ne_pblk (hba_r.symm.trans ((congrArg ixAddr heq).trans hba_p))
    rw [ite_eq_right hba_ne] at hy398
    rw [hx361, hy362] at op368; simp only [evalBinOp, mul_one, Except.ok.injEq] at op368
    rw [hy398] at op404; simp only [evalBinOp, sub_zero, Except.ok.injEq] at op404
    rw [← op368, ← op404] at op360; simp only [evalBinOp, mul_one, Except.ok.injEq] at op360
    have hv345 : v345 = .field 1 := op360.symm
    subst hv345
    have hsum_lt : np + rs.size + rc.minors.toNat + dk.pInfo.ni < 4611686018427387904 := by
      have := dk.indices_lt; have := dk.minors_lt; have := dk.indices_eq; omega
    have ext_324_346 : Heap.Extends m324 m346 :=
      ev374.heap_extends.trans (ev388.heap_extends.trans ev410.heap_extends)
    have ext_hc_346 := ext324.trans ext_324_346
    cases sg2 with
    | other hne _ _ _ => exact (hne rfl).elim
    | n1 _ _ ev_sp hc_sp =>
      obtain ⟨d_sp, hd_sp, -, hrep_sp, -⟩ :=
        extract_aux_spec_params_from_rec_spec hsum_lt dk.pnp_lt
          (ext_maj.trans ext_hc_346) hmaj_sp
          (RomBound.bounded_mono hbd fun cl hcl => hsub480 cl (by rw [hc_sp]; simp [hcl]))
          (hty_tm.mono ext_hc_346) hty_in ev_sp
      have hd_sp_eq : d_sp = dk.maj_dom := Option.some.inj (hd_sp.symm.trans hdom_k)
      subst hd_sp_eq
      cases sg3 with
      | other hne _ _ _ => exact (hne rfl).elim
      | n1 _ _ ev_us _ =>
        obtain ⟨d_us, pa_us, us_ex, hd_us, hfn_us, hrep_us⟩ :=
          extract_aux_occ_us_spec (by omega)
            (ext_maj.trans (ext_hc_346.trans ev_sp.heap_extends)) hmaj_sp
            (hty_tm.mono (ext_hc_346.trans ev_sp.heap_extends)) ev_us
        have hd_us_eq : d_us = dk.maj_dom := Option.some.inj (hd_us.symm.trans hdom_k)
        subst hd_us_eq
        have hfc := hfn_us.symm.trans dk.maj_fn
        injection hfc with _ hus_eq; subst hus_eq
        refine ⟨rfl, ext_324_346.trans (ev_sp.heap_extends.trans ev_us.heap_extends),
          repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext hx => hx.mono ext) ev_us.heap_extends hrep_sp,
          hrep_us⟩
  match Obs.«KernelCheck::check_recursor_canonical_at».obs ev_can with
  | .Induct_n1_bind (hv15 := hv15) (hv86 := hv86) (sg217 := sg1) (ev231 := ev231)
      (ev260 := ev260) (ev298 := ev298) (ev336 := ev336) (ev374 := ev374) (ev388 := ev388)
      (op368 := op368) (ev410 := ev410) (op404 := op404) (op360 := op360)
      (sg485 := sg2) (sg_berdancy := sg3) (cs497 := cs497) (ev499 := ev499) (ev572 := ev572) (hc725 := hc) .. =>
    simp only [kciEnum, Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv15 hv86
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv15
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv86
    obtain ⟨ext210, -, helim⟩ := seg1_elim_spec hoff_le sg1
    have ext219 := ext210.trans ev231.heap_extends
    have ext324 := ext219.trans (ev260.heap_extends.trans (ev298.heap_extends.trans ev336.heap_extends))
    obtain ⟨hv345, ext_yr, hrep_sp, hrep_us⟩ := unpack_aux_segs ext324
      (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
      (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
      (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
      ev374 ev388 op368 ev410 op404 op360 sg2 sg3
    obtain ⟨prim', cprim', msp', os', flat', hfrp', -, hcprim', hmsp', hos', hflat', -, -,
        hrep_flat', -⟩ :=
      build_flat_block_spec ht hwf hS hH hbd hR'agree hcl' hlv' hoff_le
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        (hba_r ▸ hSrb) (hba_r ▸ hRec.record) hRec.muts
        (hba_p ▸ dk.pblk_held) (hba_p ▸ hcb_pb) hms_pb
        (Bytes.repAddressRef_heapMono₂ addrTy ext219 rba_r)
        (Bytes.repAddressRef_heapMono₂ addrTy ext219 rba_p) ev260
    rw [hba_r] at hfrp' hflat'; rw [hba_p] at hfrp'
    have hprim_eq : prim' = B := Option.some.inj (hfrp'.symm.trans (hfrp_B dk.pInfo.blk))
    subst prim'
    have hcprim_eq : cprim' = cb := Option.some.inj (hcprim'.symm.trans hBlock.record)
    subst hcprim_eq
    rw [hBlock.muts] at hmsp'; injection hmsp' with hmsp_eq; subst hmsp_eq
    have hos_eq : os' = os := Option.some.inj (hos'.symm.trans hos); subst os'
    have hflat_eq : flat' = flat := Option.some.inj (hflat'.symm.trans hflat); subst flat'
    rw [hv345] at ev499
    have ext248_yr := ev298.heap_extends.trans (ev336.heap_extends.trans ext_yr)
    have hres_fpk := flat_find_pos_kind_spec hinj flat 0
      (RomBound.bounded_mono (calls₁ := cs497) hbd fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
      (flatList_mono ext248_yr hrep_flat')
      (Bytes.repAddressRef_heapMono₂ addrTy (ext324.trans ext_yr) ra_p) hrep_sp hrep_us
      (by simpa using ev499)
    rcases hres_fpk with ⟨sp, e_sp, hsp_get, hsp_addr, -, -, hr_eq⟩ | ⟨-, hr_eq⟩
    · simp only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Nat.zero_add] at hr_eq
      subst hr_eq
      exact finish ext210 (ext_yr.trans ev499.heap_extends)
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        helim ev231 ev260 ev298 ev336 hsp_get (ha_p ▸ hsp_addr) ev572
    · injection hr_eq with h1; injection h1 with h2 _
      exact absurd (Value.field.inj h2) one_ne_zero
  | .Induct_other (hv15 := hv15) (hv86 := hv86) (sg217 := sg1) (ev231 := ev231)
      (ev260 := ev260) (ev298 := ev298) (ev336 := ev336) (ev374 := ev374) (ev388 := ev388)
      (op368 := op368) (ev410 := ev410) (op404 := op404) (op360 := op360)
      (sg485 := sg2) (sg_berdancy := sg3) (ev499 := ev499) (ev743 := ev743)
      (ev790 := ev790) (hc943 := hc) .. =>
    simp only [kciEnum, Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv15 hv86
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv15
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv86
    obtain ⟨ext210, -, helim⟩ := seg1_elim_spec hoff_le sg1
    have ext219 := ext210.trans ev231.heap_extends
    have ext324 := ext219.trans (ev260.heap_extends.trans (ev298.heap_extends.trans ev336.heap_extends))
    obtain ⟨-, ext_yr, -, -⟩ := unpack_aux_segs ext324
      (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
      (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
      (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
      ev374 ev388 op368 ev410 op404 op360 sg2 sg3
    obtain ⟨prim', cprim', msp', os', flat', hfrp', -, hcprim', hmsp', hos', hflat', -, -,
        hrep_flat', -⟩ :=
      build_flat_block_spec ht hwf hS hH hbd hR'agree hcl' hlv' hoff_le
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        (hba_r ▸ hSrb) (hba_r ▸ hRec.record) hRec.muts
        (hba_p ▸ dk.pblk_held) (hba_p ▸ hcb_pb) hms_pb
        (Bytes.repAddressRef_heapMono₂ addrTy ext219 rba_r)
        (Bytes.repAddressRef_heapMono₂ addrTy ext219 rba_p) ev260
    rw [hba_r] at hfrp' hflat'; rw [hba_p] at hfrp'
    have hprim_eq : prim' = B := Option.some.inj (hfrp'.symm.trans (hfrp_B dk.pInfo.blk))
    subst prim'
    have hcprim_eq : cprim' = cb := Option.some.inj (hcprim'.symm.trans hBlock.record)
    subst hcprim_eq
    rw [hBlock.muts] at hmsp'; injection hmsp' with hmsp_eq; subst hmsp_eq
    have hos_eq : os' = os := Option.some.inj (hos'.symm.trans hos); subst os'
    have hflat_eq : flat' = flat := Option.some.inj (hflat'.symm.trans hflat); subst flat'
    have ext248_487 := ev298.heap_extends.trans (ev336.heap_extends.trans (ext_yr.trans ev499.heap_extends))
    obtain ⟨-, hres_fp⟩ := flat_find_pos_spec flat 0
      (flatList_mono ext248_487 hrep_flat')
      (Bytes.repAddressRef_heapMono₂ addrTy (ext324.trans (ext_yr.trans ev499.heap_extends)) ra_p)
      (by simpa using ev743)
    rcases hres_fp with ⟨sp, e_sp, hsp_get, hsp_addr, hr_eq⟩ | ⟨-, hr_eq⟩
    · simp only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Nat.zero_add] at hr_eq
      subst hr_eq
      exact finish ext210 (ext_yr.trans (ev499.heap_extends.trans ev743.heap_extends))
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        helim ev231 ev260 ev298 ev336 hsp_get (ha_p ▸ hsp_addr) ev790
    · injection hr_eq with h1; injection h1 with h2 _
      exact absurd (Value.field.inj h2) one_ne_zero
  | .other (hne944 := hne) .. => exact (hne _ (by simp) rfl).elim

/-- Assemble `RecordFlatAux` for the entire recursor block from Pass-2A across all `k < rs.size`. -/
private theorem recordFlatAux_of_pass2a {rootCalls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ R' : Ixon.Env} {B rb : _root_.Address} {cb crb : Ixon.Constant}
    {msB rs : Array Ixon.MutConst} {as_t : List Bytes.Address} {np bnl off : Nat}
    {lim : Option Nat} {os flat : List FlatEntry}
    (hwf : t.wf = true)
    (hBlock : FamBlockBase E₀ B cb msB) (hRec : FamRecRecord E₀ rb crb rs)
    (hos_props : ∀ e ∈ os, e.aux = false ∧ e.params = [] ∧ Held R' e.addr ∧
      ∃ idx ind, msB[idx]? = some (.indc ind) ∧ e.addr = IxVM.V05.memberAddr B idx (.indc ind))
    (hflat : buildFlatAuxStep t E₀ rb crb rs B 0 rs.toList os = some flat)
    (hflat_len : flat.length = rs.size)
    (hpass1 : ∀ (k : Nat) (rc : Ixon.Recursor), rs[k]? = some (.recr rc) →
      Nonempty (Pass1RecData rootCalls t E₀ R' rb crb rs as_t np bnl off lim k rc))
    (hpass2a : ∀ (k : Nat) (rc : Ixon.Recursor)
      (dk : Pass1RecData rootCalls t E₀ R' rb crb rs as_t np bnl off lim k rc),
      rs[k]? = some (.recr rc) →
      Nonempty (Pass2ARecData rootCalls t E₀ R' B rb cb crb msB rs as_t np bnl off lim flat k rc dk)) :
    RecordFlatAux t E₀ rb crb rs flat := by
  have hall_recr : ∀ k, k < rs.size → ∃ r, rs[k]? = some (.recr r) := fun k hk => by
    have hget : rs[k]? = some rs[k] := Array.getElem?_eq_getElem hk
    have hmem : rs[k] ∈ rs.toList := List.mem_of_getElem? (by rwa [Array.getElem?_toList])
    obtain ⟨r, hr⟩ := hRec.recrs rs[k] hmem
    exact ⟨r, hr ▸ hget⟩
  obtain ⟨suf, hflat_app, hsuf⟩ := buildFlatAuxStep_prefix rs.toList 0 os flat hflat
  have hos_le : os.length ≤ rs.size := by
    rw [← hflat_len, hflat_app, List.length_append]; omega
  have horig_blk : ∀ j < os.length, ∃ r ty d k us paddr info,
      rs[j]? = some (.recr r) ∧
      loadedAt t (fun x => E₀.blobs.get? x) crb (blockSelf t rb rs) r.lvls.toNat
        (mutsRoot rs j) r.typ = some ty ∧
      binderDomAfter (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat)
        ty = some d ∧
      d.getAppFn = .const k us ∧ keyAddr t k = some paddr ∧
      indInfoAt E₀ paddr = some (some info) ∧ info.blk = B := by
    intro j hj
    obtain ⟨r, hr⟩ := hall_recr j (by omega)
    obtain ⟨dj⟩ := hpass1 j r hr
    obtain ⟨p2j⟩ := hpass2a j r dj hr
    have hej_os : p2j.ek ∈ os := by
      have h1 : (os ++ suf)[j]? = some p2j.ek := by rw [← hflat_app]; exact p2j.ek_at
      rw [List.getElem?_append_left hj] at h1
      exact List.mem_of_getElem? h1
    obtain ⟨-, -, -, idx, ind, hget_ind, had_ind⟩ := hos_props p2j.ek hej_os
    have hinfo_j := indInfoAt_of_indDataAt_mro dj.pInfo_at
    obtain ⟨ca, pr, _, _, _, hca, hci, _, _, _, hinf_eq⟩ := indInfoAt_inv hinfo_j
    have hca_eq : ca = memberProjection B idx (.indc ind) :=
      Option.some.inj (hca.symm.trans (by rw [← p2j.ek_addr, had_ind]; exact hBlock.members idx (.indc ind) hget_ind))
    subst hca_eq
    simp only [memberProjection] at hci; injection hci with hpr_eq
    have hblk_B : dj.pInfo.blk = B := by
      have h1 : dj.pInfo.blk = pr.block := by have := congrArg IndInfo.blk hinf_eq; simpa using this
      rw [h1, ← hpr_eq]
    have hdom_j : binderDomAfter
        (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat) dj.ty = some dj.maj_dom := by
      rw [dj.params_eq, dj.motives_eq, dj.indices_eq]
      exact binderDomAfter_of_stripPis dj.maj_strip
    exact ⟨r, dj.ty, dj.maj_dom, Core.keyOf t dj.paddr, dj.maj_lvls, dj.paddr, _,
      hr, dj.ty_loaded, hdom_j, dj.maj_fn, keyAddr_keyOf hwf dj.paddr, hinfo_j, hblk_B⟩
  have hflat_drop : buildFlatAuxStep t E₀ rb crb rs B os.length (rs.toList.drop os.length) os = some flat := by
    rw [← buildFlatAuxStep_skip_orig os.length os hos_le horig_blk]; exact hflat
  have hlen_drop : flat.length = os.length + (rs.toList.drop os.length).length := by
    simp [hflat_len]; omega
  refine ⟨hflat_len, hall_recr, fun k r e hk he => ?_⟩
  obtain ⟨dk⟩ := hpass1 k r hk
  obtain ⟨p2k⟩ := hpass2a k r dk hk
  have he_eq : e = p2k.ek := Option.some.inj (he.symm.trans p2k.ek_at); subst he_eq
  have hdom_k : binderDomAfter
      (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat) dk.ty = some dk.maj_dom := by
    rw [dk.params_eq, dk.motives_eq, dk.indices_eq]
    exact binderDomAfter_of_stripPis dk.maj_strip
  have hinfo_k := indInfoAt_of_indDataAt_mro dk.pInfo_at
  refine ⟨dk.ty, dk.maj_dom, _, dk.ty_loaded, hdom_k,
    by rw [p2k.ek_addr, p2k.ek_levels]; exact dk.maj_fn, p2k.ek_addr ▸ hinfo_k, fun haux => ?_⟩
  have hk_ge : os.length ≤ k := by
    by_contra hlt
    have h1 : (os ++ suf)[k]? = some p2k.ek := by rw [← hflat_app]; exact p2k.ek_at
    rw [List.getElem?_append_left (by omega)] at h1
    have hf := (hos_props p2k.ek (List.mem_of_getElem? h1)).1
    rw [hf] at haux; cases haux
  have hdrop_get : (rs.toList.drop os.length)[k - os.length]? = some (.recr r) := by
    rw [List.getElem?_drop, show os.length + (k - os.length) = k by omega, Array.getElem?_toList]
    exact hk
  have hexact := buildFlatAuxStep_exact_at_pos (rs.toList.drop os.length) os.length os flat
    hflat_drop hlen_drop (k - os.length) r dk.ty dk.maj_dom (Core.keyOf t dk.paddr) dk.maj_lvls
    dk.paddr _ hdrop_get (by simpa [show os.length + (k - os.length) = k by omega] using dk.ty_loaded)
    hdom_k dk.maj_fn (keyAddr_keyOf hwf dk.paddr) hinfo_k
  rw [show os.length + (k - os.length) = k by omega, p2k.ek_at] at hexact
  have hfe := Option.some.inj hexact
  exact (congrArg FlatEntry.params hfe).symm

private structure Pass2BRecData (rootCalls : List (Call F)) (t : Ix.Kernel.RoleTable) (E₀ : Ixon.Env)
    (rb : _root_.Address) (crb : Ixon.Constant) (rs : Array Ixon.MutConst)
    (np off : Nat) (flat : List FlatEntry) (k : Nat) (rc : Ixon.Recursor)
    (pInfo : IndData) (ty : KExpr) (ek : FlatEntry) (tot : Nat) : Type where
  fop : List Nat
  fop_eq : flatOwnParams (ReconView.ofStore t E₀) flat = some fop
  selfOff : Nat
  selfOff_eq : ctorsBefore (ReconView.ofStore t E₀) flat k = some selfOff
  selfOff_le : selfOff + pInfo.nctors ≤ tot
  bodies : List KExpr
  bodies_ev : Eventually (fun f =>
    ruleBodies (ReconView.ofStore t E₀) f flat fop (recAddrs rb rs)
      np rs.size tot ek.levels ((List.range rc.lvls.toNat).map .param)
      ek.aux ek.params (elimLevel off) pInfo.blk pInfo.idx selfOff
      (List.range pInfo.nctors) = some bodies)
  rules_follow : ∀ (j : Nat) (ru : Ixon.RecursorRule), rc.rules[j]? = some ru →
    ∃ rhs cb,
      loadedAt t (fun x => E₀.blobs.get? x) crb (blockSelf t rb rs) rc.lvls.toNat
        (mutsRoot rs k + 1 + ((j : Nat) : F)) ru.rhs = some rhs ∧
      bodies[j]? = some cb ∧
      RuleFollows ty np rs.size tot (selfOff + j) ru.fields.toNat (elimLevel off) rhs cb
  rules_ctor_info : ∀ (j : Nat) (ru : Ixon.RecursorRule), rc.rules[j]? = some ru →
    ∃ cb' ms' ind' ct cty cnp,
      recordOf E₀ pInfo.blk = some cb' ∧
      cb'.info = .muts ms' ∧
      ms'[pInfo.idx]? = some (.indc ind') ∧
      ind'.ctors[j]? = some ct ∧
      ru.fields.toNat = ct.fields.toNat ∧
      ctorAt t E₀ pInfo.blk pInfo.idx j = some (cty, cnp)
  rules_ctor_load : ∀ (j : Nat) (ru : Ixon.RecursorRule), rc.rules[j]? = some ru →
    ∃ (h₁ h₂ : Heap F) (b_b : Bytes.Address) (bp ptr : SourceValue F)
      (cs₁ : List (Call F)) (cty : KExpr) (cnl cnp cnf : Nat)
      (xty xblk' xcidx xuns : SourceValue F),
      (∀ cl ∈ cs₁, cl ∈ rootCalls) ∧
      Bytes.RepAddressRef addrTy h₁ b_b bp ∧
      ixAddr b_b = pInfo.blk ∧
      pInfo.idx < 18446744069414584321 ∧ j < 18446744069414584321 ∧
      ObsFn W "Ingress::get_ci_cprj" [bp, .field (pInfo.idx : F), .field (j : F)] h₁ ptr h₂ cs₁ ∧
      ctorAt t E₀ pInfo.blk pInfo.idx j = some (cty, cnp) ∧
      loadValue h₂ ptr = .ok (.construct kciEnum "Ctor"
        [.field (cnl : F), xty, xblk', .field (pInfo.idx : F), xcidx, .field (cnp : F),
          .field (cnf : F), xuns]) ∧
      TmOExact (Core.keyOf t) h₂ cty xty

private theorem check_recs_pass2b {rootCalls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ R' : Ixon.Env} {B rb : _root_.Address} {cb crb : Ixon.Constant}
    {msB rs : Array Ixon.MutConst} {as_t : List Bytes.Address} {np bnl off : Nat}
    {lim : Option Nat} {os flat : List FlatEntry}
    (ht : t.check = .ok ()) (hwf : t.wf = true)
    (hS : LoadedReads.RunStore rootCalls E₀) (hH : LoadedReads.HashedRecordsStored rootCalls E₀)
    (hbd : Bounded rootCalls)
    (hR'agree : ∀ y c c', recordOf R' y = some c → recordOf E₀ y = some c' → c = c')
    (hcl' : UsedClosed R') (hlv' : StoreLevelsOk t E₀ (Held R'))
    (hM : ModeledAnswers rootCalls (Held R') (ReconView.ofStore t E₀))
    (hBlock : FamBlockBase E₀ B cb msB) (hRec : FamRecRecord E₀ rb crb rs)
    (hSrb : Held R' rb)
    (hnp_lt : np < 72057594037927936) (hoff_le : off ≤ 1) (hsz_lt : rs.size < 2 ^ 39)
    (hfrp_B : ∀ fb, firstRecrParentBlock t E₀ rb crb rs fb 0 rs.toList = some B)
    (hos : originals (FlatView.ofStore t E₀) off (indcAddrs B 0 msB.toList) = some os)
    (hflat : buildFlatAuxStep t E₀ rb crb rs B 0 rs.toList os = some flat)
    (hflat_len : flat.length = rs.size)
    (hflat_all : ∀ e ∈ flat, Held R' e.addr ∧ (∃ info, indDataAt t E₀ e.addr = some (some info)) ∧
      (∀ p ∈ e.params, AddrIn (Held R') (Core.keyOf t) p) ∧
      FlatEntryParamsOk (ReconView.ofStore t E₀) np e)
    (hRF : RecordFlatAux t E₀ rb crb rs flat)
    (hPD : FlatPeerDistinct flat)
    {k : Nat} {rc : Ixon.Recursor}
    (hrc : rs[k]? = some (.recr rc))
    (dk : Pass1RecData rootCalls t E₀ R' rb crb rs as_t np bnl off lim k rc)
    (p2k : Pass2ARecData rootCalls t E₀ R' B rb cb crb msB rs as_t np bnl off lim flat k rc dk) :
    Nonempty (Pass2BRecData rootCalls t E₀ rb crb rs np off flat k rc dk.pInfo dk.ty p2k.ek p2k.tot) := by
  have hinj : Function.Injective (Core.keyOf t) := fun _ _ h => Core.keyOf_inj hwf h
  have hinfo_k := indInfoAt_of_indDataAt_mro dk.pInfo_at
  obtain ⟨-, p_pb, cb_pb, ms_pb, ind_pb, -, -, hcb_pb, hms_pb, hms_pb_get, hinf_pb⟩ :=
    indInfoAt_inv hinfo_k
  have hpb_blk_eq : p_pb.block = dk.pInfo.blk := by
    have := congrArg IndInfo.blk hinf_pb; simpa using this.symm
  rw [hpb_blk_eq] at hcb_pb
  have hrb_ne_pblk : rb ≠ dk.pInfo.blk := by
    intro heq
    rw [← heq] at hcb_pb
    have hcb_eq := Option.some.inj (hcb_pb.symm.trans hRec.record); subst hcb_eq
    rw [hRec.muts] at hms_pb; injection hms_pb with hms_eq; subst hms_eq
    obtain ⟨_, hcontra⟩ := hRec.recrs _ (List.mem_of_getElem? (by rwa [Array.getElem?_toList]))
    cases hcontra
  have hdom_k : binderDomAfter
      (np + rs.size + rc.minors.toNat + dk.pInfo.ni) dk.ty = some dk.maj_dom :=
    binderDomAfter_of_stripPis dk.maj_strip
  obtain ⟨xrc, xty, xrules, xblk, xr_a, xpty, xp_uns, xpb_a, xi_a, xform, r_c,
      h_c, h_c', cs_c, a_r, ba_r, a_p, ba_p, h_maj, -, -,
      hsub_c, ha_r, hba_r, ha_p, hba_p, ra_r, rba_r, ra_p, rba_p, hty_tm, hty_in, hrls_rep,
      ext_maj, hmaj_sp, -, -, -, -, ev_can⟩ := dk.canon_raw
  have hk_lt : k < flat.length := by rw [hflat_len]; exact (Array.getElem?_eq_some_iff.mp hrc).1
  have finish :
      ∀ {sp : Nat} {e_sp : FlatEntry} {v209 v218 v247 v285 v323 : SourceValue F}
        {m210 m219 m248 m286 m324 m_can_in : Heap F}
        {cs229 cs258 cs296 cs334 cs_can_in : List (Call F)},
        Heap.Extends h_c m210 → Heap.Extends m324 m_can_in →
        (∀ cl ∈ cs258, cl ∈ rootCalls) → (∀ cl ∈ cs296, cl ∈ rootCalls) →
        (∀ cl ∈ cs334, cl ∈ rootCalls) → (∀ cl ∈ cs_can_in, cl ∈ rootCalls) →
        RepKLevel m210 (elimLevel off) v209 →
        ObsFn W "KernelCheck::build_rec_lvls_list" [.field (rc.lvls.toNat : F), .field 0]
          m210 v218 m219 cs229 →
        ObsFn W "KernelCheck::build_flat_block" [xblk, xpb_a, .field (off : F)]
          m219 v247 m248 cs258 →
        ObsFn W "KernelCheck::build_peer_recs" [v247, xblk, xr_a] m248 v285 m286 cs296 →
        ObsFn W "KernelCheck::build_flat_own_params" [v247] m286 v323 m324 cs334 →
        flat[sp]? = some e_sp → e_sp.addr = dk.paddr →
        ObsFn W "KernelCheck::canonical_rules_at_pos"
          [xrc, v247, .field (sp : F), .field (dk.pInfo.nctors : F), xpb_a,
            .field (dk.pInfo.idx : F), .field (np : F), .field (rs.size : F),
            .field (rc.minors.toNat : F), v218, v285, v323, xrules, xty, xpty,
            .field (dk.pInfo.nl : F), .field (dk.pInfo.ni : F), v209, .field (off : F), xform]
          m_can_in r_c h_c' cs_can_in →
        Nonempty (Pass2BRecData rootCalls t E₀ rb crb rs np off flat k rc dk.pInfo dk.ty p2k.ek p2k.tot) := by
    intro sp e_sp v209 v218 v247 v285 v323 m210 m219 m248 m286 m324 m_can_in
      cs229 cs258 cs296 cs334 cs_can_in ext210 ext_mid hsub258 hsub296 hsub334 hsub_can helim
      ev231 ev260 ev298 ev336 hsp_get hsp_addr ev_crp
    have ext219 := ext210.trans ev231.heap_extends
    have hrec_lvls : RepKLevelList m219 ((List.range rc.lvls.toNat).map .param) v218 := by
      simpa using build_rec_lvls_list_spec dk.lvls_lt (by simpa using ev231)
    obtain ⟨prim', cprim', msp', os', flat', hfrp', -, hcprim', hmsp', hos', hflat', -, -,
        hrep_flat', -⟩ :=
      build_flat_block_spec ht hwf hS hH hbd hR'agree hcl' hlv' hoff_le hsub258
        (hba_r ▸ hSrb) (hba_r ▸ hRec.record) hRec.muts
        (hba_p ▸ dk.pblk_held) (hba_p ▸ hcb_pb) hms_pb
        (Bytes.repAddressRef_heapMono₂ addrTy ext219 rba_r)
        (Bytes.repAddressRef_heapMono₂ addrTy ext219 rba_p) ev260
    rw [hba_r] at hfrp' hflat'; rw [hba_p] at hfrp'
    have hprim_eq : prim' = B := Option.some.inj (hfrp'.symm.trans (hfrp_B dk.pInfo.blk))
    subst prim'
    have hcprim_eq : cprim' = cb := Option.some.inj (hcprim'.symm.trans hBlock.record)
    subst hcprim_eq
    rw [hBlock.muts] at hmsp'; injection hmsp' with hmsp_eq; subst hmsp_eq
    have hos_eq : os' = os := Option.some.inj (hos'.symm.trans hos); subst os'
    have hflat_eq : flat' = flat := Option.some.inj (hflat'.symm.trans hflat); subst flat'
    obtain ⟨peers, hrep_peers, hpeers_map⟩ :=
      build_peer_recs_spec ht hwf hS hH hbd hR'agree hcl' hlv' hsub296
        (hba_r ▸ hSrb) (hba_r ▸ hRec.record) hRec.muts (hba_r ▸ hRF) hPD hrep_flat'
        (Bytes.repAddressRef_heapMono₂ addrTy (ext219.trans ev260.heap_extends) rba_r) ev298
    rw [hba_r] at hpeers_map
    obtain ⟨fop, hfop, hfop_len, hfop56, hrep_fop⟩ :=
      build_flat_own_params_spec ht hwf hS hH hbd hR'agree hcl' hlv' flat hsub334
        (flatList_mono ev298.heap_extends hrep_flat')
        (fun e he => ⟨(hflat_all e he).1, (hflat_all e he).2.1⟩) ev336
    match Obs.«KernelCheck::canonical_rules_at_pos».obs ev_crp with
    | .run (x_is_aux := xaux) (x_spec_params := xsp) (x_occ_us := xus)
        (v59 := v59) (m2 := m2) (m60 := m60) (cs70 := cs_brt)
        (m_uszksxrg := m_sg) (cs_vcbgkffy := cs_sg)
        (m224 := m224) (m261 := m261) (m246 := m246)
        (v384 := v384) (m385 := m385) (cs395 := cs395)
        (v421 := v421) (m422 := m422) (cs432 := cs432)
        (v_ubccbken := v_cmp) (m_xvqyrbqu := m_cmp) (cs_qxhjvbns := cs_cmp)
        (ev15 := ev15) (ev72 := ev_brt) (sg_xtajopni := sg_wrap)
        (ev236 := ev_lenF) (ev271 := ev_bm) (ev258 := ev_lenM)
        (ev397 := ev_cbp) (ev434 := ev_pop) (ev_fswvniux := ev_cmp) (hc671 := hc_crp) .. =>
      have ext248_in : Heap.Extends m248 m_can_in :=
        ev298.heap_extends.trans (ev336.heap_extends.trans ext_mid)
      have hsp_lt : sp < flat.length := (List.getElem?_eq_some_iff.mp hsp_get).1
      -- First pin `sp = k` via `build_rec_type_spec` + `recTypeAt_shape_and_motive`
      have hsp_eq_k : sp = k := by
        have ext248_m2 := ext248_in.trans ev15.heap_extends
        have ext210_m2 := ev231.heap_extends.trans (ev260.heap_extends.trans ext248_m2)
        have ext_hc_m60 := ext210.trans (ext210_m2.trans ev_brt.heap_extends)
        have h0_lt : 0 < flat.length := by omega
        obtain ⟨e0, he0_get⟩ : ∃ e0, flat[0]? = some e0 := ⟨flat[0], List.getElem?_eq_getElem h0_lt⟩
        obtain ⟨ind0, hind0⟩ := (hflat_all e0 (List.mem_of_getElem? he0_get)).2.1
        have hni_lt : dk.pInfo.ni < 72057594037927936 := by rw [← dk.indices_eq]; exact dk.indices_lt
        obtain ⟨Rty, tot', htot', -, hRty_ev, hRty_tm, hRty_in⟩ :=
          build_rec_type_spec ht hwf hS hH hbd hR'agree hcl' hlv' hM hoff_le hnp_lt hni_lt rfl
            he0_get hsp_get hind0 (hsp_addr ▸ dk.pInfo_at) hfop hfop_len hfop56
            (fun cl hcl => hsub_can cl (mem_of_eq hc_crp (by mro_call_mem)))
            (repKLevel_heapMono₂ ext210_m2 helim)
            (flatList_mono ext248_m2 hrep_flat')
            (fieldList_mono (ext_mid.trans ev15.heap_extends) hrep_fop) hflat_all ev_brt
        have htot_eq : tot' = p2k.tot := Option.some.inj (htot'.symm.trans p2k.tot_eq); subst htot_eq
        obtain ⟨-, hwrap⟩ :=
          seg_dckjugtb_wrapConsEqObs ht hwf hS hH hbd hR'agree hcl' hlv'
            (fun cl hcl => hsub_can cl (mem_of_eq hc_crp (by mro_call_mem)))
            hRty_tm hRty_in (hty_tm.mono ext_hc_m60) sg_wrap
        obtain ⟨f0, hf0⟩ := hRty_ev
        obtain ⟨lenP, lenI, _, _, concl_r, hlenP_le, hlenI_le, -, hpeel_r, hne_concl_r, hfn_concl_r, -, -⟩ :=
          recTypeAt_shape_and_motive (hf0 f0 (Nat.le_refl f0)) hsp_get (hsp_addr ▸ dk.pInfo_at) p2k.tot_eq
        have hpeel_ty : peelForalls (np + rs.size + rc.minors.toNat + dk.pInfo.ni + 1) dk.ty =
            some dk.motive_body := dk.indices_eq ▸ dk.motive_peel
        have hne_mbody : ∀ d b bm, dk.motive_body ≠ .forallE d b bm := fun d b bm heq => by
          have hfn := dk.motive_fn; rw [heq] at hfn; simp [Expr.getAppFn] at hfn
        obtain ⟨hdepth_eq, hwrap_concl⟩ :=
          wrapConsEqObs_peelForalls _ _ hwrap hpeel_r hne_concl_r hpeel_ty hne_mbody
        have hlenP_eq : lenP = np := by have := p2k.minors_eq_tot; omega
        have hlenI_eq : lenI = dk.pInfo.ni := by have := p2k.minors_eq_tot; omega
        subst lenP; subst lenI
        have hfn_bvar := wrapConsEqObs_getAppFn_bvar hwrap_concl hfn_concl_r
        have hmfn_k : dk.motive_body.getAppFn =
            .bvar (np + rs.size + rc.minors.toNat + dk.pInfo.ni - (np + k)) :=
          dk.indices_eq ▸ dk.motive_fn
        have hbvar_eq := Expr.bvar.inj (hfn_bvar.symm.trans hmfn_k)
        have := p2k.minors_eq_tot
        omega
      subst sp
      obtain ⟨hm2, ek', hek'_get, hrep_ek⟩ :=
        flat_member_at_spec flat k hk_lt (by omega) ev15 (flatList_mono ext248_in hrep_flat')
      subst m2
      have hek_eq : ek' = p2k.ek := Option.some.inj (hek'_get.symm.trans p2k.ek_at); subst ek'
      obtain ⟨_, _, _, _, htup, -, -, hsp_rep, hus_rep⟩ := hrep_ek
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htup
      obtain ⟨-, rfl, rfl, rfl⟩ := htup
      obtain ⟨ext_sg, -⟩ :=
        seg_dckjugtb_heapEqOrWrap (fun cl hcl => hsub_can cl (mem_of_eq hc_crp (by mro_call_mem))) sg_wrap
      have ext_in_246 : Heap.Extends m_can_in m246 :=
        ev_brt.heap_extends.trans (ext_sg.trans (ev_lenF.heap_extends.trans
          (ev_bm.heap_extends.trans ev_lenM.heap_extends)))
      have ext248_246 := ext248_in.trans ext_in_246
      have hsub_cbp : ∀ cl ∈ cs395, cl ∈ rootCalls :=
        fun cl hcl => hsub_can cl (mem_of_eq hc_crp (by mro_call_mem))
      obtain ⟨selfOff, hcbp, hso_le_tot, hv384⟩ :=
        ctors_before_pos_spec ht hwf hS hH hbd hR'agree hcl' hlv' flat k 0 p2k.tot
          (Nat.zero_le k) (by omega) (by have := p2k.tot_lt; omega) p2k.tot_eq
          hsub_cbp
          (flatList_mono ext248_246 hrep_flat')
          (fun e he => (hflat_all e he).1) (by simpa using ev_cbp)
      rw [Nat.sub_zero] at hcbp
      subst hv384
      have hso_plus_le : selfOff + dk.pInfo.nctors ≤ p2k.tot := by
        have hstep : ctorsBefore (ReconView.ofStore t E₀) flat (k + 1) =
            some (selfOff + dk.pInfo.nctors) := by
          have aux_step : ∀ (es : List FlatEntry) (i cb : Nat) (e : FlatEntry) (d : IndData),
              es[i]? = some e → (ReconView.ofStore t E₀).ind e.addr = some (some d) →
              ctorsBefore (ReconView.ofStore t E₀) es i = some cb →
              ctorsBefore (ReconView.ofStore t E₀) es (i + 1) = some (cb + d.nctors) := by
            intro es
            induction es with
            | nil => intro i _ _ _ hi; cases hi
            | cons e' rest ih =>
              intro i cb e d hi hd hcb
              cases i with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
                simp only [ctorsBefore, Option.some.injEq] at hcb; subst hcb
                simp [ctorsBefore, hd]
              | succ i =>
                simp only [List.getElem?_cons_succ] at hi
                simp only [ctorsBefore] at hcb ⊢
                cases h1 : (ReconView.ofStore t E₀).ind e'.addr with
                | none => rw [h1] at hcb; cases hcb
                | some o =>
                  rw [h1] at hcb
                  cases o with
                  | none => cases hcb
                  | some d' =>
                    cases h2 : ctorsBefore (ReconView.ofStore t E₀) rest i with
                    | none => rw [h2] at hcb; cases hcb
                    | some cb' =>
                      rw [h2] at hcb; simp only [Option.some.injEq] at hcb; subst hcb
                      rw [ih i cb' e d hi hd h2]; simp [Nat.add_assoc]
          exact aux_step flat k selfOff p2k.ek dk.pInfo p2k.ek_at (p2k.ek_addr ▸ dk.pInfo_at) hcbp
        exact ctorsBefore_le_flatTotalCtors (ReconView.ofStore t E₀) flat (k + 1) p2k.tot _
          p2k.tot_eq hstep
      have hpeers_len : peers.length = fop.length := by
        have h1 : peers.length = (peers.map ixAddr).length := (List.length_map _).symm
        rw [h1, hpeers_map, recAddrs, List.length_map, List.length_zipIdx, Array.length_toList,
          hfop_len, hflat_len]
      have ext_in_385 := ext_in_246.trans ev_cbp.heap_extends
      have ext248_385 := ext248_in.trans ext_in_385
      have ext_hc_385 : Heap.Extends h_c m385 :=
        ext210.trans (ev231.heap_extends.trans (ev260.heap_extends.trans ext248_385))
      have ext219_385 := ev260.heap_extends.trans ext248_385
      have ext286_385 := ev336.heap_extends.trans (ext_mid.trans ext_in_385)
      have ext324_385 := ext_mid.trans ext_in_385
      have ext210_385 := ev231.heap_extends.trans ext219_385
      have hsub_pop : ∀ cl ∈ cs432, cl ∈ rootCalls :=
        fun cl hcl => hsub_can cl (mem_of_eq hc_crp (by mro_call_mem))
      obtain ⟨bodies, hbodies_ev, hrep_bodies⟩ :=
        populate_rules_spec (nMot := rs.size) ht hwf hS hH hbd hR'agree hcl' hlv' hM
          dk.pnctors_lt dk.pidx_lt hnp_lt (by omega) (by have := p2k.tot_lt; omega) hso_plus_le
          hfop_len (by omega) hpeers_len hfop56 (hba_p ▸ dk.pblk_held)
          dk.pInfo.nctors 0 (by omega)
          hsub_pop
          (Bytes.repAddressRef_heapMono₂ addrTy ext_hc_385 rba_p)
          (repList_heapMono₂ KernelLevels.klevelListEnum (R := RepKLevel) (fun _ _ _ _ ext hx => repKLevel_heapMono₂ ext hx) ext_in_385 hus_rep)
          (repList_heapMono₂ KernelLevels.klevelListEnum (R := RepKLevel) (fun _ _ _ _ ext hx => repKLevel_heapMono₂ ext hx) ext219_385 hrec_lvls)
          (flatList_mono ext248_385 hrep_flat')
          (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ext286_385 hrep_peers)
          (fieldList_mono ext324_385 hrep_fop)
          (repList_heapMono₂ kexprListEnum (R := TmOExact (Core.keyOf t)) (fun _ _ _ _ ext hx => hx.mono ext) ext_in_385 hsp_rep)
          (hflat_all p2k.ek (List.mem_of_getElem? p2k.ek_at)).2.2.1
          (repKLevel_heapMono₂ ext210_385 helim)
          (by rw [p2k.minors_eq_tot] at ev_pop; simpa using ev_pop)
      rw [hba_p, hpeers_map] at hbodies_ev
      simp only [List.drop_zero] at hbodies_ev
      have hbodies_len : bodies.length = rc.rules.toList.length := by
        obtain ⟨f0, hf0⟩ := hbodies_ev
        have hrb := hf0 f0 (Nat.le_refl f0)
        have hlen_rb : ∀ (cs : List Nat) (bs : List KExpr),
            ruleBodies (ReconView.ofStore t E₀) f0 flat fop (recAddrs rb rs)
              np rs.size p2k.tot p2k.ek.levels ((List.range rc.lvls.toNat).map .param)
              p2k.ek.aux p2k.ek.params (elimLevel off) dk.pInfo.blk dk.pInfo.idx selfOff cs = some bs →
            bs.length = cs.length := by
          intro cs
          induction cs with
          | nil => intro bs hb; simp only [ruleBodies, Option.some.injEq] at hb; subst hb; rfl
          | cons c rest ih =>
            intro bs hb
            simp only [ruleBodies] at hb
            cases hct : (ReconView.ofStore t E₀).ctor dk.pInfo.blk dk.pInfo.idx c with
            | none => rw [hct] at hb; cases hb
            | some p =>
              rw [hct] at hb; dsimp only at hb
              cases h1 : ruleBody (ReconView.ofStore t E₀) f0 flat fop (recAddrs rb rs) p.1
                  (selfOff + c) np rs.size p2k.tot p.2 p2k.ek.levels
                  ((List.range rc.lvls.toNat).map Ix.Kernel.Level.param)
                  p2k.ek.aux p2k.ek.params (elimLevel off) with
              | none => rw [h1] at hb; cases hb
              | some b =>
                rw [h1] at hb
                simp only [Option.map_eq_some_iff] at hb
                obtain ⟨bs', h2, rfl⟩ := hb
                simp [ih bs' h2]
        have h1 := hlen_rb (List.range dk.pInfo.nctors) bodies hrb
        simp [dk.rules_len] at h1 ⊢; exact h1
      have ext_hc_422 := ext_hc_385.trans ev_pop.heap_extends
      have hsub_cmp : ∀ cl ∈ cs_cmp, cl ∈ rootCalls :=
        fun cl hcl => hsub_can cl (mem_of_eq hc_crp (by mro_call_mem))
      have ev_cmp' : ObsFn W "KernelCheck::compare_rules"
          [xrules, v421, .field (np : F), .field (rs.size : F), .field (p2k.tot : F),
            xpb_a, .field (dk.pInfo.idx : F), .field (dk.pInfo.nctors : F), .field ((0 : Nat) : F),
            v209, xty, .field (selfOff : F)] m422 v_cmp m_cmp cs_cmp := by
        rw [p2k.minors_eq_tot] at ev_cmp; simpa using ev_cmp
      have hfollow := compare_rules_spec hbd
        (by have := p2k.tot_lt; omega) rc.rules.toList bodies 0
        (by omega) (by simp [dk.rules_len]; omega) hsub_cmp
        (hrls_rep.mono ext_hc_422) hrep_bodies (hty_tm.mono ext_hc_422)
        (repKLevel_heapMono₂ (ext210_385.trans ev_pop.heap_extends) helim) ev_cmp'
      have hnfields := compare_rules_nfields_spec ht hwf hS hH hbd hR'agree hcl' hlv'
        (by have := dk.pidx_lt; omega) (hba_p ▸ dk.pblk_held)
        rc.rules.toList bodies 0 (by omega) (by simp [dk.rules_len]; have := dk.pnctors_lt; omega)
        hsub_cmp (Bytes.repAddressRef_heapMono₂ addrTy ext_hc_422 rba_p)
        (hrls_rep.mono ext_hc_422) hrep_bodies ev_cmp'
      exact ⟨{
        fop := fop
        fop_eq := hfop
        selfOff := selfOff
        selfOff_eq := hcbp
        selfOff_le := hso_plus_le
        bodies := bodies
        bodies_ev := hbodies_ev
        rules_follow := fun j ru hru => by
          have hru' : rc.rules.toList[j]? = some ru := by rwa [Array.getElem?_toList]
          obtain ⟨rhs, cb_r, hld, hcb, hrf⟩ := hfollow j ru hru'
          exact ⟨rhs, cb_r, by simpa using hld, hcb, by simpa using hrf⟩
        rules_ctor_info := fun j ru hru => by
          have hru' : rc.rules.toList[j]? = some ru := by rwa [Array.getElem?_toList]
          obtain ⟨cb', ms', ind', ct, cty, cnp, hcb', hms', hind', hct', hnf, hcta, -⟩ :=
            hnfields j ru hru'
          rw [hba_p] at hcb' hcta
          exact ⟨cb', ms', ind', ct, cty, cnp, hcb', hms', hind', by simpa using hct',
            hnf, by simpa using hcta⟩
        rules_ctor_load := fun j ru hru => by
          have hru' : rc.rules.toList[j]? = some ru := by rwa [Array.getElem?_toList]
          obtain ⟨_, _, _, _, cty, cnp, -, -, -, -, -, hcta, h₁, h₂, b_b, bp, ptr, cs₁, cnl, cnf,
            xty_c, xblk', xcidx, xuns, hsub₁, rbb, hbb, hj_lt, ev_c, hld_c, htm_c⟩ :=
            hnfields j ru hru'
          rw [hba_p] at hcta hbb
          simp only [Nat.zero_add] at hcta hj_lt ev_c
          exact ⟨h₁, h₂, b_b, bp, ptr, cs₁, cty, cnl, cnp, cnf, xty_c, xblk', xcidx, xuns,
            hsub₁, rbb, hbb, by have := dk.pidx_lt; omega, hj_lt, ev_c, hcta, hld_c, htm_c⟩
      }⟩
  have unpack_aux_segs :
      ∀ {m324 m363 m355 m346 m478 m_yr : Heap F}
        {x361 y362 x353 y398 y354 v345 v477 v_us v209 v218 v247 v285 v323 : SourceValue F}
        {cs372 cs386 cs408 cs480 cs_jqu : List (Call F)},
        Heap.Extends h_c m324 →
        (∀ cl ∈ cs372, cl ∈ rootCalls) → (∀ cl ∈ cs386, cl ∈ rootCalls) →
        (∀ cl ∈ cs480, cl ∈ rootCalls) →
        ObsFn W "KernelCheck::is_muts_block" [xblk] m324 x361 m363 cs372 →
        ObsFn W "KernelCheck::is_muts_block" [xpb_a] m363 y362 m355 cs386 →
        evalBinOp .mul x361 y362 = .ok x353 →
        ObsFn W "Bytes::address_eq" [xblk, xpb_a] m355 y398 m346 cs408 →
        evalBinOp .sub (.field 1) y398 = .ok y354 →
        evalBinOp .mul x353 y354 = .ok v345 →
        Obs.«KernelCheck::check_recursor_canonical_at».Seg2 v345 v323 v285 v247 v218 v209
          (.field (dk.pInfo.nl : F)) xpty (.field (dk.pInfo.np : F)) (.field (dk.pInfo.ni : F))
          (.field (dk.pInfo.nctors : F)) xpb_a (.field (dk.pInfo.idx : F))
          (.field (rc.lvls.toNat : F)) xty (.field (np : F)) (.field (dk.pInfo.ni : F))
          (.field (rs.size : F)) (.field (rc.minors.toNat : F)) xrules (.field 0) (.field 0)
          xblk (.field (k : F)) xrc
          (.construct kciEnum "Rec" [.field (rc.lvls.toNat : F), xty, .field (np : F),
            .field (dk.pInfo.ni : F), .field (rs.size : F), .field (rc.minors.toNat : F), xrules,
            .field 0, .field 0, xblk, .field (k : F)])
          xr_a
          (.construct kciEnum "Induct" [.field (dk.pInfo.nl : F), xpty, .field (dk.pInfo.np : F),
            .field (dk.pInfo.ni : F), .field (dk.pInfo.nctors : F), xp_uns, xpb_a,
            .field (dk.pInfo.idx : F)])
          xi_a (.field (off : F)) (.field (bnl : F)) xform m346 v477 m478 cs480 →
        Obs.«KernelCheck::check_recursor_canonical_at».Seg_aowwkmcx v477 v345 v323 v285 v247 v218 v209
          (.field (dk.pInfo.nl : F)) xpty (.field (dk.pInfo.np : F)) (.field (dk.pInfo.ni : F))
          (.field (dk.pInfo.nctors : F)) xpb_a (.field (dk.pInfo.idx : F))
          (.field (rc.lvls.toNat : F)) xty (.field (np : F)) (.field (dk.pInfo.ni : F))
          (.field (rs.size : F)) (.field (rc.minors.toNat : F)) xrules (.field 0) (.field 0)
          xblk (.field (k : F)) xrc
          (.construct kciEnum "Rec" [.field (rc.lvls.toNat : F), xty, .field (np : F),
            .field (dk.pInfo.ni : F), .field (rs.size : F), .field (rc.minors.toNat : F), xrules,
            .field 0, .field 0, xblk, .field (k : F)])
          xr_a
          (.construct kciEnum "Induct" [.field (dk.pInfo.nl : F), xpty, .field (dk.pInfo.np : F),
            .field (dk.pInfo.ni : F), .field (dk.pInfo.nctors : F), xp_uns, xpb_a,
            .field (dk.pInfo.idx : F)])
          xi_a (.field (off : F)) (.field (bnl : F)) xform m478 v_us m_yr cs_jqu →
        v345 = auxVal true ∧ Heap.Extends m324 m_yr ∧
          RepList kexprListEnum (TmOExact (Core.keyOf t)) m_yr
            ((dk.maj_dom.getAppArgs.take dk.pInfo.np).map
              (Ix.Kernel.Expr.lowerBVars (rs.size + rc.minors.toNat + dk.pInfo.ni) 0)) v477 ∧
          RepKLevelList m_yr dk.maj_lvls v_us := by
    intro m324 m363 m355 m346 m478 m_yr x361 y362 x353 y398 y354 v345 v477 v_us v209 v218
      v247 v285 v323 cs372 cs386 cs408 cs480 cs_jqu ext324 hsub372 hsub386 hsub480
      ev374 ev388 op368 ev410 op404 op360 sg2 sg3
    have hx361 := is_muts_block_spec hS hsub372 (hba_r ▸ hRec.record)
      (Bytes.repAddressRef_heapMono₂ addrTy ext324 rba_r) ev374
    rw [hRec.muts] at hx361; dsimp only at hx361
    have hy362 := is_muts_block_spec hS hsub386 (hba_p ▸ hcb_pb)
      (Bytes.repAddressRef_heapMono₂ addrTy (ext324.trans ev374.heap_extends) rba_p) ev388
    rw [hms_pb] at hy362; dsimp only at hy362
    have ext355 := ext324.trans (ev374.heap_extends.trans ev388.heap_extends)
    obtain ⟨hy398, hm346⟩ := Lib.address_eq_spec ev410
      (Bytes.repAddressRef_heapMono₂ addrTy ext355 rba_r)
      (Bytes.repAddressRef_heapMono₂ addrTy ext355 rba_p)
    have hba_ne : ba_r ≠ ba_p := fun heq =>
      hrb_ne_pblk (hba_r.symm.trans ((congrArg ixAddr heq).trans hba_p))
    rw [ite_eq_right hba_ne] at hy398
    rw [hx361, hy362] at op368; simp only [evalBinOp, mul_one, Except.ok.injEq] at op368
    rw [hy398] at op404; simp only [evalBinOp, sub_zero, Except.ok.injEq] at op404
    rw [← op368, ← op404] at op360; simp only [evalBinOp, mul_one, Except.ok.injEq] at op360
    have hv345 : v345 = .field 1 := op360.symm
    subst hv345
    have hsum_lt : np + rs.size + rc.minors.toNat + dk.pInfo.ni < 4611686018427387904 := by
      have := dk.indices_lt; have := dk.minors_lt; have := dk.indices_eq; omega
    have ext_324_346 : Heap.Extends m324 m346 :=
      ev374.heap_extends.trans (ev388.heap_extends.trans ev410.heap_extends)
    have ext_hc_346 := ext324.trans ext_324_346
    cases sg2 with
    | other hne _ _ _ => exact (hne rfl).elim
    | n1 _ _ ev_sp hc_sp =>
      obtain ⟨d_sp, hd_sp, -, hrep_sp, -⟩ :=
        extract_aux_spec_params_from_rec_spec hsum_lt dk.pnp_lt
          (ext_maj.trans ext_hc_346) hmaj_sp
          (RomBound.bounded_mono hbd fun cl hcl => hsub480 cl (by rw [hc_sp]; simp [hcl]))
          (hty_tm.mono ext_hc_346) hty_in ev_sp
      have hd_sp_eq : d_sp = dk.maj_dom := Option.some.inj (hd_sp.symm.trans hdom_k)
      subst hd_sp_eq
      cases sg3 with
      | other hne _ _ _ => exact (hne rfl).elim
      | n1 _ _ ev_us _ =>
        obtain ⟨d_us, pa_us, us_ex, hd_us, hfn_us, hrep_us⟩ :=
          extract_aux_occ_us_spec (by omega)
            (ext_maj.trans (ext_hc_346.trans ev_sp.heap_extends)) hmaj_sp
            (hty_tm.mono (ext_hc_346.trans ev_sp.heap_extends)) ev_us
        have hd_us_eq : d_us = dk.maj_dom := Option.some.inj (hd_us.symm.trans hdom_k)
        subst hd_us_eq
        have hfc := hfn_us.symm.trans dk.maj_fn
        injection hfc with _ hus_eq; subst hus_eq
        refine ⟨rfl, ext_324_346.trans (ev_sp.heap_extends.trans ev_us.heap_extends),
          repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext hx => hx.mono ext) ev_us.heap_extends hrep_sp,
          hrep_us⟩
  match Obs.«KernelCheck::check_recursor_canonical_at».obs ev_can with
  | .Induct_n1_bind (hv15 := hv15) (hv86 := hv86) (sg217 := sg1) (ev231 := ev231)
      (ev260 := ev260) (ev298 := ev298) (ev336 := ev336) (ev374 := ev374) (ev388 := ev388)
      (op368 := op368) (ev410 := ev410) (op404 := op404) (op360 := op360)
      (sg485 := sg2) (sg_berdancy := sg3) (cs497 := cs497) (ev499 := ev499) (ev572 := ev572) (hc725 := hc) .. =>
    simp only [kciEnum, Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv15 hv86
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv15
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv86
    obtain ⟨ext210, -, helim⟩ := seg1_elim_spec hoff_le sg1
    have ext219 := ext210.trans ev231.heap_extends
    have ext324 := ext219.trans (ev260.heap_extends.trans (ev298.heap_extends.trans ev336.heap_extends))
    obtain ⟨hv345, ext_yr, hrep_sp, hrep_us⟩ := unpack_aux_segs ext324
      (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
      (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
      (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
      ev374 ev388 op368 ev410 op404 op360 sg2 sg3
    obtain ⟨prim', cprim', msp', os', flat', hfrp', -, hcprim', hmsp', hos', hflat', -, -,
        hrep_flat', -⟩ :=
      build_flat_block_spec ht hwf hS hH hbd hR'agree hcl' hlv' hoff_le
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        (hba_r ▸ hSrb) (hba_r ▸ hRec.record) hRec.muts
        (hba_p ▸ dk.pblk_held) (hba_p ▸ hcb_pb) hms_pb
        (Bytes.repAddressRef_heapMono₂ addrTy ext219 rba_r)
        (Bytes.repAddressRef_heapMono₂ addrTy ext219 rba_p) ev260
    rw [hba_r] at hfrp' hflat'; rw [hba_p] at hfrp'
    have hprim_eq : prim' = B := Option.some.inj (hfrp'.symm.trans (hfrp_B dk.pInfo.blk))
    subst prim'
    have hcprim_eq : cprim' = cb := Option.some.inj (hcprim'.symm.trans hBlock.record)
    subst hcprim_eq
    rw [hBlock.muts] at hmsp'; injection hmsp' with hmsp_eq; subst hmsp_eq
    have hos_eq : os' = os := Option.some.inj (hos'.symm.trans hos); subst os'
    have hflat_eq : flat' = flat := Option.some.inj (hflat'.symm.trans hflat); subst flat'
    rw [hv345] at ev499
    have ext248_yr := ev298.heap_extends.trans (ev336.heap_extends.trans ext_yr)
    have hres_fpk := flat_find_pos_kind_spec hinj flat 0
      (RomBound.bounded_mono (calls₁ := cs497) hbd fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
      (flatList_mono ext248_yr hrep_flat')
      (Bytes.repAddressRef_heapMono₂ addrTy (ext324.trans ext_yr) ra_p) hrep_sp hrep_us
      (by simpa using ev499)
    rcases hres_fpk with ⟨sp, e_sp, hsp_get, hsp_addr, -, -, hr_eq⟩ | ⟨-, hr_eq⟩
    · simp only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Nat.zero_add] at hr_eq
      subst hr_eq
      exact finish ext210 (ext_yr.trans ev499.heap_extends)
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        helim ev231 ev260 ev298 ev336 hsp_get (ha_p ▸ hsp_addr) ev572
    · injection hr_eq with h1; injection h1 with h2 _
      exact absurd (Value.field.inj h2) one_ne_zero
  | .Induct_other (hv15 := hv15) (hv86 := hv86) (sg217 := sg1) (ev231 := ev231)
      (ev260 := ev260) (ev298 := ev298) (ev336 := ev336) (ev374 := ev374) (ev388 := ev388)
      (op368 := op368) (ev410 := ev410) (op404 := op404) (op360 := op360)
      (sg485 := sg2) (sg_berdancy := sg3) (ev499 := ev499) (ev743 := ev743)
      (ev790 := ev790) (hc943 := hc) .. =>
    simp only [kciEnum, Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv15 hv86
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv15
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv86
    obtain ⟨ext210, -, helim⟩ := seg1_elim_spec hoff_le sg1
    have ext219 := ext210.trans ev231.heap_extends
    have ext324 := ext219.trans (ev260.heap_extends.trans (ev298.heap_extends.trans ev336.heap_extends))
    obtain ⟨-, ext_yr, -, -⟩ := unpack_aux_segs ext324
      (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
      (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
      (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
      ev374 ev388 op368 ev410 op404 op360 sg2 sg3
    obtain ⟨prim', cprim', msp', os', flat', hfrp', -, hcprim', hmsp', hos', hflat', -, -,
        hrep_flat', -⟩ :=
      build_flat_block_spec ht hwf hS hH hbd hR'agree hcl' hlv' hoff_le
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        (hba_r ▸ hSrb) (hba_r ▸ hRec.record) hRec.muts
        (hba_p ▸ dk.pblk_held) (hba_p ▸ hcb_pb) hms_pb
        (Bytes.repAddressRef_heapMono₂ addrTy ext219 rba_r)
        (Bytes.repAddressRef_heapMono₂ addrTy ext219 rba_p) ev260
    rw [hba_r] at hfrp' hflat'; rw [hba_p] at hfrp'
    have hprim_eq : prim' = B := Option.some.inj (hfrp'.symm.trans (hfrp_B dk.pInfo.blk))
    subst prim'
    have hcprim_eq : cprim' = cb := Option.some.inj (hcprim'.symm.trans hBlock.record)
    subst hcprim_eq
    rw [hBlock.muts] at hmsp'; injection hmsp' with hmsp_eq; subst hmsp_eq
    have hos_eq : os' = os := Option.some.inj (hos'.symm.trans hos); subst os'
    have hflat_eq : flat' = flat := Option.some.inj (hflat'.symm.trans hflat); subst flat'
    have ext248_487 := ev298.heap_extends.trans (ev336.heap_extends.trans (ext_yr.trans ev499.heap_extends))
    obtain ⟨-, hres_fp⟩ := flat_find_pos_spec flat 0
      (flatList_mono ext248_487 hrep_flat')
      (Bytes.repAddressRef_heapMono₂ addrTy (ext324.trans (ext_yr.trans ev499.heap_extends)) ra_p)
      (by simpa using ev743)
    rcases hres_fp with ⟨sp, e_sp, hsp_get, hsp_addr, hr_eq⟩ | ⟨-, hr_eq⟩
    · simp only [Value.tuple.injEq, List.cons.injEq, and_true, true_and, Nat.zero_add] at hr_eq
      subst hr_eq
      exact finish ext210 (ext_yr.trans (ev499.heap_extends.trans ev743.heap_extends))
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        (fun cl hcl => hsub_c cl (mem_of_eq hc (by mro_call_mem)))
        helim ev231 ev260 ev298 ev336 hsp_get (ha_p ▸ hsp_addr) ev790
    · injection hr_eq with h1; injection h1 with h2 _
      exact absurd (Value.field.inj h2) one_ne_zero
  | .other (hne944 := hne) .. => exact (hne _ (by simp) rfl).elim

/-! ## Section 5: Exported observation records (`ModeledRecEntryObs`, `ModeledRecsObsData`),
`check_family_obs`, `check_family_rec_typed`, and `check_family_obs_of_rprj` -/

/-- Per-recursor observation data extracted from `KernelModeled::check_family` for recursor `k`
of the modeled recursor block `rb`. -/
structure ModeledRecEntryObs (rootCalls : List (Call F)) (t : Ix.Kernel.RoleTable)
    (E₀ R' : Ixon.Env) (B rb : _root_.Address) (cb crb : Ixon.Constant)
    (msB rs : Array Ixon.MutConst) (np bnl off : Nat) (lim : Option Nat)
    (flat : List FlatEntry) (fop : List Nat) (tot : Nat)
    (k : Nat) (rc : Ixon.Recursor) : Type where
  k_false : rc.k = false
  unsafe_false : rc.isUnsafe = false
  params_eq : rc.params.toNat = np
  motives_eq : rc.motives.toNat = rs.size
  minors_eq : rc.minors.toNat = tot
  lvls_eq : rc.lvls.toNat = bnl + off
  lvls_lt : rc.lvls.toNat < 4294967296
  ty : KExpr
  ty_loaded : loadedAt t (fun x => E₀.blobs.get? x) crb (blockSelf t rb rs) rc.lvls.toNat
    (mutsRoot rs k) rc.typ = some ty
  ty_hasFvar : ty.hasFvar = false
  ty_loose : ty.looseBVarsBounded 0 = true
  ty_lvls : ty.allLevelParamsDefined (List.range (bnl + off)) = true
  ty_letFree : letFree ty = true
  ty_no_self_fam : ∀ i rc', rs[i]? = some (.recr rc') →
    ty.mentionsConst (Core.keyOf t (IxVM.V05.memberAddr rb i (.recr rc'))) = false
  paddr : _root_.Address
  pInfo : IndData
  pInfo_at : indDataAt t E₀ paddr = some (some pInfo)
  paddr_held : Held R' paddr
  pblk_held : Held R' pInfo.blk
  paddr_load_obs : ∃ (h₁ h₂ : Heap F) (a_b : Bytes.Address) (ap ptr : SourceValue F)
      (cs₁ : List (Call F)) (nl ty_p np_v ni_v nc_v u_v blk_v idx_v : SourceValue F),
    (∀ cl ∈ cs₁, cl ∈ rootCalls) ∧
    Bytes.RepAddressRef addrTy h₁ a_b ap ∧
    ixAddr a_b = paddr ∧
    ObsFn W "Ingress::get_ci" [ap] h₁ ptr h₂ cs₁ ∧
    loadValue h₂ ptr = .ok (.construct kciEnum "Induct"
      [nl, ty_p, np_v, ni_v, nc_v, u_v, blk_v, idx_v]) ∧
    TmOExact (Core.keyOf t) h₂ pInfo.ty ty_p
  indices_eq : rc.indices.toNat = pInfo.ni
  rules_len : rc.rules.size = pInfo.nctors
  maj_bs : List (KExpr × BinderMeta)
  maj_dom : KExpr
  maj_body : KExpr
  maj_bm : BinderMeta
  maj_lvls : List KLevel
  maj_args : List KExpr
  maj_strip : ty.stripPis (np + rs.size + tot + pInfo.ni) =
    some (maj_bs, .forallE maj_dom maj_body maj_bm)
  maj_fn : maj_dom.getAppFn = .const (Core.keyOf t paddr) maj_lvls
  maj_args_eq : maj_dom.getAppArgs = maj_args
  maj_args_len : maj_args.length = pInfo.np + pInfo.ni
  maj_args_drop : maj_args.drop pInfo.np =
    (List.range pInfo.ni).map (fun m => .bvar (pInfo.ni - 1 - m))
  maj_pins_noLoose : ∀ P ∈ maj_args.take pInfo.np,
    noLooseIn 0 pInfo.ni P = true ∧
    noLooseIn 0 (rs.size + tot) (P.lowerBVars pInfo.ni 0) = true
  ek : FlatEntry
  ek_at : flat[k]? = some ek
  ek_addr : ek.addr = paddr
  ek_levels : ek.levels = maj_lvls
  Rty : KExpr
  Rty_ev : Eventually (fun f => recTypeAt (ReconView.ofStore t E₀) f flat off np k = some Rty)
  Rty_wrap : WrapConsEqObs (wrapAt t E₀) (WrapperObserved rootCalls t) Rty ty
  Rty_addrIn : AddrIn (Held R') (Core.keyOf t) Rty
  selfOff : Nat
  selfOff_eq : ctorsBefore (ReconView.ofStore t E₀) flat k = some selfOff
  selfOff_le : selfOff + pInfo.nctors ≤ tot
  bodies : List KExpr
  bodies_ev : Eventually (fun f =>
    ruleBodies (ReconView.ofStore t E₀) f flat fop (recAddrs rb rs)
      np rs.size tot ek.levels ((List.range rc.lvls.toNat).map .param)
      ek.aux ek.params (elimLevel off) pInfo.blk pInfo.idx selfOff
      (List.range pInfo.nctors) = some bodies)
  rules_ws : ∀ (j : Nat) (ru : Ixon.RecursorRule), rc.rules[j]? = some ru →
    ∃ rhs,
      loadedAt t (fun x => E₀.blobs.get? x) crb (blockSelf t rb rs) rc.lvls.toNat
        (mutsRoot rs k + 1 + ((j : Nat) : F)) ru.rhs = some rhs ∧
      rhs.hasFvar = false ∧
      rhs.looseBVarsBounded 0 = true ∧
      rhs.allLevelParamsDefined (List.range (bnl + off)) = true ∧
      letFree rhs = true
  rules_follow : ∀ (j : Nat) (ru : Ixon.RecursorRule), rc.rules[j]? = some ru →
    ∃ rhs cb_r,
      loadedAt t (fun x => E₀.blobs.get? x) crb (blockSelf t rb rs) rc.lvls.toNat
        (mutsRoot rs k + 1 + ((j : Nat) : F)) ru.rhs = some rhs ∧
      bodies[j]? = some cb_r ∧
      RuleFollows ty np rs.size tot (selfOff + j) ru.fields.toNat (elimLevel off) rhs cb_r
  rules_ctor_info : ∀ (j : Nat) (ru : Ixon.RecursorRule), rc.rules[j]? = some ru →
    ∃ cb' ms' ind' ct cty cnp,
      recordOf E₀ pInfo.blk = some cb' ∧
      cb'.info = .muts ms' ∧
      ms'[pInfo.idx]? = some (.indc ind') ∧
      ind'.ctors[j]? = some ct ∧
      ru.fields.toNat = ct.fields.toNat ∧
      ctorAt t E₀ pInfo.blk pInfo.idx j = some (cty, cnp)
  rules_ctor_load : ∀ (j : Nat) (ru : Ixon.RecursorRule), rc.rules[j]? = some ru →
    ∃ (h₁ h₂ : Heap F) (b_b : Bytes.Address) (bp ptr : SourceValue F)
      (cs₁ : List (Call F)) (cty : KExpr) (cnl cnp cnf : Nat)
      (xty xblk' xcidx xuns : SourceValue F),
      (∀ cl ∈ cs₁, cl ∈ rootCalls) ∧
      Bytes.RepAddressRef addrTy h₁ b_b bp ∧
      ixAddr b_b = pInfo.blk ∧
      pInfo.idx < 18446744069414584321 ∧ j < 18446744069414584321 ∧
      ObsFn W "Ingress::get_ci_cprj" [bp, .field (pInfo.idx : F), .field (j : F)] h₁ ptr h₂ cs₁ ∧
      ctorAt t E₀ pInfo.blk pInfo.idx j = some (cty, cnp) ∧
      loadValue h₂ ptr = .ok (.construct kciEnum "Ctor"
        [.field (cnl : F), xty, xblk', .field (pInfo.idx : F), xcidx, .field (cnp : F),
          .field (cnf : F), xuns]) ∧
      TmOExact (Core.keyOf t) h₂ cty xty
  sort_obs : ∃ (xrc xty r_ws r_sort : SourceValue F) (h_ws h_ws' h_s h_s' : Heap F)
      (cs_ws cs_s : List (Call F)),
    Heap.Extends h_ws h_s ∧
    (∀ cl ∈ cs_ws, cl ∈ rootCalls) ∧ (∀ cl ∈ cs_s, cl ∈ rootCalls) ∧
    TmCExact (Core.keyOf t) h_ws ty xty ∧
    (∀ a, Core.AddrIn h_ws xty a →
      ∃ i ∈ usedRefIdxs crb, crb.refs.toList[i]? = some (ixAddr a)) ∧
    ObsFn W "KernelCheck::validate_expr_well_scoped"
      [xty, .field 0, .field ((bnl + off : Nat) : F)] h_ws r_ws h_ws' cs_ws ∧
    RCRep t lim h_s xrc ∧
    ∃ typesPtr, TypesRep (Core.keyOf t) (fun _ => .sort .zero) h_s 0 typesPtr ∧
      ObsFn W "KernelInfer::k_ensure_sort" [xrc, xty, typesPtr] h_s r_sort h_s' cs_s
  header_lets_obs : ∃ (h_pre h_ci h_ws h_ws' h_rws h_hl h_hl' : Heap F) (a_r : Bytes.Address)
      (xr_a ptr xty xod r_ws r_rws r_hl : SourceValue F)
      (cs_ci cs_ws cs_rws cs_hl : List (Call F))
      (xnl xrnp xni xnmot xnmin xrules xkf xruns xrb xk : SourceValue F),
    Heap.Extends h_ci h_ws ∧
    Heap.Extends h_ci h_ws' ∧
    Heap.Extends h_ci h_hl ∧
    (∀ cl ∈ cs_ci, cl ∈ rootCalls) ∧
    (⟨"KernelCheck::validate_expr_well_scoped",
      [xty, .field 0, .field (rc.lvls.toNat : F)], h_ws⟩ : Call F) ∈ rootCalls ∧
    (∀ cl ∈ cs_rws, cl ∈ rootCalls) ∧
    (∀ cl ∈ cs_hl, cl ∈ rootCalls) ∧
    Bytes.RepAddressRef addrTy h_pre a_r xr_a ∧
    ixAddr a_r = IxVM.V05.memberAddr rb k (.recr rc) ∧
    ObsFn W "Ingress::get_ci" [xr_a] h_pre ptr h_ci cs_ci ∧
    loadValue h_ci ptr = .ok (.construct kciEnum "Rec"
      [xnl, xty, xrnp, xni, xnmot, xnmin, xrules, xkf, xruns, xrb, xk]) ∧
    ObsFn W "KernelCheck::validate_expr_well_scoped"
      [xty, .field 0, .field (rc.lvls.toNat : F)] h_ws r_ws h_ws' cs_ws ∧
    ObsFn W "KernelCheck::check_rec_rules_wellscoped"
      [xrules, xod, .field (rc.lvls.toNat : F)] h_ws' r_rws h_rws cs_rws ∧
    ObsFn W "KernelCheck::check_rec_header_lets"
      [xty, .field (rc.params.toNat : F), .field (rc.motives.toNat : F),
        .field (rc.minors.toNat : F), .field (rc.indices.toNat : F)] h_hl r_hl h_hl' cs_hl

/-- Full family-level observation record extracted from `KernelModeled::check_family` on block
`B` and recursor block `rb`. -/
structure ModeledRecsObsData (rootCalls : List (Call F)) (t : Ix.Kernel.RoleTable)
    (E₀ R : Ixon.Env) (B rb : _root_.Address) (cb crb : Ixon.Constant)
    (msB rs : Array Ixon.MutConst) (lim : Option Nat) : Type where
  R' : Ixon.Env
  R'_blobs : R'.blobs = R.blobs
  R'_rec_mono : ∀ y c, recordOf R y = some c → recordOf R' y = some c
  R'_rec_cases : ∀ y c, recordOf R' y = some c →
    recordOf R y = some c ∨ (y = rb ∧ c = crb) ∨
    ∃ i m, rs[i]? = some m ∧ y = IxVM.V05.memberAddr rb i m ∧ c = memberProjection rb i m
  R'_agree : ∀ y c c', recordOf R' y = some c → recordOf E₀ y = some c' → c = c'
  R'_held_mono : ∀ x, Held R x → Held R' x
  R'_held_rb : Held R' rb
  R'_held_mem : ∀ i m, rs[i]? = some m → Held R' (IxVM.V05.memberAddr rb i m)
  R'_usedClosed : UsedClosed R'
  R'_lvls : StoreLevelsOk t E₀ (Held R')
  R'_params : StoreIndParamsOk E₀ (Held R')
  np : Nat
  bnl : Nat
  off : Nat
  np_lt : np < 72057594037927936
  bnl_lt : bnl < 4294967296
  off_le : off ≤ 1
  msB_pos : 0 < msB.size
  msB_lt : msB.size < 2 ^ 39
  rs_gt_one : 1 < rs.size
  rs_lt : rs.size < 2 ^ 39
  msB_le_rs : msB.size ≤ rs.size
  block_ind_np : ∀ (idx : Nat) (ind : Ixon.Inductive),
    msB[idx]? = some (Ixon.MutConst.indc ind) → ind.params.toNat = np
  no_role : ∀ k rc, rs[k]? = some (.recr rc) →
    (∀ ro, t.addressOf? ro ≠ some (IxVM.V05.memberAddr rb k (.recr rc))) ∧
    Core.keyOf t (IxVM.V05.memberAddr rb k (.recr rc)) = .id (IxVM.V05.memberAddr rb k (.recr rc)) ∧
    Ix.Kernel.reservedBasisNames.contains (Core.keyOf t (IxVM.V05.memberAddr rb k (.recr rc))) = false ∧
    (Core.keyOf t (IxVM.V05.memberAddr rb k (.recr rc))).isProjFnShape = false ∧
    isBaseKey (Core.keyOf t (IxVM.V05.memberAddr rb k (.recr rc))) = true
  os : List FlatEntry
  flat : List FlatEntry
  fop : List Nat
  tot : Nat
  tot_lt : tot < 2 ^ 39
  os_len : os.length = msB.size
  flat_len : flat.length = rs.size
  os_eq : originals (FlatView.ofStore t E₀) off (indcAddrs B 0 msB.toList) = some os
  flat_eq : buildFlatAuxStep t E₀ rb crb rs B 0 rs.toList os = some flat
  flat_take_os : flat.take os.length = os
  flat_filter_os : flat.filter (fun e => !e.aux) = os
  flat_aux_iff : ∀ k e, flat[k]? = some e → (e.aux = false ↔ k < os.length)
  flat_orig_at : ∀ (i : Nat) (ind : Ixon.Inductive), msB[i]? = some (.indc ind) →
    ∃ e, flat[i]? = some e ∧ e.aux = false ∧ e.params = [] ∧
      e.addr = IxVM.V05.memberAddr B i (.indc ind) ∧
      e.levels = (List.range ind.lvls.toNat).map fun j => .param (off + j)
  flat_derived : ∃ n, derivedFlatAt (FlatView.ofStore t E₀) B off n = some flat
  flat_indData : ∀ e ∈ flat, Held R' e.addr ∧ (∃ info, indDataAt t E₀ e.addr = some (some info)) ∧
    (∀ p ∈ e.params, AddrIn (Held R') (Core.keyOf t) p)
  flat_params_ok : ∀ e ∈ flat, FlatEntryParamsOk (ReconView.ofStore t E₀) np e
  flat_peer_distinct : FlatPeerDistinct flat
  flat_record_aux : RecordFlatAux t E₀ rb crb rs flat
  fop_eq : flatOwnParams (ReconView.ofStore t E₀) flat = some fop
  tot_eq : flatTotalCtors (ReconView.ofStore t E₀) flat = some tot
  cbi_obs : ∃ (h_cbi h_cbi' : Heap F) (xrc_cbi xb_cbi x_ta_cbi : SourceValue F)
      (bB_cbi : Bytes.Address) (cs_cbi : List (Call F)),
    (∀ cl ∈ cs_cbi, cl ∈ rootCalls) ∧
    RCRep t lim h_cbi xrc_cbi ∧
    Bytes.RepAddressRef addrTy h_cbi bB_cbi xb_cbi ∧
    ixAddr bB_cbi = B ∧
    ObsFn W "KernelModeled::check_modeled_block_info" [xrc_cbi, xb_cbi] h_cbi
      (.tuple [x_ta_cbi, .field (np : F), .field (bnl : F), .field (off : F)]) h_cbi' cs_cbi
  recs : ∀ (k : Nat) (rc : Ixon.Recursor), rs[k]? = some (.recr rc) →
    Nonempty (ModeledRecEntryObs rootCalls t E₀ R' B rb cb crb msB rs np bnl off lim
      flat fop tot k rc)

private theorem noLetExpr_of_letFree : ∀ (e : KExpr), e.hasFvar = false → letFree e = true → noLetExpr e = true
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .fvar _ _, hfv, _ => nomatch hfv
  | .app f a, hfv, h => by
    simp only [Ix.Kernel.Expr.hasFvar, letFree, noLetExpr, Bool.or_eq_false_iff, Bool.and_eq_true] at hfv h ⊢
    exact ⟨noLetExpr_of_letFree f hfv.1 h.1, noLetExpr_of_letFree a hfv.2 h.2⟩
  | .lam t b _, hfv, h | .forallE t b _, hfv, h => by
    simp only [Ix.Kernel.Expr.hasFvar, letFree, noLetExpr, Bool.or_eq_false_iff, Bool.and_eq_true] at hfv h ⊢
    exact ⟨noLetExpr_of_letFree t hfv.1 h.1, noLetExpr_of_letFree b hfv.2 h.2⟩
  | .letE _ _ _ _, _, h => nomatch h
  | .proj _ _ e, hfv, h => noLetExpr_of_letFree e hfv h

private theorem blockRecurAddrsAux_eq_mapIdx (B : _root_.Address) :
    ∀ (k : Nat) (cur : List Ixon.MutConst),
      Ingress.blockRecurAddrsAux B k cur =
        cur.mapIdx (fun j m => projAddr (Specs.Callees.memberProjInfo B (k + j) m))
  | _, [] => rfl
  | k, m :: rest => by
    rw [Ingress.blockRecurAddrsAux, List.mapIdx_cons, Nat.add_zero,
      blockRecurAddrsAux_eq_mapIdx B (k + 1) rest]
    exact congrArg (List.cons _) (List.ext_getElem (by simp) fun i h1 h2 => by
      rw [List.getElem_mapIdx, List.getElem_mapIdx]
      exact congrArg (fun n => projAddr (Specs.Callees.memberProjInfo B n (rest[i]'(by simpa using h1)))) (by omega))

/-- **Main observation inversion theorem for `KernelModeled::check_family`**: extracts the full
flattened-family and per-recursor observation payload (`ModeledRecsObsData`) from a
`FamilyCallAtLim` observation. -/
theorem check_family_obs {calls cs_fam : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ R Ec : Ixon.Env} {bAddr B rb : _root_.Address}
    {cb crb : Ixon.Constant} {msB rs : Array Ixon.MutConst} {lim : Option Nat}
    (ht : t.check = .ok ()) (hwf : t.wf = true)
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hbd : Bounded calls)
    (hRagree : ∀ y c c', recordOf R y = some c → recordOf E₀ y = some c' → c = c')
    (hcl : UsedClosed R) (hlv : StoreLevelsOk t E₀ (Held R)) (hpar : StoreIndParamsOk E₀ (Held R))
    (hst : Typing.StepStore calls t E₀ Ec)
    (hcb : recordOf E₀ B = some cb) (hmuts : cb.info = .muts msB)
    (hRec : FamRecRecord E₀ rb crb rs)
    (hSB : Held R B)
    (hRefsHeld : ∀ y, Typing.UsedRef E₀ rb y → Held R y)
    (hFam : FamilyCallAtLim calls bAddr t B rb lim cs_fam) :
    Nonempty (ModeledRecsObsData calls t E₀ R B rb cb crb msB rs lim) := by
  obtain ⟨h, h', xrc, xb, xrb, r, hrc, ⟨bB, hbB, hB_addr⟩, ⟨bR, hbR, hrb_addr⟩,
    ev_fam, -, hsub_fam⟩ := hFam
  have sub : ∀ {cs' : List (Call F)}, (∀ cl ∈ cs', cl ∈ cs_fam) → ∀ cl ∈ cs', cl ∈ calls :=
    fun hs cl hcl => hsub_fam cl (hs cl hcl)
  match Obs.«KernelModeled::check_family».obs ev_fam with
  | .run (v_nbvrulqd := v_rc) (m_vcemfqfp := m_rc) (cs_dmmrylgp := cs_rc)
      (m_judpcwze := m_ord) (cs_qdpfxbys := cs_ord)
      (m_rqxrpcko := m_cbi) (cs_mwgmfyky := cs_cbi)
      (x_type_addrs := x_ta) (x_np := x_np) (x_bnl := x_bnl) (x_univ_offset := x_uo)
      (v839 := v_recs) (m840 := m_recs) (cs850 := cs_recs)
      (m_pjcdckev := m_nr) (cs_faqayeqo := cs_nr)
      (v861 := v_nrecs) (m862 := m_nrecs) (cs872 := cs_nrecs)
      (v_qwfkpklj := v_flat) (m_ialrkdmk := m_flat) (cs_pblrtsmj := cs_flat)
      (m1234 := m_cna) (cs1244 := cs_cna)
      (v_zamihxti := v_flen) (m_abyiehlh := m_flen) (cs_lgquqikc := cs_flen)
      (cs_egndoxcz := cs_crecs)
      (ev_wsivmatu := ev_rc) (ev_yqjbwijz := ev_ord) (ev_jslsehjn := ev_cbi)
      (ev852 := ev_frecs) (ev_ursqbimm := ev_nr) (ev874 := ev_rlen)
      (ev_cwwgzxtj := ev_bfb) (ev1246 := ev_cna) (ev_hxcntopo := ev_flen)
      (heq_sbrhvwwx := heq_len) (ev_fstnpxip := ev_crecs) (hc1474 := hc) .. =>
    -- 1. RoleCtx without axioms & `check_modeled_block_info`
    have hrc_noax : RCRep t lim m_rc v_rc := (role_ctx_without_axioms_lim_mro hrc ev_rc).2.2.2.2
    have ext_h_ord : Heap.Extends h m_ord := ev_rc.heap_extends.trans ev_ord.heap_extends
    have hsub_cbi : ∀ cl ∈ cs_cbi, cl ∈ calls := sub fun cl hcl => mem_of_eq hc (by mro_call_mem)
    obtain ⟨cb', msB', ind₀, as_t, np, bnl, off, hcb'E, hmsB', hms0', hall_indc', hmembers_B',
        has_t_len, has_t_mem, hrep_ta, hnp_eq, hnp_lt, hxnp, hbnl_eq, hbnl_lt, hxbnl,
        hoff_le, hxuo⟩ :=
      check_modeled_block_info_obs hwf hS hH hbd hsub_cbi (hrc.mono ext_h_ord)
        (Bytes.repAddressRef_heapMono₂ addrTy ext_h_ord hbB) ev_cbi
    rw [hB_addr] at hcb'E has_t_mem hmembers_B'
    have hcb_eq : cb' = cb := Option.some.inj (hcb'E.symm.trans hcb); subst cb'
    rw [hmuts] at hmsB'; injection hmsB' with hmsB_eq; subst msB'
    subst hxnp hxbnl hxuo
    have hBlock : FamBlockBase E₀ B cb msB := ⟨hcb, hmuts, hall_indc', hmembers_B'⟩
    have hblock_ind_np : ∀ (idx : Nat) (ind : Ixon.Inductive),
        msB[idx]? = some (Ixon.MutConst.indc ind) → ind.params.toNat = np := by
      intro idx ind hind
      have hpe := hpar.blockParams B cb msB idx 0 ind ind₀ hSB hBlock.record hBlock.muts hind hms0'
      rw [hpe, hnp_eq]
    -- 2. `family_recs` + `assert_no_role` + `Lists::length`
    have ext_h_cbi := ext_h_ord.trans ev_cbi.heap_extends
    have hsub_frecs : ∀ cl ∈ cs_recs, cl ∈ calls := sub fun cl hcl => mem_of_eq hc (by mro_call_mem)
    obtain ⟨as_r, hrep_recs, hfrecs_res⟩ :=
      family_recs_spec hS hH hbd hsub_frecs (Bytes.repAddressRef_heapMono₂ addrTy ext_h_cbi hbR) ev_frecs
    rcases hfrecs_res with ⟨-, hnot_muts⟩ | ⟨cr', rs', hcr'E, hrs', hall_recr', has_r_len, has_r_mem⟩
    · exact (hnot_muts crb rs (hrb_addr ▸ hRec.record) hRec.muts).elim
    rw [hrb_addr] at hcr'E has_r_mem
    have hcr_eq : cr' = crb := Option.some.inj (hcr'E.symm.trans hRec.record); subst cr'
    rw [hRec.muts] at hrs'; injection hrs' with hrs_eq; subst rs'
    have ext_h_recs := ext_h_cbi.trans ev_frecs.heap_extends
    obtain ⟨hm_nr, hno_role_list⟩ := assert_no_role_spec hwf (hrc.mono ext_h_recs) hrep_recs ev_nr
    subst m_nr
    have hno_role : ∀ k rc, rs[k]? = some (.recr rc) →
        (∀ ro, t.addressOf? ro ≠ some (IxVM.V05.memberAddr rb k (.recr rc))) ∧
        Core.keyOf t (IxVM.V05.memberAddr rb k (.recr rc)) = .id (IxVM.V05.memberAddr rb k (.recr rc)) ∧
        Ix.Kernel.reservedBasisNames.contains (Core.keyOf t (IxVM.V05.memberAddr rb k (.recr rc))) = false ∧
        (Core.keyOf t (IxVM.V05.memberAddr rb k (.recr rc))).isProjFnShape = false ∧
        isBaseKey (Core.keyOf t (IxVM.V05.memberAddr rb k (.recr rc))) = true := by
      intro k rc hrc_k
      have hk_lt : k < as_r.length := by rw [has_r_len]; exact (Array.getElem?_eq_some_iff.mp hrc_k).1
      obtain ⟨a_k, ha_k_get⟩ : ∃ a_k, as_r[k]? = some a_k := ⟨as_r[k], List.getElem?_eq_getElem hk_lt⟩
      obtain ⟨rc', hrc', ha_k_addr⟩ := has_r_mem k a_k ha_k_get
      have hrc_eq := Ixon.MutConst.recr.inj (Option.some.inj (hrc'.symm.trans hrc_k)); subst rc'
      simpa [ha_k_addr] using hno_role_list a_k (List.mem_of_getElem? ha_k_get)
    have hrs_lt : rs.size < 2 ^ 39 := by
      rw [← has_r_len]
      exact RomBound.bounded_length_lt hbd
        (c := ⟨Obs.Names.«Lists::length<&[Field; 32]>», [v_recs], m_recs⟩)
        (sub (fun cl hcl => mem_of_eq hc (by mro_call_mem)) _ List.mem_cons_self)
        List.mem_cons_self hrep_recs
    have ev_rlen' : ObsFn W (Instance.mk "Lists::length" [.ptr (.array .field 32)]).symbol
        [v_recs] m_recs v_nrecs m_nrecs cs_nrecs := by
      rw [Obs.Names.«Lists::length<&[Field; 32]>».symbol]; exact ev_rlen
    have hrep_recs' : RepList (Instance.mk "Lists::Node" [.ptr (.array .field 32)]).symbol
        (Bytes.RepAddressRef addrTy) m_recs as_r v_recs := by
      rw [Obs.Names.«Lists::Node<&[Field; 32]>».symbol]; exact hrep_recs
    obtain ⟨hv_nrecs, hm_nrecs⟩ := Lib.Lists.length_spec ev_rlen' hrep_recs'
    subst m_nrecs
    rw [has_r_len] at hv_nrecs
    -- 3. Pass 1A (`check_recs_raw_lvls`) + `addRecBlockStore` → `R'` + `ModeledAnswers`
    have ext_recs_flen : Heap.Extends m_recs m_flen :=
      ev_bfb.heap_extends.trans (ev_cna.heap_extends.trans ev_flen.heap_extends)
    have hsub_crecs : ∀ cl ∈ cs_crecs, cl ∈ calls := sub fun cl hcl => mem_of_eq hc (by mro_call_mem)
    have hRecLvls := check_recs_raw_lvls (t := t) hS hH hbd hRec hrs_lt as_r 0 (by omega)
      (fun i a hi => by simpa using has_r_mem i a hi)
      (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ext_recs_flen hrep_recs)
      hsub_crecs (by simpa [hv_nrecs] using ev_crecs)
    obtain ⟨R', hR'_blobs, hR'_mono, hR'_cases, hHeld_mono, hHeld_rb, hHeld_mem,
        hR'agree, hcl', hlv', hpar'⟩ :=
      addRecBlockStore hRagree hcl hlv hpar hRec hRefsHeld
        (fun k r hr => hRecLvls k r (Nat.zero_le k) hr)
    have hM : ModeledAnswers calls (Held R') (ReconView.ofStore t E₀) :=
      modeledAnswers_mono (fun _ _ => trivial) (modeledAnswers_stepStore hS hH hst)
    -- 4. Pass 1 (`check_recs_pass1`)
    have ext_rc_flen : Heap.Extends m_rc m_flen :=
      ev_ord.heap_extends.trans (ev_cbi.heap_extends.trans (ev_frecs.heap_extends.trans ext_recs_flen))
    have ext_cbi_flen : Heap.Extends m_cbi m_flen := ev_frecs.heap_extends.trans ext_recs_flen
    have hpass1_raw := check_recs_pass1 ht hwf hS hH hbd hR'agree hcl' hlv'
      hHeld_rb hRec.record hRec.muts hnp_lt hbnl_lt hoff_le hrs_lt has_r_len has_r_mem
      as_r 0 (by omega) (fun i a hi => by simpa using has_r_mem i a hi) hsub_crecs
      (hrc_noax.mono ext_rc_flen)
      (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ext_cbi_flen hrep_ta)
      (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ext_recs_flen hrep_recs)
      (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ext_recs_flen hrep_recs)
      (by simpa [hv_nrecs] using ev_crecs)
    have hpass1 : ∀ (k : Nat) (rc : Ixon.Recursor), rs[k]? = some (.recr rc) →
        Nonempty (Pass1RecData calls t E₀ R' rb crb rs as_t np bnl off lim k rc) := by
      intro k rc hrc_k
      have hk_lt : k < as_r.length := by rw [has_r_len]; exact (Array.getElem?_eq_some_iff.mp hrc_k).1
      simpa using hpass1_raw k rc hk_lt (by simpa using hrc_k)
    -- 5. Unpack `ev_bfb` (`build_flat_block`) and rule out `rs.size = 0`, then pin `prim = B`
    have hsub_bfb : ∀ cl ∈ cs_flat, cl ∈ calls := sub fun cl hcl => mem_of_eq hc (by mro_call_mem)
    obtain ⟨prim_f, cprim_f, msp_f, os, flat, hfrp_f, -, hcprim_f, hmsp_f, hos_f, hflat_f,
        hfilt_f, hos_props_f, hrep_flat, hflatS⟩ :=
      build_flat_block_spec ht hwf hS hH hbd hR'agree hcl' hlv' hoff_le hsub_bfb
        (hrb_addr ▸ hHeld_rb) (hrb_addr ▸ hRec.record) hRec.muts
        (hB_addr ▸ hHeld_mono B hSB) (hB_addr ▸ hBlock.record) hBlock.muts
        (Bytes.repAddressRef_heapMono₂ addrTy ext_h_recs hbR)
        (Bytes.repAddressRef_heapMono₂ addrTy ext_h_recs hbB) ev_bfb
    rw [hrb_addr] at hfrp_f hflat_f; rw [hB_addr] at hfrp_f
    have hrep_flat_cna := flatList_mono ev_cna.heap_extends hrep_flat
    have hflat_lt : flat.length < 2 ^ 39 :=
      RomBound.bounded_length_lt hbd
        (c := ⟨Obs.Names.«Lists::length<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»,
          [v_flat], m_cna⟩)
        (sub (fun cl hcl => mem_of_eq hc (by mro_call_mem)) _ List.mem_cons_self)
        List.mem_cons_self hrep_flat_cna
    obtain ⟨hv_flen, hm_flen⟩ := flat_length_spec ev_flen hrep_flat_cna
    have hflat_len : flat.length = rs.size :=
      natCast_inj_mod (by omega) (by omega) (Value.field.inj (hv_flen.symm.trans (heq_len.symm.trans hv_nrecs)))
    have hrs_pos : 0 < rs.size := by
      by_contra h0
      have hz : rs.size = 0 := by omega
      have hnil : rs.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hz)
      rw [hnil] at hfrp_f
      simp only [firstRecrParentBlock, Option.some.injEq] at hfrp_f
      subst prim_f
      have hc_eq := Option.some.inj (hcprim_f.symm.trans hBlock.record); subst cprim_f
      rw [hBlock.muts] at hmsp_f; injection hmsp_f with hms_eq; subst msp_f
      have hos_pos : 0 < os.length := by
        rw [originals_length hos_f]
        exact indcAddrs_nonempty_of_indc B msB.toList 0 0 ind₀ (by simpa [Array.getElem?_toList] using hms0')
      obtain ⟨suf, hflat_app, -⟩ := buildFlatAuxStep_prefix rs.toList 0 os flat hflat_f
      have : os.length ≤ flat.length := by rw [hflat_app, List.length_append]; omega
      omega
    have hr0_get : rs[0]? = some (rs[0]'hrs_pos) := Array.getElem?_eq_getElem hrs_pos
    obtain ⟨r₀, hr0_eq⟩ := hRec.recrs (rs[0]'hrs_pos) (Array.mem_toList_iff.mpr (Array.getElem_mem hrs_pos))
    rw [hr0_eq] at hr0_get
    obtain ⟨d0⟩ := hpass1 0 r₀ hr0_get
    have hmsB_pos : 0 < msB.size := (Array.getElem?_eq_some_iff.mp hms0').1
    have hmsB_le_rs : msB.size ≤ rs.size := by rw [← has_t_len]; exact d0.ta_le_mot
    have hmsB_lt : msB.size < 2 ^ 39 := by omega
    have hat0_lt : 0 < as_t.length := by rw [has_t_len]; exact hmsB_pos
    obtain ⟨a_t0, hat0⟩ : ∃ a_t0, as_t[0]? = some a_t0 := ⟨as_t[0], List.getElem?_eq_getElem hat0_lt⟩
    obtain ⟨ind0', hind0', hat0_addr⟩ := has_t_mem 0 a_t0 hat0
    have hind0_eq : ind0' = ind₀ := Ixon.MutConst.indc.inj (Option.some.inj (hind0'.symm.trans hms0'))
    subst ind0'
    obtain ⟨-, hfrp_B0, hfrp_B, hflat_indData_all⟩ :=
      prim_eq_B_of_step0 ht hwf hS hH hbd hR'agree hcl' hlv' hBlock hHeld_rb hRec.record hRec.muts
        hms0' hat0 hat0_addr hnp_lt hoff_le hrs_lt hr0_get d0
    have hprim_eq : prim_f = B := Option.some.inj (hfrp_f.symm.trans hfrp_B0); subst prim_f
    have hcprim_eq : cprim_f = cb := Option.some.inj (hcprim_f.symm.trans hBlock.record); subst cprim_f
    rw [hBlock.muts] at hmsp_f; injection hmsp_f with hmsp_eq; subst msp_f
    -- 6. `check_nested_aux_spec`, `FlatEntryParamsOk`, `FlatPeerDistinct`
    have hmemAt : membersAt E₀ B = some (indcAddrs B 0 msB.toList) := by
      rw [membersAt_eq_blockRecurAddrs hBlock.record hBlock.muts hall_indc']
      exact congrArg some ((blockRecurAddrsAux_eq_mapIdx B 0 msB.toList).trans
        (blockRecurAddrs_eq_indcAddrs_of_all_indc B 0 msB.toList hall_indc'))
    have hsub_cna : ∀ cl ∈ cs_cna, cl ∈ calls := sub fun cl hcl => mem_of_eq hc (by mro_call_mem)
    have hderived : ∃ n, derivedFlatAt (FlatView.ofStore t E₀) B off n = some flat := by
      have hres := check_nested_aux_spec ht hwf hS hH hbd hR'agree hcl' hlv' hsub_cna
        (hB_addr ▸ hmemAt) (hB_addr ▸ hos_f) hfilt_f
        (Bytes.repAddressRef_heapMono₂ addrTy (ext_h_recs.trans ev_bfb.heap_extends) hbB)
        hrep_flat hflatS ev_cna
      rwa [hB_addr] at hres
    have hflat_indData : ∀ e ∈ flat, ∃ d, indDataAt t E₀ e.addr = some (some d) :=
      hflat_indData_all os flat hos_f hflat_f
    have hflat_params_ok : ∀ e ∈ flat, FlatEntryParamsOk (ReconView.ofStore t E₀) np e := by
      refine flatEntryParamsOk_of_buildFlatAuxStep hpar' hBlock (hHeld_mono B hSB)
        hblock_ind_np hos_props_f hflat_f (fun j r ty d info hj hty hd hka_ex => ?_)
        (fun e he => (hflatS e he).1) hR'agree hcl'
      obtain ⟨dj⟩ := hpass1 j r hj
      have hty_eq := Option.some.inj (hty.symm.trans dj.ty_loaded); subst hty_eq
      have hd_j : binderDomAfter (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat)
          dj.ty = some dj.maj_dom := by
        rw [dj.params_eq, dj.motives_eq, dj.indices_eq]
        exact binderDomAfter_of_stripPis dj.maj_strip
      have hd_eq := Option.some.inj (hd.symm.trans hd_j); subst hd_eq
      obtain ⟨k_d, us_d, paddr_d, hfn_d, hka_d, hinfo_d⟩ := hka_ex
      have hfc := hfn_d.symm.trans dj.maj_fn
      injection hfc with hk_eq _; subst hk_eq
      have hpa_eq : paddr_d = dj.paddr := Option.some.inj (hka_d.symm.trans (keyAddr_keyOf hwf dj.paddr))
      subst paddr_d
      have hinf_eq := Option.some.inj (Option.some.inj (hinfo_d.symm.trans (indInfoAt_of_indDataAt_mro dj.pInfo_at)))
      rw [hinf_eq, dj.maj_args_eq, dj.maj_args_len]
      dsimp only
      omega
    have hPD : FlatPeerDistinct flat :=
      flatPeerDistinct_of_buildFlatAuxStep hR'agree hcl' (hHeld_mono B hSB) hBlock.record hBlock.muts
        (by omega) (fun idx ind hget => hBlock.members idx (.indc ind) hget)
        hos_f (fun e he => ⟨(hos_props_f e he).1, (hos_props_f e he).2.2.2⟩) hflat_f
    -- 7. Structural properties of `os` and `flat`
    have hos_len : os.length = msB.size := by
      rw [originals_length hos_f, indcAddrs_len_of_all_indc B msB.toList 0 hBlock.indcs,
        Array.length_toList]
    obtain ⟨suf, hflat_app, hsuf⟩ := buildFlatAuxStep_prefix rs.toList 0 os flat hflat_f
    have hflat_take_os : flat.take os.length = os := by
      rw [hflat_app, List.take_left]
    have hflat_aux_iff : ∀ k e, flat[k]? = some e → (e.aux = false ↔ k < os.length) := by
      intro k e hget
      constructor
      · intro hfalse
        by_contra hge
        have hge' : os.length ≤ k := by omega
        rw [hflat_app, List.getElem?_append_right hge'] at hget
        have ht := hsuf e (List.mem_of_getElem? hget)
        rw [ht] at hfalse; cases hfalse
      · intro hlt
        rw [hflat_app, List.getElem?_append_left hlt] at hget
        exact (hos_props_f e (List.mem_of_getElem? hget)).1
    have hflat_orig_at : ∀ i ind, msB[i]? = some (.indc ind) →
        ∃ e, flat[i]? = some e ∧ e.aux = false ∧ e.params = [] ∧
          e.addr = IxVM.V05.memberAddr B i (.indc ind) ∧
          e.levels = (List.range ind.lvls.toNat).map fun j => .param (off + j) := by
      intro i ind hind
      have hi_lt : i < os.length := by rw [hos_len]; exact (Array.getElem?_eq_some_iff.mp hind).1
      have hia := indcAddrs_getElem?_of_all_indc B msB.toList 0 i ind hBlock.indcs
        (by rwa [Array.getElem?_toList])
      simp only [Nat.zero_add] at hia
      obtain ⟨info_i, hci_i, hos_i⟩ := originals_getElem? hos_f hia
      have hinfo_nl : info_i.nl = ind.lvls.toNat := by
        obtain ⟨ca, pr, cb_i, ms_i, ind_i, hca, hci, hcb_i, hms_i, hget_i, hinf_i⟩ := indInfoAt_inv hci_i
        have hca_eq := Option.some.inj (hca.symm.trans (hBlock.members i (.indc ind) hind))
        subst hca_eq
        simp only [memberProjection] at hci; injection hci with hpr_eq; subst hpr_eq
        have hcb_eq := Option.some.inj (hcb_i.symm.trans hBlock.record); subst hcb_eq
        rw [hBlock.muts] at hms_i; injection hms_i with hms_eq; subst hms_eq
        have hi64 : i.toUInt64.toNat = i := by
          change (UInt64.ofNat i).toNat = i
          rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
        rw [hi64] at hget_i
        have hind_eq := Ixon.MutConst.indc.inj (Option.some.inj (hget_i.symm.trans hind))
        subst hind_eq
        have := congrArg IndInfo.nl hinf_i; simpa using this
      refine ⟨⟨IxVM.V05.memberAddr B i (.indc ind), false, [], (List.range info_i.nl).map fun j => .param (off + j)⟩,
        ?_, rfl, rfl, rfl, by rw [hinfo_nl]⟩
      rw [hflat_app, List.getElem?_append_left hi_lt]; exact hos_i
    -- 8. Pass 2A + `RecordFlatAux` + Pass 2B
    have hflat_all : ∀ e ∈ flat, Held R' e.addr ∧ (∃ info, indDataAt t E₀ e.addr = some (some info)) ∧
        (∀ p ∈ e.params, AddrIn (Held R') (Core.keyOf t) p) ∧
        FlatEntryParamsOk (ReconView.ofStore t E₀) np e :=
      fun e he => ⟨(hflatS e he).1, hflat_indData e he, (hflatS e he).2, hflat_params_ok e he⟩
    have he0_flat : ∃ e0, flat[0]? = some e0 ∧ ∃ ind0, indDataAt t E₀ e0.addr = some (some ind0) := by
      obtain ⟨e0, he0, -, -, -, -⟩ := hflat_orig_at 0 ind₀ hms0'
      exact ⟨e0, he0, hflat_indData e0 (List.mem_of_getElem? he0)⟩
    have hpass2a : ∀ (k : Nat) (rc : Ixon.Recursor)
        (dk : Pass1RecData calls t E₀ R' rb crb rs as_t np bnl off lim k rc),
        rs[k]? = some (.recr rc) →
        Nonempty (Pass2ARecData calls t E₀ R' B rb cb crb msB rs as_t np bnl off lim flat k rc dk) :=
      fun k rc dk hrc_k =>
        check_recs_pass2a ht hwf hS hH hbd hR'agree hcl' hlv' hM hBlock hRec hHeld_rb
          (hHeld_mono B hSB) hnp_lt hoff_le hrs_lt hfrp_B hos_f hflat_f hflat_len hflat_all
          he0_flat hrc_k dk
    have hRF : RecordFlatAux t E₀ rb crb rs flat :=
      recordFlatAux_of_pass2a hwf hBlock hRec hos_props_f hflat_f hflat_len hpass1 hpass2a
    obtain ⟨p2_0⟩ := hpass2a 0 r₀ d0 hr0_get
    obtain ⟨p2b_0⟩ := check_recs_pass2b ht hwf hS hH hbd hR'agree hcl' hlv' hM hBlock hRec hHeld_rb
      hnp_lt hoff_le hrs_lt hfrp_B hos_f hflat_f hflat_len hflat_all hRF hPD hr0_get d0 p2_0
    exact ⟨{
      R' := R'
      R'_blobs := hR'_blobs
      R'_rec_mono := hR'_mono
      R'_rec_cases := hR'_cases
      R'_agree := hR'agree
      R'_held_mono := hHeld_mono
      R'_held_rb := hHeld_rb
      R'_held_mem := hHeld_mem
      R'_usedClosed := hcl'
      R'_lvls := hlv'
      R'_params := hpar'
      np := np
      bnl := bnl
      off := off
      np_lt := hnp_lt
      bnl_lt := hbnl_lt
      off_le := hoff_le
      msB_pos := hmsB_pos
      msB_lt := hmsB_lt
      rs_gt_one := d0.motives_gt_one
      rs_lt := hrs_lt
      msB_le_rs := hmsB_le_rs
      block_ind_np := hblock_ind_np
      no_role := hno_role
      os := os
      flat := flat
      fop := p2b_0.fop
      tot := p2_0.tot
      tot_lt := p2_0.tot_lt
      os_len := hos_len
      flat_len := hflat_len
      os_eq := hos_f
      flat_eq := hflat_f
      flat_take_os := hflat_take_os
      flat_filter_os := hfilt_f
      flat_aux_iff := hflat_aux_iff
      flat_orig_at := hflat_orig_at
      flat_derived := hderived
      flat_indData := fun e he => ⟨(hflatS e he).1, hflat_indData e he, (hflatS e he).2⟩
      flat_params_ok := hflat_params_ok
      flat_peer_distinct := hPD
      flat_record_aux := hRF
      fop_eq := p2b_0.fop_eq
      tot_eq := p2_0.tot_eq
      cbi_obs := by
        obtain ⟨hrc_v, hrc_m, -, -, hrc_rep⟩ := role_ctx_without_axioms_lim_mro hrc ev_rc
        exact ⟨m_ord, m_cbi, xrc, xb, x_ta, bB, cs_cbi, hsub_cbi,
          hrc_v ▸ (hrc_rep.mono ev_ord.heap_extends),
          Bytes.repAddressRef_heapMono₂ addrTy ext_h_ord hbB, hB_addr, ev_cbi⟩
      recs := fun k rc hrc_k => by
        obtain ⟨dk⟩ := hpass1 k rc hrc_k
        obtain ⟨p2k⟩ := hpass2a k rc dk hrc_k
        obtain ⟨p2bk⟩ := check_recs_pass2b ht hwf hS hH hbd hR'agree hcl' hlv' hM hBlock hRec
          hHeld_rb hnp_lt hoff_le hrs_lt hfrp_B hos_f hflat_f hflat_len hflat_all hRF hPD hrc_k dk p2k
        have htot_eq : p2k.tot = p2_0.tot := Option.some.inj (p2k.tot_eq.symm.trans p2_0.tot_eq)
        have hfop_eq : p2bk.fop = p2b_0.fop := Option.some.inj (p2bk.fop_eq.symm.trans p2b_0.fop_eq)
        exact ⟨{
          k_false := dk.k_false
          unsafe_false := dk.unsafe_false
          params_eq := dk.params_eq
          motives_eq := dk.motives_eq
          minors_eq := htot_eq ▸ p2k.minors_eq_tot
          lvls_eq := dk.lvls_eq
          lvls_lt := dk.lvls_lt
          ty := dk.ty
          ty_loaded := dk.ty_loaded
          ty_hasFvar := dk.ty_hasFvar
          ty_loose := dk.ty_loose
          ty_lvls := dk.ty_lvls
          ty_letFree := dk.ty_letFree
          ty_no_self_fam := dk.ty_no_self_fam
          paddr := dk.paddr
          pInfo := dk.pInfo
          pInfo_at := dk.pInfo_at
          paddr_held := dk.paddr_held
          pblk_held := dk.pblk_held
          paddr_load_obs := dk.paddr_load_obs
          indices_eq := dk.indices_eq
          rules_len := dk.rules_len
          maj_bs := dk.maj_bs
          maj_dom := dk.maj_dom
          maj_body := dk.maj_body
          maj_bm := dk.maj_bm
          maj_lvls := dk.maj_lvls
          maj_args := dk.maj_args
          maj_strip := (htot_eq ▸ p2k.minors_eq_tot) ▸ dk.maj_strip
          maj_fn := dk.maj_fn
          maj_args_eq := dk.maj_args_eq
          maj_args_len := dk.maj_args_len
          maj_args_drop := dk.maj_args_drop
          maj_pins_noLoose := (htot_eq ▸ p2k.minors_eq_tot) ▸ dk.maj_pins_noLoose
          ek := p2k.ek
          ek_at := p2k.ek_at
          ek_addr := p2k.ek_addr
          ek_levels := p2k.ek_levels
          Rty := p2k.Rty
          Rty_ev := p2k.Rty_ev
          Rty_wrap := p2k.Rty_wrap
          Rty_addrIn := p2k.Rty_addrIn
          selfOff := p2bk.selfOff
          selfOff_eq := p2bk.selfOff_eq
          selfOff_le := htot_eq ▸ p2bk.selfOff_le
          bodies := p2bk.bodies
          bodies_ev := hfop_eq ▸ htot_eq ▸ p2bk.bodies_ev
          rules_ws := dk.rules_ws
          rules_follow := htot_eq ▸ p2bk.rules_follow
          rules_ctor_info := p2bk.rules_ctor_info
          rules_ctor_load := p2bk.rules_ctor_load
          sort_obs := dk.sort_obs
          header_lets_obs := dk.header_lets_obs
        }⟩
    }⟩

private theorem wrapRel_forallE_back {find? : KKey → Option (ConstantInfo .anon)}
    {g d' b' : KExpr} {m' : BinderMeta}
    (h : WrapRel find? g (.forallE d' b' m')) :
    ∃ d b m, g = .forallE d b m ∧ m.pw = m'.pw ∧ WrapDom find? d d' ∧ WrapRel find? b b' := by
  cases h with
  | forallE hp hd hb => exact ⟨_, _, _, rfl, hp, hd, hb⟩

private theorem wrapRel_peelForalls_back {find? : KKey → Option (ConstantInfo .anon)} :
    ∀ (n : Nat) {g d r' : KExpr}, WrapRel find? g d → peelForalls n d = some r' →
      ∃ r, peelForalls n g = some r ∧ WrapRel find? r r'
  | 0, _, _, _, hwr, hp => by cases hp; exact ⟨_, rfl, hwr⟩
  | n + 1, _, .forallE _ _ _, _, hwr, hp => by
    obtain ⟨_, _, _, rfl, -, -, hb⟩ := wrapRel_forallE_back hwr
    exact wrapRel_peelForalls_back n hb hp
  | _ + 1, _, .bvar _, _, _, hp | _ + 1, _, .fvar _ _, _, _, hp | _ + 1, _, .sort _, _, _, hp
  | _ + 1, _, .const _ _, _, _, hp | _ + 1, _, .app _ _, _, _, hp | _ + 1, _, .lam _ _ _, _, _, hp
  | _ + 1, _, .letE _ _ _ _, _, _, hp | _ + 1, _, .lit _, _, _, hp | _ + 1, _, .proj _ _ _, _, _, hp =>
    nomatch hp

private theorem peelForalls_add_eq : ∀ (a b : Nat) {e r : KExpr},
    peelForalls (a + b) e = some r → ∃ mid, peelForalls a e = some mid ∧ peelForalls b mid = some r
  | 0, _, e, _, h => ⟨e, rfl, by simpa using h⟩
  | a + 1, b, .forallE _ body _, _, h => by
    rw [Nat.succ_add] at h
    exact peelForalls_add_eq a b h
  | _ + 1, _, .bvar _, _, h | _ + 1, _, .fvar _ _, _, h | _ + 1, _, .sort _, _, h
  | _ + 1, _, .const _ _, _, h | _ + 1, _, .app _ _, _, h | _ + 1, _, .lam _ _ _, _, h
  | _ + 1, _, .letE _ _ _ _, _, h | _ + 1, _, .lit _, _, h | _ + 1, _, .proj _ _ _, _, h => by
    rw [Nat.succ_add] at h; exact nomatch h

private theorem stripPis_to_peelForalls : ∀ (n : Nat) {e r : KExpr} {bs : List (KExpr × BinderMeta)},
    e.stripPis n = some (bs, r) → peelForalls n e = some r
  | 0, _, _, _, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.2]; rfl
  | n + 1, .forallE _ b _, r, _, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', r'⟩, hs, hpair⟩ := h
    injection hpair with _ hr
    subst hr
    exact stripPis_to_peelForalls n hs
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _ _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h => nomatch h

private theorem lamsAlong_peelForalls_isSome {elim : KLevel} {n : Nat} {l p r : KExpr}
    (h : LamsAlong elim n l p r) : ∃ p', peelForalls n p = some p' := by
  induction h with
  | zero => exact ⟨_, rfl⟩
  | succ _ _ _ ih => exact ih

private theorem wrapForalls_not_const (l : KLevel) :
    ∀ (ds : List KExpr) (body : KExpr),
      (∀ w us, body.getAppFn ≠ .const w us) →
      ∀ w us, (wrapForalls body ds l).getAppFn ≠ .const w us
  | [], _, h, w, us => h w us
  | _ :: _, _, _, _, _ => fun h => nomatch h

private theorem minorAt_not_const {V : ReconView} {f : Nat} {es : List FlatEntry} {fop : List Nat}
    {ck : KKey} {cty : KExpr} {nOwn : Nat} {aux : Bool} {sp : List KExpr} {us : List KLevel}
    {nrp nMot prevMinors motiveBase selfMemIdx : Nat} {elim : KLevel} {m : KExpr}
    (h : minorAt V f es fop ck cty nOwn aux sp us nrp nMot prevMinors motiveBase selfMemIdx elim =
      some m) :
    ∀ w us', m.getAppFn ≠ .const w us' := by
  unfold minorAt at h
  dsimp only at h
  cases hp : peelCtorParams V f nrp 0 aux sp nOwn 0 (exprInstLevels us cty) with
  | none => rw [hp] at h; cases h
  | some after =>
    rw [hp] at h; dsimp only at h
    cases hf : fieldsClassify V f es 0 0 after with
    | none => rw [hf] at h; cases h
    | some fc =>
      rw [hf] at h; dsimp only at h
      cases hi : ihDoms fc.2.2.1 (liftIndices fc.2.2.2.2 (nMot + prevMinors)) fop motiveBase
          fc.1.length (nrp + nMot + prevMinors) elim 0 fc.2.1 with
      | none => rw [hi] at h; cases h
      | some ih =>
        rw [hi] at h; simp only [Option.some.injEq] at h; subst h
        apply wrapForalls_not_const
        apply wrapForalls_not_const
        intro w us' hfn
        simp only [Expr.getAppFn, getAppFn_appSpine] at hfn
        exact nomatch hfn

private theorem minorDoms_not_const {V : ReconView} {f : Nat} {es : List FlatEntry} {fop : List Nat}
    {aux : Bool} {sp : List KExpr} {us : List KLevel}
    {nrp nMot motiveBase selfMemIdx : Nat} {blk : _root_.Address} {idx : Nat} {elim : KLevel} :
    ∀ (cs : List Nat) (prev : Nat) {ms : List KExpr},
      minorDoms V f es fop aux sp us nrp nMot motiveBase selfMemIdx blk idx elim prev cs = some ms →
      ∀ m ∈ ms, ∀ w us', m.getAppFn ≠ .const w us'
  | [], _, ms, h => by simp only [minorDoms, Option.some.injEq] at h; subst h; intro _ hm; cases hm
  | c :: cs, prev, ms, h => by
    simp only [minorDoms] at h
    cases hc : V.ctor blk idx c with
    | none => rw [hc] at h; cases h
    | some p =>
      rw [hc] at h; dsimp only at h
      cases hm : minorAt V f es fop (V.key (V.ctorAddr blk idx c)) p.1 p.2 aux sp us nrp nMot prev
          motiveBase selfMemIdx elim with
      | none => rw [hm] at h; cases h
      | some m0 =>
        rw [hm] at h; simp only [Option.map_eq_some_iff] at h
        obtain ⟨ms', hrest, rfl⟩ := h
        intro m hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact minorAt_not_const hm
        · exact minorDoms_not_const cs (prev + 1) hrest m hmem'

private theorem allMinors_not_const {V : ReconView} {f : Nat} {fullEs : List FlatEntry}
    {fop : List Nat} {nrp nMot motiveBase : Nat} {elim : KLevel} :
    ∀ (es : List FlatEntry) (prev pos : Nat) {ms : List KExpr},
      allMinors V f fullEs fop nrp nMot motiveBase elim es prev pos = some ms →
      ∀ m ∈ ms, ∀ w us', m.getAppFn ≠ .const w us'
  | [], _, _, ms, h => by simp only [allMinors, Option.some.injEq] at h; subst h; intro _ hm; cases hm
  | e :: rest, prev, pos, ms, h => by
    simp only [allMinors] at h
    cases hi : V.ind e.addr with
    | none => rw [hi] at h; cases h
    | some o =>
      rw [hi] at h
      cases o with
      | none => cases h
      | some ind =>
        dsimp only at h
        cases hm : minorDoms V f fullEs fop e.aux e.params e.levels nrp nMot motiveBase pos
            ind.blk ind.idx elim prev (List.range ind.nctors) with
        | none => rw [hm] at h; cases h
        | some ms1 =>
          rw [hm] at h; simp only [Option.map_eq_some_iff] at h
          obtain ⟨ms2, hrest, rfl⟩ := h
          intro m hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · exact minorDoms_not_const (List.range ind.nctors) prev hm m h1
          · exact allMinors_not_const rest (prev + ms1.length) (pos + 1) hrest m h2

private theorem peelForalls_wrapForalls_full (body : KExpr) (l : KLevel) :
    ∀ (ds : List KExpr), peelForalls ds.length (wrapForalls body ds l) = some body
  | [] => rfl
  | _ :: ds => peelForalls_wrapForalls_full body l ds

private theorem peelForalls_wrapForalls_at (body : KExpr) (l : KLevel) :
    ∀ (ds : List KExpr) (i : Nat) (d : KExpr), ds[i]? = some d →
      ∃ rest, peelForalls i (wrapForalls body ds l) = some (.forallE d rest (bmeta l))
  | [], _, _, h => nomatch h
  | _ :: ds, 0, _, h => by cases h; exact ⟨wrapForalls body ds l, rfl⟩
  | _ :: ds, i + 1, d, h => peelForalls_wrapForalls_at body l ds i d h

private theorem consumeWrapper_none_of_not_const {find? : KKey → Option (ConstantInfo .anon)}
    {e : KExpr} (h : ∀ w us, e.getAppFn ≠ .const w us) :
    Ix.Kernel.Semantics.consumeWrapper find? e = none := by
  unfold Ix.Kernel.Semantics.consumeWrapper
  cases hfn : e.getAppFn with
  | const w us => exact (h w us hfn).elim
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _
  | proj _ _ _ => rfl

private theorem wrapDom_not_const_to_rel {find? : KKey → Option (ConstantInfo .anon)}
    {t t' : KExpr} (hnc : ∀ w us, t.getAppFn ≠ .const w us) (hd : WrapDom find? t t') :
    WrapRel find? t t' := by
  cases hd with
  | keep hr => exact hr
  | consume hc _ => rw [consumeWrapper_none_of_not_const hnc] at hc; cases hc

private theorem recTypeAt_minor_peel_ok {find? : KKey → Option (ConstantInfo .anon)}
    {V : ReconView} {f off nP k tot minor nf : Nat} {es : List FlatEntry}
    {ek : FlatEntry} {self : IndData} {Rty ty rhs cb : KExpr}
    {maj_bs : List (KExpr × BinderMeta)} {maj_dom maj_body : KExpr} {maj_bm : BinderMeta}
    (hrec : recTypeAt V f es off nP k = some Rty)
    (hek : es[k]? = some ek) (hself : V.ind ek.addr = some (some self))
    (htot : flatTotalCtors V es = some tot)
    (hminor_lt : minor < tot)
    (hmaj : ty.stripPis (nP + es.length + tot + self.ni) =
      some (maj_bs, .forallE maj_dom maj_body maj_bm))
    (hwrap : WrapRel find? Rty ty)
    (hrf : RuleFollows ty nP es.length tot minor nf (elimLevel off) rhs cb) :
    ∃ mdomG restG mmG,
      peelForalls (nP + es.length + minor) Rty = some (.forallE mdomG restG mmG) ∧
      (nf > 0 → ∃ fd fb fm, mdomG = .forallE fd fb fm) ∧
      (peelForalls nf (mdomG.liftLooseBVars (tot - minor) 0)).isSome = true ∧
      (peelForalls (nP + es.length + tot) Rty).isSome = true := by
  unfold recTypeAt at hrec
  cases h0 : es[0]? with
  | none => rw [h0] at hrec; cases hrec
  | some e0 =>
    rw [h0, hek] at hrec; dsimp only at hrec
    cases hi0 : V.ind e0.addr with
    | none => rw [hi0] at hrec; cases hrec
    | some o0 =>
      rw [hi0, hself] at hrec
      cases o0 with
      | none => cases hrec
      | some prim =>
        dsimp only at hrec
        cases hcd : collectDoms V f nP (exprInstLevels
            ((List.range prim.nl).map fun i => Level.param (off + i)) prim.ty) with
        | none => rw [hcd] at hrec; cases hrec
        | some pP =>
          rw [hcd] at hrec; dsimp only at hrec
          cases hmot : allMotives V f (elimLevel off) nP es 0 with
          | none => rw [hmot] at hrec; cases hrec
          | some motDoms =>
            rw [hmot] at hrec
            cases hfop : flatOwnParams V es with
            | none => rw [hfop] at hrec; cases hrec
            | some fop =>
              rw [hfop] at hrec; dsimp only at hrec
              cases hmin : allMinors V f es fop nP es.length nP (elimLevel off) es 0 0 with
              | none => rw [hmin] at hrec; cases hrec
              | some minDoms =>
                rw [hmin] at hrec; dsimp only at hrec
                cases hpm : peelMotiveParams nP ek.aux ek.params self.np 0
                    (exprInstLevels ek.levels self.ty) with
                | none => rw [hpm] at hrec; cases hrec
                | some selfAfter =>
                  rw [hpm] at hrec; dsimp only at hrec
                  cases hci : collectDoms V f self.ni selfAfter with
                  | none => rw [hci] at hrec; cases hrec
                  | some pI =>
                    rw [hci] at hrec; simp only [Option.some.injEq] at hrec
                    have hlenP_le : pP.1.length ≤ nP := collectDoms_len_le nP hcd
                    have hlenM : motDoms.length = es.length := allMotives_len es 0 hmot
                    have hlenMin : minDoms.length = tot := allMinors_len es 0 0 hmin htot
                    have hlenI_le : (liftIndices pI.1 (es.length + minDoms.length)).length ≤ self.ni := by
                      simpa [liftIndices] using collectDoms_len_le self.ni hci
                    set elim := elimLevel off
                    set idxDoms := liftIndices pI.1 (es.length + minDoms.length)
                    set pre := nP + es.length + minDoms.length + self.ni
                    set head : KExpr := .const (V.key ek.addr) ek.levels
                    set withArgs := if ek.aux then specParamsLifted head ek.params (es.length + minDoms.length + self.ni)
                      else appBVarsDec head nP (pre - 1)
                    set concl : KExpr := .app (conclIndices (.bvar (pre - (nP + k))) self.ni) (.bvar 0)
                    set innerMaj : KExpr := .forallE (appBVarsDown withArgs self.ni) concl (bmeta elim)
                    have hpeel_concl : peelForalls (pP.1.length + es.length + tot + idxDoms.length + 1) Rty = some concl := by
                      rw [← hrec]
                      have h1 := peelForalls_wrapForalls_full
                        (wrapForalls (wrapForalls (wrapForalls innerMaj idxDoms elim) minDoms elim) motDoms elim) elim pP.1
                      have h2 := peelForalls_wrapForalls_full
                        (wrapForalls (wrapForalls innerMaj idxDoms elim) minDoms elim) elim motDoms
                      have h3 := peelForalls_wrapForalls_full
                        (wrapForalls innerMaj idxDoms elim) elim minDoms
                      have h4 := peelForalls_wrapForalls_full innerMaj elim idxDoms
                      rw [hlenM] at h2; rw [hlenMin] at h3
                      have h12 := (peelForalls_add pP.1.length es.length _ _ h1).trans h2
                      have h123 := (peelForalls_add (pP.1.length + es.length) tot _ _ h12).trans h3
                      have h1234 := (peelForalls_add (pP.1.length + es.length + tot) idxDoms.length _ _ h123).trans h4
                      exact (peelForalls_add _ 1 _ _ h1234).trans rfl
                    have hpeel_ty : peelForalls (nP + es.length + tot + self.ni + 1) ty = some maj_body :=
                      (peelForalls_add _ 1 _ _ (stripPis_to_peelForalls _ hmaj)).trans rfl
                    have hlenP_eq : pP.1.length = nP := by
                      by_contra hne
                      have hlt : pP.1.length + es.length + tot + idxDoms.length + 1 <
                          nP + es.length + tot + self.ni + 1 := by omega
                      set diff := (nP + es.length + tot + self.ni + 1) -
                        (pP.1.length + es.length + tot + idxDoms.length + 1)
                      have hdiff_pos : 0 < diff := by omega
                      obtain ⟨d', hd'⟩ : ∃ d', diff = d' + 1 := ⟨diff - 1, by omega⟩
                      have hsum : (pP.1.length + es.length + tot + idxDoms.length + 1) + (d' + 1) =
                          nP + es.length + tot + self.ni + 1 := by omega
                      rw [← hsum] at hpeel_ty
                      obtain ⟨mid, hmid_ty, hmid_next⟩ := peelForalls_add_eq _ (d' + 1) hpeel_ty
                      obtain ⟨r, hr_peel, hr_wr⟩ := wrapRel_peelForalls_back _ hwrap hmid_ty
                      have hr_eq : r = concl := Option.some.inj (hr_peel.symm.trans hpeel_concl)
                      subst r
                      cases mid with
                      | forallE _ _ _ =>
                        obtain ⟨_, _, _, hce, -, -, -⟩ := wrapRel_forallE_back hr_wr
                        exact nomatch hce
                      | _ => exact nomatch hmid_next
                    have hpeel_p : peelForalls (nP + es.length) Rty =
                        some (wrapForalls (wrapForalls innerMaj idxDoms elim) minDoms elim) := by
                      rw [← hrec]
                      have h1 := peelForalls_wrapForalls_full
                        (wrapForalls (wrapForalls (wrapForalls innerMaj idxDoms elim) minDoms elim) motDoms elim) elim pP.1
                      have h2 := peelForalls_wrapForalls_full
                        (wrapForalls (wrapForalls innerMaj idxDoms elim) minDoms elim) elim motDoms
                      rw [hlenP_eq] at h1; rw [hlenM] at h2
                      exact (peelForalls_add nP es.length _ _ h1).trans h2
                    have hpeel_pre : peelForalls (nP + es.length + tot) Rty =
                        some (wrapForalls innerMaj idxDoms elim) := by
                      have h3 := peelForalls_wrapForalls_full (wrapForalls innerMaj idxDoms elim) elim minDoms
                      rw [hlenMin] at h3
                      exact (peelForalls_add (nP + es.length) tot _ _ hpeel_p).trans h3
                    have hm_lt : minor < minDoms.length := by omega
                    obtain ⟨mdomG, hmdomG_at⟩ : ∃ mdomG, minDoms[minor]? = some mdomG :=
                      ⟨minDoms[minor], List.getElem?_eq_getElem hm_lt⟩
                    have hnc_m : ∀ w us', mdomG.getAppFn ≠ .const w us' :=
                      allMinors_not_const es 0 0 hmin mdomG (List.mem_of_getElem? hmdomG_at)
                    obtain ⟨restG, hrestG⟩ := peelForalls_wrapForalls_at
                      (wrapForalls innerMaj idxDoms elim) elim minDoms minor mdomG hmdomG_at
                    have hpeel_min : peelForalls (nP + es.length + minor) Rty =
                        some (.forallE mdomG restG (bmeta elim)) :=
                      (peelForalls_add (nP + es.length) minor _ _ hpeel_p).trans hrestG
                    obtain ⟨afterPre, mdomD, restD, sb, mmD, -, hpeelD, hlams2, -⟩ := hrf
                    obtain ⟨rMin, hrMin_peel, hrMin_wr⟩ := wrapRel_peelForalls_back _ hwrap hpeelD
                    have hrMin_eq := Option.some.inj (hrMin_peel.symm.trans hpeel_min)
                    rw [hrMin_eq] at hrMin_wr
                    obtain ⟨_, _, _, hfe, -, hdom_wr, -⟩ := wrapRel_forallE_back hrMin_wr
                    injection hfe with hmd_eq _ _
                    subst hmd_eq
                    have hrel_m : WrapRel find? mdomG mdomD := wrapDom_not_const_to_rel hnc_m hdom_wr
                    have hrel_ml : WrapRel find? (mdomG.liftLooseBVars (tot - minor) 0)
                        (mdomD.liftLooseBVars (tot - minor) 0) :=
                      wrapRel_liftLooseBVars (tot - minor) 0 hrel_m
                    obtain ⟨p', hp'⟩ := lamsAlong_peelForalls_isSome hlams2
                    obtain ⟨rg, hrg, -⟩ := wrapRel_peelForalls_back nf hrel_ml hp'
                    refine ⟨mdomG, restG, bmeta elim, hpeel_min, ?_, by simp [hrg], by simp [hpeel_pre]⟩
                    intro hnf_pos
                    cases hnf : nf with
                    | zero => omega
                    | succ nf' =>
                      rw [hnf] at hp'
                      cases hmdD : mdomD with
                      | forallE d' b' m' =>
                        obtain ⟨fd, fb, fm, hmg, -, -, -⟩ := wrapRel_forallE_back (hmdD ▸ hrel_m)
                        exact ⟨fd, fb, fm, hmg⟩
                      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
                      | lit _ | proj _ _ _ =>
                        rw [hmdD] at hp'
                        simp [Expr.liftLooseBVars, peelForalls] at hp'

private theorem tmExact_rekey_mro {κ₁ κ₂ : _root_.Address → Core.KKey} {d : Nat} {Γ : Nat → Core.KExpr}
    {h : Heap F} {k : Nat} {E : Core.KExpr} {p : SourceValue F}
    (rep : TmExact κ₁ d Γ h k E p) :
    (∀ a, Core.AddrIn h p a → κ₂ (ixAddr a) = κ₁ (ixAddr a)) →
    (∀ a, Core.ProjIn h p a → Core.ProjPermitted κ₁ (ixAddr a) →
      Core.ProjPermitted κ₂ (ixAddr a)) →
    TmExact κ₂ d Γ h k E p := by
  induction rep with
  | bvarLocal cell hs hi => exact fun _ _ => .bvarLocal cell hs hi
  | bvarFree cell hs hk hd => exact fun _ _ => .bvarFree cell hs hk hd
  | sort cell rl => exact fun _ _ => .sort cell rl
  | @const k addr ap lsp a ls res cell ra rls =>
    intro agree _
    have e := agree a (.const cell ra)
    have : Core.Resolved (κ₂ (ixAddr a)) := ⟨by rw [e]; exact res.ne⟩
    rw [← e]
    exact .const cell ra rls
  | app cell _ _ ihf iha =>
    exact fun agree perm => .app cell
      (ihf (fun a m => agree a (.appFn cell m)) (fun a m => perm a (.appFn cell m)))
      (iha (fun a m => agree a (.appArg cell m)) (fun a m => perm a (.appArg cell m)))
  | lam cell _ _ rl iht ihb =>
    exact fun agree perm => .lam cell
      (iht (fun a m => agree a (.lamTy cell m)) (fun a m => perm a (.lamTy cell m)))
      (ihb (fun a m => agree a (.lamBody cell m)) (fun a m => perm a (.lamBody cell m))) rl
  | forallE cell _ _ rl iht ihb =>
    exact fun agree perm => .forallE cell
      (iht (fun a m => agree a (.forallTy cell m)) (fun a m => perm a (.forallTy cell m)))
      (ihb (fun a m => agree a (.forallBody cell m)) (fun a m => perm a (.forallBody cell m))) rl
  | letE cell _ _ _ iht ihv ihb =>
    exact fun agree perm => .letE cell
      (iht (fun a m => agree a (.letTy cell m)) (fun a m => perm a (.letTy cell m)))
      (ihv (fun a m => agree a (.letVal cell m)) (fun a m => perm a (.letVal cell m)))
      (ihb (fun a m => agree a (.letBody cell m)) (fun a m => perm a (.letBody cell m)))
  | litNat cell rl hc => exact fun _ _ => .litNat cell rl hc
  | litStr cell rb hs => exact fun _ _ => .litStr cell rb hs
  | @proj k addr ap ep a i E res pm cell ra _ ih =>
    intro agree perm
    have e := agree a (.projHead cell ra)
    have : Core.Resolved (κ₂ (ixAddr a)) := ⟨by rw [e]; exact res.ne⟩
    have : Core.ProjPermitted κ₂ (ixAddr a) := perm a (.head cell ra) pm
    rw [← e]
    exact .proj cell ra
      (ih (fun a m => agree a (.projArg cell m)) (fun a m => perm a (.projArg cell m)))

/-- Extract `ConstantValCheckJ rulesJ c.env cv cv` for a single modeled recursor entry directly from
`e.sort_obs`, without requiring `WrapRel` first. -/
theorem check_family_rec_cvCheck {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ R : Ixon.Env} {B rb : _root_.Address} {cb crb : Ixon.Constant}
    {msB rs : Array Ixon.MutConst} {lim : Option Nat}
    (obs : ModeledRecsObsData calls t E₀ R B rb cb crb msB rs lim)
    {k : Nat} {rc : Ixon.Recursor}
    (hrc : rs[k]? = some (.recr rc))
    (e : ModeledRecEntryObs calls t E₀ obs.R' B rb cb crb msB rs obs.np obs.bnl obs.off lim
      obs.flat obs.fop obs.tot k rc)
    {c : ScopedCtx}
    (ht_eq : c.t = t) (hlim_eq : c.lim = lim)
    (hagree : ∀ a : _root_.Address, (∃ i ∈ usedRefIdxs crb, crb.refs.toList[i]? = some a) →
      c.κ a = Core.keyOf t a ∧ Core.ProjPermitted c.κ a)
    (hfresh : c.env.find? (Core.keyOf t (IxVM.V05.memberAddr rb k (.recr rc))) = none)
    (hstore : Ix.Kernel.Open.StoreInv c.env)
    (hthm : Ix.Kernel.ThmLevels c.env) (har : Ix.Kernel.StoreAr c.env)
    (hef : CoreEnvFacts c.toCtx) (hlf : ScopedLoadFacts c) (hgood : CoreGood c calls) :
    let lpsR := recLevelParams obs.bnl obs.off
    let recKey := Core.keyOf t (IxVM.V05.memberAddr rb k (.recr rc))
    let cv : ConstantVal .anon := ⟨recKey, lpsR, invPosOf lpsR e.ty⟩
    ConstantValCheckJ rulesJ c.env cv cv := by
  intro lpsR recKey cv
  have hperm : lpsR.Perm (List.range lpsR.length) := recLevelParams_perm obs.off_le
  have hlen : lpsR.length = obs.bnl + obs.off := recLevelParams_length obs.off_le
  have hlet_cv : letFree cv.type = true := invPosOf_letFree lpsR e.ty_letFree
  have hfv_cv : cv.type.hasFvar = false := by simpa [cv] using invPosOf_hasFvar lpsR e.ty ▸ e.ty_hasFvar
  have hno_role_k := obs.no_role k rc hrc
  obtain ⟨xrc, xty, r_ws, r_sort, h_ws, h_ws', h_s, h_s', cs_ws, cs_s,
    ext_ws_s, -, hsub_s, hty_tmC, haddr_used, ev_ws, hrc_s, typesPtr, htypes_s, ev_sort⟩ := e.sort_obs
  have hvs : IxVM.Consistency.ValStored cv cv :=
    ⟨rfl, rfl, annotates_refl_of_noLetExpr (noLetExpr_of_letFree _ hfv_cv hlet_cv)⟩
  have hty_tmC' : TmCExact c.κ h_ws e.ty xty := fun d Γ =>
    tmExact_rekey_mro (hty_tmC d Γ)
      (fun a ha => (hagree (ixAddr a) (haddr_used a ha)).1)
      (fun a hp _ => (hagree (ixAddr a) (haddr_used a hp.addrIn)).2)
  have hv : ValRepExact c.κ h_ws (.field ((obs.bnl + obs.off : Nat) : F)) xty cv := by
    refine ⟨by rw [hlen], by rw [hlen, ← e.lvls_eq]; exact e.lvls_lt, hperm, ?_⟩
    simpa only [cv, posOf_invPosOf_mro hperm e.ty] using hty_tmC'
  have hgood_s : CoreGood c cs_s := hgood.sub hsub_s
  have htypes_s' : TypesRep c.κ (fun _ => default) h_s 0 typesPtr := by
    cases htypes_s with | nil cell => exact .nil cell
  exact (constantValCheckJ_of_scoped_perm hvs hv
    (by simpa [cv] using invPosOf_looseBVarsBounded lpsR e.ty 0 ▸ e.ty_loose)
    hfv_cv
    hfresh hno_role_k.2.2.1 hno_role_k.2.2.2.1 hstore hthm har
    ev_ws ext_ws_s (by rw [ht_eq, hlim_eq]; exact hrc_s)
    htypes_s' hef hlf hgood_s ev_sort).1

/-- **Typed per-recursor consequence of `check_family_obs`**: lifts `sort_obs` to
`ConstantValCheckJ rulesJ c.env cv cv` (at `lpsR = recLevelParams obs.bnl obs.off`),
lifts `Rty_wrap` to `WrapRel c.env.find?`, and lifts every rule RHS to `ruleGenPos` +
`WrapRel c.env.find?`, `letFree`, and reflexive `Annot`. -/
theorem check_family_rec_typed {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ R : Ixon.Env} {B rb : _root_.Address} {cb crb : Ixon.Constant}
    {msB rs : Array Ixon.MutConst} {lim : Option Nat}
    (obs : ModeledRecsObsData calls t E₀ R B rb cb crb msB rs lim)
    {k : Nat} {rc : Ixon.Recursor}
    (hrc : rs[k]? = some (.recr rc))
    (e : ModeledRecEntryObs calls t E₀ obs.R' B rb cb crb msB rs obs.np obs.bnl obs.off lim
      obs.flat obs.fop obs.tot k rc)
    {c : ScopedCtx}
    (ht_eq : c.t = t) (hlim_eq : c.lim = lim)
    (hagree : ∀ a : _root_.Address, (∃ i ∈ usedRefIdxs crb, crb.refs.toList[i]? = some a) →
      c.κ a = Core.keyOf t a ∧ Core.ProjPermitted c.κ a)
    (hfresh : c.env.find? (Core.keyOf t (IxVM.V05.memberAddr rb k (.recr rc))) = none)
    (hstore : Ix.Kernel.Open.StoreInv c.env)
    (hthm : Ix.Kernel.ThmLevels c.env) (har : Ix.Kernel.StoreAr c.env)
    (hef : CoreEnvFacts c.toCtx) (hlf : ScopedLoadFacts c) (hgood : CoreGood c calls)
    (hwrap_raw : WrapRel c.env.find? e.Rty e.ty) :
    let lpsR := recLevelParams obs.bnl obs.off
    let recKey := Core.keyOf t (IxVM.V05.memberAddr rb k (.recr rc))
    let cv : ConstantVal .anon := ⟨recKey, lpsR, invPosOf lpsR e.ty⟩
    ConstantValCheckJ rulesJ c.env cv cv ∧
      WrapRel c.env.find? (invPosOf lpsR e.Rty) cv.type ∧
      letFree cv.type = true ∧
      ∀ (j : Nat) (ru : Ixon.RecursorRule), rc.rules[j]? = some ru →
        ∃ rhs cb_r gen,
          loadedAt t (fun x => E₀.blobs.get? x) crb (blockSelf t rb rs) rc.lvls.toNat
            (mutsRoot rs k + 1 + ((j : Nat) : F)) ru.rhs = some rhs ∧
          e.bodies[j]? = some cb_r ∧
          ruleGenPos e.Rty obs.np rs.size obs.tot (e.selfOff + j) ru.fields.toNat
            (elimLevel obs.off) cb_r = some gen ∧
          WrapRel c.env.find? (invPosOf lpsR gen) (invPosOf lpsR rhs) ∧
          letFree (invPosOf lpsR rhs) = true ∧
          Annot 0 (invPosOf lpsR rhs) (invPosOf lpsR rhs) := by
  intro lpsR recKey cv
  have hlet_cv : letFree cv.type = true := invPosOf_letFree lpsR e.ty_letFree
  have hcv_check : ConstantValCheckJ rulesJ c.env cv cv :=
    check_family_rec_cvCheck obs hrc e ht_eq hlim_eq hagree hfresh hstore hthm har hef hlf hgood
  -- 2. `WrapRel c.env.find?` on recursor type
  have hwrap_ty : WrapRel c.env.find? (invPosOf lpsR e.Rty) cv.type :=
    wrapRel_invPosOf lpsR hwrap_raw
  refine ⟨hcv_check, hwrap_ty, hlet_cv, fun j ru hru => ?_⟩
  -- 3. Per-rule `ruleGenPos`, `WrapRel`, `letFree`, and reflexive `Annot`
  obtain ⟨rhs, cb_r, hld, hcb, hrf⟩ := e.rules_follow j ru hru
  obtain ⟨rhs', hld', hfv_rhs', hlb_rhs', -, hlf_rhs'⟩ := e.rules_ws j ru hru
  have hrhs_eq : rhs' = rhs := Option.some.inj (hld'.symm.trans hld); subst rhs'
  have hj_lt : j < e.pInfo.nctors := by
    have := (Array.getElem?_eq_some_iff.mp hru).1; have := e.rules_len; omega
  obtain ⟨f0, hf0⟩ := e.Rty_ev
  have hRty_peel := recTypeAt_minor_peel_ok (minor := e.selfOff + j) (hf0 f0 (Nat.le_refl f0))
    e.ek_at (e.ek_addr ▸ e.pInfo_at) obs.tot_eq (by have := e.selfOff_le; omega)
    (by simpa [obs.flat_len] using e.maj_strip) hwrap_raw
    (by simpa [obs.flat_len] using hrf)
  obtain ⟨gen, hgen, hwrap_rule_raw⟩ :=
    wrapRel_of_ruleFollows hwrap_raw e.ty_letFree (by simpa [obs.flat_len] using hRty_peel) hrf
  have hwrap_rule : WrapRel c.env.find? (invPosOf lpsR gen) (invPosOf lpsR rhs) :=
    wrapRel_invPosOf lpsR hwrap_rule_raw
  have hlf_inv : letFree (invPosOf lpsR rhs) = true := invPosOf_letFree lpsR hlf_rhs'
  have hfv_inv : (invPosOf lpsR rhs).hasFvar = false := by
    rw [invPosOf_hasFvar]; exact hfv_rhs'
  have hlb_inv : (invPosOf lpsR rhs).looseBVarsBounded 0 = true := by
    rw [invPosOf_looseBVarsBounded]; exact hlb_rhs'
  exact ⟨rhs, cb_r, gen, hld, hcb, hgen, hwrap_rule, hlf_inv,
    annot_refl_of_noLetExpr (noLetExpr_of_letFree _ hfv_inv hlf_inv) hfv_inv hlb_inv 0⟩

/-- **Composition with `RecBlockArm.rprj_check_const_rec_other`**: from an observed
`Ingress::get_ci` + `KernelCheck::check_const` on any `.rPrj` member `x` of recursor block `a`,
recovers the target inductive block `ib`, the `FamilyCallAtLim` observation, and (given the
block/family records) the full `ModeledRecsObsData`. -/
theorem check_family_obs_of_rprj
    {calls cs₁ cs₂ : List (Call F)} {t : Ix.Kernel.RoleTable} {E₀ R Ec : Ixon.Env}
    {bAddr x a : _root_.Address} {lim : Option Nat}
    {cx : Ixon.Constant} {idx : UInt64}
    {rc xx ptr v_ci r : SourceValue F} {h h₁ h₂ : Heap F}
    (ht : t.check = .ok ()) (hwf : t.wf = true)
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hbd : Bounded calls)
    (hRagree : ∀ y c c', recordOf R y = some c → recordOf E₀ y = some c' → c = c')
    (hcl : UsedClosed R) (hlv : StoreLevelsOk t E₀ (Held R)) (hpar : StoreIndParamsOk E₀ (Held R))
    (hst : Typing.StepStore calls t E₀ Ec)
    (hrc : Claim.RCLimRep t bAddr lim h rc)
    (hx : BaseSeams.addr h xx x)
    (hcx : recordOf E₀ x = some cx) (hrprj : cx.info = .rPrj ⟨idx, a⟩)
    (ev_ci : ObsFn W "Ingress::get_ci" [xx] h ptr h₁ cs₁)
    (hld : loadValue h₁ ptr = .ok v_ci)
    (ev_chk : ObsFn W "KernelCheck::check_const" [rc, v_ci, xx] h₁ r h₂ cs₂)
    (hsub₁ : ∀ cl ∈ cs₁, cl ∈ calls) (hsub₂ : ∀ cl ∈ cs₂, cl ∈ calls)
    (hRefsHeld : ∀ y, Typing.UsedRef E₀ a y → Held R y) :
    Typing.RecBlock E₀ a ∧
      ∃ (ca : Ixon.Constant) (ib t0 : _root_.Address) (cib ct0 : Ixon.Constant)
        (ms_ib : Array Ixon.MutConst) (j : UInt64) (ind : Ixon.Inductive)
        (cs_fam : List (Call F)),
        recordOf E₀ a = some ca ∧ Typing.ConstAddrOf a ca x ∧
        recordOf E₀ ib = some cib ∧ cib.info = .muts ms_ib ∧ ms_ib[j.toNat]? = some (.indc ind) ∧
        recordOf E₀ t0 = some ct0 ∧ ct0.info = .iPrj ⟨j, ib⟩ ∧ Typing.UsedRef E₀ a t0 ∧
        FamilyCallAtLim calls bAddr t ib a lim cs_fam ∧ (∀ cl ∈ cs_fam, cl ∈ cs₂) ∧
        ∀ {rs : Array Ixon.MutConst},
          FamRecRecord E₀ a ca rs →
          Nonempty (ModeledRecsObsData calls t E₀ R ib a cib ca ms_ib rs lim) := by
  obtain ⟨hRecBlk, ca, ib, t0, cib, ct0, ms_ib, j, ind, cs_fam,
      _, _, _, _, _, hca, hconst, hcib, hms_ib, hind, hct0, hiprj, href_t0,
      -, -, -, -, -, -, hfam, hsub_fam⟩ :=
    Typing.rprj_check_const_rec_other hS hH hrc hx hcx hrprj ev_ci hld ev_chk hsub₁ hsub₂
  have hSt0 : Held R t0 := hRefsHeld t0 href_t0
  have hSib : Held R ib := by
    obtain ⟨ct0', hct0R⟩ := Option.isSome_iff_exists.mp hSt0
    have hct0_eq : ct0' = ct0 := hRagree t0 ct0' ct0 hct0R hct0
    subst ct0'
    simpa [Held, Ix.Cert.ownerOf, hiprj] using (hcl.1 t0 ct0 hct0R).1
  exact ⟨hRecBlk, ca, ib, t0, cib, ct0, ms_ib, j, ind, cs_fam,
    hca, hconst, hcib, hms_ib, hind, hct0, hiprj, href_t0, hfam, hsub_fam,
    fun hRec =>
      check_family_obs ht hwf hS hH hbd hRagree hcl hlv hpar hst hcib hms_ib hRec hSib hRefsHeld hfam⟩

end IxVM.Refinement.Decl
