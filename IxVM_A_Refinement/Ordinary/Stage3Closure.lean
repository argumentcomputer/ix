import IxVM_A_Refinement.Ordinary.Stage3PosGlue
import IxVM_A_Refinement.Ordinary.Stage34Glue
import IxVM_A_Refinement.Ordinary.RecsBuilderEq
import IxVM_A_Refinement.Ordinary.RecsGeneratorEq
import IxVM_A_Refinement.Decl.NativeRec
import IxVM_A_Refinement.Decl.NativeFront
import IxVM_A_Refinement.Decl.Common
import IxVM_A_Refinement.Levels.Spec
import IxVM_A_Refinement.Levels.Bound
import IxCK.Kernel.Verify.PropWhen
import IxCK.Kernel.Verify.Inductives.ReplaceApps
import IxCK.Kernel.Verify.Inductives.UniformOcc
import IxCK.Kernel.Verify.Inductives.MemberFreeOcc

/-! # Stage 3 Residual Closure (`Stage3Closure`)

Discharges the remaining Stage 3 residual obligations for `OrdinaryStageHooks.lean`:

1. **`UniformOccsTrace` induction (3E)**: proves `crest.nestOcc ctx.names 0 0 = false` for every
   `crest` from `nestRootCanon ctx ct.1` directly by induction on `UniformOccsTrace` (including
   `Let` ζ-expansion), plus `piDomsOcc` bounds for shallow or member-free parameter domains.
2. **`PosHeadRedExt`, `occDeep` preservation, `mkPosOraclePinned`, and `NoLetHeap` (3B/3C)**:
   extends `PosHeadRed` with `rescueK`, `rescueEta`, `rescueAnd`, and member-free `defEqClosed`,
   proves `occDeep` and `exprHasFVar` preservation, constructs the pinned positivity oracle
   `mkPosOraclePinned` discharging `hwhnfOccFree` and `PosAugSharedHyps`, proves a `NoLetHeap`-free
   `ScopedPosAugBridge` via `PosFieldOk.const` fallback, and proves `NoLetHeap` preservation across
   `KernelSubst::expr_inst1` and `KernelWhnf::whnf`.
3. **`structUsedLater = false` and `nestResHead = true` from `PosFieldsTrace` (3F)**: uses the
   `KernelSubst::expr_has_bvar_at(body, 0) = 0` check in `PosFieldsTrace.forallE` and
   `check_ctor_return_type` to discharge `FieldsPosOk` `exprHasFVar` guards,
   `fieldOrder_guard_false_of_fieldsPosOk`, `nestResHead`, and return-index member-freeness.
4. **3-check `AuxClassesTrace` bridge → `ClassMajorOk`, outside-seed `ContKeyOk`, and
   `contKeyBridge` (3D)**: proves `Rules.Annot.refl_of_letFree`, `classKeyCanon` bounds, extracts
   the 3 checks from `AuxClassesTrace.aux` (`former_is_tele`, `expr_mentions_block`,
   `level_equal` → `semanticEqLvl`), and discharges member+outside `ClassMajorOk`, outside-seed
   `ContKeyOk` with uniform `seedFuel`, and `PosAugSharedHyps.contKeyBridge`.
5. **Non-circular recursor slot decomposition (3A)**: discharges `openPisAtFvars`, `MotiveSlotAt`,
   `MinorSlotAt`, and `hrecConcl` directly from the canonical `wrapForalls` builder output
   (`RecsBuilderEq` + `RecsGeneratorEq.recTy_eq_of_canonical_struct_eq` +
   `Stage34Glue.*_of_resetMeta_eq`), without circular dependence on `checkBlockClasses`.
6. **`nestCrest` & `PosFieldOk` `Infer` / sort-typing & `allLevelParamsDefined` preservation
   (3F/3G)**: transports `Infer` and sort-typing across `nestCrest` (`PosRelExact`) and across
   `PosFieldOk`, preserves `allLevelParamsDefined`, and discharges `checkAbsCtorSortsAll` (`hsorts`)
   and `(oracleOps T).inferType`/`ensureSort` on `crest`.
-/

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (KExpr KKey KLevel addrTy addrListEnum kexprEnum kexprListEnum
  ixAddr iprjAddr ScopedCtx bmeta)
open IxVM.Refinement.Obs
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 120000

/-! ## Section 1: `UniformOccsTrace` induction (3E) -/

/-- Sequentially instantiates bound variables `k + vs.length - 1, …, k` with `vs[0], …, vs[last]`,
matching `instPisWith vs` applied to a telescope body under `k` additional binders. -/
def instListAt : List (Expr .anon) → Nat → Expr .anon → Expr .anon
  | [], _, e => e
  | v :: vs, k, e => instListAt vs k (e.instantiate1 v (k + vs.length))

private theorem instantiate1_eq_self_of_looseBVarsBounded {v : Expr .anon} :
    ∀ {e : Expr .anon} {k j : Nat}, e.looseBVarsBounded k = true → k ≤ j →
      e.instantiate1 v j = e
  | .bvar i, k, j, hb, hkj => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
    simp only [Expr.instantiate1]
    have h1 : i ≠ j := by omega
    have h2 : ¬ i > j := by omega
    rw [ite_eq_right h1, ite_eq_right h2]
  | .fvar _ _, _, _, _, _ | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => rfl
  | .app f a, k, j, hb, hkj => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.instantiate1,
      instantiate1_eq_self_of_looseBVarsBounded hb.1 hkj,
      instantiate1_eq_self_of_looseBVarsBounded hb.2 hkj]
  | .lam t b _, k, j, hb, hkj => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.instantiate1,
      instantiate1_eq_self_of_looseBVarsBounded hb.1 hkj,
      instantiate1_eq_self_of_looseBVarsBounded hb.2 (Nat.succ_le_succ hkj)]
  | .forallE t b _, k, j, hb, hkj => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.instantiate1,
      instantiate1_eq_self_of_looseBVarsBounded hb.1 hkj,
      instantiate1_eq_self_of_looseBVarsBounded hb.2 (Nat.succ_le_succ hkj)]
  | .letE t u b _, k, j, hb, hkj => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.instantiate1,
      instantiate1_eq_self_of_looseBVarsBounded hb.1.1 hkj,
      instantiate1_eq_self_of_looseBVarsBounded hb.1.2 hkj,
      instantiate1_eq_self_of_looseBVarsBounded hb.2 (Nat.succ_le_succ hkj)]
  | .proj _ _ s, k, j, hb, hkj => by
    simp only [Expr.looseBVarsBounded] at hb
    simp only [Expr.instantiate1, instantiate1_eq_self_of_looseBVarsBounded hb hkj]

private theorem liftLooseBVars_eq_self_of_looseBVarsBounded (n : Nat) :
    ∀ {e : Expr .anon} {k c : Nat}, e.looseBVarsBounded k = true → k ≤ c →
      e.liftLooseBVars n c = e
  | .bvar i, k, c, hb, hkc => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
    simp only [Expr.liftLooseBVars]
    have hng : ¬ (i ≥ c) := by omega
    rw [ite_eq_right hng]
  | .fvar _ _, _, _, _, _ | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => rfl
  | .app f a, k, c, hb, hkc => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.liftLooseBVars,
      liftLooseBVars_eq_self_of_looseBVarsBounded n hb.1 hkc,
      liftLooseBVars_eq_self_of_looseBVarsBounded n hb.2 hkc]
  | .lam t b _, k, c, hb, hkc => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.liftLooseBVars,
      liftLooseBVars_eq_self_of_looseBVarsBounded n hb.1 hkc,
      liftLooseBVars_eq_self_of_looseBVarsBounded n hb.2 (Nat.succ_le_succ hkc)]
  | .forallE t b _, k, c, hb, hkc => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.liftLooseBVars,
      liftLooseBVars_eq_self_of_looseBVarsBounded n hb.1 hkc,
      liftLooseBVars_eq_self_of_looseBVarsBounded n hb.2 (Nat.succ_le_succ hkc)]
  | .letE t u b _, k, c, hb, hkc => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.liftLooseBVars,
      liftLooseBVars_eq_self_of_looseBVarsBounded n hb.1.1 hkc,
      liftLooseBVars_eq_self_of_looseBVarsBounded n hb.1.2 hkc,
      liftLooseBVars_eq_self_of_looseBVarsBounded n hb.2 (Nat.succ_le_succ hkc)]
  | .proj _ _ s, k, c, hb, hkc => by
    simp only [Expr.looseBVarsBounded] at hb
    simp only [Expr.liftLooseBVars, liftLooseBVars_eq_self_of_looseBVarsBounded n hb hkc]

private theorem instantiate1Lift_eq_self_of_looseBVarsBounded {v : Expr .anon} :
    ∀ {e : Expr .anon} {k j : Nat}, e.looseBVarsBounded k = true → k ≤ j →
      e.instantiate1Lift v j = e
  | .bvar i, k, j, hb, hkj => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
    simp only [Expr.instantiate1Lift]
    have h1 : i ≠ j := by omega
    have h2 : ¬ i > j := by omega
    rw [ite_eq_right h1, ite_eq_right h2]
  | .fvar _ _, _, _, _, _ | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => rfl
  | .app f a, k, j, hb, hkj => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.instantiate1Lift,
      instantiate1Lift_eq_self_of_looseBVarsBounded hb.1 hkj,
      instantiate1Lift_eq_self_of_looseBVarsBounded hb.2 hkj]
  | .lam t b _, k, j, hb, hkj => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.instantiate1Lift,
      instantiate1Lift_eq_self_of_looseBVarsBounded hb.1 hkj,
      instantiate1Lift_eq_self_of_looseBVarsBounded hb.2 (Nat.succ_le_succ hkj)]
  | .forallE t b _, k, j, hb, hkj => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.instantiate1Lift,
      instantiate1Lift_eq_self_of_looseBVarsBounded hb.1 hkj,
      instantiate1Lift_eq_self_of_looseBVarsBounded hb.2 (Nat.succ_le_succ hkj)]
  | .letE t u b _, k, j, hb, hkj => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.instantiate1Lift,
      instantiate1Lift_eq_self_of_looseBVarsBounded hb.1.1 hkj,
      instantiate1Lift_eq_self_of_looseBVarsBounded hb.1.2 hkj,
      instantiate1Lift_eq_self_of_looseBVarsBounded hb.2 (Nat.succ_le_succ hkj)]
  | .proj _ _ s, k, j, hb, hkj => by
    simp only [Expr.looseBVarsBounded] at hb
    simp only [Expr.instantiate1Lift, instantiate1Lift_eq_self_of_looseBVarsBounded hb hkj]

private theorem instListAt_app (vs : List (Expr .anon)) (k : Nat) (f a : Expr .anon) :
    instListAt vs k (.app f a) = .app (instListAt vs k f) (instListAt vs k a) := by
  induction vs generalizing f a with
  | nil => rfl
  | cons v vs ih => exact ih (f.instantiate1 v (k + vs.length)) (a.instantiate1 v (k + vs.length))

private theorem instListAt_lam (vs : List (Expr .anon)) (k : Nat) (t b : Expr .anon) (bm : BinderMeta) :
    instListAt vs k (.lam t b bm) = .lam (instListAt vs k t) (instListAt vs (k + 1) b) bm := by
  induction vs generalizing t b with
  | nil => rfl
  | cons v vs ih =>
    simp only [instListAt, Expr.instantiate1]
    rw [show k + vs.length + 1 = k + 1 + vs.length by omega]
    exact ih _ _

private theorem instListAt_forallE (vs : List (Expr .anon)) (k : Nat) (t b : Expr .anon) (bm : BinderMeta) :
    instListAt vs k (.forallE t b bm) = .forallE (instListAt vs k t) (instListAt vs (k + 1) b) bm := by
  induction vs generalizing t b with
  | nil => rfl
  | cons v vs ih =>
    simp only [instListAt, Expr.instantiate1]
    rw [show k + vs.length + 1 = k + 1 + vs.length by omega]
    exact ih _ _

private theorem instListAt_proj (vs : List (Expr .anon)) (k : Nat) (s : Key .anon) (i : Nat) (x : Expr .anon) :
    instListAt vs k (.proj s i x) = .proj s i (instListAt vs k x) := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih => exact ih _

private theorem instListAt_const (vs : List (Expr .anon)) (k : Nat) (c : Key .anon) (us : List Level) :
    instListAt vs k (.const c us) = .const c us := by
  induction vs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem instListAt_sort (vs : List (Expr .anon)) (k : Nat) (u : Level) :
    instListAt vs k (.sort u) = .sort u := by
  induction vs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem instListAt_lit (vs : List (Expr .anon)) (k : Nat) (l : Literal) :
    instListAt vs k (.lit l) = .lit l := by
  induction vs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem instListAt_fvar (vs : List (Expr .anon)) (k idx : Nat) (ty : Expr .anon) :
    instListAt vs k (.fvar idx ty) = .fvar idx ty := by
  induction vs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem instListAt_bvar_closed (vs : List (Expr .anon))
    (hclosed : ∀ v ∈ vs, v.looseBVarsBounded 0 = true) :
    ∀ (k t : Nat) (ht : t < vs.length),
      instListAt vs k (.bvar (vs.length + k - 1 - t)) = vs[t]'ht := by
  induction vs with
  | nil => intro _ _ ht; exact absurd ht (Nat.not_lt_zero _)
  | cons v vs ih =>
    intro k t ht
    cases t with
    | zero =>
      simp only [instListAt, List.length_cons, Nat.sub_zero, Expr.instantiate1, List.getElem_cons_zero]
      have heq : vs.length + 1 + k - 1 = k + vs.length := by omega
      rw [heq, ite_eq_left rfl]
      have hfix : ∀ (ws : List (Expr .anon)) (e : Expr .anon),
          e.looseBVarsBounded 0 = true → instListAt ws k e = e := by
        intro ws
        induction ws with
        | nil => intro _ _; rfl
        | cons w ws' ihw =>
          intro e he
          simp only [instListAt]
          rw [instantiate1_eq_self_of_looseBVarsBounded he (Nat.zero_le _)]
          exact ihw e he
      exact hfix vs v (hclosed v List.mem_cons_self)
    | succ t' =>
      have ht' : t' < vs.length := by simp at ht; omega
      simp only [instListAt, List.length_cons, Expr.instantiate1, List.getElem_cons_succ]
      have hne : vs.length + 1 + k - 1 - (t' + 1) ≠ k + vs.length := by omega
      have hnotgt : ¬ vs.length + 1 + k - 1 - (t' + 1) > k + vs.length := by omega
      rw [ite_eq_right hne, ite_eq_right hnotgt]
      have hidx : vs.length + 1 + k - 1 - (t' + 1) = vs.length + k - 1 - t' := by omega
      rw [hidx]
      exact ih (fun w hw => hclosed w (List.mem_cons_of_mem _ hw)) k t' ht'

private theorem instantiate1_stripPis_body :
    ∀ {n : Nat} {e body v : Expr .anon} {k : Nat} {bs : List (Expr .anon × BinderMeta)},
      e.stripPis n = some (bs, body) →
      ∃ bs', (e.instantiate1 v k).stripPis n = some (bs', body.instantiate1 v (k + n))
  | 0, e, body, v, k, bs, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp [Expr.stripPis]⟩
  | n + 1, .forallE dom b bm, body, v, k, bs, h => by
    simp only [Expr.stripPis] at h
    obtain ⟨⟨bs0, b0⟩, h0, hp⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_, rfl⟩ := Prod.mk.inj hp
    obtain ⟨bs', h'⟩ := instantiate1_stripPis_body (v := v) (k := k + 1) h0
    refine ⟨(dom.instantiate1 v k, bm) :: bs', ?_⟩
    simp only [Expr.instantiate1, Expr.stripPis, h', Option.map_some, Option.some.injEq,
      Prod.mk.injEq, true_and]
    rw [show k + 1 + n = k + (n + 1) by omega]
  | _ + 1, .bvar _, _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, _, h | _ + 1, .sort _, _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, _, h | _ + 1, .app _ _, _, _, _, _, h | _ + 1, .lam _ _ _, _, _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, _, _, h | _ + 1, .lit _, _, _, _, _, h
  | _ + 1, .proj _ _ _, _, _, _, _, h => by simp [Expr.stripPis] at h

theorem instPisWith_eq_instListAt :
    ∀ {vs : List (Expr .anon)} {e body : Expr .anon} {bs : List (Expr .anon × BinderMeta)},
      e.stripPis vs.length = some (bs, body) →
      instPisWith vs e = some (instListAt vs 0 body)
  | [], e, body, bs, h => by
    simp only [List.length_nil, Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | v :: vs, .forallE dom b bm, body, bs, h => by
    simp only [List.length_cons, Expr.stripPis] at h
    obtain ⟨⟨bs0, b0⟩, h0, hp⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_, rfl⟩ := Prod.mk.inj hp
    obtain ⟨bs', hstrip'⟩ := instantiate1_stripPis_body (v := v) (k := 0) h0
    rw [Nat.zero_add] at hstrip'
    simp only [instPisWith, instListAt, Nat.zero_add]
    exact instPisWith_eq_instListAt hstrip'
  | _ :: _, .bvar _, _, _, h | _ :: _, .fvar _ _, _, _, h | _ :: _, .sort _, _, _, h
  | _ :: _, .const _ _, _, _, h | _ :: _, .app _ _, _, _, h | _ :: _, .lam _ _ _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, h | _ :: _, .lit _, _, _, h
  | _ :: _, .proj _ _ _, _, _, h => by simp [Expr.stripPis] at h

private theorem instantiate1_liftLooseBVars_comm (v : Expr .anon) (hv : v.looseBVarsBounded 0 = true)
    (k j : Nat) :
    ∀ (x : Expr .anon) (c : Nat),
      (x.liftLooseBVars k c).instantiate1 v (j + k + c) =
        (x.instantiate1 v (j + c)).liftLooseBVars k c := by
  intro x
  induction x with
  | bvar m =>
    intro c
    simp only [Expr.liftLooseBVars]
    by_cases hmc : m ≥ c
    · rw [ite_eq_left hmc]
      simp only [Expr.instantiate1]
      by_cases hm : m = j + c
      · have h1 : m + k = j + k + c := by omega
        rw [ite_eq_left h1, ite_eq_left hm]
        exact (liftLooseBVars_eq_self_of_looseBVarsBounded k hv (Nat.zero_le _)).symm
      · have h1 : m + k ≠ j + k + c := by omega
        rw [ite_eq_right h1, ite_eq_right hm]
        by_cases hgt : m > j + c
        · have h2 : m + k > j + k + c := by omega
          rw [ite_eq_left h2, ite_eq_left hgt]
          simp only [Expr.liftLooseBVars]
          have h3 : m - 1 ≥ c := by omega
          rw [ite_eq_left h3]
          congr 1; omega
        · have h2 : ¬ m + k > j + k + c := by omega
          rw [ite_eq_right h2, ite_eq_right hgt]
          simp [Expr.liftLooseBVars, hmc]
    · rw [ite_eq_right hmc]
      simp only [Expr.instantiate1]
      have h1 : m ≠ j + c := by omega
      have h2 : ¬ m > j + c := by omega
      have h3 : m ≠ j + k + c := by omega
      have h4 : ¬ m > j + k + c := by omega
      rw [ite_eq_right h3, ite_eq_right h4, ite_eq_right h1, ite_eq_right h2]
      simp [Expr.liftLooseBVars, hmc]
  | fvar _ _ | sort _ | const _ _ | lit _ => intro _; rfl
  | app f₁ a₁ ihf iha =>
    intro c
    simp only [Expr.liftLooseBVars, Expr.instantiate1, ihf c, iha c]
  | lam t₁ b₁ _ iht ihb =>
    intro c
    simp only [Expr.liftLooseBVars, Expr.instantiate1, iht c]
    have := ihb (c + 1)
    rw [show j + k + (c + 1) = j + k + c + 1 by omega, show j + (c + 1) = j + c + 1 by omega] at this
    rw [this]
  | forallE t₁ b₁ _ iht ihb =>
    intro c
    simp only [Expr.liftLooseBVars, Expr.instantiate1, iht c]
    have := ihb (c + 1)
    rw [show j + k + (c + 1) = j + k + c + 1 by omega, show j + (c + 1) = j + c + 1 by omega] at this
    rw [this]
  | letE t₁ v₁ b₁ _ iht ihv ihb =>
    intro c
    simp only [Expr.liftLooseBVars, Expr.instantiate1, iht c, ihv c]
    have := ihb (c + 1)
    rw [show j + k + (c + 1) = j + k + c + 1 by omega, show j + (c + 1) = j + c + 1 by omega] at this
    rw [this]
  | proj _ _ s ihs =>
    intro c
    simp only [Expr.liftLooseBVars, Expr.instantiate1, ihs c]

private theorem instantiate1Lift_comm_instantiate1 (v : Expr .anon) (hv : v.looseBVarsBounded 0 = true) :
    ∀ (e a : Expr .anon) (k j : Nat),
      (e.instantiate1Lift a k).instantiate1 v (j + k) =
        (e.instantiate1 v (j + k + 1)).instantiate1Lift (a.instantiate1 v j) k := by
  intro e
  induction e with
  | bvar i =>
    intro a k j
    simp only [Expr.instantiate1Lift, Expr.instantiate1]
    by_cases hik : i = k
    · subst hik
      have hne : i ≠ j + i + 1 := by omega
      have hng : ¬ i > j + i + 1 := by omega
      rw [ite_eq_left rfl, ite_eq_right hne, ite_eq_right hng]
      simp only [Expr.instantiate1Lift]
      simpa using instantiate1_liftLooseBVars_comm v hv i j a 0
    · rw [ite_eq_right hik]
      by_cases hgt : i > k
      · rw [ite_eq_left hgt]
        by_cases hij : i = j + k + 1
        · subst hij
          rw [ite_eq_left rfl]
          simp only [Expr.instantiate1, Nat.add_sub_cancel]
          exact (instantiate1Lift_eq_self_of_looseBVarsBounded hv (Nat.zero_le _)).symm
        · rw [ite_eq_right hij]
          by_cases hjgt : i > j + k + 1
          · rw [ite_eq_left hjgt]
            simp only [Expr.instantiate1, Expr.instantiate1Lift]
            have h1 : i - 1 ≠ j + k := by omega
            have h2 : i - 1 > j + k := by omega
            have h3 : i - 1 ≠ k := by omega
            have h4 : i - 1 > k := by omega
            rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left h4]
          · rw [ite_eq_right hjgt]
            simp only [Expr.instantiate1, Expr.instantiate1Lift]
            have h1 : i - 1 ≠ j + k := by omega
            have h2 : ¬ i - 1 > j + k := by omega
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hik, ite_eq_left hgt]
      · rw [ite_eq_right hgt]
        have h1 : i ≠ j + k := by omega
        have h2 : ¬ i > j + k := by omega
        have h3 : i ≠ j + k + 1 := by omega
        have h4 : ¬ i > j + k + 1 := by omega
        rw [ite_eq_right h3, ite_eq_right h4]
        simp only [Expr.instantiate1, Expr.instantiate1Lift]
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hik, ite_eq_right hgt]
  | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _ _; rfl
  | app f₁ a₁ ihf iha =>
    intro a k j
    simp only [Expr.instantiate1Lift, Expr.instantiate1, ihf a k j, iha a k j]
  | lam t₁ b₁ _ iht ihb =>
    intro a k j
    simp only [Expr.instantiate1Lift, Expr.instantiate1, iht a k j]
    have := ihb a (k + 1) j
    rw [show j + (k + 1) = j + k + 1 by omega] at this
    rw [this]
  | forallE t₁ b₁ _ iht ihb =>
    intro a k j
    simp only [Expr.instantiate1Lift, Expr.instantiate1, iht a k j]
    have := ihb a (k + 1) j
    rw [show j + (k + 1) = j + k + 1 by omega] at this
    rw [this]
  | letE t₁ v₁ b₁ _ iht ihv ihb =>
    intro a k j
    simp only [Expr.instantiate1Lift, Expr.instantiate1, iht a k j, ihv a k j]
    have := ihb a (k + 1) j
    rw [show j + (k + 1) = j + k + 1 by omega] at this
    rw [this]
  | proj _ _ s ihs =>
    intro a k j
    simp only [Expr.instantiate1Lift, Expr.instantiate1, ihs a k j]

private theorem instListAt_instantiate1Lift (vs : List (Expr .anon))
    (hclosed : ∀ v ∈ vs, v.looseBVarsBounded 0 = true) :
    ∀ (k : Nat) (e a : Expr .anon),
      instListAt vs k (e.instantiate1Lift a 0) =
        (instListAt vs (k + 1) e).instantiate1Lift (instListAt vs k a) 0 := by
  induction vs with
  | nil => intro _ _ _; rfl
  | cons v vs ih =>
    intro k e a
    simp only [instListAt]
    have hcomm := instantiate1Lift_comm_instantiate1 v (hclosed v List.mem_cons_self) e a 0 (k + vs.length)
    rw [Nat.add_zero] at hcomm
    rw [hcomm, show k + vs.length + 1 = k + 1 + vs.length by omega]
    exact ih (fun w hw => hclosed w (List.mem_cons_of_mem _ hw)) k _ _

private theorem nestOcc_zero_liftLooseBVars (names : List (Key .anon)) (n c : Nat) :
    ∀ (e : Expr .anon), (e.liftLooseBVars n c).nestOcc names 0 0 = e.nestOcc names 0 0
  | .bvar i => by simp only [Expr.liftLooseBVars]; split <;> rfl
  | .fvar _ _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by simp [Expr.liftLooseBVars, Expr.nestOcc, nestOcc_zero_liftLooseBVars names n c f,
      nestOcc_zero_liftLooseBVars names n c a]
  | .lam t b _ => by simp [Expr.liftLooseBVars, Expr.nestOcc, nestOcc_zero_liftLooseBVars names n c t,
      nestOcc_zero_liftLooseBVars names n (c + 1) b]
  | .forallE t b _ => by simp [Expr.liftLooseBVars, Expr.nestOcc, nestOcc_zero_liftLooseBVars names n c t,
      nestOcc_zero_liftLooseBVars names n (c + 1) b]
  | .letE t v b _ => by simp [Expr.liftLooseBVars, Expr.nestOcc, nestOcc_zero_liftLooseBVars names n c t,
      nestOcc_zero_liftLooseBVars names n c v, nestOcc_zero_liftLooseBVars names n (c + 1) b]
  | .proj _ _ s => by simp [Expr.liftLooseBVars, Expr.nestOcc, nestOcc_zero_liftLooseBVars names n c s]

private theorem phApp?_liftLooseBVars (b s c : Nat) :
    ∀ (n : Nat) (e : Expr .anon), (e.liftLooseBVars s c).phApp? b n = e.phApp? b n
  | 0, .const _ _ => rfl
  | 0, .bvar _ => by simp only [Expr.liftLooseBVars]; split <;> rfl
  | 0, .app _ _ => by simp [Expr.liftLooseBVars, Expr.phApp?]
  | 0, .fvar _ _ | 0, .sort _ | 0, .lam _ _ _ | 0, .forallE _ _ _
  | 0, .letE _ _ _ _ | 0, .lit _ | 0, .proj _ _ _ => rfl
  | n + 1, .app f (.fvar j ty) => by
    simp only [Expr.liftLooseBVars, Expr.phApp?]
    split
    · exact phApp?_liftLooseBVars b s c n f
    · rfl
  | n + 1, .app f (.bvar i) => by
    simp only [Expr.liftLooseBVars]
    split <;> rfl
  | n + 1, .app _ (.sort _) | n + 1, .app _ (.const _ _) | n + 1, .app _ (.app _ _)
  | n + 1, .app _ (.lam _ _ _) | n + 1, .app _ (.forallE _ _ _) | n + 1, .app _ (.letE _ _ _ _)
  | n + 1, .app _ (.lit _) | n + 1, .app _ (.proj _ _ _) => rfl
  | _ + 1, .bvar _ => by simp only [Expr.liftLooseBVars]; split <;> rfl
  | _ + 1, .fvar _ _ | _ + 1, .sort _ | _ + 1, .const _ _ | _ + 1, .lam _ _ _
  | _ + 1, .forallE _ _ _ | _ + 1, .letE _ _ _ _ | _ + 1, .lit _ | _ + 1, .proj _ _ _ => rfl

private theorem replaceApps_liftLooseBVars (f : Key .anon → List Level → Option (Expr .anon))
    (b n : Nat) (hf : ∀ c us h, f c us = some h → h.looseBVarsBounded 0 = true) (s : Nat) :
    ∀ (c : Nat) (e : Expr .anon),
      (e.liftLooseBVars s c).replaceApps f b n = (e.replaceApps f b n).liftLooseBVars s c := by
  intro c e
  induction e generalizing c with
  | bvar i =>
    simp only [Expr.liftLooseBVars, Expr.replaceApps]
    split <;> rfl
  | fvar _ _ | sort _ | lit _ => rfl
  | const k us =>
    rw [Expr.replaceApps_const, Expr.liftLooseBVars, Expr.replaceApps_const]
    unfold Expr.appHole?
    cases hp : (Expr.const k us).phApp? b n with
    | none => rfl
    | some p =>
      cases hfk : f p.1 p.2 with
      | none => simp [hfk, Expr.liftLooseBVars]
      | some h =>
        simp only [Option.bind_some, hfk]
        exact (liftLooseBVars_eq_self_of_looseBVarsBounded s (hf _ _ _ hfk) (Nat.zero_le _)).symm
  | app f₁ a₁ ihf iha =>
    rw [Expr.liftLooseBVars, Expr.replaceApps_app, Expr.replaceApps_app]
    have hph : ((Expr.app f₁ a₁).liftLooseBVars s c).appHole? f b n = (Expr.app f₁ a₁).appHole? f b n := by
      unfold Expr.appHole?
      rw [phApp?_liftLooseBVars]
    rw [Expr.liftLooseBVars] at hph
    rw [hph]
    cases hh : (Expr.app f₁ a₁).appHole? f b n with
    | none => simp only [Expr.liftLooseBVars, ihf c, iha c]
    | some h =>
      obtain ⟨c', us', hfc⟩ := Expr.appHole?_some hh
      exact (liftLooseBVars_eq_self_of_looseBVarsBounded s (hf _ _ _ hfc) (Nat.zero_le _)).symm
  | lam t₁ b₁ _ iht ihb =>
    simp only [Expr.liftLooseBVars, Expr.replaceApps, iht c, ihb (c + 1)]
  | forallE t₁ b₁ _ iht ihb =>
    simp only [Expr.liftLooseBVars, Expr.replaceApps, iht c, ihb (c + 1)]
  | letE t₁ v₁ b₁ _ iht ihv ihb =>
    simp only [Expr.liftLooseBVars, Expr.replaceApps, iht c, ihv c, ihb (c + 1)]
  | proj _ _ x ihx =>
    simp only [Expr.liftLooseBVars, Expr.replaceApps, ihx c]

private theorem phApp?_instantiate1Lift_of_some {b : Nat} {a : Expr .anon} :
    ∀ {n : Nat} {e : Expr .anon} {k : Nat} {p : Key .anon × List Level},
      e.phApp? b n = some p → (e.instantiate1Lift a k).phApp? b n = some p
  | 0, .const _ _, _, _, h => h
  | 0, .bvar _, _, _, h | 0, .fvar _ _, _, _, h | 0, .sort _, _, _, h
  | 0, .app _ _, _, _, h | 0, .lam _ _ _, _, _, h | 0, .forallE _ _ _, _, _, h
  | 0, .letE _ _ _ _, _, _, h | 0, .lit _, _, _, h | 0, .proj _ _ _, _, _, h => by
    simp [Expr.phApp?] at h
  | n + 1, .app f (.fvar j ty), k, p, h => by
    simp only [Expr.phApp?] at h
    split at h
    · next hj =>
      simp only [Expr.instantiate1Lift, Expr.phApp?, hj, ↓reduceIte]
      exact phApp?_instantiate1Lift_of_some h
    · cases h
  | _ + 1, .app _ (.bvar _), _, _, h | _ + 1, .app _ (.sort _), _, _, h
  | _ + 1, .app _ (.const _ _), _, _, h | _ + 1, .app _ (.app _ _), _, _, h
  | _ + 1, .app _ (.lam _ _ _), _, _, h | _ + 1, .app _ (.forallE _ _ _), _, _, h
  | _ + 1, .app _ (.letE _ _ _ _), _, _, h | _ + 1, .app _ (.lit _), _, _, h
  | _ + 1, .app _ (.proj _ _ _), _, _, h | _ + 1, .bvar _, _, _, h
  | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h | _ + 1, .const _ _, _, _, h
  | _ + 1, .lam _ _ _, _, _, h | _ + 1, .forallE _ _ _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h => by
    simp [Expr.phApp?] at h

private theorem nestOcc_zero_replaceApps_instantiate1Lift {names : List (Key .anon)}
    {us : List Level} {nP : Nat} {a : Expr .anon}
    (ha : (a.replaceApps (nestCanonSub names us nP) 0 nP).nestOcc names 0 0 = false) :
    ∀ (e : Expr .anon) (k : Nat),
      (e.replaceApps (nestCanonSub names us nP) 0 nP).nestOcc names 0 0 = false →
      ((e.instantiate1Lift a k).replaceApps (nestCanonSub names us nP) 0 nP).nestOcc names 0 0 = false := by
  have hclosedSub : ∀ c vs h, nestCanonSub names us nP c vs = some h → h.looseBVarsBounded 0 = true := by
    intro c vs h hh
    unfold nestCanonSub at hh
    split at hh
    · obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp hh
      rfl
    · cases hh
  have hoccSub : ∀ c vs h, nestCanonSub names us nP c vs = some h → h.nestOcc names 0 0 = false := by
    intro c vs h hh
    unfold nestCanonSub at hh
    split at hh
    · obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp hh
      rfl
    · cases hh
  intro e
  induction e with
  | bvar i =>
    intro k _
    simp only [Expr.instantiate1Lift]
    split
    · rw [replaceApps_liftLooseBVars _ 0 nP hclosedSub k 0 a, nestOcc_zero_liftLooseBVars]
      exact ha
    · split <;> rfl
  | fvar _ _ | sort _ | lit _ => intro _ _; rfl
  | const c vs =>
    intro _ he
    exact he
  | app f₁ a₁ ihf iha =>
    intro k he
    rw [Expr.replaceApps_app] at he
    rw [Expr.instantiate1Lift, Expr.replaceApps_app]
    cases hh : (Expr.app f₁ a₁).appHole? (nestCanonSub names us nP) 0 nP with
    | some h =>
      have hh' : (Expr.app (f₁.instantiate1Lift a k) (a₁.instantiate1Lift a k)).appHole?
          (nestCanonSub names us nP) 0 nP = some h := by
        unfold Expr.appHole? at hh ⊢
        cases hp : (Expr.app f₁ a₁).phApp? 0 nP with
        | none => rw [hp] at hh; cases hh
        | some p =>
          rw [hp] at hh
          have hp' := phApp?_instantiate1Lift_of_some (a := a) (k := k) hp
          rw [Expr.instantiate1Lift] at hp'
          rw [hp']
          exact hh
      rw [hh']
      obtain ⟨c', vs', hfc⟩ := Expr.appHole?_some hh
      exact hoccSub _ _ _ hfc
    | none =>
      rw [hh] at he
      simp only [Expr.nestOcc, Bool.or_eq_false_iff] at he
      cases hh' : (Expr.app (f₁.instantiate1Lift a k) (a₁.instantiate1Lift a k)).appHole?
          (nestCanonSub names us nP) 0 nP with
      | some h =>
        obtain ⟨c', vs', hfc⟩ := Expr.appHole?_some hh'
        exact hoccSub _ _ _ hfc
      | none =>
        simp only [Expr.nestOcc, Bool.or_eq_false_iff]
        exact ⟨ihf k he.1, iha k he.2⟩
  | lam t₁ b₁ _ iht ihb =>
    intro k he
    simp only [Expr.replaceApps, Expr.nestOcc, Bool.or_eq_false_iff] at he
    simp only [Expr.instantiate1Lift, Expr.replaceApps, Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨iht k he.1, ihb (k + 1) he.2⟩
  | forallE t₁ b₁ _ iht ihb =>
    intro k he
    simp only [Expr.replaceApps, Expr.nestOcc, Bool.or_eq_false_iff] at he
    simp only [Expr.instantiate1Lift, Expr.replaceApps, Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨iht k he.1, ihb (k + 1) he.2⟩
  | letE t₁ v₁ b₁ _ iht ihv ihb =>
    intro k he
    simp only [Expr.replaceApps, Expr.nestOcc, Bool.or_eq_false_iff] at he
    simp only [Expr.instantiate1Lift, Expr.replaceApps, Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨⟨iht k he.1.1, ihv k he.1.2⟩, ihb (k + 1) he.2⟩
  | proj _ _ s ihs =>
    intro k he
    exact ihs k he

private theorem nestOcc_zero_replaceApps_mkAppN {names : List (Key .anon)} {us : List Level} {nP : Nat} :
    ∀ {f : Expr .anon} {args : List (Expr .anon)},
      (f.replaceApps (nestCanonSub names us nP) 0 nP).nestOcc names 0 0 = false →
      (∀ a ∈ args, (a.replaceApps (nestCanonSub names us nP) 0 nP).nestOcc names 0 0 = false) →
      ((Expr.mkAppN f args).replaceApps (nestCanonSub names us nP) 0 nP).nestOcc names 0 0 = false
  | _, [], hf, _ => hf
  | f, a :: as, hf, hargs => by
    apply nestOcc_zero_replaceApps_mkAppN (f := .app f a) (args := as)
    · rw [Expr.replaceApps_app]
      cases hh : (Expr.app f a).appHole? (nestCanonSub names us nP) 0 nP with
      | some h =>
        obtain ⟨c', vs', hfc⟩ := Expr.appHole?_some hh
        unfold nestCanonSub at hfc
        split at hfc
        · obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp hfc
          rfl
        · cases hfc
      | none =>
        simp only [Expr.nestOcc, Bool.or_eq_false_iff]
        exact ⟨hf, hargs a List.mem_cons_self⟩
    · exact fun x hx => hargs x (List.mem_cons_of_mem _ hx)

private theorem mkAppN_append_sc : ∀ (f : Expr .anon) (xs ys : List (Expr .anon)),
    Expr.mkAppN f (xs ++ ys) = Expr.mkAppN (Expr.mkAppN f xs) ys
  | _, [], _ => rfl
  | f, x :: xs, ys => mkAppN_append_sc (.app f x) xs ys

private theorem phApp?_mkAppN_nestPhs (c : Key .anon) (us : List Level) :
    ∀ (n : Nat), (Expr.mkAppN (.const c us) (nestPhs n)).phApp? 0 n = some (c, us)
  | 0 => rfl
  | n + 1 => by
    have hsnoc : nestPhs (md := .anon) (n + 1) = nestPhs n ++ [.fvar n (.sort .zero)] := by
      simp [nestPhs, List.range_succ]
    rw [hsnoc, mkAppN_append_sc]
    simp only [Expr.mkAppN, Expr.phApp?, Nat.zero_add, ↓reduceIte]
    exact phApp?_mkAppN_nestPhs c us n

private theorem replaceApps_mkAppN_member_hit {names : List (Key .anon)} {us : List Level}
    {nP : Nat} {c : Key .anon} (hc : c ∈ names) :
    ∃ m, ((Expr.mkAppN (.const c us) (nestPhs nP)).replaceApps (nestCanonSub names us nP) 0 nP) =
      .fvar (nP + m) (.sort .zero) := by
  obtain ⟨m, hm⟩ : ∃ m, names.findIdx? (· == c) = some m := by
    cases hf : names.findIdx? (· == c) with
    | some m => exact ⟨m, rfl⟩
    | none =>
      exfalso
      have := List.findIdx?_eq_none_iff.mp hf c hc
      simp at this
  refine ⟨m, ?_⟩
  have hhit : (Expr.mkAppN (.const c us) (nestPhs nP)).appHole? (nestCanonSub names us nP) 0 nP =
      some (.fvar (nP + m) (.sort .zero)) := by
    unfold Expr.appHole?
    rw [phApp?_mkAppN_nestPhs]
    simp [nestCanonSub, hm]
  cases nP with
  | zero =>
    simp only [nestPhs, List.range_zero, List.map_nil, Expr.mkAppN] at hhit ⊢
    rw [Expr.replaceApps_const, hhit]
  | succ k =>
    have hsnoc : nestPhs (md := .anon) (k + 1) = nestPhs k ++ [.fvar k (.sort .zero)] := by
      simp [nestPhs, List.range_succ]
    rw [hsnoc, mkAppN_append_sc] at hhit ⊢
    simp only [Expr.mkAppN] at hhit ⊢
    rw [Expr.replaceApps_app, hhit]

private theorem assert_occ_param_bvars_spec {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {nP depth : Nat} (hnP_lt : nP < 144115188075855872) (hnP_le : nP ≤ depth)
    (hdepth_lt : depth < 9223372036854775808) :
    ∀ (m i : Nat) {args : List KExpr} {pargs r : SV} {h h' : Heap F} {cs : List (Call F)},
      m + i = nP →
      RepList kexprListEnum (Decl.TmExact κ 0 Γ · depth) h args pargs →
      ObsFn Obs.W "KernelCheck::assert_occ_param_bvars"
        [pargs, .field (nP : F), .field (depth : F), .field (i : F)] h r h' cs →
      args.take m = (List.range m).map (fun t => .bvar (depth - 1 - (i + t)))
  | 0, i, _, _, _, _, _, _, hmi, _, ev => by
    match Obs.«KernelCheck::assert_occ_param_bvars».obs ev with
    | .n0 .. => simp
    | .other (op17 := op) (hne29 := hne) .. =>
      have hi : i = nP := by omega
      subst hi
      rw [Decl.evalBinOp_sub_nat (Nat.le_refl _) op, Nat.sub_self] at hne
      exact absurd rfl hne
  | m + 1, i, args, pargs, r, h, h', cs, hmi, hargs, ev => by
    match Obs.«KernelCheck::assert_occ_param_bvars».obs ev with
    | .n0 (op17 := op) .. =>
      have hsub : (.field ((0 : Nat) : F) : SV) = .field (((nP - i : Nat) : F)) := by
        simpa using Decl.evalBinOp_sub_nat (by omega : i ≤ nP) op
      have hval := congrArg (fun v => match v with | .field x => ZMod.val x | _ => 0) hsub
      dsimp only at hval
      rw [ZMod.val_natCast_of_lt (by decide : 0 < 18446744069414584321),
        ZMod.val_natCast_of_lt (by omega : nP - i < 18446744069414584321)] at hval
      omega
    | .other (ld44 := ld_cons) (ld73 := ld_bvar) (op127 := op_d1)
        (op119 := op_sub) (heq130 := hxj_eq) (op175 := op_add) (ev136 := ev_rec) .. =>
      cases hargs with
      | nil hnil =>
        rw [Core.loadValue_enum_cell hnil] at ld_cons; simp at ld_cons
      | cons hcons ha hrest =>
        rw [Core.loadValue_enum_cell hcons] at ld_cons
        injection ld_cons with hv; injection hv with _ _ hxs
        simp only [List.cons.injEq, and_true] at hxs
        obtain ⟨h1, h2⟩ := hxs
        rw [← h1] at ld_bvar
        rw [← h2] at ev_rec
        obtain ⟨jf, rfl, hjf_lt, hcases⟩ := ha.bvar_of_load ld_bvar
        rcases hcases with ⟨_, rfl⟩ | ⟨_, hd, _⟩
        · rw [Decl.evalBinOp_sub_nat (by omega : 1 ≤ depth) op_d1] at op_sub
          rw [Decl.evalBinOp_sub_nat (by omega : i ≤ depth - 1) op_sub] at hxj_eq
          injection hxj_eq with hjf_eq
          have hmod : Aiur.Library.U32.Goldilocks.modulus = 18446744069414584321 := rfl
          have hj_val : ZMod.val jf = depth - 1 - i := by
            rw [hjf_eq]
            exact ZMod.val_natCast_of_lt (by omega)
          rw [Decl.evalBinOp_add_one i op_add] at ev_rec
          have hrec := assert_occ_param_bvars_spec hnP_lt hnP_le hdepth_lt m (i + 1)
            (by omega) hrest ev_rec
          rw [hj_val, List.take_succ_cons, hrec, List.range_succ_eq_map]
          simp only [Nat.add_zero, List.cons.injEq, true_and, List.map_cons, List.map_map]
          refine List.map_congr_left fun t _ => ?_
          congr 1; omega
        · omega

private theorem instantiateLevelParams_bvar_eq (lps : List LevelParam) (us : List Level) (i : Nat) :
    (Expr.bvar i : Expr .anon).instantiateLevelParams lps us = .bvar i := rfl

private theorem level_subst_param_of_range :
    ∀ (lps : List LevelParam) (us : List Level) (k i : Nat)
      (_ : lps = (List.range lps.length).map (· + k))
      (hlen : us.length = lps.length)
      (hi : i < lps.length),
      Level.subst lps us (.param (i + k)) = us[i]'(by omega)
  | [], [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | [], _ :: _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _ => by simp at hlen
  | p :: ps, u :: us, k, i, hlps, hlen, hi => by
    have hlen' : us.length = ps.length := by simpa using hlen
    have hp : p = k := by
      have := congrArg List.head? hlps
      simp only [List.head?_cons, List.length_cons, List.range_succ_eq_map, List.map_cons,
        Nat.zero_add, Option.some.injEq] at this
      exact this
    have hps : ps = (List.range ps.length).map (· + (k + 1)) := by
      have := congrArg List.tail hlps
      simp only [List.tail_cons, List.length_cons, List.range_succ_eq_map, List.map_cons,
        List.map_map] at this
      calc ps = (List.range ps.length).map ((· + k) ∘ Nat.succ) := this
        _ = (List.range ps.length).map (· + (k + 1)) :=
          List.map_congr_left fun t _ => by simp only [Function.comp_apply]; omega
    subst hp
    cases i with
    | zero =>
      simp only [Nat.zero_add, Level.subst, Level.subst.go, ↓reduceIte, List.getElem_cons_zero]
    | succ i' =>
      have hne : p ≠ i' + 1 + p := Nat.ne_of_lt (Nat.lt_add_of_pos_left (Nat.succ_pos i'))
      simp only [Level.subst, Level.subst.go, ite_eq_right hne, List.getElem_cons_succ]
      have hi' : i' < ps.length := Nat.lt_of_succ_lt_succ hi
      have ih := level_subst_param_of_range ps us (p + 1) i' hps hlen' hi'
      have heq : i' + 1 + p = i' + (p + 1) := by omega
      rw [heq]
      simpa [Level.subst] using ih

private theorem inst_range_levelParams {lps : List LevelParam} {us : List Level}
    (hlps : lps = List.range lps.length) (hlen : us.length = lps.length) :
    ((List.range lps.length).map Level.param).map (Level.subst lps us) = us := by
  apply List.ext_getElem (by simp [hlen])
  intro i hi₁ hi₂
  simp only [List.getElem_map, List.getElem_range]
  have hlt : i < lps.length := by omega
  have hlps0 : lps = (List.range lps.length).map (· + 0) := by simpa using hlps
  simpa using level_subst_param_of_range lps us 0 i hlps0 hlen hlt

private theorem tmExact_load_cell {κ : _root_.Address → KKey} {d k : Nat} {Γ : Nat → KExpr}
    {h₀ h : Heap F} {E : KExpr} {p : SV} {ctor : String} {xs : List SV}
    (ext : Heap.Extends h₀ h)
    (hE₀ : Decl.TmExact κ d Γ h₀ k E p)
    (hld : loadValue h p = .ok (.construct kexprEnum ctor xs)) :
    ∃ loc, p = .ptr (.enum kexprEnum) loc ∧
      h₀[loc]? = some (.construct kexprEnum ctor xs) := by
  cases hE₀ with
  | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ | const cell _ _
  | app cell _ _ | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _
  | litNat cell _ _ | litStr cell _ _ | proj cell _ _ =>
    have hcell := ext.getElem?_eq cell
    have hld' := Core.loadValue_enum_cell hcell
    rw [hld'] at hld
    injection hld with hv
    exact ⟨_, rfl, by rw [cell, hv]⟩

private theorem tmExact_heapDescent_zero {κ : _root_.Address → KKey} {d k : Nat} {Γ : Nat → KExpr}
    {h₀ : Heap F} {E : KExpr} {p : SV}
    (hE₀ : Decl.TmExact κ d Γ h₀ k E p) :
    RomBound.HeapDescent h₀ (.enum kexprEnum) p 0 := by
  cases hE₀ with
  | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ | const cell _ _
  | app cell _ _ | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _
  | litNat cell _ _ | litStr cell _ _ | proj cell _ _ =>
    exact .here cell (by simp)

private theorem tmExact_heapDescent_child {κ : _root_.Address → KKey} {d k : Nat} {Γ : Nat → KExpr}
    {h₀ h : Heap F} {E : KExpr} {p child : SV} {ctor : String} {xs : List SV} {n : Nat}
    (ext : Heap.Extends h₀ h)
    (hE₀ : Decl.TmExact κ d Γ h₀ k E p)
    (hld : loadValue h p = .ok (.construct kexprEnum ctor xs))
    (hmem : child ∈ xs)
    (hdesc : RomBound.HeapDescent h₀ (.enum kexprEnum) child n) :
    RomBound.HeapDescent h₀ (.enum kexprEnum) p (n + 1) := by
  obtain ⟨loc, rfl, hcell⟩ := tmExact_load_cell ext hE₀ hld
  exact .down hcell (by simp) (by simpa [RomBound.cellArgs] using hmem) hdesc

private theorem tmExact_load_down {κ : _root_.Address → KKey} {d k : Nat} {Γ : Nat → KExpr}
    {h₀ h : Heap F} {E : KExpr} {p : SV} {ctor : String} {xs : List SV}
    (ext : Heap.Extends h₀ h)
    (hE₀ : Decl.TmExact κ d Γ h₀ k E p)
    (hld : loadValue h p = .ok (.construct kexprEnum ctor xs)) :
    loadValue h₀ p = .ok (.construct kexprEnum ctor xs) := by
  obtain ⟨loc, rfl, hcell⟩ := tmExact_load_cell ext hE₀ hld
  exact Core.loadValue_enum_cell hcell

/-- Core induction on `UniformOccsTrace` at depth `nP + k` (inside the constructor body after
peeling `nP` parameter binders): every member occurrence is replaced by its hole under
`nestCanonSub`, leaving zero member occurrences (`nestOcc ctx.names 0 0 = false`). -/
private theorem uniformOccs_body_replaceApps_occ_false
    {cS : Core.ScopedCtx} {ctx : NestCtx .anon} {Γ : Nat → KExpr}
    {memberAddrs : List Bytes.Address} {members : SV} {hStart h₀ : Heap F}
    {lps : List LevelParam}
    (hlps : lps = List.range lps.length)
    (hlpsLen : ctx.lps.length = lps.length)
    (hnl_lt : lps.length < 4294967296)
    (hnP_lt : ctx.nP < 144115188075855872)
    (hcover : ∀ a : Bytes.Address, cS.κ (ixAddr a) ∈ ctx.names →
      ∃ b ∈ memberAddrs, ixAddr b = ixAddr a)
    (hmembers : ∀ h₁, Heap.Extends hStart h₁ →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h₁ memberAddrs members)
    (hlvlsBnd : ∀ {pus r₁ : SV} {h₂ h₃ : Heap F},
      Observed "KernelCheck::assert_lvls_are_params" [pus, .field (lps.length : F), .field 0] h₂ r₁ h₃ →
      ∃ cs, ObsFn Obs.W "KernelCheck::assert_lvls_are_params"
        [pus, .field (lps.length : F), .field 0] h₂ r₁ h₃ cs ∧ IxVM.Consistency.Bounded cs)
    {depthV argsV eV : SV} {h h' : Heap F}
    (tr : UniformOccsTrace members (.field (lps.length : F)) (.field (ctx.nP : F)) depthV argsV eV h h') :
    ∀ {k : Nat} {E : KExpr} {As : List KExpr},
      depthV = .field ((ctx.nP + k : Nat) : F) →
      (∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) eV n → ctx.nP + k + n < 4294967296) →
      Heap.Extends hStart h →
      Heap.Extends h₀ h →
      Decl.TmExact cS.κ 0 Γ h₀ (ctx.nP + k) E eV →
      RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (ctx.nP + k)) h As argsV →
      (∀ A ∈ As,
        ((instListAt (nestPhs ctx.nP) k (A.instantiateLevelParams lps (ctx.lps.map .param))).replaceApps
          (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).nestOcc ctx.names 0 0 = false) →
      ((Expr.mkAppN
          (instListAt (nestPhs ctx.nP) k (E.instantiateLevelParams lps (ctx.lps.map .param)))
          (As.map fun A => instListAt (nestPhs ctx.nP) k
            (A.instantiateLevelParams lps (ctx.lps.map .param)))).replaceApps
        (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).nestOcc ctx.names 0 0 = false := by
  have hclosedPhs : ∀ v ∈ (nestPhs (md := .anon) ctx.nP), v.looseBVarsBounded 0 = true := by
    intro v hv; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; rfl
  induction tr with
  | bvar hload =>
    intro k E As _ _ _ ext₀ hE₀ _ hAs
    obtain ⟨jf, rfl, _, hcases⟩ := (hE₀.mono ext₀).bvar_of_load hload
    have hhead : ((instListAt (nestPhs ctx.nP) k
        (E.instantiateLevelParams lps (ctx.lps.map .param))).replaceApps
        (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).nestOcc ctx.names 0 0 = false := by
      rcases hcases with ⟨_, rfl⟩ | ⟨_, hd, _⟩
      · have hgo : ∀ (vs : List (Expr .anon)) (i : Nat),
            (∀ v ∈ vs, ∃ j t, v = .fvar j t) →
            ((instListAt vs k (.bvar i)).replaceApps
              (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).nestOcc ctx.names 0 0 = false := by
          intro vs
          induction vs with
          | nil => intro _ _; rfl
          | cons v vs ih =>
            intro i hvs
            simp only [instListAt, Expr.instantiate1]
            split
            · obtain ⟨j, t, rfl⟩ := hvs v List.mem_cons_self
              rw [instListAt_fvar]; rfl
            · split <;> exact ih _ (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
        exact hgo (nestPhs ctx.nP) (ZMod.val jf) (fun v hv => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv; exact ⟨j, _, rfl⟩)
      · omega
    exact nestOcc_zero_replaceApps_mkAppN hhead fun x hx => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx; exact hAs A hA
  | srt hload =>
    intro k E As _ _ _ ext₀ hE₀ _ hAs
    obtain ⟨u, rfl, _⟩ := (hE₀.mono ext₀).sort_of_load hload
    exact nestOcc_zero_replaceApps_mkAppN (by rw [Expr.instantiateLevelParams, instListAt_sort]; rfl)
      fun x hx => by obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx; exact hAs A hA
  | lit hload =>
    intro k E As _ _ _ ext₀ hE₀ _ hAs
    obtain ⟨l, rfl⟩ : ∃ l, E = .lit l := by
      cases hE₀.mono ext₀ with
      | litNat _ _ _ => exact ⟨_, rfl⟩
      | litStr _ _ _ => exact ⟨_, rfl⟩
      | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ | const cell _ _
      | app cell _ _ | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _
      | proj cell _ _ =>
        rw [Core.loadValue_enum_cell cell] at hload; simp at hload
    exact nestOcc_zero_replaceApps_mkAppN (by rw [Expr.instantiateLevelParams, instListAt_lit]; rfl)
      fun x hx => by obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx; exact hAs A hA
  | constOther hload hnotMem =>
    intro k E As _ _ hext ext₀ hE₀ _ hAs
    obtain ⟨a, ls, rfl, hnotIn⟩ :=
      uniformOccs_constOther_not_mem hcover (hmembers _ hext) (hE₀.mono ext₀) hload hnotMem
    have hhead : ((instListAt (nestPhs ctx.nP) k
        ((Expr.const (cS.κ (ixAddr a)) ls).instantiateLevelParams lps (ctx.lps.map .param))).replaceApps
        (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).nestOcc ctx.names 0 0 = false := by
      rw [Expr.instantiateLevelParams, instListAt_const, Expr.replaceApps_const]
      cases hh : (Expr.const (cS.κ (ixAddr a)) (ls.map (Level.subst lps (ctx.lps.map .param)))).appHole?
          (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP with
      | some h =>
        obtain ⟨c', vs', hfc⟩ := Expr.appHole?_some hh
        unfold nestCanonSub at hfc
        split at hfc
        · obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp hfc; rfl
        · cases hfc
      | none =>
        simp only [Expr.nestOcc]
        cases hc : ctx.names.contains (cS.κ (ixAddr a)) with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.mp hc) hnotIn
    exact nestOcc_zero_replaceApps_mkAppN hhead fun x hx => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx; exact hAs A hA
  | constMember hload hmem _ hge hlvls hbvars =>
    intro k E As hdep hdepBnd _ ext₀ hE₀ hAsRep hAs
    subst hdep
    have hdepLt : ctx.nP + k < 4294967296 := by
      simpa using hdepBnd 0 (tmExact_heapDescent_zero hE₀)
    obtain ⟨a, ls, rfl, _, hlsRep⟩ := (hE₀.mono ext₀).const_of_load hload
    have e1 := hmem.heap_extends
    have e2 := hge.heap_extends
    have e3 := hlvls.heap_extends
    obtain ⟨csL, evL, hbdL⟩ := hlvlsBnd hlvls
    obtain ⟨_, hlsEq⟩ := uniformOccs_constMember_spec hnl_lt (by omega) hdepLt hge hbdL
      (hlsRep.mono (e1.trans e2)) evL
    obtain ⟨_, evB⟩ := hbvars
    have htake := assert_occ_param_bvars_spec hnP_lt (Nat.le_add_right ctx.nP k) (by omega)
      ctx.nP 0 (Nat.add_zero _)
      (hAsRep.mono (fun _ _ _ _ ext r => r.mono ext) (e1.trans (e2.trans e3))) evB
    have hlsTarget : ls.map (Level.subst lps (ctx.lps.map .param)) = ctx.lps.map .param := by
      rw [hlsEq]
      exact inst_range_levelParams hlps (by simp [hlpsLen])
    have htakeMapped : (As.take ctx.nP).map (fun A =>
        instListAt (nestPhs ctx.nP) k (A.instantiateLevelParams lps (ctx.lps.map .param))) =
        nestPhs ctx.nP := by
      rw [htake, List.map_map]
      apply List.ext_getElem (by simp [nestPhs])
      intro t ht₁ ht₂
      simp only [List.getElem_map, List.getElem_range, Function.comp, Nat.zero_add,
        instantiateLevelParams_bvar_eq]
      have htLt : t < (nestPhs (md := .anon) ctx.nP).length := by simp [nestPhs] at ht₂ ⊢; exact ht₂
      have hinst := instListAt_bvar_closed (nestPhs ctx.nP) hclosedPhs k t htLt
      have hlenPhs : (nestPhs (md := .anon) ctx.nP).length = ctx.nP := by simp [nestPhs]
      rw [hlenPhs] at hinst
      rw [hinst]
    have hsplit : As.map (fun A =>
        instListAt (nestPhs ctx.nP) k (A.instantiateLevelParams lps (ctx.lps.map .param))) =
        nestPhs ctx.nP ++ (As.drop ctx.nP).map (fun A =>
          instListAt (nestPhs ctx.nP) k (A.instantiateLevelParams lps (ctx.lps.map .param))) := by
      conv_lhs => rw [← List.take_append_drop ctx.nP As]
      rw [List.map_append, htakeMapped]
    rw [Expr.instantiateLevelParams, hlsTarget, instListAt_const, hsplit, mkAppN_append_sc]
    by_cases hmemKey : cS.κ (ixAddr a) ∈ ctx.names
    · obtain ⟨m, hhit⟩ := replaceApps_mkAppN_member_hit (us := ctx.lps.map .param) (nP := ctx.nP) hmemKey
      apply nestOcc_zero_replaceApps_mkAppN (by rw [hhit]; rfl)
      intro x hx
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx
      exact hAs A (List.mem_of_mem_drop hA)
    · have hhead : ((Expr.const (cS.κ (ixAddr a)) (ctx.lps.map .param)).replaceApps
          (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).nestOcc ctx.names 0 0 = false := by
        rw [Expr.replaceApps_const]
        cases hh : (Expr.const (cS.κ (ixAddr a)) (ctx.lps.map .param)).appHole?
            (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP with
        | some h =>
          obtain ⟨c', vs', hfc⟩ := Expr.appHole?_some hh
          unfold nestCanonSub at hfc
          split at hfc
          · obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp hfc; rfl
          · cases hfc
        | none =>
          simp only [Expr.nestOcc]
          cases hc : ctx.names.contains (cS.κ (ixAddr a)) with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp hc) hmemKey
      rw [← mkAppN_append_sc, ← hsplit]
      exact nestOcc_zero_replaceApps_mkAppN hhead fun x hx => by
        obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx; exact hAs A hA
  | @app _ _ _ _ _ h h₁ h₂ h₃ _ hload hcons hf hnil ha ihf iha =>
    intro k E As hdep hdepBnd hext ext₀ hE₀ hAsRep hAs
    have hload₀ := tmExact_load_down ext₀ hE₀ hload
    obtain ⟨Ef, Ea, rfl, hfTm₀, haTm₀⟩ := hE₀.app_of_load hload₀
    have e1 : Heap.Extends h h₁ := hcons ▸ Heap.Extends.snoc _ _
    have e2 := hf.heap_extends
    have e3 : Heap.Extends h₂ h₃ := hnil ▸ Heap.Extends.snoc _ _
    have hdownF : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) _ n → ctx.nP + k + n < 4294967296 :=
      fun n hdn => by
        have := hdepBnd (n + 1) (tmExact_heapDescent_child ext₀ hE₀ hload (List.mem_cons_self) hdn)
        omega
    have hdownA : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) _ n → ctx.nP + k + n < 4294967296 :=
      fun n hdn => by
        have := hdepBnd (n + 1) (tmExact_heapDescent_child ext₀ hE₀ hload
          (List.mem_cons_of_mem _ List.mem_cons_self) hdn)
        omega
    have haRes : ((instListAt (nestPhs ctx.nP) k
        (Ea.instantiateLevelParams lps (ctx.lps.map .param))).replaceApps
        (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).nestOcc ctx.names 0 0 = false := by
      have hnilRep : RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (ctx.nP + k)) h₃ []
          (.ptr (.enum kexprListEnum) h₂.length) := .nil (by rw [hnil]; simp [kexprListEnum])
      simpa [Expr.mkAppN] using iha hdep hdownA (hext.trans (e1.trans (e2.trans e3)))
        (ext₀.trans (e1.trans (e2.trans e3))) haTm₀ hnilRep (fun _ hx => nomatch hx)
    have hconsRep : RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (ctx.nP + k)) h₁ (Ea :: As)
        (.ptr (.enum kexprListEnum) h.length) :=
      .cons (by rw [hcons]; simp [kexprListEnum]) (haTm₀.mono (ext₀.trans e1))
        (hAsRep.mono (fun _ _ _ _ ext r => r.mono ext) e1)
    have hfRes := ihf hdep hdownF (hext.trans e1) (ext₀.trans e1) hfTm₀ hconsRep fun A hA => by
      rcases List.mem_cons.mp hA with rfl | hA'
      · exact haRes
      · exact hAs A hA'
    simpa [Expr.instantiateLevelParams, instListAt_app, Expr.mkAppN] using hfRes
  | @lam _ _ _ _ _ _ _ h h₁ h₂ h₃ _ hload hnil₁ ht hinc hnil₂ hb iht ihb =>
    intro k E As hdep hdepBnd hext ext₀ hE₀ _ hAs
    have hload₀ := tmExact_load_down ext₀ hE₀ hload
    obtain ⟨Et, Eb, ℓ, rfl, htTm₀, hbTm₀, _⟩ := hE₀.lam_of_load hload₀
    have e1 : Heap.Extends h h₁ := hnil₁ ▸ Heap.Extends.snoc _ _
    have e2 := ht.heap_extends
    have e3 : Heap.Extends h₂ h₃ := hnil₂ ▸ Heap.Extends.snoc _ _
    have hdownT : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) _ n → ctx.nP + k + n < 4294967296 :=
      fun n hdn => by
        have := hdepBnd (n + 1) (tmExact_heapDescent_child ext₀ hE₀ hload (List.mem_cons_self) hdn)
        omega
    have hdownB : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) _ n → ctx.nP + (k + 1) + n < 4294967296 :=
      fun n hdn => by
        have := hdepBnd (n + 1) (tmExact_heapDescent_child ext₀ hE₀ hload
          (List.mem_cons_of_mem _ List.mem_cons_self) hdn)
        omega
    have hnil1 : RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (ctx.nP + k)) h₁ []
        (.ptr (.enum kexprListEnum) h.length) := .nil (by rw [hnil₁]; simp [kexprListEnum])
    have htRes := iht hdep hdownT (hext.trans e1) (ext₀.trans e1) htTm₀ hnil1 (fun _ hx => nomatch hx)
    rw [hdep] at hinc
    have hdep' := Decl.evalBinOp_add_one (ctx.nP + k) hinc
    have hnil2 : RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (ctx.nP + (k + 1))) h₃ []
        (.ptr (.enum kexprListEnum) h₂.length) := .nil (by rw [hnil₂]; simp [kexprListEnum])
    have hbRes := ihb (by simpa [Nat.add_assoc] using hdep') hdownB
      (hext.trans (e1.trans (e2.trans e3))) (ext₀.trans (e1.trans (e2.trans e3)))
      (by simpa [Nat.add_assoc] using hbTm₀) hnil2 (fun _ hx => nomatch hx)
    have hhead : ((instListAt (nestPhs ctx.nP) k
        ((Expr.lam Et Eb (bmeta ℓ)).instantiateLevelParams lps (ctx.lps.map .param))).replaceApps
        (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).nestOcc ctx.names 0 0 = false := by
      simp only [Expr.instantiateLevelParams, instListAt_lam, Expr.replaceApps, Expr.nestOcc,
        Bool.or_eq_false_iff]
      exact ⟨by simpa [Expr.mkAppN] using htRes, by simpa [Expr.mkAppN] using hbRes⟩
    exact nestOcc_zero_replaceApps_mkAppN hhead fun x hx => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx; exact hAs A hA
  | @forallE _ _ _ _ _ _ _ h h₁ h₂ h₃ _ hload hnil₁ ht hinc hnil₂ hb iht ihb =>
    intro k E As hdep hdepBnd hext ext₀ hE₀ _ hAs
    have hload₀ := tmExact_load_down ext₀ hE₀ hload
    obtain ⟨Et, Eb, ℓ, rfl, htTm₀, hbTm₀, _⟩ := hE₀.forallE_of_load hload₀
    have e1 : Heap.Extends h h₁ := hnil₁ ▸ Heap.Extends.snoc _ _
    have e2 := ht.heap_extends
    have e3 : Heap.Extends h₂ h₃ := hnil₂ ▸ Heap.Extends.snoc _ _
    have hdownT : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) _ n → ctx.nP + k + n < 4294967296 :=
      fun n hdn => by
        have := hdepBnd (n + 1) (tmExact_heapDescent_child ext₀ hE₀ hload (List.mem_cons_self) hdn)
        omega
    have hdownB : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) _ n → ctx.nP + (k + 1) + n < 4294967296 :=
      fun n hdn => by
        have := hdepBnd (n + 1) (tmExact_heapDescent_child ext₀ hE₀ hload
          (List.mem_cons_of_mem _ List.mem_cons_self) hdn)
        omega
    have hnil1 : RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (ctx.nP + k)) h₁ []
        (.ptr (.enum kexprListEnum) h.length) := .nil (by rw [hnil₁]; simp [kexprListEnum])
    have htRes := iht hdep hdownT (hext.trans e1) (ext₀.trans e1) htTm₀ hnil1 (fun _ hx => nomatch hx)
    rw [hdep] at hinc
    have hdep' := Decl.evalBinOp_add_one (ctx.nP + k) hinc
    have hnil2 : RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (ctx.nP + (k + 1))) h₃ []
        (.ptr (.enum kexprListEnum) h₂.length) := .nil (by rw [hnil₂]; simp [kexprListEnum])
    have hbRes := ihb (by simpa [Nat.add_assoc] using hdep') hdownB
      (hext.trans (e1.trans (e2.trans e3))) (ext₀.trans (e1.trans (e2.trans e3)))
      (by simpa [Nat.add_assoc] using hbTm₀) hnil2 (fun _ hx => nomatch hx)
    have hhead : ((instListAt (nestPhs ctx.nP) k
        ((Expr.forallE Et Eb (bmeta ℓ)).instantiateLevelParams lps (ctx.lps.map .param))).replaceApps
        (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).nestOcc ctx.names 0 0 = false := by
      simp only [Expr.instantiateLevelParams, instListAt_forallE, Expr.replaceApps, Expr.nestOcc,
        Bool.or_eq_false_iff]
      exact ⟨by simpa [Expr.mkAppN] using htRes, by simpa [Expr.mkAppN] using hbRes⟩
    exact nestOcc_zero_replaceApps_mkAppN hhead fun x hx => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx; exact hAs A hA
  | @letE _ _ _ _ _ _ _ h h₁ h₂ h₃ h₄ h₅ _ hload hnil₁ ht hnil₂ hv hinc hnil₃ hb _ ihv ihb =>
    intro k E As hdep hdepBnd hext ext₀ hE₀ _ hAs
    have hload₀ := tmExact_load_down ext₀ hE₀ hload
    obtain ⟨Et, Ev, Eb, rfl, _, hvTm₀, hbTm₀⟩ := hE₀.letE_of_load hload₀
    have e1 : Heap.Extends h h₁ := hnil₁ ▸ Heap.Extends.snoc _ _
    have e2 := ht.heap_extends
    have e3 : Heap.Extends h₂ h₃ := hnil₂ ▸ Heap.Extends.snoc _ _
    have e4 := hv.heap_extends
    have e5 : Heap.Extends h₄ h₅ := hnil₃ ▸ Heap.Extends.snoc _ _
    have hdownV : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) _ n → ctx.nP + k + n < 4294967296 :=
      fun n hdn => by
        have := hdepBnd (n + 1) (tmExact_heapDescent_child ext₀ hE₀ hload
          (List.mem_cons_of_mem _ List.mem_cons_self) hdn)
        omega
    have hdownB : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) _ n → ctx.nP + (k + 1) + n < 4294967296 :=
      fun n hdn => by
        have := hdepBnd (n + 1) (tmExact_heapDescent_child ext₀ hE₀ hload
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdn)
        omega
    have hnil2 : RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (ctx.nP + k)) h₃ []
        (.ptr (.enum kexprListEnum) h₂.length) := .nil (by rw [hnil₂]; simp [kexprListEnum])
    have hvRes := ihv hdep hdownV (hext.trans (e1.trans (e2.trans e3)))
      (ext₀.trans (e1.trans (e2.trans e3))) hvTm₀ hnil2 (fun _ hx => nomatch hx)
    rw [hdep] at hinc
    have hdep' := Decl.evalBinOp_add_one (ctx.nP + k) hinc
    have hnil3 : RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (ctx.nP + (k + 1))) h₅ []
        (.ptr (.enum kexprListEnum) h₄.length) := .nil (by rw [hnil₃]; simp [kexprListEnum])
    have hbRes := ihb (by simpa [Nat.add_assoc] using hdep') hdownB
      (hext.trans (e1.trans (e2.trans (e3.trans (e4.trans e5)))))
      (ext₀.trans (e1.trans (e2.trans (e3.trans (e4.trans e5)))))
      (by simpa [Nat.add_assoc] using hbTm₀) hnil3 (fun _ hx => nomatch hx)
    have hhead : ((instListAt (nestPhs ctx.nP) k
        ((Core.instShift Ev 0 Eb).instantiateLevelParams lps (ctx.lps.map .param))).replaceApps
        (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).nestOcc ctx.names 0 0 = false := by
      have hlift : ∀ (x : KExpr) (n c : Nat),
          (x.liftLooseBVars n c).instantiateLevelParams lps (ctx.lps.map .param) =
            (x.instantiateLevelParams lps (ctx.lps.map .param)).liftLooseBVars n c := by
        intro x
        induction x with
        | bvar j => intro n c; simp only [Expr.liftLooseBVars, Expr.instantiateLevelParams]; split <;> rfl
        | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _; rfl
        | app f a ihf iha => intro n c; simp [Expr.liftLooseBVars, Expr.instantiateLevelParams, ihf, iha]
        | lam t b _ iht ihb => intro n c; simp [Expr.liftLooseBVars, Expr.instantiateLevelParams, iht, ihb]
        | forallE t b _ iht ihb => intro n c; simp [Expr.liftLooseBVars, Expr.instantiateLevelParams, iht, ihb]
        | letE t u b _ iht ihu ihb => intro n c; simp [Expr.liftLooseBVars, Expr.instantiateLevelParams, iht, ihu, ihb]
        | proj _ _ s ihs => intro n c; simp [Expr.liftLooseBVars, Expr.instantiateLevelParams, ihs]
      have hinstL : ∀ (x v : KExpr) (c : Nat),
          (x.instantiate1Lift v c).instantiateLevelParams lps (ctx.lps.map .param) =
            (x.instantiateLevelParams lps (ctx.lps.map .param)).instantiate1Lift
              (v.instantiateLevelParams lps (ctx.lps.map .param)) c := by
        intro x v
        induction x with
        | bvar j =>
          intro c
          simp only [Expr.instantiate1Lift, Expr.instantiateLevelParams]
          split
          · exact hlift v c 0
          · split <;> rfl
        | fvar _ _ | sort _ | const _ _ | lit _ => intro _; rfl
        | app f a ihf iha => intro c; simp [Expr.instantiate1Lift, Expr.instantiateLevelParams, ihf, iha]
        | lam t b _ iht ihb => intro c; simp [Expr.instantiate1Lift, Expr.instantiateLevelParams, iht, ihb]
        | forallE t b _ iht ihb => intro c; simp [Expr.instantiate1Lift, Expr.instantiateLevelParams, iht, ihb]
        | letE t u b _ iht ihu ihb => intro c; simp [Expr.instantiate1Lift, Expr.instantiateLevelParams, iht, ihu, ihb]
        | proj _ _ s ihs => intro c; simp [Expr.instantiate1Lift, Expr.instantiateLevelParams, ihs]
      rw [Core.instShift, hinstL, instListAt_instantiate1Lift (nestPhs ctx.nP) hclosedPhs]
      exact nestOcc_zero_replaceApps_instantiate1Lift (by simpa [Expr.mkAppN] using hvRes)
        _ 0 (by simpa [Expr.mkAppN] using hbRes)
    exact nestOcc_zero_replaceApps_mkAppN hhead fun x hx => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx; exact hAs A hA
  | @proj _ _ _ _ _ _ h h₁ _ hload hnil hx ihx =>
    intro k E As hdep hdepBnd hext ext₀ hE₀ _ hAs
    have hload₀ := tmExact_load_down ext₀ hE₀ hload
    obtain ⟨s, i, Ex, rfl, rfl, _, hxTm₀⟩ := hE₀.proj_of_load hload₀
    have e1 : Heap.Extends h h₁ := hnil ▸ Heap.Extends.snoc _ _
    have hdownX : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) _ n → ctx.nP + k + n < 4294967296 :=
      fun n hdn => by
        have := hdepBnd (n + 1) (tmExact_heapDescent_child ext₀ hE₀ hload
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdn)
        omega
    have hnil1 : RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (ctx.nP + k)) h₁ []
        (.ptr (.enum kexprListEnum) h.length) := .nil (by rw [hnil]; simp [kexprListEnum])
    have hxRes := ihx hdep hdownX (hext.trans e1) (ext₀.trans e1) hxTm₀ hnil1 (fun _ hx => nomatch hx)
    have hhead : ((instListAt (nestPhs ctx.nP) k
        ((Expr.proj (cS.κ (ixAddr s)) (ZMod.val i) Ex).instantiateLevelParams lps (ctx.lps.map .param))).replaceApps
        (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).nestOcc ctx.names 0 0 = false := by
      simpa [Expr.instantiateLevelParams, instListAt_proj, Expr.replaceApps, Expr.nestOcc, Expr.mkAppN]
        using hxRes
    exact nestOcc_zero_replaceApps_mkAppN hhead fun x hx => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx; exact hAs A hA

/-- The first `m` nodes of `p` in heap `h₀` are syntactic `KExprNode::Forall` constructors
(no leading `Let` nodes before the `m` parameter binders). -/
inductive LeadingForalls (h₀ : Heap F) : Nat → SV → Prop where
  | zero {p} : LeadingForalls h₀ 0 p
  | succ {m p dom body bi}
      (hld : loadValue h₀ p = .ok (.construct kexprEnum "Forall" [dom, body, bi]))
      (hrest : LeadingForalls h₀ m body) :
      LeadingForalls h₀ (m + 1) p

theorem leadingForalls_of_noLetHeap {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h₀ : Heap F} :
    ∀ (m : Nat) {k : Nat} {E body : KExpr} {bs : List (KExpr × BinderMeta)} {p : SV},
      E.stripPis m = some (bs, body) →
      Decl.TmExact κ d Γ h₀ k E p →
      NoLetHeap h₀ p →
      LeadingForalls h₀ m p
  | 0, _, _, _, _, _, _, _, _ => .zero
  | m + 1, k, E, body, bs, p, hstrip, hE, hno => by
    cases hE with
    | @forallE _ _ domP bodyP biP _ _ _ cell ht hb _ =>
      have hld : loadValue h₀ (.ptr (.enum kexprEnum) _) =
          .ok (.construct kexprEnum "Forall" [domP, bodyP, biP]) := Core.loadValue_enum_cell cell
      simp only [Expr.stripPis] at hstrip
      obtain ⟨⟨rest, tail⟩, hrest, _⟩ := Option.map_eq_some_iff.mp hstrip
      have hnoB : NoLetHeap h₀ bodyP := by
        cases hno with
        | forallE hld' _ hnb =>
          rw [hld] at hld'
          injection hld' with hv; injection hv with _ _ hxs
          simp only [List.cons.injEq, and_true] at hxs
          rw [hxs.2.1]; exact hnb
        | bvar hld' | srt hld' | const hld' | app hld' _ _ | lam hld' _ _
        | lit hld' | proj hld' _ =>
          rw [hld] at hld'; simp at hld'
      exact .succ hld (leadingForalls_of_noLetHeap m hrest hb hnoB)
    | letE cell _ _ _ =>
      have hld := Core.loadValue_enum_cell cell
      cases hno with
      | bvar hld' | srt hld' | const hld' | app hld' _ _ | lam hld' _ _
      | forallE hld' _ _ | lit hld' | proj hld' _ =>
        rw [hld] at hld'; simp at hld'
    | bvarLocal _ _ _ | bvarFree _ _ _ _ | sort _ _ | const _ _ _
    | app _ _ _ | lam _ _ _ _ | litNat _ _ _ | litStr _ _ _ | proj _ _ _ =>
      simp [Expr.stripPis] at hstrip

/-- Peels `m` leading `Forall` binders along `UniformOccsTrace` (from `depth = d` to `depth = d + m`)
for a term represented by `Decl.TmExact` whose first `m` binders are syntactic `Forall`s. -/
private theorem uniformOccs_peel_foralls
    {cS : Core.ScopedCtx} {Γ : Nat → KExpr} {members nl np : SV} {h₀ : Heap F} :
    ∀ (m d : Nat) {E body : KExpr} {bs : List (KExpr × BinderMeta)}
      {argsV eV : SV} {h h' : Heap F},
      E.stripPis m = some (bs, body) →
      LeadingForalls h₀ m eV →
      Heap.Extends h₀ h →
      Decl.TmExact cS.κ 0 Γ h₀ d E eV →
      (∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) eV n → d + n < 4294967296) →
      RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · d) h [] argsV →
      UniformOccsTrace members nl np (.field (d : F)) argsV eV h h' →
      ∃ bodyV argsB hB hB',
        Heap.Extends h hB ∧
        Heap.Extends h₀ hB ∧
        Decl.TmExact cS.κ 0 Γ h₀ (d + m) body bodyV ∧
        (∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) bodyV n → d + m + n < 4294967296) ∧
        RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (d + m)) hB [] argsB ∧
        UniformOccsTrace members nl np (.field ((d + m : Nat) : F)) argsB bodyV hB hB'
  | 0, d, E, body, bs, argsV, eV, h, h', hstrip, _, ext₀, hE₀, hdepBnd, hargs, tr => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hstrip
    obtain ⟨_, rfl⟩ := hstrip
    exact ⟨eV, argsV, h, h', Heap.Extends.refl h, ext₀, by simpa using hE₀, by simpa using hdepBnd,
      by simpa using hargs, by simpa using tr⟩
  | m + 1, d, E, body, bs, argsV, eV, h, h', hstrip, hlead, ext₀, hE₀, hdepBnd, _, tr => by
    cases hlead with
    | @succ _ _ domP bodyP biP hld₀ hleadB =>
      have hldH : loadValue h eV = .ok (.construct kexprEnum "Forall" [domP, bodyP, biP]) := by
        cases hE₀ with
        | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ | const cell _ _
        | app cell _ _ | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _
        | litNat cell _ _ | litStr cell _ _ | proj cell _ _ =>
          rw [Core.loadValue_enum_cell cell] at hld₀
          rw [Core.loadValue_enum_cell (ext₀.getElem?_eq cell)]
          exact hld₀
      cases tr with
      | @forallE _ _ _ _ _ _ _ _ h₁ h₂ h₃ _ hload hnil₁ ht hinc hnil₂ hb =>
        rw [hldH] at hload
        injection hload with hv; injection hv with _ _ hxs
        simp only [List.cons.injEq, and_true] at hxs
        obtain ⟨rfl, rfl, rfl⟩ := hxs
        obtain ⟨Et, Eb, ℓ, rfl, _, hbTm₀, _⟩ := hE₀.forallE_of_load hld₀
        simp only [Expr.stripPis] at hstrip
        obtain ⟨⟨rest, tail⟩, hrest, hprod⟩ := Option.map_eq_some_iff.mp hstrip
        obtain ⟨_, rfl⟩ := Prod.mk.inj hprod
        have e1 : Heap.Extends h h₁ := hnil₁ ▸ Heap.Extends.snoc _ _
        have e2 := ht.heap_extends
        have e3 : Heap.Extends h₂ h₃ := hnil₂ ▸ Heap.Extends.snoc _ _
        have eAll := e1.trans (e2.trans e3)
        have hdep' := Decl.evalBinOp_add_one d hinc
        rw [hdep'] at hb
        have hdownB : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) bodyP n → (d + 1) + n < 4294967296 :=
          fun n hdn => by
            have := hdepBnd (n + 1) (tmExact_heapDescent_child ext₀ hE₀ hldH
              (List.mem_cons_of_mem _ List.mem_cons_self) hdn)
            omega
        have hnilRep : RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (d + 1)) h₃ []
            (.ptr (.enum kexprListEnum) h₂.length) := .nil (by rw [hnil₂]; simp [kexprListEnum])
        obtain ⟨bodyV, argsB, hB, hB', eB, eB₀, hbodyTm, hdownBody, hargsB, trB⟩ :=
          uniformOccs_peel_foralls m (d + 1) hrest hleadB (ext₀.trans eAll) hbTm₀ hdownB hnilRep hb
        refine ⟨bodyV, argsB, hB, hB', eAll.trans eB, eB₀, ?_, ?_, ?_, ?_⟩
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbodyTm
        · intro n hdn
          have := hdownBody n hdn
          omega
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hargsB
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using trB
      | bvar hload | srt hload | lit hload | constOther hload _ | constMember hload _ _ _ _ _
      | app hload _ _ _ _ | lam hload _ _ _ _ _ | letE hload _ _ _ _ _ _ _ | proj hload _ _ =>
        rw [hldH] at hload; simp at hload

private theorem stripPis_instantiateLevelParams (lps : List LevelParam) (us : List Level) :
    ∀ (n : Nat) (e : Expr .anon),
      (e.instantiateLevelParams lps us).stripPis n =
        (e.stripPis n).map fun (bs, body) =>
          (bs.map (fun (d, bm) => (d.instantiateLevelParams lps us, { bm with pw := Level.substPW lps us bm.pw })),
           body.instantiateLevelParams lps us)
  | 0, _ => rfl
  | n + 1, .forallE d b bm => by
    simp only [Expr.instantiateLevelParams, Expr.stripPis, stripPis_instantiateLevelParams lps us n b]
    cases b.stripPis n with
    | none => rfl
    | some p => rfl
  | _ + 1, .bvar _ | _ + 1, .fvar _ _ | _ + 1, .sort _ | _ + 1, .const _ _
  | _ + 1, .app _ _ | _ + 1, .lam _ _ _ | _ + 1, .letE _ _ _ _
  | _ + 1, .lit _ | _ + 1, .proj _ _ _ => rfl

/-- **Obligation 1A (3E — unconditional crest uniformity)**:
from `UniformOccsTrace` at `depth = 0`, `Decl.TmExact` of `cv.type`, and `LeadingForalls h₀ ctx.nP eV`
(which holds either from `NoLetHeap` or from `KernelCheck::peel_n_foralls`), every canonical crest
`crest` returned by `nestRootCanon ctx cv` has `crest.nestOcc ctx.names 0 0 = false`. -/
theorem uniformOccs_nestRootCanon_occ_false
    {cS : Core.ScopedCtx} {ctx : NestCtx .anon} {Γ : Nat → KExpr}
    {cv : ConstantVal .anon}
    {memberAddrs : List Bytes.Address} {members nilV eV : SV} {hStart h₀ h h' : Heap F}
    (hlps : cv.levelParams = List.range cv.levelParams.length)
    (hlpsLen : ctx.lps.length = cv.levelParams.length)
    (hnl_lt : cv.levelParams.length < 4294967296)
    (hnP_lt : ctx.nP < 144115188075855872)
    (hcover : ∀ a : Bytes.Address, cS.κ (ixAddr a) ∈ ctx.names →
      ∃ b ∈ memberAddrs, ixAddr b = ixAddr a)
    (hmembers : ∀ h₁, Heap.Extends hStart h₁ →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h₁ memberAddrs members)
    (hlvlsBnd : ∀ {pus r₁ : SV} {h₂ h₃ : Heap F},
      Observed "KernelCheck::assert_lvls_are_params"
        [pus, .field (cv.levelParams.length : F), .field 0] h₂ r₁ h₃ →
      ∃ cs, ObsFn Obs.W "KernelCheck::assert_lvls_are_params"
        [pus, .field (cv.levelParams.length : F), .field 0] h₂ r₁ h₃ cs ∧
        IxVM.Consistency.Bounded cs)
    (hext : Heap.Extends hStart h)
    (ext₀ : Heap.Extends h₀ h)
    (hE₀ : Decl.TmExact cS.κ 0 Γ h₀ 0 cv.type eV)
    (hlead : LeadingForalls h₀ ctx.nP eV)
    (hdepBnd : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) eV n → n < 4294967296)
    (hnilRep : RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · 0) h [] nilV)
    (tr : UniformOccsTrace members (.field (cv.levelParams.length : F)) (.field (ctx.nP : F))
      (.field 0) nilV eV h h') :
    ∀ crest, nestRootCanon ctx cv = some crest → crest.nestOcc ctx.names 0 0 = false := by
  intro crest hcrest
  unfold nestRootCanon nestCanonCrest at hcrest
  obtain ⟨out, hout, rfl⟩ := Option.map_eq_some_iff.mp hcrest
  have hstripInst : ∃ bs body,
      (cv.type.instantiateLevelParams cv.levelParams (ctx.lps.map .param)).stripPis ctx.nP =
        some (bs, body) ∧
      out = instListAt (nestPhs ctx.nP) 0 body := by
    have hphFvar : ∀ v ∈ (nestPhs (md := .anon) ctx.nP), ∃ i t, v = .fvar i t := by
      intro v hv; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv; exact ⟨i, _, rfl⟩
    have hlenPhs : (nestPhs (md := .anon) ctx.nP).length = ctx.nP := by simp [nestPhs]
    have hgo : ∀ (vs : List (Expr .anon)) (e o : Expr .anon),
        (∀ v ∈ vs, ∃ i t, v = .fvar i t) →
        instPisWith vs e = some o →
        ∃ bs body, e.stripPis vs.length = some (bs, body) ∧ o = instListAt vs 0 body := by
      intro vs
      induction vs with
      | nil =>
        intro e o _ ho
        simp only [instPisWith, Option.some.injEq] at ho
        exact ⟨[], e, rfl, ho.symm⟩
      | cons v vs ih =>
        intro e o hvs ho
        cases e with
        | forallE d b bm =>
          simp only [instPisWith] at ho
          obtain ⟨bs', body', hstrip', rfl⟩ := ih _ o (fun w hw => hvs w (List.mem_cons_of_mem _ hw)) ho
          obtain ⟨i, t, hv⟩ := hvs v List.mem_cons_self
          have hpull : ∀ (m : Nat) (x : Expr .anon) (k : Nat) (bs1 : List (Expr .anon × BinderMeta)) (r1 : Expr .anon),
              (x.instantiate1 (.fvar i t) k).stripPis m = some (bs1, r1) →
              ∃ bs0 r0, x.stripPis m = some (bs0, r0) ∧ r1 = r0.instantiate1 (.fvar i t) (k + m) := by
            intro m
            induction m with
            | zero =>
              intro x k bs1 r1 hs
              simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
              exact ⟨[], x, rfl, hs.2.symm⟩
            | succ m ihm =>
              intro x k bs1 r1 hs
              cases x with
              | bvar j =>
                simp only [Expr.instantiate1] at hs
                split at hs <;> (try split at hs) <;> simp [Expr.stripPis] at hs
              | forallE d1 b1 bm1 =>
                simp only [Expr.instantiate1, Expr.stripPis] at hs
                obtain ⟨⟨bs1', r1'⟩, hs', hp'⟩ := Option.map_eq_some_iff.mp hs
                obtain ⟨_, rfl⟩ := Prod.mk.inj hp'
                obtain ⟨bs0, r0, hs0, hr0⟩ := ihm b1 (k + 1) bs1' r1' hs'
                refine ⟨(d1, bm1) :: bs0, r0, by simp [Expr.stripPis, hs0], ?_⟩
                rw [hr0, show k + 1 + m = k + (m + 1) by omega]
              | _ => simp [Expr.instantiate1, Expr.stripPis] at hs
          rw [hv] at hstrip'
          obtain ⟨bs0, body0, hstrip0, rfl⟩ := hpull vs.length b 0 bs' body' hstrip'
          refine ⟨(d, bm) :: bs0, body0, by simp [Expr.stripPis, hstrip0], ?_⟩
          simp only [instListAt, hv, Nat.zero_add]
        | _ => simp [instPisWith] at ho
    obtain ⟨bs, body, hst, ho⟩ := hgo (nestPhs ctx.nP) _ out hphFvar hout
    rw [hlenPhs] at hst
    exact ⟨bs, body, hst, ho⟩
  obtain ⟨bsI, bodyI, hstripI, rfl⟩ := hstripInst
  rw [stripPis_instantiateLevelParams] at hstripI
  obtain ⟨⟨bs, body⟩, hstrip, hp⟩ := Option.map_eq_some_iff.mp hstripI
  obtain ⟨_, rfl⟩ := Prod.mk.inj hp
  have hdep0 : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) eV n → 0 + n < 4294967296 :=
    fun n hdn => by simpa using hdepBnd n hdn
  obtain ⟨bodyV, argsB, hB, hB', eB, eB₀, hbodyTm, hdownBody, hargsB, trB⟩ :=
    uniformOccs_peel_foralls ctx.nP 0 hstrip hlead ext₀ hE₀ hdep0 hnilRep
      (by simpa using tr)
  have hres := uniformOccs_body_replaceApps_occ_false (ctx := ctx) (cS := cS) (Γ := Γ)
    hlps hlpsLen hnl_lt hnP_lt hcover hmembers hlvlsBnd trB (k := 0) (E := body) (As := [])
    (by simp)
    (fun n hdn => by simpa using hdownBody n hdn)
    (hext.trans eB) eB₀ (by simpa using hbodyTm) (by simpa using hargsB)
    (fun _ hx => nomatch hx)
  simpa [Expr.mkAppN] using hres

/-- Upper bound `b` on the nesting depth of heap binders (`Lam`, `Forall`, `Let`) reachable
from `p` in heap `h₀`. -/
inductive HeapBinderDepthLt (h₀ : Heap F) : Nat → SV → Prop where
  | bvar {b p i} : loadValue h₀ p = .ok (.construct kexprEnum "BVar" [i]) → HeapBinderDepthLt h₀ b p
  | sort {b p u} : loadValue h₀ p = .ok (.construct kexprEnum "Sort" [u]) → HeapBinderDepthLt h₀ b p
  | const {b p c ls} : loadValue h₀ p = .ok (.construct kexprEnum "Const" [c, ls]) → HeapBinderDepthLt h₀ b p
  | litNat {b p n} : loadValue h₀ p = .ok (.construct kexprEnum "LitNat" [n]) → HeapBinderDepthLt h₀ b p
  | litStr {b p s} : loadValue h₀ p = .ok (.construct kexprEnum "LitStr" [s]) → HeapBinderDepthLt h₀ b p
  | app {b p f a} : loadValue h₀ p = .ok (.construct kexprEnum "App" [f, a]) →
      HeapBinderDepthLt h₀ b f → HeapBinderDepthLt h₀ b a → HeapBinderDepthLt h₀ b p
  | proj {b p s i x} : loadValue h₀ p = .ok (.construct kexprEnum "Proj" [s, i, x]) →
      HeapBinderDepthLt h₀ b x → HeapBinderDepthLt h₀ b p
  | lam {b p t body bi} : loadValue h₀ p = .ok (.construct kexprEnum "Lam" [t, body, bi]) →
      HeapBinderDepthLt h₀ b t → 1 < b → HeapBinderDepthLt h₀ (b - 1) body → HeapBinderDepthLt h₀ b p
  | forallE {b p t body bi} : loadValue h₀ p = .ok (.construct kexprEnum "Forall" [t, body, bi]) →
      HeapBinderDepthLt h₀ b t → 1 < b → HeapBinderDepthLt h₀ (b - 1) body → HeapBinderDepthLt h₀ b p
  | letE {b p t v body} : loadValue h₀ p = .ok (.construct kexprEnum "Let" [t, v, body]) →
      HeapBinderDepthLt h₀ b v → 1 < b → HeapBinderDepthLt h₀ (b - 1) body → HeapBinderDepthLt h₀ b p

/-- `exprMentionsAny` is invariant under `liftLooseBVars`. -/
private theorem exprMentionsAny_liftLooseBVars (names : List (Key .anon)) :
    ∀ (e : Expr .anon) (c d : Nat),
      exprMentionsAny names (e.liftLooseBVars c d) = exprMentionsAny names e
  | .bvar _, _, _ | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => by
    simp [Expr.liftLooseBVars, exprMentionsAny]
    try split <;> rfl
  | .app f a, c, d => by
    simp [Expr.liftLooseBVars, exprMentionsAny, exprMentionsAny_liftLooseBVars names f,
      exprMentionsAny_liftLooseBVars names a]
  | .lam t b _, c, d => by
    simp [Expr.liftLooseBVars, exprMentionsAny, exprMentionsAny_liftLooseBVars names t,
      exprMentionsAny_liftLooseBVars names b]
  | .forallE t b _, c, d => by
    simp [Expr.liftLooseBVars, exprMentionsAny, exprMentionsAny_liftLooseBVars names t,
      exprMentionsAny_liftLooseBVars names b]
  | .letE t v b _, c, d => by
    simp [Expr.liftLooseBVars, exprMentionsAny, exprMentionsAny_liftLooseBVars names t,
      exprMentionsAny_liftLooseBVars names v, exprMentionsAny_liftLooseBVars names b]
  | .proj _ _ s, c, d => by
    simp [Expr.liftLooseBVars, exprMentionsAny, exprMentionsAny_liftLooseBVars names s]

/-- `exprMentionsAny = false` is preserved by `instantiate1Lift`. -/
private theorem exprMentionsAny_instantiate1Lift {names : List (Key .anon)} {v : Expr .anon}
    (hv : exprMentionsAny names v = false) :
    ∀ (e : Expr .anon) (k : Nat),
      exprMentionsAny names e = false →
      exprMentionsAny names (e.instantiate1Lift v k) = false
  | .bvar i, k, _ => by
    simp only [Expr.instantiate1Lift]
    split
    · rw [exprMentionsAny_liftLooseBVars]; exact hv
    · split <;> rfl
  | .fvar _ _, _, _ | .sort _, _, _ | .lit _, _, _ => rfl
  | .const _ _, _, h => h
  | .app f a, k, h => by
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1Lift, exprMentionsAny, Bool.or_eq_false_iff]
    exact ⟨exprMentionsAny_instantiate1Lift hv f k h.1, exprMentionsAny_instantiate1Lift hv a k h.2⟩
  | .lam t b _, k, h => by
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1Lift, exprMentionsAny, Bool.or_eq_false_iff]
    exact ⟨exprMentionsAny_instantiate1Lift hv t k h.1,
      exprMentionsAny_instantiate1Lift hv b (k + 1) h.2⟩
  | .forallE t b _, k, h => by
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1Lift, exprMentionsAny, Bool.or_eq_false_iff]
    exact ⟨exprMentionsAny_instantiate1Lift hv t k h.1,
      exprMentionsAny_instantiate1Lift hv b (k + 1) h.2⟩
  | .letE t v' b _, k, h => by
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1Lift, exprMentionsAny, Bool.or_eq_false_iff]
    exact ⟨⟨exprMentionsAny_instantiate1Lift hv t k h.1.1,
      exprMentionsAny_instantiate1Lift hv v' k h.1.2⟩,
      exprMentionsAny_instantiate1Lift hv b (k + 1) h.2⟩
  | .proj _ _ s, k, h => exprMentionsAny_instantiate1Lift hv s k h

/-- `nestOcc names lo hi e = false` whenever `exprMentionsAny names e = false` and `e.hasFvar = false`. -/
theorem nestOcc_false_of_mentionsAny_false_and_hasFvar_false {names : List (Key .anon)}
    {lo hi : Nat} :
    ∀ {e : Expr .anon},
      exprMentionsAny names e = false →
      e.hasFvar = false →
      e.nestOcc names lo hi = false := by
  intro e
  induction e with
  | bvar _ | sort _ | lit _ => intro _ _; rfl
  | fvar _ _ => intro _ hfv; simp [Expr.hasFvar] at hfv
  | const _ _ => intro hm _; exact hm
  | app f a ihf iha =>
    intro hm hfv
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hm
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨ihf hm.1 hfv.1, iha hm.2 hfv.2⟩
  | lam t b _ iht ihb =>
    intro hm hfv
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hm
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨iht hm.1 hfv.1, ihb hm.2 hfv.2⟩
  | forallE t b _ iht ihb =>
    intro hm hfv
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hm
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨iht hm.1 hfv.1, ihb hm.2 hfv.2⟩
  | letE t v b _ iht ihv ihb =>
    intro hm hfv
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hm
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨⟨iht hm.1.1 hfv.1.1, ihv hm.1.2 hfv.1.2⟩, ihb hm.2 hfv.2⟩
  | proj _ _ s ihs =>
    intro hm hfv
    exact ihs hm hfv

/-- No member constant occurs in a term checked by `UniformOccsTrace` whenever the traversal
depth stays strictly below `ctx.nP` (`HeapBinderDepthLt h₀ (ctx.nP - depth) eV`). -/
private theorem uniformOccs_sub_free_of_lt_nP
    {cS : Core.ScopedCtx} {ctx : NestCtx .anon} {Γ : Nat → KExpr}
    {memberAddrs : List Bytes.Address} {members nlV : SV} {hStart h₀ : Heap F}
    (hnP_lt : ctx.nP < 4294967296)
    (hcover : ∀ a : Bytes.Address, cS.κ (ixAddr a) ∈ ctx.names →
      ∃ b ∈ memberAddrs, ixAddr b = ixAddr a)
    (hmembers : ∀ h₁, Heap.Extends hStart h₁ →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h₁ memberAddrs members)
    {depthV argsV eV : SV} {h h' : Heap F}
    (tr : UniformOccsTrace members nlV (.field (ctx.nP : F)) depthV argsV eV h h') :
    ∀ {d : Nat} {E : KExpr},
      depthV = .field (d : F) →
      d < ctx.nP →
      HeapBinderDepthLt h₀ (ctx.nP - d) eV →
      Heap.Extends hStart h →
      Heap.Extends h₀ h →
      Decl.TmExact cS.κ 0 Γ h₀ d E eV →
      exprMentionsAny ctx.names E = false := by
  induction tr with
  | bvar hload =>
    intro d E _ _ _ _ ext₀ hE₀
    obtain ⟨_, rfl, _, hcases⟩ := (hE₀.mono ext₀).bvar_of_load hload
    rcases hcases with ⟨_, rfl⟩ | ⟨_, hd, _⟩
    · rfl
    · omega
  | srt hload =>
    intro d E _ _ _ _ ext₀ hE₀
    obtain ⟨_, rfl, _⟩ := (hE₀.mono ext₀).sort_of_load hload
    rfl
  | lit hload =>
    intro d E _ _ _ _ ext₀ hE₀
    cases hE₀.mono ext₀ with
    | litNat _ _ _ | litStr _ _ _ => rfl
    | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ | const cell _ _
    | app cell _ _ | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _
    | proj cell _ _ =>
      rw [Core.loadValue_enum_cell cell] at hload; simp at hload
  | constOther hload hnotMem =>
    intro d E _ _ _ hext ext₀ hE₀
    obtain ⟨a, ls, rfl, hnotIn⟩ :=
      uniformOccs_constOther_not_mem hcover (hmembers _ hext) (hE₀.mono ext₀) hload hnotMem
    simp only [exprMentionsAny]
    cases hc : ctx.names.contains (cS.κ (ixAddr a)) with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hc) hnotIn
  | constMember _ _ _ hge _ _ =>
    intro d E hdep hlt _ _ _ _
    subst hdep
    obtain ⟨_, ev_lt⟩ := hge
    obtain ⟨_, _, hiff, _, _⟩ := Lib.less_than_fields_field ev_lt
    have hmod : Aiur.Library.U32.Goldilocks.modulus = 18446744069414584321 := rfl
    have h1 : ZMod.val (d : F) = d := ZMod.val_natCast_of_lt (by omega)
    have h2 : ZMod.val (ctx.nP : F) = ctx.nP := ZMod.val_natCast_of_lt (by omega)
    have hnotLt : ¬ (ZMod.val (d : F) < ZMod.val (ctx.nP : F)) := by
      intro hlt'
      cases hiff.mpr hlt'
    omega
  | app hload hcons hf hnil ha ihf iha =>
    intro d E hdep hlt hbd hext ext₀ hE₀
    have hload₀ := tmExact_load_down ext₀ hE₀ hload
    obtain ⟨Ef, Ea, rfl, hfTm₀, haTm₀⟩ := hE₀.app_of_load hload₀
    cases hbd with
    | app hld' hbf hba =>
      rw [hload₀] at hld'; injection hld' with hv; injection hv with _ _ hxs
      simp only [List.cons.injEq, and_true] at hxs
      obtain ⟨rfl, rfl⟩ := hxs
      have e1 : Heap.Extends _ _ := hcons ▸ Heap.Extends.snoc _ _
      have e2 := hf.heap_extends
      have e3 : Heap.Extends _ _ := hnil ▸ Heap.Extends.snoc _ _
      simp only [exprMentionsAny, Bool.or_eq_false_iff]
      exact ⟨ihf hdep hlt hbf (hext.trans e1) (ext₀.trans e1) hfTm₀,
        iha hdep hlt hba (hext.trans (e1.trans (e2.trans e3)))
          (ext₀.trans (e1.trans (e2.trans e3))) haTm₀⟩
    | bvar hld' | sort hld' | const hld' | litNat hld' | litStr hld' | proj hld' _
    | lam hld' _ _ _ | forallE hld' _ _ _ | letE hld' _ _ _ =>
      rw [hload₀] at hld'; simp at hld'
  | @lam _ _ _ _ bV _ _ _ _ _ _ _ hload hnil₁ ht hinc hnil₂ hb iht ihb =>
    intro d E hdep hlt hbd hext ext₀ hE₀
    have hload₀ := tmExact_load_down ext₀ hE₀ hload
    obtain ⟨Et, Eb, ℓ, rfl, htTm₀, hbTm₀, _⟩ := hE₀.lam_of_load hload₀
    cases hbd with
    | lam hld' hbt hpos hbb =>
      rw [hload₀] at hld'; injection hld' with hv; injection hv with _ _ hxs
      simp only [List.cons.injEq, and_true] at hxs
      obtain ⟨rfl, rfl, rfl⟩ := hxs
      have e1 : Heap.Extends _ _ := hnil₁ ▸ Heap.Extends.snoc _ _
      have e2 := ht.heap_extends
      have e3 : Heap.Extends _ _ := hnil₂ ▸ Heap.Extends.snoc _ _
      rw [hdep] at hinc
      have hdep' := Decl.evalBinOp_add_one d hinc
      have hbdB : HeapBinderDepthLt h₀ (ctx.nP - (d + 1)) bV := by
        have : ctx.nP - (d + 1) = ctx.nP - d - 1 := by omega
        rw [this]; exact hbb
      simp only [exprMentionsAny, Bool.or_eq_false_iff]
      exact ⟨iht hdep hlt hbt (hext.trans e1) (ext₀.trans e1) htTm₀,
        ihb hdep' (by omega) hbdB (hext.trans (e1.trans (e2.trans e3)))
          (ext₀.trans (e1.trans (e2.trans e3))) hbTm₀⟩
    | bvar hld' | sort hld' | const hld' | litNat hld' | litStr hld' | app hld' _ _
    | proj hld' _ | forallE hld' _ _ _ | letE hld' _ _ _ =>
      rw [hload₀] at hld'; simp at hld'
  | @forallE _ _ _ _ bV _ _ _ _ _ _ _ hload hnil₁ ht hinc hnil₂ hb iht ihb =>
    intro d E hdep hlt hbd hext ext₀ hE₀
    have hload₀ := tmExact_load_down ext₀ hE₀ hload
    obtain ⟨Et, Eb, ℓ, rfl, htTm₀, hbTm₀, _⟩ := hE₀.forallE_of_load hload₀
    cases hbd with
    | forallE hld' hbt hpos hbb =>
      rw [hload₀] at hld'; injection hld' with hv; injection hv with _ _ hxs
      simp only [List.cons.injEq, and_true] at hxs
      obtain ⟨rfl, rfl, rfl⟩ := hxs
      have e1 : Heap.Extends _ _ := hnil₁ ▸ Heap.Extends.snoc _ _
      have e2 := ht.heap_extends
      have e3 : Heap.Extends _ _ := hnil₂ ▸ Heap.Extends.snoc _ _
      rw [hdep] at hinc
      have hdep' := Decl.evalBinOp_add_one d hinc
      have hbdB : HeapBinderDepthLt h₀ (ctx.nP - (d + 1)) bV := by
        have : ctx.nP - (d + 1) = ctx.nP - d - 1 := by omega
        rw [this]; exact hbb
      simp only [exprMentionsAny, Bool.or_eq_false_iff]
      exact ⟨iht hdep hlt hbt (hext.trans e1) (ext₀.trans e1) htTm₀,
        ihb hdep' (by omega) hbdB (hext.trans (e1.trans (e2.trans e3)))
          (ext₀.trans (e1.trans (e2.trans e3))) hbTm₀⟩
    | bvar hld' | sort hld' | const hld' | litNat hld' | litStr hld' | app hld' _ _
    | proj hld' _ | lam hld' _ _ _ | letE hld' _ _ _ =>
      rw [hload₀] at hld'; simp at hld'
  | @letE _ _ _ _ _ bV _ _ _ _ _ _ _ _ hload hnil₁ ht hnil₂ hv hinc hnil₃ hb _ ihv ihb =>
    intro d E hdep hlt hbd hext ext₀ hE₀
    have hload₀ := tmExact_load_down ext₀ hE₀ hload
    obtain ⟨Et, Ev, Eb, rfl, _, hvTm₀, hbTm₀⟩ := hE₀.letE_of_load hload₀
    cases hbd with
    | letE hld' hbv hpos hbb =>
      rw [hload₀] at hld'; injection hld' with hv'; injection hv' with _ _ hxs
      simp only [List.cons.injEq, and_true] at hxs
      obtain ⟨rfl, rfl, rfl⟩ := hxs
      have e1 : Heap.Extends _ _ := hnil₁ ▸ Heap.Extends.snoc _ _
      have e2 := ht.heap_extends
      have e3 : Heap.Extends _ _ := hnil₂ ▸ Heap.Extends.snoc _ _
      have e4 := hv.heap_extends
      have e5 : Heap.Extends _ _ := hnil₃ ▸ Heap.Extends.snoc _ _
      rw [hdep] at hinc
      have hdep' := Decl.evalBinOp_add_one d hinc
      have hbdB : HeapBinderDepthLt h₀ (ctx.nP - (d + 1)) bV := by
        have : ctx.nP - (d + 1) = ctx.nP - d - 1 := by omega
        rw [this]; exact hbb
      have hvFree := ihv hdep hlt hbv (hext.trans (e1.trans (e2.trans e3)))
        (ext₀.trans (e1.trans (e2.trans e3))) hvTm₀
      have hbFree := ihb hdep' (by omega) hbdB
        (hext.trans (e1.trans (e2.trans (e3.trans (e4.trans e5)))))
        (ext₀.trans (e1.trans (e2.trans (e3.trans (e4.trans e5))))) hbTm₀
      exact exprMentionsAny_instantiate1Lift hvFree Eb 0 hbFree
    | bvar hld' | sort hld' | const hld' | litNat hld' | litStr hld' | app hld' _ _
    | proj hld' _ | lam hld' _ _ _ | forallE hld' _ _ _ =>
      rw [hload₀] at hld'; simp at hld'
  | proj hload hnil hx ihx =>
    intro d E hdep hlt hbd hext ext₀ hE₀
    have hload₀ := tmExact_load_down ext₀ hE₀ hload
    obtain ⟨_, _, Ex, _, rfl, _, hxTm₀⟩ := hE₀.proj_of_load hload₀
    cases hbd with
    | proj hld' hbx =>
      rw [hload₀] at hld'; injection hld' with hv; injection hv with _ _ hxs
      simp only [List.cons.injEq, and_true] at hxs
      obtain ⟨rfl, rfl, rfl⟩ := hxs
      have e1 : Heap.Extends _ _ := hnil ▸ Heap.Extends.snoc _ _
      exact ihx (E := Ex) hdep hlt hbx (hext.trans e1) (ext₀.trans e1) hxTm₀
    | bvar hld' | sort hld' | const hld' | litNat hld' | litStr hld' | app hld' _ _
    | lam hld' _ _ _ | forallE hld' _ _ _ | letE hld' _ _ _ =>
      rw [hload₀] at hld'; simp at hld'

/-- Leading `m` `Forall` parameter domains of `p` in heap `h₀` are syntactic `Forall`s whose
`i`-th domain has binder nesting depth strictly less than `m - i`. -/
inductive ShallowParamDomains (h₀ : Heap F) : Nat → SV → Prop where
  | zero {p} : ShallowParamDomains h₀ 0 p
  | succ {m p dom body bi}
      (hld : loadValue h₀ p = .ok (.construct kexprEnum "Forall" [dom, body, bi]))
      (hdom : HeapBinderDepthLt h₀ (m + 1) dom)
      (hrest : ShallowParamDomains h₀ m body) :
      ShallowParamDomains h₀ (m + 1) p

private theorem uniformOccs_piDomsOcc_go
    {cS : Core.ScopedCtx} {ctx : NestCtx .anon} {Γ : Nat → KExpr}
    {memberAddrs : List Bytes.Address} {members nlV : SV} {hStart h₀ : Heap F}
    (hnP_lt : ctx.nP < 4294967296)
    (hcover : ∀ a : Bytes.Address, cS.κ (ixAddr a) ∈ ctx.names →
      ∃ b ∈ memberAddrs, ixAddr b = ixAddr a)
    (hmembers : ∀ h₁, Heap.Extends hStart h₁ →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h₁ memberAddrs members) :
    ∀ (m d : Nat) {E : KExpr} {argsV eV : SV} {h h' : Heap F},
      d + m = ctx.nP →
      E.hasFvar = false →
      ShallowParamDomains h₀ m eV →
      Heap.Extends hStart h →
      Heap.Extends h₀ h →
      Decl.TmExact cS.κ 0 Γ h₀ d E eV →
      UniformOccsTrace members nlV (.field (ctx.nP : F)) (.field (d : F)) argsV eV h h' →
      E.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) m = false
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | m + 1, d, E, argsV, eV, h, h', hdm, hfv, hsh, hext, ext₀, hE₀, tr => by
    cases hsh with
    | @succ _ _ domP bodyP biP hld₀ hdom hrest =>
      have hldH : loadValue h eV = .ok (.construct kexprEnum "Forall" [domP, bodyP, biP]) := by
        cases hE₀ with
        | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ | const cell _ _
        | app cell _ _ | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _
        | litNat cell _ _ | litStr cell _ _ | proj cell _ _ =>
          rw [Core.loadValue_enum_cell cell] at hld₀
          rw [Core.loadValue_enum_cell (ext₀.getElem?_eq cell)]
          exact hld₀
      cases tr with
      | forallE hload hnil₁ ht hinc hnil₂ hb =>
        rw [hldH] at hload
        injection hload with hv; injection hv with _ _ hxs
        simp only [List.cons.injEq, and_true] at hxs
        obtain ⟨rfl, rfl, rfl⟩ := hxs
        obtain ⟨Et, Eb, ℓ, rfl, htTm₀, hbTm₀, _⟩ := hE₀.forallE_of_load hld₀
        simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
        have e1 : Heap.Extends _ _ := hnil₁ ▸ Heap.Extends.snoc _ _
        have e2 := ht.heap_extends
        have e3 : Heap.Extends _ _ := hnil₂ ▸ Heap.Extends.snoc _ _
        have hdom' : HeapBinderDepthLt h₀ (ctx.nP - d) domP := by
          have : ctx.nP - d = m + 1 := by omega
          rw [this]; exact hdom
        have hdomFree := uniformOccs_sub_free_of_lt_nP hnP_lt hcover hmembers ht rfl
          (by omega : d < ctx.nP) hdom' (hext.trans e1) (ext₀.trans e1) htTm₀
        have hdomOcc : Et.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false :=
          nestOcc_false_of_mentionsAny_false_and_hasFvar_false hdomFree hfv.1
        have hdep' := Decl.evalBinOp_add_one d hinc
        rw [hdep'] at hb
        have hrestOcc := uniformOccs_piDomsOcc_go hnP_lt hcover hmembers m (d + 1)
          (by omega) hfv.2 hrest (hext.trans (e1.trans (e2.trans e3)))
          (ext₀.trans (e1.trans (e2.trans e3))) hbTm₀ hb
        simp only [Expr.piDomsOcc, hdomOcc, hrestOcc, Bool.false_or]
      | bvar hload | srt hload | lit hload | constOther hload _ | constMember hload _ _ _ _ _
      | app hload _ _ _ _ | lam hload _ _ _ _ _ | letE hload _ _ _ _ _ _ _ | proj hload _ _ =>
        rw [hldH] at hload; simp at hload

/-- **Obligation 1B (3E — `piDomsOcc` for shallow parameter domains)**:
when parameter domain `i` has binder-nesting depth `< ctx.nP - i` (`ShallowParamDomains h₀ ctx.nP eV`),
`UniformOccsTrace` at `depth = 0` proves `cv.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false`.
In particular this is unconditional when `ctx.nP = 0`. -/
theorem uniformOccs_piDomsOcc_false_of_shallow
    {cS : Core.ScopedCtx} {ctx : NestCtx .anon} {Γ : Nat → KExpr}
    {cv : ConstantVal .anon}
    {memberAddrs : List Bytes.Address} {members nlV argsV eV : SV} {hStart h₀ h h' : Heap F}
    (hnP_lt : ctx.nP < 4294967296)
    (hcover : ∀ a : Bytes.Address, cS.κ (ixAddr a) ∈ ctx.names →
      ∃ b ∈ memberAddrs, ixAddr b = ixAddr a)
    (hmembers : ∀ h₁, Heap.Extends hStart h₁ →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h₁ memberAddrs members)
    (hfv : cv.type.hasFvar = false)
    (hsh : ShallowParamDomains h₀ ctx.nP eV)
    (hext : Heap.Extends hStart h)
    (ext₀ : Heap.Extends h₀ h)
    (hE₀ : Decl.TmExact cS.κ 0 Γ h₀ 0 cv.type eV)
    (tr : UniformOccsTrace members nlV (.field (ctx.nP : F)) (.field 0) argsV eV h h') :
    cv.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false :=
  uniformOccs_piDomsOcc_go hnP_lt hcover hmembers ctx.nP 0 (Nat.zero_add _) hfv hsh
    hext ext₀ hE₀ (by simpa using tr)

/-- **Obligation 1B (3E — `nP = 0` unconditional case)**:
when `ctx.nP = 0`, `piDomsOcc` is unconditionally `false`. -/
theorem piDomsOcc_false_of_nP_zero (ctx : NestCtx .anon) (e : Expr .anon) (h0 : ctx.nP = 0) :
    e.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false := by
  rw [h0]; rfl

/-- **Obligation 1C (3E — `piDomsOcc` from member-free parameter domains)**:
whenever the first `n` `Forall` domains of `e` are free of `ctx.names` and free variables,
`e.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) n = false`. -/
theorem piDomsOcc_false_of_domains_memberFree {names : List (Key .anon)} {lo hi : Nat} :
    ∀ {n : Nat} {e body : Expr .anon} {bs : List (Expr .anon × BinderMeta)},
      e.stripPis n = some (bs, body) →
      e.hasFvar = false →
      (∀ p ∈ bs, exprMentionsAny names p.1 = false) →
      e.piDomsOcc names lo hi n = false
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, .forallE d b bm, body, bs, hstrip, hfv, hfree => by
    simp only [Expr.stripPis] at hstrip
    obtain ⟨⟨rest, tail⟩, hrest, hprod⟩ := Option.map_eq_some_iff.mp hstrip
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hprod
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    have hdFree : exprMentionsAny names d = false := hfree (d, bm) List.mem_cons_self
    have hdOcc : d.nestOcc names lo hi = false :=
      nestOcc_false_of_mentionsAny_false_and_hasFvar_false hdFree hfv.1
    have hbOcc := piDomsOcc_false_of_domains_memberFree (lo := lo) (hi := hi) hrest hfv.2
      (fun p hp => hfree p (List.mem_cons_of_mem _ hp))
    simp only [Expr.piDomsOcc, hdOcc, hbOcc, Bool.false_or]
  | _ + 1, .bvar _, _, _, hstrip, _, _ | _ + 1, .fvar _ _, _, _, hstrip, _, _
  | _ + 1, .sort _, _, _, hstrip, _, _ | _ + 1, .const _ _, _, _, hstrip, _, _
  | _ + 1, .app _ _, _, _, hstrip, _, _ | _ + 1, .lam _ _ _, _, _, hstrip, _, _
  | _ + 1, .letE _ _ _ _, _, _, hstrip, _, _ | _ + 1, .lit _, _, _, hstrip, _, _
  | _ + 1, .proj _ _ _, _, _, hstrip, _, _ => by
    simp [Expr.stripPis] at hstrip

/-! ## Section 2: `PosHeadRedExt`, `occDeep` preservation, `mkPosOraclePinned`, and `NoLetHeap` (3B/3C) -/

private theorem occDeep_eq_exprMentionsAny_of_hasFvar_false (names : List (Key .anon)) :
    ∀ {e : Expr .anon}, e.hasFvar = false → e.occDeep names = exprMentionsAny names e := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
  | fvar _ _ => intro hfv; simp [Expr.hasFvar] at hfv
  | app f a ihf iha =>
    intro hfv
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.occDeep, exprMentionsAny, ihf hfv.1, iha hfv.2]
  | lam t b _ iht ihb =>
    intro hfv
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.occDeep, exprMentionsAny, iht hfv.1, ihb hfv.2]
  | forallE t b _ iht ihb =>
    intro hfv
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.occDeep, exprMentionsAny, iht hfv.1, ihb hfv.2]
  | letE t v b _ iht ihv ihb =>
    intro hfv
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.occDeep, exprMentionsAny, iht hfv.1.1, ihv hfv.1.2, ihb hfv.2]
  | proj _ _ s ihs =>
    intro hfv
    exact ihs hfv

private theorem occDeep_instantiateLevelParams (names : List (Key .anon))
    (lps : List LevelParam) (us : List Level) :
    ∀ (e : Expr .anon), (e.instantiateLevelParams lps us).occDeep names = e.occDeep names
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar _ ty => occDeep_instantiateLevelParams names lps us ty
  | .app f a => by
    simp [Expr.instantiateLevelParams, Expr.occDeep,
      occDeep_instantiateLevelParams names lps us f,
      occDeep_instantiateLevelParams names lps us a]
  | .lam t b _ => by
    simp [Expr.instantiateLevelParams, Expr.occDeep,
      occDeep_instantiateLevelParams names lps us t,
      occDeep_instantiateLevelParams names lps us b]
  | .forallE t b _ => by
    simp [Expr.instantiateLevelParams, Expr.occDeep,
      occDeep_instantiateLevelParams names lps us t,
      occDeep_instantiateLevelParams names lps us b]
  | .letE t v b _ => by
    simp [Expr.instantiateLevelParams, Expr.occDeep,
      occDeep_instantiateLevelParams names lps us t,
      occDeep_instantiateLevelParams names lps us v,
      occDeep_instantiateLevelParams names lps us b]
  | .proj _ _ s => occDeep_instantiateLevelParams names lps us s

private theorem occDeep_instantiate1_false (names : List (Key .anon)) {v : Expr .anon}
    (hv : v.occDeep names = false) :
    ∀ (e : Expr .anon) (k : Nat), e.occDeep names = false →
      (e.instantiate1 v k).occDeep names = false
  | .bvar i, k, _ => by
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> rfl
  | .fvar _ ty, _, h => h
  | .sort _, _, _ | .lit _, _, _ => rfl
  | .const _ _, _, h => h
  | .app f a, k, h => by
    simp only [Expr.occDeep, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1, Expr.occDeep, Bool.or_eq_false_iff]
    exact ⟨occDeep_instantiate1_false names hv f k h.1,
      occDeep_instantiate1_false names hv a k h.2⟩
  | .lam t b _, k, h => by
    simp only [Expr.occDeep, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1, Expr.occDeep, Bool.or_eq_false_iff]
    exact ⟨occDeep_instantiate1_false names hv t k h.1,
      occDeep_instantiate1_false names hv b (k + 1) h.2⟩
  | .forallE t b _, k, h => by
    simp only [Expr.occDeep, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1, Expr.occDeep, Bool.or_eq_false_iff]
    exact ⟨occDeep_instantiate1_false names hv t k h.1,
      occDeep_instantiate1_false names hv b (k + 1) h.2⟩
  | .letE t u b _, k, h => by
    simp only [Expr.occDeep, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1, Expr.occDeep, Bool.or_eq_false_iff]
    exact ⟨⟨occDeep_instantiate1_false names hv t k h.1.1,
      occDeep_instantiate1_false names hv u k h.1.2⟩,
      occDeep_instantiate1_false names hv b (k + 1) h.2⟩
  | .proj _ _ s, k, h => by
    simp only [Expr.occDeep] at h
    exact occDeep_instantiate1_false names hv s k h

private theorem occDeep_mkAppN (names : List (Key .anon)) :
    ∀ (f : Expr .anon) (args : List (Expr .anon)),
      (Expr.mkAppN f args).occDeep names = (f.occDeep names || args.any (·.occDeep names))
  | _, [] => by simp [Expr.mkAppN]
  | f, a :: as => by
    simp only [Expr.mkAppN, List.any_cons]
    rw [occDeep_mkAppN names (.app f a) as]
    simp [Expr.occDeep, Bool.or_assoc]

private theorem occDeep_getAppArgs_false (names : List (Key .anon)) :
    ∀ {e : Expr .anon}, e.occDeep names = false → e.getAppArgs.any (·.occDeep names) = false
  | .app f a, h => by
    simp only [Expr.occDeep, Bool.or_eq_false_iff] at h
    simp only [Expr.getAppArgs, List.any_append, List.any_cons, List.any_nil,
      Bool.or_false, Bool.or_eq_false_iff]
    exact ⟨occDeep_getAppArgs_false names h.1, h.2⟩
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lam _ _ _, _
  | .forallE _ _ _, _ | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ => rfl

private theorem occDeep_getD_false (names : List (Key .anon)) :
    ∀ (i : Nat) {xs : List (Expr .anon)},
      xs.any (·.occDeep names) = false → (xs.getD i (.bvar 0)).occDeep names = false
  | _, [], _ => rfl
  | 0, x :: _, h => by simp only [List.any_cons, Bool.or_eq_false_iff] at h; exact h.1
  | i + 1, _ :: xs, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    exact occDeep_getD_false names i h.2

private theorem any_take_false_sc {α : Type} (p : α → Bool) :
    ∀ (n : Nat) {xs : List α}, xs.any p = false → (xs.take n).any p = false
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, x :: xs, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp only [List.take_succ_cons, List.any_cons, Bool.or_eq_false_iff]
    exact ⟨h.1, any_take_false_sc p n h.2⟩

private theorem any_drop_false_sc {α : Type} (p : α → Bool) :
    ∀ (n : Nat) {xs : List α}, xs.any p = false → (xs.drop n).any p = false
  | 0, _, h => h
  | _ + 1, [], _ => rfl
  | n + 1, _ :: xs, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    exact any_drop_false_sc p n h.2

private theorem hasFvar_natLitToConstructor (n : Nat) :
    (natLitToConstructor (md := .anon) n).hasFvar = false := by
  cases n <;> rfl

private theorem hasFvar_strLitToConstructor (s : String) :
    (strLitToConstructor (md := .anon) s).hasFvar = false := by
  suffices ∀ (cs : List Char),
      (cs.foldr
        (init := Expr.app (.const listNilName [.zero]) (.const charName []))
        fun c e =>
          Expr.app (.app (.app (.const listConsName [.zero]) (.const charName []))
            (.app (.const charOfNatName []) (.lit (.natVal c.toNat)))) e).hasFvar = false by
    simpa [strLitToConstructor, Expr.hasFvar] using this s.toList
  intro cs
  induction cs with
  | nil => rfl
  | cons _ _ ih => simpa [Expr.hasFvar] using ih

private theorem occDeep_natOpResult {env : Env .anon} {names : List (Key .anon)}
    (hin : MemberInertEnv env names) {c : KKey} {a b : Nat} {r : KExpr}
    (hr : natOpResult c a b = some r) :
    r.occDeep names = false := by
  have hfree : exprMentionsAny names r = false ∧ r.hasFvar = false := by
    unfold natOpResult at hr
    by_cases h1 : c = natPredName
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hr; subst hr; exact ⟨rfl, rfl⟩
    simp only [h1, ↓reduceIte] at hr
    by_cases h2 : c = natAddName
    · simp only [h2, ↓reduceIte, Option.some.injEq] at hr; subst hr; exact ⟨rfl, rfl⟩
    simp only [h2, ↓reduceIte] at hr
    by_cases h3 : c = natSubName
    · simp only [h3, ↓reduceIte, Option.some.injEq] at hr; subst hr; exact ⟨rfl, rfl⟩
    simp only [h3, ↓reduceIte] at hr
    by_cases h4 : c = natMulName
    · simp only [h4, ↓reduceIte, Option.some.injEq] at hr; subst hr; exact ⟨rfl, rfl⟩
    simp only [h4, ↓reduceIte] at hr
    by_cases h5 : c = natPowName
    · simp only [h5, ↓reduceIte] at hr
      by_cases hb : b > 16777216
      · simp only [hb, ↓reduceIte] at hr; cases hr
      · simp only [hb, ↓reduceIte, Option.some.injEq] at hr; subst hr; exact ⟨rfl, rfl⟩
    simp only [h5, ↓reduceIte] at hr
    by_cases h6 : c = natDivName
    · simp only [h6, ↓reduceIte, Option.some.injEq] at hr; subst hr; exact ⟨rfl, rfl⟩
    simp only [h6, ↓reduceIte] at hr
    by_cases h7 : c = natModName
    · simp only [h7, ↓reduceIte, Option.some.injEq] at hr; subst hr; exact ⟨rfl, rfl⟩
    simp only [h7, ↓reduceIte] at hr
    by_cases h8 : c = natGcdName
    · simp only [h8, ↓reduceIte, Option.some.injEq] at hr; subst hr; exact ⟨rfl, rfl⟩
    simp only [h8, ↓reduceIte] at hr
    by_cases h9 : c = natLandName
    · simp only [h9, ↓reduceIte, Option.some.injEq] at hr; subst hr; exact ⟨rfl, rfl⟩
    simp only [h9, ↓reduceIte] at hr
    by_cases h10 : c = natLorName
    · simp only [h10, ↓reduceIte, Option.some.injEq] at hr; subst hr; exact ⟨rfl, rfl⟩
    simp only [h10, ↓reduceIte] at hr
    by_cases h11 : c = natXorName
    · simp only [h11, ↓reduceIte, Option.some.injEq] at hr; subst hr; exact ⟨rfl, rfl⟩
    simp only [h11, ↓reduceIte] at hr
    by_cases h12 : c = natShiftLeftName
    · simp only [h12, ↓reduceIte, Option.some.injEq] at hr; subst hr; exact ⟨rfl, rfl⟩
    simp only [h12, ↓reduceIte] at hr
    by_cases h13 : c = natShiftRightName
    · simp only [h13, ↓reduceIte, Option.some.injEq] at hr; subst hr; exact ⟨rfl, rfl⟩
    simp only [h13, ↓reduceIte] at hr
    by_cases h14 : c = natBeqName
    · simp only [h14, ↓reduceIte, Option.some.injEq] at hr; subst hr
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte, exprMentionsAny, Expr.hasFvar]
        exact ⟨hin.builtinsDisjoint boolTrueName (by simp), trivial⟩
      · simp only [hab, ↓reduceIte, exprMentionsAny, Expr.hasFvar]
        exact ⟨hin.builtinsDisjoint boolFalseName (by simp), trivial⟩
    simp only [h14, ↓reduceIte] at hr
    by_cases h15 : c = natBleName
    · simp only [h15, ↓reduceIte, Option.some.injEq] at hr; subst hr
      by_cases hab : a ≤ b
      · simp only [hab, ↓reduceIte, exprMentionsAny, Expr.hasFvar]
        exact ⟨hin.builtinsDisjoint boolTrueName (by simp), trivial⟩
      · simp only [hab, ↓reduceIte, exprMentionsAny, Expr.hasFvar]
        exact ⟨hin.builtinsDisjoint boolFalseName (by simp), trivial⟩
    simp only [h15, ↓reduceIte] at hr; cases hr
  rw [occDeep_eq_exprMentionsAny_of_hasFvar_false names hfree.2]
  exact hfree.1

private theorem natOpResult_cases {c : KKey} {a b : Nat} {r : KExpr}
    (hr : natOpResult c a b = some r) :
    (∃ n : Nat, r = .lit (.natVal n)) ∨ r = .const boolTrueName [] ∨ r = .const boolFalseName [] := by
  unfold natOpResult at hr
  by_cases h0 : c = natPredName
  · simp only [h0, ↓reduceIte, Option.some.injEq] at hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h0, ↓reduceIte] at hr
  by_cases h1 : c = natAddName
  · simp only [h1, ↓reduceIte, Option.some.injEq] at hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h1, ↓reduceIte] at hr
  by_cases h2 : c = natSubName
  · simp only [h2, ↓reduceIte, Option.some.injEq] at hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h2, ↓reduceIte] at hr
  by_cases h3 : c = natMulName
  · simp only [h3, ↓reduceIte, Option.some.injEq] at hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h3, ↓reduceIte] at hr
  by_cases h4 : c = natPowName
  · simp only [h4, ↓reduceIte] at hr
    split at hr
    · cases hr
    · injection hr with hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h4, ↓reduceIte] at hr
  by_cases h5 : c = natDivName
  · simp only [h5, ↓reduceIte, Option.some.injEq] at hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h5, ↓reduceIte] at hr
  by_cases h6 : c = natModName
  · simp only [h6, ↓reduceIte, Option.some.injEq] at hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h6, ↓reduceIte] at hr
  by_cases h7 : c = natGcdName
  · simp only [h7, ↓reduceIte, Option.some.injEq] at hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h7, ↓reduceIte] at hr
  by_cases h8 : c = natLandName
  · simp only [h8, ↓reduceIte, Option.some.injEq] at hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h8, ↓reduceIte] at hr
  by_cases h9 : c = natLorName
  · simp only [h9, ↓reduceIte, Option.some.injEq] at hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h9, ↓reduceIte] at hr
  by_cases h10 : c = natXorName
  · simp only [h10, ↓reduceIte, Option.some.injEq] at hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h10, ↓reduceIte] at hr
  by_cases h11 : c = natShiftLeftName
  · simp only [h11, ↓reduceIte, Option.some.injEq] at hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h11, ↓reduceIte] at hr
  by_cases h12 : c = natShiftRightName
  · simp only [h12, ↓reduceIte, Option.some.injEq] at hr; exact Or.inl ⟨_, hr.symm⟩
  simp only [h12, ↓reduceIte] at hr
  by_cases h13 : c = natBeqName
  · simp only [h13, ↓reduceIte, Option.some.injEq] at hr; subst hr
    by_cases hab : a = b <;> simp [hab]
  simp only [h13, ↓reduceIte] at hr
  by_cases h14 : c = natBleName
  · simp only [h14, ↓reduceIte, Option.some.injEq] at hr; subst hr
    by_cases hab : a ≤ b <;> simp [hab]
  simp only [h14, ↓reduceIte] at hr; cases hr

private theorem occDeep_natAddLit {env : Env .anon} {names : List (Key .anon)}
    (hin : MemberInertEnv env names) {b : KExpr} (hb : b.occDeep names = false) (k : Nat) :
    (natAddLit b k).occDeep names = false := by
  unfold natAddLit
  split
  · exact hb
  · have hadd := hin.builtinsDisjoint natAddName (by simp)
    simp only [Expr.occDeep, hadd, hb, Bool.or_self]

/-- **Obligation 2A (`PosHeadRed.pres_occDeep`)**: under `MemberInertEnv env names`, every
20-rule `PosHeadRed env d e w` directly preserves `occDeep names = false` (including free-variable
type annotations). -/
theorem PosHeadRed.pres_occDeep {env : Env .anon} {names : List (Key .anon)}
    (hin : MemberInertEnv env names) {d : Nat} {e w : KExpr}
    (hred : PosHeadRed env d e w) :
    e.occDeep names = false → w.occDeep names = false := by
  induction hred with
  | refl => exact id
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)
  | appFn _ ih =>
    intro h
    simp only [Expr.occDeep, Bool.or_eq_false_iff] at h ⊢
    exact ⟨ih h.1, h.2⟩
  | projArg _ ih => exact ih
  | appArg _ ih =>
    intro h
    simp only [Expr.occDeep, Bool.or_eq_false_iff] at h ⊢
    exact ⟨h.1, ih h.2⟩
  | betaGate _ | beta _ _ =>
    intro h
    simp only [Expr.occDeep, Bool.or_eq_false_iff] at h
    exact occDeep_instantiate1_false names h.2 _ 0 h.1.2
  | @delta e e' hunf =>
    intro h
    unfold unfoldDefinition at hunf
    cases hfn : e.getAppFn with
    | const n us =>
      rw [hfn] at hunf
      dsimp only at hunf
      cases hf : env.find? n with
      | none => rw [hf] at hunf; cases hunf
      | some ci =>
        rw [hf] at hunf
        cases ci with
        | defnInfo cv val hint =>
          dsimp only at hunf
          split at hunf
          · injection hunf with he'
            subst he'
            obtain ⟨hfv, hfree⟩ := hin.defnFree n cv val hint hf
            rw [occDeep_mkAppN, occDeep_instantiateLevelParams,
              occDeep_eq_exprMentionsAny_of_hasFvar_false names hfv, hfree,
              occDeep_getAppArgs_false names h]
            rfl
          · cases hunf
        | _ => cases hunf
    | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rw [hfn] at hunf; cases hunf
  | @deltaThm n us cv val _ _ _ hf _ _ _ _ _ _ _ _ =>
    intro _
    obtain ⟨hfv, hfree⟩ := hin.thmFree n cv val hf
    rw [occDeep_instantiateLevelParams, occDeep_eq_exprMentionsAny_of_hasFvar_false names hfv]
    exact hfree
  | @natLit n _ =>
    intro _
    rw [occDeep_eq_exprMentionsAny_of_hasFvar_false names (hasFvar_natLitToConstructor n)]
    cases n with
    | zero => exact hin.builtinsDisjoint natZeroName (by simp)
    | succ _ =>
      simp only [natLitToConstructor, exprMentionsAny, Bool.or_false]
      exact hin.builtinsDisjoint natSuccName (by simp)
  | natZeroLit _ | strLitFold _ | natSucc _ _ _ | natPred _ _ _ => intro _; rfl
  | @strLit s _ =>
    intro _
    rw [occDeep_eq_exprMentionsAny_of_hasFvar_false names (hasFvar_strLitToConstructor s)]
    have h1 := hin.builtinsDisjoint stringOfListName (by simp)
    have h2 := hin.builtinsDisjoint listNilName (by simp)
    have h3 := hin.builtinsDisjoint listConsName (by simp)
    have h4 := hin.builtinsDisjoint charName (by simp)
    have h5 := hin.builtinsDisjoint charOfNatName (by simp)
    suffices ∀ (cs : List Char),
        exprMentionsAny names (cs.foldr
          (init := Expr.app (.const listNilName [.zero]) (.const charName []))
          fun c e =>
            Expr.app (.app (.app (.const listConsName [.zero]) (.const charName []))
              (.app (.const charOfNatName []) (.lit (.natVal c.toNat)))) e) = false by
      simp only [strLitToConstructor, exprMentionsAny, h1, this, Bool.or_self]
    intro cs
    induction cs with
    | nil => simp only [List.foldr_nil, exprMentionsAny, h2, h4, Bool.or_self]
    | cons _ _ ih => simp only [List.foldr_cons, exprMentionsAny, h3, h4, h5, ih, Bool.or_self]
  | natOp _ _ _ _ _ _ hr => intro _; exact occDeep_natOpResult hin hr
  | @natAddSucc _ _ k _ _ =>
    intro h
    simp only [Expr.occDeep, Bool.or_eq_false_iff] at h
    have hsucc := hin.builtinsDisjoint natSuccName (by simp)
    have hlit := occDeep_natAddLit hin h.1.2 k
    simp only [Expr.occDeep, hsucc, hlit, Bool.or_self]
  | natAddZero _ _ _ _ =>
    intro h
    simp only [Expr.occDeep, Bool.or_eq_false_iff] at h
    exact h.1.2
  | proj _ _ _ _ _ _ _ _ =>
    intro h
    exact occDeep_getD_false names _ (occDeep_getAppArgs_false names h)
  | @iota e c us cv mI rP rules major _ _ _ _ _ rl _ _ hrec _ _ _ _ _ hrl _ _ _ _ _ _ _ _ ihm =>
    intro h
    have hargs := occDeep_getAppArgs_false names h
    have hmajFree : major.occDeep names = false := ihm (occDeep_getD_false names mI hargs)
    have hrlMem : rl ∈ rules := List.mem_of_find?_eq_some hrl
    obtain ⟨hfv, hfree⟩ := hin.recRhsFree c cv mI rP rules hrec rl hrlMem
    rw [occDeep_mkAppN, occDeep_instantiateLevelParams,
      occDeep_eq_exprMentionsAny_of_hasFvar_false names hfv, hfree, List.any_append,
      any_take_false_sc _ rP hargs,
      any_drop_false_sc _ rl.ctorParams (occDeep_getAppArgs_false names hmajFree)]
    rfl

/-- Extended head reduction covering all 20 `PosHeadRed` rules plus `rescueK`, `rescueEta`,
`rescueAnd`, and member-free closed definitional reductions (`defEqClosedFree`), capturing
all reductions emitted by `KernelWhnf::whnf` (`Whnf/Steps.lean`, `Iota/Rescue.lean`, `Iota/Eta.lean`,
`Nat/PrimStrOps.lean`) without `Red.eqProof`. -/
inductive PosHeadRedExt (env : Env .anon) (names : List (Key .anon)) :
    Nat → KExpr → KExpr → Prop where
  | base {d : Nat} {e w : KExpr} (h : PosHeadRed env d e w) :
      PosHeadRedExt env names d e w
  | trans {d : Nat} {a b c : KExpr} :
      PosHeadRedExt env names d a b → PosHeadRedExt env names d b c →
      PosHeadRedExt env names d a c
  | appFn {d : Nat} {f f' a : KExpr} :
      PosHeadRedExt env names d f f' →
      PosHeadRedExt env names d (.app f a) (.app f' a)
  | projArg {d : Nat} {sn : KKey} {i : Nat} {e e' : KExpr} :
      PosHeadRedExt env names d e e' →
      PosHeadRedExt env names d (.proj sn i e) (.proj sn i e')
  | natSucc {d : Nat} {a w : KExpr} {n : Nat} :
      natLitSupported env = true →
      PosHeadRedExt env names d a w → rawNatLit? w = some n →
      PosHeadRedExt env names d (.app (.const natSuccName []) a) (.lit (.natVal (n + 1)))
  | natPred {d : Nat} {a w : KExpr} {n : Nat} :
      natOpStored env natPredName = true →
      PosHeadRedExt env names d a w → rawNatLit? w = some n →
      PosHeadRedExt env names d (.app (.const natPredName []) a) (.lit (.natVal (n - 1)))
  | natOp {d : Nat} {c : KKey} {a wa b wb r : KExpr} {na nb : Nat} :
      c ∈ natBinOpNames → natOpStored env c = true →
      PosHeadRedExt env names d a wa → rawNatLit? wa = some na →
      PosHeadRedExt env names d b wb → rawNatLit? wb = some nb →
      natOpResult c na nb = some r →
      PosHeadRedExt env names d (.app (.app (.const c []) a) b) r
  | natAddZero {d : Nat} {b a w : KExpr} :
      natLitSupported env = true → natAddTyOk (env.find? natAddName) = true →
      PosHeadRedExt env names d a w → rawNatLit? w = some 0 →
      PosHeadRedExt env names d (.app (.app (.const natAddName []) b) a) b
  | iota {d : Nat} {e : KExpr} {c : KKey} {us : List Level} {cv : ConstantVal .anon}
      {mI rP : Nat} {rules : List (RecRule .anon)} {major : KExpr} {cj : KKey}
      {usj : List Level} {cvj : ConstantVal .anon} {cnP cnF : Nat} {rl : RecRule .anon}
      {residual : KExpr} :
      e.getAppFn = .const c us →
      env.find? c = some (.recInfo cv mI rP rules) →
      e.getAppArgs.length = mI + 1 →
      us.length = cv.levelParams.length →
      PosHeadRedExt env names d (e.getAppArgs.getD mI (.bvar 0)) major →
      major.getAppFn = .const cj usj →
      env.find? cj = some (.ctorInfo cvj cnP cnF) →
      rules.find? (fun r' => r'.ctor == cj) = some rl →
      major.getAppArgs.length = rl.ctorParams + rl.nfields →
      rl.fire ≠ .inert →
      (∀ φ, Level.EvalEqList φ usj
        (recFireComparands rl cv.levelParams us cvj.levelParams e.getAppArgs rP).1) →
      (rl.compareParams = true →
        DefEqList env d (major.getAppArgs.take rl.ctorParams)
          (recFireComparands rl cv.levelParams us cvj.levelParams e.getAppArgs rP).2) →
      Certs env d true (cv.type.instantiateLevelParams cv.levelParams us)
        (e.getAppArgs.take mI ++ [major]) →
      Certs env d true (cvj.type.instantiateLevelParams cvj.levelParams usj) major.getAppArgs →
      (mI ≠ rP →
        piResidual (cvj.type.instantiateLevelParams cvj.levelParams usj) major.getAppArgs =
          some residual) →
      (mI ≠ rP →
        DefEqList env d (residual.getAppArgs.drop rl.ctorParams)
          ((e.getAppArgs.take mI).drop rP)) →
      PosHeadRedExt env names d e
        (Expr.mkAppN (rl.rhs.instantiateLevelParams cv.levelParams us)
          (e.getAppArgs.take rP ++ major.getAppArgs.drop rl.ctorParams))
  | rescueK {d : Nat} {major tm tmaj fab tf : KExpr} {recName : KKey}
      {cv : ConstantVal .anon} {mI rP : Nat} {rl : RecRule .anon} {cvj : ConstantVal .anon}
      {cnP cnF : Nat} {T : KKey} {tus ust : List Level} {cvT : ConstantVal .anon}
      {caps : IndCaps .anon} :
      env.find? recName = some (.recInfo cv mI rP [rl]) →
      rl.k = true →
      env.find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
      (cvj.type.piResult).getAppFn = .const T tus →
      env.find? T = some (.indInfo cvT caps) →
      Infer env .io d major tm → Red env d tm tmaj →
      tmaj.getAppFn = .const T ust →
      cvj.levelParams.length = ust.length →
      cnP ≤ tmaj.getAppArgs.length →
      fab = Expr.mkAppN (.const rl.ctor ust) (tmaj.getAppArgs.take cnP) →
      fab.wscopedB d = true → fab.looseBVarsBounded 0 = true →
      fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true →
      Certs env d false (cvj.type.instantiateLevelParams cvj.levelParams ust)
        (tmaj.getAppArgs.take cnP) →
      Infer env .io d fab tf → DefEq env d tmaj tf →
      DefEq env d fab major →
      (∀ m ∈ names, ∀ us ps, major ≠ Expr.mkAppN (.const m us) ps) →
      (major.occDeep names = false → tmaj.occDeep names = false) →
      PosHeadRedExt env names d major fab
  | rescueEta {d : Nat} {major tm tmaj fab : KExpr} {recName : KKey}
      {cv : ConstantVal .anon} {mI rP : Nat} {rl : RecRule .anon} {cvj : ConstantVal .anon}
      {cnP cnF : Nat} {T : KKey} {tus ust : List Level} {cvT : ConstantVal .anon}
      {caps : IndCaps .anon} :
      env.find? recName = some (.recInfo cv mI rP [rl]) →
      rl.eta = true →
      env.find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
      (cvj.type.piResult).getAppFn = .const T tus →
      env.find? T = some (.indInfo cvT caps) →
      Infer env .io d major tm → Red env d tm tmaj →
      tmaj.getAppFn = .const T ust →
      tmaj.getAppArgs.length = caps.etaParams →
      ust.length = cvT.levelParams.length →
      capsNeverZero cvT.levelParams ust caps = true →
      fab = Expr.mkAppN (.const rl.ctor ust)
        (etaFabArgsE env T ust tmaj.getAppArgs major caps.etaFields) →
      fab.wscopedB d = true → fab.looseBVarsBounded 0 = true →
      fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true →
      Certs env d false (cvj.type.instantiateLevelParams cvj.levelParams ust)
        (etaFabArgsE env T ust tmaj.getAppArgs major caps.etaFields) →
      (towerSlotsAll env T caps.etaFields = false →
        EtaProjCerts env d T ust tmaj.getAppArgs major cvT.levelParams
          (List.range caps.etaFields)) →
      DefEq env d fab major →
      (∀ m ∈ names, ∀ us ps, major ≠ Expr.mkAppN (.const m us) ps) →
      (major.occDeep names = false → tmaj.occDeep names = false) →
      (∀ j < caps.etaFields, names.contains (projFnName T j) = false) →
      PosHeadRedExt env names d major fab
  | rescueAnd {d : Nat} {major tm tmaj fab tf : KExpr} {recName : KKey}
      {cv : ConstantVal .anon} {mI rP : Nat} {rl : RecRule .anon} {cvj : ConstantVal .anon}
      {cnP cnF : Nat} {tus ust : List Level} {cvT : ConstantVal .anon}
      {caps : IndCaps .anon} :
      env.find? recName = some (.recInfo cv mI rP [rl]) →
      env.find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
      (cvj.type.piResult).getAppFn = .const andName tus →
      env.find? andName = some (.indInfo cvT caps) →
      Infer env .io d major tm → Red env d tm tmaj →
      tmaj.getAppFn = .const andName ust →
      tmaj.getAppArgs.length = cnP →
      cvj.levelParams.length = ust.length →
      AndRescueSlotsSem env rl.ctor cnP ust →
      fab = Expr.mkAppN (.const rl.ctor ust)
        (tmaj.getAppArgs ++ [.proj andName 0 major, .proj andName 1 major]) →
      fab.wscopedB d = true → fab.looseBVarsBounded 0 = true →
      fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true →
      Certs env d false (cvj.type.instantiateLevelParams cvj.levelParams ust)
        (tmaj.getAppArgs ++ [.proj andName 0 major, .proj andName 1 major]) →
      Infer env .io d fab tf → DefEq env d tmaj tf →
      DefEq env d fab major →
      (∀ m ∈ names, ∀ us ps, major ≠ Expr.mkAppN (.const m us) ps) →
      (major.occDeep names = false → tmaj.occDeep names = false) →
      PosHeadRedExt env names d major fab
  | defEqClosedFree {d : Nat} {a a' b b' ta tb : KExpr} :
      isSortOrPi a = false →
      a.hasFvar = false → a.looseBVarsBounded 0 = true →
      b.hasFvar = false → b.looseBVarsBounded 0 = true →
      a'.hasFvar = false → a'.looseBVarsBounded 0 = true →
      b'.hasFvar = false → b'.looseBVarsBounded 0 = true →
      Infer env .full 0 a' ta → Red env 0 a' a →
      Infer env .full 0 b' tb → Red env 0 b' b →
      DefEq env 0 a' b' →
      exprMentionsAny names a = false →
      exprMentionsAny names b = false →
      PosHeadRedExt env names d a b

theorem PosHeadRedExt.toRed {env : Env .anon} {names : List (Key .anon)} {d : Nat} {e w : KExpr}
    (h : PosHeadRedExt env names d e w) : Red env d e w := by
  induction h with
  | base hb => exact hb.toRed
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | appFn _ ih => exact .appFn ih
  | projArg _ ih => exact .projArg ih
  | natSucc hs _ hl ih => exact .natSucc hs ih hl
  | natPred hs _ hl ih => exact .natPred hs ih hl
  | natOp hmem hs _ hla _ hlb hr iha ihb => exact .natOp hmem hs iha hla ihb hlb hr
  | natAddZero hs ha _ hl ih => exact .natAddZero hs ha ih hl
  | iota hfn hrec hlen hl _ hmfn hc hrl hmlen hfire hlv hpar hc1 hc2 hres hidx ihm =>
    exact .iota hfn hrec hlen hl ihm hmfn hc hrl hmlen hfire hlv hpar hc1 hc2 hres hidx
  | rescueK hrec hk hc hres hT hinf hredT hfn hl hle hfab hwf hlb hfl hcert hinfF hde1 hde2 _ _ =>
    exact .rescueK hrec hk hc hres hT hinf hredT hfn hl hle hfab hwf hlb hfl hcert hinfF hde1 hde2
  | rescueEta hrec heta hc hres hT hinf hredT hfn hlen hl hnz hfab hwf hlb hfl hcert hproj hde _ _ _ =>
    exact .rescueEta hrec heta hc hres hT hinf hredT hfn hlen hl hnz hfab hwf hlb hfl hcert hproj hde
  | rescueAnd hrec hc hres hT hinf hredT hfn hlen hl hslots hfab hwf hlb hfl hcert hinfF hde1 hde2 _ _ =>
    exact .rescueAnd hrec hc hres hT hinf hredT hfn hlen hl hslots hfab hwf hlb hfl hcert hinfF hde1 hde2
  | defEqClosedFree hsp haf hab hbf hbb ha'f ha'b hb'f hb'b ha hra hb hrb hde _ _ =>
    exact .defEqClosed hsp haf hab hbf hbb ha'f ha'b hb'f hb'b ha hra hb hrb hde

private theorem occDeep_etaFabArgsE {env : Env .anon} {names : List (Key .anon)}
    {T : KKey} {ust : List Level} {targs : List KExpr} {major : KExpr} {nF : Nat}
    (htargs : targs.any (·.occDeep names) = false)
    (hmaj : major.occDeep names = false)
    (hprojFree : ∀ j < nF, names.contains (projFnName T j) = false) :
    (etaFabArgsE env T ust targs major nF).any (·.occDeep names) = false := by
  unfold etaFabArgsE etaProjs
  rw [List.any_append, htargs, Bool.false_or]
  split
  · rw [List.any_eq_false]
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    simp [Expr.occDeep, hmaj]
  · rw [List.any_eq_false]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have hjLt : j < nF := List.mem_range.mp hj
    rw [occDeep_mkAppN, List.any_append]
    simp only [Expr.occDeep, hprojFree j hjLt, htargs, List.any_cons, List.any_nil, hmaj,
      Bool.or_self, Bool.false_eq_true, not_false_eq_true]

/-- **Obligation 2B (`PosHeadRedExt.pres_occDeep`)**: under `MemberInertEnv env names`,
every extended head reduction (including `rescueK`, `rescueEta`, `rescueAnd`, and
`defEqClosedFree`) preserves `occDeep names = false`. -/
theorem PosHeadRedExt.pres_occDeep {env : Env .anon} {names : List (Key .anon)}
    (hin : MemberInertEnv env names) {d : Nat} {e w : KExpr}
    (hred : PosHeadRedExt env names d e w) :
    e.occDeep names = false → w.occDeep names = false := by
  induction hred with
  | base hb => exact hb.pres_occDeep hin
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)
  | appFn _ ih =>
    intro h
    simp only [Expr.occDeep, Bool.or_eq_false_iff] at h ⊢
    exact ⟨ih h.1, h.2⟩
  | projArg _ ih => exact ih
  | natSucc _ _ _ | natPred _ _ _ => intro _; rfl
  | natOp _ _ _ _ _ _ hr => intro _; exact occDeep_natOpResult hin hr
  | natAddZero _ _ _ _ =>
    intro h
    simp only [Expr.occDeep, Bool.or_eq_false_iff] at h
    exact h.1.2
  | @iota e c us cv mI rP rules major _ _ _ _ _ rl _ _ hrec _ _ _ _ _ hrl _ _ _ _ _ _ _ _ ihm =>
    intro h
    have hargs := occDeep_getAppArgs_false names h
    have hmajFree : major.occDeep names = false := ihm (occDeep_getD_false names mI hargs)
    have hrlMem : rl ∈ rules := List.mem_of_find?_eq_some hrl
    obtain ⟨hfv, hfree⟩ := hin.recRhsFree c cv mI rP rules hrec rl hrlMem
    rw [occDeep_mkAppN, occDeep_instantiateLevelParams,
      occDeep_eq_exprMentionsAny_of_hasFvar_false names hfv, hfree, List.any_append,
      any_take_false_sc _ rP hargs,
      any_drop_false_sc _ rl.ctorParams (occDeep_getAppArgs_false names hmajFree)]
    rfl
  | rescueK _ _ hc _ _ _ _ _ _ _ hfab _ _ _ _ _ _ _ _ hfreeT =>
    intro hmaj
    subst hfab
    rw [occDeep_mkAppN]
    simp only [Expr.occDeep, hin.notMem_of_ctor hc, Bool.false_or]
    exact any_take_false_sc _ _ (occDeep_getAppArgs_false names (hfreeT hmaj))
  | rescueEta _ _ hc _ _ _ _ _ _ _ _ hfab _ _ _ _ _ _ _ hfreeT hprojFree =>
    intro hmaj
    subst hfab
    rw [occDeep_mkAppN]
    simp only [Expr.occDeep, hin.notMem_of_ctor hc, Bool.false_or]
    exact occDeep_etaFabArgsE (occDeep_getAppArgs_false names (hfreeT hmaj)) hmaj hprojFree
  | rescueAnd _ hc _ _ _ _ _ _ _ _ hfab _ _ _ _ _ _ _ _ hfreeT =>
    intro hmaj
    subst hfab
    rw [occDeep_mkAppN]
    simp only [Expr.occDeep, hin.notMem_of_ctor hc, List.any_append,
      occDeep_getAppArgs_false names (hfreeT hmaj), List.any_cons, List.any_nil, hmaj, Bool.or_self]
  | defEqClosedFree _ _ _ hbf _ _ _ _ _ _ _ _ _ _ _ hbfree =>
    intro _
    rw [occDeep_eq_exprMentionsAny_of_hasFvar_false names hbf]
    exact hbfree

/-- Target-side rescue transport obligations extending `PosTargetCerts` for `rescueK`,
`rescueEta`, and `rescueAnd`. -/
structure PosTargetRescueCerts (env : Env .anon) (ctx : NestCtx .anon) (d_circ dep : Nat) : Prop where
  rescueK : ∀ {major₁ major₂ tm tmaj fab₁ : KExpr} {recName : KKey}
      {cv : ConstantVal .anon} {mI rP : Nat} {rl : RecRule .anon} {cvj : ConstantVal .anon}
      {cnP cnF : Nat} {T : KKey} {tus ust : List Level} {cvT : ConstantVal .anon}
      {caps : IndCaps .anon},
    env.find? recName = some (.recInfo cv mI rP [rl]) →
    rl.k = true →
    env.find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
    (cvj.type.piResult).getAppFn = .const T tus →
    env.find? T = some (.indInfo cvT caps) →
    Infer env .io d_circ major₁ tm → Red env d_circ tm tmaj →
    tmaj.getAppFn = .const T ust →
    cvj.levelParams.length = ust.length →
    cnP ≤ tmaj.getAppArgs.length →
    fab₁ = Expr.mkAppN (.const rl.ctor ust) (tmaj.getAppArgs.take cnP) →
    PosRelExact ctx major₁ major₂ →
    ∃ fab₂, Red env dep major₂ fab₂ ∧ PosRelExact ctx fab₁ fab₂
  rescueEta : ∀ {major₁ major₂ tm tmaj fab₁ : KExpr} {recName : KKey}
      {cv : ConstantVal .anon} {mI rP : Nat} {rl : RecRule .anon} {cvj : ConstantVal .anon}
      {cnP cnF : Nat} {T : KKey} {tus ust : List Level} {cvT : ConstantVal .anon}
      {caps : IndCaps .anon},
    env.find? recName = some (.recInfo cv mI rP [rl]) →
    rl.eta = true →
    env.find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
    (cvj.type.piResult).getAppFn = .const T tus →
    env.find? T = some (.indInfo cvT caps) →
    Infer env .io d_circ major₁ tm → Red env d_circ tm tmaj →
    tmaj.getAppFn = .const T ust →
    tmaj.getAppArgs.length = caps.etaParams →
    ust.length = cvT.levelParams.length →
    capsNeverZero cvT.levelParams ust caps = true →
    fab₁ = Expr.mkAppN (.const rl.ctor ust)
      (etaFabArgsE env T ust tmaj.getAppArgs major₁ caps.etaFields) →
    PosRelExact ctx major₁ major₂ →
    ∃ fab₂, Red env dep major₂ fab₂ ∧ PosRelExact ctx fab₁ fab₂
  rescueAnd : ∀ {major₁ major₂ tm tmaj fab₁ : KExpr} {recName : KKey}
      {cv : ConstantVal .anon} {mI rP : Nat} {rl : RecRule .anon} {cvj : ConstantVal .anon}
      {cnP cnF : Nat} {tus ust : List Level} {cvT : ConstantVal .anon}
      {caps : IndCaps .anon},
    env.find? recName = some (.recInfo cv mI rP [rl]) →
    env.find? rl.ctor = some (.ctorInfo cvj cnP cnF) →
    (cvj.type.piResult).getAppFn = .const andName tus →
    env.find? andName = some (.indInfo cvT caps) →
    Infer env .io d_circ major₁ tm → Red env d_circ tm tmaj →
    tmaj.getAppFn = .const andName ust →
    tmaj.getAppArgs.length = cnP →
    cvj.levelParams.length = ust.length →
    AndRescueSlotsSem env rl.ctor cnP ust →
    fab₁ = Expr.mkAppN (.const rl.ctor ust)
      (tmaj.getAppArgs ++ [.proj andName 0 major₁, .proj andName 1 major₁]) →
    PosRelExact ctx major₁ major₂ →
    ∃ fab₂, Red env dep major₂ fab₂ ∧ PosRelExact ctx fab₁ fab₂

private theorem expr_eq_mkAppN_getAppFn_getAppArgs_sc :
    ∀ (e : KExpr), e = Expr.mkAppN e.getAppFn e.getAppArgs
  | .app f a => by
    simp only [Expr.getAppFn, Expr.getAppArgs]
    rw [mkAppN_append_sc]
    simp only [Expr.mkAppN]
    exact congrArg (Expr.app · a) (expr_eq_mkAppN_getAppFn_getAppArgs_sc f)
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

private theorem posHeadRedExt_inert_member_app {env : Env .anon} {names : List (Key .anon)}
    (hin : MemberInertEnv env names) {d : Nat} {m : KKey} {us : List Level} {ps : List KExpr}
    {w : KExpr}
    (hm : m ∈ names)
    (hps : ∀ x ∈ ps, ∃ j t, x = .fvar j t)
    (h : PosHeadRedExt env names d (Expr.mkAppN (.const m us) ps) w) :
    w = Expr.mkAppN (.const m us) ps := by
  suffices ∀ {e w}, PosHeadRedExt env names d e w →
      ∀ {ps : List KExpr}, (∀ x ∈ ps, ∃ j t, x = .fvar j t) →
      e = Expr.mkAppN (.const m us) ps → w = Expr.mkAppN (.const m us) ps from
    this h hps rfl
  intro e w h
  induction h with
  | base hb =>
    intro ps hps he; subst he
    exact hb.inert_member_app hin hm hps
  | trans _ _ ih1 ih2 => intro ps hps he; exact ih2 hps (ih1 hps he)
  | appFn _ ih =>
    intro ps hps he
    cases ps using List.reverseRecOn with
    | nil => simp [Expr.mkAppN] at he
    | append_singleton xs x =>
      rw [mkAppN_append_sc] at he
      simp only [Expr.mkAppN] at he
      injection he with hf ha
      have hxs : ∀ y ∈ xs, ∃ j t, y = .fvar j t := fun y hy => hps y (by simp [hy])
      have hf' := ih hxs hf
      rw [mkAppN_append_sc]; simp only [Expr.mkAppN]; rw [hf', ha]
  | projArg _ =>
    intro ps _ he
    cases ps using List.reverseRecOn with
    | nil => simp [Expr.mkAppN] at he
    | append_singleton xs x => rw [mkAppN_append_sc] at he; simp [Expr.mkAppN] at he
  | natSucc _ _ _ =>
    intro ps _ he
    have hfn := congrArg Expr.getAppFn he
    rw [Expr.getAppFn_mkAppN] at hfn
    simp only [Expr.getAppFn, Expr.const.injEq] at hfn
    have hdisj := hin.builtinsDisjoint natSuccName (by simp)
    have hmem : names.contains natSuccName = true := List.contains_iff_mem.mpr (hfn.1 ▸ hm)
    rw [hmem] at hdisj; cases hdisj
  | natPred _ _ _ =>
    intro ps _ he
    have hfn := congrArg Expr.getAppFn he
    rw [Expr.getAppFn_mkAppN] at hfn
    simp only [Expr.getAppFn, Expr.const.injEq] at hfn
    have hdisj := hin.builtinsDisjoint natPredName (by simp)
    have hmem : names.contains natPredName = true := List.contains_iff_mem.mpr (hfn.1 ▸ hm)
    rw [hmem] at hdisj; cases hdisj
  | natOp hmemBin _ _ _ _ _ _ =>
    intro ps _ he
    have hfn := congrArg Expr.getAppFn he
    rw [Expr.getAppFn_mkAppN] at hfn
    simp only [Expr.getAppFn, Expr.const.injEq] at hfn
    have hdisj := hin.builtinsDisjoint _ (List.mem_append_right _ hmemBin)
    have hmem' : names.contains _ = true := List.contains_iff_mem.mpr (hfn.1 ▸ hm)
    rw [hmem'] at hdisj; cases hdisj
  | natAddZero _ _ _ _ =>
    intro ps _ he
    have hfn := congrArg Expr.getAppFn he
    rw [Expr.getAppFn_mkAppN] at hfn
    simp only [Expr.getAppFn, Expr.const.injEq] at hfn
    have hdisj := hin.builtinsDisjoint natAddName (by simp)
    have hmem : names.contains natAddName = true := List.contains_iff_mem.mpr (hfn.1 ▸ hm)
    rw [hmem] at hdisj; cases hdisj
  | iota hfn hrec _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro ps _ he
    rw [he, Expr.getAppFn_mkAppN] at hfn
    simp only [Expr.getAppFn, Expr.const.injEq] at hfn
    obtain ⟨_, _, hind⟩ := hin.memInd m hm
    rw [hfn.1] at hind; rw [hind] at hrec; cases hrec
  | rescueK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnotMemApp _ =>
    intro ps _ he; exact absurd he (hnotMemApp m hm us ps)
  | rescueEta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnotMemApp _ _ =>
    intro ps _ he; exact absurd he (hnotMemApp m hm us ps)
  | rescueAnd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnotMemApp _ =>
    intro ps _ he; exact absurd he (hnotMemApp m hm us ps)
  | defEqClosedFree _ _ _ _ _ _ _ _ _ _ _ _ _ _ hafree _ =>
    intro ps _ he
    rw [he, exprMentionsAny_mkAppN] at hafree
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hafree
    have hmem : names.contains m = true := List.contains_iff_mem.mpr hm
    rw [hmem] at hafree; cases hafree.1

private theorem forall₂_getD_sc {α β : Type} {R : α → β → Prop} {d₁ : α} {d₂ : β}
    (hd : R d₁ d₂) :
    ∀ (i : Nat) {xs : List α} {ys : List β},
      List.Forall₂ R xs ys → R (xs.getD i d₁) (ys.getD i d₂)
  | _, [], [], .nil => hd
  | 0, _ :: _, _ :: _, .cons h _ => h
  | i + 1, _ :: _, _ :: _, .cons _ h => forall₂_getD_sc hd i h

private theorem forall₂_append_sc {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons ha _ ih => exact .cons ha ih

private theorem forall₂_take_sc {α β : Type} {R : α → β → Prop} :
    ∀ (n : Nat) {xs : List α} {ys : List β},
      List.Forall₂ R xs ys → List.Forall₂ R (xs.take n) (ys.take n)
  | 0, _, _, _ => .nil
  | _ + 1, [], [], .nil => .nil
  | n + 1, _ :: _, _ :: _, .cons ha h => .cons ha (forall₂_take_sc n h)

private theorem forall₂_drop_sc {α β : Type} {R : α → β → Prop} :
    ∀ (n : Nat) {xs : List α} {ys : List β},
      List.Forall₂ R xs ys → List.Forall₂ R (xs.drop n) (ys.drop n)
  | 0, _, _, h => h
  | _ + 1, [], [], .nil => .nil
  | n + 1, _ :: _, _ :: _, .cons _ h => forall₂_drop_sc n h

private theorem hasFvar_instantiateLevelParams_sc (lps : List LevelParam) (us : List Level) :
    ∀ {e : KExpr}, e.hasFvar = false → (e.instantiateLevelParams lps us).hasFvar = false := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
  | fvar _ _ => intro h; simp [Expr.hasFvar] at h
  | app f a ihf iha =>
    intro h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiateLevelParams, Expr.hasFvar, Bool.or_eq_false_iff]
    exact ⟨ihf h.1, iha h.2⟩
  | lam t b _ iht ihb =>
    intro h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiateLevelParams, Expr.hasFvar, Bool.or_eq_false_iff]
    exact ⟨iht h.1, ihb h.2⟩
  | forallE t b _ iht ihb =>
    intro h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiateLevelParams, Expr.hasFvar, Bool.or_eq_false_iff]
    exact ⟨iht h.1, ihb h.2⟩
  | letE t v b _ iht ihv ihb =>
    intro h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiateLevelParams, Expr.hasFvar, Bool.or_eq_false_iff]
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj _ _ s ihs => intro h; exact ihs h

/-- **Obligation 2C (`whnfTransportMentioning_exact_ext`)**: extends
`PosAugWhnf.whnfTransportMentioning_exact` from `PosHeadRed` to `PosHeadRedExt` (including
`rescueK`, `rescueEta`, `rescueAnd`, and `defEqClosedFree`). -/
theorem whnfTransportMentioning_exact_ext {env : Env .anon} {ctx : NestCtx .anon}
    {d_circ dep : Nat} {e₁ w₁ e₂ : KExpr}
    (hin : MemberInertEnv env ctx.names)
    (hcerts : PosTargetCerts env ctx d_circ dep)
    (hrescue : PosTargetRescueCerts env ctx d_circ dep)
    (hred : PosHeadRedExt env ctx.names d_circ e₁ w₁)
    (hrel : PosRelExact ctx e₁ e₂) :
    ∃ w₂, Red env dep e₂ w₂ ∧ PosRelExact ctx w₁ w₂ := by
  induction hred generalizing e₂ with
  | base hb => exact whnfTransportMentioning_exact hin hcerts hb hrel
  | trans _ _ ih1 ih2 =>
    obtain ⟨m₂, hm, hrelm⟩ := ih1 hrel
    obtain ⟨w₂, hw, hrelw⟩ := ih2 hrelm
    exact ⟨w₂, .trans hm hw, hrelw⟩
  | @appFn f1 f1' a1 hrf ih =>
    generalize he1 : Expr.app f1 a1 = e1 at hrel
    cases hrel with
    | app hf ha =>
      injection he1 with hfEq haEq
      subst hfEq haEq
      obtain ⟨f₂', hrf', hrelf'⟩ := ih hf
      exact ⟨.app f₂' _, .appFn hrf', .app hrelf' ha⟩
    | @fvarHole m us ps ty hm hus hps hps_fvar =>
      cases ps using List.reverseRecOn with
      | nil => simp [Expr.mkAppN] at he1
      | append_singleton xs x =>
        rw [mkAppN_append_sc] at he1
        simp only [Expr.mkAppN] at he1
        injection he1 with hf ha
        have hxs : ∀ y ∈ xs, ∃ j t, y = .fvar j t := fun y hy => by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
          have hj' : j < ctx.nP := by
            simp at hps; omega
          obtain ⟨t, ht⟩ := hps_fvar j hj'
          have hget : (xs ++ [x])[j]'(by simp; omega) = xs[j]'hj := List.getElem_append_left hj
          exact ⟨j, t, hget.symm.trans ht⟩
        have hfEq := posHeadRedExt_inert_member_app hin (List.getElem_mem hm) hxs (hf ▸ hrf)
        subst hfEq
        rw [ha]
        have hstep : Expr.app (Expr.mkAppN (.const (ctx.names[m]'hm) us) xs) x =
            Expr.mkAppN (.const (ctx.names[m]'hm) us) (xs ++ [x]) := by
          rw [mkAppN_append_sc]; rfl
        exact ⟨.fvar (ctx.nP + m) ty, .refl, by
          rw [hstep]
          exact .fvarHole hm hus hps hps_fvar⟩
    | bvar | fvarParam _ | fvarBinder _ | sort | const _ | lam _ _ | forallE _ _ | letE _ _ _ | lit | proj _ =>
      cases he1
  | projArg _ ih =>
    obtain ⟨s₂, rfl, hs⟩ := hrel.inv_proj_left
    obtain ⟨s₂', hrs', hrels'⟩ := ih hs
    exact ⟨.proj _ _ s₂', .projArg hrs', .proj hrels'⟩
  | natSucc hs _ hl ih =>
    have hnotMem := hin.builtinsDisjoint natSuccName (by simp)
    have hzero := hin.builtinsDisjoint natZeroName (by simp)
    obtain ⟨args₂, rfl, hfor⟩ := hrel.inv_mkAppN_const_nonMember hnotMem [_]
    cases hfor with
    | cons ha hnil =>
      cases hnil with
      | nil =>
        obtain ⟨w₂, hrw₂, hrelw⟩ := ih ha
        exact ⟨.lit (.natVal (_ + 1)),
          .natSucc hs hrw₂ (hrelw.rawNatLit?_eq hzero hl), .lit⟩
  | natPred hs _ hl ih =>
    have hnotMem := hin.builtinsDisjoint natPredName (by simp)
    have hzero := hin.builtinsDisjoint natZeroName (by simp)
    obtain ⟨args₂, rfl, hfor⟩ := hrel.inv_mkAppN_const_nonMember hnotMem [_]
    cases hfor with
    | cons ha hnil =>
      cases hnil with
      | nil =>
        obtain ⟨w₂, hrw₂, hrelw⟩ := ih ha
        exact ⟨.lit (.natVal (_ - 1)),
          .natPred hs hrw₂ (hrelw.rawNatLit?_eq hzero hl), .lit⟩
  | @natOp c a wa b wb r _ _ hmem hs _ hla _ hlb hr iha ihb =>
    have hnotMem := hin.builtinsDisjoint c (List.mem_append_right _ hmem)
    have hzero := hin.builtinsDisjoint natZeroName (by simp)
    obtain ⟨args₂, rfl, hfor⟩ := hrel.inv_mkAppN_const_nonMember hnotMem [a, b]
    cases hfor with
    | cons ha hrest =>
      cases hrest with
      | cons hb hnil =>
        cases hnil with
        | nil =>
          obtain ⟨wa₂, hrwa₂, hrelwa⟩ := iha ha
          obtain ⟨wb₂, hrwb₂, hrelwb⟩ := ihb hb
          have hrRel : PosRelExact ctx r r := by
            have hocc := occDeep_natOpResult hin hr
            have hfv : r.hasFvar = false := by
              rcases natOpResult_cases hr with ⟨_, rfl⟩ | rfl | rfl <;> rfl
            exact PosRelExact.of_closed_free hfv
              (by rw [← occDeep_eq_exprMentionsAny_of_hasFvar_false ctx.names hfv]; exact hocc)
          exact ⟨r,
            .natOp hmem hs hrwa₂ (hrelwa.rawNatLit?_eq hzero hla)
              hrwb₂ (hrelwb.rawNatLit?_eq hzero hlb) hr, hrRel⟩
  | natAddZero hs ha _ hl ih =>
    have hnotMem := hin.builtinsDisjoint natAddName (by simp)
    have hzero := hin.builtinsDisjoint natZeroName (by simp)
    obtain ⟨args₂, rfl, hfor⟩ := hrel.inv_mkAppN_const_nonMember hnotMem [_, _]
    cases hfor with
    | cons hb hrest =>
      cases hrest with
      | cons ha' hnil =>
        cases hnil with
        | nil =>
          obtain ⟨w₂, hrw₂, hrelw⟩ := ih ha'
          exact ⟨_, .natAddZero hs ha hrw₂ (hrelw.rawNatLit?_eq hzero hl), hb⟩
  | @iota e c us cv mI rP rules major cj usj _ _ _ rl _
      hfn hrec hlen hl _ hmfn hc hrl hmlen hfire hlv hpar hc1 hc2 hres hidx ihm =>
    have hnotMemC := hin.notMem_of_rec hrec
    have hnotMemCj := hin.notMem_of_ctor hc
    have heq : e = Expr.mkAppN (.const c us) e.getAppArgs := by
      conv => lhs; rw [expr_eq_mkAppN_getAppFn_getAppArgs_sc e, hfn]
    rw [heq] at hrel
    obtain ⟨args₂, rfl, hfor⟩ := hrel.inv_mkAppN_const_nonMember hnotMemC e.getAppArgs
    have hmRel := forall₂_getD_sc (d₁ := .bvar 0) (d₂ := .bvar 0) PosRelExact.bvar mI hfor
    obtain ⟨major₂, hrmaj₂, hrelmaj⟩ := ihm hmRel
    have hmajEq : major = Expr.mkAppN (.const cj usj) major.getAppArgs := by
      conv => lhs; rw [expr_eq_mkAppN_getAppFn_getAppArgs_sc major, hmfn]
    rw [hmajEq] at hrelmaj
    obtain ⟨margs₂, rfl, hform⟩ := hrelmaj.inv_mkAppN_const_nonMember hnotMemCj major.getAppArgs
    obtain ⟨hlv₂, hpar₂, hc1₂, hc2₂, residual₂, hres₂, hidx₂⟩ :=
      hcerts.iotaCert hrec hc hrl hfor hform hmajEq rfl hlv hpar hc1 hc2 hres hidx
    have hfn₂ : (Expr.mkAppN (.const c us) args₂).getAppFn = .const c us := by
      rw [Expr.getAppFn_mkAppN]; rfl
    have hargs₂ : (Expr.mkAppN (.const c us) args₂).getAppArgs = args₂ := by
      rw [Expr.getAppArgs_mkAppN]; rfl
    have hmfn₂ : (Expr.mkAppN (.const cj usj) margs₂).getAppFn = .const cj usj := by
      rw [Expr.getAppFn_mkAppN]; rfl
    have hmargs₂ : (Expr.mkAppN (.const cj usj) margs₂).getAppArgs = margs₂ := by
      rw [Expr.getAppArgs_mkAppN]; rfl
    have hstep := Red.iota hfn₂ hrec (by rw [hargs₂, ← hfor.length_eq]; exact hlen) hl
      (by rw [hargs₂]; exact hrmaj₂) hmfn₂ hc hrl
      (by rw [hmargs₂, ← hform.length_eq]; exact hmlen) hfire
      (by rw [hargs₂]; exact hlv₂)
      (by rw [hargs₂, hmargs₂]; exact hpar₂)
      (by rw [hargs₂]; exact hc1₂)
      (by rw [hmargs₂]; exact hc2₂)
      (by rw [hmargs₂]; exact hres₂)
      (by rw [hargs₂]; exact hidx₂)
    rw [hargs₂, hmargs₂] at hstep
    have hrlMem : rl ∈ rules := List.mem_of_find?_eq_some hrl
    have hrhsRel : PosRelExact ctx (rl.rhs.instantiateLevelParams cv.levelParams us)
        (rl.rhs.instantiateLevelParams cv.levelParams us) := by
      obtain ⟨hfv, hfree⟩ := hin.recRhsFree c cv mI rP rules hrec rl hrlMem
      exact PosRelExact.of_closed_free
        (hasFvar_instantiateLevelParams_sc cv.levelParams us hfv)
        (by rw [exprMentionsAny_instantiateLevelParams]; exact hfree)
    exact ⟨_, hstep,
      hrhsRel.mkAppN (forall₂_append_sc (forall₂_take_sc rP hfor)
        (forall₂_drop_sc rl.ctorParams hform))⟩
  | rescueK hrec hk hc hres hT hinf hredT hfn hl hle hfab _ _ _ _ _ _ _ _ _ =>
    exact hrescue.rescueK hrec hk hc hres hT hinf hredT hfn hl hle hfab hrel
  | rescueEta hrec heta hc hres hT hinf hredT hfn hlen hl hnz hfab _ _ _ _ _ _ _ _ _ =>
    exact hrescue.rescueEta hrec heta hc hres hT hinf hredT hfn hlen hl hnz hfab hrel
  | rescueAnd hrec hc hres hT hinf hredT hfn hlen hl hslots hfab _ _ _ _ _ _ _ _ _ =>
    exact hrescue.rescueAnd hrec hc hres hT hinf hredT hfn hlen hl hslots hfab hrel
  | defEqClosedFree hsp haf hab hbf hbb ha'f ha'b hb'f hb'b ha hra hb hrb hde hafree hbfree =>
    have he2 : e₂ = _ := hrel.eq_of_closed_free haf hafree
    subst he2
    exact ⟨_, .defEqClosed hsp haf hab hbf hbb ha'f ha'b hb'f hb'b ha hra hb hrb hde,
      PosRelExact.of_closed_free hbf hbfree⟩

/-- **Obligation 2D (`mkPosOraclePinned`)**: concrete positivity-stage oracle table with
`ann = inf = srt = none` and `wh` pinned to `whPin` (falling back to identity `e`, which is
unconditionally sound by `Red.refl` and trivially preserves `occDeep = false` and
`nestOcc = false`). -/
def mkPosOraclePinned (whPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)) : OracleTables where
  ann := fun _ _ _ => none
  inf := fun _ _ _ => none
  srt := fun _ _ _ => none
  wh  := fun env d e => some ((whPin env d e).getD e)

theorem oracleSound_mkPosOraclePinned
    {whPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    (hsound : ∀ env d e w, whPin env d e = some w → Red env d e w) :
    OracleSound (mkPosOraclePinned whPin) :=
  { ann := fun _ _ _ _ h => nomatch h
    inf := fun _ _ _ _ h => nomatch h
    srt := fun _ _ _ _ h => nomatch h
    wh := by
      intro env d e w hw
      simp only [mkPosOraclePinned, Option.some.injEq] at hw
      subst hw
      cases h : whPin env d e with
      | none => exact .refl
      | some w' => exact hsound env d e w' h }

theorem mkPosOraclePinned_whnf_eq
    (whPin : Env .anon → Nat → Expr .anon → Option (Expr .anon))
    (env : Env .anon) (d : Nat) (e : Expr .anon) :
    (oracleOps (mkPosOraclePinned whPin)).whnf env d e = .ok ((whPin env d e).getD e) :=
  oracleOps_whnf_of_some rfl

theorem mkPosOraclePinned_whnf_of_some
    {whPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    {env : Env .anon} {d : Nat} {e w : Expr .anon}
    (h : whPin env d e = some w) :
    (oracleOps (mkPosOraclePinned whPin)).whnf env d e = .ok w := by
  rw [mkPosOraclePinned_whnf_eq, h]; rfl

/-- Discharges `hwhnfOccFree` (`occDeep names = false` preservation across `(oracleOps T).whnf`)
for `mkPosOraclePinned whPin` whenever every pinned reduct comes from `PosHeadRedExt`. -/
theorem mkPosOraclePinned_occDeep_false
    {env : Env .anon} {names : List (Key .anon)}
    {whPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    (hin : MemberInertEnv env names)
    (hpinRed : ∀ d e w, whPin env d e = some w → PosHeadRedExt env names d e w) :
    ∀ d e w, (oracleOps (mkPosOraclePinned whPin)).whnf env d e = .ok w →
      e.occDeep names = false → w.occDeep names = false := by
  intro d e w hw he
  rw [mkPosOraclePinned_whnf_eq] at hw
  injection hw with hw
  subst hw
  cases h : whPin env d e with
  | none => simpa using he
  | some w' => exact (hpinRed d e w' h).pres_occDeep hin he

/-- Discharges `PosAugDischargedHyps.whnfFreeNestOcc` for `mkPosOraclePinned whPin` whenever
every pinned reduct on a `nestOcc = false` term preserves `nestOcc = false`. -/
theorem mkPosOraclePinned_nestOcc_false
    {env : Env .anon} {ctx : NestCtx .anon}
    {whPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    (hpinFree : ∀ d e w, whPin env d e = some w →
      e.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false →
      w.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false) :
    ∀ d e w, (oracleOps (mkPosOraclePinned whPin)).whnf env d e = .ok w →
      e.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false →
      w.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false := by
  intro d e w hw he
  rw [mkPosOraclePinned_whnf_eq] at hw
  injection hw with hw
  subst hw
  cases h : whPin env d e with
  | none => simpa using he
  | some w' => exact hpinFree d e w' h he

private theorem list_all_take_true {α : Type} (p : α → Bool) :
    ∀ (n : Nat) {xs : List α}, xs.all p = true → (xs.take n).all p = true
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true]
    exact ⟨h.1, list_all_take_true p n h.2⟩

private theorem list_all_drop_true {α : Type} (p : α → Bool) :
    ∀ (n : Nat) {xs : List α}, xs.all p = true → (xs.drop n).all p = true
  | 0, _, h => h
  | _ + 1, [], _ => rfl
  | n + 1, _ :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact list_all_drop_true p n h.2

private theorem noLetHeap_app_inv_sc {h : Heap F} {p pf pa : SV} (hnl : NoLetHeap h p)
    (ld : loadValue h p = .ok (.construct kexprEnum "App" [pf, pa])) :
    NoLetHeap h pf ∧ NoLetHeap h pa := by
  cases hnl with
  | app hld hf ha =>
    rw [hld] at ld; injection ld with hv; injection hv with _ _ hxs
    simp only [List.cons.injEq, and_true] at hxs; obtain ⟨rfl, rfl⟩ := hxs; exact ⟨hf, ha⟩
  | bvar hld | srt hld | lit hld | const hld _ | lam hld _ _ | forallE hld _ _ | proj hld _ =>
    rw [hld] at ld; simp at ld

private theorem noLetHeap_lam_inv_sc {h : Heap F} {p pt pb bi : SV} (hnl : NoLetHeap h p)
    (ld : loadValue h p = .ok (.construct kexprEnum "Lam" [pt, pb, bi])) :
    NoLetHeap h pt ∧ NoLetHeap h pb := by
  cases hnl with
  | lam hld ht hb =>
    rw [hld] at ld; injection ld with hv; injection hv with _ _ hxs
    simp only [List.cons.injEq, and_true] at hxs; obtain ⟨rfl, rfl, rfl⟩ := hxs; exact ⟨ht, hb⟩
  | bvar hld | srt hld | lit hld | const hld _ | app hld _ _ | forallE hld _ _ | proj hld _ =>
    rw [hld] at ld; simp at ld

private theorem noLetHeap_forall_inv_sc {h : Heap F} {p pt pb bi : SV} (hnl : NoLetHeap h p)
    (ld : loadValue h p = .ok (.construct kexprEnum "Forall" [pt, pb, bi])) :
    NoLetHeap h pt ∧ NoLetHeap h pb := by
  cases hnl with
  | forallE hld ht hb =>
    rw [hld] at ld; injection ld with hv; injection hv with _ _ hxs
    simp only [List.cons.injEq, and_true] at hxs; obtain ⟨rfl, rfl, rfl⟩ := hxs; exact ⟨ht, hb⟩
  | bvar hld | srt hld | lit hld | const hld _ | app hld _ _ | lam hld _ _ | proj hld _ =>
    rw [hld] at ld; simp at ld

private theorem noLetHeap_proj_inv_sc {h : Heap F} {p s idx x : SV} (hnl : NoLetHeap h p)
    (ld : loadValue h p = .ok (.construct kexprEnum "Proj" [s, idx, x])) :
    NoLetHeap h x := by
  cases hnl with
  | proj hld hx =>
    rw [hld] at ld; injection ld with hv; injection hv with _ _ hxs
    simp only [List.cons.injEq, and_true] at hxs; obtain ⟨rfl, rfl, rfl⟩ := hxs; exact hx
  | bvar hld | srt hld | lit hld | const hld _ | app hld _ _ | lam hld _ _ | forallE hld _ _ =>
    rw [hld] at ld; simp at ld

/-- **Obligation 2E (`NoLetHeap`-free `PosFieldOk` extraction)**:
discharges `PosFieldOk` directly from `PosAugTrace` WITHOUT requiring `NoLetHeap`, by splitting on
`w_nest.nestOcc ctx.names ctx.nP (ctx.hiAt 0)` in the `pi` and `contApp` branches and falling back
to `PosFieldOk.const` when `w_nest` is member-free (`k = .ordinary`). Also proves
`k ≠ .ordinary → nonOrd ≠ .field 0` simultaneously. -/
theorem posFieldOk_of_posAugTrace_noLetFree
    {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {cS : Core.ScopedCtx} [cS.TableKeyed]
    {ctx : NestCtx .anon} {b : Bytes.Address} {rc blocks : SV} {hStart : Heap F}
    {calls : List (Call F)}
    (hwf : cS.t.wf = true)
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hmeta : BlockPeerMeta cS ctx b)
    (hgood : Core.CoreGood cS calls)
    (hnd : ctx.names.Nodup)
    (hparamsLen : ctx.params.length = ctx.nP)
    (hbas : ∀ h, Heap.Extends hStart h → RepList addrListEnum (Bytes.RepAddressRef addrTy) h [b] blocks)
    (hwhnfFree : ∀ d e w, (oracleOps T).whnf cS.env d e = .ok w →
      e.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false →
      w.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false)
    (hwhnfTr : ∀ {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr},
      rulesJ.whnf cS.env d_circ e_raw w_raw →
      PosRel ctx d_circ dep e_raw e_nest →
      ∃ w_nest, (oracleOps T).whnf cS.env dep e_nest = .ok w_nest ∧
        PosRel ctx d_circ dep w_raw w_nest)
    (hcont : ∀ {n : Key .anon} {usE : List Level} {args_nest : List KExpr} {nPc : Nat},
      ctx.names.contains n = false →
      nPc ≤ args_nest.length →
      (args_nest.drop nPc).all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true →
      (Expr.mkAppN (.const n usE) args_nest).nestOcc ctx.names ctx.nP (ctx.hiAt 0) = true →
      ∃ (nIdx : Nat) (ctyE : Expr .anon) (ctors : List (ConstantVal .anon × Nat)),
        nestContainer ctx n = some (nPc, ctors) ∧
        nestCtorsResolved ctx.find? n = true ∧
        n ≠ quotName ∧
        (args_nest.take nPc).all (fun x => x.bvarB == 0 && x.fvarB ≤ ctx.hiAt 0) = true ∧
        nestInstTypeAt (m := CheckM .anon) eqLvl ctx (ctx.hiAt 0) ⟨n, usE, args_nest.take nPc⟩ =
          .ok (nIdx, ctyE) ∧
        args_nest.length = nPc + nIdx ∧
        ∃ fuel₀, ContKeyOk eqLvl (oracleOps T) cS.env ctx fuel₀ [] [] n usE (args_nest.take nPc) nPc ctyE) :
    ∀ {d : Nat} {types dom nonOrd : SV} {h h' : Heap F},
      PosAugTrace calls rc blocks d types dom nonOrd h h' →
      ∀ {d_circ dep kb : Nat} {Γ : Nat → KExpr} {e_raw e_nest : KExpr},
        Heap.Extends hStart h →
        Core.RCRep cS.t cS.lim h rc →
        Core.TypesRep cS.κ Γ h d_circ types →
        Core.GhostScoped Γ d_circ →
        Core.Tm cS.κ d_circ Γ h 0 e_raw dom →
        PosRel ctx d_circ dep e_raw e_nest →
        ∃ fuelMin : Nat, ∀ fuel ≥ fuelMin,
          ∃ k w,
            PosFieldOk eqLvl (oracleOps T) cS.env ctx fuel [] [] dep kb e_nest k w ∧
            (k ≠ .ordinary → nonOrd ≠ .field 0) := by
  have hcaddrNotMem :
      ∀ {a : Bytes.Address} {ca : SV} {h₀ h₁ : Heap F},
        Heap.Extends hStart h₀ →
        Bytes.RepAddressRef addrTy h₀ a ca →
        ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocks] h₀ (.field 0) h₁ →
        ctx.names.contains (cS.κ (ixAddr a)) = false :=
    caddrNotMem_of_scoped hwf hlf hmeta hgood hbas
  have hmemPos := @memBlockPos_of_scoped cS _ ctx b blocks hStart calls hlf hmeta hgood hbas
  have hmemNeg := @memBlockNeg_of_scoped cS _ ctx b blocks hStart calls hwf hlf hmeta hgood hbas
  have hnotPiFvar : ∀ (i : Nat) (ty : KExpr) (args : List KExpr) (a b : KExpr) (bm : BinderMeta),
      Expr.mkAppN (.fvar i ty) args ≠ .forallE a b bm := by
    intro i ty args a b bm hEq
    cases args using List.reverseRecOn with
    | nil => simp [Expr.mkAppN] at hEq
    | append_singleton xs x => rw [mkAppN_append_sc] at hEq; simp [Expr.mkAppN] at hEq
  have hnotPiConst : ∀ (c : KKey) (us : List Level) (args : List KExpr) (a b : KExpr) (bm : BinderMeta),
      Expr.mkAppN (.const c us) args ≠ .forallE a b bm := by
    intro c us args a b bm hEq
    cases args using List.reverseRecOn with
    | nil => simp [Expr.mkAppN] at hEq
    | append_singleton xs x => rw [mkAppN_append_sc] at hEq; simp [Expr.mkAppN] at hEq
  have hallFree : ∀ {xs ys : List KExpr}, List.Forall₂ (PosRelExpr ctx) xs ys →
      (∀ x ∈ xs, exprMentionsAny ctx.names x = false) →
      ys.all (fun y => !y.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true := by
    intro xs ys h
    induction h with
    | nil => intro _; rfl
    | @cons x y _ _ hxy _ ih =>
      intro hall
      have hx := hall _ List.mem_cons_self
      have hy : y.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false := by
        rw [hxy.nestOcc_eq_mentionsAny]; exact hx
      simp [hy, ih (fun z hz => hall z (List.mem_cons_of_mem _ hz))]
  intro d types dom nonOrd h h' tr
  induction tr with
  | free hzero =>
    intro d_circ dep kb Γ e_raw e_nest hext _ _ _ htm hrel
    obtain ⟨w, hw, hfree⟩ := freeBridge_of_whnfFree hcaddrNotMem hwhnfFree hext htm hzero hrel
    exact ⟨1, fun fuel hfl => by
      cases fuel with
      | zero => omega
      | succ f => exact ⟨.ordinary, _, .const hw (by simpa using hfree), fun h => absurd rfl h⟩⟩
  | whnfFree hdom _ hwhnf hw =>
    intro d_circ dep kb Γ e_raw e_nest hext hrc hty hsc htm hrel
    have e01 := hdom.heap_extends
    obtain ⟨w_raw, hw_tm, hred⟩ := scoped_whnf_rulesJ (hrc.mono e01) (hty.mono e01) hsc hef hlf
      (whnfGood_of_coreGood_sub hgood hwhnf) (htm.mono e01)
    obtain ⟨w_nest, hwh, _, _, hre⟩ := hwhnfTr hred hrel
    have hfree_raw := expr_mentions_block_zero_any hcaddrNotMem (hext.trans (e01.trans hwhnf.heap_extends))
      hw_tm hw
    have hfree_nest : w_nest.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false := by
      rw [hre.nestOcc_eq_mentionsAny, hfree_raw]
    exact ⟨1, fun fuel hfl => by
      cases fuel with
      | zero => omega
      | succ f => exact ⟨.ordinary, _, .const hwh (by simpa using hfree_nest), fun h => absurd rfl h⟩⟩
  | pi hdom _ hwhnf hw _ hload hidom hcons hrec ih =>
    intro d_circ dep kb Γ e_raw e_nest hext hrc hty hsc htm hrel
    have e01 := hdom.heap_extends
    have e12 := hwhnf.heap_extends
    have e23 := hw.heap_extends
    have e34 := hidom.heap_extends
    have e45 : Heap.Extends _ _ := hcons ▸ Heap.Extends.snoc _ _
    obtain ⟨w_raw, hw_tm, hred⟩ := scoped_whnf_rulesJ (hrc.mono e01) (hty.mono e01) hsc hef hlf
      (whnfGood_of_coreGood_sub hgood hwhnf) (htm.mono e01)
    obtain ⟨w_nest, hwh, hnp, hdep, hre⟩ := hwhnfTr hred hrel
    cases hocc : w_nest.nestOcc ctx.names ctx.nP (ctx.hiAt 0) with
    | false =>
      exact ⟨1, fun fuel hfl => by
        cases fuel with
        | zero => omega
        | succ f => exact ⟨.ordinary, _, .const hwh (by simpa using hocc), fun h => absurd rfl h⟩⟩
    | true =>
      obtain ⟨a_raw, b_raw, ℓ, rfl, ha_tm, hb_tm, _⟩ := (hw_tm.mono e23).forallE_of_load hload
      obtain ⟨a_nest, b_nest, bm, rfl, ha_rel, hb_rel⟩ := hre.inv_forallE_left
      have ha_free_raw := expr_mentions_block_zero_any hcaddrNotMem (hext.trans (e01.trans (e12.trans e23)))
        ha_tm hidom
      have ha_free_nest : a_nest.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false := by
        rw [ha_rel.nestOcc_eq_mentionsAny, ha_free_raw]
      have hrelStep := (PosRel.hrelForall ⟨hnp, hdep, hre⟩).2
      have e14 := e01.trans (e12.trans (e23.trans e34))
      obtain ⟨e5, hΓ', hsc'⟩ := Decl.push_binder_types (ha_tm.mono e34) (hty.mono e14) hsc
      have hb_tm' : Core.Tm cS.κ (d_circ + 1) (Core.Ghost.extend Γ d_circ a_raw) _ 0
          (b_raw.instantiate1 (.fvar d_circ a_raw)) _ :=
        (hb_tm.mono (e34.trans e5)).open_body (Core.Ghost.extend_at Γ d_circ a_raw)
          (Core.Ghost.extend_below Γ d_circ a_raw)
      rw [← hcons] at e5 hΓ' hb_tm'
      obtain ⟨fMin, hih⟩ := ih (kb := kb + 1)
        (hext.trans (e14.trans e5))
        (hrc.mono (e14.trans e5)) hΓ' hsc' hb_tm' hrelStep
      exact ⟨fMin + 1, fun fuel hfl => by
        cases fuel with
        | zero => omega
        | succ f =>
          obtain ⟨k, nb, hpk, hnon⟩ := hih f (by omega)
          exact ⟨k, .forallE a_nest (nb.abstract1 dep) bm,
            .pi hwh (by simpa using hocc) (by simpa using ha_free_nest) hpk, hnon⟩⟩
  | memberApp hdom _ hwhnf hw _ hloadW hnotPi hspine hloadH hci hloadCi hmem hlen hvalid =>
    intro d_circ dep kb Γ e_raw e_nest hext hrc hty hsc htm hrel
    have e01 := hdom.heap_extends
    have e12 := hwhnf.heap_extends
    have e23 := hw.heap_extends
    have e34 := hspine.heap_extends
    obtain ⟨w_raw, hw_tm, hred⟩ := scoped_whnf_rulesJ (hrc.mono e01) (hty.mono e01) hsc hef hlf
      (whnfGood_of_coreGood_sub hgood hwhnf) (htm.mono e01)
    obtain ⟨w_nest, hwh, hnp, hdep, hre⟩ := hwhnfTr hred hrel
    cases hocc : w_nest.nestOcc ctx.names ctx.nP (ctx.hiAt 0) with
    | false =>
      exact ⟨1, fun fuel hfl => by
        cases fuel with
        | zero => omega
        | succ f => exact ⟨.ordinary, _, .const hwh (by simpa using hocc), fun h => absurd rfl h⟩⟩
    | true =>
      obtain ⟨H, args_raw, hH_tm, hargs_rep, rfl, hargs_lt⟩ :=
        collect_spine_tm_bounded hgood.bounded hspine (hw_tm.mono e23)
      obtain ⟨a, us_raw, rfl, ha_ref, _⟩ := hH_tm.const_of_load hloadH
      have hext4 := hext.trans (e01.trans (e12.trans (e23.trans e34)))
      obtain ⟨m, nIdx, hm, hname, harity, hsum_lt, hgetCi⟩ :=
        hmemPos hext4 ha_ref hci hloadCi hmem
      obtain ⟨hge, ty, idx_args_nest, rfl, hfor_idx⟩ :=
        hre.inv_mkAppN_const_member hnd hm hname args_raw
      have e47 := hci.heap_extends.trans (hmem.heap_extends.trans hlen.heap_extends)
      have ha_ref7 := Bytes.repAddressRef_heapMono₂ addrTy e47 ha_ref
      have hargs_rep7 := hargs_rep.mono (fun _ _ _ _ ext r => r.mono ext) e47
      obtain ⟨hlenEq, hdropFree⟩ :=
        check_valid_ind_app_arity_and_idxFree hcaddrNotMem hgetCi (hext4.trans e47) ha_ref7 hargs_rep7
          hargs_lt hsum_lt hvalid
      have hhole : nestHoleAt ctx [] (ctx.nP + m) =
          some ⟨⟨ctx.names[m]'hm, ctx.lps.map .param, ctx.params⟩, ctx.nP⟩ := by
        simp [nestHoleAt, NestCtx.rootHoles, hm]
      have hfn : (Expr.mkAppN (.fvar (ctx.nP + m) ty) idx_args_nest).getAppFn =
          .fvar (ctx.nP + m) ty := by rw [Expr.getAppFn_mkAppN]; rfl
      have hargsNest : (Expr.mkAppN (.fvar (ctx.nP + m) ty) idx_args_nest).getAppArgs =
          idx_args_nest := by rw [Expr.getAppArgs_mkAppN]; rfl
      have hidxFree : idx_args_nest.all
          (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true :=
        hallFree hfor_idx hdropFree
      have hlenIdx : idx_args_nest.length + ctx.params.length = nestArity ctx (ctx.names[m]'hm) := by
        have hlenDrop : idx_args_nest.length = (args_raw.drop ctx.nP).length := hfor_idx.length_eq.symm
        rw [hlenDrop, List.length_drop, hparamsLen, hname, ← harity]; omega
      exact ⟨1, fun fuel hfl => by
        cases fuel with
        | zero => omega
        | succ f =>
          exact ⟨_, Expr.mkAppN (.fvar (ctx.nP + m) ty) idx_args_nest,
            .holeApp hwh (by simpa using hocc) (hnotPiFvar _ _ _) hfn hhole
              (by simpa [hargsNest] using hidxFree) (by simpa [hargsNest] using hlenIdx),
            fun _ => by intro h0; exact one_ne_zero (Aiur.Value.field.inj h0)⟩⟩
  | contApp hdom _ hwhnf hw _ hloadW hnotPi hspine hloadH hci hloadCi hnotMem hvmem halen hge hdrop hidxFreeV _ =>
    intro d_circ dep kb Γ e_raw e_nest hext hrc hty hsc htm hrel
    have e01 := hdom.heap_extends
    have e12 := hwhnf.heap_extends
    have e23 := hw.heap_extends
    have e34 := hspine.heap_extends
    obtain ⟨w_raw, hw_tm, hred⟩ := scoped_whnf_rulesJ (hrc.mono e01) (hty.mono e01) hsc hef hlf
      (whnfGood_of_coreGood_sub hgood hwhnf) (htm.mono e01)
    obtain ⟨w_nest, hwh, hnp, hdep, hre⟩ := hwhnfTr hred hrel
    cases hocc : w_nest.nestOcc ctx.names ctx.nP (ctx.hiAt 0) with
    | false =>
      exact ⟨1, fun fuel hfl => by
        cases fuel with
        | zero => omega
        | succ f => exact ⟨.ordinary, _, .const hwh (by simpa using hocc), fun h => absurd rfl h⟩⟩
    | true =>
      obtain ⟨H, args_raw, hH_tm, hargs_rep, rfl, hargs_lt⟩ :=
        collect_spine_tm_bounded hgood.bounded hspine (hw_tm.mono e23)
      obtain ⟨a, us_raw, rfl, ha_ref, _⟩ := hH_tm.const_of_load hloadH
      have hext4 := hext.trans (e01.trans (e12.trans (e23.trans e34)))
      obtain ⟨hnotMemKey, nPc, hcnp, hnPc_lt⟩ := hmemNeg hext4 ha_ref hci hloadCi hnotMem hvmem
      subst hcnp
      obtain ⟨args_nest, rfl, hfor_args⟩ := hre.inv_mkAppN_const_nonMember hnotMemKey args_raw
      have e46 := hci.heap_extends.trans hnotMem.heap_extends
      have hargs_rep6 := hargs_rep.mono (fun _ _ _ _ ext r => r.mono ext) e46
      obtain ⟨csLen, evLen, _, _⟩ := halen
      obtain ⟨hvalLen, hm67⟩ := Lib.Lists.length_spec
        (by rw [Obs.Names.«Lists::length<&KernelTypes::KExprNode>».symbol]; exact evLen)
        (by rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol]; exact hargs_rep6)
      subst hm67
      rw [hvalLen] at hge
      obtain ⟨csGe, evGe, _, _⟩ := hge
      obtain ⟨_, _, hltSpec, _, _⟩ := Lib.less_than_fields_field evGe
      have hnPc_le_raw : nPc ≤ args_raw.length := by
        have h1 : ZMod.val (args_raw.length : F) = args_raw.length := ZMod.val_natCast_of_lt hargs_lt
        have h2 : ZMod.val (nPc : F) = nPc := ZMod.val_natCast_of_lt hnPc_lt
        have hneLt : ¬ (ZMod.val (args_raw.length : F) < ZMod.val (nPc : F)) := by
          intro hlt; cases hltSpec.2 hlt
        omega
      have hnPc_le : nPc ≤ args_nest.length := by rw [← hfor_args.length_eq]; exact hnPc_le_raw
      have hargs_rep8 := hargs_rep6.mono (fun _ _ _ _ ext r => r.mono ext) evGe.heap_extends
      obtain ⟨csDrop, evDrop, _, _⟩ := hdrop
      have hvalDrop : ZMod.val (nPc : F) = nPc := ZMod.val_natCast_of_lt hnPc_lt
      have hdropSpec := Lib.Lists.drop_spec (t := .ptr (.named "KernelTypes::KExprNode" []))
        (R := fun h₀ X p₀ => Core.Tm cS.κ d_circ Γ h₀ 0 X p₀) nPc hvalDrop
        (by rw [Obs.Names.«Lists::drop<&KernelTypes::KExprNode>».symbol]; exact evDrop)
        (by rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol]; exact hargs_rep8)
      rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol, hvalDrop] at hdropSpec
      obtain ⟨_, hdropRep, hm89⟩ := hdropSpec
      subst hm89
      have hext8 := hext4.trans (e46.trans evGe.heap_extends)
      have hdropFreeRaw := list_any_mentions_block_zero_any hcaddrNotMem hext8 hdropRep hidxFreeV
      have hdropFreeNest : (args_nest.drop nPc).all
          (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true :=
        hallFree (forall₂_drop_sc nPc hfor_args) hdropFreeRaw
      obtain ⟨nIdx, ctyE, ctors, hnc, hres, hnq, hscope, hinst, hlenA, fuel₀, hck⟩ :=
        hcont hnotMemKey hnPc_le hdropFreeNest hocc
      exact ⟨fuel₀ + 1, fun fuel hfl => by
        cases fuel with
        | zero => omega
        | succ f =>
          have hargsEq : (Expr.mkAppN (.const (cS.κ (ixAddr a)) us_raw) args_nest).getAppArgs =
              args_nest := by rw [Expr.getAppArgs_mkAppN]; rfl
          exact ⟨.nested (kb != 0), Expr.mkAppN (.const (cS.κ (ixAddr a)) us_raw) args_nest,
            PosFieldOk.contApp (prog := []) (active := []) hwh (by simpa using hocc) (hnotPiConst _ _ _)
              (by rw [Expr.getAppFn_mkAppN]; rfl)
              hnotMemKey hnc hres (by rw [hargsEq]; exact hnPc_le)
              (by rw [hargsEq]; simpa using hdropFreeNest) hnq
              (by rw [hargsEq]; simpa using hscope)
              (by rw [hargsEq]; simpa using hinst)
              (by rw [hargsEq]; exact hlenA)
              (by rw [hargsEq]; exact hck.mono_fuel (fuel' := f) (by omega)),
            fun _ => by intro h0; exact one_ne_zero (Aiur.Value.field.inj h0)⟩⟩

private theorem loadValue_mono_sc {h₁ h₂ : Heap F} {p v : SV}
    (ext : Heap.Extends h₁ h₂) (hld : loadValue h₁ p = .ok v) :
    loadValue h₂ p = .ok v := by
  cases p with
  | ptr t i =>
    simp only [loadValue] at hld ⊢
    cases hg : h₁[i]? with
    | none => rw [hg] at hld; cases hld
    | some w => rw [hg] at hld; rw [ext.getElem?_eq hg]; exact hld
  | _ => simp [loadValue] at hld

private theorem noLetHeap_load_of_extends {h h' : Heap F} {e v : SV}
    (hnl : NoLetHeap h e) (ext : Heap.Extends h h') (ld : loadValue h' e = .ok v) :
    loadValue h e = .ok v := by
  cases hnl with
  | bvar h0 | srt h0 | lit h0 | const h0 _ | app h0 _ _ | lam h0 _ _ | forallE h0 _ _ | proj h0 _ =>
    have h1 := loadValue_mono_sc ext h0
    rw [h1] at ld
    injection ld with hv
    subst hv
    exact h0

private theorem expr_lbr_other_zero_sc {h h' : Heap F} {e v r : SV} {cs : List (Call F)}
    (ld : loadValue h e = .ok v)
    (n1 : ∀ vs : List SV, vs.length = 1 → v ≠ .construct kexprEnum "BVar" vs)
    (n2 : ∀ vs : List SV, vs.length = 2 → v ≠ .construct kexprEnum "App" vs)
    (n3 : ∀ vs : List SV, vs.length = 3 → v ≠ .construct kexprEnum "Lam" vs)
    (n4 : ∀ vs : List SV, vs.length = 3 → v ≠ .construct kexprEnum "Forall" vs)
    (n5 : ∀ vs : List SV, vs.length = 3 → v ≠ .construct kexprEnum "Let" vs)
    (n6 : ∀ vs : List SV, vs.length = 3 → v ≠ .construct kexprEnum "Proj" vs)
    (ev : ObsFn Obs.W "KernelSubst::expr_lbr" [e] h r h' cs) :
    r = .field 0 := by
  match Obs.«KernelSubst::expr_lbr».obs ev with
  | .Srt (he49 := hr) .. => exact hr
  | .Const (he71 := hr) .. => exact hr
  | .Lit (he87 := hr) .. => exact hr
  | .BVar (ld12 := ld') .. => exact (n1 _ rfl (Except.ok.inj (ld.symm.trans ld'))).elim
  | .App (ld12 := ld') .. => exact (n2 _ rfl (Except.ok.inj (ld.symm.trans ld'))).elim
  | .Lam (ld12 := ld') .. => exact (n3 _ rfl (Except.ok.inj (ld.symm.trans ld'))).elim
  | .Forall (ld12 := ld') .. => exact (n4 _ rfl (Except.ok.inj (ld.symm.trans ld'))).elim
  | .Let (ld12 := ld') .. => exact (n5 _ rfl (Except.ok.inj (ld.symm.trans ld'))).elim
  | .Proj (ld12 := ld') .. => exact (n6 _ rfl (Except.ok.inj (ld.symm.trans ld'))).elim

private theorem ltf_one_contradiction_zero {c : SV} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn Obs.W "UInt32::less_than_fields" [c, .field 0] h (.field 1) h' cs) : False := by
  obtain ⟨x, y, _, hy, _, _, hr, _⟩ := Core.SubstAux.ltf ev
  injection hy with hy; subst hy
  have hlt := Core.SubstAux.ltf_one hr.symm
  rw [ZMod.val_zero] at hlt
  omega

/-- `NoLetHeap` preservation across `KernelSubst::expr_lift`. -/
theorem noLetHeap_expr_lift :
    ∀ (fuel : Nat) {e s c r : SV} {h h' : Heap F} {cs : List (Call F)},
      cs.length ≤ fuel →
      NoLetHeap h e →
      ObsFn Obs.W "KernelSubst::expr_lift" [e, s, c] h r h' cs →
      NoLetHeap h' r
  | fuel, e, s, c, r, h, h', cs, hlen, hnl, ev => by
    match Obs.«KernelSubst::expr_lift».obs ev with
    | .n0 (he16 := hr) (he17 := hh) .. =>
      subst hr hh; exact hnl
    | .other_n0 (ev36 := e1) (ev59 := e2) (he81 := hr) (he82 := hh) .. =>
      subst hr hh; exact hnl.mono (e1.heap_extends.trans e2.heap_extends)
    | .other_n1_BVar (he_zxuqhldl := hr) (hm_jxognspy := hm) .. =>
      subst hr hm
      exact .bvar (by simp [loadValue]; rfl)
    | .other_n1_App (ev36 := e1) (ev59 := e2)
        (ld_wtarinpb := ld) (he_lhthkmdy := hr) (hm_lkqgdqjj := hm)
        (ev_dldoddhd := e3) (ev_bretmskq := e4) (hc_dlddceds := hc) .. =>
      subst hr hm
      have e12 := e1.heap_extends.trans e2.heap_extends
      have ⟨hnlf, hnla⟩ := noLetHeap_app_inv_sc (hnl.mono e12) ld
      cases fuel with
      | zero => rw [hc] at hlen; simp at hlen
      | succ f =>
        have hf := noLetHeap_expr_lift f (by rw [hc] at hlen; simp at hlen; omega) hnlf e3
        have ha := noLetHeap_expr_lift f (by rw [hc] at hlen; simp at hlen; omega)
          (hnla.mono e3.heap_extends) e4
        exact .app (by simp [loadValue])
          (hf.mono (e4.heap_extends.trans (Heap.Extends.snoc _ _)))
          (ha.mono (Heap.Extends.snoc _ _))
    | .other_n1_Lam (ev36 := e1) (ev59 := e2) (ld_wtarinpb := ld)
        (he_eawjwxzg := hr) (hm_fjzjufvc := hm) (ev_dinjqkux := e3) (ev_jjaxcdue := e4)
        (hc_zxxtlxny := hc) .. =>
      subst hr hm
      have e12 := e1.heap_extends.trans e2.heap_extends
      have ⟨hnlt, hnlb⟩ := noLetHeap_lam_inv_sc (hnl.mono e12) ld
      cases fuel with
      | zero => rw [hc] at hlen; simp at hlen
      | succ f =>
        have ht := noLetHeap_expr_lift f (by rw [hc] at hlen; simp at hlen; omega) hnlt e3
        have hb := noLetHeap_expr_lift f (by rw [hc] at hlen; simp at hlen; omega)
          (hnlb.mono e3.heap_extends) e4
        exact .lam (by simp [loadValue]; rfl)
          (ht.mono (e4.heap_extends.trans (Heap.Extends.snoc _ _)))
          (hb.mono (Heap.Extends.snoc _ _))
    | .other_n1_Forall (ev36 := e1) (ev59 := e2) (ld_wtarinpb := ld)
        (he_wljmpcwa := hr) (hm_lnuidxgg := hm) (ev_hgsapotx := e3) (ev_gssmelog := e4)
        (hc_wnqbyufa := hc) .. =>
      subst hr hm
      have e12 := e1.heap_extends.trans e2.heap_extends
      have ⟨hnlt, hnlb⟩ := noLetHeap_forall_inv_sc (hnl.mono e12) ld
      cases fuel with
      | zero => rw [hc] at hlen; simp at hlen
      | succ f =>
        have ht := noLetHeap_expr_lift f (by rw [hc] at hlen; simp at hlen; omega) hnlt e3
        have hb := noLetHeap_expr_lift f (by rw [hc] at hlen; simp at hlen; omega)
          (hnlb.mono e3.heap_extends) e4
        exact .forallE (by simp [loadValue]; rfl)
          (ht.mono (e4.heap_extends.trans (Heap.Extends.snoc _ _)))
          (hb.mono (Heap.Extends.snoc _ _))
    | .other_n1_Let (ev36 := e1) (ev59 := e2) (ld_wtarinpb := ld) .. =>
      exfalso
      cases hnl.mono (e1.heap_extends.trans e2.heap_extends) with
      | bvar hld | srt hld | lit hld | const hld _ | app hld _ _ | lam hld _ _
      | forallE hld _ _ | proj hld _ => rw [hld] at ld; simp at ld
    | .other_n1_Proj (ev36 := e1) (ev59 := e2) (ld_wtarinpb := ld)
        (he_wfuvnwup := hr) (hm_rhzmdxhb := hm) (ev_oofnxjme := e3) (hc_ufbwpkdo := hc) .. =>
      subst hr hm
      have e12 := e1.heap_extends.trans e2.heap_extends
      have hnlx := noLetHeap_proj_inv_sc (hnl.mono e12) ld
      cases fuel with
      | zero => rw [hc] at hlen; simp at hlen
      | succ f =>
        have hx := noLetHeap_expr_lift f (by rw [hc] at hlen; simp at hlen; omega) hnlx e3
        exact .proj (by simp [loadValue]; exact ⟨rfl, rfl⟩) (hx.mono (Heap.Extends.snoc _ _))
    | .other_n1_other (ev36 := e1) (ev59 := e2) (ld_wtarinpb := ld) (hne_nctsiiom := n1)
        (hne_hhkiegac := n2) (hne_mlwerijc := n3) (hne_ttyzfnqz := n4) (hne_pcthgpyl := n5)
        (hne_wsdscrdh := n6) .. =>
      exfalso
      have ld0 := noLetHeap_load_of_extends hnl (e1.heap_extends.trans e2.heap_extends) ld
      have hlbr := expr_lbr_other_zero_sc ld0 n1 n2 n3 n4 n5 n6 e1
      rw [hlbr] at e2
      exact ltf_one_contradiction_zero e2

/-- `NoLetHeap` preservation across `KernelSubst::expr_lower`. -/
theorem noLetHeap_expr_lower :
    ∀ (fuel : Nat) {e s c r : SV} {h h' : Heap F} {cs : List (Call F)},
      cs.length ≤ fuel →
      NoLetHeap h e →
      ObsFn Obs.W "KernelSubst::expr_lower" [e, s, c] h r h' cs →
      NoLetHeap h' r
  | fuel, e, s, c, r, h, h', cs, hlen, hnl, ev => by
    match Obs.«KernelSubst::expr_lower».obs ev with
    | .n0 (he16 := hr) (he17 := hh) .. =>
      subst hr hh; exact hnl
    | .other_n0 (ev36 := e1) (ev59 := e2) (he81 := hr) (he82 := hh) .. =>
      subst hr hh; exact hnl.mono (e1.heap_extends.trans e2.heap_extends)
    | .other_n1_BVar (he_zxuqhldl := hr) (hm_jxognspy := hm) .. =>
      subst hr hm
      exact .bvar (by simp [loadValue]; rfl)
    | .other_n1_App (ev36 := e1) (ev59 := e2) (ld_wtarinpb := ld)
        (he_lhthkmdy := hr) (hm_lkqgdqjj := hm) (ev_ozlepaea := e3) (ev_lnvpubyf := e4)
        (hc_dlddceds := hc) .. =>
      subst hr hm
      have e12 := e1.heap_extends.trans e2.heap_extends
      have ⟨hnlf, hnla⟩ := noLetHeap_app_inv_sc (hnl.mono e12) ld
      cases fuel with
      | zero => rw [hc] at hlen; simp at hlen
      | succ f =>
        have hf := noLetHeap_expr_lower f (by rw [hc] at hlen; simp at hlen; omega) hnlf e3
        have ha := noLetHeap_expr_lower f (by rw [hc] at hlen; simp at hlen; omega)
          (hnla.mono e3.heap_extends) e4
        exact .app (by simp [loadValue])
          (hf.mono (e4.heap_extends.trans (Heap.Extends.snoc _ _)))
          (ha.mono (Heap.Extends.snoc _ _))
    | .other_n1_Lam (ev36 := e1) (ev59 := e2) (ld_wtarinpb := ld)
        (he_eawjwxzg := hr) (hm_fjzjufvc := hm) (ev_thyntvrp := e3) (ev_vtehlont := e4)
        (hc_zxxtlxny := hc) .. =>
      subst hr hm
      have e12 := e1.heap_extends.trans e2.heap_extends
      have ⟨hnlt, hnlb⟩ := noLetHeap_lam_inv_sc (hnl.mono e12) ld
      cases fuel with
      | zero => rw [hc] at hlen; simp at hlen
      | succ f =>
        have ht := noLetHeap_expr_lower f (by rw [hc] at hlen; simp at hlen; omega) hnlt e3
        have hb := noLetHeap_expr_lower f (by rw [hc] at hlen; simp at hlen; omega)
          (hnlb.mono e3.heap_extends) e4
        exact .lam (by simp [loadValue]; rfl)
          (ht.mono (e4.heap_extends.trans (Heap.Extends.snoc _ _)))
          (hb.mono (Heap.Extends.snoc _ _))
    | .other_n1_Forall (ev36 := e1) (ev59 := e2) (ld_wtarinpb := ld)
        (he_wljmpcwa := hr) (hm_lnuidxgg := hm) (ev_uvqcsayu := e3) (ev_kogtemxp := e4)
        (hc_wnqbyufa := hc) .. =>
      subst hr hm
      have e12 := e1.heap_extends.trans e2.heap_extends
      have ⟨hnlt, hnlb⟩ := noLetHeap_forall_inv_sc (hnl.mono e12) ld
      cases fuel with
      | zero => rw [hc] at hlen; simp at hlen
      | succ f =>
        have ht := noLetHeap_expr_lower f (by rw [hc] at hlen; simp at hlen; omega) hnlt e3
        have hb := noLetHeap_expr_lower f (by rw [hc] at hlen; simp at hlen; omega)
          (hnlb.mono e3.heap_extends) e4
        exact .forallE (by simp [loadValue]; rfl)
          (ht.mono (e4.heap_extends.trans (Heap.Extends.snoc _ _)))
          (hb.mono (Heap.Extends.snoc _ _))
    | .other_n1_Let (ev36 := e1) (ev59 := e2) (ld_wtarinpb := ld) .. =>
      exfalso
      cases hnl.mono (e1.heap_extends.trans e2.heap_extends) with
      | bvar hld | srt hld | lit hld | const hld _ | app hld _ _ | lam hld _ _
      | forallE hld _ _ | proj hld _ => rw [hld] at ld; simp at ld
    | .other_n1_Proj (ev36 := e1) (ev59 := e2) (ld_wtarinpb := ld)
        (he_wfuvnwup := hr) (hm_rhzmdxhb := hm) (ev_skxsyodm := e3) (hc_ufbwpkdo := hc) .. =>
      subst hr hm
      have e12 := e1.heap_extends.trans e2.heap_extends
      have hnlx := noLetHeap_proj_inv_sc (hnl.mono e12) ld
      cases fuel with
      | zero => rw [hc] at hlen; simp at hlen
      | succ f =>
        have hx := noLetHeap_expr_lower f (by rw [hc] at hlen; simp at hlen; omega) hnlx e3
        exact .proj (by simp [loadValue]; exact ⟨rfl, rfl⟩) (hx.mono (Heap.Extends.snoc _ _))
    | .other_n1_other (ev36 := e1) (ev59 := e2) (ld_wtarinpb := ld) (hne_nctsiiom := n1)
        (hne_hhkiegac := n2) (hne_mlwerijc := n3) (hne_ttyzfnqz := n4) (hne_pcthgpyl := n5)
        (hne_wsdscrdh := n6) .. =>
      exfalso
      have ld0 := noLetHeap_load_of_extends hnl (e1.heap_extends.trans e2.heap_extends) ld
      have hlbr := expr_lbr_other_zero_sc ld0 n1 n2 n3 n4 n5 n6 e1
      rw [hlbr] at e2
      exact ltf_one_contradiction_zero e2

private theorem seg_lwkawbtz_heap_extends {l e arg d r : SV} {h h' : Heap F} {cs : List (Call F)}
    (sg : Obs.«KernelSubst::expr_inst1».Seg_lwkawbtz l e arg d h r h' cs) :
    Heap.Extends h h' := by
  cases sg with
  | n0 _ _ _ _ ev _ he _ => subst he; exact ev.heap_extends
  | n1 _ _ _ _ _ ev1 ev2 _ => exact ev1.heap_extends.trans ev2.heap_extends

/-- **Obligation 2F (`NoLetHeap` preservation across `KernelSubst::expr_inst1`)**:
substituting a `Let`-free term `arg` into a `Let`-free term `e` via `KernelSubst::expr_inst1`
produces a `Let`-free heap term `r`. -/
theorem noLetHeap_expr_inst1 :
    ∀ (fuel : Nat) {e arg depth r : SV} {h h' : Heap F} {cs : List (Call F)},
      cs.length ≤ fuel →
      NoLetHeap h e →
      NoLetHeap h arg →
      ObsFn Obs.W "KernelSubst::expr_inst1" [e, arg, depth] h r h' cs →
      NoLetHeap h' r
  | fuel, e, arg, depth, r, h, h', cs, hlen, hnle, hnla, ev => by
    match Obs.«KernelSubst::expr_inst1».obs ev with
    | .n0 (ev14 := e1) (ev37 := e2) (he59 := hr) (he60 := hh) .. =>
      subst hr hh
      exact hnle.mono (e1.heap_extends.trans e2.heap_extends)
    | .n1_n1_BVar (ev14 := e1) (ev37 := e2) (sg_nijhquyq := sg) (ev_wttpotmn := eLift) .. =>
      have epre := e1.heap_extends.trans (e2.heap_extends.trans (seg_lwkawbtz_heap_extends sg))
      exact noLetHeap_expr_lift _ (Nat.le_refl _) (hnla.mono epre) eLift
    | .n1_n1_App (ev14 := e1) (ev37 := e2) (sg_nijhquyq := sg) (ld_cazaqiwm := ld)
        (he_erfbbtpw := hr) (hm_fspgjocs := hm) (ev_fjvmtqoz := e3) (ev_pqoxngrc := e4)
        (hc_myvfxkru := hc) .. =>
      subst hr hm
      have epre := e1.heap_extends.trans (e2.heap_extends.trans (seg_lwkawbtz_heap_extends sg))
      have ⟨hnlf, hnlx⟩ := noLetHeap_app_inv_sc (hnle.mono epre) ld
      cases fuel with
      | zero => rw [hc] at hlen; simp at hlen
      | succ f =>
        have hf := noLetHeap_expr_inst1 f (by rw [hc] at hlen; simp at hlen; omega)
          hnlf (hnla.mono epre) e3
        have ha := noLetHeap_expr_inst1 f (by rw [hc] at hlen; simp at hlen; omega)
          (hnlx.mono e3.heap_extends) (hnla.mono (epre.trans e3.heap_extends)) e4
        exact .app (by simp [loadValue])
          (hf.mono (e4.heap_extends.trans (Heap.Extends.snoc _ _)))
          (ha.mono (Heap.Extends.snoc _ _))
    | .n1_n1_Lam (ev14 := e1) (ev37 := e2) (sg_nijhquyq := sg) (ld_cazaqiwm := ld)
        (he_ewqmuvnh := hr) (hm_dzcuiuos := hm) (ev_jltiurnn := e3) (ev_xiuhqzbf := e4)
        (hc_cocetlqw := hc) .. =>
      subst hr hm
      have epre := e1.heap_extends.trans (e2.heap_extends.trans (seg_lwkawbtz_heap_extends sg))
      have ⟨hnlt, hnlb⟩ := noLetHeap_lam_inv_sc (hnle.mono epre) ld
      cases fuel with
      | zero => rw [hc] at hlen; simp at hlen
      | succ f =>
        have ht := noLetHeap_expr_inst1 f (by rw [hc] at hlen; simp at hlen; omega)
          hnlt (hnla.mono epre) e3
        have hb := noLetHeap_expr_inst1 f (by rw [hc] at hlen; simp at hlen; omega)
          (hnlb.mono e3.heap_extends) (hnla.mono (epre.trans e3.heap_extends)) e4
        exact .lam (by simp [loadValue]; rfl)
          (ht.mono (e4.heap_extends.trans (Heap.Extends.snoc _ _)))
          (hb.mono (Heap.Extends.snoc _ _))
    | .n1_n1_Forall (ev14 := e1) (ev37 := e2) (sg_nijhquyq := sg) (ld_cazaqiwm := ld)
        (he_jirdvifw := hr) (hm_vlpbdsmi := hm) (ev_bdxhqrii := e3) (ev_ozhmrcxq := e4)
        (hc_qvjuupic := hc) .. =>
      subst hr hm
      have epre := e1.heap_extends.trans (e2.heap_extends.trans (seg_lwkawbtz_heap_extends sg))
      have ⟨hnlt, hnlb⟩ := noLetHeap_forall_inv_sc (hnle.mono epre) ld
      cases fuel with
      | zero => rw [hc] at hlen; simp at hlen
      | succ f =>
        have ht := noLetHeap_expr_inst1 f (by rw [hc] at hlen; simp at hlen; omega)
          hnlt (hnla.mono epre) e3
        have hb := noLetHeap_expr_inst1 f (by rw [hc] at hlen; simp at hlen; omega)
          (hnlb.mono e3.heap_extends) (hnla.mono (epre.trans e3.heap_extends)) e4
        exact .forallE (by simp [loadValue]; rfl)
          (ht.mono (e4.heap_extends.trans (Heap.Extends.snoc _ _)))
          (hb.mono (Heap.Extends.snoc _ _))
    | .n1_n1_Let (ev14 := e1) (ev37 := e2) (sg_nijhquyq := sg) (ld_cazaqiwm := ld) .. =>
      exfalso
      have epre := e1.heap_extends.trans (e2.heap_extends.trans (seg_lwkawbtz_heap_extends sg))
      cases hnle.mono epre with
      | bvar hld | srt hld | lit hld | const hld _ | app hld _ _ | lam hld _ _
      | forallE hld _ _ | proj hld _ => rw [hld] at ld; simp at ld
    | .n1_n1_Proj (ev14 := e1) (ev37 := e2) (sg_nijhquyq := sg) (ld_cazaqiwm := ld)
        (he_vyjrbsci := hr) (hm_iywlmnii := hm) (ev_dwrkbatj := e3) (hc_dhrzqlmk := hc) .. =>
      subst hr hm
      have epre := e1.heap_extends.trans (e2.heap_extends.trans (seg_lwkawbtz_heap_extends sg))
      have hnlx := noLetHeap_proj_inv_sc (hnle.mono epre) ld
      cases fuel with
      | zero => rw [hc] at hlen; simp at hlen
      | succ f =>
        have hx := noLetHeap_expr_inst1 f (by rw [hc] at hlen; simp at hlen; omega)
          hnlx (hnla.mono epre) e3
        exact .proj (by simp [loadValue]; exact ⟨rfl, rfl⟩) (hx.mono (Heap.Extends.snoc _ _))
    | .n1_n1_other (ev14 := e1) (ev37 := e2) (sg_nijhquyq := sg) (ld_cazaqiwm := ld)
        (hne_mrzdkzct := n1) (hne_oicewdsa := n2) (hne_vdmlyytd := n3) (hne_wsfwgpgb := n4)
        (hne_tasugfar := n5) (hne_otxnyqsa := n6) .. =>
      exfalso
      have epre := e1.heap_extends.trans (e2.heap_extends.trans (seg_lwkawbtz_heap_extends sg))
      have ld0 := noLetHeap_load_of_extends hnle epre ld
      have hlbr := expr_lbr_other_zero_sc ld0 n1 n2 n3 n4 n5 n6 e1
      rw [hlbr] at e2
      exact ltf_one_contradiction_zero e2
    | .n1_other (ev14 := e1) (ev37 := e2) (sg_nijhquyq := sg) (ev142 := eLow) .. =>
      have epre := e1.heap_extends.trans (e2.heap_extends.trans (seg_lwkawbtz_heap_extends sg))
      exact noLetHeap_expr_lower _ (Nat.le_refl _) (hnle.mono epre) eLow

/-- `NoLetHeap` preservation across `KernelWhnf::whnf` on value nodes (`BVar`, `Srt`, `Lam`,
`Forall`, `Lit`), where `KernelWhnf::whnf` exits immediately with `r = e` and `h' = h`. -/
theorem noLetHeap_whnf_value {rc types e r : SV} {h h' : Heap F} {cs : List (Call F)}
    (hval : (∃ v, loadValue h e = .ok (.construct kexprEnum "BVar" [v])) ∨
            (∃ v, loadValue h e = .ok (.construct kexprEnum "Srt" [v])) ∨
            (∃ t b bi, loadValue h e = .ok (.construct kexprEnum "Lam" [t, b, bi])) ∨
            (∃ t b bi, loadValue h e = .ok (.construct kexprEnum "Forall" [t, b, bi])) ∨
            (∃ v, loadValue h e = .ok (.construct kexprEnum "Lit" [v])))
    (hnl : NoLetHeap h e)
    (ev : ObsFn Obs.W "KernelWhnf::whnf" [rc, e, types] h r h' cs) :
    NoLetHeap h' r := by
  rcases Obs.«KernelWhnf::whnf».obs ev with
    ⟨_, _, rfl, rfl, _⟩ | ⟨_, _, rfl, rfl, _⟩ |
    ⟨_, _, _, _, rfl, rfl, _⟩ | ⟨_, _, _, _, rfl, rfl, _⟩ |
    ⟨_, _, rfl, rfl, _⟩ |
    ⟨_, _, _, _, _, _, _, _, ld12, hne30, hne47, hne76, hne105, hne122, _, _, _, _⟩
  · exact hnl
  · exact hnl
  · exact hnl
  · exact hnl
  · exact hnl
  · exfalso
    rcases hval with ⟨v, hl⟩ | ⟨v, hl⟩ | ⟨t, b, bi, hl⟩ | ⟨t, b, bi, hl⟩ | ⟨v, hl⟩
    · rw [ld12] at hl; injection hl with hv; exact hne122 [v] rfl hv
    · rw [ld12] at hl; injection hl with hv; exact hne30 [v] rfl hv
    · rw [ld12] at hl; injection hl with hv; exact hne76 [t, b, bi] rfl hv
    · rw [ld12] at hl; injection hl with hv; exact hne105 [t, b, bi] rfl hv
    · rw [ld12] at hl; injection hl with hv; exact hne47 [v] rfl hv

/-! ## Section 3: `structUsedLater = false` and `nestResHead = true` from `PosFieldsTrace` (3F) -/

/-- `PosRelExpr` preserves `hasLooseBVar k` (holes `fvar (nP + m)` replace member applications
applied only to parameter free variables, both of which have zero loose bound variables). -/
theorem PosRelExpr.hasLooseBVar_eq {ctx : NestCtx .anon} {e₁ e₂ : KExpr}
    (h : PosRelExpr ctx e₁ e₂) :
    ∀ k : Nat, e₁.hasLooseBVar k = e₂.hasLooseBVar k := by
  induction h with
  | bvar | fvarParam _ | fvarBinder _ | sort | const _ | lit => intro _; rfl
  | @fvarHole m us ps ty hm hus hps hps_fvar =>
    intro k
    have hgo : ∀ (f : KExpr) (args : List KExpr),
        f.hasLooseBVar k = false →
        (∀ a ∈ args, a.hasLooseBVar k = false) →
        (Expr.mkAppN f args).hasLooseBVar k = false := by
      intro f args
      induction args generalizing f with
      | nil => intro hf _; exact hf
      | cons a as ih =>
        intro hf ha
        exact ih (.app f a) (by simp [Expr.hasLooseBVar, hf, ha a List.mem_cons_self])
          (fun x hx => ha x (List.mem_cons_of_mem _ hx))
    have hpsNo : ∀ a ∈ ps, a.hasLooseBVar k = false := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨t, ht⟩ := hps_fvar j (hps ▸ hj)
      rw [ht]; rfl
    rw [hgo (.const (ctx.names[m]'hm) us) ps rfl hpsNo]; rfl
  | app _ _ ihf iha => intro k; simp [Expr.hasLooseBVar, ihf k, iha k]
  | lam _ _ iht ihb => intro k; simp [Expr.hasLooseBVar, iht k, ihb (k + 1)]
  | forallE _ _ iht ihb => intro k; simp [Expr.hasLooseBVar, iht k, ihb (k + 1)]
  | letE _ _ _ iht ihv ihb => intro k; simp [Expr.hasLooseBVar, iht k, ihv k, ihb (k + 1)]
  | proj _ ihs => intro k; exact ihs k

/-- Instantiating a bound variable `k` that does not occur in `e` (`e.hasLooseBVar k = false`)
cannot introduce free variable `x` (`exprHasFVar x e = false → exprHasFVar x (e.instantiate1 v k) = false`). -/
theorem exprHasFVar_instantiate1_of_not_hasLooseBVar {x : Nat} {v : KExpr} :
    ∀ (e : KExpr) (k : Nat),
      exprHasFVar x e = false →
      e.hasLooseBVar k = false →
      exprHasFVar x (e.instantiate1 v k) = false
  | .bvar i, k, _, hnb => by
    simp only [Expr.hasLooseBVar, beq_eq_false_iff_ne] at hnb
    simp only [Expr.instantiate1]
    rw [ite_eq_right (Ne.symm hnb)]
    split <;> rfl
  | .fvar i ty, _, hfv, _ => hfv
  | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, k, hfv, hnb => by
    simp only [exprHasFVar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hnb
    simp only [Expr.instantiate1, exprHasFVar, Bool.or_eq_false_iff]
    exact ⟨exprHasFVar_instantiate1_of_not_hasLooseBVar f k hfv.1 hnb.1,
      exprHasFVar_instantiate1_of_not_hasLooseBVar a k hfv.2 hnb.2⟩
  | .lam t b _, k, hfv, hnb => by
    simp only [exprHasFVar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hnb
    simp only [Expr.instantiate1, exprHasFVar, Bool.or_eq_false_iff]
    exact ⟨exprHasFVar_instantiate1_of_not_hasLooseBVar t k hfv.1 hnb.1,
      exprHasFVar_instantiate1_of_not_hasLooseBVar b (k + 1) hfv.2 hnb.2⟩
  | .forallE t b _, k, hfv, hnb => by
    simp only [exprHasFVar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hnb
    simp only [Expr.instantiate1, exprHasFVar, Bool.or_eq_false_iff]
    exact ⟨exprHasFVar_instantiate1_of_not_hasLooseBVar t k hfv.1 hnb.1,
      exprHasFVar_instantiate1_of_not_hasLooseBVar b (k + 1) hfv.2 hnb.2⟩
  | .letE t u b _, k, hfv, hnb => by
    simp only [exprHasFVar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hnb
    simp only [Expr.instantiate1, exprHasFVar, Bool.or_eq_false_iff]
    exact ⟨⟨exprHasFVar_instantiate1_of_not_hasLooseBVar t k hfv.1.1 hnb.1.1,
      exprHasFVar_instantiate1_of_not_hasLooseBVar u k hfv.1.2 hnb.1.2⟩,
      exprHasFVar_instantiate1_of_not_hasLooseBVar b (k + 1) hfv.2 hnb.2⟩
  | .proj _ _ s, k, hfv, hnb => by
    simp only [exprHasFVar] at hfv
    simp only [Expr.hasLooseBVar] at hnb
    exact exprHasFVar_instantiate1_of_not_hasLooseBVar s k hfv hnb

/-- Instantiating a bound variable `k` with `v` preserves `exprHasFVar x = false` whenever
neither `e` nor `v` mentions `fvar x`. -/
theorem exprHasFVar_instantiate1_false {x : Nat} {v : KExpr} (hv : exprHasFVar x v = false) :
    ∀ (e : KExpr) (k : Nat), exprHasFVar x e = false → exprHasFVar x (e.instantiate1 v k) = false
  | .bvar i, k, _ => by
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> rfl
  | .fvar _ _, _, hfv => hfv
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, k, hfv => by
    simp only [exprHasFVar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.instantiate1, exprHasFVar, Bool.or_eq_false_iff]
    exact ⟨exprHasFVar_instantiate1_false hv f k hfv.1, exprHasFVar_instantiate1_false hv a k hfv.2⟩
  | .lam t b _, k, hfv => by
    simp only [exprHasFVar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.instantiate1, exprHasFVar, Bool.or_eq_false_iff]
    exact ⟨exprHasFVar_instantiate1_false hv t k hfv.1, exprHasFVar_instantiate1_false hv b (k + 1) hfv.2⟩
  | .forallE t b _, k, hfv => by
    simp only [exprHasFVar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.instantiate1, exprHasFVar, Bool.or_eq_false_iff]
    exact ⟨exprHasFVar_instantiate1_false hv t k hfv.1, exprHasFVar_instantiate1_false hv b (k + 1) hfv.2⟩
  | .letE t u b _, k, hfv => by
    simp only [exprHasFVar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.instantiate1, exprHasFVar, Bool.or_eq_false_iff]
    exact ⟨⟨exprHasFVar_instantiate1_false hv t k hfv.1.1, exprHasFVar_instantiate1_false hv u k hfv.1.2⟩,
      exprHasFVar_instantiate1_false hv b (k + 1) hfv.2⟩
  | .proj _ _ s, k, hfv => by
    simp only [exprHasFVar] at hfv
    exact exprHasFVar_instantiate1_false hv s k hfv

theorem exprHasFVar_false_of_fvarB_le {x : Nat} :
    ∀ {e : KExpr}, e.fvarB ≤ x → exprHasFVar x e = false := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
  | fvar i _ =>
    intro h
    rw [Expr.fvarB_eq] at h
    simp only [Expr.fvarRange] at h
    simp only [exprHasFVar, beq_eq_false_iff_ne]
    omega
  | app f a ihf iha =>
    intro h
    rw [Expr.fvarB_eq] at h
    simp only [Expr.fvarRange, Nat.max_le] at h
    simp only [exprHasFVar, Bool.or_eq_false_iff]
    exact ⟨ihf (by rw [Expr.fvarB_eq]; exact h.1), iha (by rw [Expr.fvarB_eq]; exact h.2)⟩
  | lam t b _ iht ihb =>
    intro h
    rw [Expr.fvarB_eq] at h
    simp only [Expr.fvarRange, Nat.max_le] at h
    simp only [exprHasFVar, Bool.or_eq_false_iff]
    exact ⟨iht (by rw [Expr.fvarB_eq]; exact h.1), ihb (by rw [Expr.fvarB_eq]; exact h.2)⟩
  | forallE t b _ iht ihb =>
    intro h
    rw [Expr.fvarB_eq] at h
    simp only [Expr.fvarRange, Nat.max_le] at h
    simp only [exprHasFVar, Bool.or_eq_false_iff]
    exact ⟨iht (by rw [Expr.fvarB_eq]; exact h.1), ihb (by rw [Expr.fvarB_eq]; exact h.2)⟩
  | letE t u b _ iht ihu ihb =>
    intro h
    rw [Expr.fvarB_eq] at h
    simp only [Expr.fvarRange, Nat.max_le] at h
    simp only [exprHasFVar, Bool.or_eq_false_iff]
    exact ⟨⟨iht (by rw [Expr.fvarB_eq]; exact h.1.1), ihu (by rw [Expr.fvarB_eq]; exact h.1.2)⟩,
      ihb (by rw [Expr.fvarB_eq]; exact h.2)⟩
  | proj _ _ s ihs =>
    intro h
    rw [Expr.fvarB_eq] at h
    exact ihs (by rw [Expr.fvarB_eq]; exact h)

private theorem looseBVarsBounded_instantiate1_sc {v : KExpr} (hv : v.looseBVarsBounded 0 = true) :
    ∀ (e : KExpr) (k : Nat),
      e.looseBVarsBounded (k + 1) = true →
      (e.instantiate1 v k).looseBVarsBounded k = true
  | .bvar i, k, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [Expr.instantiate1]
    by_cases hik : i = k
    · rw [ite_eq_left hik]
      have hmono : ∀ (x : KExpr) (a b : Nat), x.looseBVarsBounded a = true → a ≤ b →
          x.looseBVarsBounded b = true := by
        intro x
        induction x with
        | bvar j =>
          intro a b hx hab
          simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hx ⊢; omega
        | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _ _ _; rfl
        | app f a ihf iha =>
          intro c d hx hcd
          simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hx ⊢
          exact ⟨ihf _ _ hx.1 hcd, iha _ _ hx.2 hcd⟩
        | lam t b _ iht ihb =>
          intro c d hx hcd
          simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hx ⊢
          exact ⟨iht _ _ hx.1 hcd, ihb _ _ hx.2 (Nat.succ_le_succ hcd)⟩
        | forallE t b _ iht ihb =>
          intro c d hx hcd
          simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hx ⊢
          exact ⟨iht _ _ hx.1 hcd, ihb _ _ hx.2 (Nat.succ_le_succ hcd)⟩
        | letE t u b _ iht ihu ihb =>
          intro c d hx hcd
          simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hx ⊢
          exact ⟨⟨iht _ _ hx.1.1 hcd, ihu _ _ hx.1.2 hcd⟩, ihb _ _ hx.2 (Nat.succ_le_succ hcd)⟩
        | proj _ _ s ihs => intro c d hx hcd; exact ihs _ _ hx hcd
      exact hmono v 0 k hv (Nat.zero_le k)
    · rw [ite_eq_right hik]
      have hng : ¬ i > k := by omega
      rw [ite_eq_right hng]
      simp only [Expr.looseBVarsBounded, decide_eq_true_eq]; omega
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨looseBVarsBounded_instantiate1_sc hv f k h.1, looseBVarsBounded_instantiate1_sc hv a k h.2⟩
  | .lam t b _, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨looseBVarsBounded_instantiate1_sc hv t k h.1, looseBVarsBounded_instantiate1_sc hv b (k + 1) h.2⟩
  | .forallE t b _, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨looseBVarsBounded_instantiate1_sc hv t k h.1, looseBVarsBounded_instantiate1_sc hv b (k + 1) h.2⟩
  | .letE t u b _, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨⟨looseBVarsBounded_instantiate1_sc hv t k h.1.1, looseBVarsBounded_instantiate1_sc hv u k h.1.2⟩,
      looseBVarsBounded_instantiate1_sc hv b (k + 1) h.2⟩
  | .proj _ _ s, k, h => by
    simp only [Expr.looseBVarsBounded] at h
    exact looseBVarsBounded_instantiate1_sc hv s k h

/-- Environment-level closedness of loose bound variables: every definition value, theorem value,
and recursor rule RHS in `env` has `looseBVarsBounded 0 = true`. -/
structure StoreBVarsClosed (env : Env .anon) : Prop where
  defnLbb : ∀ n cv val hint, env.find? n = some (.defnInfo cv val hint) →
    val.looseBVarsBounded 0 = true
  thmLbb : ∀ n cv val, env.find? n = some (.thmInfo cv val) →
    val.looseBVarsBounded 0 = true
  recRhsLbb : ∀ c cv mI rP rules, env.find? c = some (.recInfo cv mI rP rules) →
    ∀ rl ∈ rules, rl.rhs.looseBVarsBounded 0 = true

private theorem exprHasFVar_false_of_hasFvar_false {fv : Nat} :
    ∀ {e : KExpr}, e.hasFvar = false → exprHasFVar fv e = false := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
  | fvar _ _ => intro h; simp [Expr.hasFvar] at h
  | app f a ihf iha =>
    intro h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [exprHasFVar, Bool.or_eq_false_iff]
    exact ⟨ihf h.1, iha h.2⟩
  | lam t b _ iht ihb =>
    intro h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [exprHasFVar, Bool.or_eq_false_iff]
    exact ⟨iht h.1, ihb h.2⟩
  | forallE t b _ iht ihb =>
    intro h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [exprHasFVar, Bool.or_eq_false_iff]
    exact ⟨iht h.1, ihb h.2⟩
  | letE t u b _ iht ihu ihb =>
    intro h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [exprHasFVar, Bool.or_eq_false_iff]
    exact ⟨⟨iht h.1.1, ihu h.1.2⟩, ihb h.2⟩
  | proj _ _ s ihs =>
    intro h
    simp only [Expr.hasFvar] at h
    exact ihs h

private theorem exprHasFVar_mkAppN (fv : Nat) :
    ∀ (f : KExpr) (args : List KExpr),
      exprHasFVar fv (Expr.mkAppN f args) = (exprHasFVar fv f || args.any (exprHasFVar fv))
  | _, [] => by simp [Expr.mkAppN]
  | f, a :: as => by
    simp only [Expr.mkAppN, List.any_cons]
    rw [exprHasFVar_mkAppN fv (.app f a) as]
    simp [exprHasFVar, Bool.or_assoc]

private theorem exprHasFVar_getAppArgs_false (fv : Nat) :
    ∀ {e : KExpr}, exprHasFVar fv e = false → e.getAppArgs.any (exprHasFVar fv) = false
  | .app f a, h => by
    simp only [exprHasFVar, Bool.or_eq_false_iff] at h
    simp only [Expr.getAppArgs, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_false_iff]
    exact ⟨exprHasFVar_getAppArgs_false fv h.1, h.2⟩
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lam _ _ _, _
  | .forallE _ _ _, _ | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ => rfl

private theorem exprHasFVar_getD_false (fv : Nat) :
    ∀ (i : Nat) {xs : List KExpr},
      xs.any (exprHasFVar fv) = false → exprHasFVar fv (xs.getD i (.bvar 0)) = false
  | _, [], _ => rfl
  | 0, x :: _, h => by simp only [List.any_cons, Bool.or_eq_false_iff] at h; exact h.1
  | i + 1, _ :: xs, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    exact exprHasFVar_getD_false fv i h.2

/-- Every 20-rule `PosHeadRed env d e w` preserves `exprHasFVar fv = false` under `StoreClosed env`
and theorem closedness (`hthmClosed`). -/
theorem PosHeadRed.pres_exprHasFVar_false {env : Env .anon}
    (hsClosed : StoreClosed env)
    (hthmClosed : ∀ n cv val, env.find? n = some (.thmInfo cv val) → val.hasFvar = false)
    (fv : Nat) {d : Nat} {e w : KExpr}
    (hred : PosHeadRed env d e w) :
    exprHasFVar fv e = false → exprHasFVar fv w = false := by
  induction hred with
  | refl => exact id
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)
  | appFn _ ih =>
    intro h
    simp only [exprHasFVar, Bool.or_eq_false_iff] at h ⊢
    exact ⟨ih h.1, h.2⟩
  | projArg _ ih => exact ih
  | appArg _ ih =>
    intro h
    simp only [exprHasFVar, Bool.or_eq_false_iff] at h ⊢
    exact ⟨h.1, ih h.2⟩
  | betaGate _ | beta _ _ =>
    intro h
    simp only [exprHasFVar, Bool.or_eq_false_iff] at h
    exact exprHasFVar_instantiate1_false h.2 _ 0 h.1.2
  | @delta e e' hunf =>
    intro h
    unfold unfoldDefinition at hunf
    cases hfn : e.getAppFn with
    | const n us =>
      rw [hfn] at hunf
      dsimp only at hunf
      cases hf : env.find? n with
      | none => rw [hf] at hunf; cases hunf
      | some ci =>
        rw [hf] at hunf
        cases ci with
        | defnInfo cv val hint =>
          dsimp only at hunf
          split at hunf
          · injection hunf with he'
            subst he'
            have hvalFv := hasFvar_instantiateLevelParams_sc cv.levelParams us
              (hsClosed.defn hf)
            rw [exprHasFVar_mkAppN, exprHasFVar_false_of_hasFvar_false hvalFv,
              exprHasFVar_getAppArgs_false fv h]
            rfl
          · cases hunf
        | _ => cases hunf
    | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rw [hfn] at hunf; cases hunf
  | @deltaThm n us cv val _ _ _ hf _ _ _ _ _ _ _ _ =>
    intro _
    exact exprHasFVar_false_of_hasFvar_false
      (hasFvar_instantiateLevelParams_sc cv.levelParams us (hthmClosed n cv val hf))
  | natLit _ => intro _; exact exprHasFVar_false_of_hasFvar_false (hasFvar_natLitToConstructor _)
  | natZeroLit _ | strLitFold _ | natSucc _ _ _ | natPred _ _ _ => intro _; rfl
  | strLit _ => intro _; exact exprHasFVar_false_of_hasFvar_false (hasFvar_strLitToConstructor _)
  | natOp _ _ _ _ _ _ hr =>
    intro _
    rcases natOpResult_cases hr with ⟨_, rfl⟩ | rfl | rfl <;> rfl
  | @natAddSucc _ _ k _ _ =>
    intro h
    simp only [exprHasFVar, Bool.or_eq_false_iff] at h
    unfold natAddLit
    split <;> simp [exprHasFVar, h.1.2]
  | natAddZero _ _ _ _ =>
    intro h
    simp only [exprHasFVar, Bool.or_eq_false_iff] at h
    exact h.1.2
  | proj _ _ _ _ _ _ _ _ =>
    intro h
    exact exprHasFVar_getD_false fv _ (exprHasFVar_getAppArgs_false fv h)
  | @iota e c us cv mI rP rules major _ _ _ _ _ rl _ _ hrec _ _ _ _ _ hrl _ _ _ _ _ _ _ _ ihm =>
    intro h
    have hargs := exprHasFVar_getAppArgs_false fv h
    have hmajFree := ihm (exprHasFVar_getD_false fv mI hargs)
    have hrhsFv := hasFvar_instantiateLevelParams_sc cv.levelParams us
      (hsClosed.rhs hrec rl (List.mem_of_find?_eq_some hrl)).1
    rw [exprHasFVar_mkAppN, exprHasFVar_false_of_hasFvar_false hrhsFv, List.any_append,
      any_take_false_sc _ rP hargs,
      any_drop_false_sc _ rl.ctorParams (exprHasFVar_getAppArgs_false fv hmajFree)]
    rfl

private theorem looseBVarsBounded_instantiateLevelParams (lps : List LevelParam) (us : List Level) :
    ∀ (e : KExpr) (k : Nat),
      (e.instantiateLevelParams lps us).looseBVarsBounded k = e.looseBVarsBounded k
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, k => by
    simp [Expr.instantiateLevelParams, Expr.looseBVarsBounded,
      looseBVarsBounded_instantiateLevelParams lps us f k,
      looseBVarsBounded_instantiateLevelParams lps us a k]
  | .lam t b _, k => by
    simp [Expr.instantiateLevelParams, Expr.looseBVarsBounded,
      looseBVarsBounded_instantiateLevelParams lps us t k,
      looseBVarsBounded_instantiateLevelParams lps us b (k + 1)]
  | .forallE t b _, k => by
    simp [Expr.instantiateLevelParams, Expr.looseBVarsBounded,
      looseBVarsBounded_instantiateLevelParams lps us t k,
      looseBVarsBounded_instantiateLevelParams lps us b (k + 1)]
  | .letE t u b _, k => by
    simp [Expr.instantiateLevelParams, Expr.looseBVarsBounded,
      looseBVarsBounded_instantiateLevelParams lps us t k,
      looseBVarsBounded_instantiateLevelParams lps us u k,
      looseBVarsBounded_instantiateLevelParams lps us b (k + 1)]
  | .proj _ _ s, k => looseBVarsBounded_instantiateLevelParams lps us s k

private theorem looseBVarsBounded_mkAppN (k : Nat) :
    ∀ (f : KExpr) (args : List KExpr),
      (Expr.mkAppN f args).looseBVarsBounded k =
        (f.looseBVarsBounded k && args.all (·.looseBVarsBounded k))
  | _, [] => by simp [Expr.mkAppN]
  | f, a :: as => by
    simp only [Expr.mkAppN, List.all_cons]
    rw [looseBVarsBounded_mkAppN k (.app f a) as]
    simp [Expr.looseBVarsBounded, Bool.and_assoc]

private theorem looseBVarsBounded_getAppArgs (k : Nat) :
    ∀ {e : KExpr}, e.looseBVarsBounded k = true → e.getAppArgs.all (·.looseBVarsBounded k) = true
  | .app f a, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.getAppArgs, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true]
    exact ⟨looseBVarsBounded_getAppArgs k h.1, h.2⟩
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lam _ _ _, _
  | .forallE _ _ _, _ | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ => rfl

private theorem looseBVarsBounded_getD (k : Nat) :
    ∀ (i : Nat) {xs : List KExpr},
      xs.all (·.looseBVarsBounded k) = true →
      (xs.getD i (.sort .zero)).looseBVarsBounded k = true
  | _, [], _ => rfl
  | 0, x :: _, h => by simp only [List.all_cons, Bool.and_eq_true] at h; exact h.1
  | i + 1, _ :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact looseBVarsBounded_getD k i h.2

/-- Every 20-rule `PosHeadRed env d e w` preserves `looseBVarsBounded 0 = true` under
`StoreBVarsClosed env`. -/
theorem PosHeadRed.pres_looseBVarsBounded_zero {env : Env .anon}
    (hsLbb : StoreBVarsClosed env) {d : Nat} {e w : KExpr}
    (hred : PosHeadRed env d e w) :
    e.looseBVarsBounded 0 = true → w.looseBVarsBounded 0 = true := by
  induction hred with
  | refl => exact id
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)
  | appFn _ ih =>
    intro h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨ih h.1, h.2⟩
  | projArg _ ih => exact ih
  | appArg _ ih =>
    intro h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩
  | betaGate _ | beta _ _ =>
    intro h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    exact looseBVarsBounded_instantiate1_sc h.2 _ 0 h.1.2
  | @delta e e' hunf =>
    intro h
    unfold unfoldDefinition at hunf
    cases hfn : e.getAppFn with
    | const n us =>
      rw [hfn] at hunf
      dsimp only at hunf
      cases hf : env.find? n with
      | none => rw [hf] at hunf; cases hunf
      | some ci =>
        rw [hf] at hunf
        cases ci with
        | defnInfo cv val hint =>
          dsimp only at hunf
          split at hunf
          · injection hunf with he'
            subst he'
            rw [looseBVarsBounded_mkAppN, looseBVarsBounded_instantiateLevelParams,
              hsLbb.defnLbb n cv val hint hf, looseBVarsBounded_getAppArgs 0 h]
            rfl
          · cases hunf
        | _ => cases hunf
    | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rw [hfn] at hunf; cases hunf
  | @deltaThm n us cv val _ _ _ hf _ _ _ _ _ _ _ _ =>
    intro _
    rw [looseBVarsBounded_instantiateLevelParams]
    exact hsLbb.thmLbb n cv val hf
  | natLit _ => intro _; cases ‹Nat› <;> rfl
  | natZeroLit _ | strLitFold _ | natSucc _ _ _ | natPred _ _ _ => intro _; rfl
  | strLit _ =>
    intro _
    suffices ∀ (cs : List Char),
        (cs.foldr
          (init := Expr.app (.const listNilName [.zero]) (.const charName []))
          fun c e =>
            Expr.app (.app (.app (.const listConsName [.zero]) (.const charName []))
              (.app (.const charOfNatName []) (.lit (.natVal c.toNat)))) e).looseBVarsBounded 0 = true by
      simpa [strLitToConstructor, Expr.looseBVarsBounded] using this _
    intro cs
    induction cs with
    | nil => rfl
    | cons _ _ ih => simpa [Expr.looseBVarsBounded] using ih
  | natOp _ _ _ _ _ _ hr =>
    intro _
    rcases natOpResult_cases hr with ⟨_, rfl⟩ | rfl | rfl <;> rfl
  | @natAddSucc _ _ k _ _ =>
    intro h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    unfold natAddLit
    split <;> simp [Expr.looseBVarsBounded, h.1.2]
  | natAddZero _ _ _ _ =>
    intro h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    exact h.1.2
  | @proj _ i e entry _ _ _ _ _ _ hi hlen _ _ _ _ =>
    intro h
    simp only [Expr.looseBVarsBounded] at h
    have hargs := looseBVarsBounded_getAppArgs 0 h
    have hlt : entry.numParams + i < e.getAppArgs.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.all_eq_true.mp hargs _ (List.getElem_mem hlt)
  | @iota e c us cv mI rP rules major _ _ _ _ _ rl _ _ hrec hlen _ _ _ _ hrl _ _ _ _ _ _ _ _ ihm =>
    intro h
    have hargs := looseBVarsBounded_getAppArgs 0 h
    have hlt : mI < e.getAppArgs.length := by omega
    have hmajIn : (e.getAppArgs.getD mI (.bvar 0)).looseBVarsBounded 0 = true := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact List.all_eq_true.mp hargs _ (List.getElem_mem hlt)
    have hmajLbb := ihm hmajIn
    rw [looseBVarsBounded_mkAppN, looseBVarsBounded_instantiateLevelParams,
      hsLbb.recRhsLbb c cv mI rP rules hrec rl (List.mem_of_find?_eq_some hrl), List.all_append,
      list_all_take_true _ rP hargs,
      list_all_drop_true _ rl.ctorParams (looseBVarsBounded_getAppArgs 0 hmajLbb)]
    rfl

private theorem looseBVarsBounded_abstract1_succ (id : Nat) :
    ∀ (e : KExpr) (k : Nat),
      e.looseBVarsBounded k = true → (e.abstract1 id k).looseBVarsBounded (k + 1) = true
  | .bvar i, k, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [Expr.abstract1, Expr.looseBVarsBounded, decide_eq_true_eq]
    omega
  | .fvar j _, k, _ => by
    simp only [Expr.abstract1]
    split <;> simp [Expr.looseBVarsBounded]
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨looseBVarsBounded_abstract1_succ id f k h.1, looseBVarsBounded_abstract1_succ id a k h.2⟩
  | .lam t b _, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨looseBVarsBounded_abstract1_succ id t k h.1, looseBVarsBounded_abstract1_succ id b (k + 1) h.2⟩
  | .forallE t b _, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨looseBVarsBounded_abstract1_succ id t k h.1, looseBVarsBounded_abstract1_succ id b (k + 1) h.2⟩
  | .letE t u b _, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨⟨looseBVarsBounded_abstract1_succ id t k h.1.1, looseBVarsBounded_abstract1_succ id u k h.1.2⟩,
      looseBVarsBounded_abstract1_succ id b (k + 1) h.2⟩
  | .proj _ _ s, k, h => by
    simp only [Expr.looseBVarsBounded] at h
    exact looseBVarsBounded_abstract1_succ id s k h

/-- `PosFieldOk` preserves `looseBVarsBounded 0 = true` and `exprHasFVar fv = false` (for `fv < dep`)
whenever `ops.whnf` preserves them. -/
theorem PosFieldOk.pres_bounds {eqLvl : Level → Level → CheckM .anon Bool}
    {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {ctx : NestCtx .anon} {fuel : Nat} {prog : List (NestHole .anon)}
    {active : List (NestKey .anon)} {dep kb : Nat} {e w : KExpr} {k : NestFieldKind}
    (hwhLbb : ∀ d x y, ops.whnf env d x = .ok y →
      x.looseBVarsBounded 0 = true → y.looseBVarsBounded 0 = true)
    (hwhFv : ∀ (fv : Nat) d x y, ops.whnf env d x = .ok y →
      exprHasFVar fv x = false → exprHasFVar fv y = false)
    (hpos : PosFieldOk eqLvl ops env ctx fuel prog active dep kb e k w) :
    (e.looseBVarsBounded 0 = true → w.looseBVarsBounded 0 = true) ∧
    (∀ fv < dep, exprHasFVar fv e = false → exprHasFVar fv w = false) := by
  induction fuel generalizing prog active dep kb e w k with
  | zero => cases hpos
  | succ f ih =>
    cases hpos with
    | const hwh _ =>
      refine ⟨fun he => ?_, fun fv _ he => ?_⟩
      · split
        · exact hwhLbb _ _ _ hwh he
        · exact he
      · split
        · exact hwhFv fv _ _ _ hwh he
        · exact he
    | pi hwh _ _ hsub =>
      rename_i a' b' nb' bm' _ _
      have hrec := ih hsub
      refine ⟨fun he => ?_, fun fv hfvLt he => ?_⟩
      · have hpi := hwhLbb _ _ _ hwh he
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hpi ⊢
        have hbLbb := hrec.1 (looseBVarsBounded_instantiate1_sc rfl b' 0 hpi.2)
        exact ⟨hpi.1, looseBVarsBounded_abstract1_succ dep nb' 0 hbLbb⟩
      · have hpi := hwhFv fv _ _ _ hwh he
        simp only [exprHasFVar, Bool.or_eq_false_iff] at hpi ⊢
        have hne : exprHasFVar fv (.fvar dep a') = false := by
          simp only [exprHasFVar, beq_eq_false_iff_ne]; omega
        have hbFv := hrec.2 fv (by omega) (exprHasFVar_instantiate1_false hne b' 0 hpi.2)
        exact ⟨hpi.1, exprHasFVar_abstract1_false nb' 0 hbFv⟩
    | holeApp hwh _ _ _ _ _ _ => exact ⟨hwhLbb _ _ _ hwh, fun fv _ => hwhFv fv _ _ _ hwh⟩
    | contApp hwh _ _ _ _ _ _ _ _ _ _ _ _ _ => exact ⟨hwhLbb _ _ _ hwh, fun fv _ => hwhFv fv _ _ _ hwh⟩

/-- Propagation of `looseBVarsBounded 0 = true` and `exprHasFVar x = false` across all remaining
fields and the final return expression `cur` of `FieldsPosOk`. -/
private theorem fieldsPosOk_pres_bounds {eqLvl : Level → Level → CheckM .anon Bool}
    {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {ctx : NestCtx .anon} {fuel : Nat} {prog : List (NestHole .anon)}
    {active : List (NestKey .anon)} {base : Nat}
    (hwhLbb : ∀ d x y, ops.whnf env d x = .ok y →
      x.looseBVarsBounded 0 = true → y.looseBVarsBounded 0 = true)
    (hwhFv : ∀ (fv : Nat) d x y, ops.whnf env d x = .ok y →
      exprHasFVar fv x = false → exprHasFVar fv y = false) :
    ∀ {nF j : Nat} {e cur : KExpr} {ks : List NestFieldKind} {nds : List (KExpr × BinderMeta)},
      FieldsPosOk eqLvl ops env ctx fuel prog active base nF j e ks nds cur →
      e.looseBVarsBounded 0 = true →
      (cur.looseBVarsBounded 0 = true ∧ ∀ p ∈ nds, p.1.looseBVarsBounded 0 = true) ∧
      (∀ fv, fv < base + j → exprHasFVar fv e = false →
        exprHasFVar fv cur = false ∧ ∀ p ∈ nds, exprHasFVar fv p.1 = false)
  | 0, _, _, _, _, _, .nil, hlbb =>
    ⟨⟨hlbb, fun _ hp => nomatch hp⟩, fun _ _ hfv => ⟨hfv, fun _ hp => nomatch hp⟩⟩
  | _ + 1, j, .forallE a b bm, cur, _ :: ks, (_, _) :: nds, .cons hpos hrest, hlbb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbb
    have hpb := hpos.pres_bounds hwhLbb hwhFv
    have haLbb : a.looseBVarsBounded 0 = true := hlbb.1
    have hwLbb := hpb.1 haLbb
    have hbLbb : (b.instantiate1 (.fvar (base + j) a)).looseBVarsBounded 0 = true :=
      looseBVarsBounded_instantiate1_sc rfl b 0 hlbb.2
    obtain ⟨⟨hcurLbb, hndsLbb⟩, hrestFv⟩ := fieldsPosOk_pres_bounds hwhLbb hwhFv hrest hbLbb
    refine ⟨⟨hcurLbb, ?_⟩, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hwLbb
      · exact hndsLbb p hp'
    · intro fv hfvLt hfv
      simp only [exprHasFVar, Bool.or_eq_false_iff] at hfv
      have hwFv := hpb.2 fv hfvLt hfv.1
      have hfvarNe : exprHasFVar fv (.fvar (base + j) a) = false := by
        simp only [exprHasFVar, beq_eq_false_iff_ne]; omega
      have hbFv : exprHasFVar fv (b.instantiate1 (.fvar (base + j) a)) = false :=
        exprHasFVar_instantiate1_false hfvarNe b 0 hfv.2
      obtain ⟨hcurFv, hndsFv⟩ := hrestFv fv (by omega) hbFv
      refine ⟨hcurFv, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hwFv
      · exact hndsFv p hp'

/-- Helper induction connecting `PosFieldsTrace` (with `KernelSubst::expr_has_bvar_at(body, 0) = 0`
on every non-ordinary field) to `FieldsPosOk` to prove that no non-ordinary field `i` is mentioned
by any later normalized domain `nds.drop (i + 1)` or by `cur`. -/
private theorem fieldsPosOk_nonOrd_free_go
    {eqLvl : Level → Level → CheckM .anon Bool}
    {ops : CheckerOps .anon (CheckM .anon)} {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon} {fuel : Nat} {prog : List (NestHole .anon)}
    {active : List (NestKey .anon)} {base : Nat} {calls : List (Call F)} {rc blocks : SV}
    (hgood : Core.CoreGood cS calls)
    (hwhLbb : ∀ d x y, ops.whnf cS.env d x = .ok y →
      x.looseBVarsBounded 0 = true → y.looseBVarsBounded 0 = true)
    (hwhFv : ∀ (fv : Nat) d x y, ops.whnf cS.env d x = .ok y →
      exprHasFVar fv x = false → exprHasFVar fv y = false)
    (hnonOrdCorr : ∀ {d_aug : Nat} {types dom nonOrd : SV} {h h₁ : Heap F}
        {d_circ dep : Nat} {Γ : Nat → KExpr} {a_raw a_nest w : KExpr} {k : NestFieldKind},
      PosAugTrace calls rc blocks d_aug types dom nonOrd h h₁ →
      Core.Tm cS.κ d_circ Γ h 0 a_raw dom →
      PosRel ctx d_circ dep a_raw a_nest →
      PosFieldOk eqLvl ops cS.env ctx fuel prog active dep 0 a_nest k w →
      k ≠ .ordinary → nonOrd ≠ .field 0) :
    ∀ {nF j : Nat} {e_nest cur : KExpr} {ks : List NestFieldKind} {nds : List (KExpr × BinderMeta)}
      {types tyV : SV} {h h' : Heap F} {d_circ : Nat} {Γ : Nat → KExpr} {e_raw : KExpr},
      FieldsPosOk eqLvl ops cS.env ctx fuel prog active base nF j e_nest ks nds cur →
      PosFieldsTrace calls rc blocks types tyV h h' →
      Core.Tm cS.κ d_circ Γ h 0 e_raw tyV →
      PosRel ctx d_circ (base + j) e_raw e_nest →
      e_nest.looseBVarsBounded 0 = true →
      e_nest.fvarB ≤ base + j →
      (∀ i < nF, ks.getD i .ordinary ≠ .ordinary →
        (∀ p ∈ nds.drop (i + 1), p.1.looseBVarsBounded 0 = true ∧
          exprHasFVar (base + j + i) p.1 = false) ∧
        exprHasFVar (base + j + i) cur = false)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, .nil, _, _, _, _, _ =>
    fun _ hi => absurd hi (Nat.not_lt_zero _)
  | nF + 1, j, .forallE a_nest b_nest bm, cur, k :: ks, (w, bm') :: nds,
      types, tyV, h, h', d_circ, Γ, e_raw, hfp, tr, htm, hrel, hlbb, hfvB => by
    cases hfp with
    | cons hpos hrest =>
    induction tr generalizing d_circ Γ e_raw with
    | forallE hload haug hnonOrd hcons htrRest =>
      obtain ⟨a_raw, b_raw, ℓ, rfl, ha_tm, hb_tm, _⟩ := htm.forallE_of_load hload
      obtain ⟨hnp, hdep, hre⟩ := hrel
      obtain ⟨ha_rel, hb_rel⟩ : PosRelExpr ctx a_raw a_nest ∧ PosRelExpr ctx b_raw b_nest := by
        generalize he1 : Expr.forallE a_raw b_raw (bmeta ℓ) = e1 at hre
        cases hre with
        | forallE ha hb => injection he1 with h1 h2; subst h1 h2; exact ⟨ha, hb⟩
      have haRel : PosRel ctx d_circ (base + j) a_raw a_nest := ⟨hnp, hdep, ha_rel⟩
      simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbb
      rw [Expr.fvarB_eq] at hfvB
      simp only [Expr.fvarRange, Nat.max_le] at hfvB
      have hbLbb : (b_nest.instantiate1 (.fvar (base + j) a_nest)).looseBVarsBounded 0 = true :=
        looseBVarsBounded_instantiate1_sc rfl b_nest 0 hlbb.2
      have hbFvB : (b_nest.instantiate1 (.fvar (base + j) a_nest)).fvarB ≤ base + (j + 1) := by
        have hgo : ∀ (x v : KExpr) (c m : Nat), x.fvarRange ≤ m → v.fvarRange ≤ m →
            (x.instantiate1 v c).fvarRange ≤ m := by
          intro x v
          induction x with
          | bvar i =>
            intro c m _ hv
            simp only [Expr.instantiate1]
            split
            · exact hv
            · split <;> exact Nat.zero_le _
          | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _ hx _; exact hx
          | app f a ihf iha =>
            intro c m hx hv
            simp only [Expr.fvarRange, Nat.max_le] at hx
            simp only [Expr.instantiate1, Expr.fvarRange, Nat.max_le]
            exact ⟨ihf c m hx.1 hv, iha c m hx.2 hv⟩
          | lam t b _ iht ihb =>
            intro c m hx hv
            simp only [Expr.fvarRange, Nat.max_le] at hx
            simp only [Expr.instantiate1, Expr.fvarRange, Nat.max_le]
            exact ⟨iht c m hx.1 hv, ihb (c + 1) m hx.2 hv⟩
          | forallE t b _ iht ihb =>
            intro c m hx hv
            simp only [Expr.fvarRange, Nat.max_le] at hx
            simp only [Expr.instantiate1, Expr.fvarRange, Nat.max_le]
            exact ⟨iht c m hx.1 hv, ihb (c + 1) m hx.2 hv⟩
          | letE t u b _ iht ihu ihb =>
            intro c m hx hv
            simp only [Expr.fvarRange, Nat.max_le] at hx
            simp only [Expr.instantiate1, Expr.fvarRange, Nat.max_le]
            exact ⟨⟨iht c m hx.1.1 hv, ihu c m hx.1.2 hv⟩, ihb (c + 1) m hx.2 hv⟩
          | proj _ _ s ihs => intro c m hx hv; exact ihs c m hx hv
        rw [Expr.fvarB_eq]
        exact hgo b_nest (.fvar (base + j) a_nest) 0 (base + (j + 1))
          (by omega) (by simp [Expr.fvarRange])
      intro i hi hk
      cases i with
      | zero =>
        simp only [List.getD_cons_zero] at hk
        have hne0 := hnonOrdCorr haug ha_tm haRel hpos hk
        rcases hnonOrd with ⟨h0, _⟩ | ⟨_, hobsBvar⟩
        · exact absurd h0 hne0
        · obtain ⟨cs, ev, _, hin⟩ := hobsBvar
          have hbnd := (hgood.sub hin).bounded
          have hnoBvarRaw : b_raw.hasLooseBVar 0 = false :=
            (Decl.expr_has_bvar_at_zero_spec (by omega : 0 < 1) (by decide) hbnd
              (hb_tm.mono haug.heap_extends) ev).1
          have hnoBvarNest : b_nest.hasLooseBVar 0 = false := by
            rw [← hb_rel.hasLooseBVar_eq 0]; exact hnoBvarRaw
          have hbNoFv : exprHasFVar (base + j) (b_nest.instantiate1 (.fvar (base + j) a_nest)) = false :=
            exprHasFVar_instantiate1_of_not_hasLooseBVar b_nest 0
              (exprHasFVar_false_of_fvarB_le (by rw [Expr.fvarB_eq]; exact hfvB.2)) hnoBvarNest
          obtain ⟨⟨_, hndsLbb⟩, hrestFv⟩ := fieldsPosOk_pres_bounds hwhLbb hwhFv hrest hbLbb
          obtain ⟨hcurFv, hndsFv⟩ := hrestFv (base + j) (by omega) hbNoFv
          simp only [Nat.add_zero, List.drop_succ_cons, List.drop_zero]
          exact ⟨fun p hp => ⟨hndsLbb p hp, hndsFv p hp⟩, hcurFv⟩
      | succ i' =>
        simp only [List.getD_cons_succ] at hk
        have e23 : Heap.Extends _ _ := hcons ▸ Heap.Extends.snoc _ _
        have hrel' : PosRel ctx (d_circ + 1) (base + (j + 1))
            (b_raw.instantiate1 (.fvar d_circ a_raw)) (b_nest.instantiate1 (.fvar (base + j) a_nest)) := by
          have hs := (PosRel.hrelForall ⟨hnp, hdep, hre⟩).2
          simpa [Nat.add_assoc] using hs
        have hidx : base + j + (i' + 1) = base + (j + 1) + i' := by omega
        rw [hidx]
        rcases hnonOrd with ⟨_, rfl⟩ | ⟨_, hobs⟩
        · have hb_tm' := (hb_tm.mono (haug.heap_extends.trans e23)).open_body
            (Core.Ghost.extend_at Γ d_circ a_raw) (Core.Ghost.extend_below Γ d_circ a_raw)
          simpa [List.drop_succ_cons] using
            fieldsPosOk_nonOrd_free_go hgood hwhLbb hwhFv hnonOrdCorr
              hrest htrRest hb_tm' hrel' hbLbb hbFvB i' (by omega) hk
        · have hb_tm' := (hb_tm.mono (haug.heap_extends.trans (hobs.heap_extends.trans e23))).open_body
            (Core.Ghost.extend_at Γ d_circ a_raw) (Core.Ghost.extend_below Γ d_circ a_raw)
          simpa [List.drop_succ_cons] using
            fieldsPosOk_nonOrd_free_go hgood hwhLbb hwhFv hnonOrdCorr
              hrest htrRest hb_tm' hrel' hbLbb hbFvB i' (by omega) hk
    | letE hload hinst htrRest ih =>
      obtain ⟨_, _, _, rfl, _, hv_tm, hb_tm⟩ := htm.letE_of_load hload
      have htm' := posRel_hletTm (hinstBd_of_coreGood_sub hgood) hv_tm hb_tm hinst
      exact ih d_circ Γ _ htm' hrel
    | other hload hnotPi hnotLet =>
      exfalso
      obtain ⟨_, _, hre⟩ := hrel
      have ⟨a_raw, b_raw, bm_raw, hEqRaw⟩ : ∃ a_raw b_raw bm_raw, e_raw = .forallE a_raw b_raw bm_raw := by
        generalize he2 : Expr.forallE a_nest b_nest bm = e2 at hre
        cases hre with
        | forallE _ _ => exact ⟨_, _, _, rfl⟩
        | _ => cases he2
      subst hEqRaw
      generalize he3 : Expr.forallE a_raw b_raw bm_raw = e3 at htm
      cases htm with
      | forallE cell _ _ _ =>
        have hld := Core.loadValue_enum_cell cell
        rw [hld] at hload; injection hload with hv
        exact hnotPi [_, _, _] rfl hv.symm
      | letE cell _ _ _ =>
        have hld := Core.loadValue_enum_cell cell
        rw [hld] at hload; injection hload with hv
        exact hnotLet [_, _, _] rfl hv.symm
      | bvarLocal _ _ _ | bvarFree _ _ _ _ | sort _ _ | const _ _ _ | app _ _ _
      | lam _ _ _ _ | litNat _ _ _ | litStr _ _ _ | proj _ _ _ => cases he3

/-- **Obligation 3A (3F — `structUsedLater` guard discharge from `PosFieldsTrace`)**:
uses the `KernelSubst::expr_has_bvar_at(body, 0) = 0` check in `PosFieldsTrace.forallE` to
discharge the full `fieldOrder` / `structUsedLater` guard of `FieldsPosOk` via
`Stage3PosGlue.fieldOrder_guard_false_of_fieldsPosOk`. -/
theorem fieldsPosOk_structUsedLater_false_of_posFieldsTrace
    {eqLvl : Level → Level → CheckM .anon Bool}
    {ops : CheckerOps .anon (CheckM .anon)} {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon} {fuel : Nat} {prog : List (NestHole .anon)}
    {active : List (NestKey .anon)} {hi nF : Nat} {crest cur : KExpr}
    {ks : List NestFieldKind} {nds : List (KExpr × BinderMeta)}
    {calls : List (Call F)} {rc blocks types tyV : SV} {h h' : Heap F}
    {d_circ : Nat} {Γ : Nat → KExpr} {e_raw : KExpr}
    (hgood : Core.CoreGood cS calls)
    (hwhLbb : ∀ d x y, ops.whnf cS.env d x = .ok y →
      x.looseBVarsBounded 0 = true → y.looseBVarsBounded 0 = true)
    (hwhFv : ∀ (fv : Nat) d x y, ops.whnf cS.env d x = .ok y →
      exprHasFVar fv x = false → exprHasFVar fv y = false)
    (hnonOrdCorr : ∀ {d_aug : Nat} {types dom nonOrd : SV} {h₀ h₁ : Heap F}
        {d_c dep : Nat} {Γ₀ : Nat → KExpr} {a_raw a_nest w : KExpr} {k : NestFieldKind},
      PosAugTrace calls rc blocks d_aug types dom nonOrd h₀ h₁ →
      Core.Tm cS.κ d_c Γ₀ h₀ 0 a_raw dom →
      PosRel ctx d_c dep a_raw a_nest →
      PosFieldOk eqLvl ops cS.env ctx fuel prog active dep 0 a_nest k w →
      k ≠ .ordinary → nonOrd ≠ .field 0)
    (hfields : FieldsPosOk eqLvl ops cS.env ctx fuel prog active hi nF 0 crest ks nds cur)
    (htr : PosFieldsTrace calls rc blocks types tyV h h')
    (htm : Core.Tm cS.κ d_circ Γ h 0 e_raw tyV)
    (hrel : PosRel ctx d_circ hi e_raw crest)
    (hlbb : crest.looseBVarsBounded 0 = true)
    (hfvB : crest.fvarB ≤ hi) :
    ((List.range nF).any fun i =>
      ks.getD i .ordinary != .ordinary &&
      structUsedLater (closeTelescope nds hi cur) 0 i) = false := by
  have hcurB : cur.looseBVarsBounded 0 = true :=
    (fieldsPosOk_pres_bounds hwhLbb hwhFv hfields hlbb).1.1
  have hnonOrd := fieldsPosOk_nonOrd_free_go hgood hwhLbb hwhFv hnonOrdCorr
    hfields htr htm (by simpa using hrel) hlbb (by simpa using hfvB)
  exact fieldOrder_guard_false_of_fieldsPosOk hfields hcurB (by simpa using hnonOrd)

private theorem nestOcc_instantiate1_fvar_ge {names : List (Key .anon)} {lo hi i : Nat} {ty : KExpr}
    (hge : hi ≤ i) :
    ∀ (e : KExpr) (k : Nat),
      e.nestOcc names lo hi = false →
      (e.instantiate1 (.fvar i ty) k).nestOcc names lo hi = false
  | .bvar j, k, _ => by
    simp only [Expr.instantiate1]
    split
    · simp only [Expr.nestOcc, decide_eq_false_iff_not]
      omega
    · split <;> rfl
  | .fvar _ _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, k, h => by
    simp only [Expr.nestOcc, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1, Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨nestOcc_instantiate1_fvar_ge hge f k h.1, nestOcc_instantiate1_fvar_ge hge a k h.2⟩
  | .lam t b _, k, h => by
    simp only [Expr.nestOcc, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1, Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨nestOcc_instantiate1_fvar_ge hge t k h.1, nestOcc_instantiate1_fvar_ge hge b (k + 1) h.2⟩
  | .forallE t b _, k, h => by
    simp only [Expr.nestOcc, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1, Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨nestOcc_instantiate1_fvar_ge hge t k h.1, nestOcc_instantiate1_fvar_ge hge b (k + 1) h.2⟩
  | .letE t u b _, k, h => by
    simp only [Expr.nestOcc, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiate1, Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨⟨nestOcc_instantiate1_fvar_ge hge t k h.1.1, nestOcc_instantiate1_fvar_ge hge u k h.1.2⟩,
      nestOcc_instantiate1_fvar_ge hge b (k + 1) h.2⟩
  | .proj _ _ s, k, h => by
    simp only [Expr.nestOcc] at h
    exact nestOcc_instantiate1_fvar_ge hge s k h

private theorem getAppArgs_of_openPisAtFvars_stripPis {names : List (Key .anon)} {lo hi : Nat} :
    ∀ {n d : Nat} {e body cur : KExpr} {bs : List (KExpr × BinderMeta)} {fvs : List KExpr},
      hi ≤ d →
      e.stripPis n = some (bs, body) →
      openPisAtFvars n e d = some (fvs, cur) →
      (∃ h ty, body.getAppFn = .fvar h ty) →
      body.getAppArgs.all (fun x => !x.nestOcc names lo hi) = true →
      cur.getAppArgs.all (fun x => !x.nestOcc names lo hi) = true
  | 0, _, e, body, cur, bs, fvs, _, hstrip, hop, _, hargs => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hstrip
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    rw [← hop.2, hstrip.2]; exact hargs
  | n + 1, d, .forallE dom b bm, body, cur, bs, fvs, hd, hstrip, hop, hfn, hargs => by
    simp only [Expr.stripPis] at hstrip
    obtain ⟨⟨bs0, body0⟩, hstrip0, hprod⟩ := Option.map_eq_some_iff.mp hstrip
    obtain ⟨_, rfl⟩ := Prod.mk.inj hprod
    simp only [openPisAtFvars] at hop
    cases hop0 : openPisAtFvars n (b.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [hop0] at hop; cases hop
    | some p =>
      rw [hop0] at hop
      obtain ⟨fvs0, cur0⟩ := p
      simp only [Option.some.injEq, Prod.mk.injEq] at hop
      obtain ⟨_, rfl⟩ := hop
      obtain ⟨bs2, hstrip2⟩ := instantiate1_stripPis_body (v := .fvar d dom) (k := 0) hstrip0
      obtain ⟨h_fv, ty_fv, hfnEq⟩ := hfn
      have hfn' : (body0.instantiate1 (.fvar d dom) (0 + n)).getAppFn = .fvar h_fv ty_fv := by
        have hgo : ∀ (x : KExpr) (k : Nat), x.getAppFn = .fvar h_fv ty_fv →
            (x.instantiate1 (.fvar d dom) k).getAppFn = .fvar h_fv ty_fv := by
          intro x
          induction x with
          | fvar _ _ => intro _ hx; simpa [Expr.instantiate1, Expr.getAppFn] using hx
          | app f a ihf _ => intro k hx; simp only [Expr.getAppFn] at hx; simp only [Expr.instantiate1, Expr.getAppFn]; exact ihf k hx
          | _ => intro _ hx; simp [Expr.getAppFn] at hx
        exact hgo body0 (0 + n) hfnEq
      have hargs' : (body0.instantiate1 (.fvar d dom) (0 + n)).getAppArgs.all
          (fun x => !x.nestOcc names lo hi) = true := by
        have hgo : ∀ (x : KExpr) (k : Nat),
            x.getAppFn = .fvar h_fv ty_fv →
            x.getAppArgs.all (fun y => !y.nestOcc names lo hi) = true →
            (x.instantiate1 (.fvar d dom) k).getAppArgs.all (fun y => !y.nestOcc names lo hi) = true := by
          intro x
          induction x with
          | fvar _ _ => intro _ _ _; rfl
          | app f a ihf _ =>
            intro k hx ha
            simp only [Expr.getAppFn] at hx
            simp only [Expr.getAppArgs, List.all_append, List.all_cons, List.all_nil,
              Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at ha
            simp only [Expr.instantiate1, Expr.getAppArgs, List.all_append, List.all_cons,
              List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true']
            exact ⟨ihf k hx ha.1, nestOcc_instantiate1_fvar_ge hd a k ha.2⟩
          | _ => intro _ hx _; simp [Expr.getAppFn] at hx
        exact hgo body0 (0 + n) hfnEq hargs
      exact getAppArgs_of_openPisAtFvars_stripPis (by omega : hi ≤ d + 1) hstrip2 hop0
        ⟨h_fv, ty_fv, hfn'⟩ hargs'
  | _ + 1, _, .bvar _, _, _, _, _, _, hstrip, _, _, _
  | _ + 1, _, .fvar _ _, _, _, _, _, _, hstrip, _, _, _
  | _ + 1, _, .sort _, _, _, _, _, _, hstrip, _, _, _
  | _ + 1, _, .const _ _, _, _, _, _, _, hstrip, _, _, _
  | _ + 1, _, .app _ _, _, _, _, _, _, hstrip, _, _, _
  | _ + 1, _, .lam _ _ _, _, _, _, _, _, hstrip, _, _, _
  | _ + 1, _, .letE _ _ _ _, _, _, _, _, _, hstrip, _, _, _
  | _ + 1, _, .lit _, _, _, _, _, _, hstrip, _, _, _
  | _ + 1, _, .proj _ _ _, _, _, _, _, _, hstrip, _, _, _ => by
    simp [Expr.stripPis] at hstrip

private theorem posRelExpr_member_app_inv {ctx : NestCtx .anon} (hnd : ctx.names.Nodup)
    {m : Nat} (hm : m < ctx.names.length) {us : List Level} {ps : List KExpr}
    (hpsLen : ps.length = ctx.nP)
    {e₂ : KExpr} (hr : PosRelExpr ctx (Expr.mkAppN (.const (ctx.names[m]'hm) us) ps) e₂) :
    ∃ ty, e₂ = .fvar (ctx.nP + m) ty := by
  have hmemC : ctx.names.contains (ctx.names[m]'hm) = true :=
    List.contains_iff_mem.mpr (List.getElem_mem hm)
  generalize heq : Expr.mkAppN (.const (ctx.names[m]'hm) us) ps = e₁ at hr
  cases hr with
  | @fvarHole m' us' ps' ty' hm' _ _ _ =>
    have hfn := congrArg Expr.getAppFn heq
    rw [Expr.getAppFn_mkAppN, Expr.getAppFn_mkAppN] at hfn
    simp only [Expr.getAppFn, Expr.const.injEq] at hfn
    have hfin := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨m', hm'⟩) (a₂ := ⟨m, hm⟩) hfn.1.symm
    have hmeq : m' = m := congrArg Fin.val hfin
    subst hmeq
    exact ⟨ty', rfl⟩
  | const hnotMem =>
    exfalso
    have hfn := congrArg Expr.getAppFn heq
    rw [Expr.getAppFn_mkAppN] at hfn
    simp only [Expr.getAppFn, Expr.const.injEq] at hfn
    rw [← hfn.1, hmemC] at hnotMem; cases hnotMem
  | @app f₁ f₂ a₁ a₂ hf _ =>
    exfalso
    have hlen : f₁.getAppArgs.length < ctx.nP := by
      have h1 := congrArg (fun e => e.getAppArgs.length) heq
      rw [Expr.getAppArgs_mkAppN] at h1
      simp only [Expr.getAppArgs, List.nil_append, List.length_append, List.length_singleton] at h1
      omega
    have hfn : f₁.getAppFn = .const (ctx.names[m]'hm) us := by
      have h1 := congrArg Expr.getAppFn heq
      rw [Expr.getAppFn_mkAppN] at h1
      simpa [Expr.getAppFn] using h1.symm
    have hno : ∀ (x y : KExpr), PosRelExpr ctx x y →
        x.getAppFn = .const (ctx.names[m]'hm) us →
        x.getAppArgs.length < ctx.nP → False := by
      intro x y hxy
      induction hxy with
      | const hnm =>
        intro hx _; simp only [Expr.getAppFn, Expr.const.injEq] at hx
        rw [hx.1, hmemC] at hnm; cases hnm
      | app _ _ ihf _ =>
        intro hx hlt
        simp only [Expr.getAppFn] at hx
        simp only [Expr.getAppArgs, List.length_append, List.length_singleton] at hlt
        exact ihf hx (by omega)
      | @fvarHole _ _ ps0 _ _ _ hps0 _ =>
        intro _ hlt
        rw [Expr.getAppArgs_mkAppN] at hlt
        simp only [Expr.getAppArgs, List.nil_append] at hlt
        omega
      | _ => intro hx _; simp [Expr.getAppFn] at hx
    exact hno f₁ f₂ hf hfn hlen
  | bvar | fvarParam _ | fvarBinder _ | sort | lam _ _ | forallE _ _ | letE _ _ _ | lit | proj _ =>
    exfalso
    have hfn := congrArg Expr.getAppFn heq
    rw [Expr.getAppFn_mkAppN] at hfn
    simp [Expr.getAppFn] at hfn

/-- **Obligation 3B (3F — `nestResHead = true` and return-index member-freeness)**:
given `FieldsPosOk` at root `hi = ctx.hiAt 0` on `crest` whose `nF`-stripped return body
`body_nest` is related by `PosRelExpr ctx` to a member return application
`Expr.mkAppN (.const (ctx.names[m]'hm) us) (ps ++ idxs)` (as certified by
`KernelCheck::check_ctor_return_type` with canonical params `ps` and member-free indices `idxs`
from `list_any_mentions_block == 0`), proves both `nestResHead cur = true` and
`cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true`. -/
theorem ctorReturn_nestResHead_and_idxFree
    {eqLvl : Level → Level → CheckM .anon Bool}
    {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {ctx : NestCtx .anon} {fuel : Nat} {prog : List (NestHole .anon)}
    {active : List (NestKey .anon)} {nF m : Nat}
    {crest cur body_raw body_nest : KExpr}
    {ks : List NestFieldKind} {nds : List (KExpr × BinderMeta)}
    {bs : List (KExpr × BinderMeta)} {us : List Level} {ps idxs : List KExpr}
    (hnd : ctx.names.Nodup)
    (hfields : FieldsPosOk eqLvl ops env ctx fuel prog active (ctx.hiAt 0) nF 0 crest ks nds cur)
    (hstrip : crest.stripPis nF = some (bs, body_nest))
    (hrelBody : PosRelExpr ctx body_raw body_nest)
    (hm : m < ctx.names.length)
    (hpsLen : ps.length = ctx.nP)
    (hrawEq : body_raw = Expr.mkAppN (.const (ctx.names[m]'hm) us) (ps ++ idxs))
    (hidxFree : ∀ x ∈ idxs, exprMentionsAny ctx.names x = false) :
    nestResHead cur = true ∧
      cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true := by
  have hrelApp : PosRelExpr ctx
      (Expr.mkAppN (Expr.mkAppN (.const (ctx.names[m]'hm) us) ps) idxs) body_nest := by
    rw [← mkAppN_append_sc, ← hrawEq]; exact hrelBody
  have hdecomp : ∀ (args : List KExpr) (e₂ : KExpr),
      PosRelExpr ctx (Expr.mkAppN (Expr.mkAppN (.const (ctx.names[m]'hm) us) ps) args) e₂ →
      ∃ t args₂, e₂ = Expr.mkAppN (.fvar (ctx.nP + m) t) args₂ ∧
        List.Forall₂ (PosRelExpr ctx) args args₂ := by
    intro args
    induction args using List.reverseRecOn with
    | nil =>
      intro e₂ hr
      obtain ⟨t, rfl⟩ := posRelExpr_member_app_inv hnd hm hpsLen hr
      exact ⟨t, [], rfl, .nil⟩
    | append_singleton xs x ih =>
      intro e₂ hr
      rw [mkAppN_append_sc] at hr
      simp only [Expr.mkAppN] at hr
      generalize heq : Expr.app (Expr.mkAppN (Expr.mkAppN (.const (ctx.names[m]'hm) us) ps) xs) x = e₁ at hr
      cases hr with
      | app hf ha =>
        injection heq with hfEq haEq
        subst hfEq haEq
        obtain ⟨t, xs₂, rfl, hfor⟩ := ih _ hf
        refine ⟨t, xs₂ ++ [_], ?_, forall₂_append_sc hfor (.cons ha .nil)⟩
        rw [mkAppN_append_sc]; rfl
      | @fvarHole m' us' ps' ty' hm' _ hps' _ =>
        exfalso
        have hlenEq := congrArg (fun e => e.getAppArgs.length) heq
        rw [Expr.getAppArgs_mkAppN] at hlenEq
        simp only [Expr.getAppArgs, List.nil_append, List.length_append, List.length_singleton] at hlenEq
        rw [Expr.getAppArgs_mkAppN, Expr.getAppArgs_mkAppN] at hlenEq
        simp only [Expr.getAppArgs, List.nil_append, List.length_append] at hlenEq
        omega
      | bvar | fvarParam _ | fvarBinder _ | sort | const _ | lam _ _ | forallE _ _ | letE _ _ _ | lit | proj _ =>
        cases heq
  obtain ⟨t, idxs_nest, rfl, hfor⟩ := hdecomp idxs body_nest hrelApp
  have hfn : (Expr.mkAppN (.fvar (ctx.nP + m) t) idxs_nest).getAppFn = .fvar (ctx.nP + m) t := by
    rw [Expr.getAppFn_mkAppN]; rfl
  have hresHead : nestResHead cur = true := nestResHead_of_fieldsPosOk hfields hstrip hfn
  have hargsFreeBody : (Expr.mkAppN (.fvar (ctx.nP + m) t) idxs_nest).getAppArgs.all
      (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true := by
    rw [Expr.getAppArgs_mkAppN]
    simp only [Expr.getAppArgs, List.nil_append]
    have hgo : ∀ {xs ys : List KExpr}, List.Forall₂ (PosRelExpr ctx) xs ys →
        (∀ x ∈ xs, exprMentionsAny ctx.names x = false) →
        ys.all (fun y => !y.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true := by
      intro xs ys h
      induction h with
      | nil => intro _; rfl
      | @cons x y _ _ hxy _ ih =>
        intro hall
        have hx := hall _ List.mem_cons_self
        have hy : y.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false := by
          rw [hxy.nestOcc_eq_mentionsAny]; exact hx
        simp [hy, ih (fun z hz => hall z (List.mem_cons_of_mem _ hz))]
    exact hgo hfor hidxFree
  obtain ⟨_, _, fvs, hop⟩ := hfields.openPis_and_lengths
  rw [Nat.add_zero] at hop
  exact ⟨hresHead,
    getAppArgs_of_openPisAtFvars_stripPis (Nat.le_refl _) hstrip hop ⟨_, _, hfn⟩ hargsFreeBody⟩

/-! ## Section 4: 3-check `AuxClassesTrace` bridge → `ClassMajorOk`, outside-seed `ContKeyOk`, and `contKeyBridge` (3D) -/

/-- Boolean predicate certifying that `e` contains no `.letE` nodes. -/
def exprLetFree : Expr .anon → Bool
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => true
  | .app f a => exprLetFree f && exprLetFree a
  | .lam t b _ | .forallE t b _ => exprLetFree t && exprLetFree b
  | .letE _ _ _ _ => false
  | .proj _ _ s => exprLetFree s

private theorem abstract1_instantiate1_eq_self {d : Nat} {ty : Expr .anon} :
    ∀ (e : Expr .anon) (k : Nat),
      e.looseBVarsBounded (k + 1) = true →
      e.fvarB ≤ d →
      (e.instantiate1 (.fvar d ty) k).abstract1 d k = e := by
  intro e
  induction e with
  | bvar i =>
    intro k hlbb _
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlbb
    simp only [Expr.instantiate1]
    by_cases hik : i = k
    · rw [ite_eq_left hik]; subst hik
      simp [Expr.abstract1]
    · rw [ite_eq_right hik]
      have hng : ¬ i > k := by omega
      rw [ite_eq_right hng]
      rfl
  | fvar i t =>
    intro k _ hfv
    rw [Expr.fvarB_eq] at hfv
    simp only [Expr.fvarRange] at hfv
    simp only [Expr.instantiate1, Expr.abstract1]
    have hne : i ≠ d := by omega
    rw [ite_eq_right hne]
  | sort _ | const _ _ | lit _ => intro _ _ _; rfl
  | app f a ihf iha =>
    intro k hlbb hfv
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbb
    rw [Expr.fvarB_eq] at hfv
    simp only [Expr.fvarRange, Nat.max_le] at hfv
    simp only [Expr.instantiate1, Expr.abstract1,
      ihf k hlbb.1 (by rw [Expr.fvarB_eq]; exact hfv.1),
      iha k hlbb.2 (by rw [Expr.fvarB_eq]; exact hfv.2)]
  | lam t b _ iht ihb =>
    intro k hlbb hfv
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbb
    rw [Expr.fvarB_eq] at hfv
    simp only [Expr.fvarRange, Nat.max_le] at hfv
    simp only [Expr.instantiate1, Expr.abstract1,
      iht k hlbb.1 (by rw [Expr.fvarB_eq]; exact hfv.1),
      ihb (k + 1) hlbb.2 (by rw [Expr.fvarB_eq]; exact hfv.2)]
  | forallE t b _ iht ihb =>
    intro k hlbb hfv
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbb
    rw [Expr.fvarB_eq] at hfv
    simp only [Expr.fvarRange, Nat.max_le] at hfv
    simp only [Expr.instantiate1, Expr.abstract1,
      iht k hlbb.1 (by rw [Expr.fvarB_eq]; exact hfv.1),
      ihb (k + 1) hlbb.2 (by rw [Expr.fvarB_eq]; exact hfv.2)]
  | letE t u b _ iht ihu ihb =>
    intro k hlbb hfv
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbb
    rw [Expr.fvarB_eq] at hfv
    simp only [Expr.fvarRange, Nat.max_le] at hfv
    simp only [Expr.instantiate1, Expr.abstract1,
      iht k hlbb.1.1 (by rw [Expr.fvarB_eq]; exact hfv.1.1),
      ihu k hlbb.1.2 (by rw [Expr.fvarB_eq]; exact hfv.1.2),
      ihb (k + 1) hlbb.2 (by rw [Expr.fvarB_eq]; exact hfv.2)]
  | proj _ _ s ihs =>
    intro k hlbb hfv
    simp only [Expr.looseBVarsBounded] at hlbb
    rw [Expr.fvarB_eq] at hfv
    simp only [Expr.instantiate1, Expr.abstract1, ihs k hlbb (by rw [Expr.fvarB_eq]; exact hfv)]

private theorem exprLetFree_instantiate1 {v : Expr .anon} (hv : exprLetFree v = true) :
    ∀ (e : Expr .anon) (k : Nat),
      exprLetFree e = true → exprLetFree (e.instantiate1 v k) = true
  | .bvar _, _, _ => by
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> rfl
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, k, h => by
    simp only [exprLetFree, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, exprLetFree, Bool.and_eq_true]
    exact ⟨exprLetFree_instantiate1 hv f k h.1, exprLetFree_instantiate1 hv a k h.2⟩
  | .lam t b _, k, h => by
    simp only [exprLetFree, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, exprLetFree, Bool.and_eq_true]
    exact ⟨exprLetFree_instantiate1 hv t k h.1, exprLetFree_instantiate1 hv b (k + 1) h.2⟩
  | .forallE t b _, k, h => by
    simp only [exprLetFree, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, exprLetFree, Bool.and_eq_true]
    exact ⟨exprLetFree_instantiate1 hv t k h.1, exprLetFree_instantiate1 hv b (k + 1) h.2⟩
  | .letE _ _ _ _, _, h => by simp [exprLetFree] at h
  | .proj _ _ s, k, h => by
    simp only [exprLetFree] at h
    exact exprLetFree_instantiate1 hv s k h

private theorem fvarRange_instantiate1_le :
    ∀ (e v : Expr .anon) (k m : Nat),
      e.fvarRange ≤ m → v.fvarRange ≤ m → (e.instantiate1 v k).fvarRange ≤ m := by
  intro e v
  induction e with
  | bvar _ =>
    intro _ _ _ hv
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> exact Nat.zero_le _
  | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _ he _; exact he
  | app f a ihf iha =>
    intro k m he hv
    simp only [Expr.fvarRange, Nat.max_le] at he
    simp only [Expr.instantiate1, Expr.fvarRange, Nat.max_le]
    exact ⟨ihf k m he.1 hv, iha k m he.2 hv⟩
  | lam t b _ iht ihb =>
    intro k m he hv
    simp only [Expr.fvarRange, Nat.max_le] at he
    simp only [Expr.instantiate1, Expr.fvarRange, Nat.max_le]
    exact ⟨iht k m he.1 hv, ihb (k + 1) m he.2 hv⟩
  | forallE t b _ iht ihb =>
    intro k m he hv
    simp only [Expr.fvarRange, Nat.max_le] at he
    simp only [Expr.instantiate1, Expr.fvarRange, Nat.max_le]
    exact ⟨iht k m he.1 hv, ihb (k + 1) m he.2 hv⟩
  | letE t u b _ iht ihu ihb =>
    intro k m he hv
    simp only [Expr.fvarRange, Nat.max_le] at he
    simp only [Expr.instantiate1, Expr.fvarRange, Nat.max_le]
    exact ⟨⟨iht k m he.1.1 hv, ihu k m he.1.2 hv⟩, ihb (k + 1) m he.2 hv⟩
  | proj _ _ s ihs =>
    intro k m he hv
    simp only [Expr.fvarRange] at he
    exact ihs k m he hv

private theorem fvarB_instantiate1_le (e v : Expr .anon) (k m : Nat)
    (he : e.fvarB ≤ m) (hv : v.fvarB ≤ m) : (e.instantiate1 v k).fvarB ≤ m := by
  rw [Expr.fvarB_eq] at he hv ⊢
  exact fvarRange_instantiate1_le e v k m he hv

/-- **Obligation 4A (`Rules.Annot.refl_of_letFree`)**: every closed (`looseBVarsBounded 0 = true`),
`let`-free expression scoped below depth `d` (`e.fvarB ≤ d`) is reflexively annotated
(`Rules.Annot d e e`, hence `rulesJ.annot env d e e`). -/
theorem annot_refl_of_letFree :
    ∀ (e : Expr .anon) (d : Nat),
      exprLetFree e = true → e.looseBVarsBounded 0 = true → e.fvarB ≤ d → Rules.Annot d e e
  | .bvar _, _, _, _, _ => .bvar
  | .fvar i _, d, _, _, hfv => .fvar (by rw [Expr.fvarB_eq] at hfv; simp [Expr.fvarRange] at hfv; omega)
  | .sort _, _, _, _, _ => .sort
  | .const _ _, _, _, _, _ => .const
  | .lit _, _, _, _, _ => .lit
  | .app f a, d, hlf, hlbb, hfv => by
    simp only [exprLetFree, Bool.and_eq_true] at hlf
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbb
    rw [Expr.fvarB_eq] at hfv
    simp only [Expr.fvarRange, Nat.max_le] at hfv
    exact .app (annot_refl_of_letFree f d hlf.1 hlbb.1 (by rw [Expr.fvarB_eq]; exact hfv.1))
      (annot_refl_of_letFree a d hlf.2 hlbb.2 (by rw [Expr.fvarB_eq]; exact hfv.2))
  | .lam t b bm, d, hlf, hlbb, hfv => by
    simp only [exprLetFree, Bool.and_eq_true] at hlf
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbb
    rw [Expr.fvarB_eq] at hfv
    simp only [Expr.fvarRange, Nat.max_le] at hfv
    have ht := annot_refl_of_letFree t d hlf.1 hlbb.1 (by rw [Expr.fvarB_eq]; exact hfv.1)
    have hb := annot_refl_of_letFree (b.instantiate1 (.fvar d t)) (d + 1)
      (exprLetFree_instantiate1 rfl b 0 hlf.2)
      (looseBVarsBounded_instantiate1_sc rfl b 0 hlbb.2)
      (fvarB_instantiate1_le b (.fvar d t) 0 (d + 1)
        (by rw [Expr.fvarB_eq]; omega) (by rw [Expr.fvarB_eq]; simp [Expr.fvarRange]))
    have hstep := Rules.Annot.lam (mb := bm) (pw := bm.pw) ht hb
    have habs := abstract1_instantiate1_eq_self (d := d) (ty := t) b 0 hlbb.2
      (by rw [Expr.fvarB_eq]; exact hfv.2)
    rw [habs] at hstep
    cases bm; exact hstep
  | .forallE t b bm, d, hlf, hlbb, hfv => by
    simp only [exprLetFree, Bool.and_eq_true] at hlf
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbb
    rw [Expr.fvarB_eq] at hfv
    simp only [Expr.fvarRange, Nat.max_le] at hfv
    have ht := annot_refl_of_letFree t d hlf.1 hlbb.1 (by rw [Expr.fvarB_eq]; exact hfv.1)
    have hb := annot_refl_of_letFree (b.instantiate1 (.fvar d t)) (d + 1)
      (exprLetFree_instantiate1 rfl b 0 hlf.2)
      (looseBVarsBounded_instantiate1_sc rfl b 0 hlbb.2)
      (fvarB_instantiate1_le b (.fvar d t) 0 (d + 1)
        (by rw [Expr.fvarB_eq]; omega) (by rw [Expr.fvarB_eq]; simp [Expr.fvarRange]))
    have hstep := Rules.Annot.forallE (mb := bm) (pw := bm.pw) ht hb
    have habs := abstract1_instantiate1_eq_self (d := d) (ty := t) b 0 hlbb.2
      (by rw [Expr.fvarB_eq]; exact hfv.2)
    rw [habs] at hstep
    cases bm; exact hstep
  | .letE _ _ _ _, _, hlf, _, _ => by simp [exprLetFree] at hlf
  | .proj _ _ s, d, hlf, hlbb, hfv => by
    simp only [exprLetFree] at hlf
    simp only [Expr.looseBVarsBounded] at hlbb
    rw [Expr.fvarB_eq] at hfv
    exact .proj (annot_refl_of_letFree s d hlf hlbb (by rw [Expr.fvarB_eq]; exact hfv))
termination_by e => e.sizeB
decreasing_by all_goals (simp [Expr.sizeB]; try rw [Expr.sizeB_instantiate1 _ rfl]; omega)

private theorem replaceFVars_bounds_go {f : Nat → Option (Expr .anon)} {n : Nat}
    (hf : ∀ i v, f i = some v → v.bvarBound = 0 ∧ v.fvarRange ≤ n ∧ exprLetFree v = true) :
    ∀ (x : Expr .anon) (k : Nat),
      x.bvarBound ≤ k → x.fvarRange ≤ n → exprLetFree x = true →
      (x.replaceFVars f).bvarBound ≤ k ∧ (x.replaceFVars f).fvarRange ≤ n ∧
        exprLetFree (x.replaceFVars f) = true := by
  intro x
  induction x with
  | bvar j => intro k hbk _ _; exact ⟨hbk, Nat.zero_le _, rfl⟩
  | fvar j ty =>
    intro k _ hfv' _
    simp only [Expr.replaceFVars]
    cases hfj : f j with
    | none => simp only [Option.getD_none]; exact ⟨Nat.zero_le _, hfv', rfl⟩
    | some v =>
      simp only [Option.getD_some]
      have hvb := hf j v hfj
      exact ⟨by omega, hvb.2.1, hvb.2.2⟩
  | sort _ | const _ _ | lit _ => intro k _ _ _; exact ⟨Nat.zero_le _, Nat.zero_le _, rfl⟩
  | app f₁ a₁ ihf iha =>
    intro k hbk hfv' hlf'
    simp only [Expr.bvarBound, Nat.max_le] at hbk
    simp only [Expr.fvarRange, Nat.max_le] at hfv'
    simp only [exprLetFree, Bool.and_eq_true] at hlf'
    have r1 := ihf k hbk.1 hfv'.1 hlf'.1
    have r2 := iha k hbk.2 hfv'.2 hlf'.2
    exact ⟨by simp [Expr.replaceFVars, Expr.bvarBound, r1.1, r2.1],
      by simp [Expr.replaceFVars, Expr.fvarRange, r1.2.1, r2.2.1],
      by simp [Expr.replaceFVars, exprLetFree, r1.2.2, r2.2.2]⟩
  | lam t₁ b₁ _ iht ihb =>
    intro k hbk hfv' hlf'
    simp only [Expr.bvarBound, Nat.max_le] at hbk
    simp only [Expr.fvarRange, Nat.max_le] at hfv'
    simp only [exprLetFree, Bool.and_eq_true] at hlf'
    have r1 := iht k hbk.1 hfv'.1 hlf'.1
    have r2 := ihb (k + 1) (by omega) hfv'.2 hlf'.2
    exact ⟨by simp [Expr.replaceFVars, Expr.bvarBound]; omega,
      by simp [Expr.replaceFVars, Expr.fvarRange, r1.2.1, r2.2.1],
      by simp [Expr.replaceFVars, exprLetFree, r1.2.2, r2.2.2]⟩
  | forallE t₁ b₁ _ iht ihb =>
    intro k hbk hfv' hlf'
    simp only [Expr.bvarBound, Nat.max_le] at hbk
    simp only [Expr.fvarRange, Nat.max_le] at hfv'
    simp only [exprLetFree, Bool.and_eq_true] at hlf'
    have r1 := iht k hbk.1 hfv'.1 hlf'.1
    have r2 := ihb (k + 1) (by omega) hfv'.2 hlf'.2
    exact ⟨by simp [Expr.replaceFVars, Expr.bvarBound]; omega,
      by simp [Expr.replaceFVars, Expr.fvarRange, r1.2.1, r2.2.1],
      by simp [Expr.replaceFVars, exprLetFree, r1.2.2, r2.2.2]⟩
  | letE _ _ _ _ => intro _ _ _ hlf'; simp [exprLetFree] at hlf'
  | proj _ _ s ihs =>
    intro k hbk hfv' hlf'
    simp only [Expr.bvarBound] at hbk
    simp only [Expr.fvarRange] at hfv'
    simp only [exprLetFree] at hlf'
    exact ihs k hbk hfv' hlf'

private theorem replaceFVars_bounds {f : Nat → Option (Expr .anon)} {n : Nat}
    (hf : ∀ i v, f i = some v → v.bvarB = 0 ∧ v.fvarB ≤ n ∧ exprLetFree v = true)
    (e : Expr .anon) (hb : e.bvarB = 0) (hfv : e.fvarB ≤ n) (hlf : exprLetFree e = true) :
    (e.replaceFVars f).bvarB = 0 ∧ (e.replaceFVars f).fvarB ≤ n ∧
      exprLetFree (e.replaceFVars f) = true := by
  have hf' : ∀ i v, f i = some v → v.bvarBound = 0 ∧ v.fvarRange ≤ n ∧ exprLetFree v = true := by
    intro i v hfv'
    have h := hf i v hfv'
    rwa [Expr.bvarB_eq, Expr.fvarB_eq] at h
  rw [Expr.bvarB_eq] at hb
  rw [Expr.fvarB_eq] at hfv
  have hr := replaceFVars_bounds_go hf' e 0 (by omega) hfv hlf
  rw [Expr.bvarB_eq, Expr.fvarB_eq]
  exact ⟨Nat.le_zero.mp hr.1, hr.2.1, hr.2.2⟩

/-- **Obligation 4B (`classKeyCanon_bounds`)**: if the canonical parameter list `params` and
the key's arguments `k.ds` are closed (`bvarB = 0`), scoped within `p₁.nP` (`fvarB ≤ p₁.nP`),
and `let`-free, then every argument `x ∈ (classKeyCanon params k).ds` satisfies `x.bvarB = 0`,
`x.fvarB ≤ p₁.nP`, and `rulesJ.annot env₁ p₁.nP x x`. -/
theorem classKeyCanon_bounds {env₁ : Env .anon} {nP : Nat} {params : List (Expr .anon)}
    {k : ClassKey .anon}
    (hparams : ∀ p ∈ params, p.bvarB = 0 ∧ p.fvarB ≤ nP ∧ exprLetFree p = true)
    (hds : ∀ x ∈ k.ds, x.bvarB = 0 ∧ x.fvarB ≤ nP ∧ exprLetFree x = true) :
    ∀ x ∈ (classKeyCanon params k).ds,
      x.bvarB = 0 ∧ x.fvarB ≤ nP ∧ rulesJ.annot env₁ nP x x := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have hrep := replaceFVars_bounds (f := fun i => params[i]?) (n := nP)
    (fun i v hv => hparams v (List.mem_of_getElem? hv))
    y (hds y hy).1 (hds y hy).2.1 (hds y hy).2.2
  have hlbb : (y.replaceFVars fun i => params[i]?).looseBVarsBounded 0 = true := by
    have hgo : ∀ (z : Expr .anon) (k : Nat), z.bvarBound ≤ k → z.looseBVarsBounded k = true := by
      intro z
      induction z with
      | bvar j => intro k h; simp only [Expr.bvarBound] at h; simp [Expr.looseBVarsBounded]; omega
      | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _; rfl
      | app f a ihf iha =>
        intro k h; simp only [Expr.bvarBound, Nat.max_le] at h
        simp [Expr.looseBVarsBounded, ihf k h.1, iha k h.2]
      | lam t b _ iht ihb =>
        intro k h; simp only [Expr.bvarBound, Nat.max_le] at h
        simp [Expr.looseBVarsBounded, iht k h.1, ihb (k + 1) (by omega)]
      | forallE t b _ iht ihb =>
        intro k h; simp only [Expr.bvarBound, Nat.max_le] at h
        simp [Expr.looseBVarsBounded, iht k h.1, ihb (k + 1) (by omega)]
      | letE t u b _ iht ihu ihb =>
        intro k h; simp only [Expr.bvarBound, Nat.max_le] at h
        simp [Expr.looseBVarsBounded, iht k h.1.1, ihu k h.1.2, ihb (k + 1) (by omega)]
      | proj _ _ s ihs => intro k h; exact ihs k h
    exact hgo _ 0 (by rw [← Expr.bvarB_eq]; omega)
  exact ⟨hrep.1, hrep.2.1, annot_refl_of_letFree _ nP hrep.2.2 hlbb hrep.2.1⟩

private theorem piBinders_nestOcc_false_of_mentionsAny_false {names : List (Key .anon)}
    {nP hi : Nat} :
    ∀ {e : Expr .anon},
      exprMentionsAny names e = false →
      e.fvarB ≤ nP →
      e.piBinders.1.any (fun b => b.1.nestOcc names nP hi) = false := by
  intro e
  induction e with
  | forallE d b _ _ ihb =>
    intro hm hfv
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hm
    rw [Expr.fvarB_eq] at hfv
    simp only [Expr.fvarRange, Nat.max_le] at hfv
    have hdOcc : d.nestOcc names nP hi = false := by
      have hgo : ∀ (x : Expr .anon), exprMentionsAny names x = false → x.fvarRange ≤ nP →
          x.nestOcc names nP hi = false := by
        intro x
        induction x with
        | bvar _ | sort _ | lit _ => intro _ _; rfl
        | fvar i _ =>
          intro _ hfv'
          simp only [Expr.fvarRange] at hfv'
          simp only [Expr.nestOcc, decide_eq_false_iff_not]
          omega
        | const _ _ => intro hm' _; exact hm'
        | app f a ihf iha =>
          intro hm' hfv'
          simp only [exprMentionsAny, Bool.or_eq_false_iff] at hm'
          simp only [Expr.fvarRange, Nat.max_le] at hfv'
          simp only [Expr.nestOcc, Bool.or_eq_false_iff]
          exact ⟨ihf hm'.1 hfv'.1, iha hm'.2 hfv'.2⟩
        | lam t b' _ iht ihb =>
          intro hm' hfv'
          simp only [exprMentionsAny, Bool.or_eq_false_iff] at hm'
          simp only [Expr.fvarRange, Nat.max_le] at hfv'
          simp only [Expr.nestOcc, Bool.or_eq_false_iff]
          exact ⟨iht hm'.1 hfv'.1, ihb hm'.2 hfv'.2⟩
        | forallE t b' _ iht ihb =>
          intro hm' hfv'
          simp only [exprMentionsAny, Bool.or_eq_false_iff] at hm'
          simp only [Expr.fvarRange, Nat.max_le] at hfv'
          simp only [Expr.nestOcc, Bool.or_eq_false_iff]
          exact ⟨iht hm'.1 hfv'.1, ihb hm'.2 hfv'.2⟩
        | letE t u b' _ iht ihu ihb =>
          intro hm' hfv'
          simp only [exprMentionsAny, Bool.or_eq_false_iff] at hm'
          simp only [Expr.fvarRange, Nat.max_le] at hfv'
          simp only [Expr.nestOcc, Bool.or_eq_false_iff]
          exact ⟨⟨iht hm'.1.1 hfv'.1.1, ihu hm'.1.2 hfv'.1.2⟩, ihb hm'.2 hfv'.2⟩
        | proj _ _ s ihs => intro hm' hfv'; exact ihs hm' hfv'
      exact hgo d hm.1 hfv.1
    simp only [Expr.piBinders, List.any_cons, hdOcc, Bool.false_or]
    exact ihb hm.2 (by rw [Expr.fvarB_eq]; exact hfv.2)
  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _
  | proj _ _ _ => intro _ _; rfl

/-- **Obligation 4C (3-check `AuxClassesTrace.aux` specification)**:
unpacks the three checks in `KernelModeled::check_auxiliary_classes` (`obsFormerTele`,
`obsMentionsBlock`, `obsLevelEq`) into their exact IxCK semantic consequences:
1. `former_ty.stripPis (np + ni) = some (bs, .sort sRaw)` (from `Decl.former_is_tele_one_bounded_spec`),
2. `exprMentionsAny ctx.names former = false` and `former.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false` (from `PosAugRel.expr_mentions_block_zero_any`),
3. `∀ φ, Level.eval φ sI = Level.eval φ blockSort` and `semanticEqLvl sI blockSort = .ok true`
   (from `KernelLevels.levelEqual_obs` + `KernelLevels.levelEqual_eq_true_sound`). -/
theorem auxClassEntry_three_checks_spec
    {cS : Core.ScopedCtx} {ctx : NestCtx .anon} {Γ₀ Γ : Nat → KExpr} {d_circ np ni : Nat}
    {former_ty_E former_E : KExpr} {sI blockSort : Level}
    {former_tyV formerV blocksV levelV blockLevelV : SV}
    {calls : List (Call F)} {hStart h₃ h₃t h₅b h₅m h₇ h₇e : Heap F}
    (hcaddrNotMem : ∀ {a : Bytes.Address} {ca : SV} {h₀ h₁ : Heap F},
      Heap.Extends hStart h₀ →
      Bytes.RepAddressRef addrTy h₀ a ca →
      ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocksV] h₀ (.field 0) h₁ →
      ctx.names.contains (cS.κ (ixAddr a)) = false)
    (hnpni_lt : np + ni < 18446744069414584321)
    (hformerTm : Decl.TmExact cS.κ 0 Γ₀ h₃ 0 former_ty_E former_tyV)
    (obsFormerTele : Observed "KernelCheck::former_is_tele"
      [former_tyV, .field ((np + ni : Nat) : F)] h₃ (.field 1) h₃t)
    (hext₅ : Heap.Extends hStart h₅b)
    (hformerInstTm : Core.Tm cS.κ d_circ Γ h₅b 0 former_E formerV)
    (hformerFv : former_E.fvarB ≤ ctx.nP)
    (obsMentionsBlock : ObservedIn calls "KernelCheck::expr_mentions_block"
      [formerV, blocksV] h₅b (.field 0) h₅m)
    (hrepLevel : KernelLevels.RepKLevel h₇ sI levelV)
    (hrepBlock : KernelLevels.RepKLevel h₇ blockSort blockLevelV)
    (obsLevelEq : ∃ cs, ObsFn Obs.W "KernelLevels::level_equal"
      [levelV, blockLevelV] h₇ (.field 1) h₇e cs ∧ IxVM.Consistency.Bounded cs) :
    (∃ bs sRaw, former_ty_E.stripPis (np + ni) = some (bs, .sort sRaw) ∧ bs.length = np + ni) ∧
    (exprMentionsAny ctx.names former_E = false ∧
      former_E.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false) ∧
    ((∀ φ : LevelParam → Nat, Level.eval φ sI = Level.eval φ blockSort) ∧
      semanticEqLvl sI blockSort = .ok true) := by
  obtain ⟨_, evTele⟩ := obsFormerTele
  obtain ⟨_, bs, sRaw, hstrip, hlen⟩ :=
    Decl.former_is_tele_one_bounded_spec (np + ni) hnpni_lt hformerTm evTele
  have hmentZero : exprMentionsAny ctx.names former_E = false :=
    expr_mentions_block_zero_any hcaddrNotMem hext₅ hformerInstTm obsMentionsBlock
  have hidxFree : former_E.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false :=
    piBinders_nestOcc_false_of_mentionsAny_false hmentZero hformerFv
  obtain ⟨csL, evLvl, hbdL⟩ := obsLevelEq
  obtain ⟨hrLvl, _⟩ := IxVM.Refinement.Levels.levelEqual_obs evLvl hbdL hrepLevel hrepBlock
  have hlvTrue : KernelLevels.levelEqual sI blockSort = true := by
    cases h : KernelLevels.levelEqual sI blockSort with
    | true => rfl
    | false =>
      rw [h] at hrLvl
      simp only [Bool.false_eq_true, ↓reduceIte] at hrLvl
      exact absurd (Aiur.Value.field.inj hrLvl) one_ne_zero
  have hsem : ∀ φ : LevelParam → Nat, Level.eval φ sI = Level.eval φ blockSort :=
    KernelLevels.levelEqual_eq_true_sound hlvTrue
  exact ⟨⟨bs, sRaw, hstrip, hlen⟩, ⟨hmentZero, hidxFree⟩, ⟨hsem, semanticEqLvl_ok_true hsem⟩⟩

/-- **Obligation 4D (Uniform `seedFuel` over a finite list of outside `TargetMajor`s)**:
given per-seed `ContKeyOk` at individual fuels `F_M` (each produced by
`Stage3PosGlue.outsideSeed_ok_of_auxCtors`), computes a single uniform fuel bound `D_max`
so that `seedFuel := fun _ => D_max` discharges `ContKeyOk` simultaneously for every outside
major `M ∈ Ms` via `ContKeyOk.mono`. -/
theorem outsideSeeds_uniform_seedFuel
    {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {env₁ : Env .anon} {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    (Ms : List (TargetMajor .anon))
    (hper : ∀ M ∈ Ms, M.member = none →
      let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
      ∃ cvC capsC ty sL F,
        ctx.find? s.1.cname = some (.indInfo cvC capsC) ∧
        s.1.lvls.length = cvC.levelParams.length ∧
        (cvC.type.stripPis s.1.ds.length).isSome = true ∧
        instPisWith s.1.ds (cvC.type.instantiateLevelParams cvC.levelParams s.1.lvls) = some ty ∧
        ty.piBinders.2 = .sort sL ∧
        ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
        (∀ φ : LevelParam → Nat, Level.eval φ sL = Level.eval φ ctx.sort) ∧
        ContKeyOk eqLvl (oracleOps T) env₁ ctx F [] [] s.1.cname s.1.lvls s.1.ds s.2 ty) :
    ∃ D_max : Nat, ∀ M ∈ Ms, M.member = none →
      let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
      ∃ cvC capsC ty sL,
        ctx.find? s.1.cname = some (.indInfo cvC capsC) ∧
        s.1.lvls.length = cvC.levelParams.length ∧
        (cvC.type.stripPis s.1.ds.length).isSome = true ∧
        instPisWith s.1.ds (cvC.type.instantiateLevelParams cvC.levelParams s.1.lvls) = some ty ∧
        ty.piBinders.2 = .sort sL ∧
        ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
        (∀ φ : LevelParam → Nat, Level.eval φ sL = Level.eval φ ctx.sort) ∧
        ContKeyOk eqLvl (oracleOps T) env₁ ctx D_max [] [] s.1.cname s.1.lvls s.1.ds s.2 ty := by
  induction Ms with
  | nil => exact ⟨0, fun _ hM => nomatch hM⟩
  | cons M rest ih =>
    obtain ⟨D_rest, hrest⟩ := ih (fun N hN hmem => hper N (List.mem_cons_of_mem _ hN) hmem)
    by_cases hM : M.member = none
    · obtain ⟨cvC, capsC, ty, sL, F_M, h1, h2, h3, h4, h5, h6, h7, hck⟩ :=
        hper M List.mem_cons_self hM
      refine ⟨max F_M D_rest, fun N hN hNmem => ?_⟩
      rcases List.mem_cons.mp hN with rfl | hN'
      · exact ⟨cvC, capsC, ty, sL, h1, h2, h3, h4, h5, h6, h7, hck.mono_fuel (Nat.le_max_left _ _)⟩
      · obtain ⟨cvC', capsC', ty', sL', g1, g2, g3, g4, g5, g6, g7, gck⟩ := hrest N hN' hNmem
        exact ⟨cvC', capsC', ty', sL', g1, g2, g3, g4, g5, g6, g7, gck.mono_fuel (Nat.le_max_right _ _)⟩
    · refine ⟨D_rest, fun N hN hNmem => ?_⟩
      rcases List.mem_cons.mp hN with rfl | hN'
      · exact absurd hNmem hM
      · exact hrest N hN' hNmem

/-- **Obligation 4E (`PosAugDischargedHyps.contKeyBridge` from resolved outside seeds)**:
discharges the `contKeyBridge` obligation for every container application `n.{usE} args_nest`
by looking up the matching outside seed `(n, usE, args_nest.take nPc)` in the checked auxiliary
class table and invoking `nestInstTypeAt` + `ContKeyOk`. -/
theorem contKeyBridge_of_auxSeeds
    {T : OracleTables} {env₁ : Env .anon} {ctx : NestCtx .anon}
    (hlookup : ∀ {n : Key .anon} {usE : List Level} {args_nest : List KExpr} {nPc : Nat},
      ctx.names.contains n = false →
      nPc ≤ args_nest.length →
      (args_nest.drop nPc).all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true →
      (Expr.mkAppN (.const n usE) args_nest).nestOcc ctx.names ctx.nP (ctx.hiAt 0) = true →
      ∃ (cvC : ConstantVal .anon) (capsC : IndCaps .anon) (nIdx : Nat) (ctyE : Expr .anon)
        (ctors : List (ConstantVal .anon × Nat)) (sL : Level) (fuel₀ : Nat),
        ctx.find? n = some (.indInfo cvC capsC) ∧
        nestContainer ctx n = some (nPc, ctors) ∧
        nestCtorsResolved ctx.find? n = true ∧
        n ≠ quotName ∧
        usE.length = cvC.levelParams.length ∧
        (cvC.type.stripPis (args_nest.take nPc).length).isSome = true ∧
        (args_nest.take nPc).all (fun x => x.bvarB == 0 && x.fvarB ≤ ctx.hiAt 0) = true ∧
        instPisWith (args_nest.take nPc) (cvC.type.instantiateLevelParams cvC.levelParams usE) = some ctyE ∧
        ctyE.piBinders.1.length = nIdx ∧
        ctyE.piBinders.2 = .sort sL ∧
        ctyE.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
        (∀ φ : LevelParam → Nat, Level.eval φ sL = Level.eval φ ctx.sort) ∧
        args_nest.length = nPc + nIdx ∧
        ContKeyOk semanticEqLvl (oracleOps T) env₁ ctx fuel₀ [] [] n usE (args_nest.take nPc) nPc ctyE) :
    ∀ {n : Key .anon} {usE : List Level} {args_nest : List KExpr} {nPc : Nat},
      ctx.names.contains n = false →
      nPc ≤ args_nest.length →
      (args_nest.drop nPc).all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true →
      (Expr.mkAppN (.const n usE) args_nest).nestOcc ctx.names ctx.nP (ctx.hiAt 0) = true →
      ∃ (nIdx : Nat) (ctyE : Expr .anon) (ctors : List (ConstantVal .anon × Nat)),
        nestContainer ctx n = some (nPc, ctors) ∧
        nestCtorsResolved ctx.find? n = true ∧
        n ≠ quotName ∧
        (args_nest.take nPc).all (fun x => x.bvarB == 0 && x.fvarB ≤ ctx.hiAt 0) = true ∧
        nestInstTypeAt (m := CheckM .anon) semanticEqLvl ctx (ctx.hiAt 0) ⟨n, usE, args_nest.take nPc⟩ =
          .ok (nIdx, ctyE) ∧
        args_nest.length = nPc + nIdx ∧
        ∃ fuel₀, ContKeyOk semanticEqLvl (oracleOps T) env₁ ctx fuel₀ [] [] n usE (args_nest.take nPc) nPc ctyE := by
  intro n usE args_nest nPc hnm hle hdrop hocc
  obtain ⟨cvC, capsC, nIdx, ctyE, ctors, sL, fuel₀,
    hfind, hnc, hres, hnq, hulen, hstrip, hscope, hinst, hpiLen, hsort, hidxFree, hsem, hlenA, hck⟩ :=
    hlookup hnm hle hdrop hocc
  have hnestInst : nestInstTypeAt (m := CheckM .anon) semanticEqLvl ctx (ctx.hiAt 0)
      ⟨n, usE, args_nest.take nPc⟩ = .ok (nIdx, ctyE) := by
    unfold nestInstTypeAt
    rw [hfind]
    simp only [hulen, hstrip, ↓reduceIte, hinst, unwrapOr, bind, Except.bind, pure, Except.pure]
    cases hpb : ctyE.piBinders with
    | mk bs tail =>
      rw [hpb] at hpiLen hsort hidxFree
      dsimp only at hpiLen hsort hidxFree
      simp only [hsort, hidxFree, semanticEqLvl_ok_true hsem, hpiLen, Bool.false_eq_true, ↓reduceIte]
  exact ⟨nIdx, ctyE, ctors, hnc, hres, hnq, hscope, hnestInst, hlenA, fuel₀, hck⟩

/-! ## Section 5: Non-circular recursor slot decomposition from `build_rec_type_from` (3A) -/

private theorem instantiate1_wrapForalls (v : Expr .anon) :
    ∀ (ds : List (Expr .anon)) (body : Expr .anon) (bm : BinderMeta) (k : Nat),
      (wrapForalls body ds bm).instantiate1 v k =
        wrapForalls (body.instantiate1 v (k + ds.length))
          (ds.mapIdx fun j dom => dom.instantiate1 v (k + j)) bm
  | [], body, _, k => by simp [wrapForalls]
  | d :: ds, body, bm, k => by
    simp only [wrapForalls, Expr.instantiate1, List.length_cons, List.mapIdx_cons, Nat.add_zero]
    rw [instantiate1_wrapForalls v ds body bm (k + 1)]
    congr 1
    rw [show k + 1 + ds.length = k + (ds.length + 1) by omega]
    congr 1
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_mapIdx, Nat.add_assoc, Nat.add_comm 1 j]

/-- Opening `ds.length` binders of `wrapForalls body ds bm` at depth `d` always succeeds,
returning `fvs` of length `ds.length` whose `j`-th element is `.fvar (d + j) _`, and body
`instListAt fvs 0 body`. -/
theorem openPisAtFvars_wrapForalls :
    ∀ (ds : List (Expr .anon)) (body : Expr .anon) (bm : BinderMeta) (d : Nat),
      ∃ fvs : List (Expr .anon),
        openPisAtFvars ds.length (wrapForalls body ds bm) d = some (fvs, instListAt fvs 0 body) ∧
        fvs.length = ds.length ∧
        ∀ j (hj : j < fvs.length), ∃ ty, fvs[j]'hj = .fvar (d + j) ty
  | [], body, _, _ => ⟨[], rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | dom :: ds, body, bm, d => by
    have hinst := instantiate1_wrapForalls (.fvar d dom) ds body bm 0
    simp only [Nat.zero_add] at hinst
    obtain ⟨fvs', hop', hlen', hfv'⟩ :=
      openPisAtFvars_wrapForalls (ds.mapIdx fun j x => x.instantiate1 (.fvar d dom) j)
        (body.instantiate1 (.fvar d dom) ds.length) bm (d + 1)
    have hlenMap : (ds.mapIdx fun j x => x.instantiate1 (.fvar d dom) j).length = ds.length := by
      simp
    rw [hlenMap] at hop' hlen'
    refine ⟨.fvar d dom :: fvs', ?_, by simp [hlen'], ?_⟩
    · simp only [List.length_cons, wrapForalls, openPisAtFvars, hinst, hop']
      simp only [instListAt, Nat.zero_add, hlen']
    · intro j hj
      cases j with
      | zero => exact ⟨dom, by simp⟩
      | succ j' =>
        obtain ⟨ty, hty⟩ := hfv' j' (by simp at hj; omega)
        exact ⟨ty, by simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hty⟩
termination_by ds => ds.length

/-- `openPisAtFvars` splits additively across `n₁ + n₂` binders. -/
theorem openPisAtFvars_add :
    ∀ (n₁ n₂ d : Nat) {e e₁ e₂ : Expr .anon} {fvs₁ fvs₂ : List (Expr .anon)},
      openPisAtFvars n₁ e d = some (fvs₁, e₁) →
      openPisAtFvars n₂ e₁ (d + n₁) = some (fvs₂, e₂) →
      openPisAtFvars (n₁ + n₂) e d = some (fvs₁ ++ fvs₂, e₂)
  | 0, n₂, d, e, e₁, e₂, fvs₁, fvs₂, h1, h2 => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simpa [Nat.zero_add] using h2
  | n₁ + 1, n₂, d, .forallE dom b bm, e₁, e₂, fvs₁, fvs₂, h1, h2 => by
    simp only [openPisAtFvars] at h1
    cases hr : openPisAtFvars n₁ (b.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [hr] at h1; cases h1
    | some p =>
      rw [hr] at h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      have h2' : openPisAtFvars n₂ p.2 (d + 1 + n₁) = some (fvs₂, e₂) := by
        simpa [Nat.add_assoc, Nat.add_comm 1 n₁] using h2
      have ih := openPisAtFvars_add n₁ n₂ (d + 1) hr h2'
      rw [show n₁ + 1 + n₂ = (n₁ + n₂) + 1 by omega]
      simp only [openPisAtFvars, ih, List.cons_append]
  | _ + 1, _, _, .bvar _, _, _, _, _, h1, _ | _ + 1, _, _, .fvar _ _, _, _, _, _, h1, _
  | _ + 1, _, _, .sort _, _, _, _, _, h1, _ | _ + 1, _, _, .const _ _, _, _, _, _, h1, _
  | _ + 1, _, _, .app _ _, _, _, _, _, h1, _ | _ + 1, _, _, .lam _ _ _, _, _, _, _, h1, _
  | _ + 1, _, _, .letE _ _ _ _, _, _, _, _, h1, _ | _ + 1, _, _, .lit _, _, _, _, _, h1, _
  | _ + 1, _, _, .proj _ _ _, _, _, _, _, h1, _ => by simp [openPisAtFvars] at h1

private theorem piResult_wrapForalls :
    ∀ (ds : List (Expr .anon)) (body : Expr .anon) (bm : BinderMeta),
      (wrapForalls body ds bm).piResult = body.piResult
  | [], _, _ => rfl
  | _ :: ds, body, bm => piResult_wrapForalls ds body bm

private theorem piBinders_wrapForalls :
    ∀ (ds : List (Expr .anon)) (body : Expr .anon) (bm : BinderMeta),
      (wrapForalls body ds bm).piBinders =
        (ds.map (·, bm) ++ body.piBinders.1, body.piBinders.2)
  | [], _, _ => by simp [wrapForalls]
  | d :: ds, body, bm => by
    simp only [wrapForalls, Expr.piBinders, piBinders_wrapForalls ds body bm,
      List.map_cons, List.cons_append]

/-- **Obligation 5A (`MotiveSlotAt` from canonical `wrapForalls` motive shape)**:
every motive domain built by `build_motive_type_flat` has the shape
`wrapForalls (.forallE (Expr.mkAppN (.const I lvls) (args ++ idxArgs)) (.sort u) bm) idxDoms bm`,
which satisfies `MotiveSlotAt nPc dom ⟨I, lvls, args⟩` whenever `args.length = nPc I`. -/
theorem motiveSlotAt_of_wrapForalls_shape {nPc : Key .anon → Nat}
    {I : Key .anon} {lvls : List Level} {args idxArgs idxDoms : List (Expr .anon)}
    {u : Level} {bm : BinderMeta}
    (hlen : args.length = nPc I) :
    MotiveSlotAt nPc
      (wrapForalls (.forallE (Expr.mkAppN (.const I lvls) (args ++ idxArgs)) (.sort u) bm)
        idxDoms bm)
      ⟨I, lvls, args⟩ := by
  refine ⟨⟨u, by rw [piResult_wrapForalls]; rfl⟩,
    Expr.mkAppN (.const I lvls) (args ++ idxArgs), bm, ?_, ?_, ?_⟩
  · rw [piBinders_wrapForalls]
    simp [Expr.piBinders]
  · rw [Expr.getAppFn_mkAppN]; rfl
  · rw [Expr.getAppArgs_mkAppN]
    simp [Expr.getAppArgs, List.take_append_of_le_length (Nat.le_of_eq hlen.symm), hlen]

/-- **Obligation 5B (`MinorSlotAt` from canonical `wrapForalls` minor shape)**:
every minor domain built by `build_minor_at_depth` wraps field/IH domains around an application
whose opened conclusion has head `.fvar p tyP` (matching `classOfMotiveVar nP motPos p = some c`)
and final argument headed by `.const C us`, directly discharging `MinorSlotAt nP motPos d dom`. -/
theorem minorSlotAt_of_wrapForalls_shape {nP d p c : Nat} {motPos : List Nat}
    {fieldDoms : List (Expr .anon)} {body : Expr .anon} {bm : BinderMeta}
    {tyP : Expr .anon} {C : Key .anon} {us : List Level}
    (hnotPi : body.piBinders.1 = [])
    (hnotSort : ∀ u, body.piResult ≠ .sort u)
    (hmot : classOfMotiveVar nP motPos p = some c)
    (hopenBody : ∀ (fvs : List (Expr .anon)),
      fvs.length = fieldDoms.length →
      (∀ j (hj : j < fvs.length), ∃ ty, fvs[j]'hj = .fvar (d + j) ty) →
      (instListAt fvs 0 body).getAppFn = .fvar p tyP ∧
      ∃ la, (instListAt fvs 0 body).getAppArgs.getLast? = some la ∧ la.getAppFn = .const C us) :
    MinorSlotAt nP motPos d (wrapForalls body fieldDoms bm) := by
  refine ⟨?_, ?_⟩
  · intro u hres
    rw [piResult_wrapForalls] at hres
    exact hnotSort u hres
  · have hlenPb : (wrapForalls body fieldDoms bm).piBinders.1.length = fieldDoms.length := by
      rw [piBinders_wrapForalls, hnotPi]; simp
    obtain ⟨fvs, hop, hlenFvs, hfv⟩ := openPisAtFvars_wrapForalls fieldDoms body bm d
    obtain ⟨hfn, la, hlast, hctor⟩ := hopenBody fvs hlenFvs hfv
    rw [← hlenPb] at hop
    obtain ⟨ihs, hrm⟩ := classReadMinor_of_shape hop hfn hmot hlast hctor
    exact ⟨_, hrm⟩

/-- **Obligation 5C (`hrecConcl` directly from `RecsBuilderEq.build_rec_type_from_tmExact` shape)**:
without any dependence on `ClassGen` or `checkBlockClasses`, opening the `np + nMot + nMin + nIdx + 1`
binders of the canonical recursor type built by `KernelCheck::build_rec_type_from` yields a
conclusion headed by `.fvar (np + selfPos) _`. -/
theorem hrecConcl_of_build_rec_type_shape
    {paramDoms motiveDoms minorDoms idxDoms selfArgs : List (Expr .anon)}
    {selfKey : Key .anon} {selfLvls : List Level} {bm : BinderMeta} {selfPos : Nat}
    (hselfLt : selfPos < motiveDoms.length + minorDoms.length) :
    let np := paramDoms.length
    let nMot := motiveDoms.length
    let nMin := minorDoms.length
    let nIdx := idxDoms.length
    let preMaj := np + nMot + nMin + nIdx
    let canonTy :=
      wrapForalls
        (wrapForalls
          (wrapForalls
            (wrapForalls
              (.forallE
                (Expr.mkAppN (.const selfKey selfLvls)
                  (selfArgs ++ (List.range nIdx).map fun j => .bvar (nIdx - 1 - j)))
                (.app
                  (Expr.mkAppN (.bvar (preMaj - (np + selfPos)))
                    ((List.range nIdx).map fun j => .bvar (nIdx - j)))
                  (.bvar 0))
                bm)
              idxDoms bm)
            minorDoms bm)
          motiveDoms bm)
        paramDoms bm
    ∃ fvs concl tyP,
      openPisAtFvars (preMaj + 1) canonTy 0 = some (fvs, concl) ∧
      concl.getAppFn = .fvar (np + selfPos) tyP := by
  intro np nMot nMin nIdx preMaj canonTy
  have hwrapAppend : ∀ (body : Expr .anon) (xs ys : List (Expr .anon)),
      wrapForalls (wrapForalls body ys bm) xs bm = wrapForalls body (xs ++ ys) bm := by
    intro body xs ys
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [wrapForalls, ih]
  let majDom := Expr.mkAppN (.const selfKey selfLvls)
    (selfArgs ++ (List.range nIdx).map fun j => .bvar (nIdx - 1 - j))
  let conclRaw : Expr .anon := Expr.app
    (Expr.mkAppN (.bvar (preMaj - (np + selfPos)))
      ((List.range nIdx).map fun j => .bvar (nIdx - j)))
    (.bvar 0)
  let allDoms := paramDoms ++ motiveDoms ++ minorDoms ++ idxDoms ++ [majDom]
  have hcanonEq : canonTy = wrapForalls conclRaw allDoms bm := by
    show wrapForalls (wrapForalls (wrapForalls (wrapForalls (.forallE majDom conclRaw bm)
        idxDoms bm) minorDoms bm) motiveDoms bm) paramDoms bm =
      wrapForalls conclRaw (paramDoms ++ motiveDoms ++ minorDoms ++ idxDoms ++ [majDom]) bm
    have h1 : Expr.forallE majDom conclRaw bm = wrapForalls conclRaw [majDom] bm := rfl
    rw [h1, hwrapAppend, hwrapAppend, hwrapAppend, hwrapAppend]
  have hlenAll : allDoms.length = preMaj + 1 := by
    simp only [allDoms, preMaj, np, nMot, nMin, nIdx, List.length_append, List.length_singleton]
  obtain ⟨fvs, hop, hlenFvs, hfv⟩ := openPisAtFvars_wrapForalls allDoms conclRaw bm 0
  have hclosedFvs : ∀ v ∈ fvs, v.looseBVarsBounded 0 = true := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    obtain ⟨ty, hty⟩ := hfv j hj
    rw [hty]; rfl
  have hposLt : np + selfPos < fvs.length := by rw [hlenFvs, hlenAll]; omega
  obtain ⟨tyP, htyP⟩ := hfv (np + selfPos) hposLt
  rw [Nat.zero_add] at htyP
  have hidxEq : fvs.length + 0 - 1 - (np + selfPos) = preMaj - (np + selfPos) := by
    rw [hlenFvs, hlenAll]; omega
  have hbvarInst : instListAt fvs 0 (.bvar (preMaj - (np + selfPos))) = .fvar (np + selfPos) tyP := by
    rw [← hidxEq, instListAt_bvar_closed fvs hclosedFvs 0 (np + selfPos) hposLt, htyP]
  have hgetFn : (instListAt fvs 0 conclRaw).getAppFn = .fvar (np + selfPos) tyP := by
    simp only [conclRaw, instListAt_app, Expr.getAppFn]
    have hmk : ∀ (f : Expr .anon) (as : List (Expr .anon)),
        instListAt fvs 0 (Expr.mkAppN f as) =
          Expr.mkAppN (instListAt fvs 0 f) (as.map (instListAt fvs 0)) := by
      intro f as
      induction as generalizing f with
      | nil => rfl
      | cons a as ih => simp only [Expr.mkAppN, List.map_cons, ih (.app f a), instListAt_app]
    rw [hmk, Expr.getAppFn_mkAppN, hbvarInst]; rfl
  rw [hcanonEq, ← hlenAll]
  exact ⟨fvs, instListAt fvs 0 conclRaw, tyP, hop, hgetFn⟩

/-- **Obligation 5D (End-to-end non-circular recursor slot transfer via `kexpr_struct_eq` + `resetMeta`)**:
given a canonical recursor type `canonTy` matching a stored recursor `dTy` via `kexpr_struct_eq = 1`
(or an annotated recursor `aTy` with `canonTy.resetMeta = aTy.resetMeta`), transfers
`openPisAtFvars`, `MotiveSlotAt`, `MinorSlotAt`, and `hrecConcl` directly to `aTy` with zero
circular dependence on `checkBlockClasses`. -/
theorem recSlots_of_canonical_struct_eq
    {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {canonTyV dTyV : SV} {h mEq : Heap F} {csEq : List (Call F)}
    {canonTy dTy aTy : KExpr}
    {nP nMot nMin nIdx selfPos : Nat} {nPc : Key .anon → Nat} {motPos : List Nat}
    {fvsC : List KExpr} {conclC tyPC : KExpr}
    (hCan : Decl.TmExact κ 0 Γ h 0 canonTy canonTyV)
    (hD : Decl.TmExact κ 0 Γ h 0 dTy dTyV)
    (evEq : ObsFn Obs.W "KernelCheck::kexpr_struct_eq" [canonTyV, dTyV] h (.field 1) mEq csEq)
    (hAnnRm : dTy.resetMeta = aTy.resetMeta)
    (hopenC : openPisAtFvars (nP + nMot + nMin + nIdx + 1) canonTy 0 = some (fvsC, conclC))
    (hfnC : conclC.getAppFn = .fvar (nP + selfPos) tyPC) :
    canonTy = dTy ∧
    (∃ fvsA conclA tyPA,
      openPisAtFvars (nP + nMot + nMin + nIdx + 1) aTy 0 = some (fvsA, conclA) ∧
      conclA.getAppFn = .fvar (nP + selfPos) tyPA) ∧
    (∀ {domC domA : KExpr} {k : ClassKey .anon},
      domC.resetMeta = domA.resetMeta →
      MotiveSlotAt nPc domC k →
      ∃ dsA, dsA.map Expr.resetMeta = k.ds.map Expr.resetMeta ∧
        MotiveSlotAt nPc domA { k with ds := dsA }) ∧
    (∀ {d : Nat} {domC domA : KExpr},
      domC.resetMeta = domA.resetMeta →
      MinorSlotAt nP motPos d domC →
      MinorSlotAt nP motPos d domA) := by
  have heq : canonTy = dTy := Decl.kexpr_struct_eq_one hCan hD evEq
  have hrm : canonTy.resetMeta = aTy.resetMeta := heq ▸ hAnnRm
  exact ⟨heq,
    hrecConcl_of_resetMeta_eq hrm hopenC hfnC,
    fun hdom hm => MotiveSlotAt.of_resetMeta_eq hdom hm,
    fun hdom hm => MinorSlotAt.of_resetMeta_eq hdom hm⟩

/-! ## Section 6: `nestCrest` & `PosFieldOk` `Infer` / sort-typing & `allLevelParamsDefined` preservation (3F/3G) -/

/-- `allLevelParamsDefined` is preserved by `Level.subst lps us` whenever `us.length = lps.length`
and every `u ∈ us` has `u.allParamsDefined lps' = true`. -/
theorem level_allParamsDefined_subst_of_len {lps lps' : List LevelParam} {us : List Level}
    (hlen : us.length = lps.length)
    (hus : ∀ u ∈ us, u.allParamsDefined lps' = true) :
    ∀ (l : Level), l.allParamsDefined lps = true →
      (Level.subst lps us l).allParamsDefined lps' = true
  | .zero, _ => rfl
  | .succ l, h => level_allParamsDefined_subst_of_len hlen hus l h
  | .max a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    simp only [Level.subst, Level.allParamsDefined, Bool.and_eq_true]
    exact ⟨level_allParamsDefined_subst_of_len hlen hus a h.1,
      level_allParamsDefined_subst_of_len hlen hus b h.2⟩
  | .imax a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    simp only [Level.subst, Level.allParamsDefined, Bool.and_eq_true]
    exact ⟨level_allParamsDefined_subst_of_len hlen hus a h.1,
      level_allParamsDefined_subst_of_len hlen hus b h.2⟩
  | .param p, h => by
    simp only [Level.allParamsDefined] at h
    have hpMem : p ∈ lps := List.contains_iff_mem.mp h
    have hgo : ∀ (ks : List LevelParam) (vs : List Level),
        vs.length = ks.length →
        (∀ v ∈ vs, v.allParamsDefined lps' = true) →
        p ∈ ks →
        (Level.subst.go ks vs p).allParamsDefined lps' = true := by
      intro ks
      induction ks with
      | nil => intro _ _ _ hp; cases hp
      | cons k ks ih =>
        intro vs hvlen hvs hp
        cases vs with
        | nil => simp at hvlen
        | cons v vs =>
          simp only [Level.subst.go]
          by_cases hkp : k = p
          · rw [ite_eq_left hkp]
            exact hvs v List.mem_cons_self
          · rw [ite_eq_right hkp]
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact absurd rfl hkp
            · exact ih vs (by simpa using hvlen) (fun w hw => hvs w (List.mem_cons_of_mem _ hw)) hp'
    exact hgo lps us hlen hus hpMem

/-- `allLevelParamsDefined` is preserved by `Expr.instantiateLevelParams`. -/
theorem allLevelParamsDefined_instantiateLevelParams {lps lps' : List LevelParam} {us : List Level}
    (hlen : us.length = lps.length)
    (hus : ∀ u ∈ us, u.allParamsDefined lps' = true) :
    ∀ (e : Expr .anon), e.allLevelParamsDefined lps = true →
      (e.instantiateLevelParams lps us).allLevelParamsDefined lps' = true
  | .bvar _, _ | .lit _, _ => rfl
  | .fvar _ ty, h => allLevelParamsDefined_instantiateLevelParams hlen hus ty h
  | .sort u, h => level_allParamsDefined_subst_of_len hlen hus u h
  | .const _ ls, h => by
    simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h
    simp only [Expr.instantiateLevelParams, Expr.allLevelParamsDefined, List.all_eq_true]
    intro u hu
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hu
    exact level_allParamsDefined_subst_of_len hlen hus l (h l hl)
  | .app f a, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiateLevelParams, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨allLevelParamsDefined_instantiateLevelParams hlen hus f h.1,
      allLevelParamsDefined_instantiateLevelParams hlen hus a h.2⟩
  | .lam t b bm, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiateLevelParams, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨allLevelParamsDefined_instantiateLevelParams hlen hus t h.1.1,
      allLevelParamsDefined_instantiateLevelParams hlen hus b h.1.2⟩,
      Level.substPW_paramsDefined hlen hus h.2⟩
  | .forallE t b bm, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiateLevelParams, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨allLevelParamsDefined_instantiateLevelParams hlen hus t h.1.1,
      allLevelParamsDefined_instantiateLevelParams hlen hus b h.1.2⟩,
      Level.substPW_paramsDefined hlen hus h.2⟩
  | .letE t v b _, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiateLevelParams, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨allLevelParamsDefined_instantiateLevelParams hlen hus t h.1.1,
      allLevelParamsDefined_instantiateLevelParams hlen hus v h.1.2⟩,
      allLevelParamsDefined_instantiateLevelParams hlen hus b h.2⟩
  | .proj _ _ s, h => allLevelParamsDefined_instantiateLevelParams hlen hus s h

theorem allLevelParamsDefined_instantiate1 {lps : List LevelParam} {v : Expr .anon}
    (hv : v.allLevelParamsDefined lps = true) :
    ∀ (e : Expr .anon) (k : Nat),
      e.allLevelParamsDefined lps = true → (e.instantiate1 v k).allLevelParamsDefined lps = true
  | .bvar _, _, _ => by
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> rfl
  | .fvar _ _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, k, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨allLevelParamsDefined_instantiate1 hv f k h.1,
      allLevelParamsDefined_instantiate1 hv a k h.2⟩
  | .lam t b _, k, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨allLevelParamsDefined_instantiate1 hv t k h.1.1,
      allLevelParamsDefined_instantiate1 hv b (k + 1) h.1.2⟩, h.2⟩
  | .forallE t b _, k, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨allLevelParamsDefined_instantiate1 hv t k h.1.1,
      allLevelParamsDefined_instantiate1 hv b (k + 1) h.1.2⟩, h.2⟩
  | .letE t u b _, k, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨allLevelParamsDefined_instantiate1 hv t k h.1.1,
      allLevelParamsDefined_instantiate1 hv u k h.1.2⟩,
      allLevelParamsDefined_instantiate1 hv b (k + 1) h.2⟩
  | .proj _ _ s, k, h => allLevelParamsDefined_instantiate1 hv s k h

theorem allLevelParamsDefined_abstract1 {lps : List LevelParam} (id : Nat) :
    ∀ (e : Expr .anon) (k : Nat),
      e.allLevelParamsDefined lps = true → (e.abstract1 id k).allLevelParamsDefined lps = true
  | .bvar _, _, _ => rfl
  | .fvar _ _, _, h => by simp only [Expr.abstract1]; split <;> [rfl; exact h]
  | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, k, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨allLevelParamsDefined_abstract1 id f k h.1, allLevelParamsDefined_abstract1 id a k h.2⟩
  | .lam t b _, k, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨allLevelParamsDefined_abstract1 id t k h.1.1, allLevelParamsDefined_abstract1 id b (k + 1) h.1.2⟩, h.2⟩
  | .forallE t b _, k, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨allLevelParamsDefined_abstract1 id t k h.1.1, allLevelParamsDefined_abstract1 id b (k + 1) h.1.2⟩, h.2⟩
  | .letE t u b _, k, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨allLevelParamsDefined_abstract1 id t k h.1.1, allLevelParamsDefined_abstract1 id u k h.1.2⟩,
      allLevelParamsDefined_abstract1 id b (k + 1) h.2⟩
  | .proj _ _ s, k, h => allLevelParamsDefined_abstract1 id s k h

theorem allLevelParamsDefined_instPisWith {lps : List LevelParam} :
    ∀ {vs : List (Expr .anon)} {e out : Expr .anon},
      (∀ v ∈ vs, v.allLevelParamsDefined lps = true) →
      e.allLevelParamsDefined lps = true →
      instPisWith vs e = some out →
      out.allLevelParamsDefined lps = true
  | [], _, _, _, he, h => by simp only [instPisWith, Option.some.injEq] at h; rw [← h]; exact he
  | v :: vs, .forallE _ b _, out, hvs, he, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at he
    simp only [instPisWith] at h
    exact allLevelParamsDefined_instPisWith (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
      (allLevelParamsDefined_instantiate1 (hvs v List.mem_cons_self) b 0 he.1.2) h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h | _ :: _, .sort _, _, _, _, h
  | _ :: _, .const _ _, _, _, _, h | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h | _ :: _, .proj _ _ _, _, _, _, h => by
    simp [instPisWith] at h

theorem allLevelParamsDefined_replaceApps {lps : List LevelParam}
    {f : Key .anon → List Level → Option (Expr .anon)} {b n : Nat}
    (hf : ∀ c us h, f c us = some h → h.allLevelParamsDefined lps = true) :
    ∀ (e : Expr .anon),
      e.allLevelParamsDefined lps = true → (e.replaceApps f b n).allLevelParamsDefined lps = true := by
  intro e
  induction e with
  | bvar _ | fvar _ _ | sort _ | lit _ => intro h; exact h
  | const c us =>
    intro h
    rw [Expr.replaceApps_const]
    cases hh : (Expr.const c us).appHole? f b n with
    | none => exact h
    | some v => obtain ⟨c', us', hfc⟩ := Expr.appHole?_some hh; exact hf c' us' v hfc
  | app f₁ a₁ ihf iha =>
    intro h
    rw [Expr.replaceApps_app]
    cases hh : (Expr.app f₁ a₁).appHole? f b n with
    | none =>
      simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
      exact ⟨ihf h.1, iha h.2⟩
    | some v => obtain ⟨c', us', hfc⟩ := Expr.appHole?_some hh; exact hf c' us' v hfc
  | lam t₁ b₁ _ iht ihb =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.replaceApps, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨iht h.1.1, ihb h.1.2⟩, h.2⟩
  | forallE t₁ b₁ _ iht ihb =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.replaceApps, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨iht h.1.1, ihb h.1.2⟩, h.2⟩
  | letE t₁ v₁ b₁ _ iht ihv ihb =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.replaceApps, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj _ _ s ihs => intro h; exact ihs h

/-- **Obligation 6A (`allLevelParamsDefined` across `nestCrest`, `FieldsPosOk`, and `closeTelescope`)**:
if `e`, `params`, and `holes` have all level parameters defined in `lps`, then `nestCrest`
preserves `allLevelParamsDefined lps = true`. -/
theorem allLevelParamsDefined_nestCrest {lps : List LevelParam} {names : List (Key .anon)}
    {us : List Level} {params holes : List (Expr .anon)} {e crest : Expr .anon}
    (he : e.allLevelParamsDefined lps = true)
    (hparams : ∀ p ∈ params, p.allLevelParamsDefined lps = true)
    (hholes : ∀ h ∈ holes, h.allLevelParamsDefined lps = true)
    (hcrest : nestCrest names us params holes e = some crest) :
    crest.allLevelParamsDefined lps = true := by
  unfold nestCrest nestCanonCrest at hcrest
  obtain ⟨canon, hcanon, rfl⟩ := Option.map_eq_some_iff.mp hcrest
  obtain ⟨body, hinst, rfl⟩ := Option.map_eq_some_iff.mp hcanon
  have hphs : ∀ p ∈ (nestPhs (md := .anon) params.length), p.allLevelParamsDefined lps = true := by
    intro p hp
    simp only [nestPhs, List.mem_map, List.mem_range] at hp
    obtain ⟨_, _, rfl⟩ := hp
    rfl
  have hbody := allLevelParamsDefined_instPisWith hphs he hinst
  have hrepA : (body.replaceApps (nestCanonSub names us params.length) 0 params.length).allLevelParamsDefined lps = true := by
    apply allLevelParamsDefined_replaceApps _ body hbody
    intro c vs h hh
    unfold nestCanonSub at hh
    split at hh
    · cases hidx : names.findIdx? (· == c) with
      | none => rw [hidx] at hh; simp at hh
      | some idx =>
        rw [hidx] at hh
        simp only [Option.map_some, Option.some.injEq] at hh
        subst hh; rfl
    · cases hh
  have hrepFv : ∀ (x : Expr .anon),
      x.allLevelParamsDefined lps = true →
      (x.replaceFVars (nestKeyMap params holes)).allLevelParamsDefined lps = true := by
    intro x
    induction x with
    | bvar _ | sort _ | const _ _ | lit _ => intro hx; exact hx
    | fvar i ty =>
      intro hx
      simp only [Expr.replaceFVars]
      cases hkm : nestKeyMap params holes i with
      | none => exact hx
      | some v =>
        simp only [Option.getD_some]
        unfold nestKeyMap at hkm
        split at hkm
        · exact hparams v (List.mem_of_getElem? hkm)
        · exact hholes v (List.mem_of_getElem? hkm)
    | app f a ihf iha =>
      intro hx
      simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hx
      simp only [Expr.replaceFVars, Expr.allLevelParamsDefined, Bool.and_eq_true]
      exact ⟨ihf hx.1, iha hx.2⟩
    | lam t b _ iht ihb =>
      intro hx
      simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hx
      simp only [Expr.replaceFVars, Expr.allLevelParamsDefined, Bool.and_eq_true]
      exact ⟨⟨iht hx.1.1, ihb hx.1.2⟩, hx.2⟩
    | forallE t b _ iht ihb =>
      intro hx
      simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hx
      simp only [Expr.replaceFVars, Expr.allLevelParamsDefined, Bool.and_eq_true]
      exact ⟨⟨iht hx.1.1, ihb hx.1.2⟩, hx.2⟩
    | letE t u b _ iht ihu ihb =>
      intro hx
      simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hx
      simp only [Expr.replaceFVars, Expr.allLevelParamsDefined, Bool.and_eq_true]
      exact ⟨⟨iht hx.1.1, ihu hx.1.2⟩, ihb hx.2⟩
    | proj _ _ s ihs => intro hx; exact ihs hx
  exact hrepFv _ hrepA

theorem allLevelParamsDefined_closeTelescope {lps : List LevelParam} :
    ∀ (nds : List (Expr .anon × BinderMeta)) (hi : Nat) (cur : Expr .anon),
      (∀ p ∈ nds, p.1.allLevelParamsDefined lps = true ∧ p.2.pw.paramsDefined lps = true) →
      cur.allLevelParamsDefined lps = true →
      (closeTelescope nds hi cur).allLevelParamsDefined lps = true
  | [], _, _, _, hcur => hcur
  | (_, _) :: rest, hi, cur, hnds, hcur => by
    simp only [closeTelescope, Expr.allLevelParamsDefined, Bool.and_eq_true]
    have h0 := hnds _ List.mem_cons_self
    refine ⟨⟨h0.1, allLevelParamsDefined_abstract1 hi _ 0 ?_⟩, h0.2⟩
    exact allLevelParamsDefined_closeTelescope rest (hi + 1) cur
      (fun p hp => hnds p (List.mem_cons_of_mem _ hp)) hcur

theorem allLevelParamsDefined_posFieldOk {eqLvl : Level → Level → CheckM .anon Bool}
    {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {ctx : NestCtx .anon} {fuel : Nat} {prog : List (NestHole .anon)}
    {active : List (NestKey .anon)} {dep kb : Nat} {lps : List LevelParam}
    {e w : Expr .anon} {k : NestFieldKind}
    (hwhLvl : ∀ d x y, ops.whnf env d x = .ok y →
      x.allLevelParamsDefined lps = true → y.allLevelParamsDefined lps = true)
    (hpos : PosFieldOk eqLvl ops env ctx fuel prog active dep kb e k w) :
    e.allLevelParamsDefined lps = true → w.allLevelParamsDefined lps = true := by
  induction fuel generalizing prog active dep kb e w k with
  | zero => cases hpos
  | succ f ih =>
    cases hpos with
    | const hwh _ =>
      intro he
      split
      · exact hwhLvl _ _ _ hwh he
      · exact he
    | pi hwh _ _ hsub =>
      rename_i a' b' nb' _ _ _
      intro he
      have hpi := hwhLvl _ _ _ hwh he
      simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hpi ⊢
      have hbLvl := ih hsub
        (allLevelParamsDefined_instantiate1 (v := .fvar dep a') hpi.1.1 b' 0 hpi.1.2)
      exact ⟨⟨hpi.1.1, allLevelParamsDefined_abstract1 dep nb' 0 hbLvl⟩, hpi.2⟩
    | holeApp hwh _ _ _ _ _ _ => exact hwhLvl _ _ _ hwh
    | contApp hwh _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hwhLvl _ _ _ hwh

theorem allLevelParamsDefined_fieldsPosOk {eqLvl : Level → Level → CheckM .anon Bool}
    {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {ctx : NestCtx .anon} {fuel : Nat} {prog : List (NestHole .anon)}
    {active : List (NestKey .anon)} {base : Nat} {lps : List LevelParam}
    (hwhLvl : ∀ d x y, ops.whnf env d x = .ok y →
      x.allLevelParamsDefined lps = true → y.allLevelParamsDefined lps = true) :
    ∀ {nF j : Nat} {e cur : Expr .anon} {ks : List NestFieldKind}
      {nds : List (Expr .anon × BinderMeta)},
      FieldsPosOk eqLvl ops env ctx fuel prog active base nF j e ks nds cur →
      e.allLevelParamsDefined lps = true →
      (∀ p ∈ nds, p.1.allLevelParamsDefined lps = true ∧ p.2.pw.paramsDefined lps = true) ∧
      cur.allLevelParamsDefined lps = true
  | 0, _, _, _, _, _, .nil, he => ⟨(fun _ hp => nomatch hp), he⟩
  | _ + 1, j, .forallE a b bm, _, _ :: _, (_, bm') :: _, hfp, he => by
    cases hfp with
    | cons hpos hrest =>
      simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at he
      have hw := allLevelParamsDefined_posFieldOk hwhLvl hpos he.1.1
      have hb : (b.instantiate1 (.fvar (base + j) a)).allLevelParamsDefined lps = true :=
        allLevelParamsDefined_instantiate1 (v := .fvar (base + j) a) he.1.1 b 0 he.1.2
      obtain ⟨hnds, hcur⟩ := allLevelParamsDefined_fieldsPosOk hwhLvl hrest hb
      exact ⟨fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨hw, he.2⟩
        · exact hnds p hp', hcur⟩

/-- **Obligation 6B (`openPisAtFvars` on `closeTelescope` via `stripPis`)**:
for any `nds, base, cur`, `openPisAtFvars nds.length (closeTelescope nds base cur) base`
unconditionally returns `some (fvs, res)` with `fvs.length = nds.length` and
`∀ j < nds.length, ∃ ty, fvs[j]? = some (.fvar (base + j) ty)`! -/
theorem openPisAtFvars_of_stripPis_exists :
    ∀ (n d : Nat) {e body : Expr .anon} {bs : List (Expr .anon × BinderMeta)},
      e.stripPis n = some (bs, body) →
      ∃ fvs res,
        openPisAtFvars n e d = some (fvs, res) ∧
        fvs.length = n ∧
        ∀ j < n, ∃ ty, fvs[j]? = some (.fvar (d + j) ty)
  | 0, _, e, _, _, _ => ⟨[], e, rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1, d, .forallE dom b bm, body, bs, hstrip => by
    simp only [Expr.stripPis] at hstrip
    obtain ⟨⟨bs0, body0⟩, hstrip0, _⟩ := Option.map_eq_some_iff.mp hstrip
    obtain ⟨bs', hstrip'⟩ := instantiate1_stripPis_body (v := .fvar d dom) (k := 0) hstrip0
    obtain ⟨fvs', res', hop', hlen', hfv'⟩ := openPisAtFvars_of_stripPis_exists n (d + 1) hstrip'
    refine ⟨.fvar d dom :: fvs', res', by simp [openPisAtFvars, hop'], by simp [hlen'], ?_⟩
    intro j hj
    cases j with
    | zero => exact ⟨dom, by simp⟩
    | succ j' =>
      obtain ⟨ty, hty⟩ := hfv' j' (by omega)
      exact ⟨ty, by simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hty⟩
  | _ + 1, _, .bvar _, _, _, h | _ + 1, _, .fvar _ _, _, _, h | _ + 1, _, .sort _, _, _, h
  | _ + 1, _, .const _ _, _, _, h | _ + 1, _, .app _ _, _, _, h | _ + 1, _, .lam _ _ _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, h | _ + 1, _, .lit _, _, _, h | _ + 1, _, .proj _ _ _, _, _, h => by
    simp [Expr.stripPis] at h

theorem stripPis_closeTelescope :
    ∀ (nds : List (Expr .anon × BinderMeta)) (base : Nat) (cur : Expr .anon),
      ∃ bs res, (closeTelescope nds base cur).stripPis nds.length = some (bs, res)
  | [], _, cur => ⟨[], cur, rfl⟩
  | (dom, bm) :: rest, base, cur => by
    obtain ⟨bs0, res0, h0⟩ := stripPis_closeTelescope rest (base + 1) cur
    obtain ⟨bs', h'⟩ := stripPis_abstract1 rest.length (closeTelescope rest (base + 1) cur)
      base 0 bs0 res0 h0
    exact ⟨(dom, bm) :: bs', res0.abstract1 base (0 + rest.length),
      by simp [closeTelescope, Expr.stripPis, h']⟩

/-- **Obligation 6C (`oracleOps T` `inferType`/`ensureSort` discharge on `crest` and `CtorsPosOk` outputs)**:
for any `OracleTables` with `T.inf = none` and `T.srt = none` (such as `mkPosOraclePinned`),
given an inferred type `Infer env .full d e ty` reducing to `.sort u` together with sort
uniqueness across `Infer env .full d e`, immediately discharges
`(oracleOps T).inferType env d e = .ok ty' ∧ (oracleOps T).ensureSort env d ty' = .ok u'`
with `∀ φ, Level.eval φ u' = Level.eval φ u`. -/
theorem oracleOps_infer_ensureSort_of_none
    {T : OracleTables} {env : Env .anon} {d : Nat} {e ty : Expr .anon} {u : Level}
    (hTinf : ∀ env' d' e', T.inf env' d' e' = none)
    (hTsrt : ∀ env' d' e', T.srt env' d' e' = none)
    (hinf : Infer env .full d e ty)
    (hsortAny : ∀ ty', Infer env .full d e ty' →
      ∃ u', Red env d ty' (.sort u') ∧ ∀ φ : LevelParam → Nat, Level.eval φ u' = Level.eval φ u)
    (hsortUniq : ∀ ty' u₁ u₂, Red env d ty' (.sort u₁) → Red env d ty' (.sort u₂) →
      ∀ φ : LevelParam → Nat, Level.eval φ u₁ = Level.eval φ u₂) :
    ∃ ty' u',
      (oracleOps T).inferType env d e = .ok ty' ∧
      (oracleOps T).ensureSort env d ty' = .ok u' ∧
      (∀ φ : LevelParam → Nat, Level.eval φ u' = Level.eval φ u) := by
  obtain ⟨ty', hty'⟩ := oracleOps_inferType_exists (T := T) (env := env) (d := d) (e := e) ⟨ty, hinf⟩
  have hinf' : Infer env .full d e ty' := by
    unfold oracleOps at hty'
    simp only [hTinf] at hty'
    split at hty'
    · rename_i hex
      injection hty' with hEq
      subst hEq
      exact Classical.choose_spec hex
    · cases hty'
  obtain ⟨u₀, hred₀, hev₀⟩ := hsortAny ty' hinf'
  obtain ⟨u', hu'⟩ := oracleOps_ensureSort_exists (T := T) (env := env) (d := d) (t := ty') ⟨u₀, hred₀⟩
  have hred' : Red env d ty' (.sort u') := by
    unfold oracleOps at hu'
    simp only [hTsrt] at hu'
    split at hu'
    · rename_i hex
      injection hu' with hEq
      subst hEq
      exact Classical.choose_spec hex
    · cases hu'
  exact ⟨ty', u', hty', hu', fun φ => (hsortUniq ty' u' u₀ hred' hred₀ φ).trans (hev₀ φ)⟩

private theorem ctorsPosOk_at {eqLvl : Level → Level → CheckM .anon Bool}
    {ops : CheckerOps .anon (CheckM .anon)} {env₁ : Env .anon} {ctx : NestCtx .anon}
    {rootFuel : Expr .anon → Nat} {prog : List (NestHole .anon)} {active : List (NestKey .anon)}
    {hi : Nat} {us : List Level} {ds : List (Expr .anon)} {names : List (Key .anon)}
    {holes : List (Expr .anon)} :
    ∀ {cs' : List (ConstantVal .anon × Nat)} {os' : List (List NestFieldKind × Expr .anon)},
      CtorsPosOk eqLvl ops env₁ ctx rootFuel prog active hi us ds names holes cs' os' →
      ∀ {idx : Nat} {ct' : ConstantVal .anon × Nat} {o' : List NestFieldKind × Expr .anon},
        cs'[idx]? = some ct' → os'[idx]? = some o' →
        ∃ crest nds cur,
          nestCrest names us ds holes (ct'.1.type.instantiateLevelParams ct'.1.levelParams us) = some crest ∧
          FieldsPosOk eqLvl ops env₁ ctx (rootFuel crest) prog active hi ct'.2 0 crest o'.1 nds cur ∧
          o'.2 = closeTelescope nds hi cur
  | [], _, _, _, _, _, h1, _ => by cases h1
  | _ :: _, [], h, _, _, _, _, h2 => by cases h2
  | _ :: _, _ :: _, h, idx, _, _, h1, h2 => by
    cases h with
    | cons _ hcr _ _ hfp _ _ _ hrest =>
      cases idx with
      | zero =>
        injection h1 with h1; injection h2 with h2
        subst h1 h2
        exact ⟨_, _, _, hcr, hfp, rfl⟩
      | succ idx' => exact ctorsPosOk_at hrest h1 h2

/-- **Obligation 6D (`CtorsPosOk` full `checkAbsCtorSorts` discharge, `OrdinaryStageHooks.lean:6820-6841`)**:
combines `allLevelParamsDefined_nestCrest`, `allLevelParamsDefined_fieldsPosOk`,
`allLevelParamsDefined_closeTelescope`, `stripPis_closeTelescope`, `openPisAtFvars_of_stripPis`,
and per-field sort witnesses to discharge the entire `hsorts` obligation of Stage 3 for every
member constructor output `o` produced by `CtorsPosOk`. -/
theorem ctorsPosOk_checkAbsCtorSorts_discharge
    {T : OracleTables} {env₁ : Env .anon} {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {rootFuel : Expr .anon → Nat}
    {outss : List (List (List NestFieldKind × Expr .anon))}
    (hwhLvl : ∀ d x y, (oracleOps T).whnf env₁ d x = .ok y →
      x.allLevelParamsDefined ctx.lps = true → y.allLevelParamsDefined ctx.lps = true)
    (hparamsLvl : ∀ p ∈ ctx.params, p.allLevelParamsDefined ctx.lps = true)
    (hholesLvl : ∀ h ∈ holes, h.allLevelParamsDefined ctx.lps = true)
    (hctorsLvl : ∀ cs ∈ ctorsAs, ∀ ct ∈ cs,
      ct.1.levelParams.length = ctx.lps.length ∧
      ct.1.type.allLevelParamsDefined ct.1.levelParams = true)
    (hctorsPos : ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat))
        (os : List (List NestFieldKind × Expr .anon)),
      ctorsAs[m]? = some cs → outss[m]? = some os →
      CtorsPosOk semanticEqLvl (oracleOps T) env₁ ctx rootFuel [] [] (ctx.hiAt 0)
        (ctx.lps.map .param) ctx.params ctx.names holes cs os)
    (hfieldSorts : ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat))
        (os : List (List NestFieldKind × Expr .anon)) (i : Nat) (ct : ConstantVal .anon × Nat)
        (o : List NestFieldKind × Expr .anon) (xq : List (Expr .anon) × Expr .anon),
      ctorsAs[m]? = some cs → outss[m]? = some os →
      cs[i]? = some ct → os[i]? = some o →
      openPisAtFvars ct.2 o.2 (ctx.hiAt 0) = some xq →
      ∀ j < ct.2, ∀ fv, xq.1[j]? = some fv →
        ∃ ty u,
          (oracleOps T).inferType env₁ (ctx.hiAt 0 + j) fv.fvarTypeD = .ok ty ∧
          (oracleOps T).ensureSort env₁ (ctx.hiAt 0 + j) ty = .ok u ∧
          ((Level.isEquiv ctx.sort .zero == some true) = false →
            ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort)) :
    ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)),
      ctorsAs[m]? = some cs →
      ∀ (os : List (List NestFieldKind × Expr .anon)),
        outss[m]? = some os →
        ∀ (i : Nat) (ct : ConstantVal .anon × Nat), cs[i]? = some ct →
        ∀ (o : List NestFieldKind × Expr .anon), os[i]? = some o →
          o.2.allLevelParamsDefined ctx.lps = true ∧
          ∃ xq : List (Expr .anon) × Expr .anon,
            openPisAtFvars ct.2 o.2 (ctx.hiAt 0) = some xq ∧
            ∀ j < ct.2, ∃ fv ty u,
              xq.1[j]? = some fv ∧
              (oracleOps T).inferType env₁ (ctx.hiAt 0 + j) fv.fvarTypeD = .ok ty ∧
              (oracleOps T).ensureSort env₁ (ctx.hiAt 0 + j) ty = .ok u ∧
              ((Level.isEquiv ctx.sort .zero == some true) = false →
                ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort) := by
  intro m cs hcs os hos i ct hct o ho
  have hcp := hctorsPos m cs os hcs hos
  obtain ⟨crest, nds, cur, hcr, hfp, hoEq⟩ := ctorsPosOk_at hcp hct ho
  obtain ⟨hlenLp, htyLvl⟩ := hctorsLvl cs (List.mem_of_getElem? hcs) ct (List.mem_of_getElem? hct)
  have husLvl : ∀ u ∈ ctx.lps.map Level.param, u.allParamsDefined ctx.lps = true := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    simp [Level.allParamsDefined, hp]
  have hinstLvl : (ct.1.type.instantiateLevelParams ct.1.levelParams
      (ctx.lps.map .param)).allLevelParamsDefined ctx.lps = true :=
    allLevelParamsDefined_instantiateLevelParams (by simp [hlenLp]) husLvl ct.1.type htyLvl
  have hcrestLvl : crest.allLevelParamsDefined ctx.lps = true :=
    allLevelParamsDefined_nestCrest hinstLvl hparamsLvl hholesLvl hcr
  obtain ⟨hndsLvl, hcurLvl⟩ := allLevelParamsDefined_fieldsPosOk hwhLvl hfp hcrestLvl
  have hoLvl : o.2.allLevelParamsDefined ctx.lps = true := by
    rw [hoEq]
    exact allLevelParamsDefined_closeTelescope nds (ctx.hiAt 0) cur hndsLvl hcurLvl
  have hndsLen : nds.length = ct.2 := hfp.openPis_and_lengths.2.1
  obtain ⟨bs, res, hstrip⟩ := stripPis_closeTelescope nds (ctx.hiAt 0) cur
  rw [hndsLen, ← hoEq] at hstrip
  obtain ⟨fvs, res', hop, hlenFvs, _⟩ := openPisAtFvars_of_stripPis_exists ct.2 (ctx.hiAt 0) hstrip
  refine ⟨hoLvl, (fvs, res'), hop, ?_⟩
  intro j hj
  have hjFvs : j < fvs.length := by omega
  have hfvAt : (fvs, res').1[j]? = some (fvs[j]'hjFvs) := List.getElem?_eq_getElem hjFvs
  obtain ⟨ty, u, hinf, hsrt, hle⟩ := hfieldSorts m cs os i ct o (fvs, res') hcs hos hct ho hop j hj _ hfvAt
  exact ⟨fvs[j]'hjFvs, ty, u, hfvAt, hinf, hsrt, hle⟩

/-- Environment-level well-scopedness of stored level parameters: every definition value,
theorem value, and recursor rule RHS in `env` has all level parameters defined in its
declared `cv.levelParams`. -/
structure StoreLevelsDefined (env : Env .anon) : Prop where
  defnLvl : ∀ n cv val hint, env.find? n = some (.defnInfo cv val hint) →
    val.allLevelParamsDefined cv.levelParams = true
  thmLvl : ∀ n cv val, env.find? n = some (.thmInfo cv val) →
    val.allLevelParamsDefined cv.levelParams = true
  recRhsLvl : ∀ c cv mI rP rules, env.find? c = some (.recInfo cv mI rP rules) →
    ∀ rl ∈ rules, rl.rhs.allLevelParamsDefined cv.levelParams = true

private theorem allLevelParamsDefined_mkAppN {lps : List LevelParam} :
    ∀ (f : Expr .anon) (args : List (Expr .anon)),
      (Expr.mkAppN f args).allLevelParamsDefined lps =
        (f.allLevelParamsDefined lps && args.all (·.allLevelParamsDefined lps))
  | _, [] => by simp [Expr.mkAppN]
  | f, a :: as => by
    simp only [Expr.mkAppN, List.all_cons]
    rw [allLevelParamsDefined_mkAppN (.app f a) as]
    simp [Expr.allLevelParamsDefined, Bool.and_assoc]

private theorem allLevelParamsDefined_getAppArgs {lps : List LevelParam} :
    ∀ {e : Expr .anon}, e.allLevelParamsDefined lps = true →
      e.getAppArgs.all (·.allLevelParamsDefined lps) = true
  | .app f a, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.getAppArgs, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true]
    exact ⟨allLevelParamsDefined_getAppArgs h.1, h.2⟩
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lam _ _ _, _
  | .forallE _ _ _, _ | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ => rfl

private theorem allLevelParamsDefined_getAppFn {lps : List LevelParam} :
    ∀ {e : Expr .anon}, e.allLevelParamsDefined lps = true →
      e.getAppFn.allLevelParamsDefined lps = true := by
  intro e
  induction e with
  | app f _ ihf _ =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    exact ihf h.1
  | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _
  | proj _ _ _ => intro h; exact h

private theorem allLevelParamsDefined_getD {lps : List LevelParam} :
    ∀ (i : Nat) {xs : List (Expr .anon)},
      xs.all (·.allLevelParamsDefined lps) = true →
      (xs.getD i (.bvar 0)).allLevelParamsDefined lps = true
  | _, [], _ => rfl
  | 0, x :: _, h => by simp only [List.all_cons, Bool.and_eq_true] at h; exact h.1
  | i + 1, _ :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact allLevelParamsDefined_getD i h.2

/-- **Obligation 6E (`allLevelParamsDefined` preservation across `PosHeadRed`)**:
under `StoreLevelsDefined env`, every 20-rule `PosHeadRed env d e w` preserves
`allLevelParamsDefined lps = true` (discharging `hwhLvl` in `ctorsPosOk_checkAbsCtorSorts_discharge`). -/
theorem PosHeadRed.pres_allLevelParamsDefined {env : Env .anon} {lps : List LevelParam}
    (hsld : StoreLevelsDefined env) {d : Nat} {e w : KExpr}
    (hred : PosHeadRed env d e w) :
    e.allLevelParamsDefined lps = true → w.allLevelParamsDefined lps = true := by
  induction hred with
  | refl => exact id
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)
  | appFn _ ih =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨ih h.1, h.2⟩
  | projArg _ ih => exact ih
  | appArg _ ih =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩
  | betaGate _ | beta _ _ =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    exact allLevelParamsDefined_instantiate1 h.2 _ 0 h.1.1.2
  | @delta e e' hunf =>
    intro h
    unfold unfoldDefinition at hunf
    cases hfn : e.getAppFn with
    | const n us =>
      rw [hfn] at hunf
      dsimp only at hunf
      cases hf : env.find? n with
      | none => rw [hf] at hunf; cases hunf
      | some ci =>
        rw [hf] at hunf
        cases ci with
        | defnInfo cv val hint =>
          dsimp only at hunf
          split at hunf
          · rename_i hlenUs
            injection hunf with he'
            subst he'
            have hfnLvl := allLevelParamsDefined_getAppFn h
            rw [hfn] at hfnLvl
            simp only [Expr.allLevelParamsDefined, List.all_eq_true] at hfnLvl
            have hvalLvl := allLevelParamsDefined_instantiateLevelParams
              (by simpa using hlenUs) hfnLvl val (hsld.defnLvl n cv val hint hf)
            rw [allLevelParamsDefined_mkAppN, hvalLvl, allLevelParamsDefined_getAppArgs h]
            rfl
          · cases hunf
        | _ => cases hunf
    | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rw [hfn] at hunf; cases hunf
  | @deltaThm n us cv val _ _ _ hf hlenUs _ _ _ _ _ _ _ =>
    intro h
    simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h
    exact allLevelParamsDefined_instantiateLevelParams hlenUs h val (hsld.thmLvl n cv val hf)
  | natLit _ =>
    intro _; cases ‹Nat› <;> rfl
  | natZeroLit _ | strLitFold _ | natSucc _ _ _ | natPred _ _ _ => intro _; rfl
  | strLit _ =>
    intro _
    suffices ∀ (cs : List Char),
        (cs.foldr
          (init := Expr.app (.const listNilName [.zero]) (.const charName []))
          fun c e =>
            Expr.app (.app (.app (.const listConsName [.zero]) (.const charName []))
              (.app (.const charOfNatName []) (.lit (.natVal c.toNat)))) e).allLevelParamsDefined lps = true by
      simpa [strLitToConstructor, Expr.allLevelParamsDefined] using this _
    intro cs
    induction cs with
    | nil => rfl
    | cons _ _ ih => simp [Expr.allLevelParamsDefined, Level.allParamsDefined, ih]
  | natOp _ _ _ _ _ _ hr =>
    intro _
    rcases natOpResult_cases hr with ⟨_, rfl⟩ | rfl | rfl <;> rfl
  | @natAddSucc _ _ k _ _ =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    unfold natAddLit
    split
    · simp [Expr.allLevelParamsDefined, h.1.2]
    · simp [Expr.allLevelParamsDefined, h.1.2]
  | natAddZero _ _ _ _ =>
    intro h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    exact h.1.2
  | proj _ _ _ _ _ _ _ _ =>
    intro h
    exact allLevelParamsDefined_getD _ (allLevelParamsDefined_getAppArgs h)
  | @iota e c us cv mI rP rules major _ _ _ _ _ rl _ hfn hrec _ hlenUs _ _ _ hrl _ _ _ _ _ _ _ _ ihm =>
    intro h
    have hargs := allLevelParamsDefined_getAppArgs h
    have hmajLvl := ihm (allLevelParamsDefined_getD mI hargs)
    have hfnLvl := allLevelParamsDefined_getAppFn h
    rw [hfn] at hfnLvl
    simp only [Expr.allLevelParamsDefined, List.all_eq_true] at hfnLvl
    have hrhsLvl := allLevelParamsDefined_instantiateLevelParams hlenUs hfnLvl rl.rhs
      (hsld.recRhsLvl c cv mI rP rules hrec rl (List.mem_of_find?_eq_some hrl))
    rw [allLevelParamsDefined_mkAppN, hrhsLvl, List.all_append,
      list_all_take_true _ rP hargs,
      list_all_drop_true _ rl.ctorParams (allLevelParamsDefined_getAppArgs hmajLvl)]
    rfl

/-! ## Section 7: Kernel axiom guards -/

#guard_kernel_axioms IxVM_A.Ordinary.leadingForalls_of_noLetHeap
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformOccs_nestRootCanon_occ_false
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.nestOcc_false_of_mentionsAny_false_and_hasFvar_false
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformOccs_piDomsOcc_false_of_shallow
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.piDomsOcc_false_of_nP_zero
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.piDomsOcc_false_of_domains_memberFree
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosHeadRed.pres_occDeep
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosHeadRedExt.toRed
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosHeadRedExt.pres_occDeep
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.whnfTransportMentioning_exact_ext
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleSound_mkPosOraclePinned
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.mkPosOraclePinned_whnf_eq
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.mkPosOraclePinned_whnf_of_some
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.mkPosOraclePinned_occDeep_false
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.mkPosOraclePinned_nestOcc_false
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.posFieldOk_of_posAugTrace_noLetFree
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.noLetHeap_expr_lift
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.noLetHeap_expr_lower
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.noLetHeap_expr_inst1
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.noLetHeap_whnf_value
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosRelExpr.hasLooseBVar_eq
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.exprHasFVar_instantiate1_of_not_hasLooseBVar
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.exprHasFVar_instantiate1_false
  [propext]
#guard_kernel_axioms IxVM_A.Ordinary.exprHasFVar_false_of_fvarB_le
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosHeadRed.pres_exprHasFVar_false
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosHeadRed.pres_looseBVarsBounded_zero
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosFieldOk.pres_bounds
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.fieldsPosOk_structUsedLater_false_of_posFieldsTrace
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ctorReturn_nestResHead_and_idxFree
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.annot_refl_of_letFree
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classKeyCanon_bounds
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.auxClassEntry_three_checks_spec
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.outsideSeeds_uniform_seedFuel
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.contKeyBridge_of_auxSeeds
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.openPisAtFvars_wrapForalls
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.openPisAtFvars_add
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.motiveSlotAt_of_wrapForalls_shape
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.minorSlotAt_of_wrapForalls_shape
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.hrecConcl_of_build_rec_type_shape
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.recSlots_of_canonical_struct_eq
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.level_allParamsDefined_subst_of_len
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.allLevelParamsDefined_instantiateLevelParams
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.allLevelParamsDefined_instantiate1
  [propext]
#guard_kernel_axioms IxVM_A.Ordinary.allLevelParamsDefined_abstract1
  [propext]
#guard_kernel_axioms IxVM_A.Ordinary.allLevelParamsDefined_instPisWith
  [propext]
#guard_kernel_axioms IxVM_A.Ordinary.allLevelParamsDefined_replaceApps
  [propext]
#guard_kernel_axioms IxVM_A.Ordinary.allLevelParamsDefined_nestCrest
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.allLevelParamsDefined_closeTelescope
  [propext]
#guard_kernel_axioms IxVM_A.Ordinary.allLevelParamsDefined_posFieldOk
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.allLevelParamsDefined_fieldsPosOk
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.openPisAtFvars_of_stripPis_exists
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stripPis_closeTelescope
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_infer_ensureSort_of_none
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ctorsPosOk_checkAbsCtorSorts_discharge
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosHeadRed.pres_allLevelParamsDefined
  [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
