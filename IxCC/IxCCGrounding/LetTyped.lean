import IxCC.Ground.LetTyped
import IxCC.Ground.StrictLetsL
import IxCC.Ground.StrictCheck
import IxCCGrounding.Direct.Sound
import IxCCGrounding.GradedHead
import IxCCGrounding.BigNatRoot

/-!
# Route M (`LetTyped`): Soundness for `let`-under-binder (`IxCCGrounding.LetTyped`)

Proves semantic soundness over `Ix.Kernel.Model V env` for the decidable Route M checkers in
`IxCC.Ground.LetTyped`:

1. **`den_instMany` & `fits_spineOk` & `hasTy_proj`**: types structure projections `.proj T i e0`
   directly from `M.proj_type` (`ProjTypeLaw`).
2. **`letDirect_sound`**: extends `direct_sound` (`IxCCGrounding.Direct.Sound`) to `letInfer`,
   `letSort`, and `letCheck` (including `.proj`), reusing `whnfD` and `convD`.
3. **`denotesExpr_sound` & `typedGradedExpr_sound`**: establishes unconditional `DenotesIn M φ Γ e`
   and `GradedBy (Denotes M.cval env φ) ρ e` for every `letTyped` copy accepted by
   `denotesExprB` / `typedGradedExprB`.
4. **`sitesOkL_of_headRegimeL` & `runs_of_corrL`**: extends `GradedHead` and `Runs` to `TermCorrL`
   and `evalSitesL` / `spinesPsL` / `headRegimeSBL` (using `Runs.letRel` and `Runs.letIrrDen`,
   requiring no changes to `Fundamental.allPK`).
5. **`checkPartsBigNatL` / `groundCheckBigNatL` & `allPK_of_checkArrL`**: full `AllP` over
   `Ix.Kernel.Model` with F6w + F6a (`Array`) + `PUnit` at `Prop` + `String` literals + Route M
   `letTyped`, strictly `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Slot Term CId Program Levels)

universe w

/-! ## `pushVals = pushAll` and multi-argument substitution (`den_instMany`) -/

section SubstMany

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}
variable {cval : KKey → (LevelParam → Nat) → V} {φ : LevelParam → Nat}

omit [Ix.Kernel.SetTheory V] in
theorem pushVals_eq_pushAll : ∀ (xs : List V) (ρ : BVarIdx → V), pushVals ρ xs = pushAll xs ρ
  | [], ρ => (pushAll_nil ρ).symm
  | x :: xs, ρ => by
    simp only [pushVals, pushAll_cons]
    exact pushVals_eq_pushAll xs (push x ρ)

theorem den_instMany {ρ : BVarIdx → V} :
    ∀ {as : List KExpr} {Xs : List V} (e : KExpr) (Y : V),
      DenotesList cval env φ ρ as Xs →
      (Denotes cval env φ ρ (instMany e as) Y ↔
        Denotes cval env φ (pushVals ρ Xs) e Y)
  | [], _, e, Y, .nil => Iff.rfl
  | a :: as, _, e, Y, .cons ha hDs => by
    rename_i X Xs
    simp only [instMany, pushVals]
    rw [den_instMany (e.instantiate1Lift a as.length) Y hDs]
    rw [pushVals_eq_pushAll Xs ρ, pushVals_eq_pushAll Xs (push X ρ)]
    rw [← denotesList_length hDs]
    exact den_inst1Lift ha e Xs Y

theorem fits_spineOk {ρ σ : BVarIdx → V} {T R : KExpr} {xs : List V}
    (h : Fits cval env φ ρ T xs σ R) :
    ∀ {F TT : V}, Denotes cval env φ ρ T TT → F ∈ˢ TT → SpineOk F xs := by
  induction h with
  | nil => intro _ _ _ _; trivial
  | cons hA hx hrest ih =>
    rename_i A B R' m X x xs'
    intro F TT hT hFm
    obtain ⟨Ad, Bf, hAd, hBf, -, rfl⟩ := den_pi.mp hT
    obtain rfl := Denotes_functional hA hAd
    refine ⟨⟨_, X, Bf, hFm, hx⟩, ?_⟩
    obtain ⟨Bval, hB, hApp⟩ := app_mem_den_pi hT hA hFm hx
    exact ih hB hApp

end SubstMany

/-! ## Projection-extended direct type soundness (`letDirect_sound`) -/

section LetDirect

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {M : Model V env}
  {φ : LevelParam → Nat}

theorem projSortOk_holds {x : DCtx} (hφ : AtProf φ x) {ss fs : Level}
    (h : projSortOkB x ss fs = true) :
    Level.eval φ ss = 0 → Level.eval φ fs = 0 := by
  obtain ⟨prof, hmem, hp⟩ := hφ
  have h1 := List.all_eq_true.mp h prof hmem
  simp only [Bool.or_eq_true, beq_iff_eq] at h1
  intro hss
  rcases h1 with hfalse | htrue
  · have hhold := holds_of_pwAt hp hfalse
    rw [holds_zeronessOf] at hhold
    simp [hss] at hhold
  · have hhold := holds_of_pwAt hp htrue
    rw [holds_zeronessOf, beq_iff_eq] at hhold
    exact hhold

/-- **Projection typing rule** from `M.proj_type` (`ProjTypeLaw`): if `e0` has type `S`,
`S` reduces to `T.{us} ts`, `ts` fit `T`'s type, and `env.findProj? T i = some entry`, then
`.proj T i e0` has type `instMany (entry.body.instantiateLevelParams entry.levelParams us) (ts ++ [e0])`. -/
theorem hasTy_proj (hL : LawsCore M) {Γ : List KExpr} {T : KKey} {i : Nat} {e0 S S' : KExpr}
    {us : List Level} {ts : List KExpr} {entry : ProjEntry .anon} {ci : ConstantInfo .anon}
    (he0 : HasTy M φ Γ e0 S) (hred : Reduces M φ Γ S S')
    (hS' : S' = Expr.mkAppN (.const T us) ts)
    (hent : env.findProj? T i = some entry)
    (hlus : us.length = entry.levelParams.length)
    (hlts : ts.length = entry.numParams)
    (_hssDef : entry.structSort.allParamsDefined entry.levelParams = true)
    (_hfsDef : entry.fieldSort.allParamsDefined entry.levelParams = true)
    (hsortOk : Level.eval φ (Level.subst entry.levelParams us entry.structSort) = 0 →
      Level.eval φ (Level.subst entry.levelParams us entry.fieldSort) = 0)
    (hTfind : env.find? T = some ci)
    (_hTlps : ci.toConstantVal.levelParams.length = us.length)
    (_hTdef : ci.toConstantVal.type.allLevelParamsDefined ci.toConstantVal.levelParams = true)
    (hfits : FitsAt M φ Γ (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us) ts) :
    HasTy M φ Γ (.proj T i e0)
      (instMany (entry.body.instantiateLevelParams entry.levelParams us) (ts ++ [e0])) := by
  intro ρ hρ X hX
  cases hX with
  | proj_table hent' hde0 =>
    rename_i entry' P
    rw [hent] at hent'
    cases hent'
    obtain ⟨Y, hYS, hPY⟩ := he0 ρ hρ P hde0
    have hYS' : Denotes M.cval env φ ρ (Expr.mkAppN (.const T us) ts) Y := by
      rw [← hS']; exact hred ρ hρ Y hYS
    obtain ⟨F, Ts, hF, hTs, rfl⟩ := (den_mkAppN ts).mp hYS'
    have hTsLen : Ts.length = entry.numParams := (denotesList_length hTs).trans hlts
    obtain ⟨TT0, hTT0, hTmem⟩ := mem_key M hTfind (Level.substFn φ ci.toConstantVal.levelParams us) ρ
    have hTT' : Denotes M.cval env φ ρ
        (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us) TT0 :=
      den_inst_exact M hL hTT0
    obtain ⟨σ, R, hFit⟩ := hfits ρ hρ TT0 Ts hTT' hTs
    have hFeq : F = M.cval T (Level.substFn φ ci.toConstantVal.levelParams us) := by
      cases hF with
      | const hf' _ => rw [hTfind] at hf'; cases hf'; rfl
    have hSp : SpineOk F Ts := fits_spineOk hFit hTT' (hFeq ▸ hTmem)
    have hguard : Level.eval (Level.substFn φ entry.levelParams us) entry.structSort = 0 →
        Level.eval (Level.substFn φ entry.levelParams us) entry.fieldSort = 0 := by
      intro h0
      have h0' : Level.eval φ (Level.subst entry.levelParams us entry.structSort) = 0 := by
        rw [Level.eval_subst]; exact h0
      have h1 := hsortOk h0'
      rwa [Level.eval_subst] at h1
    obtain ⟨B, hB, -, hmem⟩ := M.proj_type T i entry hent us φ ρ F Ts P hlus hF hguard hTsLen hSp hPY
    have hTsP : DenotesList M.cval env φ ρ (ts ++ [e0]) (Ts ++ [P]) :=
      denotesList_append hTs (.cons hde0 .nil)
    have hpushEq : push P (pushVals ρ Ts) = pushVals ρ (Ts ++ [P]) := by
      rw [pushVals_eq_pushAll Ts ρ, pushVals_eq_pushAll (Ts ++ [P]) ρ]
      exact (pushAll_snoc Ts P ρ).symm
    rw [hpushEq] at hB
    exact ⟨B, (den_instMany _ B hTsP).mpr hB, hmem⟩
  | proj_fst hent' _ => rw [hent] at hent'; cases hent'
  | proj_snd hent' _ => rw [hent] at hent'; cases hent'

/-- Soundness of `letInfer`, `letSort`, and `letCheck` at one fuel. -/
structure LetDirectSound (M : Model V env) (φ : LevelParam → Nat) (x : DCtx) (n : Nat) : Prop where
  infer : ∀ Γ e T, letInfer x n Γ e = some T → HasTy M φ Γ e T
  sort : ∀ Γ T u, letSort x n Γ T = some u → HasTy M φ Γ T (.sort u)
  check : ∀ Γ a A, letCheck x n Γ a A = true → ChecksAt M φ Γ a A

theorem letDirectSound_zero {x : DCtx} : LetDirectSound M φ x 0 where
  infer := by intro _ _ _ h; simp [letInfer] at h
  sort := by intro _ _ _ h; simp [letSort] at h
  check := by intro _ _ _ h; simp [letCheck] at h

/-- **Soundness of `letInfer`, `letSort`, and `letCheck`** at any fuel, reusing `direct_sound`
for `whnfD` and `convD` and using `M.proj_type` for `.proj`. -/
theorem letDirect_sound (hL : LawsCore M) (hN : NatBasis env) {x : DCtx} (hx : x.Reads env)
    (hφ : AtProf φ x) : ∀ n, LetDirectSound M φ x n
  | 0 => letDirectSound_zero
  | n + 1 =>
    have IH := letDirect_sound hL hN hx hφ n
    have DS := direct_sound hL hN hx hφ n
    have hstep : ∀ Γ T a T',
        stepWith x.pwFalse (fun T => whnfD x n true Γ T) (fun a A => letCheck x n Γ a A) false T a =
          some T' →
        ∀ F, HasTy M φ Γ F T → HasTy M φ Γ (.app F a) T' := by
      intro Γ T a T' hs F hF
      unfold stepWith at hs
      split at hs
      · rename_i A B m hpi
        have hr := headPi_reduces (fun T'' hw => DS.whnf true Γ T T'' hw) hpi
        have hF' := hasTy_of_reduces hF hr
        split at hs
        · rename_i hc
          cases hs
          simp only [Bool.not_false, Bool.true_or, Bool.true_and] at hc
          exact hasTy_app hF' (IH.check Γ a A hc)
        · cases hs
      · cases hs
    { infer := fun Γ e T h => by
        cases e with
        | bvar i =>
          simp only [letInfer, Option.map_eq_some_iff] at h
          obtain ⟨A, hA, rfl⟩ := h
          exact hasTy_bvar hA
        | const k us =>
          simp only [letInfer] at h
          split at h
          · rename_i ci hf
            split at h
            · rename_i hc
              cases h
              simp only [Bool.and_eq_true] at hc
              exact hasTy_const hL ((hx k).symm.trans hf) hc.2
            · cases h
          · cases h
        | app f a =>
          have he := mkAppN_getApp (Expr.app f a)
          unfold letInfer at h
          split at h
          · rename_i D b m a1 rest hfn hargs
            split at h
            · rename_i hc
              rw [hfn, hargs] at he
              rw [← he]
              exact hasTy_of_reduct (IH.infer Γ _ T h) (reduces_beta rest (IH.check Γ a1 D hc))
            · cases h
          · split at h
            · rename_i T0 hT0
              rw [← he]
              exact walkArgs_hasTy (hstep Γ) _ _ T0 T h (IH.infer Γ _ T0 hT0)
            · cases h
        | proj Tkey idx e0 =>
          unfold letInfer at h
          split at h
          · rename_i S hS
            split at h
            · rename_i S' entry hwh hfp
              split at h
              · rename_i T' us hfn
                dsimp only at h
                split at h
                · rename_i hcond
                  split at h
                  · rename_i ci hTfind
                    split at h
                    · rename_i hciCond
                      cases h
                      simp only [Bool.and_eq_true, beq_iff_eq] at hcond hciCond
                      obtain ⟨⟨⟨⟨⟨rfl, hlus⟩, hlts⟩, hssDef⟩, hfsDef⟩, hsort⟩ := hcond
                      obtain ⟨⟨hTlps, hTdef⟩, hfits⟩ := hciCond
                      have hS'eq : S' = Expr.mkAppN (.const T' us) S'.getAppArgs := by
                        rw [← hfn]; exact (mkAppN_getApp S').symm
                      exact hasTy_proj hL (IH.infer Γ e0 S hS) (DS.whnf true Γ S S' hwh) hS'eq
                        ((DCtx.findProj?_eq hx T' idx).symm.trans hfp) hlus hlts hssDef hfsDef
                        (projSortOk_holds hφ hsort) ((hx T').symm.trans hTfind) hTlps hTdef
                        (fitsWith_sound (fun a A hc => IH.check Γ a A hc) _ _ hfits)
                    · cases h
                  · cases h
                · cases h
              · cases h
            · cases h
          · cases h
        | lit l =>
          cases l with
          | natVal k => simp only [letInfer, Option.some.injEq] at h; subst h; exact hasTy_lit hN
          | strVal s =>
            simp only [letInfer] at h
            exact hasTy_of_reduct (IH.infer Γ _ T h) reduces_strLit
        | sort u => simp only [letInfer, Option.some.injEq] at h; subst h; exact hasTy_sort
        | forallE A B m =>
          simp only [letInfer] at h
          split at h
          · rename_i u v hu hv
            split at h
            · rename_i hz
              cases h
              exact hasTy_pi (IH.sort Γ A u hu) (IH.sort _ B v hv) (zeroAt_holds hφ hz)
            · cases h
          · cases h
        | lam D b m =>
          simp only [letInfer] at h
          split at h
          · rename_i hf
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨Tb, hTb, rfl⟩ := h
            exact hasTy_lam (regime_of_pwFalse hφ hf) (IH.infer _ b Tb hTb)
          · cases h
        | fvar _ _ => simp [letInfer] at h
        | letE _ _ _ _ => simp [letInfer] at h
      sort := fun Γ T u h => by
        unfold letSort at h
        split at h
        · rename_i u' hT
          cases h; exact IH.infer Γ T _ hT
        · rename_i S _ hT
          split at h
          · rename_i u' hw
            cases h; exact hasTy_of_reduces (IH.infer Γ T S hT) (DS.whnf true Γ S _ hw)
          · cases h
        · cases h
      check := fun Γ a A h => by
        cases a with
        | lam A1 b m1 =>
          unfold letCheck at h
          split at h
          · rename_i A2 B2 m2 hpi
            simp only [Bool.and_eq_true] at h
            exact checks_lam (headPi_reduces (fun T'' hw => DS.whnf true Γ A T'' hw) hpi)
              (DS.conv Γ A1 A2 h.1.1) (regime_of_pwEq hφ h.1.2) (IH.check _ b B2 h.2)
          · cases h
        | _ =>
          unfold letCheck at h
          split at h
          · rename_i T hT
            exact checks_of_hasTy (IH.infer Γ _ T hT) (DS.conv Γ T A h)
          · cases h }

end LetDirect

/-! ## Unconditional `DenotesIn` and `GradedBy` (`denotesExpr_sound`, `typedGradedExpr_sound`) -/

section ExprSound

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {M : Model V env}
  {φ : LevelParam → Nat}

private theorem lam_regime_zero_pt (hL : LawsCore M) (hN : NatBasis env) {x : DCtx}
    (hx : x.Reads env) (hφ : AtProf φ x) {n : Nat} {Γ : List KExpr} {ty body : KExpr}
    {m : BinderMeta}
    (hreg : (x.pwFalse m.pw ||
      match letInfer x n (ty :: Γ) body with
      | some T =>
        match letSort x n (ty :: Γ) T with
        | some u => x.zeroAt m.pw u
        | none => false
      | none => false) = true)
    {ρ : BVarIdx → V} (hρ : CtxSat M φ Γ ρ) {A : V} (hA : Denotes M.cval env φ ρ ty A)
    {F : V → V} (hF : ∀ a, a ∈ˢ A → Denotes M.cval env φ (push a ρ) body (F a)) :
    regime φ m.pw = 0 → ∀ a, a ∈ˢ A → F a = pt := by
  intro hz a ha
  simp only [Bool.or_eq_true] at hreg
  rcases hreg with hf | hinf
  · exact absurd hz (regime_of_pwFalse hφ hf)
  · cases hT : letInfer x n (ty :: Γ) body with
    | none => rw [hT] at hinf; cases hinf
    | some T =>
      rw [hT] at hinf
      dsimp only at hinf
      cases hu : letSort x n (ty :: Γ) T with
      | none => rw [hu] at hinf; cases hinf
      | some u =>
        rw [hu] at hinf
        dsimp only at hinf
        have LDS := letDirect_sound hL hN hx hφ n
        have hctx' : CtxSat M φ (ty :: Γ) (push a ρ) := ctxSat_push hρ hA ha
        obtain ⟨Y, hYT, hFaY⟩ := LDS.infer (ty :: Γ) body T hT (push a ρ) hctx' (F a) (hF a ha)
        obtain ⟨U, hU, hYU⟩ := LDS.sort (ty :: Γ) T u hu (push a ρ) hctx' Y hYT
        have hUe : U = univ (Level.eval φ u) := den_sort.mp hU
        have hpwTrue : m.pw.holds φ = true := by
          unfold regime at hz
          cases hm : m.pw.holds φ with
          | true => rfl
          | false => simp [hm] at hz
        have hu0 : Level.eval φ u = 0 := beq_iff_eq.mp ((zeroAt_holds hφ hinf).symm.trans hpwTrue)
        rw [hUe, hu0] at hYU
        exact mem_univ_zero hYU hFaY

private theorem pi_regime_zero_univ (hL : LawsCore M) (hN : NatBasis env) {x : DCtx}
    (hx : x.Reads env) (hφ : AtProf φ x) {n : Nat} {Γ : List KExpr} {ty body : KExpr}
    {m : BinderMeta}
    (hreg : (x.pwFalse m.pw ||
      match letSort x n (ty :: Γ) body with
      | some u => x.zeroAt m.pw u
      | none => false) = true)
    {ρ : BVarIdx → V} (hρ : CtxSat M φ Γ ρ) {A : V} (hA : Denotes M.cval env φ ρ ty A)
    {B : V → V} (hB : ∀ a, a ∈ˢ A → Denotes M.cval env φ (push a ρ) body (B a)) :
    regime φ m.pw = 0 → ∀ a, a ∈ˢ A → B a ∈ˢ univ 0 := by
  intro hz a ha
  simp only [Bool.or_eq_true] at hreg
  rcases hreg with hf | hinf
  · exact absurd hz (regime_of_pwFalse hφ hf)
  · cases hu : letSort x n (ty :: Γ) body with
    | none => rw [hu] at hinf; cases hinf
    | some u =>
      rw [hu] at hinf
      dsimp only at hinf
      have LDS := letDirect_sound hL hN hx hφ n
      have hctx' : CtxSat M φ (ty :: Γ) (push a ρ) := ctxSat_push hρ hA ha
      obtain ⟨U, hU, hBU⟩ := LDS.sort (ty :: Γ) body u hu (push a ρ) hctx' (B a) (hB a ha)
      have hUe : U = univ (Level.eval φ u) := den_sort.mp hU
      have hpwTrue : m.pw.holds φ = true := by
        unfold regime at hz
        cases hm : m.pw.holds φ with
        | true => rfl
        | false => simp [hm] at hz
      have hu0 : Level.eval φ u = 0 := beq_iff_eq.mp ((zeroAt_holds hφ hinf).symm.trans hpwTrue)
      rwa [hUe, hu0] at hBU

private theorem strBasis_of_strBasisPB {env : KEnv} (h : strBasisPB env = true) : StrBasis env :=
  strBasis_of_check h

/-- **Soundness of `denotesExprB`**: every expression it accepts denotes unconditionally in
every environment satisfying `Γ`. -/
theorem denotesExpr_sound (hL : LawsCore M) (hN : NatBasis env) {x : DCtx} (hx : x.Reads env)
    (hφ : AtProf φ x) {strOk : Bool} (hstr : strOk = true → StrBasis env) {n : Nat} :
    ∀ {Γ : List KExpr} {e : KExpr}, denotesExprB x strOk n Γ e = true → DenotesIn M φ Γ e := by
  intro Γ e
  induction e generalizing Γ with
  | bvar i => intro _ ρ _; exact ⟨ρ i, .bvar⟩
  | sort u => intro _ ρ _; exact ⟨univ (Level.eval φ u), .sort⟩
  | const k us =>
    intro h ρ _
    simp only [denotesExprB] at h
    cases hf : x.find? k with
    | none => rw [hf] at h; cases h
    | some ci =>
      rw [hf] at h
      have hlen : us.length = ci.toConstantVal.levelParams.length := beq_iff_eq.mp h
      exact ⟨_, .const ((hx k).symm.trans hf) hlen⟩
  | lit l =>
    cases l with
    | natVal k =>
      intro _ ρ _
      exact ⟨litSet M φ k, (lit_den M (natFacts M hN φ) ρ k _).mpr rfl⟩
    | strVal s =>
      intro h ρ _
      simp only [denotesExprB] at h
      exact ⟨strSet M φ s, (str_den M hL.cval_params (hstr h) φ ρ s _).mpr rfl⟩
  | proj T i e0 ih =>
    intro h ρ hρ
    simp only [denotesExprB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hpi, he0⟩ := h
    obtain ⟨P, hP⟩ := ih he0 ρ hρ
    cases hfp : env.findProj? T i with
    | some entry => exact ⟨_, .proj_table hfp hP⟩
    | none =>
      rcases hpi with (hs | rfl) | rfl
      · rw [DCtx.findProj?_eq hx T i, hfp] at hs; simp at hs
      · exact ⟨_, .proj_fst hfp hP⟩
      · exact ⟨_, .proj_snd hfp hP⟩
  | app f a ihf iha =>
    intro h ρ hρ
    simp only [denotesExprB, Bool.and_eq_true] at h
    obtain ⟨F, hF⟩ := ihf h.1 ρ hρ
    obtain ⟨X, hX⟩ := iha h.2 ρ hρ
    exact ⟨app F X, .app hF hX⟩
  | lam ty body m ihty ihb =>
    classical
    intro h ρ hρ
    simp only [denotesExprB, Bool.and_eq_true] at h
    obtain ⟨⟨hty, hb⟩, hreg⟩ := h
    obtain ⟨A, hA⟩ := ihty hty ρ hρ
    have hex : ∀ a, a ∈ˢ A → ∃ y, Denotes M.cval env φ (push a ρ) body y :=
      fun a ha => ihb hb (push a ρ) (ctxSat_push hρ hA ha)
    let F : V → V := fun a =>
      if ha : a ∈ˢ A then Classical.choose (hex a ha) else empty
    have hF : ∀ a, a ∈ˢ A → Denotes M.cval env φ (push a ρ) body (F a) := fun a ha => by
      simp only [F, ha, ↓reduceDIte]
      exact Classical.choose_spec (hex a ha)
    exact ⟨lamR (regime φ m.pw) A F,
      .lam hA hF (lam_regime_zero_pt hL hN hx hφ hreg hρ hA hF)⟩
  | forallE ty body m ihty ihb =>
    classical
    intro h ρ hρ
    simp only [denotesExprB, Bool.and_eq_true] at h
    obtain ⟨⟨hty, hb⟩, hreg⟩ := h
    obtain ⟨A, hA⟩ := ihty hty ρ hρ
    have hex : ∀ a, a ∈ˢ A → ∃ y, Denotes M.cval env φ (push a ρ) body y :=
      fun a ha => ihb hb (push a ρ) (ctxSat_push hρ hA ha)
    let B : V → V := fun a =>
      if ha : a ∈ˢ A then Classical.choose (hex a ha) else empty
    have hB : ∀ a, a ∈ˢ A → Denotes M.cval env φ (push a ρ) body (B a) := fun a ha => by
      simp only [B, ha, ↓reduceDIte]
      exact Classical.choose_spec (hex a ha)
    exact ⟨piR (regime φ m.pw) A B,
      .pi hA hB (pi_regime_zero_univ hL hN hx hφ hreg hρ hA hB)⟩
  | fvar _ _ => intro h; simp [denotesExprB] at h
  | letE _ _ _ _ => intro h; simp [denotesExprB] at h

/-- **Soundness of `appGradedB`**: establishes the `GradedBy` application-typing witness at
`(.app f a)` whenever `f` and `a` denote. -/
theorem appGraded_sound (hL : LawsCore M) (hN : NatBasis env) {x : DCtx} (hx : x.Reads env)
    (hφ : AtProf φ x) {n : Nat} {Γ : List KExpr} {f a : KExpr}
    (hg : appGradedB x n Γ f a = true) {ρ : BVarIdx → V} (hρ : CtxSat M φ Γ ρ)
    {F X : V} (hF : Denotes M.cval env φ ρ f F) (hX : Denotes M.cval env φ ρ a X) :
    ∃ (r : Nat) (A F' X' : V) (B : V → V),
      Denotes M.cval env φ ρ f F' ∧ Denotes M.cval env φ ρ a X' ∧
      F' ∈ˢ piR r A B ∧ X' ∈ˢ A ∧ (r = 0 → ∀ y, y ∈ˢ A → B y ∈ˢ univ 0) := by
  have LDS := letDirect_sound hL hN hx hφ n
  have DS := direct_sound hL hN hx hφ n
  unfold appGradedB at hg
  simp only [Bool.or_eq_true] at hg
  rcases hg with hinf | hlam
  · cases hT : letInfer x n Γ f with
    | none => rw [hT] at hinf; cases hinf
    | some T =>
      rw [hT] at hinf
      dsimp only at hinf
      cases hpi : headPi (fun T => whnfD x n true Γ T) T with
      | none => rw [hpi] at hinf; cases hinf
      | some Tp =>
        rw [hpi] at hinf
        cases Tp with
        | forallE A B m =>
          have hFT := LDS.infer Γ f T hT
          have hred := headPi_reduces (fun T'' hw => DS.whnf true Γ T T'' hw) hpi
          obtain ⟨Y, hY, hFY⟩ := hasTy_of_reduces hFT hred ρ hρ F hF
          obtain ⟨VA, VB, hVA, _, hP, rfl⟩ := den_pi.mp hY
          have hXA : X ∈ˢ VA := LDS.check Γ a A hinf ρ hρ X VA hX hVA
          exact ⟨regime φ m.pw, VA, F, X, VB, hF, hX, hFY, hXA, hP⟩
        | _ => cases hinf
  · cases f with
    | lam D b m =>
      obtain ⟨VD, G, hVD, _, hP, rfl⟩ := den_lam.mp hF
      have hXD : X ∈ˢ VD := LDS.check Γ a D hlam ρ hρ X VD hX hVD
      by_cases hr : regime φ m.pw = 0
      · refine ⟨0, VD, lamR (regime φ m.pw) VD G, X, fun _ => truthVal True, hF, hX, ?_, hXD,
          fun _ _ _ => by rw [univ_zero]; exact truthVal_mem_univZero _⟩
        rw [hr, lamR_zero, piR_zero]
        exact pt_mem_truthVal fun _ _ => ⟨pt, pt_mem_truthVal trivial⟩
      · refine ⟨regime φ m.pw, VD, lamR (regime φ m.pw) VD G, X, fun y => sing (G y), hF, hX,
          lamR_mem fun _ _ => mem_sing.mpr rfl, hXD, fun h0 => absurd h0 hr⟩
    | _ => cases hlam

/-- **Soundness of `typedGradedExprB`**: every expression it accepts BOTH denotes unconditionally
AND has a graded reading in every environment satisfying `Γ`. -/
theorem typedGradedExpr_sound (hL : LawsCore M) (hN : NatBasis env) {x : DCtx} (hx : x.Reads env)
    (hφ : AtProf φ x) {strOk : Bool} (hstr : strOk = true → StrBasis env) {n : Nat} :
    ∀ {Γ : List KExpr} {e : KExpr}, typedGradedExprB x strOk n Γ e = true →
      DenotesIn M φ Γ e ∧ ∀ ρ, CtxSat M φ Γ ρ → GradedBy (Denotes M.cval env φ) ρ e := by
  intro Γ e
  induction e generalizing Γ with
  | bvar i => intro _; exact ⟨fun ρ _ => ⟨ρ i, .bvar⟩, fun _ _ => trivial⟩
  | sort u => intro _; exact ⟨fun ρ _ => ⟨univ (Level.eval φ u), .sort⟩, fun _ _ => trivial⟩
  | const k us =>
    intro h
    simp only [typedGradedExprB] at h
    cases hf : x.find? k with
    | none => rw [hf] at h; cases h
    | some ci =>
      rw [hf] at h
      have hlen : us.length = ci.toConstantVal.levelParams.length := beq_iff_eq.mp h
      exact ⟨fun _ _ => ⟨_, .const ((hx k).symm.trans hf) hlen⟩, fun _ _ => trivial⟩
  | lit l =>
    cases l with
    | natVal k =>
      intro _
      exact ⟨fun ρ _ => ⟨litSet M φ k, (lit_den M (natFacts M hN φ) ρ k _).mpr rfl⟩,
        fun _ _ => trivial⟩
    | strVal s =>
      intro h
      simp only [typedGradedExprB] at h
      exact ⟨fun ρ _ => ⟨strSet M φ s, (str_den M hL.cval_params (hstr h) φ ρ s _).mpr rfl⟩,
        fun _ _ => trivial⟩
  | proj T i e0 ih =>
    intro h
    simp only [typedGradedExprB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hpi, he0⟩ := h
    obtain ⟨hD0, hG0⟩ := ih he0
    refine ⟨fun ρ hρ => ?_, fun ρ hρ => hG0 ρ hρ⟩
    obtain ⟨P, hP⟩ := hD0 ρ hρ
    cases hfp : env.findProj? T i with
    | some entry => exact ⟨_, .proj_table hfp hP⟩
    | none =>
      rcases hpi with (hs | rfl) | rfl
      · rw [DCtx.findProj?_eq hx T i, hfp] at hs; simp at hs
      · exact ⟨_, .proj_fst hfp hP⟩
      · exact ⟨_, .proj_snd hfp hP⟩
  | app f a ihf iha =>
    intro h
    simp only [typedGradedExprB, Bool.and_eq_true] at h
    obtain ⟨⟨hf, ha⟩, hgr⟩ := h
    obtain ⟨hDf, hGf⟩ := ihf hf
    obtain ⟨hDa, hGa⟩ := iha ha
    refine ⟨fun ρ hρ => ?_, fun ρ hρ => ?_⟩
    · obtain ⟨F, hF⟩ := hDf ρ hρ
      obtain ⟨X, hX⟩ := hDa ρ hρ
      exact ⟨app F X, .app hF hX⟩
    · obtain ⟨F, hF⟩ := hDf ρ hρ
      obtain ⟨X, hX⟩ := hDa ρ hρ
      exact ⟨hGf ρ hρ, hGa ρ hρ, appGraded_sound hL hN hx hφ hgr hρ hF hX⟩
  | lam ty body m ihty ihb =>
    classical
    intro h
    simp only [typedGradedExprB, Bool.and_eq_true] at h
    obtain ⟨⟨hty, hb⟩, hreg⟩ := h
    obtain ⟨hDty, hGty⟩ := ihty hty
    obtain ⟨hDb, hGb⟩ := ihb hb
    refine ⟨fun ρ hρ => ?_, fun ρ hρ => ?_⟩
    · obtain ⟨A, hA⟩ := hDty ρ hρ
      have hex : ∀ a, a ∈ˢ A → ∃ y, Denotes M.cval env φ (push a ρ) body y :=
        fun a ha => hDb (push a ρ) (ctxSat_push hρ hA ha)
      let F : V → V := fun a =>
        if ha : a ∈ˢ A then Classical.choose (hex a ha) else empty
      have hF : ∀ a, a ∈ˢ A → Denotes M.cval env φ (push a ρ) body (F a) := fun a ha => by
        simp only [F, ha, ↓reduceDIte]
        exact Classical.choose_spec (hex a ha)
      exact ⟨lamR (regime φ m.pw) A F,
        .lam hA hF (lam_regime_zero_pt hL hN hx hφ hreg hρ hA hF)⟩
    · exact ⟨hGty ρ hρ, fun A hA a ha => hGb (push a ρ) (ctxSat_push hρ hA ha)⟩
  | forallE ty body m ihty ihb =>
    classical
    intro h
    simp only [typedGradedExprB, Bool.and_eq_true] at h
    obtain ⟨⟨hty, hb⟩, hreg⟩ := h
    obtain ⟨hDty, hGty⟩ := ihty hty
    obtain ⟨hDb, hGb⟩ := ihb hb
    refine ⟨fun ρ hρ => ?_, fun ρ hρ => ?_⟩
    · obtain ⟨A, hA⟩ := hDty ρ hρ
      have hex : ∀ a, a ∈ˢ A → ∃ y, Denotes M.cval env φ (push a ρ) body y :=
        fun a ha => hDb (push a ρ) (ctxSat_push hρ hA ha)
      let B : V → V := fun a =>
        if ha : a ∈ˢ A then Classical.choose (hex a ha) else empty
      have hB : ∀ a, a ∈ˢ A → Denotes M.cval env φ (push a ρ) body (B a) := fun a ha => by
        simp only [B, ha, ↓reduceDIte]
        exact Classical.choose_spec (hex a ha)
      exact ⟨piR (regime φ m.pw) A B,
        .pi hA hB (pi_regime_zero_univ hL hN hx hφ hreg hρ hA hB)⟩
    · exact ⟨hGty ρ hρ, fun A hA a ha => hGb (push a ρ) (ctxSat_push hρ hA ha)⟩
  | fvar _ _ => intro h; simp [typedGradedExprB] at h
  | letE _ _ _ _ => intro h; simp [typedGradedExprB] at h

end ExprSound

/-! ## `letTyped` site-collection soundness and widened `GradedHead` / `Runs` -/

theorem witDoms_sub_witDomsL : ∀ (t : Term) (e : KExpr) {A : KExpr},
    A ∈ witDoms t e → A ∈ witDomsL t e
  | .app f a _ _, .app f' a', _, h => by
    simp only [witDoms, witDomsL, List.mem_append] at h ⊢
    exact h.imp (witDoms_sub_witDomsL f f') (witDoms_sub_witDomsL a a')
  | .lam _ _ body, .lam _ body' _, _, h => witDoms_sub_witDomsL body body' h
  | .proj _ _ e, .proj _ _ e', _, h => witDoms_sub_witDomsL e e' h
  | .letE _ _ _ _ v b, e, _, h => by
    simp only [witDoms, witDomsL, List.mem_append] at h ⊢
    rcases h with h1 | h2 | h3 | h4
    · left
      cases hz : zcopy b e with
      | none => simp [hz] at h1
      | some v' =>
        simp only [hz] at h1 ⊢
        cases hsub : subAt0B v' e with
        | false => simp [hsub] at h1
        | true =>
          simp only [hsub, ↓reduceIte] at h1 ⊢
          exact witDoms_sub_witDomsL v v' h1
    · right; left
      cases hc : cloSite? b e with
      | none => simp [hc] at h2
      | some p => simp only [hc] at h2 ⊢; exact witDoms_sub_witDomsL v p.2 h2
    · right; right; left
      cases hw : witSite? b e with
      | none => simp [hw] at h3
      | some p =>
        simp only [hw, List.mem_append] at h3 ⊢
        exact h3.imp id (witDoms_sub_witDomsL v p.2)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (witDoms_sub_witDomsL b e h4))))
  | .var _, _, _, h | .sort _, _, _, h | .const _ _, _, _, h | .pi .., _, _, h
  | .natLit _, _, _, h | .strLit _, _, _, h => by simp [witDoms] at h
  | .app .., .bvar _, _, h | .app .., .fvar .., _, h | .app .., .sort _, _, h
  | .app .., .const .., _, h | .app .., .lam .., _, h | .app .., .forallE .., _, h
  | .app .., .letE .., _, h | .app .., .lit _, _, h | .app .., .proj .., _, h
  | .lam .., .bvar _, _, h | .lam .., .fvar .., _, h | .lam .., .sort _, _, h
  | .lam .., .const .., _, h | .lam .., .app .., _, h | .lam .., .forallE .., _, h
  | .lam .., .letE .., _, h | .lam .., .lit _, _, h | .lam .., .proj .., _, h
  | .proj .., .bvar _, _, h | .proj .., .fvar .., _, h | .proj .., .sort _, _, h
  | .proj .., .const .., _, h | .proj .., .app .., _, h | .proj .., .lam .., _, h
  | .proj .., .forallE .., _, h | .proj .., .letE .., _, h | .proj .., .lit _, _, h => by
    simp [witDoms] at h

/-- Semantic condition delivered by `letTypedCheckB`: at every `letTyped` site reached in a term
`t` against `e` at levels `ls`, `v'` denotes in `Γ`, and if the `let` is relevant at `ls`, `v'`
also has a graded reading in `Γ`. -/
def LetTypedProp {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} (M : Model V env)
    (ls : Levels) (φ : LevelParam → Nat) (Γ : List KExpr) (t : Term) (e : KExpr) : Prop :=
  ∀ (site : LetTypedSite),
    (∀ P, IxCC.Src.profileOf ls ∈ P → site ∈ letTypedSitesP P Γ t e →
      DenotesIn M φ site.ctx site.expr ∧
      (site.needsGraded = true → ∀ ρ, CtxSat M φ site.ctx ρ →
        GradedBy (Denotes M.cval env φ) ρ site.expr))

/-- **Every site in `letTypedSitesP` has its semantic property** when `letTypedCheck1` passes. -/
theorem letTypedSitesP_sound {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {M : Model V env}
    (hL : LawsCore M) (hN : NatBasis env) {tab : KTab} (htab : ∀ k, tab[k]? = env.find? k)
    {lps : List Nat} {ls : Levels} {φ : LevelParam → Nat}
    (hφ : ProfAt φ lps (IxCC.Src.profileOf ls))
    {strOk : Bool} (hstr : strOk = true → StrBasis env)
    {P : List IxCC.Src.Profile} {Γ : List KExpr} {t : Term} {e : KExpr}
    (hall : (letTypedSitesP P Γ t e).all (fun site =>
      let ctx : DCtx := { tab, lps, profs := site.profs }
      if site.needsGraded then typedGradedExprB ctx strOk directFuel site.ctx site.expr
      else denotesExprB ctx strOk directFuel site.ctx site.expr) = true) :
    ∀ site ∈ letTypedSitesP P Γ t e, IxCC.Src.profileOf ls ∈ site.profs →
      DenotesIn M φ site.ctx site.expr ∧
      (site.needsGraded = true → ∀ ρ, CtxSat M φ site.ctx ρ →
        GradedBy (Denotes M.cval env φ) ρ site.expr) := by
  intro site hmem hprof
  have hs := List.all_eq_true.mp hall site hmem
  have hAt : AtProf φ { tab, lps, profs := site.profs } := ⟨_, hprof, hφ⟩
  have hReads : DCtx.Reads { tab, lps, profs := site.profs } env := fun k => htab k
  cases hng : site.needsGraded with
  | true =>
    simp only [hng, ↓reduceIte] at hs
    obtain ⟨hD, hG⟩ := typedGradedExpr_sound hL hN hReads hAt hstr hs
    exact ⟨hD, fun _ => hG⟩
  | false =>
    simp only [hng, Bool.false_eq_true, ↓reduceIte] at hs
    exact ⟨denotesExpr_sound hL hN hReads hAt hstr hs, fun h => by cases h⟩

/-! ## Widened `GradedHead` (`graded_sites_ctxL`, `spinesPsL_cover`, `sitesOkL_of_headRegimeL`) -/

section WalkL

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- **`graded_sites_ctx` widened for `evalSitesL`**: at a relevant `letTyped` site, `GradedBy`
comes directly from `typedGradedExpr_sound` (via `letTypedSitesP`). -/
theorem graded_sites_ctxL (M : Model V env) {φ : LevelParam → Nat} {ls : Levels} :
    ∀ (t : Term) (P : List IxCC.Src.Profile) (Γ : List KExpr) (e : KExpr),
      IxCC.Src.profileOf ls ∈ P →
      (∀ ρ, CtxSat M φ Γ ρ → GradedCtx M φ Γ ρ ∧ GradedBy (Denotes M.cval env φ) ρ e) →
      (∀ site ∈ letTypedSitesP P Γ t e, IxCC.Src.profileOf ls ∈ site.profs →
        site.needsGraded = true → ∀ ρ, CtxSat M φ site.ctx ρ →
          GradedBy (Denotes M.cval env φ) ρ site.expr) →
      ∀ s ∈ evalSitesL ls Γ t e, ∀ ρ, CtxSat M φ s.1 ρ →
        GradedCtx M φ s.1 ρ ∧ GradedBy (Denotes M.cval env φ) ρ (.app s.2.1 s.2.2) := by
  intro t
  induction t with
  | app f a md r ihf iha =>
    intro P Γ e hP hg hlt s hs
    cases e with
    | app f' a' =>
      simp only [evalSitesL, List.mem_cons, List.mem_append] at hs
      rcases hs with (rfl | hs) | hs
      · exact hg
      · exact ihf P Γ f' hP
          (fun ρ hρ => ⟨(hg ρ hρ).1, (hg ρ hρ).2.1⟩)
          (fun site hsm => hlt site (by simp only [letTypedSitesP, List.mem_append]; exact Or.inl hsm))
          s hs
      · cases hirr : r.irrAt ls with
        | true => simp [hirr] at hs
        | false =>
          simp only [hirr, Bool.false_eq_true, ↓reduceIte] at hs
          obtain ⟨hP', hne⟩ := mem_filter_irr (r := r) hP (by simp [hirr])
          exact iha _ Γ a' hP'
            (fun ρ hρ => ⟨(hg ρ hρ).1, (hg ρ hρ).2.2.1⟩)
            (fun site hsm => hlt site (by
              simp only [letTypedSitesP, List.mem_append, hne, Bool.false_eq_true, ↓reduceIte]
              exact Or.inr hsm))
            s hs
    | _ => simp [evalSitesL] at hs
  | lam b d body _ ihb =>
    intro P Γ e hP hg hlt s hs
    cases e with
    | lam d' body' mb =>
      simp only [evalSitesL] at hs
      refine ihb P (d' :: Γ) body' hP (fun ρ hρ => ?_)
        (fun site hsm => hlt site (by simpa [letTypedSitesP] using hsm)) s hs
      cases hρ with
      | cons hΓ hX hmem =>
        obtain ⟨h0, h1⟩ := hg _ hΓ
        simp only [GradedBy] at h1
        have h2 := h1.2 _ hX _ hmem
        have hpush : push (ρ 0) (fun i => ρ (i + 1)) = ρ := by funext i; cases i <;> rfl
        rw [hpush] at h2
        exact ⟨⟨h1.1, h0⟩, h2⟩
    | _ => simp [evalSitesL] at hs
  | proj s0 i e0 ih =>
    intro P Γ e hP hg hlt s hs
    cases e with
    | proj _ _ e' =>
      simp only [evalSitesL] at hs
      exact ih P Γ e' hP (fun ρ hρ => ⟨(hg ρ hρ).1, (hg ρ hρ).2⟩)
        (fun site hsm => hlt site (by simpa [letTypedSitesP] using hsm)) s hs
    | _ => simp [evalSitesL] at hs
  | letE nonDep m r ty v b _ ihv ihb =>
    intro P Γ e hP hg hlt s hs
    simp only [evalSitesL, List.mem_append] at hs
    rcases hs with hs | hs
    · cases hz : zcopy b e with
      | none => simp [hz] at hs
      | some v' =>
        simp only [hz] at hs
        cases hsub : subAt0B v' e with
        | false => simp [hsub] at hs
        | true =>
          simp only [hsub, Bool.not_true, Bool.or_false] at hs
          cases hirr : r.irrAt ls with
          | true => simp [hirr] at hs
          | false =>
            simp only [hirr, Bool.false_eq_true, ↓reduceIte] at hs
            obtain ⟨hP', hne⟩ := mem_filter_irr (r := r) hP (by simp [hirr])
            exact ihv _ Γ v' hP'
              (fun ρ hρ => ⟨(hg ρ hρ).1, gradedBy_of_subAt0 (subAt0_of_check hsub) (hg ρ hρ).2⟩)
              (fun site hsm => hlt site (by
                simp only [letTypedSitesP, List.mem_append, hz, hsub, Bool.not_true,
                  Bool.false_eq_true, ↓reduceIte, hne]
                exact Or.inl hsm)) s hs
    · rcases hs with hs | hs
      · cases hc : cloSite? b e with
        | none => simp [hc] at hs
        | some p =>
          obtain ⟨A, cp⟩ := p
          simp only [hc] at hs
          cases hirr : r.irrAt ls with
          | true => simp [hirr] at hs
          | false =>
            simp only [hirr, Bool.false_eq_true, ↓reduceIte] at hs
            obtain ⟨hP', hne⟩ := mem_filter_irr (r := r) hP (by simp [hirr])
            obtain ⟨b', mb, rfl, hsub⟩ := cloSite?_spec hc
            refine ihv _ (A :: Γ) cp hP' (fun ρ hρ => ?_)
              (fun site hsm => hlt site (by
                simp only [letTypedSitesP, List.mem_append, hc, Bool.false_eq_true, ↓reduceIte, hne]
                exact Or.inr (Or.inl hsm))) s hs
            cases hρ with
            | cons hΓ hX hmem =>
              obtain ⟨h0, h1⟩ := hg _ hΓ
              simp only [GradedBy] at h1
              have h2 := h1.2 _ hX _ hmem
              have hpush : push (ρ 0) (fun i => ρ (i + 1)) = ρ := by funext i; cases i <;> rfl
              rw [hpush] at h2
              exact ⟨⟨h1.1, h0⟩, gradedBy_of_subAt0 hsub h2⟩
      · rcases hs with hs | hs
        · cases hw : witSite? b e with
          | none => simp [hw] at hs
          | some p =>
            obtain ⟨Δ, cp⟩ := p
            simp only [hw] at hs
            cases hirr : r.irrAt ls with
            | true => simp [hirr] at hs
            | false =>
              simp only [hirr, Bool.false_eq_true, ↓reduceIte] at hs
              obtain ⟨hP', hne⟩ := mem_filter_irr (r := r) hP (by simp [hirr])
              obtain ⟨_, _, _, _, _, hu, _⟩ := witSite?_spec hw
              exact ihv _ (Δ.reverse ++ Γ) cp hP' (gradedCtx_under M hu hg)
                (fun site hsm => hlt site (by
                  simp only [letTypedSitesP, List.mem_append, hw, Bool.false_eq_true, ↓reduceIte, hne]
                  exact Or.inr (Or.inr (Or.inl hsm)))) s hs
        · rcases hs with hs | hs
          · -- Route M (`letTyped`): `GradedBy` at `v'` comes from `hlt`!
            cases hltS : letTypedSite? b e with
            | none => simp [hltS] at hs
            | some v' =>
              simp only [hltS] at hs
              cases hirr : r.irrAt ls with
              | true => simp [hirr] at hs
              | false =>
                simp only [hirr, Bool.false_eq_true, ↓reduceIte] at hs
                obtain ⟨hP', hne⟩ := mem_filter_irr (r := r) hP (by simp [hirr])
                have hHere : (⟨Γ, v', P, !(P.filter fun prof => !r.irrP prof).isEmpty⟩ : LetTypedSite) ∈
                    letTypedSitesP P Γ (.letE nonDep m r ty v b) e := by
                  simp [letTypedSitesP, hltS]
                have hGv' : ∀ ρ, CtxSat M φ Γ ρ → GradedBy (Denotes M.cval env φ) ρ v' :=
                  hlt _ hHere hP (by simp [hne])
                exact ihv _ Γ v' hP'
                  (fun ρ hρ => ⟨(hg ρ hρ).1, hGv' ρ hρ⟩)
                  (fun site hsm => hlt site (by
                    simp only [letTypedSitesP, List.mem_append, hltS, List.mem_cons, hne,
                      Bool.false_eq_true, ↓reduceIte]
                    exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr hsm)))))) s hs
          · exact ihb P Γ e hP hg
              (fun site hsm => hlt site (by
                simp only [letTypedSitesP, List.mem_append]
                exact Or.inr (Or.inr (Or.inr (Or.inr hsm))))) s hs
  | _ => intro P Γ e _ _ _ s hs; cases e <;> simp [evalSitesL] at hs

theorem spinesPsL_tail : ∀ (t : Term) (P : List IxCC.Src.Profile) (Γ : List KExpr) (e : KExpr)
    (acc : List KExpr), acc ≠ [] →
    ∃ sp ∈ spinesPsL P Γ t e acc, sp.ctx = Γ ∧ sp.profs = P ∧
      ∃ pre, sp.args = pre ++ acc ∧ Expr.mkAppN sp.head pre = e := by
  have here : ∀ (P : List IxCC.Src.Profile) (Γ : List KExpr) (e : KExpr) (acc : List KExpr),
      acc ≠ [] → ∃ sp ∈ spineHere P Γ e acc, sp.ctx = Γ ∧ sp.profs = P ∧
        ∃ pre, sp.args = pre ++ acc ∧ Expr.mkAppN sp.head pre = e :=
    fun P Γ e acc h => ⟨_, mem_spineHere h, rfl, rfl, e.getAppArgs, rfl, mkAppN_getApp e⟩
  intro t
  induction t with
  | app f a md r ihf _ =>
    intro P Γ e acc hacc
    cases e with
    | app f' a' =>
      obtain ⟨sp, hsp, h1, h2, pre, h3, h4⟩ := ihf P Γ f' (a' :: acc) (by simp)
      refine ⟨sp, ?_, h1, h2, pre ++ [a'], by rw [h3]; simp, by rw [mkAppN_append, h4]⟩
      simp only [spinesPsL, List.mem_append]
      exact Or.inl hsp
    | _ =>
      obtain ⟨sp, hsp, h⟩ := here P Γ _ acc hacc
      exact ⟨sp, by simpa only [spinesPsL] using hsp, h⟩
  | lam b d body _ _ =>
    intro P Γ e acc hacc
    cases e with
    | lam d' body' mb =>
      obtain ⟨sp, hsp, h⟩ := here P Γ _ acc hacc
      exact ⟨sp, by simp only [spinesPsL, List.mem_append]; exact Or.inl hsp, h⟩
    | _ =>
      obtain ⟨sp, hsp, h⟩ := here P Γ _ acc hacc
      exact ⟨sp, by simpa only [spinesPsL] using hsp, h⟩
  | proj s0 i x _ =>
    intro P Γ e acc hacc
    cases e with
    | proj _ _ x' =>
      obtain ⟨sp, hsp, h⟩ := here P Γ _ acc hacc
      exact ⟨sp, by simp only [spinesPsL, List.mem_append]; exact Or.inl hsp, h⟩
    | _ =>
      obtain ⟨sp, hsp, h⟩ := here P Γ _ acc hacc
      exact ⟨sp, by simpa only [spinesPsL] using hsp, h⟩
  | letE nonDep m r ty v b _ _ ihb =>
    intro P Γ e acc hacc
    obtain ⟨sp, hsp, h⟩ := ihb P Γ e acc hacc
    exact ⟨sp, by
      simp only [spinesPsL, List.mem_append]
      exact Or.inr (Or.inr (Or.inr (Or.inr hsp))), h⟩
  | _ =>
    intro P Γ e acc hacc
    obtain ⟨sp, hsp, h⟩ := here P Γ e acc hacc
    exact ⟨sp, by cases e <;> simpa only [spinesPsL] using hsp, h⟩

theorem spinesPsL_cover {ls : Levels} : ∀ (t : Term) (P : List IxCC.Src.Profile) (Γ : List KExpr)
    (e : KExpr) (acc : List KExpr), IxCC.Src.profileOf ls ∈ P → ∀ s ∈ evalSitesL ls Γ t e,
    ∃ sp ∈ spinesPsL P Γ t e acc, IxCC.Src.profileOf ls ∈ sp.profs ∧ s.1 = sp.ctx ∧
      ∃ j < sp.args.length, s.2.1 = Expr.mkAppN sp.head (sp.args.take j) := by
  intro t
  induction t with
  | app f a md r ihf iha =>
    intro P Γ e acc hP s hs
    cases e with
    | app f' a' =>
      simp only [evalSitesL, List.mem_cons, List.mem_append] at hs
      rcases hs with (rfl | hs) | hs
      · obtain ⟨sp, hsp, hctx, hprofs, pre, hargs, hmk⟩ := spinesPsL_tail f P Γ f' (a' :: acc) (by simp)
        refine ⟨sp, ?_, hprofs ▸ hP, hctx.symm, pre.length, ?_, ?_⟩
        · simp only [spinesPsL, List.mem_append]; exact Or.inl hsp
        · rw [hargs]; simp
        · rw [hargs, List.take_left, hmk]
      · obtain ⟨sp, hsp, hp, hc, j, hj, hm⟩ := ihf P Γ f' (a' :: acc) hP s hs
        exact ⟨sp, by simp only [spinesPsL, List.mem_append]; exact Or.inl hsp, hp, hc, j, hj, hm⟩
      · cases hirr : r.irrAt ls with
        | true => simp [hirr] at hs
        | false =>
          simp only [hirr, Bool.false_eq_true, ↓reduceIte] at hs
          obtain ⟨hP', hne⟩ := mem_filter_irr (r := r) hP (by simp [hirr])
          obtain ⟨sp, hsp, hp, hc, j, hj, hm⟩ := iha _ Γ a' [] hP' s hs
          refine ⟨sp, ?_, hp, hc, j, hj, hm⟩
          simp only [spinesPsL, List.mem_append, hne, Bool.false_eq_true, ↓reduceIte]
          exact Or.inr hsp
    | _ => simp [evalSitesL] at hs
  | lam b d body _ ihb =>
    intro P Γ e acc hP s hs
    cases e with
    | lam d' body' mb =>
      simp only [evalSitesL] at hs
      obtain ⟨sp, hsp, hp, hc, j, hj, hm⟩ := ihb P (d' :: Γ) body' [] hP s hs
      exact ⟨sp, by simp only [spinesPsL, List.mem_append]; exact Or.inr hsp, hp, hc, j, hj, hm⟩
    | _ => simp [evalSitesL] at hs
  | proj s0 i x ih =>
    intro P Γ e acc hP s hs
    cases e with
    | proj _ _ x' =>
      simp only [evalSitesL] at hs
      obtain ⟨sp, hsp, hp, hc, j, hj, hm⟩ := ih P Γ x' [] hP s hs
      exact ⟨sp, by simp only [spinesPsL, List.mem_append]; exact Or.inr hsp, hp, hc, j, hj, hm⟩
    | _ => simp [evalSitesL] at hs
  | letE nonDep m r ty v b _ ihv ihb =>
    intro P Γ e acc hP s hs
    simp only [evalSitesL, List.mem_append] at hs
    rcases hs with hs | hs
    · cases hz : zcopy b e with
      | none => simp [hz] at hs
      | some v' =>
        simp only [hz] at hs
        cases hsub : subAt0B v' e with
        | false => simp [hsub] at hs
        | true =>
          simp only [hsub, Bool.not_true, Bool.or_false] at hs
          cases hirr : r.irrAt ls with
          | true => simp [hirr] at hs
          | false =>
            simp only [hirr, Bool.false_eq_true, ↓reduceIte] at hs
            obtain ⟨hP', hne⟩ := mem_filter_irr (r := r) hP (by simp [hirr])
            obtain ⟨sp, hsp, hp, hc, j, hj, hm⟩ := ihv _ Γ v' [] hP' s hs
            refine ⟨sp, ?_, hp, hc, j, hj, hm⟩
            simp only [spinesPsL, List.mem_append, hz, hsub, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte, hne]
            exact Or.inl hsp
    · rcases hs with hs | hs
      · cases hc : cloSite? b e with
        | none => simp [hc] at hs
        | some p =>
          obtain ⟨A, cp⟩ := p
          simp only [hc] at hs
          cases hirr : r.irrAt ls with
          | true => simp [hirr] at hs
          | false =>
            simp only [hirr, Bool.false_eq_true, ↓reduceIte] at hs
            obtain ⟨hP', hne⟩ := mem_filter_irr (r := r) hP (by simp [hirr])
            obtain ⟨sp, hsp, hp, hc', j, hj, hm⟩ := ihv _ (A :: Γ) cp [] hP' s hs
            refine ⟨sp, ?_, hp, hc', j, hj, hm⟩
            simp only [spinesPsL, List.mem_append, hc, Bool.false_eq_true, ↓reduceIte, hne]
            exact Or.inr (Or.inl hsp)
      · rcases hs with hs | hs
        · cases hw : witSite? b e with
          | none => simp [hw] at hs
          | some p =>
            obtain ⟨Δ, cp⟩ := p
            simp only [hw] at hs
            cases hirr : r.irrAt ls with
            | true => simp [hirr] at hs
            | false =>
              simp only [hirr, Bool.false_eq_true, ↓reduceIte] at hs
              obtain ⟨hP', hne⟩ := mem_filter_irr (r := r) hP (by simp [hirr])
              obtain ⟨sp, hsp, hp, hc', j, hj, hm⟩ := ihv _ (Δ.reverse ++ Γ) cp [] hP' s hs
              refine ⟨sp, ?_, hp, hc', j, hj, hm⟩
              simp only [spinesPsL, List.mem_append, hw, Bool.false_eq_true, ↓reduceIte, hne]
              exact Or.inr (Or.inr (Or.inl hsp))
        · rcases hs with hs | hs
          · cases hltS : letTypedSite? b e with
            | none => simp [hltS] at hs
            | some v' =>
              simp only [hltS] at hs
              cases hirr : r.irrAt ls with
              | true => simp [hirr] at hs
              | false =>
                simp only [hirr, Bool.false_eq_true, ↓reduceIte] at hs
                obtain ⟨hP', hne⟩ := mem_filter_irr (r := r) hP (by simp [hirr])
                obtain ⟨sp, hsp, hp, hc', j, hj, hm⟩ := ihv _ Γ v' [] hP' s hs
                refine ⟨sp, ?_, hp, hc', j, hj, hm⟩
                simp only [spinesPsL, List.mem_append, hltS, Bool.false_eq_true, ↓reduceIte, hne]
                exact Or.inr (Or.inr (Or.inr (Or.inl hsp)))
          · obtain ⟨sp, hsp, hp, hc', j, hj, hm⟩ := ihb P Γ e acc hP s hs
            refine ⟨sp, ?_, hp, hc', j, hj, hm⟩
            simp only [spinesPsL, List.mem_append]
            exact Or.inr (Or.inr (Or.inr (Or.inr hsp)))
  | _ => intro P Γ e _ _ s hs; cases e <;> simp [evalSitesL] at hs

/-- `HeadRegimeL`: `HeadReadAt` at every site of `evalSitesL`. -/
def HeadRegimeL (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (S : CId → Prop) : Prop :=
  ∀ c ls t e, S c → Ok p ann c ls → RunPair p env κ c t e →
    ∀ φ, LvAt φ (lpsOf c) ls → ∀ s ∈ evalSitesL ls [] t e, HeadReadAt env φ s.1 s.2.1

/-- `SitesOkL`: `SiteOk` at every site of `evalSitesL`. -/
def SitesOkL (M : Model V env) (p : Program) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (S : CId → Prop) : Prop :=
  ∀ c ls t e, S c → Ok p ann c ls → RunPair p env κ c t e →
    ∀ φ, LvAt φ (lpsOf c) ls → ∀ s ∈ evalSitesL ls [] t e, SiteOk M φ s.1 s.2.1 s.2.2

theorem headRegimeSL_of_sansKS {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} (hchk : CheckSansKS p env κ lpsOf ann Sl)
    (h : headRegimeSBL p env κ lpsOf ann Sl = true) :
    HeadRegimeL p env κ lpsOf ann (· ∈ Sl) := by
  intro c ls t e hS hOk hrp φ hlv s hs
  have hpair := runPair_mem_of_sansKS hchk hS hrp
  have hlen : ls.length = (lpsOf c).length := by
    have hlvls := beq_iff_eq.mp (List.all_eq_true.mp (hchk "lvls" (Sl.all (lvlsB p lpsOf))
      (by simp [checkParts, checkPartsWith]) (by decide)) c hS)
    exact hOk.1.trans hlvls
  obtain ⟨sp, hsp, hprof, hctx, j, hj, hmk⟩ :=
    spinesPsL_cover t _ [] e [] (profileOf_mem_okProfiles hOk) s hs
  simp only [headRegimeSBL, headRegimeSBL1, List.all_eq_true, Bool.and_eq_true] at h
  have h1 := (h c hS).2 (t, e) hpair sp hsp
  split at h1
  · rename_i ds hds
    have hr := spineRead_of_check _ _ _ _ hds
    obtain ⟨hfn, hargs⟩ := hr.head_getApp
    obtain ⟨ds', hr', hpre⟩ := spineRead_prefix hr (sp.args.take j) (sp.args.dropLast.drop j)
      (by rw [← take_dropLast hj, List.take_append_drop])
    refine ⟨ds', ?_, fun pw hpw => ?_⟩
    · rw [hmk, getAppFn_mkAppN, hfn, getAppArgs_mkAppN, hargs, List.nil_append, hctx]
      exact hr'
    · have h2 := List.all_eq_true.mp h1 _ hprof
      have h3 := List.all_eq_true.mp h2 pw (hpre.subset hpw)
      exact holds_of_pwAt (profAt_of_lvAt hlv hlen) (beq_iff_eq.mp h3)
  · cases h1

theorem sitesOkL_of_headRegimeL {M : Model V env} (hL : LawsCore M) (hN : NatBasis env)
    {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann}
    {Sl : List CId} (hchk : CheckSansKS p env κ lpsOf ann Sl)
    (hH : HeadRegimeL p env κ lpsOf ann (· ∈ Sl))
    (hLT : letTypedCheckB p env κ lpsOf ann Sl = true) :
    SitesOkL M p κ lpsOf ann (· ∈ Sl) := by
  intro c ls t e hS hOk hrp φ hlv s hs ρ hρ
  have hpair := runPair_mem_of_sansKS hchk hS hrp
  have hlen : ls.length = (lpsOf c).length := by
    have hlvls := beq_iff_eq.mp (List.all_eq_true.mp (hchk "lvls" (Sl.all (lvlsB p lpsOf))
      (by simp [checkParts, checkPartsWith]) (by decide)) c hS)
    exact hOk.1.trans hlvls
  have hP := profileOf_mem_okProfiles hOk
  have hPne : (okProfiles p ann c).isEmpty = false := by
    cases hq : okProfiles p ann c with
    | nil => rw [hq] at hP; simp at hP
    | cons _ _ => rfl
  have hlt1 := List.all_eq_true.mp hLT c hS
  simp only [letTypedCheck1, hPne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hlt1
  have hltPair := List.all_eq_true.mp hlt1.2 (t, e) hpair
  have hltS := letTypedSitesP_sound hL hN (KTab.get_of env) (profAt_of_lvAt hlv hlen)
    strBasis_of_strBasisPB hltPair
  obtain ⟨hgc, hg⟩ := graded_sites_ctxL M t (okProfiles p ann c) [] e hP
    (fun ρ' _ => ⟨by simp [GradedCtx], runPair_graded M M.graded hrp φ ρ'⟩)
    (fun site hsm hpr hng => (hltS site hsm hpr).2 hng) s hs ρ hρ
  simp only [GradedBy] at hg
  obtain ⟨hgf, -, r, A, F, X, B, hF, hX, hmem, hXA, -⟩ := hg
  obtain ⟨v, A', B', hv, hFv⟩ :=
    head_posG M M.defn_value M.graded (hH c ls t e hS hOk hrp φ hlv s hs) hρ hgc hF hgf
  have hr : r ≠ 0 := by
    rintro rfl
    exact not_pt_mem_piR_pos hv (eq_pt_of_mem_piR_zero hmem ▸ hFv)
  exact ⟨F, X, r, A, B, hF, hX, hr, hmem, hXA⟩

end WalkL

/-! ## Building `Runs` from `TermCorrL` (`runs_of_corrL`) -/

section RunsL

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {M : Model V env}

/-- What strict mode asks of a Route M run term's `let`s (`IxCC.Ground.StrictLetsL`); nothing when
lax. -/
def StrictLetsOkL (env : KEnv) (strict : Bool) (t : Term) (e : KExpr) : Prop :=
  strict = true → (∀ v ∈ strictDeadsL t e, deadInertB v = true) ∧
    ∀ A ∈ strictCloDomsL t e, ∃ ci ∈ env.consts, ci.toConstantVal.type = A

theorem StrictLetsOkL.sub {strict : Bool} {t t' : Term} {e e' : KExpr}
    (h : StrictLetsOkL env strict t e) (hd : ∀ v ∈ strictDeadsL t' e', v ∈ strictDeadsL t e)
    (hc : ∀ A ∈ strictCloDomsL t' e', A ∈ strictCloDomsL t e) : StrictLetsOkL env strict t' e' :=
  fun hs => ⟨fun v hv => (h hs).1 v (hd v hv), fun A hA => (h hs).2 A (hc A hA)⟩

theorem mem_append4 {α : Type _} {a b c d l : List α} {x : α} (h : x ∈ l) :
    x ∈ a ++ (b ++ (c ++ (d ++ l))) :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h)))

/-- Route M's construction of `RunsS`, strict where the `let`s meet `StrictLetsOkL`. -/
theorem runs_of_corrLS {strict : Bool} {κ : CId → KKey} {lps : List Nat} {ls : Levels} {φ : LevelParam → Nat}
    {Ok' : CId → Levels → Prop} {σ : Sig} {t : Term} {e : KExpr} (hc : TermCorrL κ lps σ t e) :
    ∀ {P : List IxCC.Src.Profile} {Γ : List KExpr}, IxCC.Src.profileOf ls ∈ P →
      DenotesIn M φ Γ e →
      (∀ s ∈ evalSitesL ls Γ t e, SiteOk M φ s.1 s.2.1 s.2.2) →
      (∀ d us, (d, us) ∈ evalConsts ls t → Ok' d (us.map (IxCC.Src.evalUniv ls))) →
      (∀ A ∈ witDomsL t e, ∃ ci ∈ env.consts, ci.toConstantVal.type = A) →
      (∀ site ∈ letTypedSitesP P Γ t e, IxCC.Src.profileOf ls ∈ site.profs →
        DenotesIn M φ site.ctx site.expr) →
      StrictLetsOkL env strict t e →
      RunsS strict M κ Ok' lps ls φ σ Γ t e := by
  induction hc with
  | var h => intro _ _ _ _ _ _ _ _ _; exact .var h
  | sort hu => intro _ _ _ _ _ _ _ _ _; exact .sort hu
  | const hlen hu =>
    intro _ _ _ hd _ hok _ _ _
    exact .const (.const hlen hu) (hok _ _ (by simp [evalConsts])) hd
  | @app σ f a m r f' a' hf ha ihf iha =>
    intro P Γ hP hd hs hok hw hlt hst
    refine .appDen
      (ihf hP (denotesIn_app_left hd)
        (fun s h => hs s (by simp [evalSitesL, h]))
        (fun d us h => hok d us (by simp [evalConsts, h]))
        (fun A h => hw A (by simp [witDomsL, h]))
        (fun site hsm => hlt site (by simp only [letTypedSitesP, List.mem_append]; exact Or.inl hsm))
        (hst.sub (fun v h => List.mem_append_left _ h) (fun A h => List.mem_append_left _ h)))
      (fun hr => by
        obtain ⟨hP', hne⟩ := mem_filter_irr (r := r) hP (by simp [hr])
        exact iha hP' (denotesIn_app_right hd)
          (fun s h => hs s (by simp [evalSitesL, hr, h]))
          (fun d us h => hok d us (by simp [evalConsts, hr, h]))
          (fun A h => hw A (by simp [witDomsL, h]))
          (fun site hsm => hlt site (by
            simp only [letTypedSitesP, List.mem_append, hne, Bool.false_eq_true, ↓reduceIte]
            exact Or.inr hsm))
          (hst.sub (fun v h => List.mem_append_right _ h) (fun A h => List.mem_append_right _ h)))
      (fun _ => denotesIn_app_right hd)
      (hs (Γ, f', a') (by simp [evalSitesL]))
  | @lam σ b d body d' body' mb _ _ _ ihb =>
    intro P Γ hP hd hs hok hw hlt hst
    exact .lamDen
      (ihb hP (denotesIn_lam_body hd)
        (fun s h => hs s (by simpa [evalSitesL] using h))
        (fun d us h => hok d us (by simpa [evalConsts] using h))
        (fun A h => hw A (by simpa [witDomsL] using h))
        (fun site hsm => hlt site (by simpa [letTypedSitesP] using hsm))
        (hst.sub (fun v h => h) (fun A h => h))) hd
  | pi _ _ => intro _ _ _ hd _ _ _ _ _; exact .piDen hd
  | @proj σ s i e e' _ ih =>
    intro P Γ hP hd hs hok hw hlt hst
    exact .proj
      (ih hP (denotesIn_proj hd)
        (fun s h => hs s (by simpa [evalSitesL] using h))
        (fun d us h => hok d us (by simpa [evalConsts] using h))
        (fun A h => hw A (by simpa [witDomsL] using h))
        (fun site hsm => hlt site (by simpa [letTypedSitesP] using hsm))
        (hst.sub (fun v h => h) (fun A h => h))) hd
  | natLit => intro _ _ _ hd _ _ _ _ _; exact .natLit hd
  | strLit => intro _ _ _ hd _ _ _ _ _; exact .strLit hd
  | @letLive σ nonDep m r ty v b e v' hz hsub _ _ ihv ihb =>
    intro P Γ hP hd hs hok hw hlt hst
    have hdv : DenotesIn M φ Γ v' := denotesIn_of_subAt0 (subAt0_of_check hsub) hd
    have hrb := ihb hP hd
      (fun s h => hs s (by simp [evalSitesL, h]))
      (fun d us h => hok d us (by simp [evalConsts, h]))
      (fun A h => hw A (by simp [witDomsL, h]))
      (fun site hsm => hlt site (by
        simp only [letTypedSitesP, List.mem_append]
        exact Or.inr (Or.inr (Or.inr (Or.inr hsm)))))
      (hst.sub (fun v h => mem_append4 h) (fun A h => mem_append4 h))
    cases hr : r.irrAt ls with
    | false =>
      obtain ⟨hP', hne⟩ := mem_filter_irr (r := r) hP (by simp [hr])
      refine .letRel hr hz (ihv hP' hdv
        (fun s h => hs s (by simp [evalSitesL, hz, hr, hsub, h]))
        (fun d us h => hok d us (by simp [evalConsts, hr, h]))
        (fun A h => hw A (by simp [witDomsL, hz, hsub, h]))
        (fun site hsm => hlt site (by
          simp only [letTypedSitesP, List.mem_append, hz, hsub, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, hne]
          exact Or.inl hsm))
        (hst.sub (fun v h => by simp [strictDeadsL, hz, hsub, h])
          (fun A h => by simp [strictCloDomsL, hz, hsub, h]))) hrb
    | true => exact .letIrrDen hr hz hdv hrb
  | @letDead σ nonDep m r ty v b e hz _ ihb =>
    intro P Γ hP hd hs hok hw hlt hst
    exact .letDead hz (ihb hP hd
      (fun s h => hs s (by simp [evalSitesL, hz, h]))
      (fun d us h => hok d us (by simp [evalConsts, h]))
      (fun A h => hw A (by simp [witDomsL, h]))
      (fun site hsm => hlt site (by
        simp only [letTypedSitesP, List.mem_append]
        exact Or.inr (Or.inr (Or.inr (Or.inr hsm)))))
      (hst.sub (fun v h => mem_append4 h) (fun A h => mem_append4 h)))
      (fun hS hr => (hst hS).1 v (by simp [strictDeadsL, hz, alwaysIrr_false hr]))
  | @letClo σ nonDep m r ty v bz d body A b' v' mb hz hsub0 hcl _ _ ihv ihlam =>
    intro P Γ hP hd hs hok hw hlt hst
    have hsite : cloSite? (.lam bz d body) (.lam A b' mb) = some (A, v'.liftLooseBVars 1 0) := by
      simp [cloSite?, hz, hsub0, cloShapeB, hcl]
    have hsub := subAt0_of_check hcl
    have hdv : DenotesIn M φ (A :: Γ) (v'.liftLooseBVars 1 0) :=
      denotesIn_of_subAt0 hsub (denotesIn_lam_body hd)
    have hlam := ihlam hP hd
      (fun s h => hs s (by simp only [evalSitesL, List.mem_append]; exact Or.inr (Or.inr (Or.inr (Or.inr h)))))
      (fun d us h => hok d us (by simp only [evalConsts, List.mem_append]; exact Or.inr (by simpa [evalConsts] using h)))
      (fun A h => hw A (by simp only [witDomsL, List.mem_append]; exact Or.inr (Or.inr (Or.inr (Or.inr h)))))
      (fun site hsm => hlt site (by
        simp only [letTypedSitesP, List.mem_append]
        exact Or.inr (Or.inr (Or.inr (Or.inr hsm)))))
      (hst.sub (fun v h => mem_append4 h) (fun A h => mem_append4 h))
    refine .letCloDen hsub (fun hr => by
      obtain ⟨hP', hne⟩ := mem_filter_irr (r := r) hP (by simp [hr])
      exact ihv hP' hdv
        (fun s h => hs s (by simp [evalSitesL, hsite, hr, h]))
        (fun d us h => hok d us (by simp [evalConsts, hr, h]))
        (fun A h => hw A (by simp [witDomsL, hsite, h]))
        (fun site hsm => hlt site (by
          simp only [letTypedSitesP, List.mem_append, hsite, Bool.false_eq_true, ↓reduceIte, hne]
          exact Or.inr (Or.inl hsm)))
          (hst.sub (fun v h => by simp [strictDeadsL, hsite, h])
            (fun A h => by simp [strictCloDomsL, hsite, h]))) hlam
      (fun hS hr ρ _ => by
        obtain ⟨ci, hci, hty⟩ := (hst hS).2 A (by simp [strictCloDomsL, hsite, alwaysIrr_false hr])
        obtain ⟨T, hT, hmem⟩ := M.mem ci hci φ ρ
        rw [hty] at hT
        exact ⟨T, _, hT, hmem⟩)
  | @letWit σ nonDep m r ty v b e v' Δ hz hws _ _ ihv ihb =>
    intro P Γ hP hd hs hok hw hlt hst
    obtain ⟨_, _, _, _, _, hu, _⟩ := witSite?_spec hws
    have hdv : DenotesIn M φ (Δ.reverse ++ Γ) (v'.liftLooseBVars Δ.length 0) := denotesIn_under hu hd
    have hext := ctxExt_of_wits (M := M) (φ := φ) (Δ := Δ) (Γ := Γ)
      (fun A h => hw A (by simp [witDomsL, hws, h]))
    have hrb := ihb hP hd
      (fun s h => hs s (by simp only [evalSitesL, List.mem_append]; exact Or.inr (Or.inr (Or.inr (Or.inr h)))))
      (fun d us h => hok d us (by simp [evalConsts, h]))
      (fun A h => hw A (by simp only [witDomsL, List.mem_append]; exact Or.inr (Or.inr (Or.inr (Or.inr h)))))
      (fun site hsm => hlt site (by
        simp only [letTypedSitesP, List.mem_append]
        exact Or.inr (Or.inr (Or.inr (Or.inr hsm)))))
      (hst.sub (fun v h => mem_append4 h) (fun A h => mem_append4 h))
    refine .letWitDen hz hext (fun hr => by
      obtain ⟨hP', hne⟩ := mem_filter_irr (r := r) hP (by simp [hr])
      exact ihv hP' hdv
        (fun s h => hs s (by simp [evalSitesL, hws, hr, h]))
        (fun d us h => hok d us (by simp [evalConsts, hr, h]))
        (fun A h => hw A (by simp [witDomsL, hws, h]))
        (fun site hsm => hlt site (by
          simp only [letTypedSitesP, List.mem_append, hws, Bool.false_eq_true, ↓reduceIte, hne]
          exact Or.inr (Or.inr (Or.inl hsm))))
          (hst.sub (fun v h => by simp [strictDeadsL, hws, h])
            (fun A h => by simp [strictCloDomsL, hws, h])))
      (fun _ => hdv) hrb
  | @letTyped σ nonDep m r ty v b e v' hz hsub hclo hwit _ _ ihv ihb =>
    intro P Γ hP hd hs hok hw hlt hst
    have hltS : letTypedSite? b e = some v' := letTypedSite?_of hz hsub hclo hwit
    have hHere : (⟨Γ, v', P, !(P.filter fun prof => !r.irrP prof).isEmpty⟩ : LetTypedSite) ∈
        letTypedSitesP P Γ (.letE nonDep m r ty v b) e := by
      simp [letTypedSitesP, hltS]
    have hdv : DenotesIn M φ Γ v' := hlt _ hHere hP
    have hrb := ihb hP hd
      (fun s h => hs s (by simp only [evalSitesL, List.mem_append]; exact Or.inr (Or.inr (Or.inr (Or.inr h)))))
      (fun d us h => hok d us (by simp [evalConsts, h]))
      (fun A h => hw A (by simp only [witDomsL, List.mem_append]; exact Or.inr (Or.inr (Or.inr (Or.inr h)))))
      (fun site hsm => hlt site (by
        simp only [letTypedSitesP, List.mem_append]
        exact Or.inr (Or.inr (Or.inr (Or.inr hsm)))))
      (hst.sub (fun v h => mem_append4 h) (fun A h => mem_append4 h))
    cases hr : r.irrAt ls with
    | false =>
      obtain ⟨hP', hne⟩ := mem_filter_irr (r := r) hP (by simp [hr])
      refine .letRel hr hz (ihv hP' hdv
        (fun s h => hs s (by simp [evalSitesL, hltS, hr, h]))
        (fun d us h => hok d us (by simp [evalConsts, hr, h]))
        (fun A h => hw A (by simp [witDomsL, hltS, h]))
        (fun site hsm => hlt site (by
          simp only [letTypedSitesP, List.mem_append, hltS, List.mem_cons, hne,
            Bool.false_eq_true, ↓reduceIte]
          exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr hsm))))))
        (hst.sub (fun v h => by simp [strictDeadsL, hltS, h])
          (fun A h => by simp [strictCloDomsL, hltS, h]))) hrb
    | true => exact .letIrrDen hr hz hdv hrb

/-- `runs_of_corrLS` lax: nothing asked of the `let`s. -/
theorem runs_of_corrL {κ : CId → KKey} {lps : List Nat} {ls : Levels} {φ : LevelParam → Nat}
    {Ok' : CId → Levels → Prop} {σ : Sig} {t : Term} {e : KExpr} (hc : TermCorrL κ lps σ t e) :
    ∀ {P : List IxCC.Src.Profile} {Γ : List KExpr}, IxCC.Src.profileOf ls ∈ P →
      DenotesIn M φ Γ e →
      (∀ s ∈ evalSitesL ls Γ t e, SiteOk M φ s.1 s.2.1 s.2.2) →
      (∀ d us, (d, us) ∈ evalConsts ls t → Ok' d (us.map (IxCC.Src.evalUniv ls))) →
      (∀ A ∈ witDomsL t e, ∃ ci ∈ env.consts, ci.toConstantVal.type = A) →
      (∀ site ∈ letTypedSitesP P Γ t e, IxCC.Src.profileOf ls ∈ site.profs →
        DenotesIn M φ site.ctx site.expr) →
      Runs M κ Ok' lps ls φ σ Γ t e :=
  fun hP hd hs hok hw hlt => runs_of_corrLS hc hP hd hs hok hw hlt (fun h => nomatch h)

end RunsL

/-! ## Route M widened BigNat/Array grounding check (`groundCheckBigNatL`, `allPK_of_checkArrL`) -/

/-- **Route M widened BigNat/Array grounding conjuncts**: `checkPartsBigNatCoreL` plus `"array"`
(`arrayB`), `"limb"` (`limbB`) and `"letTyped"` (`letTypedCheckB`). -/
def checkPartsBigNatL (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) (arrAux : ArrayAuxKeys)
    (limbAux : LimbAuxKeys) : List (String × Bool) :=
  checkPartsBigNatCoreL p env κ lpsOf ann Sl ++
  [ ("array", arrayB p env κ lpsOf Sl arrAux),
    ("limb", limbB p env κ lpsOf Sl limbAux),
    ("letTyped", letTypedCheckB p env κ lpsOf ann Sl) ]

/-- **Route M widened BigNat/Array grounding check**: `checkPartsBigNatL` plus `punitSortB`. -/
def groundCheckBigNatL (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) (arrAux : ArrayAuxKeys)
    (limbAux : LimbAuxKeys) : Bool :=
  (checkPartsBigNatL p env κ lpsOf ann Sl arrAux limbAux).all (·.2) &&
    Sl.all (punitSortB p env κ)

section BigNatLCheck

variable {p : Program} {env : KEnv} {κ : CId → KKey} {lpsOf : CId → List Nat}
  {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {arrAux : ArrayAuxKeys} {limbAux : LimbAuxKeys}

private theorem letWit_of_letWitL {c : CId} (h : letWitLB p env κ c = true) :
    letWitB p env κ c = true := by
  unfold letWitLB at h
  unfold letWitB
  cases hr : p.table.resolveOf c with
  | some r =>
    rw [hr] at h
    cases r with
    | eqn thm body =>
      dsimp only at h ⊢
      cases hd : eqnData? env (κ c) (κ thm) with
      | none => simp [hd] at h
      | some d =>
        simp only [hd, List.all_eq_true] at h ⊢
        exact fun A hA => h A (witDoms_sub_witDomsL body d.body hA)
    | _ => rfl
  | none =>
    rw [hr] at h
    cases hdecl : p.decl? c with
    | none => rfl
    | some d =>
      rw [hdecl] at h
      cases d with
      | defn k s lvls ty v =>
        cases k <;> cases s <;> try rfl
        cases hf : env.find? (κ c) with
        | none => rfl
        | some ci =>
          rw [hf] at h
          cases ci with
          | defnInfo cv val hint =>
            simp only [List.all_eq_true] at h ⊢
            exact fun A hA => h A (witDoms_sub_witDomsL v val hA)
          | _ => rfl
      | _ => rfl

theorem letWitL_of_checkBigNatL
    (h : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true) :
    ∀ c, c ∈ Sl → letWitLB p env κ c = true := by
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  have hmWP : ("letWit", Sl.all (letWitB p env κ)) ∈ checkPartsWP p env κ lpsOf ann Sl :=
    mem_checkPartsWP (by simp [checkParts, checkPartsWith]) (by decide)
  have hm : ("letWitL", Sl.all (letWitLB p env κ)) ∈
      checkPartsBigNatL p env κ lpsOf ann Sl arrAux limbAux :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hmWP, by simp⟩))
  exact List.all_eq_true.mp (List.all_eq_true.mp h1 _ hm)

theorem sansKS_of_checkBigNatL
    (h : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true) :
    CheckSansKS p env κ lpsOf ann Sl := by
  intro name b hm hn
  by_cases hlw : name = "letWit"
  · subst hlw
    have hb : b = Sl.all (letWitB p env κ) := by
      simp [checkParts, checkPartsWith] at hm
      exact hm
    subst hb
    exact List.all_eq_true.mpr fun c hc => letWit_of_letWitL (letWitL_of_checkBigNatL h c hc)
  · have h1 := (Bool.and_eq_true _ _ ▸ h).1
    obtain ⟨hn1, hn2, hn3, hn4, hn5, hn6, hn7⟩ := hn
    have hneW : name ≠ "word" := by
      intro heq; subst heq; simp [checkParts, checkPartsWith] at hm
    have hneCS : name ≠ "caseShapeP" := by
      intro heq; subst heq; simp [checkParts, checkPartsWith] at hm
    have hmWP := mem_checkPartsWP hm ⟨hn1, hn2, hn3⟩
    have hmL : (name, b) ∈ checkPartsBigNatL p env κ lpsOf ann Sl arrAux limbAux :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(name, b), hmWP,
        by simp [hneW, hneCS, hn4, hn5, hn6, hn7, hlw]⟩))
    exact List.all_eq_true.mp h1 _ hmL

theorem letTyped_of_checkBigNatL
    (h : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true) :
    letTypedCheckB p env κ lpsOf ann Sl = true := by
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  exact List.all_eq_true.mp h1 ("letTyped", letTypedCheckB p env κ lpsOf ann Sl)
    (List.mem_append_right _ (by simp))

theorem eqnCorrLet_of_checkBigNatL
    (h : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true) :
    ∀ c, c ∈ Sl → eqnCorrLetB p env κ lpsOf c = true := by
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  have hmWP : ("eqnCorr", Sl.all (eqnCorrB p env κ lpsOf)) ∈ checkPartsWP p env κ lpsOf ann Sl :=
    mem_checkPartsWP (by simp [checkParts, checkPartsWith]) (by decide)
  have hm : ("eqnCorrLet", Sl.all (eqnCorrLetB p env κ lpsOf)) ∈
      checkPartsBigNatL p env κ lpsOf ann Sl arrAux limbAux :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hmWP, by simp⟩))
  exact List.all_eq_true.mp (List.all_eq_true.mp h1 _ hm)

theorem valueCorrLet_of_checkBigNatL
    (h : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true) :
    ∀ c, c ∈ Sl → valueCorrLetB p env κ lpsOf c = true := by
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  have hmWP : ("valueCorr", Sl.all (valueCorrB p env κ lpsOf)) ∈
      checkPartsWP p env κ lpsOf ann Sl :=
    mem_checkPartsWP (by simp [checkParts, checkPartsWith]) (by decide)
  have hm : ("valueCorrLet", Sl.all (valueCorrLetB p env κ lpsOf)) ∈
      checkPartsBigNatL p env κ lpsOf ann Sl arrAux limbAux :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hmWP, by simp⟩))
  exact List.all_eq_true.mp (List.all_eq_true.mp h1 _ hm)

theorem wordOnly_of_checkBigNatL
    (h : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true) :
    wordBOnly p env κ lpsOf Sl = true := by
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  have hmWP : ("word", wordB p env κ lpsOf Sl) ∈ checkPartsWP p env κ lpsOf ann Sl :=
    List.mem_map.mpr ⟨("word", wordB p env κ lpsOf Sl),
      List.mem_map.mpr ⟨("noWord", Sl.all (noWordB p)), by simp [checkParts, checkPartsWith],
        by simp⟩, by simp⟩
  have hm : ("wordOnly", wordBOnly p env κ lpsOf Sl) ∈
      checkPartsBigNatL p env κ lpsOf ann Sl arrAux limbAux :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hmWP, by simp⟩))
  exact List.all_eq_true.mp h1 _ hm

theorem strLits_of_checkBigNatL
    (h : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true) :
    strLitsB p env κ lpsOf Sl = true := by
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  have hmWP : ("strs", noE9StrsB p Sl) ∈ checkPartsWP p env κ lpsOf ann Sl :=
    mem_checkPartsWP (by simp [checkParts, checkPartsWith]) (by decide)
  have hm : ("strLits", strLitsB p env κ lpsOf Sl) ∈
      checkPartsBigNatL p env κ lpsOf ann Sl arrAux limbAux :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hmWP, by simp⟩))
  exact List.all_eq_true.mp h1 _ hm

theorem array_of_checkBigNatL
    (h : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true) :
    arrayB p env κ lpsOf Sl arrAux = true := by
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  exact List.all_eq_true.mp h1 ("array", arrayB p env κ lpsOf Sl arrAux)
    (List.mem_append_right _ (by simp))

theorem limb_of_checkBigNatL
    (h : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true) :
    limbB p env κ lpsOf Sl limbAux = true := by
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  exact List.all_eq_true.mp h1 ("limb", limbB p env κ lpsOf Sl limbAux)
    (List.mem_append_right _ (by simp))

theorem listCtors_of_checkBigNatL
    (h : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true) :
    listCtorsB env = true := by
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  have hm : ("listCtors", listCtorsPB env) ∈
      checkPartsBigNatL p env κ lpsOf ann Sl arrAux limbAux :=
    List.mem_append_left _ (List.mem_append_right _ (by simp))
  exact List.all_eq_true.mp h1 _ hm

theorem caseRecP_of_checkBigNatL
    (h : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true) :
    ∀ c, c ∈ Sl → caseRecPB p env κ ann Sl c = true := by
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  have hmWP : ("caseRecP", Sl.all (caseRecPB p env κ ann Sl)) ∈ checkPartsWP p env κ lpsOf ann Sl :=
    List.mem_map.mpr ⟨("caseRec", Sl.all (caseRecB p env κ)),
      List.mem_map.mpr ⟨("caseRec", Sl.all (caseRecB p env κ)),
        by simp [checkParts, checkPartsWith],
        by simp⟩, by simp⟩
  have hm : ("caseRecP", Sl.all (caseRecPB p env κ ann Sl)) ∈
      checkPartsBigNatL p env κ lpsOf ann Sl arrAux limbAux :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hmWP, by simp⟩))
  exact List.all_eq_true.mp (List.all_eq_true.mp h1 _ hm)

theorem caseShapeOkP_of_checkBigNatL
    (h : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true) :
    ∀ c, c ∈ Sl → caseShapeOkPB p env κ ann c = true := by
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  have hmWP : ("caseShapeP", Sl.all (caseShapePB p env κ)) ∈ checkPartsWP p env κ lpsOf ann Sl :=
    List.mem_map.mpr ⟨("caseShape", Sl.all (caseShapeB p env κ)),
      List.mem_map.mpr ⟨("caseShape", Sl.all (caseShapeB p env κ)),
        by simp [checkParts, checkPartsWith], by simp⟩, by simp⟩
  have hm : ("caseShapeOkP", Sl.all (caseShapeOkPPB p env κ ann)) ∈
      checkPartsBigNatL p env κ lpsOf ann Sl arrAux limbAux :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hmWP, by simp⟩))
  exact List.all_eq_true.mp (List.all_eq_true.mp h1 _ hm)

theorem caseProgOkP_of_checkBigNatL
    (h : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true) :
    ∀ c, c ∈ Sl → caseProgOkPB p env κ ann Sl c = true := by
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  have hmWP : ("caseProg", Sl.all (caseProgOkB p env κ Sl)) ∈
      checkPartsWP p env κ lpsOf ann Sl :=
    mem_checkPartsWP (by simp [checkParts, checkPartsWith]) (by decide)
  have hm : ("caseProgOkP", Sl.all (caseProgOkPPB p env κ ann Sl)) ∈
      checkPartsBigNatL p env κ lpsOf ann Sl arrAux limbAux :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hmWP, by simp⟩))
  exact List.all_eq_true.mp (List.all_eq_true.mp h1 _ hm)

theorem caseRecK_of_checkBigNatL
    (h : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true) :
    CaseRecK (KindsP p) p env κ (· ∈ Sl) := by
  intro c r hc hr
  have h0 := caseRecP_of_checkBigNatL h c hc
  simp only [caseRecPB, hr, Bool.and_eq_true] at h0
  obtain ⟨h1, h2⟩ := h0
  refine ⟨?_, ?_⟩
  · split at h1
    · rename_i hk; exact .inl hk
    · rename_i hk; exact .inr (.inl hk)
    · rename_i w srcs hk
      exact .inr (.inr ⟨w, by rw [hk, srcs_nil_of_punit h1]⟩)
    · cases h1
  · split at h2
    · rename_i ci hf; exact ⟨ci, hf, of_decide_eq_true h2⟩
    · cases h2

theorem caseFactsReadOkP_of_checkBigNatL
    (h : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true) :
    ∀ c r, c ∈ Sl → (constClass ann c).isSome = true → p.table.resolveOf c = some (.case r) →
      p.table.recKindOf r ≠ some .empty →
      ∃ sh, caseShape? env (κ c) (κ r) = some sh ∧
        CaseStoredWith (fun _ _ => True) env (κ c) (κ r) sh ∧
        CaseProg p κ (· ∈ Sl) r sh := by
  intro c r hc hcls hr hk
  have hnone : (constClass ann c).isNone = false := by
    cases hcc : constClass ann c with
    | none => simp [hcc] at hcls
    | some _ => rfl
  have h1 := caseShapeOkP_of_checkBigNatL h c hc
  simp only [caseShapeOkPB, hnone, Bool.false_or] at h1
  have h2 := caseProgOkP_of_checkBigNatL h c hc
  simp only [caseProgOkPB, hnone, Bool.false_or] at h2
  obtain ⟨sh, hsh, hst⟩ : ∃ sh, caseShape? env (κ c) (κ r) = some sh ∧
      CaseStoredWith (fun _ _ => True) env (κ c) (κ r) sh := by
    simp only [caseShapePB, hr] at h1
    split at h1
    · rename_i he; exact absurd he hk
    · split at h1
      · rename_i sh hsh
        exact ⟨sh, hsh, caseStoredWith_of_check (fun _ => trivial) h1⟩
      · cases h1
    · split at h1
      · rename_i sh hsh
        exact ⟨sh, hsh, CaseStoredWith.mono (fun _ _ _ => trivial) (caseStored_of_check h1)⟩
      · cases h1
  refine ⟨sh, hsh, hst, ?_⟩
  simp only [caseProgOkB, hr, hsh] at h2
  exact caseProg_of_check h2

theorem punitPropFacts_of_checkBigNatL
    (h : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true) :
    PUnitPropFacts p env κ (· ∈ Sl) := by
  intro c r w srcs hc hr hk
  have hrec := caseRecP_of_checkBigNatL h c hc
  simp only [caseRecPB, hr, hk, Bool.and_eq_true] at hrec
  have hpu : punitShapeB p env κ ann Sl c r w srcs = true := hrec.1
  have hps := List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ h).2 c hc
  simp only [punitSortB, hr, hk] at hps
  cases hsh : caseShape? env (κ c) (κ r) with
  | none => rw [hsh] at hps; cases hps
  | some sh =>
    simp only [hsh] at hps
    cases hfd : env.find? sh.ind with
    | none => rw [hfd] at hps; cases hps
    | some ciD =>
      simp only [hfd] at hps
      cases ciD with
      | indInfo cvD caps =>
        simp only at hps
        cases htyD : cvD.type with
        | sort s =>
          have hcl := List.all_eq_true.mp hpu
          cases hdr : p.decl? r with
          | none =>
            have hf := hcl ("recrDecl", false) (by simp [punitClauses, hsh, hdr])
            cases hf
          | some dr =>
            cases dr with
            | recr sf kk lvls np nmot nmin ni ind rules ty =>
              have hnp : (np == 0 && sh.nP == 0) = true :=
                hcl ("np", np == 0 && sh.nP == 0) (by simp [punitClauses, hsh, hdr])
              have hnP0 : sh.nP = 0 := by
                simp only [Bool.and_eq_true, beq_iff_eq] at hnp
                exact hnp.2
              have hct : (sh.ctors.map (·.nF) == [0]) = true :=
                hcl ("oneCtorNoField", sh.ctors.map (·.nF) == [0]) (by simp [punitClauses, hsh, hdr])
              have hct' : sh.ctors.map (·.nF) = [0] := beq_iff_eq.mp hct
              have hctors : ∃ cs, sh.ctors = [cs] ∧ cs.nF = 0 := by
                cases hcs : sh.ctors with
                | nil => rw [hcs] at hct'; cases hct'
                | cons cs rest =>
                  rw [hcs] at hct'
                  cases rest with
                  | nil =>
                    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hct'
                    exact ⟨cs, rfl, hct'⟩
                  | cons _ _ => simp at hct'
              have hfam : famSort? env sh.ind = some (cvD.levelParams, s) := by
                simp [famSort?, hfd, htyD, finalSort]
              have hw := hcl ("w", pwNamed sh.lps w ==
                  some (Level.zeronessOf (Level.subst cvD.levelParams sh.indLevels s))) (by
                simp [punitClauses, hsh, hdr, hfam])
              exact ⟨sh, rfl, ⟨hnP0, hctors, ⟨cvD, caps, s, hfd, htyD, beq_iff_eq.mp hw⟩⟩⟩
            | _ =>
              have hf := hcl ("recrDecl", false) (by simp [punitClauses, hsh, hdr])
              cases hf
        | _ => rw [htyD] at hps; cases hps
      | _ => cases hps

end BigNatLCheck

/-! ## `AllP` over `Ix.Kernel.Model` with Route M (`allPK_of_checkBigNatL`, `allPK_of_checkArrL`) -/

section AllPL

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {M : Model V env}

private theorem runs_of_checkBigNatL (hL : LawsCore M) {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    {arrAux : ArrayAuxKeys} {limbAux : LimbAuxKeys} {Inst : List (CId × Levels)}
    (hchk : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true)
    (hT : SitesOkL M p κ lpsOf ann (· ∈ Sl)) (hI : InstClosed p Inst)
    {c : CId} {ls : Levels} {t : Term} {e : KExpr} {φ : LevelParam → Nat}
    (hc : c ∈ Sl) (hOk : OkIn p ann Inst c ls) (hrp : RunPair p env κ c t e)
    (hlv : LvAt φ (lpsOf c) ls) :
    Runs M κ (OkIn p ann Inst) (lpsOf c) ls φ [] [] t e := by
  have hsans := sansKS_of_checkBigNatL hchk
  obtain ⟨hfaith, hN, heqnSh, hokCl⟩ :=
    coreFacts_of_sansKS hsans (wordFactsOnly_of_check (wordOnly_of_checkBigNatL hchk))
      (caseRecK_of_checkBigNatL hchk)
  have hpair := runPair_mem_of_sansKS hsans hc hrp
  have hlen : ls.length = (lpsOf c).length := hOk.1.1.trans (hfaith.lvls c hc)
  have hP := profileOf_mem_okProfiles hOk.1
  have hPne : (okProfiles p ann c).isEmpty = false := by
    cases hq : okProfiles p ann c with
    | nil => rw [hq] at hP; simp at hP
    | cons _ _ => rfl
  have hlt1 := List.all_eq_true.mp (letTyped_of_checkBigNatL hchk) c hc
  simp only [letTypedCheck1, hPne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hlt1
  have hltS := letTypedSitesP_sound hL hN (KTab.get_of env) (profAt_of_lvAt hlv hlen)
    strBasis_of_strBasisPB (List.all_eq_true.mp hlt1.2 (t, e) hpair)
  have hcorr : TermCorrL κ (lpsOf c) [] t e := by
    cases hrp with
    | value hr hd hf =>
      have h1 := valueCorrLet_of_checkBigNatL hchk c hc
      simp only [valueCorrLetB, hr, hd, hf] at h1
      exact termCorrL_of_check _ _ _ h1
    | eqn hr hsh =>
      obtain ⟨d, hd, hsh', _⟩ := heqnSh c _ _ hc hr
      have h1 := eqnCorrLet_of_checkBigNatL hchk c hc
      simp only [eqnCorrLetB, hr, hd] at h1
      rw [eqnShape_body hsh hsh']
      exact termCorrL_of_check _ _ _ h1
  have hden : DenotesIn M φ [] e := by
    intro ρ _
    cases hrp with
    | value _ _ hf => exact ⟨_, hL.defn_value _ _ _ (find_mem hf) φ ρ⟩
    | eqn _ hsh => exact ⟨_, eqn_den M hsh φ ρ⟩
  have hrt : t ∈ runTerms p c := by
    cases hrp with
    | value hr hd _ => simp [runTerms, hr, hd]
    | eqn hr _ => simp [runTerms, hr]
  have hwit : ∀ A ∈ witDomsL t e, ∃ ci ∈ env.consts, ci.toConstantVal.type = A := by
    intro A hA
    have h1 := letWitL_of_checkBigNatL hchk c hc
    cases hrp with
    | value hr hd hf =>
      simp only [letWitLB, hr, hd, hf] at h1
      exact witness_of_check (List.all_eq_true.mp h1 A hA)
    | eqn hr hsh =>
      obtain ⟨d, hd, hsh', _⟩ := heqnSh c _ _ hc hr
      simp only [letWitLB, hr, hd] at h1
      rw [eqnShape_body hsh hsh'] at hA
      exact witness_of_check (List.all_eq_true.mp h1 A hA)
  exact runs_of_corrL hcorr hP hden
    (fun s hs => hT c ls t e hc hOk.1 hrp φ hlv s hs)
    (fun d us hmem => ⟨hokCl c ls hc hOk.1 t hrt d us hmem, hI c ls hOk.2 t (by simp [hrt]) d us hmem⟩)
    hwit (fun site hsm hpr => (hltS site hsm hpr).1)

/-- **`AllP` over `Ix.Kernel.Model` with F6w + F6a (`Array`) + F6l (`LimbOps`) + Route M `letTyped`.** -/
theorem allPK_of_checkBigNatL {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {arrAux : ArrayAuxKeys}
    {limbAux : LimbAuxKeys} {seeds : List CId} {Inst : List (CId × Levels)}
    (hchk : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true)
    (hnc : noCanonAB p env κ Sl = true) (hld : litDefsB env = true)
    (hinst : instCheckB p env κ lpsOf seeds Inst = true)
    (hhr : headRegimeSBL p env κ lpsOf ann Sl = true)
    (hbok : bigNatOkB p ann Inst = true) :
    ∀ k, AllP M p κ lpsOf (· ∈ Sl) (OkIn p ann Inst) k := by
  obtain ⟨_, hI, hU⟩ := instFacts_of_check hinst
  obtain ⟨hOkArr, hOkPM⟩ := bigNatOk_of_check hbok
  have hLN := lawsNoCanon_of_model M (litDefs_of_check hld)
  have hsans := sansKS_of_checkBigNatL hchk
  obtain ⟨hfaith, hN, heqnSh, _⟩ :=
    coreFacts_of_sansKS hsans (wordFactsOnly_of_check (wordOnly_of_checkBigNatL hchk))
      (caseRecK_of_checkBigNatL hchk)
  have hC := caseFactsReadOkP_of_checkBigNatL hchk
  have hPU := punitPropFacts_of_checkBigNatL hchk
  have hNC := noCanonA_of_check hnc
  have hT := sitesOkL_of_headRegimeL (M := M) hLN.core hN hsans
    (headRegimeSL_of_sansKS hsans hhr) (letTyped_of_checkBigNatL hchk)
  have hAF := arrayFacts_of_check (array_of_checkBigNatL hchk)
  have hLF := limbFacts_of_check (limb_of_checkBigNatL hchk)
  refine allPK {
    laws := hLN.core
    canon := .inr hNC.recs
    ordinary := fun r hr hk => ⟨fun _ hOk => hOk.1.1.trans (hfaith.lvls r hr),
      .inr (.inr (recLevelAgree_of_mem hU.2 (fun _ _ h => h.2) hk))⟩
    noParamsRec := fun r hr _ _ hOk => hOk.1.1.trans (hfaith.lvls r hr)
    natBasis := hN
    faith := (hfaith.monoW fun _ => trivial).monoK fun _ _ => trivial
    words := wordFires_of_factsOnly hLN.core M.proj_law M.graded hN hfaith.words
    arrays := arrayFires_of_facts hLN.core hN hAF
      (listCtors_of_check (listCtors_of_checkBigNatL hchk)) hOkArr
    limbs := limbFires_of_facts hLN.core M.proj_law M.graded hN hLF hOkPM
    strs := strLitsB_sound (strLits_of_checkBigNatL hchk) fun _ => hOkArr
    kindAt := fun c r ls hS hr _ => by
      rcases (hfaith.caseRec c r hS hr).1 with hk | hk | ⟨w, hk⟩
      · exact .inl (by rw [hk]; rfl)
      · exact .inr (.inl hk)
      · rw [hk]
        simp only [Option.map_some, IxCC.Src.RecKind.atLevels]
        cases hwh : w.holds ls with
        | true => exact .inr (.inr ⟨w, rfl⟩)
        | false => exact .inl rfl
    cases := fun c r hS hr ⟨ls, hOk, hk⟩ => by
      have hcls : (constClass ann c).isSome = true := by
        obtain ⟨r', hr', _⟩ := hOk.1.2; simp [hr']
      have hne : p.table.recKindOf r ≠ some .empty := fun he => by
        rw [he] at hk; simp [IxCC.Src.RecKind.atLevels] at hk
      obtain ⟨sh, hsh, hst, hpr⟩ := hC c r hS hcls hr hne
      exact caseFires_of_agreeWK hLN.defn_value hLN.iota_rule hLN.cval_params hfaith hN
        hS hr hst hpr (hNC.cases c r hS hr)
        (fun _ _ _ _ _ _ _ _ _ _ hd => caseLevelAgree_of_inst hU hr hsh hd)
    subCases := fun c r hS hr ⟨ls, w, hOk, hk⟩ => by
      have hcls : (constClass ann c).isSome = true := by
        obtain ⟨r', hr', _⟩ := hOk.1.2; simp [hr']
      rcases (hfaith.caseRec c r hS hr).1 with hk' | hk' | ⟨w', hk'⟩
      · simp [hk', IxCC.Src.RecKind.atLevels] at hk
      · simp [hk', IxCC.Src.RecKind.atLevels] at hk
      · obtain ⟨sh, hsh, hst, hpr⟩ := hC c r hS hcls hr (by rw [hk']; simp)
        obtain ⟨sh', hsh', hps⟩ := hPU c r w' [] hS hr hk'
        rw [hsh] at hsh'; cases hsh'
        exact caseSubFires_of_punit hLN.defn_value hLN.iota_rule hLN.cval_params hfaith hS hr hk'
          hst hpr (hNC.cases c r hS hr) hps
    eqn := fun c thm body hS hr => by
      obtain ⟨d, _, hsh, _⟩ := heqnSh c thm body hS hr
      exact ⟨d.body, fun φ ρ X hX => Denotes_functional (eqn_den M hsh φ ρ) hX,
        fun ls φ hOk hlv => runs_of_checkBigNatL hLN.core hchk hT hI hS hOk (.eqn hr hsh) hlv⟩
    value := fun c ls _ _ _ _ _ _ hS hOk hr hd hf φ hlv =>
      runs_of_checkBigNatL hLN.core hchk hT hI hS hOk (.value hr hd hf) hlv
  }

/-- **`AllP` for the array family without limb entries + Route M `letTyped`**: `allPK_of_checkBigNatL`
with the limb clause discharged by `NoLimb` (so `Prod.mk` need not be in `Inst`). -/
theorem allPK_of_checkArrL {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {arrAux : ArrayAuxKeys}
    {limbAux : LimbAuxKeys} {seeds : List CId} {Inst : List (CId × Levels)}
    (hchk : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true)
    (hnc : noCanonAB p env κ Sl = true) (hld : litDefsB env = true)
    (hinst : instCheckB p env κ lpsOf seeds Inst = true)
    (hhr : headRegimeSBL p env κ lpsOf ann Sl = true)
    (harr : optOkInB p ann Inst p.known.arrayMk [0] = true ∧
            optOkInB p ann Inst p.known.listNil [0] = true ∧
            optOkInB p ann Inst p.known.listCons [0] = true)
    (hnl : NoLimb p (· ∈ Sl)) :
    ∀ k, AllP M p κ lpsOf (· ∈ Sl) (OkIn p ann Inst) k := by
  obtain ⟨_, hI, hU⟩ := instFacts_of_check hinst
  have hOkArr : ∀ c, (p.known.arrayMk = some c ∨ p.known.listNil = some c ∨
      p.known.listCons = some c) → OkIn p ann Inst c [0] := by
    intro c hc
    rcases hc with h1 | h2 | h3
    · have ha := harr.1; simp only [optOkInB, h1] at ha; exact okIn_of_check ha
    · have hn := harr.2.1; simp only [optOkInB, h2] at hn; exact okIn_of_check hn
    · have hk := harr.2.2; simp only [optOkInB, h3] at hk; exact okIn_of_check hk
  have hLN := lawsNoCanon_of_model M (litDefs_of_check hld)
  have hsans := sansKS_of_checkBigNatL hchk
  obtain ⟨hfaith, hN, heqnSh, _⟩ :=
    coreFacts_of_sansKS hsans (wordFactsOnly_of_check (wordOnly_of_checkBigNatL hchk))
      (caseRecK_of_checkBigNatL hchk)
  have hC := caseFactsReadOkP_of_checkBigNatL hchk
  have hPU := punitPropFacts_of_checkBigNatL hchk
  have hNC := noCanonA_of_check hnc
  have hT := sitesOkL_of_headRegimeL (M := M) hLN.core hN hsans
    (headRegimeSL_of_sansKS hsans hhr) (letTyped_of_checkBigNatL hchk)
  have hAF := arrayFacts_of_check (array_of_checkBigNatL hchk)
  refine allPK {
    laws := hLN.core
    canon := .inr hNC.recs
    ordinary := fun r hr hk => ⟨fun _ hOk => hOk.1.1.trans (hfaith.lvls r hr),
      .inr (.inr (recLevelAgree_of_mem hU.2 (fun _ _ h => h.2) hk))⟩
    noParamsRec := fun r hr _ _ hOk => hOk.1.1.trans (hfaith.lvls r hr)
    natBasis := hN
    faith := (hfaith.monoW fun _ => trivial).monoK fun _ _ => trivial
    words := wordFires_of_factsOnly hLN.core M.proj_law M.graded hN hfaith.words
    arrays := arrayFires_of_facts hLN.core hN hAF
      (listCtors_of_check (listCtors_of_checkBigNatL hchk)) hOkArr
    limbs := limbFires_of_noLimb hnl
    strs := strLitsB_sound (strLits_of_checkBigNatL hchk) fun _ => hOkArr
    kindAt := fun c r ls hS hr _ => by
      rcases (hfaith.caseRec c r hS hr).1 with hk | hk | ⟨w, hk⟩
      · exact .inl (by rw [hk]; rfl)
      · exact .inr (.inl hk)
      · rw [hk]
        simp only [Option.map_some, IxCC.Src.RecKind.atLevels]
        cases hwh : w.holds ls with
        | true => exact .inr (.inr ⟨w, rfl⟩)
        | false => exact .inl rfl
    cases := fun c r hS hr ⟨ls, hOk, hk⟩ => by
      have hcls : (constClass ann c).isSome = true := by
        obtain ⟨r', hr', _⟩ := hOk.1.2; simp [hr']
      have hne : p.table.recKindOf r ≠ some .empty := fun he => by
        rw [he] at hk; simp [IxCC.Src.RecKind.atLevels] at hk
      obtain ⟨sh, hsh, hst, hpr⟩ := hC c r hS hcls hr hne
      exact caseFires_of_agreeWK hLN.defn_value hLN.iota_rule hLN.cval_params hfaith hN
        hS hr hst hpr (hNC.cases c r hS hr)
        (fun _ _ _ _ _ _ _ _ _ _ hd => caseLevelAgree_of_inst hU hr hsh hd)
    subCases := fun c r hS hr ⟨ls, w, hOk, hk⟩ => by
      have hcls : (constClass ann c).isSome = true := by
        obtain ⟨r', hr', _⟩ := hOk.1.2; simp [hr']
      rcases (hfaith.caseRec c r hS hr).1 with hk' | hk' | ⟨w', hk'⟩
      · simp [hk', IxCC.Src.RecKind.atLevels] at hk
      · simp [hk', IxCC.Src.RecKind.atLevels] at hk
      · obtain ⟨sh, hsh, hst, hpr⟩ := hC c r hS hcls hr (by rw [hk']; simp)
        obtain ⟨sh', hsh', hps⟩ := hPU c r w' [] hS hr hk'
        rw [hsh] at hsh'; cases hsh'
        exact caseSubFires_of_punit hLN.defn_value hLN.iota_rule hLN.cval_params hfaith hS hr hk'
          hst hpr (hNC.cases c r hS hr) hps
    eqn := fun c thm body hS hr => by
      obtain ⟨d, _, hsh, _⟩ := heqnSh c thm body hS hr
      exact ⟨d.body, fun φ ρ X hX => Denotes_functional (eqn_den M hsh φ ρ) hX,
        fun ls φ hOk hlv => runs_of_checkBigNatL hLN.core hchk hT hI hS hOk (.eqn hr hsh) hlv⟩
    value := fun c ls _ _ _ _ _ _ hS hOk hr hd hf φ hlv =>
      runs_of_checkBigNatL hLN.core hchk hT hI hS hOk (.value hr hd hf) hlv
  }

/-- Production `groundCheckArrL` implies `groundCheckBigNatL` (at any `limbAux`, since `noLimbPB`
vacuously discharges `limbB`) and `NoLimb`. -/
theorem groundCheckArrL_implies_bigNatL {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {arrAux : ArrayAuxKeys}
    (limbAux : LimbAuxKeys)
    (h : groundCheckArrL p env κ lpsOf ann Sl arrAux = true) :
    groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true ∧ NoLimb p (· ∈ Sl) := by
  unfold groundCheckArrL at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hparts, hpu⟩ := h
  have hnoLimbB : noLimbPB p Sl = true :=
    hparts ("noLimb", noLimbPB p Sl) (by simp [checkPartsArrL])
  have hNoLimb : NoLimb p (· ∈ Sl) := by
    intro c op thm hc hr
    have h1 := List.all_eq_true.mp hnoLimbB c hc
    simp [hr] at h1
  have hLimbTrue : limbB p env κ lpsOf Sl limbAux = true := by
    unfold limbB
    simp only [Bool.not_eq_true', ite_eq_left_iff, Bool.not_eq_false, List.any_eq_true]
    intro ⟨c, hc, hcm⟩
    exfalso
    cases hr : p.table.resolveOf c with
    | none => simp [hr] at hcm
    | some res =>
      cases res with
      | limb op thm => exact hNoLimb c op thm hc hr
      | _ => simp [hr] at hcm
  refine ⟨?_, hNoLimb⟩
  unfold groundCheckBigNatL
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_, hpu⟩
  intro x hx
  unfold checkPartsBigNatL at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | rfl | rfl | rfl
  · exact hparts x (List.mem_append_left _ hx)
  · simpa using hparts ("array", arrayB p env κ lpsOf Sl arrAux) (by simp [checkPartsArrL])
  · simpa using hLimbTrue
  · exact hparts ("letTyped", letTypedCheckB p env κ lpsOf ann Sl) (by simp [checkPartsArrL])

private theorem optOkInB_of_optOkInPB {p : Program} {ann : IxCC.Src.Relevance.Ann}
    {Inst : List (CId × Levels)} {oc : Option CId} {ls : Levels}
    (h : optOkInPB p ann Inst oc ls = true) : optOkInB p ann Inst oc ls = true := by
  cases oc with
  | none => rfl
  | some c =>
    simp only [optOkInPB, okInPB, Bool.and_eq_true] at h
    simp only [optOkInB, okInB, Bool.and_eq_true]
    refine ⟨⟨h.1.1, ?_⟩, h.2⟩
    cases hcc : constClass ann c with
    | none => simp [hcc] at h
    | some r => simp [hcc] at h ⊢; exact h.1.2

/-- **`AllP` directly from the production `Denotes`-free `groundCheckArrL` + `arrOkPB`.** -/
theorem allPK_of_groundCheckArrL {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {arrAux : ArrayAuxKeys}
    {seeds : List CId} {Inst : List (CId × Levels)}
    (hchk : groundCheckArrL p env κ lpsOf ann Sl arrAux = true)
    (hnc : noCanonAB p env κ Sl = true) (hld : litDefsB env = true)
    (hinst : instCheckB p env κ lpsOf seeds Inst = true)
    (hhr : headRegimeSBL p env κ lpsOf ann Sl = true)
    (harr : arrOkPB p ann Inst = true) :
    ∀ k, AllP M p κ lpsOf (· ∈ Sl) (OkIn p ann Inst) k := by
  let dummyLimb : LimbAuxKeys :=
    { lk := { prodTy := natName, prodMk := natName, natLog2 := natName, boolToNat := natName,
              cond := natName },
      kB2N_F := natName, kB2N_T := natName, kCond_T := natName, kCond_F := natName,
      kLog2Thm := natName }
  obtain ⟨hbn, hnl⟩ := groundCheckArrL_implies_bigNatL dummyLimb hchk
  unfold arrOkPB at harr
  simp only [Bool.and_eq_true] at harr
  exact allPK_of_checkArrL hbn hnc hld hinst hhr
    ⟨optOkInB_of_optOkInPB harr.1.1, optOkInB_of_optOkInPB harr.1.2, optOkInB_of_optOkInPB harr.2⟩ hnl

/-- **`OkInCtor p ann Inst c ls`**: `OkIn p ann Inst c ls` OR `c` is a constructor declaration
(`isCtorDecl p c = true`) recorded in `Inst` at levels `ls`. Constructors have no run terms,
are never recursors, and are never `.case` heads, while `CaseLevelAgree` / `RecLevelAgree` only
consult `(c, ls) ∈ Inst`. This allows grounding `ByteArray`-input programs that destruct `List` /
`Array` without calling `List.{nil,cons}` / `Array.mk` as expressions (where `ann.constRel?` has
no entry for those constructors). -/
def OkInCtor (p : Program) (ann : IxCC.Src.Relevance.Ann) (Inst : List (CId × Levels))
    (c : CId) (ls : Levels) : Prop :=
  ls.length = lvlsOf p c ∧ (Ok p ann c ls ∨ isCtorDecl p c = true) ∧ (c, ls) ∈ Inst

theorem okInCtor_of_check {p : Program} {ann : IxCC.Src.Relevance.Ann}
    {Inst : List (CId × Levels)} {c : CId} {ls : Levels}
    (h : okInCtorPB p ann Inst c ls = true) : OkInCtor p ann Inst c ls := by
  unfold okInCtorPB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with hok | ⟨⟨hlen, hct⟩, hmem⟩
  · have hok' := okIn_of_check (optOkInB_of_optOkInPB (oc := some c) hok)
    exact ⟨hok'.1.1, .inl hok'.1, hok'.2⟩
  · exact ⟨hlen, .inr hct, hmem⟩

private theorem not_isCtorDecl_of_case {p : Program} {c r : CId}
    (hr : p.table.resolveOf c = some (.case r)) :
    isCtorDecl p c = false := by
  simp [isCtorDecl, hr]

private theorem not_isCtorDecl_of_eqn {p : Program} {c thm : CId} {body : Term}
    (hr : p.table.resolveOf c = some (.eqn thm body)) :
    isCtorDecl p c = false := by
  simp [isCtorDecl, hr]

/-- **Route M's run terms run**, strictly where the strict check holds at the constant
(`strictLetsLB`): the run pair of a constant of `Sl` under the Route M check, at an instance of
`OkInCtor`. -/
theorem runs_of_sitesLS {strict : Bool} (hL : LawsCore M) {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    {arrAux : ArrayAuxKeys} {limbAux : LimbAuxKeys} {Inst : List (CId × Levels)}
    (hchk : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true)
    (hT : SitesOkL M p κ lpsOf ann (· ∈ Sl)) (hI : InstClosed p Inst)
    {c : CId} {ls : Levels} {t : Term} {e : KExpr} {φ : LevelParam → Nat}
    (hc : c ∈ Sl) (hOk : OkInCtor p ann Inst c ls) (hrp : RunPair p env κ c t e)
    (hlv : LvAt φ (lpsOf c) ls) (hstr : strict = true → strictLetsLB p env κ c = true) :
    RunsS strict M κ (OkInCtor p ann Inst) (lpsOf c) ls φ [] [] t e := by
  have hOk0 : Ok p ann c ls := by
    rcases hOk.2.1 with h | hct
    · exact h
    · cases hrp with
      | value _ hd _ => simp [isCtorDecl, hd] at hct
      | eqn hr _ => rw [not_isCtorDecl_of_eqn hr] at hct; cases hct
  have hsans := sansKS_of_checkBigNatL hchk
  obtain ⟨hfaith, hN, heqnSh, hokCl⟩ :=
    coreFacts_of_sansKS hsans (wordFactsOnly_of_check (wordOnly_of_checkBigNatL hchk))
      (caseRecK_of_checkBigNatL hchk)
  have hpair := runPair_mem_of_sansKS hsans hc hrp
  have hlen : ls.length = (lpsOf c).length := hOk0.1.trans (hfaith.lvls c hc)
  have hP := profileOf_mem_okProfiles hOk0
  have hPne : (okProfiles p ann c).isEmpty = false := by
    cases hq : okProfiles p ann c with
    | nil => rw [hq] at hP; simp at hP
    | cons _ _ => rfl
  have hlt1 := List.all_eq_true.mp (letTyped_of_checkBigNatL hchk) c hc
  simp only [letTypedCheck1, hPne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hlt1
  have hltS := letTypedSitesP_sound hL hN (KTab.get_of env) (profAt_of_lvAt hlv hlen)
    strBasis_of_strBasisPB (List.all_eq_true.mp hlt1.2 (t, e) hpair)
  have hcorr : TermCorrL κ (lpsOf c) [] t e := by
    cases hrp with
    | value hr hd hf =>
      have h1 := valueCorrLet_of_checkBigNatL hchk c hc
      simp only [valueCorrLetB, hr, hd, hf] at h1
      exact termCorrL_of_check _ _ _ h1
    | eqn hr hsh =>
      obtain ⟨d, hd, hsh', _⟩ := heqnSh c _ _ hc hr
      have h1 := eqnCorrLet_of_checkBigNatL hchk c hc
      simp only [eqnCorrLetB, hr, hd] at h1
      rw [eqnShape_body hsh hsh']
      exact termCorrL_of_check _ _ _ h1
  have hden : DenotesIn M φ [] e := by
    intro ρ _
    cases hrp with
    | value _ _ hf => exact ⟨_, hL.defn_value _ _ _ (find_mem hf) φ ρ⟩
    | eqn _ hsh => exact ⟨_, eqn_den M hsh φ ρ⟩
  have hrt : t ∈ runTerms p c := by
    cases hrp with
    | value hr hd _ => simp [runTerms, hr, hd]
    | eqn hr _ => simp [runTerms, hr]
  have hwit : ∀ A ∈ witDomsL t e, ∃ ci ∈ env.consts, ci.toConstantVal.type = A := by
    intro A hA
    have h1 := letWitL_of_checkBigNatL hchk c hc
    cases hrp with
    | value hr hd hf =>
      simp only [letWitLB, hr, hd, hf] at h1
      exact witness_of_check (List.all_eq_true.mp h1 A hA)
    | eqn hr hsh =>
      obtain ⟨d, hd, hsh', _⟩ := heqnSh c _ _ hc hr
      simp only [letWitLB, hr, hd] at h1
      rw [eqnShape_body hsh hsh'] at hA
      exact witness_of_check (List.all_eq_true.mp h1 A hA)
  exact runs_of_corrLS hcorr hP hden
    (fun s hs => hT c ls t e hc hOk0 hrp φ hlv s hs)
    (fun d us hmem =>
      let hokD := hokCl c ls hc hOk0 t hrt d us hmem
      ⟨hokD.1, .inl hokD, hI c ls hOk.2.2 t (by simp [hrt]) d us hmem⟩)
    hwit (fun site hsm hpr => (hltS site hsm hpr).1)
    (fun hs => strictLetsL_of_check (hstr hs) hrp fun thm body hr =>
      let ⟨d, hd, hsh', _⟩ := heqnSh c thm body hc hr
      ⟨d, hd, hsh'⟩)

/-- **The fundamental lemma's hypotheses from production `groundCheckArrL` + `arrOkCtorPB` at
`OkInCtor`**, strict where the strict check holds on `Sl` (`strictLetsLB`): allows uncalled data
constructors (like `List.{nil,cons}`, `Array.mk` on input `ByteArray` values) whose level instance
`[0]` is recorded in `Inst` even when `ann.constRel?` omits them. -/
theorem fundHypsKS_of_groundCheckArrL_ctor {strict : Bool} {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {arrAux : ArrayAuxKeys}
    {seeds : List CId} {Inst : List (CId × Levels)}
    (hchk : groundCheckArrL p env κ lpsOf ann Sl arrAux = true)
    (hnc : noCanonAB p env κ Sl = true) (hld : litDefsB env = true)
    (hinst : instCheckB p env κ lpsOf seeds Inst = true)
    (hhr : headRegimeSBL p env κ lpsOf ann Sl = true)
    (harr : arrOkCtorPB p ann Inst = true)
    (hstr : strict = true → Sl.all (strictLetsLB p env κ) = true) :
    FundHypsKS strict M p κ lpsOf (· ∈ Sl) (OkInCtor p ann Inst) := by
  let dummyLimb : LimbAuxKeys :=
    { lk := { prodTy := natName, prodMk := natName, natLog2 := natName, boolToNat := natName,
              cond := natName },
      kB2N_F := natName, kB2N_T := natName, kCond_T := natName, kCond_F := natName,
      kLog2Thm := natName }
  obtain ⟨hbn, hnl⟩ := groundCheckArrL_implies_bigNatL dummyLimb hchk
  obtain ⟨_, hI, hU⟩ := instFacts_of_check hinst
  unfold arrOkCtorPB at harr
  simp only [Bool.and_eq_true] at harr
  have hOkArr : ∀ c, (p.known.arrayMk = some c ∨ p.known.listNil = some c ∨
      p.known.listCons = some c) → OkInCtor p ann Inst c [0] := by
    intro c hc
    rcases hc with h1 | h2 | h3
    · have ha := harr.1.1; simp only [optOkInCtorPB, h1] at ha; exact okInCtor_of_check ha
    · have hn := harr.1.2; simp only [optOkInCtorPB, h2] at hn; exact okInCtor_of_check hn
    · have hk := harr.2; simp only [optOkInCtorPB, h3] at hk; exact okInCtor_of_check hk
  have hLN := lawsNoCanon_of_model M (litDefs_of_check hld)
  have hsans := sansKS_of_checkBigNatL hbn
  obtain ⟨hfaith, hN, heqnSh, _⟩ :=
    coreFacts_of_sansKS hsans (wordFactsOnly_of_check (wordOnly_of_checkBigNatL hbn))
      (caseRecK_of_checkBigNatL hbn)
  have hC := caseFactsReadOkP_of_checkBigNatL hbn
  have hPU := punitPropFacts_of_checkBigNatL hbn
  have hNC := noCanonA_of_check hnc
  have hT := sitesOkL_of_headRegimeL (M := M) hLN.core hN hsans
    (headRegimeSL_of_sansKS hsans hhr) (letTyped_of_checkBigNatL hbn)
  have hAF := arrayFacts_of_check (array_of_checkBigNatL hbn)
  have hstrc : ∀ c ∈ Sl, strict = true → strictLetsLB p env κ c = true :=
    fun c hc hs => List.all_eq_true.mp (hstr hs) c hc
  exact {
    laws := hLN.core
    canon := .inr hNC.recs
    ordinary := fun r hr hk => ⟨fun _ hOk => hOk.1.trans (hfaith.lvls r hr),
      .inr (.inr (recLevelAgree_of_mem hU.2 (fun _ _ h => h.2.2) hk))⟩
    noParamsRec := fun r hr _ _ hOk => hOk.1.trans (hfaith.lvls r hr)
    natBasis := hN
    faith := (hfaith.monoW fun _ => trivial).monoK fun _ _ => trivial
    words := wordFires_of_factsOnly hLN.core M.proj_law M.graded hN hfaith.words
    arrays := arrayFires_of_facts hLN.core hN hAF
      (listCtors_of_check (listCtors_of_checkBigNatL hbn)) hOkArr
    limbs := limbFires_of_noLimb hnl
    strs := strLitsB_sound (strLits_of_checkBigNatL hbn) fun _ => hOkArr
    kindAt := fun c r ls hS hr _ => by
      rcases (hfaith.caseRec c r hS hr).1 with hk | hk | ⟨w, hk⟩
      · exact .inl (by rw [hk]; rfl)
      · exact .inr (.inl hk)
      · rw [hk]
        simp only [Option.map_some, IxCC.Src.RecKind.atLevels]
        cases hwh : w.holds ls with
        | true => exact .inr (.inr ⟨w, rfl⟩)
        | false => exact .inl rfl
    cases := fun c r hS hr ⟨ls, hOk, hk⟩ => by
      have hOk0 : Ok p ann c ls := by
        rcases hOk.2.1 with h | hct
        · exact h
        · rw [not_isCtorDecl_of_case hr] at hct; cases hct
      have hcls : (constClass ann c).isSome = true := by
        obtain ⟨r', hr', _⟩ := hOk0.2; simp [hr']
      have hne : p.table.recKindOf r ≠ some .empty := fun he => by
        rw [he] at hk; simp [IxCC.Src.RecKind.atLevels] at hk
      obtain ⟨sh, hsh, hst, hpr⟩ := hC c r hS hcls hr hne
      exact caseFires_of_agreeWK hLN.defn_value hLN.iota_rule hLN.cval_params hfaith hN
        hS hr hst hpr (hNC.cases c r hS hr)
        (fun sf kk lvls np nmot nmin ni ind rules ty hd =>
          fun ls φ hOk' hlv c' ls' sf' lv cidx np' nf ty' hd' hOk'' =>
            hU.1 c r ls hOk'.2.2 hr sh hsh sf kk lvls np nmot nmin ni ind rules ty hd φ hlv
              c' ls' sf' lv cidx np' nf ty' hd' hOk''.2.2)
    subCases := fun c r hS hr ⟨ls, w, hOk, hk⟩ => by
      have hOk0 : Ok p ann c ls := by
        rcases hOk.2.1 with h | hct
        · exact h
        · rw [not_isCtorDecl_of_case hr] at hct; cases hct
      have hcls : (constClass ann c).isSome = true := by
        obtain ⟨r', hr', _⟩ := hOk0.2; simp [hr']
      rcases (hfaith.caseRec c r hS hr).1 with hk' | hk' | ⟨w', hk'⟩
      · simp [hk', IxCC.Src.RecKind.atLevels] at hk
      · simp [hk', IxCC.Src.RecKind.atLevels] at hk
      · obtain ⟨sh, hsh, hst, hpr⟩ := hC c r hS hcls hr (by rw [hk']; simp)
        obtain ⟨sh', hsh', hps⟩ := hPU c r w' [] hS hr hk'
        rw [hsh] at hsh'; cases hsh'
        exact caseSubFires_of_punit hLN.defn_value hLN.iota_rule hLN.cval_params hfaith hS hr hk'
          hst hpr (hNC.cases c r hS hr) hps
    eqn := fun c thm body hS hr => by
      obtain ⟨d, _, hsh, _⟩ := heqnSh c thm body hS hr
      exact ⟨d.body, fun φ ρ X hX => Denotes_functional (eqn_den M hsh φ ρ) hX,
        fun ls φ hOk hlv =>
          runs_of_sitesLS hLN.core hbn hT hI hS hOk (.eqn hr hsh) hlv (hstrc c hS)⟩
    value := fun c ls _ _ _ _ _ _ hS hOk hr hd hf φ hlv =>
      runs_of_sitesLS hLN.core hbn hT hI hS hOk (.value hr hd hf) hlv (hstrc c hS)
  }

/-- **`AllP` from production `groundCheckArrL` + `arrOkCtorPB` at `OkInCtor`**: lax
`fundHypsKS_of_groundCheckArrL_ctor`. -/
theorem allPK_of_groundCheckArrL_ctor {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {arrAux : ArrayAuxKeys}
    {seeds : List CId} {Inst : List (CId × Levels)}
    (hchk : groundCheckArrL p env κ lpsOf ann Sl arrAux = true)
    (hnc : noCanonAB p env κ Sl = true) (hld : litDefsB env = true)
    (hinst : instCheckB p env κ lpsOf seeds Inst = true)
    (hhr : headRegimeSBL p env κ lpsOf ann Sl = true)
    (harr : arrOkCtorPB p ann Inst = true) :
    ∀ k, AllP M p κ lpsOf (· ∈ Sl) (OkInCtor p ann Inst) k :=
  allPK (fundHypsKS_of_groundCheckArrL_ctor (strict := false) hchk hnc hld hinst hhr harr nofun)

/-- Strict-aware `RunsS` for a `RunPair` under `groundCheckBigNatL` and `OkIn`. -/
theorem runs_of_checkBigNatLS {strict : Bool} (hL : LawsCore M) {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    {arrAux : ArrayAuxKeys} {limbAux : LimbAuxKeys} {Inst : List (CId × Levels)}
    (hchk : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true)
    (hT : SitesOkL M p κ lpsOf ann (· ∈ Sl)) (hI : InstClosed p Inst)
    {c : CId} {ls : Levels} {t : Term} {e : KExpr} {φ : LevelParam → Nat}
    (hc : c ∈ Sl) (hOk : OkIn p ann Inst c ls) (hrp : RunPair p env κ c t e)
    (hlv : LvAt φ (lpsOf c) ls) (hstr : strict = true → strictLetsLB p env κ c = true) :
    RunsS strict M κ (OkIn p ann Inst) (lpsOf c) ls φ [] [] t e := by
  have hsans := sansKS_of_checkBigNatL hchk
  obtain ⟨hfaith, hN, heqnSh, hokCl⟩ :=
    coreFacts_of_sansKS hsans (wordFactsOnly_of_check (wordOnly_of_checkBigNatL hchk))
      (caseRecK_of_checkBigNatL hchk)
  have hpair := runPair_mem_of_sansKS hsans hc hrp
  have hlen : ls.length = (lpsOf c).length := hOk.1.1.trans (hfaith.lvls c hc)
  have hP := profileOf_mem_okProfiles hOk.1
  have hPne : (okProfiles p ann c).isEmpty = false := by
    cases hq : okProfiles p ann c with
    | nil => rw [hq] at hP; simp at hP
    | cons _ _ => rfl
  have hlt1 := List.all_eq_true.mp (letTyped_of_checkBigNatL hchk) c hc
  simp only [letTypedCheck1, hPne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hlt1
  have hltS := letTypedSitesP_sound hL hN (KTab.get_of env) (profAt_of_lvAt hlv hlen)
    strBasis_of_strBasisPB (List.all_eq_true.mp hlt1.2 (t, e) hpair)
  have hcorr : TermCorrL κ (lpsOf c) [] t e := by
    cases hrp with
    | value hr hd hf =>
      have h1 := valueCorrLet_of_checkBigNatL hchk c hc
      simp only [valueCorrLetB, hr, hd, hf] at h1
      exact termCorrL_of_check _ _ _ h1
    | eqn hr hsh =>
      obtain ⟨d, hd, hsh', _⟩ := heqnSh c _ _ hc hr
      have h1 := eqnCorrLet_of_checkBigNatL hchk c hc
      simp only [eqnCorrLetB, hr, hd] at h1
      rw [eqnShape_body hsh hsh']
      exact termCorrL_of_check _ _ _ h1
  have hden : DenotesIn M φ [] e := by
    intro ρ _
    cases hrp with
    | value _ _ hf => exact ⟨_, hL.defn_value _ _ _ (find_mem hf) φ ρ⟩
    | eqn _ hsh => exact ⟨_, eqn_den M hsh φ ρ⟩
  have hrt : t ∈ runTerms p c := by
    cases hrp with
    | value hr hd _ => simp [runTerms, hr, hd]
    | eqn hr _ => simp [runTerms, hr]
  have hwit : ∀ A ∈ witDomsL t e, ∃ ci ∈ env.consts, ci.toConstantVal.type = A := by
    intro A hA
    have h1 := letWitL_of_checkBigNatL hchk c hc
    cases hrp with
    | value hr hd hf =>
      simp only [letWitLB, hr, hd, hf] at h1
      exact witness_of_check (List.all_eq_true.mp h1 A hA)
    | eqn hr hsh =>
      obtain ⟨d, hd, hsh', _⟩ := heqnSh c _ _ hc hr
      simp only [letWitLB, hr, hd] at h1
      rw [eqnShape_body hsh hsh'] at hA
      exact witness_of_check (List.all_eq_true.mp h1 A hA)
  exact runs_of_corrLS hcorr hP hden
    (fun s hs => hT c ls t e hc hOk.1 hrp φ hlv s hs)
    (fun d us hmem => ⟨hokCl c ls hc hOk.1 t hrt d us hmem, hI c ls hOk.2 t (by simp [hrt]) d us hmem⟩)
    hwit (fun site hsm hpr => (hltS site hsm hpr).1)
    (fun hs => strictLetsL_of_check (hstr hs) hrp fun thm body hr =>
      let ⟨d, hd, hsh', _⟩ := heqnSh c thm body hc hr
      ⟨d, hd, hsh'⟩)

/-- **The fundamental lemma's hypotheses from `groundCheckBigNatL` + `bigNatOkB` at `OkIn`**,
strict where `strictLetsLB` holds on `Sl`. -/
theorem fundHypsKS_of_checkBigNatL {strict : Bool} {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    {arrAux : ArrayAuxKeys} {limbAux : LimbAuxKeys} {seeds : List CId}
    {Inst : List (CId × Levels)}
    (hchk : groundCheckBigNatL p env κ lpsOf ann Sl arrAux limbAux = true)
    (hnc : noCanonAB p env κ Sl = true) (hld : litDefsB env = true)
    (hinst : instCheckB p env κ lpsOf seeds Inst = true)
    (hhr : headRegimeSBL p env κ lpsOf ann Sl = true)
    (hbok : bigNatOkB p ann Inst = true)
    (hstr : strict = true → Sl.all (strictLetsLB p env κ) = true) :
    FundHypsKS strict M p κ lpsOf (· ∈ Sl) (OkIn p ann Inst) := by
  obtain ⟨_, hI, hU⟩ := instFacts_of_check hinst
  obtain ⟨hOkArr, hOkPM⟩ := bigNatOk_of_check hbok
  have hLN := lawsNoCanon_of_model M (litDefs_of_check hld)
  have hsans := sansKS_of_checkBigNatL hchk
  obtain ⟨hfaith, hN, heqnSh, _⟩ :=
    coreFacts_of_sansKS hsans (wordFactsOnly_of_check (wordOnly_of_checkBigNatL hchk))
      (caseRecK_of_checkBigNatL hchk)
  have hC := caseFactsReadOkP_of_checkBigNatL hchk
  have hPU := punitPropFacts_of_checkBigNatL hchk
  have hNC := noCanonA_of_check hnc
  have hT := sitesOkL_of_headRegimeL (M := M) hLN.core hN hsans
    (headRegimeSL_of_sansKS hsans hhr) (letTyped_of_checkBigNatL hchk)
  have hAF := arrayFacts_of_check (array_of_checkBigNatL hchk)
  have hLF := limbFacts_of_check (limb_of_checkBigNatL hchk)
  have hstrc : ∀ c ∈ Sl, strict = true → strictLetsLB p env κ c = true :=
    fun c hc hs => List.all_eq_true.mp (hstr hs) c hc
  exact {
    laws := hLN.core
    canon := .inr hNC.recs
    ordinary := fun r hr hk => ⟨fun _ hOk => hOk.1.1.trans (hfaith.lvls r hr),
      .inr (.inr (recLevelAgree_of_mem hU.2 (fun _ _ h => h.2) hk))⟩
    noParamsRec := fun r hr _ _ hOk => hOk.1.1.trans (hfaith.lvls r hr)
    natBasis := hN
    faith := (hfaith.monoW fun _ => trivial).monoK fun _ _ => trivial
    words := wordFires_of_factsOnly hLN.core M.proj_law M.graded hN hfaith.words
    arrays := arrayFires_of_facts hLN.core hN hAF
      (listCtors_of_check (listCtors_of_checkBigNatL hchk)) hOkArr
    limbs := limbFires_of_facts hLN.core M.proj_law M.graded hN hLF hOkPM
    strs := strLitsB_sound (strLits_of_checkBigNatL hchk) fun _ => hOkArr
    kindAt := fun c r ls hS hr _ => by
      rcases (hfaith.caseRec c r hS hr).1 with hk | hk | ⟨w, hk⟩
      · exact .inl (by rw [hk]; rfl)
      · exact .inr (.inl hk)
      · rw [hk]
        simp only [Option.map_some, IxCC.Src.RecKind.atLevels]
        cases hwh : w.holds ls with
        | true => exact .inr (.inr ⟨w, rfl⟩)
        | false => exact .inl rfl
    cases := fun c r hS hr ⟨ls, hOk, hk⟩ => by
      have hcls : (constClass ann c).isSome = true := by
        obtain ⟨r', hr', _⟩ := hOk.1.2; simp [hr']
      have hne : p.table.recKindOf r ≠ some .empty := fun he => by
        rw [he] at hk; simp [IxCC.Src.RecKind.atLevels] at hk
      obtain ⟨sh, hsh, hst, hpr⟩ := hC c r hS hcls hr hne
      exact caseFires_of_agreeWK hLN.defn_value hLN.iota_rule hLN.cval_params hfaith hN
        hS hr hst hpr (hNC.cases c r hS hr)
        (fun _ _ _ _ _ _ _ _ _ _ hd => caseLevelAgree_of_inst hU hr hsh hd)
    subCases := fun c r hS hr ⟨ls, w, hOk, hk⟩ => by
      have hcls : (constClass ann c).isSome = true := by
        obtain ⟨r', hr', _⟩ := hOk.1.2; simp [hr']
      rcases (hfaith.caseRec c r hS hr).1 with hk' | hk' | ⟨w', hk'⟩
      · simp [hk', IxCC.Src.RecKind.atLevels] at hk
      · simp [hk', IxCC.Src.RecKind.atLevels] at hk
      · obtain ⟨sh, hsh, hst, hpr⟩ := hC c r hS hcls hr (by rw [hk']; simp)
        obtain ⟨sh', hsh', hps⟩ := hPU c r w' [] hS hr hk'
        rw [hsh] at hsh'; cases hsh'
        exact caseSubFires_of_punit hLN.defn_value hLN.iota_rule hLN.cval_params hfaith hS hr hk'
          hst hpr (hNC.cases c r hS hr) hps
    eqn := fun c thm body hS hr => by
      obtain ⟨d, _, hsh, _⟩ := heqnSh c thm body hS hr
      exact ⟨d.body, fun φ ρ X hX => Denotes_functional (eqn_den M hsh φ ρ) hX,
        fun ls φ hOk hlv =>
          runs_of_checkBigNatLS hLN.core hchk hT hI hS hOk (.eqn hr hsh) hlv (hstrc c hS)⟩
    value := fun c ls _ _ _ _ _ _ hS hOk hr hd hf φ hlv =>
      runs_of_checkBigNatLS hLN.core hchk hT hI hS hOk (.value hr hd hf) hlv (hstrc c hS)
  }

end AllPL

end IxCC.Grounding

/-! ## Axiom fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'IxCC.Grounding.letDirect_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.letDirect_sound

/-- info: 'IxCC.Grounding.denotesExpr_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.denotesExpr_sound

/-- info: 'IxCC.Grounding.typedGradedExpr_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.typedGradedExpr_sound

/-- info: 'IxCC.Grounding.allPK_of_checkBigNatL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.allPK_of_checkBigNatL

/-- info: 'IxCC.Grounding.allPK_of_checkArrL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.allPK_of_checkArrL

/-- info: 'IxCC.Grounding.allPK_of_groundCheckArrL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.allPK_of_groundCheckArrL

/-- info: 'IxCC.Grounding.allPK_of_groundCheckArrL_ctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.allPK_of_groundCheckArrL_ctor

/-- info: 'IxCC.Grounding.runs_of_corrLS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.runs_of_corrLS

/-- info: 'IxCC.Grounding.runs_of_sitesLS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.runs_of_sitesLS

/-- info: 'IxCC.Grounding.fundHypsKS_of_groundCheckArrL_ctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fundHypsKS_of_groundCheckArrL_ctor

/-- info: 'IxCC.Grounding.fundHypsKS_of_checkBigNatL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.fundHypsKS_of_checkBigNatL
