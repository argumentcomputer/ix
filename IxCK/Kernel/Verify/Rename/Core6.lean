module

public import IxCK.Kernel.Verify.Rename.Core5

@[expose] public section

/-!
# The renaming walk through the core, part 6: definitional equality

`boolTrueShortcut`, the same-head short-circuit `defeqSpine`, and the
pieces of `defeqBody` (`quickDefEq`, `defeqOffset`, `tryUnfoldProjApp`,
`deltaQuick`, `lazyDeltaStep`, `lazyDeltaReduction`,
`lazyDeltaProjReduction`, `defeqProjPair`, `defeqStuck`, `defeqBody`),
at renamed arguments over related core records and environments. Here
the injectivity of the renaming on good keys is what keeps every
equality test answering alike.
-/

set_option linter.unusedSimpArgs false

set_option linter.unusedSectionVars false

namespace Ix.Kernel

variable {md md' : Mode} {f : md.Id → md'.Id} {P : KeyScope md}
variable {L : Env md → Env md' → Prop} [LinkPush P f L]
variable {env : Env md} {env' : Env md'}
variable {r : (CoreFns md) (CheckM md)} {r' : (CoreFns md') (CheckM md')}

/-- Renaming a lazy-delta step's outcome. -/
def DeltaStep.mapKeys (f : md.Id → md'.Id) : DeltaStep md → DeltaStep md'
  | .cont a b => .cont (a.mapKeys f) (b.mapKeys f)
  | .eq => .eq
  | .diff => .diff
  | .unknown => .unknown

/-- Goodness of a lazy-delta step's outcome. -/
def DeltaStep.Good (P : KeyScope md) : DeltaStep md → Prop
  | .cont a b => a.Good P ∧ b.Good P
  | _ => True

/-- Renaming a lazy-delta loop's outcome. -/
def LazyRes.mapKeys (f : md.Id → md'.Id) : LazyRes md → LazyRes md'
  | .verdict v => .verdict v
  | .unknown a b => .unknown (a.mapKeys f) (b.mapKeys f)

/-- Goodness of a lazy-delta loop's outcome. -/
def LazyRes.Good (P : KeyScope md) : LazyRes md → Prop
  | .verdict _ => True
  | .unknown a b => a.Good P ∧ b.Good P

@[simp] theorem isNatZero_mapKeys (e : Expr md) :
    (e.mapKeys f).isNatZero = e.isNatZero := by
  rcases e with _ | _ | _ | ⟨c, _ | _⟩ | _ | _ | _ | _ | ⟨n | _⟩ | _ <;>
    simp [Expr.isNatZero]
  cases n <;> rfl

@[simp] theorem isLit_mapKeys (e : Expr md) :
    (e.mapKeys f).isLit = e.isLit := by
  cases e <;> rfl

@[simp] theorem natPred?_mapKeys (e : Expr md) :
    (e.mapKeys f).natPred? = e.natPred?.map (Expr.mapKeys f) := by
  rcases e with _ | _ | _ | _ | ⟨fn, x⟩ | _ | _ | _ | ⟨n | _⟩ | _
  all_goals try rfl
  · rcases fn with _ | _ | _ | ⟨c, _ | _⟩ | _ | _ | _ | _ | _ | _ <;> try rfl
    simp only [Expr.mapKeys, Expr.natPred?, Key.map_eq_role_iff]
    split <;> rfl
  · cases n <;> rfl

theorem natPred?_good {e x : Expr md} (he : e.Good P) (h : e.natPred? = some x) :
    x.Good P := by
  rcases e with _ | _ | _ | _ | ⟨fn, y⟩ | _ | _ | _ | ⟨n | _⟩ | _ <;>
    simp [Expr.natPred?] at h
  · rcases fn with _ | _ | _ | ⟨c, _ | _⟩ | _ | _ | _ | _ | _ | _ <;>
      simp at h
    rcases h with ⟨_, rfl⟩
    exact he.2
  · cases n with
    | zero => simp at h
    | succ k => simp at h; subst h; trivial

@[simp] theorem headIsProj_mapKeys (e : Expr md) :
    (e.mapKeys f).headIsProj = e.headIsProj := by
  unfold Expr.headIsProj
  rw [← Expr.mapKeys_getAppFn]
  cases e.getAppFn <;> rfl

theorem boolTrueShortcut_sim (hr : CoreSim P f r r') (d : Nat) {a : Expr md} (ha : a.Good P) :
    SimV (boolTrueShortcut r d a) (boolTrueShortcut r' d (a.mapKeys f)) := by
  unfold boolTrueShortcut
  refine SimE.bind (hr.whnf d a ha) (fun w _ => ?_)
  exact SimE.pure' trivial (by simp)

theorem defeqSpine_sim (hE : EnvRelG P f L env env') (hr : CoreSim P f r r') (d : Nat)
    {a b : Expr md} (ha : a.Good P) (hb : b.Good P) :
    SimV (defeqSpine r env d a b) (defeqSpine r' env' d (a.mapKeys f) (b.mapKeys f)) := by
  unfold defeqSpine
  rw [← Expr.mapKeys_getAppFn, ← Expr.mapKeys_getAppFn, Expr.getAppArgs_mapKeys,
    Expr.getAppArgs_mapKeys]
  have hga := Expr.Good.getAppFn ha
  have hgb := Expr.Good.getAppFn hb
  have haa := Expr.Good.getAppArgs ha
  have hba := Expr.Good.getAppArgs hb
  generalize a.getAppFn = ga at hga ⊢
  generalize b.getAppFn = gb at hgb ⊢
  cases ga with
  | const n us =>
    cases gb with
    | const n' us' =>
      simp only [Expr.mapKeys, List.length_map, Key.map_eq_map_iff hE.inj hga hgb]
      refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimV.pureT false)
      cases Level.isEquivList us us' with
      | none => exact SimV.pureT false
      | some v =>
        cases v with
        | false => exact SimV.pureT false
        | true => exact defEqList_sim hr d _ _ haa hba
    | _ => exact SimV.pureT false
  | _ => exact SimV.pureT false

theorem quickDefEq_sim (mode : CheckMode) (hE : EnvRelG P f L env env') (hr : CoreSim P f r r')
    (d : Nat) {a b : Expr md} (ha : a.Good P) (hb : b.Good P) :
    SimV (quickDefEq mode r d a b) (quickDefEq mode r' d (a.mapKeys f) (b.mapKeys f)) := by
  unfold quickDefEq
  rw [Expr.mapKeys_beq hE.inj ha hb]
  refine SimE.ite Iff.rfl (fun _ => SimV.pureT (some true)) (fun _ => ?_)
  cases a <;> cases b <;> simp only [Expr.mapKeys] <;>
    try exact SimV.pureT _
  case sort.sort u₁ u₂ =>
    refine SimE.bind (SimE.liftFueled _ _) (fun v _ => SimV.pureT (some v))
  case forallE.forallE ty₁ body₁ m₁ ty₂ body₂ m₂ =>
    refine SimE.bind (hr.defeq d _ _ ha.1 hb.1) (fun _ _ => ?_)
    refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimV.pureT (some false))
    refine SimE.bind (SimE.congr (by simp)
      (hr.defeq (d + 1) _ _ (Expr.Good.instantiate1 (v := .fvar d _) ha.2 hb.1 0)
        (Expr.Good.instantiate1 (v := .fvar d _) hb.2 hb.1 0))) (fun _ _ => ?_)
    refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimV.pureT (some false))
    exact SimE.ite Iff.rfl (fun _ => SimE.throw_bind) (fun _ => SimV.pureT (some true))
  case lam.lam ty₁ body₁ m₁ ty₂ body₂ m₂ =>
    refine SimE.bind (hr.defeq d _ _ ha.1 hb.1) (fun _ _ => ?_)
    refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimV.pureT (some false))
    refine SimE.bind (SimE.congr (by simp)
      (hr.defeq (d + 1) _ _ (Expr.Good.instantiate1 (v := .fvar d _) ha.2 hb.1 0)
        (Expr.Good.instantiate1 (v := .fvar d _) hb.2 hb.1 0))) (fun _ _ => ?_)
    refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimV.pureT (some false))
    exact SimE.ite Iff.rfl (fun _ => SimE.throw_bind) (fun _ => SimV.pureT (some true))

theorem defeqOffset_sim (hr : CoreSim P f r r') (d : Nat)
    {a b : Expr md} (ha : a.Good P) (hb : b.Good P) :
    SimV (defeqOffset r d a b) (defeqOffset r' d (a.mapKeys f) (b.mapKeys f)) := by
  unfold defeqOffset
  simp only [isNatZero_mapKeys, isLit_mapKeys, natPred?_mapKeys]
  refine SimE.ite Iff.rfl (fun _ => SimV.pureT (some true)) (fun _ => ?_)
  refine SimE.ite Iff.rfl (fun _ => SimV.pureT none) (fun _ => ?_)
  cases hx : a.natPred? <;> cases hy : b.natPred? <;> try exact SimV.pureT none
  rename_i x y
  simp only [Option.map_some]
  refine SimE.bind (hr.defeq d x y (natPred?_good ha hx) (natPred?_good hb hy))
    (fun v _ => SimV.pureT (some v))

theorem tryUnfoldProjApp_sim (hE : EnvRelG P f L env env') (hr : CoreSim P f r r') (d : Nat)
    {e : Expr md} (he : e.Good P) :
    SimO P f (tryUnfoldProjApp r d e) (tryUnfoldProjApp r' d (e.mapKeys f)) := by
  unfold tryUnfoldProjApp
  rw [headIsProj_mapKeys]
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.pure' (fun _ h => nomatch h) rfl)
  refine SimE.bind (hr.whnfCore false d e he) (fun e' he' => ?_)
  rw [Expr.mapKeys_beq hE.inj he' he]
  exact SimE.ite Iff.rfl (fun _ => SimE.pure' (fun _ h => nomatch h) rfl)
    (fun _ => SimE.pure' (fun x hx => by cases hx; exact he') rfl)

theorem deltaQuick_sim (mode : CheckMode) (hE : EnvRelG P f L env env') (hr : CoreSim P f r r')
    (d : Nat) {a b : Expr md} (ha : a.Good P) (hb : b.Good P) :
    SimE (DeltaStep.Good P) (DeltaStep.mapKeys f)
      (deltaQuick mode r d a b) (deltaQuick mode r' d (a.mapKeys f) (b.mapKeys f)) := by
  unfold deltaQuick
  refine SimE.bind (quickDefEq_sim mode hE hr d ha hb) (fun o _ => ?_)
  match o with
  | none => exact SimE.pure' ⟨ha, hb⟩ rfl
  | some true => exact SimE.pure' trivial rfl
  | some false => exact SimE.pure' trivial rfl

private theorem unfoldQuickL_sim (mode : CheckMode) (hE : EnvRelG P f L env env')
    (hr : CoreSim P f r r') (d : Nat) {a b : Expr md} (ha : a.Good P) (hb : b.Good P) :
    SimE (DeltaStep.Good P) (DeltaStep.mapKeys f)
      (match unfoldDefinition env a with
        | some a₂ => do
          let a₃ ← r.whnfCore true d a₂
          deltaQuick mode r d a₃ b
        | none => pure .unknown)
      (match unfoldDefinition env' (a.mapKeys f) with
        | some a₂ => do
          let a₃ ← r'.whnfCore true d a₂
          deltaQuick mode r' d a₃ (b.mapKeys f)
        | none => pure .unknown) := by
  rw [unfoldDefinition_ren hE ha]
  cases hu : unfoldDefinition env a with
  | none => exact SimE.pure' trivial rfl
  | some a₂ =>
    simp only [Option.map_some]
    refine SimE.bind (hr.whnfCore true d a₂ (unfoldDefinition_good hE ha hu)) (fun a₃ ha₃ => ?_)
    exact deltaQuick_sim mode hE hr d ha₃ hb

private theorem unfoldQuickR_sim (mode : CheckMode) (hE : EnvRelG P f L env env')
    (hr : CoreSim P f r r') (d : Nat) {a b : Expr md} (ha : a.Good P) (hb : b.Good P) :
    SimE (DeltaStep.Good P) (DeltaStep.mapKeys f)
      (match unfoldDefinition env b with
        | some b₂ => do
          let b₃ ← r.whnfCore true d b₂
          deltaQuick mode r d a b₃
        | none => pure .unknown)
      (match unfoldDefinition env' (b.mapKeys f) with
        | some b₂ => do
          let b₃ ← r'.whnfCore true d b₂
          deltaQuick mode r' d (a.mapKeys f) b₃
        | none => pure .unknown) := by
  rw [unfoldDefinition_ren hE hb]
  cases hu : unfoldDefinition env b with
  | none => exact SimE.pure' trivial rfl
  | some b₂ =>
    simp only [Option.map_some]
    refine SimE.bind (hr.whnfCore true d b₂ (unfoldDefinition_good hE hb hu)) (fun b₃ hb₃ => ?_)
    exact deltaQuick_sim mode hE hr d ha hb₃

theorem lazyDeltaStep_sim (mode : CheckMode) (hE : EnvRelG P f L env env') (hr : CoreSim P f r r')
    (d : Nat) {a b : Expr md} (ha : a.Good P) (hb : b.Good P) :
    SimE (DeltaStep.Good P) (DeltaStep.mapKeys f)
      (lazyDeltaStep mode r env d a b)
      (lazyDeltaStep mode r' env' d (a.mapKeys f) (b.mapKeys f)) := by
  unfold lazyDeltaStep
  simp only [unfoldableHead_ren hE ha, unfoldableHead_ren hE hb]
  cases hu₁ : unfoldableHead env a <;> cases hu₂ : unfoldableHead env b <;> dsimp only
  · exact SimE.pure' trivial rfl
  · refine SimE.bind (tryUnfoldProjApp_sim hE hr d ha) (fun o ho => ?_)
    cases o with
    | some a₂ => exact deltaQuick_sim mode hE hr d (ho a₂ rfl) hb
    | none => exact unfoldQuickR_sim mode hE hr d ha hb
  · refine SimE.bind (tryUnfoldProjApp_sim hE hr d hb) (fun o ho => ?_)
    cases o with
    | some b₂ => exact deltaQuick_sim mode hE hr d ha (ho b₂ rfl)
    | none => exact unfoldQuickL_sim mode hE hr d ha hb
  · simp only [headHint_ren hE ha, headHint_ren hE hb, sameConstHeads_ren hE.inj ha hb]
    refine SimE.ite Iff.rfl (fun _ => unfoldQuickL_sim mode hE hr d ha hb) (fun _ => ?_)
    refine SimE.ite Iff.rfl (fun _ => unfoldQuickR_sim mode hE hr d ha hb) (fun _ => ?_)
    refine SimE.bind (?_ : SimV _ _) (fun sp _ => ?_)
    · exact SimE.ite Iff.rfl (fun _ => defeqSpine_sim hE hr d ha hb) (fun _ => SimV.pureT false)
    refine SimE.ite Iff.rfl (fun _ => SimE.pure' trivial rfl) (fun _ => ?_)
    rw [unfoldDefinition_ren hE ha, unfoldDefinition_ren hE hb]
    cases hua : unfoldDefinition env a <;> cases hub : unfoldDefinition env b <;>
      try exact SimE.pure' trivial rfl
    simp only [Option.map_some]
    refine SimE.bind (hr.whnfCore true d _ (unfoldDefinition_good hE ha hua)) (fun a₃ ha₃ => ?_)
    refine SimE.bind (hr.whnfCore true d _ (unfoldDefinition_good hE hb hub)) (fun b₃ hb₃ => ?_)
    exact deltaQuick_sim mode hE hr d ha₃ hb₃

theorem lazyDeltaReduction_sim (mode : CheckMode) (hE : EnvRelG P f L env env')
    (hr : CoreSim P f r r') (d : Nat) :
    ∀ (n : Nat) {a b : Expr md}, a.Good P → b.Good P →
      SimE (LazyRes.Good P) (LazyRes.mapKeys f)
        (lazyDeltaReduction mode r env d n a b)
        (lazyDeltaReduction mode r' env' d n (a.mapKeys f) (b.mapKeys f))
  | 0, _, _, _, _ => SimE.throw'
  | n + 1, a, b, ha, hb => by
    simp only [lazyDeltaReduction]
    refine SimE.bind (defeqOffset_sim hr d ha hb) (fun o _ => ?_)
    cases o with
    | some v => exact SimE.pure' trivial rfl
    | none =>
    simp only [Expr.hasFvar_mapKeys]
    refine SimE.bind (?_ : SimO P f _ _) (fun o₁ ho₁ => ?_)
    · exact SimE.ite Iff.rfl (fun _ => reduceNat_sim hE hr d ha)
        (fun _ => SimE.pure' (fun _ h => nomatch h) rfl)
    cases o₁ with
    | some a₂ =>
      refine SimE.bind (hr.defeq d a₂ b (ho₁ a₂ rfl) hb) (fun v _ => SimE.pure' trivial rfl)
    | none =>
    simp only [Option.map_none]
    refine SimE.bind (?_ : SimO P f _ _) (fun o₂ ho₂ => ?_)
    · exact SimE.ite Iff.rfl (fun _ => reduceNat_sim hE hr d hb)
        (fun _ => SimE.pure' (fun _ h => nomatch h) rfl)
    cases o₂ with
    | some b₂ =>
      refine SimE.bind (hr.defeq d a b₂ ha (ho₂ b₂ rfl)) (fun v _ => SimE.pure' trivial rfl)
    | none =>
    simp only [Option.map_none]
    refine SimE.bind (lazyDeltaStep_sim mode hE hr d ha hb) (fun st hst => ?_)
    cases st with
    | cont a' b' => exact lazyDeltaReduction_sim mode hE hr d n hst.1 hst.2
    | eq => exact SimE.pure' trivial rfl
    | diff => exact SimE.pure' trivial rfl
    | unknown => exact SimE.pure' ⟨ha, hb⟩ rfl

theorem lazyDeltaProjReduction_sim (mode : CheckMode) (hE : EnvRelG P f L env env')
    (hr : CoreSim P f r r') (d : Nat) {sn : Key md} (hsn : sn.Good P) (i : Nat) :
    ∀ (n : Nat) {a b : Expr md}, a.Good P → b.Good P →
      SimV (lazyDeltaProjReduction mode r env d sn i n a b)
        (lazyDeltaProjReduction mode r' env' d (sn.map f) i n (a.mapKeys f) (b.mapKeys f))
  | 0, _, _, _, _ => SimE.throw'
  | n + 1, a, b, ha, hb => by
    simp only [lazyDeltaProjReduction]
    refine SimE.bind (lazyDeltaStep_sim mode hE hr d ha hb) (fun st hst => ?_)
    cases st
    case cont a' b' => exact lazyDeltaProjReduction_sim mode hE hr d hsn i n hst.1 hst.2
    case eq => exact SimV.pureT true
    all_goals
      simp only [DeltaStep.mapKeys]
      refine SimE.bind (reduceProjCore_sim mode hE hr d hsn i ha) (fun ox hox => ?_)
      cases ox with
      | none => exact hr.defeq d a b ha hb
      | some x =>
        simp only [Option.map_some]
        refine SimE.bind (reduceProjCore_sim mode hE hr d hsn i hb) (fun oy hoy => ?_)
        cases oy with
        | none => exact hr.defeq d a b ha hb
        | some y => exact hr.defeq d x y (hox x rfl) (hoy y rfl)

theorem defeqProjPair_sim (mode : CheckMode) (hE : EnvRelG P f L env env') (hr : CoreSim P f r r')
    (d : Nat) {a b : Expr md} (ha : a.Good P) (hb : b.Good P) :
    SimV (defeqProjPair mode r env d a b)
      (defeqProjPair mode r' env' d (a.mapKeys f) (b.mapKeys f)) := by
  unfold defeqProjPair
  cases a with
  | proj s₁ i₁ e₁ =>
    cases b with
    | proj s₂ i₂ e₂ =>
      simp only [Expr.mapKeys, Key.map_beq hE.inj ha.1 hb.1]
      exact SimE.ite Iff.rfl
        (fun _ => lazyDeltaProjReduction_sim mode hE hr d ha.1 i₁ _ ha.2 hb.2)
        (fun _ => SimV.pureT false)
    | _ => exact SimV.pureT false
  | _ => exact SimV.pureT false

theorem defeqStuck_sim (mode : CheckMode) (hE : EnvRelG P f L env env') (hr : CoreSim P f r r')
    (d : Nat) {a' b' : Expr md} (ha' : a'.Good P) (hb' : b'.Good P) :
    SimV (defeqStuck mode r env d a' b')
      (defeqStuck mode r' env' d (a'.mapKeys f) (b'.mapKeys f)) := by
  unfold defeqStuck
  rcases a' with _ | _ | _ | ⟨ca, usa⟩ | ⟨fa, xa⟩ | _ | _ | _ | ⟨n | s⟩ | _ <;>
    rcases b' with _ | _ | _ | ⟨cb, usb⟩ | ⟨fb, xb⟩ | _ | _ | _ | ⟨n' | s'⟩ | _ <;>
    simp only [Expr.mapKeys] <;>
    first
      | exact stuckIrrel_sim mode hE hr d ha' hb'
      | -- one-sided λ on the left: η, else the stuck fallbacks
        (refine SimE.bind (etaCert_sim mode hr d _ ha'.1 ha'.2 hb') (fun _ _ => ?_)
         exact SimE.ite Iff.rfl (fun _ => SimV.pureT true)
           (fun _ => stuckIrrel_sim mode hE hr d ha' hb'))
      | -- one-sided λ on the right
        (refine SimE.bind (etaCert_sim mode hr d _ hb'.1 hb'.2 ha') (fun _ _ => ?_)
         exact SimE.ite Iff.rfl (fun _ => SimV.pureT true)
           (fun _ => stuckIrrel_sim mode hE hr d ha' hb'))
      | -- two free variables
        exact SimE.ite Iff.rfl (fun _ => SimV.pureT true)
          (fun _ => stuckIrrel_sim mode hE hr d ha' hb')
      | -- two applications: spine congruence
        (simp only [Expr.app_mapKeys_fold, Expr.getAppArgs_mapKeys, List.length_map,
           ← Expr.mapKeys_getAppFn]
         refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => stuckIrrel_sim mode hE hr d ha' hb')
         refine SimE.bind (hr.defeq d _ _ (Expr.Good.getAppFn ha') (Expr.Good.getAppFn hb'))
           (fun _ _ => ?_)
         refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => stuckIrrel_sim mode hE hr d ha' hb')
         refine SimE.bind (defEqList_sim hr d _ _ (Expr.Good.getAppArgs ha')
           (Expr.Good.getAppArgs hb')) (fun _ _ => ?_)
         exact SimE.ite Iff.rfl (fun _ => SimV.pureT true)
           (fun _ => stuckIrrel_sim mode hE hr d ha' hb'))
      | skip
  case lit.strVal.app =>
    rcases fb with _ | _ | _ | ⟨c, us⟩ | _ | _ | _ | _ | _ | _ <;>
      simp only [Expr.mapKeys] <;>
      first
        | exact stuckIrrel_sim mode hE hr d ha' hb'
        | exact SimE.ite (by simp [strLitSupported_ren hE ha'])
            (fun _ => SimE.congr (by simp) (hr.defeq d _ _ (strLitToConstructor_good hE.pre ha' s) hb'))
            (fun _ => stuckIrrel_sim mode hE hr d ha' hb')
  case app.lit.strVal =>
    rcases fa with _ | _ | _ | ⟨c, us⟩ | _ | _ | _ | _ | _ | _ <;>
      simp only [Expr.mapKeys] <;>
      first
        | exact stuckIrrel_sim mode hE hr d ha' hb'
        | exact SimE.ite (by simp [strLitSupported_ren hE hb'])
            (fun _ => SimE.congr (by simp) (hr.defeq d _ _ ha' (strLitToConstructor_good hE.pre hb' s')))
            (fun _ => stuckIrrel_sim mode hE hr d ha' hb')
  case const.const =>
    have hca : ca.Good P := ha'
    have hcb : cb.Good P := hb'
    refine SimE.ite (Key.map_eq_map_iff hE.inj hca hcb).symm (fun _ => ?_)
      (fun _ => stuckIrrel_sim mode hE hr d ha' hb')
    refine SimE.bind (SimE.liftFueled _ _) (fun _ _ => ?_)
    exact SimE.ite Iff.rfl (fun _ => SimV.pureT true)
      (fun _ => stuckIrrel_sim mode hE hr d ha' hb')
  all_goals done

theorem defeqBody_sim (mode : CheckMode) (hE : EnvRelG P f L env env') (hr : CoreSim P f r r')
    (d : Nat) {a b : Expr md} (ha : a.Good P) (hb : b.Good P) :
    SimV (defeqBody mode r env d a b) (defeqBody mode r' env' d (a.mapKeys f) (b.mapKeys f)) := by
  unfold defeqBody
  rw [Expr.mapKeys_beq hE.inj ha hb]
  refine SimE.ite Iff.rfl (fun _ => SimV.pureT true) (fun _ => ?_)
  simp only [isBoolTrue_mapKeys, Expr.hasFvar_mapKeys]
  refine SimE.bind (?_ : SimV _ _) (fun ok₀ _ => ?_)
  · exact SimE.ite Iff.rfl (fun _ => boolTrueShortcut_sim hr d ha) (fun _ => SimV.pureT false)
  refine SimE.ite Iff.rfl (fun _ => SimV.pureT true) (fun _ => ?_)
  refine SimE.bind (hr.whnfCore true d a ha) (fun a' ha' => ?_)
  refine SimE.bind (hr.whnfCore true d b hb) (fun b' hb' => ?_)
  refine SimE.bind (quickDefEq_sim mode hE hr d ha' hb') (fun o _ => ?_)
  cases o with
  | some v => exact SimV.pureT v
  | none =>
  refine SimE.bind (propIrrel_sim hE hr d ha' hb') (fun ok₁ _ => ?_)
  refine SimE.ite Iff.rfl (fun _ => SimV.pureT true) (fun _ => ?_)
  refine SimE.bind (lazyDeltaReduction_sim mode hE hr d _ ha' hb') (fun lr hlr => ?_)
  cases lr with
  | verdict v => exact SimV.pureT v
  | unknown a₁ b₁ =>
  simp only [LazyRes.mapKeys]
  refine SimE.bind (defeqProjPair_sim mode hE hr d hlr.1 hlr.2) (fun ok₂ _ => ?_)
  refine SimE.ite Iff.rfl (fun _ => SimV.pureT true) (fun _ => ?_)
  simp only [headIsProj_mapKeys]
  refine SimE.ite Iff.rfl (fun _ => defeqStuck_sim mode hE hr d hlr.1 hlr.2) (fun _ => ?_)
  refine SimE.bind (hr.whnfCore false d a₁ hlr.1) (fun a₂ ha₂ => ?_)
  refine SimE.bind (hr.whnfCore false d b₁ hlr.2) (fun b₂ hb₂ => ?_)
  rw [Expr.mapKeys_beq hE.inj ha₂ hlr.1, Expr.mapKeys_beq hE.inj hb₂ hlr.2]
  exact SimE.ite Iff.rfl (fun _ => defeqStuck_sim mode hE hr d hlr.1 hlr.2)
    (fun _ => hr.defeq d a₂ b₂ ha₂ hb₂)

end Ix.Kernel
