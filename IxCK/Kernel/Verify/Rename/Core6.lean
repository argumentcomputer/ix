module

public import IxCK.Kernel.Verify.Rename.Core5

@[expose] public section

/-!
# The renaming walk through the core, part 6: definitional equality

`boolTrueShortcut`, the same-head short-circuit `defeqSpine`, the pieces of
the body after the official `is_def_eq_core` (`quickDefEq`, `defeqOffset`,
`tryUnfoldProjApp`, `lazyDeltaStep`, the two lazy-delta loops,
`defeqProjPair`, `defeqStuck`) and `defeqBody`, at renamed
arguments over related core records and environments. Here the
injectivity of the renaming on good keys is what keeps every equality test
answering alike.
-/

set_option linter.unusedSimpArgs false

set_option linter.unusedSectionVars false

namespace Ix.Kernel

variable {md md' : Mode} {f : md.Id → md'.Id} {P : KeyScope md}
variable {L : Env md → Env md' → Prop} [LinkPush P f L]
variable {env : Env md} {env' : Env md'}
variable {r : (CoreFns md) (CheckM md)} {r' : (CoreFns md') (CheckM md')}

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

/-! ## Readers of the lazy-delta loop -/

@[simp] theorem Expr.isNatZero_mapKeys (e : Expr md) : (e.mapKeys f).isNatZero = e.isNatZero := by
  cases e with
  | const c us => cases us <;> simp [Expr.isNatZero, Expr.mapKeys]
  | lit l =>
    rcases l with ⟨_ | _⟩ | _ <;> simp [Expr.isNatZero, Expr.mapKeys]
  | _ => simp [Expr.isNatZero, Expr.mapKeys]

@[simp] theorem Expr.isLit_mapKeys (e : Expr md) : (e.mapKeys f).isLit = e.isLit := by
  cases e <;> simp [Expr.isLit, Expr.mapKeys]

theorem Expr.natPred?_mapKeys (e : Expr md) :
    (e.mapKeys f).natPred? = e.natPred?.map (Expr.mapKeys f) := by
  cases e with
  | lit l =>
    cases l with
    | natVal n => cases n <;> rfl
    | strVal _ => rfl
  | app fn x =>
    cases fn with
    | const c us =>
      cases us with
      | nil => by_cases h : c = natSuccName <;> simp [Expr.natPred?, Expr.mapKeys, h]
      | cons _ _ => rfl
    | _ => rfl
  | _ => rfl

theorem Expr.natPred?_good {e x : Expr md} (he : e.Good P) (h : e.natPred? = some x) :
    x.Good P := by
  cases e with
  | lit l =>
    cases l with
    | natVal n => cases n <;> simp [Expr.natPred?] at h; subst h; trivial
    | strVal _ => simp [Expr.natPred?] at h
  | app fn y =>
    cases fn with
    | const c us =>
      cases us with
      | nil =>
        simp only [Expr.natPred?] at h
        split at h
        · cases h; exact he.2
        · cases h
      | cons _ _ => simp [Expr.natPred?] at h
    | _ => simp [Expr.natPred?] at h
  | _ => simp [Expr.natPred?] at h

@[simp] theorem Expr.headIsProj_mapKeys (e : Expr md) :
    (e.mapKeys f).headIsProj = e.headIsProj := by
  unfold Expr.headIsProj
  rw [← Expr.mapKeys_getAppFn]
  cases e.getAppFn <;> rfl

/-- A lazy-delta step's outcome, renamed. -/
@[simp] def DeltaStep.mapKeys (f : md.Id → md'.Id) : DeltaStep md → DeltaStep md'
  | .cont a b => .cont (a.mapKeys f) (b.mapKeys f)
  | .eq => .eq
  | .diff => .diff
  | .unknown => .unknown

/-- A lazy-delta step's outcome carries good terms. -/
@[simp] def DeltaStep.Good (P : KeyScope md) : DeltaStep md → Prop
  | .cont a b => a.Good P ∧ b.Good P
  | _ => True

/-- A lazy-delta loop's outcome, renamed. -/
@[simp] def LazyRes.mapKeys (f : md.Id → md'.Id) : LazyRes md → LazyRes md'
  | .verdict v => .verdict v
  | .unknown a b => .unknown (a.mapKeys f) (b.mapKeys f)

/-- A lazy-delta loop's outcome carries good terms. -/
@[simp] def LazyRes.Good (P : KeyScope md) : LazyRes md → Prop
  | .verdict _ => True
  | .unknown a b => a.Good P ∧ b.Good P

/-! ## The pieces of the body -/

theorem quickDefEq_sim (mode : CheckMode) (hE : EnvRelG P f L env env') (hr : CoreSim P f r r')
    (d : Nat) {a b : Expr md} (ha : a.Good P) (hb : b.Good P) :
    SimV (quickDefEq mode r d a b) (quickDefEq mode r' d (a.mapKeys f) (b.mapKeys f)) := by
  unfold quickDefEq
  rw [Expr.mapKeys_beq hE.inj ha hb]
  refine SimE.ite Iff.rfl (fun _ => SimV.pureT _) (fun _ => ?_)
  rcases a with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    rcases b with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [Expr.mapKeys] <;>
    first
      | exact SimV.pureT _
      | exact SimE.bind (SimE.liftFueled _ _) (fun _ _ => SimV.pureT _)
      | (refine SimE.bind (hr.defeq d _ _ ha.1 hb.1) (fun _ _ => ?_)
         refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimV.pureT _)
         refine SimE.bind (SimE.congr (by simp)
           (hr.defeq (d + 1) _ _ (Expr.Good.instantiate1 (v := .fvar d _) ha.2 hb.1 0)
             (Expr.Good.instantiate1 (v := .fvar d _) hb.2 hb.1 0))) (fun _ _ => ?_)
         refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimV.pureT _)
         exact SimE.ite Iff.rfl (fun _ => SimE.throw') (fun _ => SimV.pureT _))

theorem defeqOffset_sim (hr : CoreSim P f r r') (d : Nat) {a b : Expr md}
    (ha : a.Good P) (hb : b.Good P) :
    SimV (defeqOffset r d a b) (defeqOffset r' d (a.mapKeys f) (b.mapKeys f)) := by
  unfold defeqOffset
  simp only [Expr.isNatZero_mapKeys, Expr.isLit_mapKeys, Expr.natPred?_mapKeys]
  refine SimE.ite Iff.rfl (fun _ => SimV.pureT _) (fun _ => ?_)
  refine SimE.ite Iff.rfl (fun _ => SimV.pureT _) (fun _ => ?_)
  cases hx : a.natPred? <;> cases hy : b.natPred? <;> simp only [Option.map] <;>
    try exact SimV.pureT _
  exact SimE.bind (hr.defeq d _ _ (Expr.natPred?_good ha hx) (Expr.natPred?_good hb hy))
    (fun _ _ => SimV.pureT _)

theorem tryUnfoldProjApp_sim (hE : EnvRelG P f L env env') (hr : CoreSim P f r r') (d : Nat)
    {e : Expr md} (he : e.Good P) :
    SimO P f (tryUnfoldProjApp r d e) (tryUnfoldProjApp r' d (e.mapKeys f)) := by
  unfold tryUnfoldProjApp
  rw [Expr.headIsProj_mapKeys]
  refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => SimE.pure' (fun _ h => nomatch h) rfl)
  refine SimE.bind (hr.whnfCore false d e he) (fun e' he' => ?_)
  rw [Expr.mapKeys_beq hE.inj he' he]
  exact SimE.ite Iff.rfl (fun _ => SimE.pure' (fun _ h => nomatch h) rfl)
    (fun _ => SimE.pure' (fun x hx => by cases hx; exact he') rfl)

theorem deltaQuick_sim (mode : CheckMode) (hE : EnvRelG P f L env env') (hr : CoreSim P f r r')
    (d : Nat) {a b : Expr md} (ha : a.Good P) (hb : b.Good P) :
    SimE (DeltaStep.Good P) (DeltaStep.mapKeys f) (deltaQuick mode r d a b)
      (deltaQuick mode r' d (a.mapKeys f) (b.mapKeys f)) := by
  unfold deltaQuick
  refine SimE.bind (quickDefEq_sim mode hE hr d ha hb) (fun o _ => ?_)
  rcases o with _ | _ | _
  · exact SimE.pure' ⟨ha, hb⟩ rfl
  · exact SimE.pure' trivial rfl
  · exact SimE.pure' trivial rfl

theorem lazyDeltaStep_sim (mode : CheckMode) (hE : EnvRelG P f L env env')
    (hr : CoreSim P f r r') (d : Nat) {a b : Expr md} (ha : a.Good P) (hb : b.Good P) :
    SimE (DeltaStep.Good P) (DeltaStep.mapKeys f) (lazyDeltaStep mode r env d a b)
      (lazyDeltaStep mode r' env' d (a.mapKeys f) (b.mapKeys f)) := by
  unfold lazyDeltaStep
  simp only [unfoldableHead_ren hE ha, unfoldableHead_ren hE hb,
    headHint_ren hE ha, headHint_ren hE hb, sameConstHeads_ren hE.inj ha hb,
    unfoldDefinition_ren hE ha, unfoldDefinition_ren hE hb]
  cases hu₁ : unfoldableHead env a <;> cases hu₂ : unfoldableHead env b <;> simp only
  · exact SimE.pure' trivial rfl
  · refine SimE.bind (tryUnfoldProjApp_sim hE hr d ha) (fun o ho => ?_)
    cases o with
    | some a₂ => exact deltaQuick_sim mode hE hr d (ho a₂ rfl) hb
    | none =>
      cases hd : unfoldDefinition env b with
      | none => exact SimE.pure' trivial rfl
      | some b₂ =>
        refine SimE.bind (hr.whnfCore true d b₂ (unfoldDefinition_good hE hb hd))
          (fun b₃ hb₃ => ?_)
        exact deltaQuick_sim mode hE hr d ha hb₃
  · refine SimE.bind (tryUnfoldProjApp_sim hE hr d hb) (fun o ho => ?_)
    cases o with
    | some b₂ => exact deltaQuick_sim mode hE hr d ha (ho b₂ rfl)
    | none =>
      cases hd : unfoldDefinition env a with
      | none => exact SimE.pure' trivial rfl
      | some a₂ =>
        refine SimE.bind (hr.whnfCore true d a₂ (unfoldDefinition_good hE ha hd))
          (fun a₃ ha₃ => ?_)
        exact deltaQuick_sim mode hE hr d ha₃ hb
  · refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => ?_)
    · cases hd : unfoldDefinition env a with
      | none => exact SimE.pure' trivial rfl
      | some a₂ =>
        refine SimE.bind (hr.whnfCore true d a₂ (unfoldDefinition_good hE ha hd))
          (fun a₃ ha₃ => ?_)
        exact deltaQuick_sim mode hE hr d ha₃ hb
    refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => ?_)
    · cases hd : unfoldDefinition env b with
      | none => exact SimE.pure' trivial rfl
      | some b₂ =>
        refine SimE.bind (hr.whnfCore true d b₂ (unfoldDefinition_good hE hb hd))
          (fun b₃ hb₃ => ?_)
        exact deltaQuick_sim mode hE hr d ha hb₃
    refine SimE.bind (?_ : SimV _ _) (fun ok _ => ?_)
    · exact SimE.ite Iff.rfl (fun _ => defeqSpine_sim hE hr d ha hb) (fun _ => SimV.pureT false)
    refine SimE.ite Iff.rfl (fun _ => SimE.pure' trivial rfl) (fun _ => ?_)
    cases hd₁ : unfoldDefinition env a <;> cases hd₂ : unfoldDefinition env b <;>
      try exact SimE.pure' trivial rfl
    refine SimE.bind (hr.whnfCore true d _ (unfoldDefinition_good hE ha hd₁)) (fun a₃ ha₃ => ?_)
    refine SimE.bind (hr.whnfCore true d _ (unfoldDefinition_good hE hb hd₂)) (fun b₃ hb₃ => ?_)
    exact deltaQuick_sim mode hE hr d ha₃ hb₃

theorem lazyDeltaReduction_sim (mode : CheckMode) (hE : EnvRelG P f L env env')
    (hr : CoreSim P f r r') (d : Nat) :
    ∀ (n : Nat) {a b : Expr md}, a.Good P → b.Good P →
      SimE (LazyRes.Good P) (LazyRes.mapKeys f) (lazyDeltaReduction mode r env d n a b)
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
      exact SimE.bind (hr.defeq d _ _ (ho₁ a₂ rfl) hb) (fun _ _ => SimE.pure' trivial rfl)
    | none =>
    simp only [Option.map_none]
    refine SimE.bind (?_ : SimO P f _ _) (fun o₂ ho₂ => ?_)
    · exact SimE.ite Iff.rfl (fun _ => reduceNat_sim hE hr d hb)
        (fun _ => SimE.pure' (fun _ h => nomatch h) rfl)
    cases o₂ with
    | some b₂ =>
      exact SimE.bind (hr.defeq d _ _ ha (ho₂ b₂ rfl)) (fun _ _ => SimE.pure' trivial rfl)
    | none =>
    simp only [Option.map_none]
    refine SimE.bind (lazyDeltaStep_sim mode hE hr d ha hb) (fun s hs => ?_)
    cases s with
    | cont a' b' => exact lazyDeltaReduction_sim mode hE hr d n hs.1 hs.2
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
    refine SimE.bind (lazyDeltaStep_sim mode hE hr d ha hb) (fun s hs => ?_)
    cases s
    case cont a' b' => exact lazyDeltaProjReduction_sim mode hE hr d hsn i n hs.1 hs.2
    case eq => exact SimV.pureT true
    all_goals
      simp only [DeltaStep.mapKeys]
      refine SimE.bind (reduceProjCore_sim mode hE hr d hsn i ha) (fun o ho => ?_)
      cases o with
      | none => exact hr.defeq d _ _ ha hb
      | some x =>
        refine SimE.bind (reduceProjCore_sim mode hE hr d hsn i hb) (fun o' ho' => ?_)
        cases o' with
        | none => exact hr.defeq d _ _ ha hb
        | some y => exact hr.defeq d _ _ (ho x rfl) (ho' y rfl)

theorem defeqProjPair_sim (mode : CheckMode) (hE : EnvRelG P f L env env')
    (hr : CoreSim P f r r') (d : Nat) {a b : Expr md} (ha : a.Good P) (hb : b.Good P) :
    SimV (defeqProjPair mode r env d a b)
      (defeqProjPair mode r' env' d (a.mapKeys f) (b.mapKeys f)) := by
  unfold defeqProjPair
  cases a <;> cases b <;> first | exact SimV.pureT false | skip
  rename_i s₁ i₁ e₁ s₂ i₂ e₂
  simp only [Expr.mapKeys]
  rw [Key.map_beq hE.inj ha.1 hb.1]
  exact SimE.ite Iff.rfl
    (fun _ => lazyDeltaProjReduction_sim mode hE hr d ha.1 i₁ _ ha.2 hb.2)
    (fun _ => SimV.pureT false)

theorem defeqStuck_sim (mode : CheckMode) (hE : EnvRelG P f L env env')
    (hr : CoreSim P f r r') (d : Nat) {a b : Expr md} (ha : a.Good P) (hb : b.Good P) :
    SimV (defeqStuck mode r env d a b)
      (defeqStuck mode r' env' d (a.mapKeys f) (b.mapKeys f)) := by
  unfold defeqStuck
  rcases a with _ | _ | _ | ⟨ca, usa⟩ | ⟨fa, xa⟩ | _ | _ | _ | ⟨n | s⟩ | _ <;>
    rcases b with _ | _ | _ | ⟨cb, usb⟩ | ⟨fb, xb⟩ | _ | _ | _ | ⟨n' | s'⟩ | _ <;>
    simp only [Expr.mapKeys] <;>
    first
      | exact stuckIrrel_sim mode hE hr d ha hb
      | exact SimV.pureT _
      | (refine SimE.bind (etaCert_sim mode hr d _ ha.1 ha.2 hb) (fun _ _ => ?_)
         exact SimE.ite Iff.rfl (fun _ => SimV.pureT true)
           (fun _ => stuckIrrel_sim mode hE hr d ha hb))
      | (refine SimE.bind (etaCert_sim mode hr d _ hb.1 hb.2 ha) (fun _ _ => ?_)
         exact SimE.ite Iff.rfl (fun _ => SimV.pureT true)
           (fun _ => stuckIrrel_sim mode hE hr d ha hb))
      | exact SimE.ite Iff.rfl (fun _ => SimV.pureT true)
          (fun _ => stuckIrrel_sim mode hE hr d ha hb)
      | (simp only [Expr.app_mapKeys_fold, Expr.getAppArgs_mapKeys, List.length_map,
           ← Expr.mapKeys_getAppFn]
         refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => stuckIrrel_sim mode hE hr d ha hb)
         refine SimE.bind (hr.defeq d _ _ (Expr.Good.getAppFn ha) (Expr.Good.getAppFn hb))
           (fun _ _ => ?_)
         refine SimE.ite Iff.rfl (fun _ => ?_) (fun _ => stuckIrrel_sim mode hE hr d ha hb)
         refine SimE.bind (defEqList_sim hr d _ _ (Expr.Good.getAppArgs ha)
           (Expr.Good.getAppArgs hb)) (fun _ _ => ?_)
         exact SimE.ite Iff.rfl (fun _ => SimV.pureT true)
           (fun _ => stuckIrrel_sim mode hE hr d ha hb))
      | skip
  case lit.strVal.app =>
    rcases fb with _ | _ | _ | ⟨c, us⟩ | _ | _ | _ | _ | _ | _ <;>
      simp only [Expr.mapKeys] <;>
      first
        | exact stuckIrrel_sim mode hE hr d ha hb
        | exact SimE.ite (by simp [strLitSupported_ren hE ha])
            (fun _ => SimE.congr (by simp)
              (hr.defeq d _ _ (strLitToConstructor_good hE.pre ha s) hb))
            (fun _ => stuckIrrel_sim mode hE hr d ha hb)
  case app.lit.strVal =>
    rcases fa with _ | _ | _ | ⟨c, us⟩ | _ | _ | _ | _ | _ | _ <;>
      simp only [Expr.mapKeys] <;>
      first
        | exact stuckIrrel_sim mode hE hr d ha hb
        | exact SimE.ite (by simp [strLitSupported_ren hE hb])
            (fun _ => SimE.congr (by simp)
              (hr.defeq d _ _ ha (strLitToConstructor_good hE.pre hb s')))
            (fun _ => stuckIrrel_sim mode hE hr d ha hb)
  case const.const =>
    have hca : ca.Good P := ha
    have hcb : cb.Good P := hb
    refine SimE.ite (Key.map_eq_map_iff hE.inj hca hcb).symm (fun _ => ?_)
      (fun _ => stuckIrrel_sim mode hE hr d ha hb)
    refine SimE.bind (SimE.liftFueled _ _) (fun _ _ => ?_)
    exact SimE.ite Iff.rfl (fun _ => SimV.pureT true)
      (fun _ => stuckIrrel_sim mode hE hr d ha hb)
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
  refine SimE.bind (lazyDeltaReduction_sim mode hE hr d _ ha' hb') (fun res hres => ?_)
  cases res with
  | verdict v => exact SimV.pureT v
  | unknown a₁ b₁ =>
  obtain ⟨ha₁, hb₁⟩ := hres
  simp only [LazyRes.mapKeys]
  refine SimE.bind (defeqProjPair_sim mode hE hr d ha₁ hb₁) (fun ok₂ _ => ?_)
  refine SimE.ite Iff.rfl (fun _ => SimV.pureT true) (fun _ => ?_)
  simp only [Expr.headIsProj_mapKeys]
  refine SimE.ite Iff.rfl (fun _ => defeqStuck_sim mode hE hr d ha₁ hb₁) (fun _ => ?_)
  refine SimE.bind (hr.whnfCore false d a₁ ha₁) (fun a₂ ha₂ => ?_)
  refine SimE.bind (hr.whnfCore false d b₁ hb₁) (fun b₂ hb₂ => ?_)
  rw [Expr.mapKeys_beq hE.inj ha₂ ha₁, Expr.mapKeys_beq hE.inj hb₂ hb₁]
  exact SimE.ite Iff.rfl (fun _ => defeqStuck_sim mode hE hr d ha₁ hb₁)
    (fun _ => hr.defeq d _ _ ha₂ hb₂)

end Ix.Kernel
