module

public import IxCK.Kernel.Checker.UniformFast
public import IxCK.Kernel.Verify.NativeFast
public import IxCK.Kernel.Verify.LevelFast
public import IxCK.Kernel.Verify.CheckerF

set_option linter.unusedSimpArgs false

public section

/-!
# Exact equivalence of first-order `blockParts?FO` and `checkBlockFast`

Proves:
* `blockParts?FO_eq`:
  `blockParts?FO nPd block = blockParts? nPd block`
* `checkBlockFast_eq`:
  `checkBlockFast env block p₀ natOps = checkBlock (fastOpsSilentNat natOps fastCheckFuel false) env block p₀`

Zero `sorry`, strictly standard axioms (`[propext, Classical.choice, Quot.sound]`).
-/

namespace Ix.Kernel

/-! ## `SilentM` and `CoreFinal` reduction helpers -/

private theorem silentM_bind_eq {α β : Type} (x : SilentM md α) (f : α → SilentM md β) :
    (x >>= f) = match x with | .error () => .error () | .ok a => f a := by
  cases x with
  | error u => cases u; rfl
  | ok a => rfl

private theorem silentM_bind_ok {α β : Type} (a : α) (f : α → SilentM md β) :
    ((SilentM.ok a : SilentM md α) >>= f) = f a := rfl

private theorem silentM_bind_err {α β : Type} (f : α → SilentM md β) :
    ((SilentM.error () : SilentM md α) >>= f) = .error () := rfl

private theorem silentM_unwrapOr_eq {α : Type} (o : Option α) (err : CheckError md) :
    (unwrapOr o err : SilentM md α) = match o with | none => .error () | some a => .ok a := by
  cases o <;> rfl

private theorem silentM_throw_eq {α : Type} (err : CheckError md) :
    (throw err : SilentM md α) = .error () := rfl

private theorem silentM_pure_eq {α : Type} (a : α) :
    (pure a : SilentM md α) = .ok a := rfl

private theorem silentM_throw_bind {α β : Type} (err : CheckError md) (f : α → SilentM md β) :
    ((throw err : SilentM md α) >>= f) = .error () := rfl

private theorem silentM_pure_bind {α β : Type} (a : α) (f : α → SilentM md β) :
    ((pure a : SilentM md α) >>= f) = f a := rfl

private theorem unwrapOr_bind_silent {α β : Type} (o : Option α) (err : CheckError md)
    (f : α → SilentM md β) :
    ((unwrapOr o err : SilentM md α) >>= f) = match o with | none => .error () | some a => f a := by
  cases o <;> rfl

private theorem liftOptSilent_bind {α β : Type} (o : Option α) (f : α → SilentM md β) :
    (liftOptSilent (md := md) o >>= f) = match o with | none => .error () | some a => f a := by
  cases o <;> rfl

private theorem liftFueled_silent {α : Type} (what : String) (o : Option α) :
    (liftFueled what o : SilentM md α) = match o with | none => .error () | some a => .ok a := by
  cases o <;> rfl

private theorem liftFueled_bind_silent {α β : Type} (what : String) (o : Option α)
    (f : α → SilentM md β) :
    ((liftFueled what o : SilentM md α) >>= f) =
      match o with | none => .error () | some a => f a := by
  cases o <;> rfl

private theorem ite_not_bool {α : Sort _} (c : Bool) (a b : α) :
    (if (!c) = true then a else b) = (if c = true then b else a) := by
  cases c <;> rfl

private theorem silentM_forIn_nil {α : Type} (f : α → PUnit → SilentM md (ForInStep PUnit)) :
    (forIn ([] : List α) PUnit.unit f : SilentM md PUnit) = .ok PUnit.unit := rfl

private theorem silentM_forIn_cons_yield {α : Type} (x : α) (xs : List α)
    (act : α → SilentM md PUnit) :
    (forIn (x :: xs) PUnit.unit (fun a _ => do act a; pure (ForInStep.yield PUnit.unit)) :
      SilentM md PUnit) =
    match act x with
    | .error () => .error ()
    | .ok () =>
      forIn xs PUnit.unit (fun a _ => do act a; pure (ForInStep.yield PUnit.unit)) := by
  cases h : act x with
  | error u => cases u; simp [List.forIn_cons, h]
  | ok u => cases u; simp [List.forIn_cons, h]

private theorem fo_annotate (natOps : Bool) (env : Env md) (d : Nat) (e : Expr md) :
    (fastOpsSilentNat natOps fastCheckFuel false).annotate env d e =
      annotateFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) false d e :=
  (annotateFinal_at0With natOps (AllZeroSlots.mkTrieOfEnv env) fastCheckFuel false d e).symm

private theorem fo_inferType (natOps : Bool) (env : Env md) (d : Nat) (e : Expr md) :
    (fastOpsSilentNat natOps fastCheckFuel false).inferType env d e =
      inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) d e :=
  (inferFinal_eq_at0With natOps (AllZeroSlots.mkTrieOfEnv env) fastCheckFuel d e).symm

private theorem fo_isDefEq (natOps : Bool) (env : Env md) (d : Nat) (a b : Expr md) :
    (fastOpsSilentNat natOps fastCheckFuel false).isDefEq env d a b =
      isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) d a b :=
  (isDefEqFinal_at0With natOps (AllZeroSlots.mkTrieOfEnv env) fastCheckFuel d a b).symm

private theorem fo_ensureSort (natOps : Bool) (env : Env md) (d : Nat) (e : Expr md) :
    (fastOpsSilentNat natOps fastCheckFuel false).ensureSort env d e =
      ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) d e :=
  (ensureSortFinal_at0With natOps (AllZeroSlots.mkTrieOfEnv env) fastCheckFuel d e).symm

private theorem fo_whnf (natOps : Bool) (env : Env md) (d : Nat) (e : Expr md) :
    (fastOpsSilentNat natOps fastCheckFuel false).whnf env d e =
      whnfFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) d e :=
  (whnfFinal_at0With natOps (AllZeroSlots.mkTrieOfEnv env) fastCheckFuel d e).symm

private theorem fo_leqLevel (natOps : Bool) (l r : Level) :
    (fastOpsSilentNat (md := md) natOps fastCheckFuel false).leqLevel l r =
      liftOptSilent (Level.leqPure fastCheckFuel l r) := rfl

private theorem natBle_eq_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

private theorem natBlt_eq_decide (a b : Nat) : Nat.blt a b = decide (a < b) := by
  exact natBle_eq_decide (a + 1) b

private theorem mkFEnv_push_eq (env : Env md) (ci : ConstantInfo md) :
    (mkFEnv env).push ci = mkFEnv ⟨ci :: env.consts⟩ := rfl

/-! ## Section 1: Pure first-order `Level`, `Expr`, and `List` equalities -/

private theorem natBeq_eq_decide (a b : Nat) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, natBeq_eq_true, decide_eq_true_eq]

private theorem levelLeqFO_aux (fuel : Nat)
    (hCore : ∀ l r diff, levelLeqCoreFO fuel l r diff = Level.leqCore fuel l r diff) :
    (∀ p l r diff, levelLeqByCasesFO fuel p l r diff = Level.byCases fuel p l r diff) ∧
    (∀ l x y diff,
      (∀ a b, l = .imax a b → b = .zero ∨ ∃ s, b = .succ s) →
      levelLeqRightImaxFO fuel l x y diff = Level.imaxRules fuel l (.imax x y) diff) ∧
    (∀ a b r diff,
      (∀ x y, r ≠ .imax x y) →
      levelLeqLeftImaxFO fuel a b r diff = Level.imaxRules fuel (.imax a b) r diff) ∧
    (∀ a b x y diff,
      levelLeqImaxPairFO fuel a b x y diff = Level.imaxRules fuel (.imax a b) (.imax x y) diff) := by
  have hBC : ∀ p l r diff, levelLeqByCasesFO fuel p l r diff = Level.byCases fuel p l r diff := by
    intro p l r diff
    rw [levelLeqByCasesFO.eq_def, Level.byCases.eq_def]
    simp only [levelSimplifyFO_eq, levelSubstFO_eq, hCore]
    split <;> simp_all
  have hRight : ∀ l x y diff,
      (∀ a b, l = .imax a b → b = .zero ∨ ∃ s, b = .succ s) →
      levelLeqRightImaxFO fuel l x y diff = Level.imaxRules fuel l (.imax x y) diff := by
    intro l x y diff hl
    rw [levelLeqRightImaxFO.eq_def, Level.imaxRules.eq_def]
    cases l
    case imax a b =>
      rcases hl a b rfl with rfl | ⟨s, rfl⟩
      all_goals cases y <;> simp only [hBC, hCore, levelSimplifyFO_eq]
    all_goals cases y <;> simp only [hBC, hCore, levelSimplifyFO_eq]
  have hLeft : ∀ a b r diff,
      (∀ x y, r ≠ .imax x y) →
      levelLeqLeftImaxFO fuel a b r diff = Level.imaxRules fuel (.imax a b) r diff := by
    intro a b r diff hr
    rw [levelLeqLeftImaxFO.eq_def, Level.imaxRules.eq_def]
    cases r
    case imax x y => exact absurd rfl (hr x y)
    all_goals cases b <;> simp only [hBC, hCore, levelSimplifyFO_eq]
  have hPair : ∀ a b x y diff,
      levelLeqImaxPairFO fuel a b x y diff = Level.imaxRules fuel (.imax a b) (.imax x y) diff := by
    intro a b x y diff
    cases b
    case zero =>
      rw [levelLeqImaxPairFO.eq_def]
      simp only []
      rw [hRight (.imax a .zero) x y diff (fun _ _ h => by cases h; exact Or.inl rfl)]
    case succ s =>
      rw [levelLeqImaxPairFO.eq_def]
      simp only []
      rw [hRight (.imax a (.succ s)) x y diff (fun _ _ h => by cases h; exact Or.inr ⟨s, rfl⟩)]
    all_goals
      rw [levelLeqImaxPairFO.eq_def, Level.imaxRules.eq_def]
      cases y <;> simp only [hBC, hCore, levelSimplifyFO_eq]
  exact ⟨hBC, hRight, hLeft, hPair⟩

private theorem levelLeqCoreFO_eq (fuel : Nat) (l r : Level) (diff : Int) :
    levelLeqCoreFO fuel l r diff = Level.leqCore fuel l r diff := by
  induction fuel generalizing l r diff with
  | zero => rw [levelLeqCoreFO.eq_def, Level.leqCore.eq_def]
  | succ fuel ihCore =>
    obtain ⟨_, ihRight, ihLeft, ihPair⟩ := levelLeqFO_aux fuel ihCore
    rw [levelLeqCoreFO.eq_def, Level.leqCore.eq_def]
    simp only [levelIsZeroLitFO_eq, Bool.and_eq_true, decide_eq_true_eq]
    by_cases h1 : l = Level.zero ∧ diff ≥ 0
    · simp [h1]
    simp only [h1, ↓reduceIte]
    by_cases h2 : r = Level.zero ∧ diff < 0
    · simp [h2]
    simp only [h2, ↓reduceIte]
    rw [Level.rest.eq_def]
    cases l <;> cases r
    all_goals simp only [ihCore]
    case zero.zero => rw [Level.imaxRules.eq_def]
    case zero.imax x y => exact ihRight _ x y diff (fun _ _ h => by cases h)
    case param.imax a x y => exact ihRight _ x y diff (fun _ _ h => by cases h)
    case imax.zero a b => exact ihLeft a b _ diff (fun _ _ h => by cases h)
    case imax.param a b p => exact ihLeft a b _ diff (fun _ _ h => by cases h)
    case imax.max a b x y => exact ihLeft a b _ diff (fun _ _ h => by cases h)
    case imax.imax a b x y =>
      simp only [levelEqFO_eq, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, ihPair]
    case param.param a b => simp only [natBeq_eq_decide]
    all_goals (repeat' split) <;> simp_all [Level.geranLeqFO_eq]

private theorem levelIsEquivFO_eq (l r : Level) :
    levelIsEquivFO l r = Level.isEquiv l r := by
  unfold levelIsEquivFO Level.isEquiv Level.leq
  simp only [levelEqFO_eq, levelSimplifyFO_eq, levelLeqCoreFO_eq, bind, Option.bind, pure]
  by_cases h1 : (l == r) = true
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : Level.simplify l = Level.simplify r
    · simp [h2]
    · have h2f : (Level.simplify l == Level.simplify r) = false := beq_false_of_ne h2
      simp only [h2, h2f, Bool.false_eq_true, ↓reduceIte]
      cases Level.leqCore Level.defaultFuel (Level.simplify l) (Level.simplify r) 0 with
      | none => rfl
      | some b => cases b <;> rfl

private theorem levelIsEquivTrueFO_eq (l r : Level) :
    levelIsEquivTrueFO l r = (Level.isEquiv l r == some true) := by
  unfold levelIsEquivTrueFO
  rw [levelIsEquivFO_eq]
  cases Level.isEquiv l r with
  | none => rfl
  | some b => cases b <;> rfl

private theorem fvarRangeFO_eq : ∀ e : Expr md, fvarRangeFO e = e.fvarRange
  | .bvar _ => rfl
  | .fvar _ _ => rfl
  | .sort _ => rfl
  | .const _ _ => rfl
  | .lit _ => rfl
  | .app f a => by
    simp only [fvarRangeFO, Expr.fvarRange, natMaxFO_eq, fvarRangeFO_eq f, fvarRangeFO_eq a]
  | .lam t b _ => by
    simp only [fvarRangeFO, Expr.fvarRange, natMaxFO_eq, fvarRangeFO_eq t, fvarRangeFO_eq b]
  | .forallE t b _ => by
    simp only [fvarRangeFO, Expr.fvarRange, natMaxFO_eq, fvarRangeFO_eq t, fvarRangeFO_eq b]
  | .letE t v b _ => by
    simp only [fvarRangeFO, Expr.fvarRange, natMaxFO_eq,
      fvarRangeFO_eq t, fvarRangeFO_eq v, fvarRangeFO_eq b]
  | .proj _ _ e => by simp only [fvarRangeFO, Expr.fvarRange, fvarRangeFO_eq e]

private theorem fvarRangeFO_eq_fvarB (e : Expr md) : fvarRangeFO e = e.fvarB := by
  rw [fvarRangeFO_eq, Expr.fvarB_eq]

private def DepthMemoInv (memo : Std.HashMap (Expr md) Nat) : Prop :=
  ∀ (k : Expr md) (v : Nat), memo[k]? = some v → v = exprDepthFO k

private theorem DepthMemoInv.insert {memo : Std.HashMap (Expr md) Nat} (hm : DepthMemoInv memo)
    {e : Expr md} {r : Nat} (heq : r = exprDepthFO e) :
    DepthMemoInv (memo.insert e r) := by
  intro k v hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq; cases hk; rw [← eq_of_beq hbeq]; exact heq
  · exact hm k v hk

private theorem depthGo_spec :
    ∀ (e : Expr md) {memo : Std.HashMap (Expr md) Nat}, DepthMemoInv memo →
      (e.depthGo memo).1 = exprDepthFO e ∧ DepthMemoInv (e.depthGo memo).2 := by
  intro e
  induction e with
  | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ => intro memo hm; exact ⟨rfl, hm⟩
  | app f a ihf iha =>
    intro memo hm; rw [Expr.depthGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := ihf hm; obtain ⟨h3, h4⟩ := iha h2
      have hv : max (f.depthGo memo).1 (a.depthGo (f.depthGo memo).2).1 + 1 =
          exprDepthFO (.app f a) := by simp [exprDepthFO, natMaxFO_eq, h1, h3]
      exact ⟨hv, h4.insert hv⟩
  | lam t b bm iht ihb =>
    intro memo hm; rw [Expr.depthGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm; obtain ⟨h3, h4⟩ := ihb h2
      have hv : max (t.depthGo memo).1 (b.depthGo (t.depthGo memo).2).1 + 1 =
          exprDepthFO (.lam t b bm) := by simp [exprDepthFO, natMaxFO_eq, h1, h3]
      exact ⟨hv, h4.insert hv⟩
  | forallE t b bm iht ihb =>
    intro memo hm; rw [Expr.depthGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm; obtain ⟨h3, h4⟩ := ihb h2
      have hv : max (t.depthGo memo).1 (b.depthGo (t.depthGo memo).2).1 + 1 =
          exprDepthFO (.forallE t b bm) := by simp [exprDepthFO, natMaxFO_eq, h1, h3]
      exact ⟨hv, h4.insert hv⟩
  | letE t v b lm iht ihv ihb =>
    intro memo hm; rw [Expr.depthGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm; obtain ⟨h3, h4⟩ := ihv h2; obtain ⟨h5, h6⟩ := ihb h4
      have hv : max (max (t.depthGo memo).1 (v.depthGo (t.depthGo memo).2).1)
            (b.depthGo (v.depthGo (t.depthGo memo).2).2).1 + 1 =
          exprDepthFO (.letE t v b lm) := by simp [exprDepthFO, natMaxFO_eq, h1, h3, h5]
      exact ⟨hv, h6.insert hv⟩
  | proj s i x ihx =>
    intro memo hm; rw [Expr.depthGo]; split
    · rename_i r hh; exact ⟨hm _ _ hh, hm⟩
    · obtain ⟨h1, h2⟩ := ihx hm
      have hv : (x.depthGo memo).1 + 1 = exprDepthFO (.proj s i x) := by simp [exprDepthFO, h1]
      exact ⟨hv, h2.insert hv⟩

private theorem exprDepthFO_eq (e : Expr md) : exprDepthFO e = e.depth :=
  ((depthGo_spec e (memo := {}) (fun _ _ h => by simp at h)).1).symm

private theorem whnfWalkFuelFO_eq (e : Expr md) : whnfWalkFuelFO e = whnfWalkFuel e := by
  simp only [whnfWalkFuelFO, whnfWalkFuel, exprDepthFO_eq]

private theorem piBindersFO_eq : ∀ e : Expr md, piBindersFO e = e.piBinders
  | .forallE ty b m => by
    simp only [piBindersFO, Expr.piBinders, piBindersFO_eq b]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

private theorem piResultFO_eq : ∀ e : Expr md, piResultFO e = e.piResult
  | .forallE _ b _ => piResultFO_eq b
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

private theorem fvarTypeDFO_eq : ∀ e : Expr md, fvarTypeDFO e = e.fvarTypeD
  | .fvar _ _ | .bvar _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _
  | .forallE _ _ _ | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

private theorem eraseFvarTypesFO_eq : ∀ e : Expr md, eraseFvarTypesFO e = e.eraseFvarTypes
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by
    simp only [eraseFvarTypesFO, Expr.eraseFvarTypes, eraseFvarTypesFO_eq f, eraseFvarTypesFO_eq a]
  | .lam t b _ => by
    simp only [eraseFvarTypesFO, Expr.eraseFvarTypes, eraseFvarTypesFO_eq t, eraseFvarTypesFO_eq b]
  | .forallE t b _ => by
    simp only [eraseFvarTypesFO, Expr.eraseFvarTypes, eraseFvarTypesFO_eq t, eraseFvarTypesFO_eq b]
  | .letE t v b _ => by
    simp only [eraseFvarTypesFO, Expr.eraseFvarTypes,
      eraseFvarTypesFO_eq t, eraseFvarTypesFO_eq v, eraseFvarTypesFO_eq b]
  | .proj _ _ e => by simp only [eraseFvarTypesFO, Expr.eraseFvarTypes, eraseFvarTypesFO_eq e]

private theorem lowerBVarsFO_eq (amount : Nat) :
    ∀ (cutoff : Nat) (e : Expr md), lowerBVarsFO amount cutoff e = e.lowerBVars amount cutoff
  | cutoff, .bvar i => by
    simp only [lowerBVarsFO, Expr.lowerBVars, natBle_eq_decide]
    by_cases h : cutoff + amount ≤ i <;> simp [h]
  | _, .fvar _ _ | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | cutoff, .app f a => by
    simp only [lowerBVarsFO, Expr.lowerBVars,
      lowerBVarsFO_eq amount cutoff f, lowerBVarsFO_eq amount cutoff a]
  | cutoff, .lam t b _ => by
    simp only [lowerBVarsFO, Expr.lowerBVars,
      lowerBVarsFO_eq amount cutoff t, lowerBVarsFO_eq amount (cutoff + 1) b]
  | cutoff, .forallE t b _ => by
    simp only [lowerBVarsFO, Expr.lowerBVars,
      lowerBVarsFO_eq amount cutoff t, lowerBVarsFO_eq amount (cutoff + 1) b]
  | cutoff, .letE t v b _ => by
    simp only [lowerBVarsFO, Expr.lowerBVars,
      lowerBVarsFO_eq amount cutoff t, lowerBVarsFO_eq amount cutoff v,
      lowerBVarsFO_eq amount (cutoff + 1) b]
  | cutoff, .proj _ _ e => by
    simp only [lowerBVarsFO, Expr.lowerBVars, lowerBVarsFO_eq amount cutoff e]

private theorem mapLowerBVarsFO_eq (amount cutoff : Nat) :
    ∀ es : List (Expr md),
      mapLowerBVarsFO amount cutoff es = es.map (Expr.lowerBVars amount cutoff)
  | [] => rfl
  | e :: rest => by
    simp only [mapLowerBVarsFO, List.map_cons, lowerBVarsFO_eq,
      mapLowerBVarsFO_eq amount cutoff rest]

private theorem closeTelescopeFO_eq :
    ∀ (bs : List (Expr md × BinderMeta)) (i : Nat) (body : Expr md),
      closeTelescopeFO bs i body = closeTelescope bs i body
  | [], _, _ => rfl
  | (dom, bm) :: bs, i, body => by
    simp only [closeTelescopeFO, closeTelescope, abstract1FO_eq,
      closeTelescopeFO_eq bs (i + 1) body]

private theorem closeLamsFO_eq :
    ∀ (bs : List (Expr md × BinderMeta)) (i : Nat) (body : Expr md),
      closeLamsFO bs i body = closeLams bs i body
  | [], _, _ => rfl
  | (dom, bm) :: bs, i, body => by
    simp only [closeLamsFO, closeLams, abstract1FO_eq,
      closeLamsFO_eq bs (i + 1) body]

private theorem instPisWithFO_eq :
    ∀ (as : List (Expr md)) (e : Expr md), instPisWithFO as e = instPisWith as e
  | [], _ => rfl
  | a :: as, e => by
    cases e with
    | forallE _ body _ =>
      simp only [instPisWithFO, instPisWith, instantiate1FO_eq, instPisWithFO_eq as]
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl

private theorem memberFreeFO_eq (names : List (Key md)) :
    ∀ e : Expr md, memberFreeFO names e = e.memberFree names
  | .bvar _ | .sort _ | .fvar _ _ | .lit _ => rfl
  | .const _ _ => by simp only [memberFreeFO, Expr.memberFree, keyListContainsFO_eq]
  | .app f a => by
    simp only [memberFreeFO, Expr.memberFree, memberFreeFO_eq names f, memberFreeFO_eq names a]
  | .lam t b _ => by
    simp only [memberFreeFO, Expr.memberFree, memberFreeFO_eq names t, memberFreeFO_eq names b]
  | .forallE t b _ => by
    simp only [memberFreeFO, Expr.memberFree, memberFreeFO_eq names t, memberFreeFO_eq names b]
  | .letE t v b _ => by
    simp only [memberFreeFO, Expr.memberFree,
      memberFreeFO_eq names t, memberFreeFO_eq names v, memberFreeFO_eq names b]
  | .proj _ _ e => by
    simp only [memberFreeFO, Expr.memberFree, keyListContainsFO_eq, memberFreeFO_eq names e]

private theorem mentionsAnyConstFO_eq (names : List (Key md)) :
    ∀ e : Expr md, mentionsAnyConstFO names e = e.mentionsAnyConst names
  | .bvar _ | .sort _ | .lit _ => rfl
  | .const _ _ => by simp only [mentionsAnyConstFO, Expr.mentionsAnyConst, keyListContainsFO_eq]
  | .fvar _ ty => by
    simp only [mentionsAnyConstFO, Expr.mentionsAnyConst, mentionsAnyConstFO_eq names ty]
  | .app f a => by
    simp only [mentionsAnyConstFO, Expr.mentionsAnyConst,
      mentionsAnyConstFO_eq names f, mentionsAnyConstFO_eq names a]
  | .lam t b _ => by
    simp only [mentionsAnyConstFO, Expr.mentionsAnyConst,
      mentionsAnyConstFO_eq names t, mentionsAnyConstFO_eq names b]
  | .forallE t b _ => by
    simp only [mentionsAnyConstFO, Expr.mentionsAnyConst,
      mentionsAnyConstFO_eq names t, mentionsAnyConstFO_eq names b]
  | .letE t v b _ => by
    simp only [mentionsAnyConstFO, Expr.mentionsAnyConst,
      mentionsAnyConstFO_eq names t, mentionsAnyConstFO_eq names v, mentionsAnyConstFO_eq names b]
  | .proj _ _ e => by
    simp only [mentionsAnyConstFO, Expr.mentionsAnyConst, keyListContainsFO_eq,
      mentionsAnyConstFO_eq names e]

private theorem mentionsAnyConstFO_eq_memo (names : List (Key md)) (e : Expr md) :
    mentionsAnyConstFO names e = e.mentionsAnyConstMemo names := by
  rw [mentionsAnyConstFO_eq, Expr.mentionsAnyConstMemo_eq]

private theorem nestOccFO_eq (names : List (Key md)) (lo hi : Nat) :
    ∀ e : Expr md, nestOccFO names lo hi e = e.nestOcc names lo hi
  | .bvar _ | .sort _ | .lit _ => rfl
  | .const _ _ => by simp only [nestOccFO, Expr.nestOcc, keyListContainsFO_eq]
  | .fvar i _ => by
    simp only [nestOccFO, Expr.nestOcc, natBle_eq_decide, natBlt_eq_decide]
    by_cases h1 : lo ≤ i <;> by_cases h2 : i < hi <;> simp [h1, h2]
  | .app f a => by
    simp only [nestOccFO, Expr.nestOcc,
      nestOccFO_eq names lo hi f, nestOccFO_eq names lo hi a]
  | .lam t b _ => by
    simp only [nestOccFO, Expr.nestOcc,
      nestOccFO_eq names lo hi t, nestOccFO_eq names lo hi b]
  | .forallE t b _ => by
    simp only [nestOccFO, Expr.nestOcc,
      nestOccFO_eq names lo hi t, nestOccFO_eq names lo hi b]
  | .letE t v b _ => by
    simp only [nestOccFO, Expr.nestOcc,
      nestOccFO_eq names lo hi t, nestOccFO_eq names lo hi v, nestOccFO_eq names lo hi b]
  | .proj _ _ e => by
    simp only [nestOccFO, Expr.nestOcc, keyListContainsFO_eq, nestOccFO_eq names lo hi e]

private theorem nestOccFO_eq_memo (names : List (Key md)) (lo hi : Nat) (e : Expr md) :
    nestOccFO names lo hi e = e.nestOccMemo names lo hi := by
  rw [nestOccFO_eq, Expr.nestOccMemo_eq]

private theorem piDomsOccFO_eq (names : List (Key md)) (lo hi : Nat) :
    ∀ (n : Nat) (e : Expr md), piDomsOccFO names lo hi n e = e.piDomsOcc names lo hi n
  | 0, _ => rfl
  | n + 1, e => by
    cases e with
    | forallE d b _ =>
      simp only [piDomsOccFO, Expr.piDomsOcc, nestOccFO_eq_memo, piDomsOccFO_eq names lo hi n b]
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl

private theorem piDomsMentionAnyFO_eq (names : List (Key md)) :
    ∀ e : Expr md, piDomsMentionAnyFO names e = e.piDomsMentionAny names
  | .forallE ty b _ => by
    simp only [piDomsMentionAnyFO, Expr.piDomsMentionAny, mentionsAnyConstFO_eq_memo,
      piDomsMentionAnyFO_eq names b]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

private theorem keyListFindIdxFO_eq (target : Key md) :
    ∀ (idx : Nat) (xs : List (Key md)),
      keyListFindIdxFO target idx xs = (xs.findIdx? (· == target)).map (idx + ·)
  | _, [] => rfl
  | idx, n :: rest => by
    simp only [keyListFindIdxFO, keyEqFO_eq, List.findIdx?_cons]
    cases h : (n == target) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, keyListFindIdxFO_eq target (idx + 1) rest,
        Option.map_map]
      cases rest.findIdx? (· == target) with
      | none => rfl
      | some j => simp only [Option.map_some, Function.comp_apply]; congr 1; omega

private theorem keyListFindIdxFO_zero (target : Key md) (xs : List (Key md)) :
    keyListFindIdxFO target 0 xs = xs.findIdx? (· == target) := by
  rw [keyListFindIdxFO_eq]; cases xs.findIdx? (· == target) <;> simp

private theorem natListFindIdxFO_eq (target : Nat) :
    ∀ (idx : Nat) (xs : List Nat),
      natListFindIdxFO target idx xs = (xs.findIdx? (· == target)).map (idx + ·)
  | _, [] => rfl
  | idx, n :: rest => by
    simp only [natListFindIdxFO, natBeq_eq_beq, List.findIdx?_cons]
    cases h : (n == target) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, natListFindIdxFO_eq target (idx + 1) rest,
        Option.map_map]
      cases rest.findIdx? (· == target) with
      | none => rfl
      | some j => simp only [Option.map_some, Function.comp_apply]; congr 1; omega

private theorem natListFindIdxFO_zero (target : Nat) (xs : List Nat) :
    natListFindIdxFO target 0 xs = xs.findIdx? (· == target) := by
  rw [natListFindIdxFO_eq]; cases xs.findIdx? (· == target) <;> simp

private theorem optNatEqFO_eq (a b : Option Nat) : optNatEqFO a b = (a == b) := by
  cases a with
  | none => cases b <;> rfl
  | some x => cases b with
    | none => rfl
    | some y => simp only [optNatEqFO, natBeq_eq_beq]; rfl

private theorem keyListContainsFO_symm (acc : List (Key md)) (a : Key md) :
    keyListContainsFO acc a = acc.any (fun b => a == b) := by
  induction acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [keyListContainsFO, keyEqFO_eq, List.any_cons, ih]
    rw [show (x == a) = (a == x) from
      Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact eq_comm)]

private theorem keyListEraseDupsLoopFO_eq :
    ∀ (xs acc : List (Key md)),
      keyListEraseDupsLoopFO xs acc = List.eraseDupsBy.loop (· == ·) xs acc
  | [], _ => rfl
  | a :: as, acc => by
    unfold keyListEraseDupsLoopFO List.eraseDupsBy.loop
    rw [keyListContainsFO_symm]
    cases acc.any (fun b => a == b) with
    | true => exact keyListEraseDupsLoopFO_eq as acc
    | false => exact keyListEraseDupsLoopFO_eq as (a :: acc)

private theorem keyListEraseDupsFO_eq (xs : List (Key md)) :
    keyListEraseDupsFO xs = xs.eraseDups :=
  keyListEraseDupsLoopFO_eq xs []

private theorem keyListFilterNeFO_eq (C : Key md) :
    ∀ xs : List (Key md), keyListFilterNeFO C xs = xs.filter (· != C)
  | [] => rfl
  | a :: as => by
    simp only [keyListFilterNeFO, List.filter_cons, keyEqFO_eq, keyListFilterNeFO_eq C as]
    cases h : (a == C) <;> simp [h, bne]

private theorem exprListGetLast?FO_eq :
    ∀ xs : List (Expr md), exprListGetLast?FO xs = xs.getLast?
  | [] => rfl
  | [_] => rfl
  | _ :: y :: rest => exprListGetLast?FO_eq (y :: rest)

private theorem binderListGetLast?FO_eq :
    ∀ xs : List (Expr md × BinderMeta), binderListGetLast?FO xs = xs.getLast?
  | [] => rfl
  | [_] => rfl
  | _ :: y :: rest => binderListGetLast?FO_eq (y :: rest)

private theorem replaceFVarsTableFO_eq (base : Nat) (tbl : List (Expr md)) :
    ∀ e : Expr md,
      replaceFVarsTableFO base tbl e =
        e.replaceFVars (fun i => if base ≤ i then tbl[i - base]? else none)
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar i ty => by
    simp only [replaceFVarsTableFO, Expr.replaceFVars, natBle_eq_decide]
    by_cases h : base ≤ i
    · simp only [h, decide_true, ↓reduceIte]
      cases tbl[i - base]? <;> rfl
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
  | .app a b => by
    simp only [replaceFVarsTableFO, Expr.replaceFVars,
      replaceFVarsTableFO_eq base tbl a, replaceFVarsTableFO_eq base tbl b]
  | .lam t b _ => by
    simp only [replaceFVarsTableFO, Expr.replaceFVars,
      replaceFVarsTableFO_eq base tbl t, replaceFVarsTableFO_eq base tbl b]
  | .forallE t b _ => by
    simp only [replaceFVarsTableFO, Expr.replaceFVars,
      replaceFVarsTableFO_eq base tbl t, replaceFVarsTableFO_eq base tbl b]
  | .letE t v b _ => by
    simp only [replaceFVarsTableFO, Expr.replaceFVars,
      replaceFVarsTableFO_eq base tbl t, replaceFVarsTableFO_eq base tbl v,
      replaceFVarsTableFO_eq base tbl b]
  | .proj _ _ e => by
    simp only [replaceFVarsTableFO, Expr.replaceFVars, replaceFVarsTableFO_eq base tbl e]

private theorem replaceFVars_congr {f g : Nat → Option (Expr md)} (h : ∀ i, f i = g i) :
    ∀ e : Expr md, e.replaceFVars f = e.replaceFVars g
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar i _ => by simp only [Expr.replaceFVars, h i]
  | .app a b => by simp only [Expr.replaceFVars, replaceFVars_congr h a, replaceFVars_congr h b]
  | .lam t b _ => by simp only [Expr.replaceFVars, replaceFVars_congr h t, replaceFVars_congr h b]
  | .forallE t b _ => by simp only [Expr.replaceFVars, replaceFVars_congr h t, replaceFVars_congr h b]
  | .letE t v b _ => by
    simp only [Expr.replaceFVars, replaceFVars_congr h t, replaceFVars_congr h v,
      replaceFVars_congr h b]
  | .proj _ _ e => by simp only [Expr.replaceFVars, replaceFVars_congr h e]

private theorem mapReplaceFVarsTableFO_eq (base : Nat) (tbl : List (Expr md)) :
    ∀ es : List (Expr md),
      mapReplaceFVarsTableFO base tbl es =
        es.map (Expr.replaceFVars (fun i => if base ≤ i then tbl[i - base]? else none))
  | [] => rfl
  | e :: rest => by
    simp only [mapReplaceFVarsTableFO, List.map_cons, replaceFVarsTableFO_eq,
      mapReplaceFVarsTableFO_eq base tbl rest]

private theorem phApp?FO_eq (b : Nat) :
    ∀ (n : Nat) (e : Expr md), phApp?FO b n e = e.phApp? b n
  | 0, e => by cases e <;> simp [phApp?FO, Expr.phApp?]
  | n + 1, e => by
    cases e
    case app f a =>
      cases a <;> simp [phApp?FO, Expr.phApp?, natBeq_eq_true, phApp?FO_eq b n f]
    all_goals simp [phApp?FO, Expr.phApp?]

private theorem appHoleCanon?FO_eq (names : List (Key md)) (us : List Level) (n : Nat) (e : Expr md) :
    appHoleCanon?FO names us n e = e.appHole? (nestCanonSub names us n) 0 n := by
  unfold appHoleCanon?FO Expr.appHole? nestCanonSub
  rw [phApp?FO_eq]
  cases e.phApp? 0 n with
  | none => rfl
  | some p =>
    simp only [Option.bind, levelListEqFO_eq, keyListFindIdxFO_zero]
    cases (p.2 == us) with
    | false => rfl
    | true => cases names.findIdx? (· == p.1) <;> rfl

private theorem replaceAppsCanonFO_eq (names : List (Key md)) (us : List Level) (n : Nat) :
    ∀ e : Expr md,
      replaceAppsCanonFO names us n e = e.replaceApps (nestCanonSub names us n) 0 n
  | .app a x => by
    simp only [replaceAppsCanonFO, Expr.replaceApps, appHoleCanon?FO_eq,
      replaceAppsCanonFO_eq names us n a, replaceAppsCanonFO_eq names us n x]
    cases (Expr.app a x).appHole? (nestCanonSub names us n) 0 n <;> rfl
  | .const c us' => by
    simp only [replaceAppsCanonFO, Expr.replaceApps, appHoleCanon?FO_eq]
    cases (Expr.const c us').appHole? (nestCanonSub names us n) 0 n <;> rfl
  | .lam t b _ => by
    simp only [replaceAppsCanonFO, Expr.replaceApps,
      replaceAppsCanonFO_eq names us n t, replaceAppsCanonFO_eq names us n b]
  | .forallE t b _ => by
    simp only [replaceAppsCanonFO, Expr.replaceApps,
      replaceAppsCanonFO_eq names us n t, replaceAppsCanonFO_eq names us n b]
  | .letE t v b _ => by
    simp only [replaceAppsCanonFO, Expr.replaceApps,
      replaceAppsCanonFO_eq names us n t, replaceAppsCanonFO_eq names us n v,
      replaceAppsCanonFO_eq names us n b]
  | .proj _ _ x => by
    simp only [replaceAppsCanonFO, Expr.replaceApps, replaceAppsCanonFO_eq names us n x]
  | .bvar _ | .fvar _ _ | .sort _ | .lit _ => rfl

private theorem replaceAppsCanonFO_eq_memo (names : List (Key md)) (us : List Level) (n : Nat)
    (e : Expr md) :
    replaceAppsCanonFO names us n e = e.replaceAppsMemo (nestCanonSub names us n) 0 n := by
  rw [replaceAppsCanonFO_eq, Expr.replaceAppsMemo_eq]

/-! ## Section 2: `BlockParts` equalities (`blockParts?FO_eq`) -/

private theorem blockSplitFO_eq :
    ∀ bs : List (ConstantInfo md), blockSplitFO bs = blockSplit bs
  | [] => rfl
  | ci :: rest => by
    unfold blockSplitFO blockSplit
    cases ci with
    | indInfo cv _ | ctorInfo cv _ _ | recInfo cv _ _ _ =>
      dsimp only; rw [blockSplitFO_eq rest]
      cases blockSplit rest <;> rfl
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | projInfo _ => rfl

private theorem recTargetOfFO_eq (names : List (Key md)) (mI : Nat) (ty : Expr md) :
    recTargetOfFO names mI ty = recTargetOf names mI ty := by
  unfold recTargetOfFO recTargetOf
  rw [stripPisFO_eq]
  rcases h : ty.stripPis mI with _ | ⟨xs, body⟩
  · rfl
  · cases body
    case forallE dom b m =>
      dsimp only
      cases dom.getAppFn
      case const n _ =>
        dsimp only; rw [keyListFindIdxFO_zero]
        cases names.findIdx? (· == n) <;> rfl
      all_goals rfl
    all_goals rfl

private theorem blockCountsFallbackFO_eq (nPd k nC nR : Nat) (r : Option (Nat × Nat)) :
    blockCountsFallbackFO nPd k nC nR r =
      match r with
      | none => none
      | some (mI, rP) =>
        if rP < nC + k || mI < rP then none
        else if rP - (nC + k) == nPd then some (nPd, mI - rP)
        else if k < nR && nPd + nR + nC ≤ rP then some (nPd, mI - rP)
        else none := by
  cases r with
  | none => rfl
  | some p =>
    simp only [blockCountsFallbackFO, natBlt_eq_decide, natBle_eq_decide, natBeq_eq_beq]

private theorem blockCounts?FO_eq (nPd k nC nR : Nat) (cvT : ConstantVal md)
    (r : Option (Nat × Nat)) :
    blockCounts?FO nPd k nC nR cvT r = blockCounts? nPd k nC nR cvT r := by
  unfold blockCounts?FO blockCounts?
  rw [stripPisFO_eq]
  cases cvT.type.stripPis nPd with
  | none => rfl
  | some _ =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, piBindersFO_eq]
    cases cvT.type.piBinders with
    | mk bs body =>
      cases body with
      | sort _ =>
        dsimp only; rw [natBle_eq_decide]
        by_cases h : nPd ≤ bs.length <;> simp [h]
      | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
      | letE _ _ _ _ | lit _ | proj _ _ _ =>
        exact blockCountsFallbackFO_eq nPd k nC nR r

private theorem memberIdxAt?FO_eq (names : List (Key md)) (lvls : List Level) (e : Expr md) :
    memberIdxAt?FO names lvls e = memberIdxAt? names lvls e := by
  cases e with
  | const n us => simp only [memberIdxAt?FO, memberIdxAt?, levelListEqFO_eq, keyListFindIdxFO_zero]
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
  | letE _ _ _ _ | lit _ | proj _ _ _ => rfl

private theorem levelParamsToLevels_eq' :
    ∀ lps : List LevelParam, levelParamsToLevels lps = lps.map Level.param
  | [] => rfl
  | p :: rest => by simp only [levelParamsToLevels, List.map_cons, levelParamsToLevels_eq' rest]

private theorem ctorMember?FO_eq (names : List (Key md)) (lps : List LevelParam) (nP : Nat)
    (c : ConstantVal md × Nat) :
    ctorMember?FO names lps nP c = ctorMember? names lps nP c := by
  unfold ctorMember?FO ctorMember?
  rw [stripPisFO_eq]
  cases c.1.type.stripPis (nP + c.2) with
  | none => rfl
  | some p => simp only [memberIdxAt?FO_eq, levelParamsToLevels_eq']

private theorem filterCtorMemberFO_eq (names : List (Key md)) (lps : List LevelParam) (nP m : Nat) :
    ∀ cs : List (ConstantVal md × Nat),
      filterCtorMemberFO names lps nP m cs =
        cs.filter fun c => ctorMember? names lps nP c == some m
  | [] => rfl
  | c :: rest => by
    simp only [filterCtorMemberFO, List.filter_cons, optNatEqFO_eq, ctorMember?FO_eq]
    cases (ctorMember? names lps nP c == some m) <;>
      simp [filterCtorMemberFO_eq names lps nP m rest]

private theorem blockGroupsAcc_eq (names : List (Key md)) (lps : List LevelParam) (nP : Nat)
    (cs : List (ConstantVal md × Nat)) :
    ∀ (k : Nat) (acc : List (List (ConstantVal md × Nat))),
      blockGroupsAcc names lps nP cs k acc =
        ((List.range k).map fun m => cs.filter fun c => ctorMember? names lps nP c == some m) ++ acc
  | 0, _ => rfl
  | m + 1, acc => by
    simp only [blockGroupsAcc, blockGroupsAcc_eq names lps nP cs m, filterCtorMemberFO_eq,
      List.range_succ, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append]

private theorem blockGroupsFO_eq (names : List (Key md)) (lps : List LevelParam) (nP k : Nat)
    (cs : List (ConstantVal md × Nat)) :
    blockGroupsFO names lps nP k cs = blockGroups names lps nP k cs := by
  unfold blockGroupsFO blockGroups
  simp only [natBeq_eq_beq, blockGroupsAcc_eq, List.append_nil]

private theorem findRecTargetFO_eq (names : List (Key md)) (m : Nat) :
    ∀ rs : List (ConstantVal md × Nat × Nat × List (RecRule md)),
      findRecTargetFO names m rs =
        (rs.find? fun q => recTargetOf names q.2.1 q.1.type == m).map fun q => (q.2.1, q.2.2.1)
  | [] => rfl
  | q :: rest => by
    simp only [findRecTargetFO, List.find?_cons, recTargetOfFO_eq, natBeq_eq_beq]
    cases (recTargetOf names q.2.1 q.1.type == m) <;> simp [findRecTargetFO_eq names m rest]

private theorem blockMemberCounts?FO_eq (nPd k nC : Nat) (names : List (Key md))
    (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))) :
    ∀ (m : Nat) (ts : List (ConstantVal md)),
      blockMemberCounts?FO nPd k nC names rs m ts = blockMemberCounts? nPd k nC names rs m ts
  | _, [] => rfl
  | m, cvT :: ts => by
    unfold blockMemberCounts?FO blockMemberCounts?
    simp only [findRecTargetFO_eq, blockCounts?FO_eq]
    cases blockCounts? nPd k nC rs.length cvT
        ((rs.find? fun q => recTargetOf names q.2.1 q.1.type == m).map fun q => (q.2.1, q.2.2.1)) with
    | none => rfl
    | some c =>
      rw [blockMemberCounts?FO_eq nPd k nC names rs (m + 1) ts]
      cases blockMemberCounts? nPd k nC names rs (m + 1) ts <;> rfl

private theorem mapCVNamesFO_eq :
    ∀ cvs : List (ConstantVal md), mapCVNamesFO cvs = cvs.map (·.name)
  | [] => rfl
  | _ :: rest => by simp only [mapCVNamesFO, List.map_cons, mapCVNamesFO_eq rest]

private theorem allCVNotReservedFO_eq :
    ∀ cvs : List (ConstantVal md),
      allCVNotReservedFO cvs = cvs.all fun c => reservedBasisNames.contains c.name == false
  | [] => rfl
  | c :: rest => by
    simp only [allCVNotReservedFO, List.all_cons, keyListContainsFO_eq, allCVNotReservedFO_eq rest]
    cases reservedBasisNames.contains c.name <;> rfl

private theorem allRecNotReservedFO_eq :
    ∀ rs : List (ConstantVal md × Nat × Nat × List (RecRule md)),
      allRecNotReservedFO rs = rs.all fun r => reservedBasisNames.contains r.1.name == false
  | [] => rfl
  | r :: rest => by
    simp only [allRecNotReservedFO, List.all_cons, keyListContainsFO_eq, allRecNotReservedFO_eq rest]
    cases reservedBasisNames.contains r.1.name <;> rfl

private theorem allCVLpsEqFO_eq (lps : List LevelParam) :
    ∀ cvs : List (ConstantVal md), allCVLpsEqFO lps cvs = cvs.all fun c => c.levelParams == lps
  | [] => rfl
  | _ :: rest => by
    simp only [allCVLpsEqFO, List.all_cons, natListEqFO_eq, allCVLpsEqFO_eq lps rest]

private theorem allShapeCtorsOk_eq' (nP : Nat) (lps : List LevelParam) :
    ∀ cs : List (ConstantVal md × Nat × Nat),
      allShapeCtorsOk nP lps cs =
        cs.all fun c => c.2.1 == nP && c.1.levelParams == lps &&
          reservedBasisNames.contains c.1.name == false
  | [] => rfl
  | c :: rest => by
    simp only [allShapeCtorsOk, List.all_cons, natBeq_eq_beq, natListEqFO_eq, keyListContainsFO_eq,
      allShapeCtorsOk_eq' nP lps rest]
    cases reservedBasisNames.contains c.1.name <;> simp

private theorem mapShapeCtors_eq' :
    ∀ cs : List (ConstantVal md × Nat × Nat),
      mapShapeCtors cs = cs.map fun c => (c.1, c.2.2)
  | [] => rfl
  | _ :: rest => by simp only [mapShapeCtors, List.map_cons, mapShapeCtors_eq' rest]

private theorem zipBlockMembersFO_eq :
    ∀ (cvs : List (ConstantVal md)) (ns : List Nat) (gs : List (List (ConstantVal md × Nat))),
      zipBlockMembersFO cvs ns gs =
        ((cvs.zip ns).zip gs).map fun a => (⟨a.1.1, a.1.2, a.2⟩ : MemberShape md)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | _ :: cvs, _ :: ns, _ :: gs => by
    simp only [zipBlockMembersFO, List.zip_cons_cons, List.map_cons, zipBlockMembersFO_eq cvs ns gs]

private theorem mapBlockRecsFO_eq (names : List (Key md)) :
    ∀ rs : List (ConstantVal md × Nat × Nat × List (RecRule md)),
      mapBlockRecsFO names rs =
        rs.map fun r => (⟨r.1, r.2.2.1, r.2.1, recTargetOf names r.2.1 r.1.type, r.2.2.2⟩ : RecShape md)
  | [] => rfl
  | _ :: rest => by
    simp only [mapBlockRecsFO, List.map_cons, recTargetOfFO_eq, mapBlockRecsFO_eq names rest]

private theorem blockShape?FO_eq (nPd : Nat) (block : List (ConstantInfo md)) :
    blockShape?FO nPd block = blockShape? nPd block := by
  unfold blockShape?FO blockShape?
  rw [blockSplitFO_eq]
  cases blockSplit block with
  | none => rfl
  | some q =>
    rcases q with ⟨cvTs, cs, rs⟩
    cases cvTs with
    | nil => rfl
    | cons cvT0 restT =>
      cases rs with
      | nil => rfl
      | cons r0 restR =>
        rcases r0 with ⟨cvR0, mI0, rP0, rules0⟩
        dsimp only
        rw [mapCVNamesFO_eq, blockMemberCounts?FO_eq]
        cases blockMemberCounts? nPd (cvT0 :: restT).length cs.length
            ((cvT0 :: restT).map (·.name)) ((cvR0, mI0, rP0, rules0) :: restR) 0 (cvT0 :: restT) with
        | none => rfl
        | some nIdxs =>
          dsimp only
          rw [allCVNotReservedFO_eq, allRecNotReservedFO_eq, allCVLpsEqFO_eq, allShapeCtorsOk_eq']
          split
          · rename_i hc
            simp only [hc, ↓reduceIte, stripPisFO_eq, mapShapeCtors_eq', blockGroupsFO_eq,
              zipBlockMembersFO_eq, mapBlockRecsFO_eq, levelIsZeroFO_eq, natListEqFO_eq,
              natListContainsFO_eq, Level.isEquiv_zero_beq_true]
            cases nIdxs with
            | nil =>
              simp only [List.headD_nil, Nat.add_zero]
              rcases Expr.stripPis nPd cvT0.type with _ | ⟨xs, body⟩
              all_goals (try cases body)
              all_goals
                simp only []
                rcases cvR0.levelParams with _ | ⟨elim, relps⟩
                all_goals simp only []
                all_goals
                  first
                  | rfl
                  | (by_cases hb : (relps == cvT0.levelParams && !cvT0.levelParams.contains elim) = true <;>
                      simp [hb])
            | cons n0 nrest =>
              simp only [List.headD_cons]
              rcases Expr.stripPis (nPd + n0) cvT0.type with _ | ⟨xs, body⟩
              all_goals (try cases body)
              all_goals
                simp only []
                rcases cvR0.levelParams with _ | ⟨elim, relps⟩
                all_goals simp only []
                all_goals
                  first
                  | rfl
                  | (by_cases hb : (relps == cvT0.levelParams && !cvT0.levelParams.contains elim) = true <;>
                      simp [hb])
          · rename_i hc
            simp only [hc, ↓reduceIte, Bool.false_eq_true]

/-- **Exact equivalence for `blockParts?FO`**: identical to `blockParts?` on every input. -/
theorem blockParts?FO_eq (nPd : Nat) (block : List (ConstantInfo md)) :
    blockParts?FO nPd block = blockParts? nPd block := by
  unfold blockParts?FO blockParts?
  rw [blockShape?FO_eq]
  cases blockShape? nPd block <;> rfl

private theorem blockMemberNamesFO_eq :
    ∀ ms : List (MemberShape md), blockMemberNamesFO ms = ms.map (·.cvT.name)
  | [] => rfl
  | _ :: rest => by simp only [blockMemberNamesFO, List.map_cons, blockMemberNamesFO_eq rest]

private theorem blockNIdxsFO_eq :
    ∀ ms : List (MemberShape md), blockNIdxsFO ms = ms.map (·.nIdx)
  | [] => rfl
  | _ :: rest => by simp only [blockNIdxsFO, List.map_cons, blockNIdxsFO_eq rest]

private theorem blockLpsFO_eq (p : BlockShape md) : blockLpsFO p = p.lps := by
  unfold blockLpsFO BlockShape.lps
  cases p.members <;> rfl

private theorem blockAllCtorsFO_eq :
    ∀ ms : List (MemberShape md), blockAllCtorsFO ms = (ms.map (·.ctors)).flatten
  | [] => rfl
  | _ :: rest => by
    simp only [blockAllCtorsFO, List.map_cons, List.flatten_cons, blockAllCtorsFO_eq rest]

private theorem blockWithSortFO_eq (p : BlockShape md) (s : Level) :
    blockWithSortFO p s = p.withSort s := by
  simp only [blockWithSortFO, BlockShape.withSort, levelIsZeroFO_eq, Level.isEquiv_zero_beq_true]

private theorem blockRecLpsOkGoFO_eq (large : Bool) (elim : LevelParam) (lps : List LevelParam) :
    ∀ rs : List (RecShape md),
      blockRecLpsOkGoFO large elim lps rs =
        rs.all fun rc =>
          if large then rc.cvR.levelParams == elim :: lps else rc.cvR.levelParams == lps
  | [] => rfl
  | rc :: rest => by
    simp only [blockRecLpsOkGoFO, List.all_cons, natListEqFO_eq,
      blockRecLpsOkGoFO_eq large elim lps rest]

private theorem blockRecLpsOkFO_eq (p : BlockShape md) :
    blockRecLpsOkFO p = blockRecLpsOk p := by
  simp only [blockRecLpsOkFO, blockRecLpsOk, blockRecLpsOkGoFO_eq, blockLpsFO_eq]

private theorem reservedRecKeyFO_eq (k : Key md) :
    reservedRecKeyFO k = reservedRecKey k := by
  simp only [reservedRecKeyFO, reservedRecKey, keyListContainsFO_eq, keyEqFO_eq]

private theorem blockRecNamesUnreservedGoFO_eq :
    ∀ rs : List (RecShape md),
      blockRecNamesUnreservedGoFO rs = rs.all fun rc => reservedRecKey rc.cvR.name == false
  | [] => rfl
  | rc :: rest => by
    simp only [blockRecNamesUnreservedGoFO, List.all_cons, reservedRecKeyFO_eq,
      blockRecNamesUnreservedGoFO_eq rest]
    cases reservedRecKey rc.cvR.name <;> rfl

private theorem blockRecNamesUnreservedFO_eq (p : BlockShape md) :
    blockRecNamesUnreservedFO p = blockRecNamesUnreserved p :=
  blockRecNamesUnreservedGoFO_eq p.recs

/-! ## Section 3: `BlockRec` equalities -/

private theorem blockElimOnlyAtZeroFO_eq (p : BlockShape md) (auxCount : Nat) (nested : Bool)
    (singleCtorSubsingleton : Bool) :
    blockElimOnlyAtZeroFO p auxCount nested singleCtorSubsingleton =
      blockElimOnlyAtZero p auxCount nested singleCtorSubsingleton := by
  unfold blockElimOnlyAtZeroFO blockElimOnlyAtZero BlockShape.k BlockShape.numCtors
  simp only [natBeq_eq_beq, bne]

private theorem recKExpectedFO_eq (p : BlockShape md) (auxCount : Nat) (member? : Option Nat) :
    recKExpectedFO p auxCount member? = recKExpected p auxCount member? := by
  unfold recKExpectedFO recKExpected BlockShape.k
  cases member? with
  | none => rfl
  | some m =>
    cases m with
    | succ _ => rfl
    | zero =>
      simp only [Nat.beq_refl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, natBeq_eq_beq]
      cases p.members with
      | nil => rfl
      | cons ms restM =>
        cases restM with
        | cons _ _ => rfl
        | nil =>
          dsimp only
          cases ms.ctors with
          | nil => rfl
          | cons c restC =>
            cases restC with
            | cons _ _ => rfl
            | nil => rcases c with ⟨_, _⟩; rfl

/-! ## Section 4: `ClassRead` equalities -/

private theorem openPisAtFvarsFO_eq_cr :
    ∀ (n : Nat) (e : Expr md) (i : Nat), openPisAtFvarsFO n e i = openPisAtFvars n e i
  | 0, _, _ => rfl
  | n + 1, e, i => by
    cases e with
    | forallE dom body _ =>
      simp only [openPisAtFvarsFO, openPisAtFvars, instantiate1FO_eq, openPisAtFvarsFO_eq_cr n]
      cases openPisAtFvars n (body.instantiate1 (.fvar i dom)) (i + 1) <;> rfl
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl

private theorem classReadClassesFO_eq :
    ∀ slots : List (ClassSlot md),
      classReadClassesFO slots = slots.filterMap fun | .motive k => some k | _ => none
  | [] => rfl
  | sl :: rest => by
    cases sl <;> simp [classReadClassesFO, classReadClassesFO_eq rest]

private theorem filterMap_range_succ_shift {α : Type} (f : Nat → Option α) :
    ∀ n : Nat,
      (List.range (n + 1)).filterMap f =
        match f 0 with
        | none => (List.range n).filterMap (fun i => f (i + 1))
        | some a => a :: (List.range n).filterMap (fun i => f (i + 1)) := by
  intro n
  rw [List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
  cases f 0 <;> rfl

private theorem filter_range_succ_shift (p : Nat → Bool) :
    ∀ n : Nat,
      (List.range (n + 1)).filter p =
        if p 0 then 0 :: ((List.range n).filter (fun i => p (i + 1))).map (· + 1)
        else ((List.range n).filter (fun i => p (i + 1))).map (· + 1) := by
  intro n
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
  cases p 0 <;> rfl

private theorem classReadMotPosFO_eq :
    ∀ (s : Nat) (slots : List (ClassSlot md)),
      classReadMotPosFO s slots =
        ((List.range slots.length).filter fun i =>
          match slots[i]? with | some (.motive _) => true | _ => false).map (s + ·)
  | _, [] => rfl
  | s, sl :: rest => by
    rw [List.length_cons, filter_range_succ_shift]
    cases sl with
    | motive k =>
      simp only [classReadMotPosFO, List.getElem?_cons_zero, ↓reduceIte, List.map_cons,
        List.map_map, classReadMotPosFO_eq (s + 1) rest, Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro x _; simp [Function.comp_apply]; omega
    | minor c C ihs =>
      simp only [classReadMotPosFO, List.getElem?_cons_zero, Bool.false_eq_true, ↓reduceIte,
        List.map_map, classReadMotPosFO_eq (s + 1) rest]
      apply List.map_congr_left
      intro x _; simp [Function.comp_apply]; omega

private theorem classReadMotPosFO_zero (slots : List (ClassSlot md)) :
    classReadMotPosFO 0 slots =
      (List.range slots.length).filter fun i =>
        match slots[i]? with | some (.motive _) => true | _ => false := by
  rw [classReadMotPosFO_eq]
  simp

private theorem classReadMotiveSlotGoFO_eq :
    ∀ (idx : Nat) (slots : List (ClassSlot md)) (c : Nat),
      classReadMotiveSlotGoFO idx slots c = (classReadMotPosFO idx slots)[c]?
  | _, [], _ => rfl
  | _, .motive _ :: _, 0 => rfl
  | idx, .motive _ :: rest, c + 1 => classReadMotiveSlotGoFO_eq (idx + 1) rest c
  | idx, .minor _ _ _ :: rest, c => classReadMotiveSlotGoFO_eq (idx + 1) rest c

private theorem classReadMotiveSlotGoFO_zero (slots : List (ClassSlot md)) (c : Nat) :
    classReadMotiveSlotGoFO 0 slots c = ClassRead.motiveSlot ⟨slots, []⟩ c := by
  rw [classReadMotiveSlotGoFO_eq, classReadMotPosFO_zero]; rfl

private theorem classOfMotiveVarFO_eq (nP : Nat) (motPos : List Nat) (p : Nat) :
    classOfMotiveVarFO nP motPos p = classOfMotiveVar nP motPos p := by
  unfold classOfMotiveVarFO classOfMotiveVar
  rw [natBle_eq_decide, natListFindIdxFO_zero]
  by_cases h : nP ≤ p <;> simp [h]

/-- Per-fvar IH extraction of `classReadMinor` (the body of its `filterMap`). -/
private def crIhOf (nP : Nat) (motPos : List Nat) (d : Nat) (fv : Expr md) :
    Option (Nat × Nat) :=
  match fv.fvarTypeD.piResult.getAppFn with
  | .fvar p' _ =>
    match classOfMotiveVar nP motPos p' with
    | some t =>
      match fv.fvarTypeD.piResult.getAppArgs.getLast? with
      | some a =>
        match a.getAppFn with
        | .fvar f _ => if d ≤ f then some (f - d, t) else none
        | _ => none
      | none => none
    | none => none
  | _ => none

private theorem filterMap_range_getD {α β : Type} (g : α → Option β) (dflt : α) :
    ∀ l : List α,
      (List.range l.length).filterMap (fun q => g (l.getD q dflt)) = l.filterMap g
  | [] => rfl
  | x :: xs => by
    rw [List.length_cons, filterMap_range_succ_shift, List.filterMap_cons]
    simp only [List.getD_cons_zero, List.getD_cons_succ, filterMap_range_getD g dflt xs]
    all_goals (cases g x <;> rfl)

private theorem classReadMinorIhsFO_filterMap (nP : Nat) (motPos : List Nat) (d : Nat) :
    ∀ fvs : List (Expr md),
      classReadMinorIhsFO nP motPos d fvs = fvs.filterMap (crIhOf nP motPos d)
  | [] => rfl
  | fv :: rest => by
    rw [List.filterMap_cons, ← classReadMinorIhsFO_filterMap nP motPos d rest]
    unfold crIhOf
    simp only [classReadMinorIhsFO, fvarTypeDFO_eq, piResultFO_eq, classOfMotiveVarFO_eq,
      Expr.getAppArgsFast_eq, exprListGetLast?FO_eq, natBle_eq_decide]
    cases fv.fvarTypeD.piResult.getAppFn with
    | fvar p' _ =>
      dsimp only
      cases classOfMotiveVar nP motPos p' with
      | none => rfl
      | some t =>
        dsimp only
        cases fv.fvarTypeD.piResult.getAppArgs.getLast? with
        | none => rfl
        | some a =>
          dsimp only
          cases a.getAppFn with
          | fvar f _ => dsimp only; by_cases h : d ≤ f <;> simp [h]
          | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
          | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ => rfl

private theorem classReadMinorIhsFO_eq (nP : Nat) (motPos : List Nat) (d : Nat)
    (fvs : List (Expr md)) :
    classReadMinorIhsFO nP motPos d fvs =
      (List.range fvs.length).filterMap (fun q => crIhOf nP motPos d (fvs.getD q default)) := by
  rw [classReadMinorIhsFO_filterMap, filterMap_range_getD]

private theorem classReadMinorFO_eq (nP : Nat) (motPos : List Nat) (d : Nat) (dom : Expr md) :
    classReadMinorFO nP motPos d dom = classReadMinor nP motPos d dom := by
  unfold classReadMinorFO classReadMinor
  simp only [piBindersFO_eq, openPisAtFvarsFO_eq_cr]
  cases openPisAtFvars dom.piBinders.1.length dom d with
  | none => rfl
  | some q =>
    obtain ⟨fvs, concl⟩ := q
    dsimp only [bind, Option.bind]
    cases concl.getAppFn with
    | fvar p _ =>
      dsimp only
      rw [classOfMotiveVarFO_eq]
      cases classOfMotiveVar nP motPos p with
      | none => rfl
      | some c =>
        dsimp only
        rw [Expr.getAppArgsFast_eq, exprListGetLast?FO_eq]
        cases concl.getAppArgs.getLast? with
        | none => rfl
        | some lastArg =>
          dsimp only
          cases lastArg.getAppFn with
          | const C _ => rw [classReadMinorIhsFO_eq]; rfl
          | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
          | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ => rfl

private theorem classNPcOfIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (p : BlockShape md) (I : Key md) :
    classNPcOfIdx (blockMemberNamesFO p.members) p.nP trie I = classNPcOf p (mkFEnv env) I := by
  unfold classNPcOfIdx classNPcOf BlockShape.memberNames
  rw [blockMemberNamesFO_eq, keyListContainsFO_eq]
  cases (p.members.map (·.cvT.name)).contains I with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hag I, mkFEnv_find?]
    cases env.find? I with
    | none => rfl
    | some ci => cases ci <;> rfl

private theorem classReadSlotsIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (p : BlockShape md) :
    ∀ (n : Nat) (motPos : List Nat) (d : Nat) (e : Expr md),
      classReadSlotsIdx (blockMemberNamesFO p.members) p.nP trie n motPos d e =
        classReadSlots (classNPcOf p (mkFEnv env)) p.nP n motPos d e
  | 0, _, _, _ => rfl
  | n + 1, motPos, d, e => by
    cases e with
    | forallE dom body _ =>
      simp only [classReadSlotsIdx, classReadSlots, piResultFO_eq, instantiate1FO_eq]
      cases dom.piResult with
      | sort _ =>
        simp only [classReadMotiveSlotFO, piBindersFO_eq, binderListGetLast?FO_eq]
        cases dom.piBinders with
        | mk bs bm =>
          dsimp only
          cases bs.getLast? with
          | none => rfl
          | some b =>
            obtain ⟨mdom, x⟩ := b
            dsimp only [bind, Option.bind, pure]
            cases mdom.getAppFn with
            | const I us =>
              dsimp only
              rw [Expr.getAppArgsFast_eq, classNPcOfIdx_eq hag, classReadSlotsIdx_eq hag p n]
              cases classReadSlots (classNPcOf p (mkFEnv env)) p.nP n (motPos ++ [d - p.nP])
                (d + 1) (body.instantiate1 (.fvar d dom) 0) <;> rfl
            | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
            | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
      | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
      | letE _ _ _ _ | lit _ | proj _ _ _ =>
        dsimp only
        rw [classReadMinorFO_eq]
        cases classReadMinor p.nP motPos d dom with
        | none => rfl
        | some slot =>
          dsimp only [bind, Option.bind, pure]
          rw [classReadSlotsIdx_eq hag p n]
          cases slot with
          | motive k =>
            dsimp only
            cases classReadSlots (classNPcOf p (mkFEnv env)) p.nP n (motPos ++ [d - p.nP])
              (d + 1) (body.instantiate1 (.fvar d dom) 0) <;> rfl
          | minor c C ihs =>
            dsimp only
            cases classReadSlots (classNPcOf p (mkFEnv env)) p.nP n motPos
              (d + 1) (body.instantiate1 (.fvar d dom) 0) <;> rfl
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ => rfl

private theorem classReadRecClsFO_eq (nP : Nat) (motPos : List Nat) (rc : RecShape md) :
    classReadRecClsFO nP motPos rc = classReadRecCls nP motPos rc := by
  unfold classReadRecClsFO classReadRecCls
  rw [openPisAtFvarsFO_eq_cr]
  cases openPisAtFvars (rc.mI + 1) rc.cvR.type 0 with
  | none => rfl
  | some q =>
    obtain ⟨fvs, concl⟩ := q
    dsimp only [bind, Option.bind]
    cases concl.getAppFn with
    | fvar p _ => exact classOfMotiveVarFO_eq nP motPos p
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ => rfl

private theorem classReadRecClssFO_eq (nP : Nat) (motPos : List Nat) :
    ∀ recs : List (RecShape md),
      classReadRecClssFO nP motPos recs = recs.mapM (classReadRecCls nP motPos)
  | [] => rfl
  | rc :: rest => by
    simp only [classReadRecClssFO, List.mapM_cons, classReadRecClsFO_eq, bind, Option.bind, pure]
    cases classReadRecCls nP motPos rc with
    | none => rfl
    | some c =>
      rw [classReadRecClssFO_eq nP motPos rest]
      cases rest.mapM (classReadRecCls nP motPos) <;> rfl

private theorem classReadMotPosFO_zero' (slots : List (ClassSlot md)) (q : Nat → Bool)
    (hq : ∀ i, q i = match slots[i]? with | some (.motive _) => true | _ => false) :
    (List.range slots.length).filter q = classReadMotPosFO 0 slots := by
  rw [classReadMotPosFO_zero]
  congr 1
  funext i
  exact hq i

private theorem classReadIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (p : BlockShape md) (recs : List (RecShape md)) :
    classReadIdx (blockMemberNamesFO p.members) p.nP trie recs =
      classRead p.nP (classNPcOf p (mkFEnv env)) recs := by
  unfold classReadIdx classRead
  cases recs with
  | nil => rfl
  | cons rc0 rest =>
    dsimp only [bind, Option.bind, List.head?]
    rw [natBlt_eq_decide]
    by_cases hlt : rc0.rP < p.nP
    · simp [hlt]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, openPisAtFvarsFO_eq_cr]
      cases openPisAtFvars p.nP rc0.cvR.type 0 with
      | none => rfl
      | some q =>
        obtain ⟨fvs, body⟩ := q
        dsimp only
        rw [classReadSlotsIdx_eq hag p]
        cases classReadSlots (classNPcOf p (mkFEnv env)) p.nP (rc0.rP - p.nP) [] p.nP body with
        | none => rfl
        | some slots =>
          dsimp only
          rw [classReadRecClssFO_eq, classReadMotPosFO_zero' slots]
          · cases (rc0 :: rest).mapM (classReadRecCls p.nP (classReadMotPosFO 0 slots)) <;> rfl
          · intro i
            try dsimp only
            cases slots[i]? with
            | none => rfl
            | some s => cases s <;> rfl

/-! ## Section 5: `NestedAux` equalities -/

private theorem levelListEquivFO_eq :
    ∀ (xs ys : List Level), levelListEquivFO xs ys = levelListEquiv xs ys
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | l₁ :: ls₁, l₂ :: ls₂ => by
    simp only [levelListEquivFO, levelListEquiv, levelIsEquivTrueFO_eq,
      levelListEquivFO_eq ls₁ ls₂]

private theorem exprEqGeranFO_eq :
    ∀ (a b : Expr md), exprEqGeranFO a b = exprEqGeran a b
  | .bvar i, b => by cases b <;> simp [exprEqGeranFO, exprEqGeran, natBeq_eq_beq]
  | .fvar i _, b => by cases b <;> simp [exprEqGeranFO, exprEqGeran, natBeq_eq_beq]
  | .sort u, b => by cases b <;> simp [exprEqGeranFO, exprEqGeran, levelIsEquivTrueFO_eq]
  | .const n₁ us₁, b => by
    cases b <;> simp [exprEqGeranFO, exprEqGeran, keyEqFO_eq, levelListEquivFO_eq]
  | .app f₁ a₁, b => by
    cases b with
    | app f₂ a₂ =>
      simp only [exprEqGeranFO, exprEqGeran, exprEqGeranFO_eq f₁ f₂, exprEqGeranFO_eq a₁ a₂]
    | _ => rfl
  | .lam t₁ b₁ _, b => by
    cases b with
    | lam t₂ b₂ _ =>
      simp only [exprEqGeranFO, exprEqGeran, exprEqGeranFO_eq t₁ t₂, exprEqGeranFO_eq b₁ b₂]
    | _ => rfl
  | .forallE t₁ b₁ _, b => by
    cases b with
    | forallE t₂ b₂ _ =>
      simp only [exprEqGeranFO, exprEqGeran, exprEqGeranFO_eq t₁ t₂, exprEqGeranFO_eq b₁ b₂]
    | _ => rfl
  | .letE t₁ v₁ b₁ _, b => by
    cases b with
    | letE t₂ v₂ b₂ _ =>
      simp only [exprEqGeranFO, exprEqGeran,
        exprEqGeranFO_eq t₁ t₂, exprEqGeranFO_eq v₁ v₂, exprEqGeranFO_eq b₁ b₂]
    | _ => rfl
  | .lit l₁, b => by cases b <;> simp [exprEqGeranFO, exprEqGeran, litEqFO_eq]
  | .proj s₁ i₁ e₁, b => by
    cases b with
    | proj s₂ i₂ e₂ =>
      simp only [exprEqGeranFO, exprEqGeran, keyEqFO_eq, natBeq_eq_beq, exprEqGeranFO_eq e₁ e₂]
    | _ => rfl

private theorem exprEqPWFO_eq :
    ∀ (a b : Expr md), exprEqPWFO a b = exprEqPW a b
  | .bvar i, b => by cases b <;> simp [exprEqPWFO, exprEqPW, natBeq_eq_beq]
  | .fvar i _, b => by cases b <;> simp [exprEqPWFO, exprEqPW, natBeq_eq_beq]
  | .sort u, b => by cases b <;> simp [exprEqPWFO, exprEqPW, levelIsEquivTrueFO_eq]
  | .const n₁ us₁, b => by
    cases b <;> simp [exprEqPWFO, exprEqPW, keyEqFO_eq, levelListEquivFO_eq]
  | .app f₁ a₁, b => by
    cases b with
    | app f₂ a₂ =>
      simp only [exprEqPWFO, exprEqPW, exprEqPWFO_eq f₁ f₂, exprEqPWFO_eq a₁ a₂]
    | _ => rfl
  | .lam t₁ b₁ m₁, b => by
    cases b with
    | lam t₂ b₂ m₂ =>
      simp only [exprEqPWFO, exprEqPW, pwEqFO_eq, exprEqPWFO_eq t₁ t₂, exprEqPWFO_eq b₁ b₂]
    | _ => rfl
  | .forallE t₁ b₁ m₁, b => by
    cases b with
    | forallE t₂ b₂ m₂ =>
      simp only [exprEqPWFO, exprEqPW, pwEqFO_eq, exprEqPWFO_eq t₁ t₂, exprEqPWFO_eq b₁ b₂]
    | _ => rfl
  | .letE t₁ v₁ b₁ _, b => by
    cases b with
    | letE t₂ v₂ b₂ _ =>
      simp only [exprEqPWFO, exprEqPW,
        exprEqPWFO_eq t₁ t₂, exprEqPWFO_eq v₁ v₂, exprEqPWFO_eq b₁ b₂]
    | _ => rfl
  | .lit l₁, b => by cases b <;> simp [exprEqPWFO, exprEqPW, litEqFO_eq]
  | .proj s₁ i₁ e₁, b => by
    cases b with
    | proj s₂ i₂ e₂ =>
      simp only [exprEqPWFO, exprEqPW, keyEqFO_eq, natBeq_eq_beq, exprEqPWFO_eq e₁ e₂]
    | _ => rfl

private theorem exprListEqGeranFO_eq :
    ∀ (xs ys : List (Expr md)), exprListEqGeranFO xs ys = exprListEqGeran xs ys
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [exprListEqGeranFO, exprListEqGeran, exprEqGeranFO_eq, exprListEqGeranFO_eq xs ys]

private theorem auxClassEntryEquivFO_eq (a b : AuxClassEntry md) :
    auxClassEntryEquivFO a b = AuxClassEntry.equiv a b := by
  simp only [auxClassEntryEquivFO, AuxClassEntry.equiv, keyEqFO_eq, levelListEquivFO_eq,
    exprListEqGeranFO_eq]

private theorem anyMentionsAnyConstFO_eq (blockNames : List (Key md)) :
    ∀ xs : List (Expr md),
      anyMentionsAnyConstFO blockNames xs = xs.any fun x => x.mentionsAnyConstMemo blockNames
  | [] => rfl
  | _ :: rest => by
    simp only [anyMentionsAnyConstFO, List.any_cons, mentionsAnyConstFO_eq_memo,
      anyMentionsAnyConstFO_eq blockNames rest]

private theorem auxNestedOcc?Idx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (blockNames : List (Key md)) (e : Expr md) :
    auxNestedOcc?Idx trie blockNames e = auxNestedOcc? env.find? blockNames e := by
  unfold auxNestedOcc?Idx auxNestedOcc?
  cases e.getAppFn with
  | const I us =>
    simp only [keyListContainsFO_eq, keyEqFO_eq]
    cases (blockNames.contains I || I == quotName) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hag I]
      cases env.find? I with
      | none => rfl
      | some ci =>
        cases ci with
        | indInfo _ caps =>
          simp only [Expr.getAppArgsFast_eq, natBeq_eq_beq, anyMentionsAnyConstFO_eq]
        | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _
        | recInfo _ _ _ _ | projInfo _ => rfl
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
  | letE _ _ _ _ | lit _ | proj _ _ _ => rfl

private theorem anyAuxEntryEquivFO_eq (entry : AuxClassEntry md) :
    ∀ acc : List (AuxClassEntry md),
      anyAuxEntryEquivFO entry acc = acc.any (AuxClassEntry.equiv entry)
  | [] => rfl
  | _ :: rest => by
    simp only [anyAuxEntryEquivFO, List.any_cons, auxClassEntryEquivFO_eq,
      anyAuxEntryEquivFO_eq entry rest]

private theorem auxAddMembersFO_eq (ps : List (Expr md)) (us : List Level) :
    ∀ (ms : List (Key md)) (acc : List (AuxClassEntry md)),
      auxAddMembersFO ps us ms acc = auxAddMembers ps us ms acc
  | [], _ => rfl
  | I :: rest, acc => by
    simp only [auxAddMembersFO, auxAddMembers, anyAuxEntryEquivFO_eq,
      auxAddMembersFO_eq ps us rest]

private theorem allLooseBVarsZeroFO_eq :
    ∀ ps : List (Expr md), allLooseBVarsZeroFO ps = ps.all (·.looseBVarsBounded 0)
  | [] => rfl
  | _ :: rest => by
    simp only [allLooseBVarsZeroFO, List.all_cons, looseBVarsBoundedFO_eq,
      allLooseBVarsZeroFO_eq rest]

private theorem auxNestedScanIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (blockNames : List (Key md)) :
    ∀ (e : Expr md) (o : Option (List (AuxClassEntry md))),
      auxNestedScanIdx trie blockNames e o = auxNestedScan env.find? blockNames e o
  | e, none => by cases e <;> rfl
  | .app g a, some acc => by
    simp only [auxNestedScanIdx, auxNestedScan, mentionsAnyConstFO_eq_memo, auxNestedOcc?Idx_eq hag]
    cases (Expr.app g a).mentionsAnyConstMemo blockNames with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      cases auxNestedOcc? env.find? blockNames (.app g a) with
      | none =>
        rw [auxNestedScanIdx_eq hag blockNames g (some acc),
          auxNestedScanIdx_eq hag blockNames a _]
      | some q =>
        simp only [allLooseBVarsZeroFO_eq, auxAddMembersFO_eq]
  | .lam t b _, some acc => by
    simp only [auxNestedScanIdx, auxNestedScan, mentionsAnyConstFO_eq_memo]
    cases (Expr.lam t b default).mentionsAnyConstMemo blockNames with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [auxNestedScanIdx_eq hag blockNames t (some acc),
        auxNestedScanIdx_eq hag blockNames b _]
  | .forallE t b _, some acc => by
    simp only [auxNestedScanIdx, auxNestedScan, mentionsAnyConstFO_eq_memo]
    cases (Expr.forallE t b default).mentionsAnyConstMemo blockNames with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [auxNestedScanIdx_eq hag blockNames t (some acc),
        auxNestedScanIdx_eq hag blockNames b _]
  | .letE t v b _, some acc => by
    simp only [auxNestedScanIdx, auxNestedScan, mentionsAnyConstFO_eq_memo]
    cases (Expr.letE t v b default).mentionsAnyConstMemo blockNames with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [auxNestedScanIdx_eq hag blockNames t (some acc),
        auxNestedScanIdx_eq hag blockNames v _,
        auxNestedScanIdx_eq hag blockNames b _]
  | .proj s i x, some acc => by
    simp only [auxNestedScanIdx, auxNestedScan, mentionsAnyConstFO_eq_memo]
    cases (Expr.proj s i x).mentionsAnyConstMemo blockNames with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      exact auxNestedScanIdx_eq hag blockNames x (some acc)
  | .bvar _, some _ | .fvar _ _, some _ | .sort _, some _
  | .const _ _, some _ | .lit _, some _ => rfl

private theorem auxNestedScanListIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (blockNames : List (Key md)) :
    ∀ (xs : List (Expr md)) (o : Option (List (AuxClassEntry md))),
      auxNestedScanListIdx trie blockNames xs o = auxNestedScanList env.find? blockNames xs o
  | [], _ => rfl
  | x :: xs, o => by
    simp only [auxNestedScanListIdx, auxNestedScanList, auxNestedScanIdx_eq hag]
    exact auxNestedScanListIdx_eq hag blockNames xs _

private theorem auxEntryCtorBodiesGoIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (cvILps : List LevelParam) (lvls : List Level) (ds : List (Expr md)) :
    ∀ cns : List (Key md),
      auxEntryCtorBodiesGoIdx trie cvILps lvls ds cns =
        cns.mapM fun cn =>
          match env.find? cn with
          | some (.ctorInfo cvC _ _) =>
            instPisWith ds (cvC.type.instantiateLevelParams cvILps lvls)
          | _ => none
  | [] => rfl
  | cn :: rest => by
    simp only [auxEntryCtorBodiesGoIdx, List.mapM_cons, hag cn, bind, Option.bind, pure]
    cases env.find? cn with
    | none => rfl
    | some ci =>
      cases ci with
      | ctorInfo cvC _ _ =>
        dsimp only
        rw [exprInstLevelParamsFO_eq, instPisWithFO_eq]
        cases instPisWith ds (cvC.type.instantiateLevelParams cvILps lvls) with
        | none => rfl
        | some b =>
          rw [auxEntryCtorBodiesGoIdx_eq hag cvILps lvls ds rest]
          cases rest.mapM (fun cn => match env.find? cn with
            | some (.ctorInfo cvC _ _) => instPisWith ds (cvC.type.instantiateLevelParams cvILps lvls)
            | _ => none) <;> rfl
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _
      | recInfo _ _ _ _ | projInfo _ => rfl

private theorem auxEntryCtorBodiesIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (e : AuxClassEntry md) :
    auxEntryCtorBodiesIdx trie e = auxEntryCtorBodies env.find? e := by
  unfold auxEntryCtorBodiesIdx auxEntryCtorBodies
  rw [hag e.ind]
  cases env.find? e.ind with
  | none => rfl
  | some ci =>
    cases ci with
    | indInfo cvI caps => exact auxEntryCtorBodiesGoIdx_eq hag cvI.levelParams e.lvls e.ds caps.ctors
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _
    | recInfo _ _ _ _ | projInfo _ => rfl

private theorem auxNestedWalkIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (blockNames : List (Key md)) :
    ∀ (fuel i : Nat) (acc : List (AuxClassEntry md)),
      auxNestedWalkIdx trie blockNames fuel i acc = auxNestedWalk env.find? blockNames fuel i acc
  | 0, _, _ => rfl
  | fuel + 1, i, acc => by
    unfold auxNestedWalkIdx auxNestedWalk
    cases acc[i]? with
    | none => rfl
    | some e =>
      dsimp only
      rw [auxEntryCtorBodiesIdx_eq hag]
      cases auxEntryCtorBodies env.find? e with
      | none => rfl
      | some bodies =>
        dsimp only
        rw [auxNestedScanListIdx_eq hag]
        cases auxNestedScanList env.find? blockNames bodies (some acc) with
        | none => rfl
        | some acc' => exact auxNestedWalkIdx_eq hag blockNames fuel (i + 1) acc'

private theorem instCtorsWithParamsFO_eq (params : List (Expr md)) :
    ∀ cs : List (ConstantVal md × Nat),
      instCtorsWithParamsFO params cs = cs.mapM fun c => instPisWith params c.1.type
  | [] => rfl
  | c :: rest => by
    simp only [instCtorsWithParamsFO, List.mapM_cons, instPisWithFO_eq, bind, Option.bind, pure]
    cases instPisWith params c.1.type with
    | none => rfl
    | some b =>
      rw [instCtorsWithParamsFO_eq params rest]
      cases rest.mapM (fun c => instPisWith params c.1.type) <;> rfl

private theorem computeAuxClassesIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (blockNames : List (Key md)) (nP : Nat)
    (params : List (Expr md)) (rawCtors : List (ConstantVal md × Nat)) (maxEntries : Nat) :
    computeAuxClassesIdx trie blockNames nP params rawCtors maxEntries =
      (computeAuxClasses env.find? blockNames nP params rawCtors maxEntries :
        SilentM md (List (AuxClassEntry md))) := by
  unfold computeAuxClassesIdx computeAuxClasses
  rw [natBeq_eq_beq, instCtorsWithParamsFO_eq]
  cases (params.length == nP) with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, eq_self, ↓reduceIte, silentM_pure_bind,
      unwrapOr_bind_silent, silentM_unwrapOr_eq, auxNestedScanListIdx_eq hag,
      auxNestedWalkIdx_eq hag]
    cases rawCtors.mapM (fun c => instPisWith params c.1.type) with
    | none => rfl
    | some bodies =>
      simp only [SilentM.ok_bind]
      cases auxNestedScanList env.find? blockNames bodies (some []) with
      | none => rfl
      | some seed =>
        simp only [SilentM.ok_bind]
        cases auxNestedWalk env.find? blockNames (maxEntries + 1) 0 seed <;> rfl

private theorem auxListFindIdxFO_eq (I : Key md) (us : List Level) (args : List (Expr md)) :
    ∀ (idx : Nat) (xs : List (AuxClassEntry md)),
      auxListFindIdxFO I us args idx xs =
        (xs.findIdx? fun e =>
          e.ind == I && levelListEquiv us e.lvls && exprListEqGeran (args.take e.ds.length) e.ds).map
          (idx + ·)
  | _, [] => rfl
  | idx, e :: rest => by
    simp only [auxListFindIdxFO, List.findIdx?_cons, keyEqFO_eq, levelListEquivFO_eq,
      exprListEqGeranFO_eq]
    cases (e.ind == I && levelListEquiv us e.lvls && exprListEqGeran (args.take e.ds.length) e.ds) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, auxListFindIdxFO_eq I us args (idx + 1) rest,
        Option.map_map]
      cases rest.findIdx? (fun e =>
          e.ind == I && levelListEquiv us e.lvls && exprListEqGeran (args.take e.ds.length) e.ds) with
      | none => rfl
      | some j => simp only [Option.map_some, Function.comp_apply]; congr 1; omega

private theorem auxTargetClassIdx?FO_eq (memberNames : List (Key md)) (blockLvls : List Level)
    (nP : Nat) (params : List (Expr md)) (auxList : List (AuxClassEntry md))
    (I : Key md) (us : List Level) (args : List (Expr md)) :
    auxTargetClassIdx?FO memberNames blockLvls nP params auxList I us args =
      auxTargetClassIdx? memberNames blockLvls nP params auxList I us args := by
  unfold auxTargetClassIdx?FO auxTargetClassIdx?
  rw [keyListFindIdxFO_zero]
  cases memberNames.findIdx? (· == I) with
  | some t => simp only [levelListEquivFO_eq, exprListEqGeranFO_eq]
  | none =>
    rw [auxListFindIdxFO_eq]
    cases auxList.findIdx? (fun e =>
        e.ind == I && levelListEquiv us e.lvls && exprListEqGeran (args.take e.ds.length) e.ds) with
    | none => rfl
    | some j => simp

private theorem auxListPairEquivFO_eq :
    ∀ (xs ys : List (AuxClassEntry md)),
      auxListPairEquivFO xs ys =
        (ys.length == xs.length && (xs.zip ys).all fun p => AuxClassEntry.equiv p.1 p.2)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [auxListPairEquivFO, List.length_cons, List.zip_cons_cons, List.all_cons,
      auxClassEntryEquivFO_eq, auxListPairEquivFO_eq xs ys]
    have hlen : ((ys.length + 1) == (xs.length + 1)) = (ys.length == xs.length) := by
      rw [Bool.eq_iff_iff]; simp
    rw [hlen]
    cases (ys.length == xs.length) <;> cases AuxClassEntry.equiv x y <;> simp

private theorem checkAuxClassesMatchFO_eq (derived got : List (AuxClassEntry md)) :
    checkAuxClassesMatchFO derived got = (checkAuxClassesMatch derived got : SilentM md Unit) := by
  unfold checkAuxClassesMatchFO checkAuxClassesMatch
  rw [auxListPairEquivFO_eq]
  cases (got.length == derived.length && (derived.zip got).all fun p => AuxClassEntry.equiv p.1 p.2) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split <;> rfl

/-! ## Section 6: `Positivity` equalities (list-backed `NestStateRel`) -/

private def NestCtxFO.toNestCtx (ctx : NestCtxFO md) (find? : Key md → Option (ConstantInfo md)) :
    NestCtx md :=
  ⟨ctx.names, ctx.lps, ctx.nP, ctx.nIdxs, ctx.params, ctx.sort, find?⟩

@[simp] private theorem NestCtxFO.toNestCtx_names (ctx : NestCtxFO md)
    (f : Key md → Option (ConstantInfo md)) : (ctx.toNestCtx f).names = ctx.names := rfl
@[simp] private theorem NestCtxFO.toNestCtx_lps (ctx : NestCtxFO md)
    (f : Key md → Option (ConstantInfo md)) : (ctx.toNestCtx f).lps = ctx.lps := rfl
@[simp] private theorem NestCtxFO.toNestCtx_nP (ctx : NestCtxFO md)
    (f : Key md → Option (ConstantInfo md)) : (ctx.toNestCtx f).nP = ctx.nP := rfl
@[simp] private theorem NestCtxFO.toNestCtx_params (ctx : NestCtxFO md)
    (f : Key md → Option (ConstantInfo md)) : (ctx.toNestCtx f).params = ctx.params := rfl
@[simp] private theorem NestCtxFO.toNestCtx_sort (ctx : NestCtxFO md)
    (f : Key md → Option (ConstantInfo md)) : (ctx.toNestCtx f).sort = ctx.sort := rfl
@[simp] private theorem NestCtxFO.toNestCtx_find? (ctx : NestCtxFO md)
    (f : Key md → Option (ConstantInfo md)) : (ctx.toNestCtx f).find? = f := rfl
private theorem NestCtxFO.toNestCtx_hiAt (ctx : NestCtxFO md)
    (f : Key md → Option (ConstantInfo md)) (n : Nat) : (ctx.toNestCtx f).hiAt n = ctx.hiAt n := rfl

private def NestStateRel (stF : NestStateFO md) (st : NestState md) : Prop :=
  (∀ k, nestKeyListContainsFO stF.keys k = st.keys.contains k) ∧
  stF.active = st.active ∧
  stF.ctorNfsRev.reverse = st.ctorNfs.toList

private theorem NestStateRel.empty : NestStateRel ({} : NestStateFO md) ({} : NestState md) :=
  ⟨fun _ => by simp [nestKeyListContainsFO], rfl, rfl⟩

private def SilentStateRel {α : Type} (rF : SilentM md (α × NestStateFO md))
    (r : SilentM md (α × NestState md)) : Prop :=
  match rF, r with
  | .error _, .error _ => True
  | .ok (aF, stF), .ok (a, st) => aF = a ∧ NestStateRel stF st
  | _, _ => False

private def SilentStOnlyRel (rF : SilentM md (NestStateFO md)) (r : SilentM md (NestState md)) :
    Prop :=
  match rF, r with
  | .error _, .error _ => True
  | .ok stF, .ok st => NestStateRel stF st
  | _, _ => False

private def SilentStateRel3 {α β : Type} (rF : SilentM md (α × β × NestStateFO md))
    (r : SilentM md (α × β × NestState md)) : Prop :=
  match rF, r with
  | .error _, .error _ => True
  | .ok (aF, bF, stF), .ok (a, b, st) => aF = a ∧ bF = b ∧ NestStateRel stF st
  | _, _ => False

private def SilentStateRel4 {α β γ : Type} (rF : SilentM md (α × β × γ × NestStateFO md))
    (r : SilentM md (α × β × γ × NestState md)) : Prop :=
  match rF, r with
  | .error _, .error _ => True
  | .ok (aF, bF, cF, stF), .ok (a, b, c, st) => aF = a ∧ bF = b ∧ cF = c ∧ NestStateRel stF st
  | _, _ => False

private theorem SilentStateRel.errI {α : Type} {u v : Unit} :
    SilentStateRel (md := md) (α := α) (.error u) (.error v) := True.intro

private theorem SilentStateRel.okI {α : Type} {a : α} {stF : NestStateFO md} {st : NestState md}
    (h : NestStateRel stF st) : SilentStateRel (.ok (a, stF)) (.ok (a, st)) := And.intro rfl h

private theorem SilentStateRel.okI2 {α : Type} {aF a : α} {stF : NestStateFO md}
    {st : NestState md} (ha : aF = a) (h : NestStateRel stF st) :
    SilentStateRel (.ok (aF, stF)) (.ok (a, st)) := And.intro ha h

private theorem SilentStateRel.cases' {α : Type} {xF : SilentM md (α × NestStateFO md)}
    {x : SilentM md (α × NestState md)} (h : SilentStateRel xF x) :
    (xF = .error () ∧ x = .error ()) ∨
      (∃ a stF st, xF = .ok (a, stF) ∧ x = .ok (a, st) ∧ NestStateRel stF st) := by
  cases xF with
  | error u =>
    cases x with
    | error v => exact Or.inl ⟨rfl, rfl⟩
    | ok _ => exact False.elim h
  | ok pF =>
    cases x with
    | error _ => exact False.elim h
    | ok p =>
      obtain ⟨aF, stF⟩ := pF
      obtain ⟨a, st⟩ := p
      obtain ⟨rfl, h2⟩ := h
      exact Or.inr ⟨_, _, _, rfl, rfl, h2⟩

private theorem SilentStateRel.ite' {α : Type} {cF c : Bool} (hc : cF = c)
    {aF bF : SilentM md (α × NestStateFO md)} {a b : SilentM md (α × NestState md)}
    (h1 : c = true → SilentStateRel aF a) (h2 : c = false → SilentStateRel bF b) :
    SilentStateRel (if cF = true then aF else bF) (if c = true then a else b) := by
  subst hc
  cases cF
  · exact h2 rfl
  · exact h1 rfl

private theorem SilentStOnlyRel.errI {u v : Unit} :
    SilentStOnlyRel (md := md) (.error u) (.error v) := True.intro

private theorem SilentStOnlyRel.cases' {xF : SilentM md (NestStateFO md)}
    {x : SilentM md (NestState md)} (h : SilentStOnlyRel xF x) :
    (xF = .error () ∧ x = .error ()) ∨
      (∃ stF st, xF = .ok stF ∧ x = .ok st ∧ NestStateRel stF st) := by
  cases xF with
  | error u =>
    cases x with
    | error v => exact Or.inl ⟨rfl, rfl⟩
    | ok _ => exact False.elim h
  | ok stF =>
    cases x with
    | error _ => exact False.elim h
    | ok st => exact Or.inr ⟨_, _, rfl, rfl, h⟩

private theorem SilentStateRel3.errI {α β : Type} {u v : Unit} :
    SilentStateRel3 (md := md) (α := α) (β := β) (.error u) (.error v) := True.intro

private theorem SilentStateRel3.okI {α β : Type} {a : α} {b : β} {stF : NestStateFO md}
    {st : NestState md} (h : NestStateRel stF st) :
    SilentStateRel3 (.ok (a, b, stF)) (.ok (a, b, st)) := And.intro rfl (And.intro rfl h)

private theorem SilentStateRel3.okI2 {α β : Type} {aF a : α} {bF b : β} {stF : NestStateFO md}
    {st : NestState md} (ha : aF = a) (hb : bF = b) (h : NestStateRel stF st) :
    SilentStateRel3 (.ok (aF, bF, stF)) (.ok (a, b, st)) := And.intro ha (And.intro hb h)

private theorem SilentStateRel3.cases' {α β : Type} {xF : SilentM md (α × β × NestStateFO md)}
    {x : SilentM md (α × β × NestState md)} (h : SilentStateRel3 xF x) :
    (xF = .error () ∧ x = .error ()) ∨
      (∃ a b stF st, xF = .ok (a, b, stF) ∧ x = .ok (a, b, st) ∧ NestStateRel stF st) := by
  cases xF with
  | error u =>
    cases x with
    | error v => exact Or.inl ⟨rfl, rfl⟩
    | ok _ => exact False.elim h
  | ok pF =>
    cases x with
    | error _ => exact False.elim h
    | ok p =>
      obtain ⟨aF, bF, stF⟩ := pF
      obtain ⟨a, b, st⟩ := p
      obtain ⟨rfl, rfl, h2⟩ := h
      exact Or.inr ⟨_, _, _, _, rfl, rfl, h2⟩

private theorem SilentStateRel3.ite' {α β : Type} {cF c : Bool} (hc : cF = c)
    {aF bF : SilentM md (α × β × NestStateFO md)} {a b : SilentM md (α × β × NestState md)}
    (h1 : c = true → SilentStateRel3 aF a) (h2 : c = false → SilentStateRel3 bF b) :
    SilentStateRel3 (if cF = true then aF else bF) (if c = true then a else b) := by
  subst hc
  cases cF
  · exact h2 rfl
  · exact h1 rfl

private theorem SilentStateRel4.errI {α β γ : Type} {u v : Unit} :
    SilentStateRel4 (md := md) (α := α) (β := β) (γ := γ) (.error u) (.error v) := True.intro

private theorem SilentStateRel4.okI {α β γ : Type} {a : α} {b : β} {c : γ}
    {stF : NestStateFO md} {st : NestState md} (h : NestStateRel stF st) :
    SilentStateRel4 (.ok (a, b, c, stF)) (.ok (a, b, c, st)) :=
  And.intro rfl (And.intro rfl (And.intro rfl h))

private theorem SilentStateRel4.cases' {α β γ : Type}
    {xF : SilentM md (α × β × γ × NestStateFO md)} {x : SilentM md (α × β × γ × NestState md)}
    (h : SilentStateRel4 xF x) :
    (xF = .error () ∧ x = .error ()) ∨
      (∃ a b c stF st, xF = .ok (a, b, c, stF) ∧ x = .ok (a, b, c, st) ∧ NestStateRel stF st) := by
  cases xF with
  | error u =>
    cases x with
    | error v => exact Or.inl ⟨rfl, rfl⟩
    | ok _ => exact False.elim h
  | ok pF =>
    cases x with
    | error _ => exact False.elim h
    | ok p =>
      obtain ⟨aF, bF, cF, stF⟩ := pF
      obtain ⟨a, b, c, st⟩ := p
      obtain ⟨rfl, rfl, rfl, h2⟩ := h
      exact Or.inr ⟨_, _, _, _, _, rfl, rfl, h2⟩

private theorem nestKeyEqFO_eq (a b : NestKey md) : nestKeyEqFO a b = (a == b) := by
  cases a with
  | mk ca la da =>
    cases b with
    | mk cb lb db =>
      simp only [nestKeyEqFO, keyEqFO_eq, levelListEqFO_eq, exprListEqFO_eq]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, NestKey.mk.injEq, and_assoc]

private theorem nestKeyListContainsFO_eq :
    ∀ (xs : List (NestKey md)) (k : NestKey md), nestKeyListContainsFO xs k = xs.contains k
  | [], _ => rfl
  | x :: xs, k => by
    simp only [nestKeyListContainsFO, List.contains_cons, nestKeyEqFO_eq,
      nestKeyListContainsFO_eq xs k]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, beq_iff_eq]
    exact or_congr_left ⟨Eq.symm, Eq.symm⟩

private theorem nestFieldKindFlatFO_eq (k : NestFieldKind) :
    nestFieldKindFlatFO k = k.flat := by
  cases k <;> rfl

private theorem nestFieldKindIsOrdinaryFO_eq (k : NestFieldKind) :
    nestFieldKindIsOrdinaryFO k = (k == .ordinary) := by
  cases k <;> rfl

private theorem allNestKindsFlat1FO_eq :
    ∀ ks : List NestFieldKind, allNestKindsFlat1FO ks = ks.all NestFieldKind.flat
  | [] => rfl
  | _ :: rest => by
    simp only [allNestKindsFlat1FO, List.all_cons, nestFieldKindFlatFO_eq,
      allNestKindsFlat1FO_eq rest]

private theorem allNestKindsFlat2FO_eq :
    ∀ kss : List (List NestFieldKind), allNestKindsFlat2FO kss = kss.all (·.all NestFieldKind.flat)
  | [] => rfl
  | _ :: rest => by
    simp only [allNestKindsFlat2FO, List.all_cons, allNestKindsFlat1FO_eq,
      allNestKindsFlat2FO_eq rest]

private theorem nestKindsFlatFO_eq :
    ∀ ksss : List (List (List NestFieldKind)), nestKindsFlatFO ksss = nestKindsFlat ksss
  | [] => rfl
  | _ :: rest => by
    simp only [nestKindsFlatFO, nestKindsFlat, List.all_cons, allNestKindsFlat2FO_eq,
      nestKindsFlatFO_eq rest]

private theorem nestCtorEntryFO_eq (C : Key md) (ci : ConstantInfo md) :
    nestCtorEntryFO C ci = nestCtorEntry C ci := by
  cases ci with
  | ctorInfo cv nPc nF =>
    simp only [nestCtorEntryFO, nestCtorEntry, stripPisFO_eq]
    cases cv.type.stripPis (nPc + nF) with
    | none => rfl
    | some p =>
      obtain ⟨_, body⟩ := p
      dsimp only
      cases body.getAppFn with
      | const n _ => simp only [keyEqFO_eq]
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
      | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
  | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _
  | recInfo _ _ _ _ | projInfo _ => rfl

private theorem collectContainerCtorsIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (C : Key md) :
    ∀ cns : List (Key md),
      collectContainerCtorsIdx trie C cns =
        cns.mapM fun n => (env.find? n).bind (nestCtorEntry C)
  | [] => rfl
  | n :: rest => by
    simp only [collectContainerCtorsIdx, List.mapM_cons, hag n]
    cases env.find? n with
    | none => rfl
    | some ci =>
      simp only [Option.bind_some, nestCtorEntryFO_eq]
      cases nestCtorEntry C ci with
      | none => rfl
      | some e =>
        simp only [Option.bind_some, collectContainerCtorsIdx_eq hag C rest]
        cases rest.mapM (fun n => (env.find? n).bind (nestCtorEntry C)) with
        | none => rfl
        | some rs => rfl

private theorem nestContainerIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (ctx : NestCtxFO md) (C : Key md) :
    nestContainerIdx trie C = nestContainer (ctx.toNestCtx env.find?) C := by
  simp only [nestContainerIdx, nestContainer, NestCtxFO.toNestCtx_find?, hag C]
  cases env.find? C with
  | none => rfl
  | some ci =>
    cases ci with
    | indInfo _ caps =>
      simp only [collectContainerCtorsIdx_eq hag]
      cases caps.ctors.mapM (fun n => (env.find? n).bind (nestCtorEntry C)) with
      | none => rfl
      | some cs =>
        cases cs with
        | nil => rfl
        | cons c0 rest =>
          obtain ⟨a, b, c⟩ := c0
          simp only [mapShapeCtors_eq']
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _
    | recInfo _ _ _ _ | projInfo _ => rfl

private theorem nestRootHolesGoFO_eq (lvls : List Level) (params : List (Expr md)) (nP : Nat) :
    ∀ ns : List (Key md),
      nestRootHolesGoFO lvls params nP ns = ns.map fun n => ⟨⟨n, lvls, params⟩, nP⟩
  | [] => rfl
  | _ :: rest => by
    simp only [nestRootHolesGoFO, List.map_cons, nestRootHolesGoFO_eq lvls params nP rest]

private theorem nestRootHolesFO_eq (ctx : NestCtxFO md) (find? : Key md → Option (ConstantInfo md)) :
    nestRootHolesFO ctx = (ctx.toNestCtx find?).rootHoles := by
  simp only [nestRootHolesFO, NestCtx.rootHoles, NestCtxFO.toNestCtx, nestRootHolesGoFO_eq,
    levelParamsToLevels_eq']

private theorem nestHoleAtFO_eq (ctx : NestCtxFO md) (find? : Key md → Option (ConstantInfo md))
    (prog : List (NestHole md)) (i : Nat) :
    nestHoleAtFO ctx prog i = nestHoleAt (ctx.toNestCtx find?) prog i := by
  unfold nestHoleAtFO nestHoleAt
  rw [natBle_eq_decide, nestRootHolesFO_eq ctx find?]
  by_cases h : ctx.nP ≤ i <;> simp [h, NestCtxFO.toNestCtx]

private theorem nestHoleImgRootFO_len (lvls : List Level) (params : List (Expr md)) :
    ∀ ns : List (Key md), (nestHoleImgRootFO lvls params ns).length = ns.length
  | [] => rfl
  | _ :: rest => by simp only [nestHoleImgRootFO, List.length_cons, nestHoleImgRootFO_len lvls params rest]

private theorem nestHoleImgRootFO_getElem? (lvls : List Level) (params : List (Expr md)) :
    ∀ (ns : List (Key md)) (j : Nat),
      (nestHoleImgRootFO lvls params ns)[j]? =
        if j < ns.length then some (Expr.mkAppN (.const (ns.getD j default) lvls) params) else none
  | [], _ => by simp [nestHoleImgRootFO]
  | n :: rest, 0 => by simp [nestHoleImgRootFO]
  | n :: rest, j + 1 => by
    simp only [nestHoleImgRootFO, List.getElem?_cons_succ, List.length_cons, List.getD_cons_succ,
      nestHoleImgRootFO_getElem? lvls params rest j]
    by_cases h : j < rest.length <;> simp [h]

private theorem nestHoleImgTableFO_spec (ctx : NestCtxFO md)
    (find? : Key md → Option (ConstantInfo md)) :
    ∀ prog : List (NestHole md),
      (nestHoleImgTableFO ctx prog).length = ctx.names.length + prog.length ∧
      ∀ i, (if ctx.nP ≤ i then (nestHoleImgTableFO ctx prog)[i - ctx.nP]? else none) =
        nestHoleImg (ctx.toNestCtx find?) prog i
  | [] => by
    refine ⟨by simp [nestHoleImgTableFO, nestHoleImgRootFO_len], ?_⟩
    intro i
    simp only [nestHoleImgTableFO, nestHoleImg, NestCtxFO.toNestCtx_names, NestCtxFO.toNestCtx_nP,
      NestCtxFO.toNestCtx_lps, NestCtxFO.toNestCtx_params, NestCtx.hiAt, Nat.add_zero,
      nestHoleImgRootFO_getElem?, levelParamsToLevels_eq']
    by_cases h1 : ctx.nP ≤ i
    · by_cases h2 : i < ctx.nP + ctx.names.length
      · have hsub : i - ctx.nP < ctx.names.length := by omega
        simp [h1, h2, hsub]
      · have hsub : ¬ (i - ctx.nP < ctx.names.length) := by omega
        simp [h1, h2, hsub]
    · simp [h1]
  | h :: prog => by
    obtain ⟨hlen, hget⟩ := nestHoleImgTableFO_spec ctx find? prog
    refine ⟨by simp [nestHoleImgTableFO, hlen]; omega, ?_⟩
    intro i
    have hmap : mapReplaceFVarsTableFO ctx.nP (nestHoleImgTableFO ctx prog) h.key.ds =
        h.key.ds.map (·.replaceFVarsMemo (nestHoleImg (ctx.toNestCtx find?) prog)) := by
      rw [mapReplaceFVarsTableFO_eq]
      apply List.map_congr_left
      intro x _
      rw [Expr.replaceFVarsMemo_eq]
      exact replaceFVars_congr hget x
    simp only [nestHoleImgTableFO, nestHoleImg, NestCtxFO.toNestCtx_names, NestCtxFO.toNestCtx_nP,
      NestCtx.hiAt, hmap]
    by_cases heq : i = ctx.nP + ctx.names.length + prog.length
    · subst heq
      have hle : ctx.nP ≤ ctx.nP + ctx.names.length + prog.length := by omega
      have hidx : ctx.nP + ctx.names.length + prog.length - ctx.nP =
          (nestHoleImgTableFO ctx prog).length := by omega
      simp [hle, hidx]
    · simp only [heq, ↓reduceIte]
      rw [← hget i]
      by_cases h1 : ctx.nP ≤ i
      · simp only [h1, ↓reduceIte]
        by_cases hlt : i - ctx.nP < (nestHoleImgTableFO ctx prog).length
        · rw [List.getElem?_append_left hlt]
        · have hnone1 : (nestHoleImgTableFO ctx prog)[i - ctx.nP]? = none :=
            List.getElem?_eq_none (by omega)
          rw [hnone1, List.getElem?_eq_none]
          simp only [List.length_append, List.length_singleton]
          omega
      · simp [h1]

private theorem nestPhsAccFO_eq :
    ∀ (n : Nat) (acc : List (Expr md)),
      nestPhsAccFO n acc = ((List.range n).map fun i => Expr.fvar i (.sort .zero)) ++ acc
  | 0, _ => rfl
  | n + 1, acc => by
    simp only [nestPhsAccFO, nestPhsAccFO_eq n, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]

private theorem nestPhsFO_eq (n : Nat) : nestPhsFO (md := md) n = nestPhs n := by
  simp only [nestPhsFO, nestPhs, nestPhsAccFO_eq, List.append_nil]

private theorem nestCanonCrestFO_eq (names : List (Key md)) (us : List Level) (n : Nat)
    (cty : Expr md) :
    nestCanonCrestFO names us n cty = nestCanonCrest names us n cty := by
  unfold nestCanonCrestFO nestCanonCrest
  rw [nestPhsFO_eq, instPisWithFO_eq]
  cases instPisWith (nestPhs n) cty with
  | none => rfl
  | some e => simp only [Option.map_some, replaceAppsCanonFO_eq_memo]

private theorem replaceFVarsTableFO_zero_append (ds holes : List (Expr md)) (e : Expr md) :
    replaceFVarsTableFO 0 (ds ++ holes) e = e.replaceFVarsMemo (nestKeyMap ds holes) := by
  rw [replaceFVarsTableFO_eq, Expr.replaceFVarsMemo_eq]
  apply replaceFVars_congr
  intro i
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, nestKeyMap, List.getElem?_append]

private theorem nestCrestFO_eq (names : List (Key md)) (us : List Level)
    (ds holes : List (Expr md)) (cty : Expr md) :
    nestCrestFO names us ds holes cty = nestCrest names us ds holes cty := by
  unfold nestCrestFO nestCrest
  rw [nestCanonCrestFO_eq]
  cases nestCanonCrest names us ds.length cty with
  | none => rfl
  | some e => simp only [Option.map_some, replaceFVarsTableFO_zero_append]

private theorem nestRootCanonFO_eq (ctx : NestCtxFO md)
    (find? : Key md → Option (ConstantInfo md)) (cv : ConstantVal md) :
    nestRootCanonFO ctx cv = nestRootCanon (ctx.toNestCtx find?) cv := by
  simp only [nestRootCanonFO, nestRootCanon, NestCtxFO.toNestCtx, levelParamsToLevels_eq',
    exprInstLevelParamsFO_eq, nestCanonCrestFO_eq]

private theorem nestUniformOkFO_eq (ctx : NestCtxFO md)
    (find? : Key md → Option (ConstantInfo md)) (cv : ConstantVal md) :
    nestUniformOkFO ctx cv = nestUniformOk (ctx.toNestCtx find?) cv := by
  unfold nestUniformOkFO nestUniformOk
  simp only [NestCtxFO.hiAt, NestCtx.hiAt, NestCtxFO.toNestCtx_names, NestCtxFO.toNestCtx_nP,
    piDomsOccFO_eq, nestRootCanonFO_eq ctx find?]
  cases nestRootCanon (ctx.toNestCtx find?) cv with
  | none => rfl
  | some crest => simp only [nestOccFO_eq_memo]

private theorem nestUniformMemberFO_eq (ctx : NestCtxFO md)
    (find? : Key md → Option (ConstantInfo md)) :
    ∀ cs : List (ConstantVal md × Nat),
      nestUniformMemberFO ctx cs =
        match cs.find? (!nestUniformOk (ctx.toNestCtx find?) ·.1) with
        | some _ => .error ()
        | none => .ok ()
  | [] => rfl
  | c :: cs => by
    simp only [nestUniformMemberFO, List.find?_cons, nestUniformOkFO_eq ctx find?]
    cases nestUniformOk (ctx.toNestCtx find?) c.1 with
    | false => rfl
    | true => exact nestUniformMemberFO_eq ctx find? cs

private theorem nestUniformFO_eq (ctx : NestCtxFO md)
    (find? : Key md → Option (ConstantInfo md)) :
    ∀ css : List (List (ConstantVal md × Nat)),
      nestUniformFO ctx css = (nestUniform (ctx.toNestCtx find?) css : SilentM md Unit)
  | [] => rfl
  | cs :: css => by
    unfold nestUniformFO nestUniform
    simp only [List.findSome?_cons, nestUniformMemberFO_eq ctx find?]
    cases cs.find? (!nestUniformOk (ctx.toNestCtx find?) ·.1) with
    | some c => rfl
    | none => exact nestUniformFO_eq ctx find? css

private theorem anyBinderNestOccFO_eq (names : List (Key md)) (lo hi : Nat) :
    ∀ bs : List (Expr md × BinderMeta),
      anyBinderNestOccFO names lo hi bs = bs.any fun b => b.1.nestOccMemo names lo hi
  | [] => rfl
  | _ :: rest => by
    simp only [anyBinderNestOccFO, List.any_cons, nestOccFO_eq_memo,
      anyBinderNestOccFO_eq names lo hi rest]

private theorem nestInstTypeFO_eq {env : Env md} (ctx : NestCtxFO md)
    (hct : ctx.trie = mkTrieOfEnv env) (hi : Nat) (key : NestKey md) :
    nestInstTypeFO ctx hi key =
      (nestInstType (ctx.toNestCtx env.find?) hi key : SilentM md (Nat × Expr md)) := by
  have hag := mkTrieOfEnv_agree env
  unfold nestInstTypeFO nestInstType
  rw [hct, hag key.cname]
  simp only [NestCtxFO.toNestCtx_find?, NestCtxFO.toNestCtx_names, NestCtxFO.toNestCtx_nP,
    NestCtxFO.toNestCtx_sort]
  cases env.find? key.cname with
  | none => rfl
  | some ci =>
    cases ci with
    | indInfo cvC _ =>
      by_cases hlen : key.lvls.length = cvC.levelParams.length
      · cases hs : cvC.type.stripPis key.ds.length with
        | none => simp [hlen, hs, stripPisFO_eq, natBeq_eq_beq, unwrapOr]
        | some _ =>
          cases hty : instPisWith key.ds (cvC.type.instantiateLevelParams cvC.levelParams key.lvls) with
          | none =>
            simp [hlen, hs, hty, stripPisFO_eq, natBeq_eq_beq, unwrapOr, exprInstLevelParamsFO_eq,
              instPisWithFO_eq]
          | some ty =>
            simp only [hlen, hs, hty, stripPisFO_eq, natBeq_eq_beq, unwrapOr, exprInstLevelParamsFO_eq,
              instPisWithFO_eq, piBindersFO_eq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte, Option.isNone_some, Option.isSome_some, decide_true, SilentM.pure_eq,
              SilentM.ok_bind, SilentM.throw_eq, SilentM.error_bind]
            cases hpb : ty.piBinders with
            | mk bs body =>
              cases body with
              | sort s =>
                simp only [anyBinderNestOccFO_eq, levelIsEquivFO_eq, liftFueled]
                cases bs.any (fun b => b.1.nestOccMemo ctx.names ctx.nP hi) with
                | true => simp
                | false =>
                  cases hq : Level.isEquiv s ctx.sort with
                  | none => simp [hq]
                  | some b => cases b <;> simp [hq]
              | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
              | letE _ _ _ _ | lit _ | proj _ _ _ => simp
      · simp [hlen, natBeq_eq_beq, unwrapOr]
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _
    | recInfo _ _ _ _ | projInfo _ => rfl

private theorem nestResHeadFO_eq (e : Expr md) : nestResHeadFO e = nestResHead e := by
  unfold nestResHeadFO nestResHead
  cases e.getAppFn <;> rfl

private theorem nestCtorNfFO_eq (ctx : NestCtxFO md) (find? : Key md → Option (ConstantInfo md))
    (prog : List (NestHole md)) (hi : Nat) (us : List Level) (ds : List (Expr md))
    (cv : ConstantVal md) (nds : List (Expr md × BinderMeta)) (cur : Expr md) :
    nestCtorNfFO ctx prog us ds cv (closeTelescope nds hi cur) =
      nestCtorNf (ctx.toNestCtx find?) prog hi us ds cv nds cur := by
  have hget := (nestHoleImgTableFO_spec ctx find? prog).2
  simp only [nestCtorNfFO, nestCtorNf, mapReplaceFVarsTableFO_eq,
    replaceFVarsTableFO_eq, Expr.replaceFVarsMemo_eq]
  congr 1
  · apply List.map_congr_left
    intro x _; exact replaceFVars_congr hget x
  · exact replaceFVars_congr hget (closeTelescope nds hi cur)

private theorem nestGroupCtorsFO_eq {env : Env md} (ctx : NestCtxFO md)
    (hct : ctx.trie = mkTrieOfEnv env) (nPc : Nat) :
    ∀ cs : List (Key md),
      nestGroupCtorsFO ctx nPc cs =
        (nestGroupCtors (ctx.toNestCtx env.find?) nPc cs : SilentM md (List (ConstantVal md × Nat)))
  | [] => rfl
  | c :: cs => by
    have hag := mkTrieOfEnv_agree env
    unfold nestGroupCtorsFO nestGroupCtors
    rw [hct, nestContainerIdx_eq hag ctx]
    simp only [unwrapOr]
    cases nestContainer (ctx.toNestCtx env.find?) c with
    | none => rfl
    | some q =>
      obtain ⟨nPc', ctors⟩ := q
      simp only [natBeq_eq_beq, ← nestGroupCtorsFO_eq ctx hct nPc cs, SilentM.pure_eq,
        SilentM.ok_bind]
      cases (nPc' == nPc || ctors.isEmpty)
      · rfl
      · cases nestGroupCtorsFO ctx nPc cs <;> rfl

private theorem nestBlockOfFO_eq {env : Env md} (ctx : NestCtxFO md)
    (hct : ctx.trie = mkTrieOfEnv env) (C : Key md) :
    nestBlockOfFO ctx C = nestBlockOf (ctx.toNestCtx env.find?) C := by
  have hag := mkTrieOfEnv_agree env
  simp only [nestBlockOfFO, nestBlockOf, NestCtxFO.toNestCtx_find?, hct, hag C]
  cases env.find? C with
  | none => rfl
  | some ci => cases ci <;> rfl

private theorem nestFrameMatesFO_eq {env : Env md} (ctx : NestCtxFO md)
    (hct : ctx.trie = mkTrieOfEnv env) (C : Key md) :
    nestFrameMatesFO ctx C = nestFrameMates (ctx.toNestCtx env.find?) C := by
  simp only [nestFrameMatesFO, nestFrameMates, keyListFilterNeFO_eq, keyListEraseDupsFO_eq,
    nestBlockOfFO_eq ctx hct]

private theorem nestArityFO_eq {env : Env md} (ctx : NestCtxFO md)
    (hct : ctx.trie = mkTrieOfEnv env) (C : Key md) :
    nestArityFO ctx C = nestArity (ctx.toNestCtx env.find?) C := by
  have hag := mkTrieOfEnv_agree env
  simp only [nestArityFO, nestArity, NestCtxFO.toNestCtx_find?, hct, hag C]
  cases env.find? C with
  | none => rfl
  | some ci => cases ci <;> simp [piBindersFO_eq]

private theorem nestGrowGroupFO_eq {env : Env md} (ctx : NestCtxFO md)
    (hct : ctx.trie = mkTrieOfEnv env) (hi : Nat) (us : List Level) (ds : List (Expr md)) :
    ∀ (cs : List (Key md)) (grp : List (Key md × Expr md)),
      nestGrowGroupFO ctx hi us ds cs grp =
        (nestGrowGroup (ctx.toNestCtx env.find?) hi us ds cs grp : SilentM md (List (Key md × Expr md)))
  | [], _ => rfl
  | c :: cs, grp => by
    unfold nestGrowGroupFO nestGrowGroup
    rw [silentM_bind_eq, ← nestInstTypeFO_eq ctx hct]
    cases nestInstTypeFO ctx hi ⟨c, us, ds⟩ with
    | error u => cases u; rfl
    | ok p => exact nestGrowGroupFO_eq ctx hct hi us ds cs (grp ++ [(c, p.2)])

private theorem array_contains_push_eq {α : Type} [BEq α] [LawfulBEq α] (a : Array α) (x k : α) :
    (a.push x).contains k = (a.contains k || (x == k)) := by
  simp [Array.contains, Array.any_push]
  cases h : (k == x) <;> cases h' : (x == k) <;> simp_all

private theorem nestAcceptGroupFO_rel (us : List Level) (ds : List (Expr md)) :
    ∀ (grp : List (Key md × Expr md)) (keysF : List (NestKey md)) (keys : Array (NestKey md)),
      (∀ k, nestKeyListContainsFO keysF k = keys.contains k) →
      ∀ k, nestKeyListContainsFO (nestAcceptGroupFO us ds grp keysF) k =
        (nestAcceptGroup us ds grp keys).contains k
  | [], _, _, hrel, k => hrel k
  | (c, _) :: rest, keysF, keys, hrel, k => by
    unfold nestAcceptGroupFO nestAcceptGroup
    dsimp only
    rw [hrel ⟨c, us, ds⟩]
    cases hc : keys.contains ⟨c, us, ds⟩ with
    | true =>
      simp only [↓reduceIte]
      exact nestAcceptGroupFO_rel us ds rest keysF keys hrel k
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply nestAcceptGroupFO_rel us ds rest (⟨c, us, ds⟩ :: keysF) (keys.push ⟨c, us, ds⟩)
      intro k'
      simp only [nestKeyListContainsFO, nestKeyEqFO_eq, hrel k', array_contains_push_eq]
      cases keys.contains k' <;> cases (⟨c, us, ds⟩ == k') <;> rfl

private theorem allFvarLeFO_eq (bound : Nat) :
    ∀ ds : List (Expr md), allFvarLeFO bound ds = ds.all fun x => x.fvarB ≤ bound
  | [] => rfl
  | _ :: rest => by
    simp only [allFvarLeFO, List.all_cons, natBle_eq_decide, fvarRangeFO_eq_fvarB,
      allFvarLeFO_eq bound rest]

private theorem allBvarZeroFvarLeFO_eq (bound : Nat) :
    ∀ ds : List (Expr md),
      allBvarZeroFvarLeFO bound ds = ds.all fun x => x.bvarB == 0 && x.fvarB ≤ bound
  | [] => rfl
  | _ :: rest => by
    simp only [allBvarZeroFvarLeFO, List.all_cons, natBeq_eq_beq, natBle_eq_decide,
      bvarBoundFO_eq, Expr.bvarB_eq, fvarRangeFO_eq_fvarB, allBvarZeroFvarLeFO_eq bound rest,
      Bool.and_assoc]

private theorem nestWalkStackFO_eq (ctx : NestCtxFO md) (find? : Key md → Option (ConstantInfo md))
    (prog : List (NestHole md)) (ds : List (Expr md)) :
    nestWalkStackFO ctx prog ds = nestWalkStack (ctx.toNestCtx find?) prog ds := by
  unfold nestWalkStackFO nestWalkStack
  rw [allFvarLeFO_eq]
  rfl

private theorem nestFrameProgFO_eq (us : List Level) (ds : List (Expr md)) (hi : Nat) :
    ∀ (grp : List (Key md × Expr md)) (acc : List (NestHole md)),
      nestFrameProgFO us ds hi grp acc =
        (grp.mapIdx fun _ p => ({ key := ⟨p.1, us, ds⟩, base := hi } : NestHole md)).reverse ++ acc
  | [], _ => rfl
  | (c, _) :: rest, acc => by
    rw [nestFrameProgFO, nestFrameProgFO_eq us ds hi rest]
    have hmap : ∀ (_k : Nat) (l : List (Key md × Expr md)),
        l.mapIdx (fun _ p => ({ key := ⟨p.1, us, ds⟩, base := hi } : NestHole md)) =
          l.map (fun p => ({ key := ⟨p.1, us, ds⟩, base := hi } : NestHole md)) := by
      intro _ l
      apply List.ext_getElem <;> simp
    simp only [hmap 0, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem mapPairFstKeyFO_eq :
    ∀ grp : List (Key md × Expr md), mapPairFstKeyFO grp = grp.map (·.1)
  | [] => rfl
  | _ :: rest => by simp only [mapPairFstKeyFO, List.map_cons, mapPairFstKeyFO_eq rest]

private theorem nestFrameHolesFO_eq (hi : Nat) :
    ∀ (i : Nat) (grp : List (Key md × Expr md)),
      nestFrameHolesFO hi i grp = grp.mapIdx fun j p => Expr.fvar (hi + (i + j)) p.2
  | _, [] => rfl
  | i, (_, ty) :: rest => by
    simp only [nestFrameHolesFO, List.mapIdx_cons, Nat.add_zero, nestFrameHolesFO_eq hi (i + 1) rest]
    congr 1
    have hcongr : ∀ (l : List (Key md × Expr md)) (f g : Nat → Key md × Expr md → Expr md),
        (∀ j x, f j x = g j x) → l.mapIdx f = l.mapIdx g := by
      intro l; induction l with
      | nil => intro _ _ _; rfl
      | cons a tl iht =>
        intro f g hfg
        simp only [List.mapIdx_cons, hfg 0 a]
        congr 1
        exact iht _ _ (fun j x => hfg (j + 1) x)
    apply hcongr
    intro j x
    congr 1; omega

private theorem nestFrameHolesFO_zero (hi : Nat) (grp : List (Key md × Expr md)) :
    nestFrameHolesFO hi 0 grp = grp.mapIdx fun i p => Expr.fvar (hi + i) p.2 := by
  simpa using nestFrameHolesFO_eq hi 0 grp

private theorem nestFrameProgFO_eqP (us : List Level) (ds : List (Expr md)) (hi : Nat)
    (grp : List (Key md × Expr md)) (acc : List (NestHole md)) :
    nestFrameProgFO us ds hi grp acc =
      (grp.mapIdx fun _ (c, _) => ({ key := ⟨c, us, ds⟩, base := hi } : NestHole md)).reverse ++
        acc := by
  rw [nestFrameProgFO_eq]

private theorem nestFrameHolesFO_zeroP (hi : Nat) (grp : List (Key md × Expr md)) :
    nestFrameHolesFO hi 0 grp = grp.mapIdx fun i (_, ty) => Expr.fvar (hi + i) ty := by
  rw [nestFrameHolesFO_zero]

private theorem prependGroupKeysFO_eq (us : List Level) (ds : List (Expr md)) :
    ∀ (grp : List (Key md × Expr md)) (act : List (NestKey md)),
      prependGroupKeysFO us ds grp act =
        grp.map (fun p => ({ cname := p.1, lvls := us, ds := ds } : NestKey md)) ++ act
  | [], _ => rfl
  | _ :: rest, act => by
    simp only [prependGroupKeysFO, List.map_cons, List.cons_append,
      prependGroupKeysFO_eq us ds rest act]

private theorem hasLooseBVarFO_eq' : ∀ (e : Expr md) (i : Nat),
    hasLooseBVarFO i e = e.hasLooseBVarB i := by
  intro e
  induction e with
  | bvar j =>
    intro i; unfold hasLooseBVarFO Expr.hasLooseBVarB
    rw [bvarBoundFO_eq, Expr.bvarB_eq, natBle_eq_decide]
    by_cases hle : (Expr.bvar j : Expr md).bvarBound ≤ i
    · simp [hle]
    · simp [hle, natBeq_eq_beq]
  | fvar _ _ | sort _ | const _ _ | lit _ =>
    intro i; unfold hasLooseBVarFO Expr.hasLooseBVarB
    rw [bvarBoundFO_eq, Expr.bvarB_eq, natBle_eq_decide]
    simp [Expr.bvarBound]
  | app f a ihf iha =>
    intro i; unfold hasLooseBVarFO Expr.hasLooseBVarB
    rw [bvarBoundFO_eq, Expr.bvarB_eq, natBle_eq_decide]
    by_cases hle : (Expr.app f a).bvarBound ≤ i
    · simp [hle]
    · simp [hle, ihf i, iha i]
  | lam ty body m iht ihb =>
    intro i; unfold hasLooseBVarFO Expr.hasLooseBVarB
    rw [bvarBoundFO_eq, Expr.bvarB_eq, natBle_eq_decide]
    by_cases hle : (Expr.lam ty body m).bvarBound ≤ i
    · simp [hle]
    · simp [hle, iht i, ihb (i + 1)]
  | forallE ty body m iht ihb =>
    intro i; unfold hasLooseBVarFO Expr.hasLooseBVarB
    rw [bvarBoundFO_eq, Expr.bvarB_eq, natBle_eq_decide]
    by_cases hle : (Expr.forallE ty body m).bvarBound ≤ i
    · simp [hle]
    · simp [hle, iht i, ihb (i + 1)]
  | letE ty val body lm iht ihv ihb =>
    intro i; unfold hasLooseBVarFO Expr.hasLooseBVarB
    rw [bvarBoundFO_eq, Expr.bvarB_eq, natBle_eq_decide]
    by_cases hle : (Expr.letE ty val body lm).bvarBound ≤ i
    · simp [hle]
    · simp [hle, iht i, ihv i, ihb (i + 1)]
  | proj s k sub ihs =>
    intro i; unfold hasLooseBVarFO Expr.hasLooseBVarB
    rw [bvarBoundFO_eq, Expr.bvarB_eq, natBle_eq_decide]
    by_cases hle : (Expr.proj s k sub).bvarBound ≤ i
    · simp [hle]
    · simp [hle, ihs i]

private theorem structUsedLaterFO_eq' (cty : Expr md) (nP j : Nat) :
    structUsedLaterFO cty nP j = structUsedLater cty nP j := by
  unfold structUsedLaterFO structUsedLater
  rw [stripPisFO_eq]
  cases cty.stripPis (nP + j + 1) with
  | none => rfl
  | some p => exact hasLooseBVarFO_eq' p.2 0

private theorem anyRecFieldUsedLaterFO_eq (nf : Expr md) (ks : List NestFieldKind) :
    ∀ nF : Nat,
      anyRecFieldUsedLaterFO nf ks nF =
        (List.range nF).any fun i => ks.getD i .ordinary != .ordinary && structUsedLater nf 0 i
  | 0 => rfl
  | i + 1 => by
    simp only [anyRecFieldUsedLaterFO, List.range_succ, List.any_append, List.any_cons,
      List.any_nil, Bool.or_false, anyRecFieldUsedLaterFO_eq nf ks i,
      nestFieldKindIsOrdinaryFO_eq, structUsedLaterFO_eq', bne]

private theorem allNoNestOccFO_eq (names : List (Key md)) (lo hi : Nat) :
    ∀ es : List (Expr md),
      allNoNestOccFO names lo hi es = es.all fun x => !x.nestOccMemo names lo hi
  | [] => rfl
  | _ :: rest => by
    simp only [allNoNestOccFO, List.all_cons, nestOccFO_eq_memo,
      allNoNestOccFO_eq names lo hi rest]

private theorem allBindersMemberFreeFO_eq (names : List (Key md)) :
    ∀ nds : List (Expr md × BinderMeta),
      allBindersMemberFreeFO names nds = nds.all fun b => b.1.memberFree names
  | [] => rfl
  | _ :: rest => by
    simp only [allBindersMemberFreeFO, List.all_cons, memberFreeFO_eq,
      allBindersMemberFreeFO_eq names rest]

private theorem allExprsMemberFreeFO_eq (names : List (Key md)) :
    ∀ es : List (Expr md),
      allExprsMemberFreeFO names es = es.all fun x => x.memberFree names
  | [] => rfl
  | _ :: rest => by
    simp only [allExprsMemberFreeFO, List.all_cons, memberFreeFO_eq,
      allExprsMemberFreeFO_eq names rest]

section PosWalk

variable (natOps : Bool)

private theorem nestFieldsFO_of_pos {env : Env md} (ctx : NestCtxFO md)
    (fuel : Nat)
    (hpos : ∀ prog dep kb e stF st, NestStateRel stF st →
      SilentStateRel3
        (nestPosFO ctx natOps fuel prog dep kb e stF)
        (nestPos (fastOpsSilentNat natOps fastCheckFuel false) env (ctx.toNestCtx env.find?)
          fuel prog dep kb e st))
    (prog : List (NestHole md)) (base : Nat) (err : CheckError md) :
    ∀ (nF j : Nat) (cur : Expr md) (stF : NestStateFO md) (st : NestState md),
      NestStateRel stF st →
      SilentStateRel4
        (nestFieldsFO ctx natOps fuel prog base nF j cur stF)
        (nestFields (nestPos (fastOpsSilentNat natOps fastCheckFuel false) env
          (ctx.toNestCtx env.find?) fuel) prog base err nF j cur st)
  | 0, _, _, _, _, hrel => by
    rw [nestFieldsFO, nestFields]
    exact SilentStateRel4.okI hrel
  | nF' + 1, j, cur, stF, st, hrel => by
    cases cur with
    | forallE a b bm =>
      rw [nestFieldsFO, nestFields]
      rcases SilentStateRel3.cases' (hpos prog (base + j) 0 a stF st hrel) with
        ⟨hF, hS⟩ | ⟨k, nd, stF1, stS1, hF, hS, hrel1⟩
      · simp only [hF, hS, SilentM.error_bind]
        exact SilentStateRel4.errI
      · simp only [hF, hS, SilentM.ok_bind, instantiate1FO_eq]
        rcases SilentStateRel4.cases' (nestFieldsFO_of_pos ctx fuel hpos prog base err nF' (j + 1)
            (b.instantiate1 (.fvar (base + j) a)) stF1 stS1 hrel1) with
          ⟨hF2, hS2⟩ | ⟨ks, nds, res, stF2, stS2, hF2, hS2, hrel2⟩
        · simp only [hF2, hS2, SilentM.error_bind]
          exact SilentStateRel4.errI
        · simp only [hF2, hS2, SilentM.ok_bind]
          exact SilentStateRel4.okI hrel2
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ =>
      rw [nestFieldsFO, nestFields]
      all_goals first
        | exact SilentStateRel4.errI
        | (intro _ _ _ h; cases h)

private theorem nestCtorsFO_of_pos {env : Env md} (ctx : NestCtxFO md)
    (hct : ctx.trie = mkTrieOfEnv env) (fuel : Nat)
    (hpos : ∀ prog dep kb e stF st, NestStateRel stF st →
      SilentStateRel3
        (nestPosFO ctx natOps fuel prog dep kb e stF)
        (nestPos (fastOpsSilentNat natOps fastCheckFuel false) env (ctx.toNestCtx env.find?)
          fuel prog dep kb e st))
    (prog : List (NestHole md)) (hi : Nat) (us : List Level) (ds : List (Expr md))
    (names : List (Key md)) (holes : List (Expr md)) :
    ∀ (cs : List (ConstantVal md × Nat)) (stF : NestStateFO md) (st : NestState md),
      NestStateRel stF st →
      SilentStateRel
        (nestCtorsFO ctx natOps fuel prog hi us ds names holes cs stF)
        (nestCtors (ctx.toNestCtx env.find?) (fastOpsSilentNat natOps fastCheckFuel false) env
          (fun _ => nestPos (fastOpsSilentNat natOps fastCheckFuel false) env
            (ctx.toNestCtx env.find?) fuel) prog hi us ds names holes cs st)
  | [], _, _, hrel => by
    rw [nestCtorsFO, nestCtors]
    exact SilentStateRel.okI hrel
  | (cv, nF) :: rest, stF, st, hrel => by
    rw [nestCtorsFO, nestCtors]
    simp only [exprInstLevelParamsFO_eq, nestCrestFO_eq, fo_inferType natOps, fo_ensureSort natOps,
      hct, unwrapOr, NestCtxFO.toNestCtx_names, NestCtxFO.toNestCtx_nP]
    cases nestCrest names us ds holes (cv.type.instantiateLevelParams cv.levelParams us) with
    | none =>
      simp only [SilentM.throw_eq, SilentM.error_bind]
      exact SilentStateRel.errI
    | some crest =>
      simp only [SilentM.pure_eq, SilentM.ok_bind]
      cases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) hi crest with
      | error u =>
        simp only [SilentM.error_bind]
        exact SilentStateRel.errI
      | ok ty =>
        simp only [SilentM.ok_bind]
        cases ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) hi ty with
        | error u =>
          simp only [SilentM.error_bind]
          exact SilentStateRel.errI
        | ok _ =>
          simp only [SilentM.ok_bind]
          rcases SilentStateRel4.cases' (nestFieldsFO_of_pos natOps ctx fuel hpos prog hi
              (.invalid "nested positivity: invalid nested inductive datatype, its constructor type does not bind its fields (official: ill-formed constructor)")
              nF 0 crest stF st hrel) with
            ⟨hF, hS⟩ | ⟨ks, nds, cur, stF1, stS1, hF, hS, hrel1⟩
          · simp only [hF, hS, SilentM.error_bind]
            exact SilentStateRel.errI
          · simp only [hF, hS, SilentM.ok_bind, anyRecFieldUsedLaterFO_eq, closeTelescopeFO_eq,
              nestResHeadFO_eq, Expr.getAppArgsFast_eq, allNoNestOccFO_eq, allBindersMemberFreeFO_eq,
              allExprsMemberFreeFO_eq, ite_not_bool, nestCtorNfFO_eq ctx env.find?,
              SilentM.throw_eq, SilentM.error_bind]
            refine SilentStateRel.ite' rfl (fun _ => SilentStateRel.errI) (fun _ => ?_)
            refine SilentStateRel.ite' rfl (fun _ => ?_) (fun _ => SilentStateRel.errI)
            refine SilentStateRel.ite' rfl (fun _ => ?_) (fun _ => SilentStateRel.errI)
            have hrel2 : NestStateRel
                { stF1 with ctorNfsRev :=
                    nestCtorNf (ctx.toNestCtx env.find?) prog hi us ds cv nds cur :: stF1.ctorNfsRev }
                { stS1 with ctorNfs :=
                    stS1.ctorNfs.push (nestCtorNf (ctx.toNestCtx env.find?) prog hi us ds cv nds cur) } :=
              And.intro hrel1.1 (And.intro hrel1.2.1
                (by rw [List.reverse_cons, hrel1.2.2, Array.toList_push]))
            rcases SilentStateRel.cases' (nestCtorsFO_of_pos ctx hct fuel hpos prog hi us ds names holes
                rest _ _ hrel2) with
              ⟨hF2, hS2⟩ | ⟨os, stF3, stS3, hF2, hS2, hrel3⟩
            · simp only [hF2, hS2, SilentM.error_bind]
              exact SilentStateRel.errI
            · simp only [hF2, hS2, SilentM.ok_bind]
              exact SilentStateRel.okI hrel3

private theorem nestFrameFO_of_pos {env : Env md} (ctx : NestCtxFO md)
    (hct : ctx.trie = mkTrieOfEnv env) (fuel : Nat)
    (hpos : ∀ prog dep kb e stF st, NestStateRel stF st →
      SilentStateRel3
        (nestPosFO ctx natOps fuel prog dep kb e stF)
        (nestPos (fastOpsSilentNat natOps fastCheckFuel false) env (ctx.toNestCtx env.find?)
          fuel prog dep kb e st))
    (prog : List (NestHole md)) (hi : Nat) (us : List Level) (ds : List (Expr md))
    (nPc : Nat) (grp : List (Key md × Expr md)) (stF : NestStateFO md) (st : NestState md)
    (hrel : NestStateRel stF st) :
    SilentStOnlyRel
      (nestFrameFO ctx natOps fuel prog hi us ds nPc grp stF)
      (nestFrame (ctx.toNestCtx env.find?) (fastOpsSilentNat natOps fastCheckFuel false) env
        (nestPos (fastOpsSilentNat natOps fastCheckFuel false) env (ctx.toNestCtx env.find?) fuel)
        prog hi us ds nPc grp st) := by
  rw [nestFrameFO.eq_def, nestFrame]
  have hhd : mapPairFstKeyFO.match_1 (motive := fun _ => Key md) grp (fun _ => default)
      (fun g _ => g.1) = (grp.headD default).1 := by
    cases grp <;> rfl
  simp only [hhd, hct, fo_inferType natOps, mapPairFstKeyFO_eq, nestFrameProgFO_eqP,
    nestFrameHolesFO_zeroP]
  cases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) hi
      (Expr.mkAppN (.const (grp.headD default).1 us) ds) with
  | error u =>
    simp only [SilentM.error_bind]
    exact SilentStOnlyRel.errI
  | ok _ =>
    simp only [SilentM.ok_bind]
    rw [nestGroupCtorsFO_eq ctx hct]
    cases (nestGroupCtors (ctx.toNestCtx env.find?) nPc (grp.map (·.1)) :
        SilentM md (List (ConstantVal md × Nat))) with
    | error u =>
      simp only [SilentM.error_bind]
      exact SilentStOnlyRel.errI
    | ok ctors =>
      simp only [SilentM.ok_bind]
      rcases SilentStateRel.cases' (nestCtorsFO_of_pos natOps ctx hct fuel hpos
          ((grp.mapIdx fun _ (c, _) => ({ key := ⟨c, us, ds⟩, base := hi } : NestHole md)).reverse ++
            prog)
          (hi + grp.length) us ds (grp.map (·.1))
          (grp.mapIdx fun i (_, ty) => Expr.fvar (hi + i) ty) ctors stF st hrel) with
        ⟨hF, hS⟩ | ⟨_, stF', st', hF, hS, hrel'⟩
      · simp only [hF, hS, SilentM.error_bind]
        exact SilentStOnlyRel.errI
      · simp only [hF, hS, SilentM.ok_bind, SilentM.pure_eq]
        exact hrel'

private theorem nestAcceptGroup_if_rel (c : Bool) (us : List Level) (ds : List (Expr md))
    (grp : List (Key md × Expr md)) (kF : List (NestKey md)) (kS : Array (NestKey md))
    (h : ∀ k, nestKeyListContainsFO kF k = kS.contains k) :
    ∀ k, nestKeyListContainsFO (if c = true then nestAcceptGroupFO us ds grp kF else kF) k =
      (if c = true then nestAcceptGroup us ds grp kS else kS).contains k := by
  cases c
  · exact h
  · exact nestAcceptGroupFO_rel us ds grp kF kS h

private theorem nestContNewFO_of_pos {env : Env md} (ctx : NestCtxFO md)
    (hct : ctx.trie = mkTrieOfEnv env) (fuel : Nat)
    (hpos : ∀ prog dep kb e stF st, NestStateRel stF st →
      SilentStateRel3
        (nestPosFO ctx natOps fuel prog dep kb e stF)
        (nestPos (fastOpsSilentNat natOps fastCheckFuel false) env (ctx.toNestCtx env.find?)
          fuel prog dep kb e st))
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level) (ds : List (Expr md))
    (nPc : Nat) (cty : Expr md) (stF : NestStateFO md) (st : NestState md)
    (hrel : NestStateRel stF st) :
    SilentStateRel
      (nestContNewFO ctx natOps fuel prog kb n us ds nPc cty stF)
      (nestContNew (ctx.toNestCtx env.find?) (fastOpsSilentNat natOps fastCheckFuel false) env
        (nestPos (fastOpsSilentNat natOps fastCheckFuel false) env (ctx.toNestCtx env.find?) fuel)
        prog kb n us ds nPc cty st) := by
  rw [nestContNewFO, nestContNew]
  simp only [nestWalkStackFO_eq ctx env.find?, nestFrameMatesFO_eq ctx hct, nestGrowGroupFO_eq ctx hct,
    prependGroupKeysFO_eq, allFvarLeFO_eq, NestCtxFO.hiAt, NestCtx.hiAt, NestCtxFO.toNestCtx_names,
    NestCtxFO.toNestCtx_nP]
  cases (nestGrowGroup (ctx.toNestCtx env.find?)
      (ctx.nP + ctx.names.length + (nestWalkStack (ctx.toNestCtx env.find?) prog ds).length)
      us ds (nestFrameMates (ctx.toNestCtx env.find?) n) [(n, cty)] :
        SilentM md (List (Key md × Expr md))) with
  | error u =>
    simp only [SilentM.error_bind]
    exact SilentStateRel.errI
  | ok grp =>
    simp only [SilentM.ok_bind]
    have hrel1 : NestStateRel
        { stF with active := grp.map (fun p => ({ cname := p.1, lvls := us, ds := ds } : NestKey md)) ++
            stF.active }
        { st with active := grp.map (fun p => ({ cname := p.1, lvls := us, ds := ds } : NestKey md)) ++
            st.active } :=
      And.intro hrel.1 (And.intro (by rw [hrel.2.1]) hrel.2.2)
    rcases SilentStOnlyRel.cases' (nestFrameFO_of_pos natOps ctx hct fuel hpos
        (nestWalkStack (ctx.toNestCtx env.find?) prog ds)
        (ctx.nP + ctx.names.length + (nestWalkStack (ctx.toNestCtx env.find?) prog ds).length)
        us ds nPc grp _ _ hrel1) with
      ⟨hF, hS⟩ | ⟨stF2, stS2, hF, hS, hrel2⟩
    · simp only [hF, hS, SilentM.error_bind]
      exact SilentStateRel.errI
    · simp only [hF, hS, SilentM.ok_bind, SilentM.pure_eq]
      refine SilentStateRel.okI2 (by rw [natBeq_eq_beq]; rfl) ?_
      exact And.intro (nestAcceptGroup_if_rel _ us ds grp stF2.keys stS2.keys hrel2.1)
        (And.intro hrel.2.1 hrel2.2.2)

private theorem nestContKeyFO_of_pos {env : Env md} (ctx : NestCtxFO md)
    (hct : ctx.trie = mkTrieOfEnv env) (fuel : Nat)
    (hpos : ∀ prog dep kb e stF st, NestStateRel stF st →
      SilentStateRel3
        (nestPosFO ctx natOps fuel prog dep kb e stF)
        (nestPos (fastOpsSilentNat natOps fastCheckFuel false) env (ctx.toNestCtx env.find?)
          fuel prog dep kb e st))
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level) (ds : List (Expr md))
    (nPc : Nat) (cty : Expr md) (stF : NestStateFO md) (st : NestState md)
    (hrel : NestStateRel stF st) :
    SilentStateRel
      (nestContKeyFO ctx natOps fuel prog kb n us ds nPc cty stF)
      (nestContKey (ctx.toNestCtx env.find?) (fastOpsSilentNat natOps fastCheckFuel false) env
        (nestPos (fastOpsSilentNat natOps fastCheckFuel false) env (ctx.toNestCtx env.find?) fuel)
        prog kb n us ds nPc cty st) := by
  rw [nestContKeyFO, nestContKey]
  refine SilentStateRel.ite' (by rw [nestKeyListContainsFO_eq, hrel.2.1]) (fun _ => ?_) (fun _ => ?_)
  · exact SilentStateRel.errI
  · refine SilentStateRel.ite' (by rw [allFvarLeFO_eq, hrel.1]; rfl) (fun _ => ?_) (fun _ => ?_)
    · exact SilentStateRel.okI2 (by rw [natBeq_eq_beq]; rfl) hrel
    · exact nestContNewFO_of_pos natOps ctx hct fuel hpos prog kb n us ds nPc cty stF st hrel

private theorem nestContFO_of_pos {env : Env md} (ctx : NestCtxFO md)
    (hct : ctx.trie = mkTrieOfEnv env) (fuel : Nat)
    (hpos : ∀ prog dep kb e stF st, NestStateRel stF st →
      SilentStateRel3
        (nestPosFO ctx natOps fuel prog dep kb e stF)
        (nestPos (fastOpsSilentNat natOps fastCheckFuel false) env (ctx.toNestCtx env.find?)
          fuel prog dep kb e st))
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level)
    (args : List (Expr md)) (stF : NestStateFO md) (st : NestState md)
    (hrel : NestStateRel stF st) :
    SilentStateRel
      (nestContFO ctx natOps fuel prog kb n us args stF)
      (nestCont (ctx.toNestCtx env.find?) (fastOpsSilentNat natOps fastCheckFuel false) env
        (nestPos (fastOpsSilentNat natOps fastCheckFuel false) env (ctx.toNestCtx env.find?) fuel)
        prog kb n us args st) := by
  have hag := mkTrieOfEnv_agree env
  rw [nestContFO, nestCont, hct, nestContainerIdx_eq hag ctx]
  simp only [unwrapOr, NestCtxFO.hiAt, NestCtx.hiAt, NestCtxFO.toNestCtx_names, NestCtxFO.toNestCtx_nP,
    natBlt_eq_decide, allNoNestOccFO_eq, keyEqFO_eq, allBvarZeroFvarLeFO_eq, natBeq_eq_beq,
    nestInstTypeFO_eq ctx hct]
  cases nestContainer (ctx.toNestCtx env.find?) n with
  | none =>
    simp only [SilentM.throw_eq, SilentM.error_bind]
    exact SilentStateRel.errI
  | some q =>
    simp only [SilentM.pure_eq, SilentM.ok_bind, SilentM.throw_eq, SilentM.error_bind, ite_not_bool]
    refine SilentStateRel.ite' rfl (fun _ => SilentStateRel.errI) (fun _ => ?_)
    refine SilentStateRel.ite' rfl (fun _ => SilentStateRel.errI) (fun _ => ?_)
    refine SilentStateRel.ite' rfl (fun _ => ?_) (fun _ => SilentStateRel.errI)
    cases (nestInstType (ctx.toNestCtx env.find?) (ctx.nP + ctx.names.length + prog.length)
        ⟨n, us, args.take q.1⟩ : SilentM md (Nat × Expr md)) with
    | error u => exact SilentStateRel.errI
    | ok ni =>
      refine SilentStateRel.ite' rfl (fun _ => ?_) (fun _ => SilentStateRel.errI)
      exact nestContKeyFO_of_pos natOps ctx hct fuel hpos prog kb n us (args.take q.1) q.1 ni.2
        stF st hrel

private theorem nestPosAppFO_of_pos {env : Env md} (ctx : NestCtxFO md)
    (hct : ctx.trie = mkTrieOfEnv env) (fuel : Nat)
    (hpos : ∀ prog dep kb e stF st, NestStateRel stF st →
      SilentStateRel3
        (nestPosFO ctx natOps fuel prog dep kb e stF)
        (nestPos (fastOpsSilentNat natOps fastCheckFuel false) env (ctx.toNestCtx env.find?)
          fuel prog dep kb e st))
    (prog : List (NestHole md)) (kb : Nat) (w : Expr md) (stF : NestStateFO md) (st : NestState md)
    (hrel : NestStateRel stF st) :
    SilentStateRel3
      (nestPosAppFO ctx natOps fuel prog (ctx.hiAt prog.length) kb w stF)
      (match w.getAppFn with
       | .fvar i _ =>
         match nestHoleAt (ctx.toNestCtx env.find?) prog i with
         | some h =>
           if w.getAppArgs.all (fun x => !x.nestOccMemo ctx.names ctx.nP
                 (ctx.nP + ctx.names.length + prog.length)) &&
               w.getAppArgs.length + h.key.ds.length ==
                 nestArity (ctx.toNestCtx env.find?) h.key.cname then
             .ok (if i < ctx.nP + ctx.names.length + 0 then
                 (if kb == 0 then .recursive (i - ctx.nP) else .reflexive (i - ctx.nP))
               else .inProgress, w, st)
           else .error ()
         | none => .error ()
       | .const n us => do
         if ctx.names.contains n then throw nestNonValid
         let (k, st) ← nestCont (ctx.toNestCtx env.find?) (fastOpsSilentNat natOps fastCheckFuel false)
           env (nestPos (fastOpsSilentNat natOps fastCheckFuel false) env
             (ctx.toNestCtx env.find?) fuel)
           prog kb n us w.getAppArgs st
         pure (k, w, st)
       | _ => .error ()) := by
  rw [nestPosAppFO]
  simp only [Expr.getAppArgsFast_eq, NestCtxFO.hiAt]
  cases w.getAppFn with
  | fvar i _ =>
    simp only [nestHoleAtFO_eq ctx env.find?]
    cases nestHoleAt (ctx.toNestCtx env.find?) prog i with
    | none => exact SilentStateRel3.errI
    | some h =>
      simp only [allNoNestOccFO_eq, natBeq_eq_beq, nestArityFO_eq ctx hct, natBlt_eq_decide]
      refine SilentStateRel3.ite' rfl (fun _ => ?_) (fun _ => ?_)
      · refine SilentStateRel3.okI2 ?_ rfl hrel
        by_cases hi0 : i < ctx.nP + ctx.names.length + 0 <;> simp [hi0]
      · exact SilentStateRel3.errI
  | const n us =>
    simp only [keyListContainsFO_eq]
    cases ctx.names.contains n with
    | true => exact SilentStateRel3.errI
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases SilentStateRel.cases' (nestContFO_of_pos natOps ctx hct fuel hpos prog kb n us
          w.getAppArgs stF st hrel) with
        ⟨hF, hS⟩ | ⟨k, stF', st', hF, hS, hrel'⟩
      · simp only [hF, hS, SilentM.error_bind]
        exact SilentStateRel3.errI
      · simp only [hF, hS, SilentM.ok_bind, SilentM.pure_eq]
        exact SilentStateRel3.okI hrel'
  | bvar _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => exact SilentStateRel3.errI

private theorem nestPosFO_rel {env : Env md} (ctx : NestCtxFO md)
    (hct : ctx.trie = mkTrieOfEnv env) :
    ∀ (fuel : Nat) (prog : List (NestHole md)) (dep kb : Nat) (e : Expr md)
      (stF : NestStateFO md) (st : NestState md),
      NestStateRel stF st →
      SilentStateRel3
        (nestPosFO ctx natOps fuel prog dep kb e stF)
        (nestPos (fastOpsSilentNat natOps fastCheckFuel false) env (ctx.toNestCtx env.find?)
          fuel prog dep kb e st)
  | 0, _, _, _, _, _, _, _ => by
    rw [nestPosFO, nestPos]
    exact SilentStateRel3.errI
  | fuel + 1, prog, dep, kb, e, stF, st, hrel => by
    rw [nestPosFO, nestPos]
    simp only [hct, fo_whnf natOps, nestOccFO_eq_memo, NestCtxFO.hiAt, NestCtx.hiAt,
      NestCtxFO.toNestCtx_names, NestCtxFO.toNestCtx_nP]
    cases whnfFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) dep e with
    | error u =>
      simp only [SilentM.error_bind]
      exact SilentStateRel3.errI
    | ok w =>
      simp only [SilentM.ok_bind]
      refine SilentStateRel3.ite' rfl (fun _ => SilentStateRel3.okI hrel) (fun _ => ?_)
      cases w with
      | forallE a b bm =>
        refine SilentStateRel3.ite' rfl (fun _ => SilentStateRel3.errI) (fun _ => ?_)
        simp only [instantiate1FO_eq]
        rcases SilentStateRel3.cases' (nestPosFO_rel ctx hct fuel prog (dep + 1) (kb + 1)
            (b.instantiate1 (.fvar dep a)) stF st hrel) with
          ⟨hF, hS⟩ | ⟨k, nb, stF', st', hF, hS, hrel'⟩
        · simp only [hF, hS, SilentM.error_bind]
          exact SilentStateRel3.errI
        · simp only [hF, hS, SilentM.ok_bind, SilentM.pure_eq, abstract1FO_eq]
          exact SilentStateRel3.okI hrel'
        | bvar x1 =>
          exact nestPosAppFO_of_pos natOps ctx hct fuel (nestPosFO_rel ctx hct fuel) prog kb (.bvar x1) stF st hrel
        | fvar x1 x2 =>
          exact nestPosAppFO_of_pos natOps ctx hct fuel (nestPosFO_rel ctx hct fuel) prog kb (.fvar x1 x2) stF st hrel
        | sort x1 =>
          exact nestPosAppFO_of_pos natOps ctx hct fuel (nestPosFO_rel ctx hct fuel) prog kb (.sort x1) stF st hrel
        | const x1 x2 =>
          exact nestPosAppFO_of_pos natOps ctx hct fuel (nestPosFO_rel ctx hct fuel) prog kb (.const x1 x2) stF st hrel
        | app x1 x2 =>
          exact nestPosAppFO_of_pos natOps ctx hct fuel (nestPosFO_rel ctx hct fuel) prog kb (.app x1 x2) stF st hrel
        | lam x1 x2 x3 =>
          exact nestPosAppFO_of_pos natOps ctx hct fuel (nestPosFO_rel ctx hct fuel) prog kb (.lam x1 x2 x3) stF st hrel
        | letE x1 x2 x3 x4 =>
          exact nestPosAppFO_of_pos natOps ctx hct fuel (nestPosFO_rel ctx hct fuel) prog kb (.letE x1 x2 x3 x4) stF st hrel
        | lit x1 =>
          exact nestPosAppFO_of_pos natOps ctx hct fuel (nestPosFO_rel ctx hct fuel) prog kb (.lit x1) stF st hrel
        | proj x1 x2 x3 =>
          exact nestPosAppFO_of_pos natOps ctx hct fuel (nestPosFO_rel ctx hct fuel) prog kb (.proj x1 x2 x3) stF st hrel

private theorem nestHolesGoFO_eq {env : Env md} (ctx : NestCtxFO md)
    (hct : ctx.trie = mkTrieOfEnv env) :
    ∀ (ns : List (Key md)) (mm : Nat), ns = ctx.names.drop mm →
      nestHolesGoFO ctx mm ns =
        (List.range' mm ns.length).mapM fun mm =>
          match env.find? (ctx.names.getD mm default) with
          | some (.indInfo cv _) => (instPisWith ctx.params cv.type).map (Expr.fvar (ctx.nP + mm) ·)
          | _ => none
  | [], _, _ => rfl
  | name :: rest, mm, hns => by
    have hag := mkTrieOfEnv_agree env
    have hget : ctx.names.getD mm default = name := by
      have h0 : (ctx.names.drop mm)[0]? = some name := by rw [← hns]; rfl
      rw [List.getElem?_drop, Nat.add_zero] at h0
      simp [List.getD_eq_getElem?_getD, h0]
    have hrest : rest = ctx.names.drop (mm + 1) := by
      have h1 := congrArg List.tail hns
      simp only [List.tail_cons, List.tail_drop] at h1
      exact h1
    rw [nestHolesGoFO, List.length_cons, List.range'_succ, List.mapM_cons, hget, hct, hag name,
      ← nestHolesGoFO_eq ctx hct rest (mm + 1) hrest]
    cases env.find? name with
    | none => rfl
    | some ci =>
      cases ci with
      | indInfo cv _ =>
        simp only [instPisWithFO_eq]
        cases instPisWith ctx.params cv.type with
        | none => rfl
        | some ty =>
          cases nestHolesGoFO ctx (mm + 1) rest <;> rfl
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _
      | recInfo _ _ _ _ | projInfo _ => rfl

private theorem nestHolesFO_eq {env : Env md} (ctx : NestCtxFO md)
    (hct : ctx.trie = mkTrieOfEnv env) :
    nestHolesFO ctx = nestHoles (ctx.toNestCtx env.find?) := by
  unfold nestHolesFO nestHoles
  rw [nestHolesGoFO_eq ctx hct ctx.names 0 List.drop_zero.symm, ← List.range_eq_range']
  rfl

private theorem nestCtorsRootFO_rel {env : Env md} (ctx : NestCtxFO md)
    (hct : ctx.trie = mkTrieOfEnv env) (holes : List (Expr md)) (lvls : List Level)
    (hl : lvls = ctx.lps.map .param) :
    ∀ (cs : List (ConstantVal md × Nat)) (stF : NestStateFO md) (st : NestState md),
      NestStateRel stF st →
      SilentStateRel
        (nestCtorsRootFO ctx natOps lvls holes cs stF)
        (nestCtors (ctx.toNestCtx env.find?) (fastOpsSilentNat natOps fastCheckFuel false) env
          (fun crest => nestPos (fastOpsSilentNat natOps fastCheckFuel false) env
            (ctx.toNestCtx env.find?) (whnfWalkFuel crest))
          [] (ctx.nP + ctx.names.length + 0) (ctx.lps.map .param) ctx.params ctx.names holes cs st)
  | [], _, _, hrel => by
    rw [nestCtorsRootFO, nestCtors]
    exact SilentStateRel.okI hrel
  | (cv, nF) :: rest, stF, st, hrel => by
    subst hl
    rw [nestCtorsRootFO, nestCtors]
    simp only [exprInstLevelParamsFO_eq, nestCrestFO_eq, fo_inferType natOps, fo_ensureSort natOps,
      hct, unwrapOr, NestCtxFO.hiAt, NestCtxFO.toNestCtx_names, NestCtxFO.toNestCtx_nP]
    cases nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
        (cv.type.instantiateLevelParams cv.levelParams (ctx.lps.map .param)) with
    | none =>
      simp only [SilentM.throw_eq, SilentM.error_bind]
      exact SilentStateRel.errI
    | some crest =>
      simp only [SilentM.pure_eq, SilentM.ok_bind]
      cases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env))
          (ctx.nP + ctx.names.length + 0) crest with
      | error u =>
        simp only [SilentM.error_bind]
        exact SilentStateRel.errI
      | ok ty =>
        simp only [SilentM.ok_bind]
        cases ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env))
            (ctx.nP + ctx.names.length + 0) ty with
        | error u =>
          simp only [SilentM.error_bind]
          exact SilentStateRel.errI
        | ok _ =>
          simp only [SilentM.ok_bind, whnfWalkFuelFO_eq]
          rcases SilentStateRel4.cases' (nestFieldsFO_of_pos natOps ctx (whnfWalkFuel crest)
              (nestPosFO_rel natOps ctx hct (whnfWalkFuel crest)) []
              (ctx.nP + ctx.names.length + 0)
              (.invalid "nested positivity: invalid nested inductive datatype, its constructor type does not bind its fields (official: ill-formed constructor)")
              nF 0 crest stF st hrel) with
            ⟨hF, hS⟩ | ⟨ks, nds, cur, stF1, stS1, hF, hS, hrel1⟩
          · simp only [hF, hS, SilentM.error_bind]
            exact SilentStateRel.errI
          · simp only [hF, hS, SilentM.ok_bind, anyRecFieldUsedLaterFO_eq, closeTelescopeFO_eq,
              nestResHeadFO_eq, Expr.getAppArgsFast_eq, allNoNestOccFO_eq, allBindersMemberFreeFO_eq,
              allExprsMemberFreeFO_eq, ite_not_bool, nestCtorNfFO_eq ctx env.find?,
              SilentM.throw_eq, SilentM.error_bind]
            refine SilentStateRel.ite' rfl (fun _ => SilentStateRel.errI) (fun _ => ?_)
            refine SilentStateRel.ite' rfl (fun _ => ?_) (fun _ => SilentStateRel.errI)
            refine SilentStateRel.ite' rfl (fun _ => ?_) (fun _ => SilentStateRel.errI)
            have hrel2 : NestStateRel
                { stF1 with ctorNfsRev :=
                    (nestCtorNf (ctx.toNestCtx env.find?) [] (ctx.nP + ctx.names.length + 0)
                      (ctx.lps.map .param) ctx.params cv nds cur :: stF1.ctorNfsRev) }
                { stS1 with ctorNfs :=
                    (stS1.ctorNfs.push (nestCtorNf (ctx.toNestCtx env.find?) []
                      (ctx.nP + ctx.names.length + 0) (ctx.lps.map .param) ctx.params cv nds cur)) } :=
              And.intro hrel1.1 (And.intro hrel1.2.1
                (by rw [List.reverse_cons, hrel1.2.2, Array.toList_push]))
            rcases SilentStateRel.cases' (nestCtorsRootFO_rel ctx hct holes _ rfl rest _ _ hrel2) with
              ⟨hF2, hS2⟩ | ⟨os, stF3, stS3, hF2, hS2, hrel3⟩
            · simp only [hF2, hS2, SilentM.error_bind]
              exact SilentStateRel.errI
            · simp only [hF2, hS2, SilentM.ok_bind]
              exact SilentStateRel.okI hrel3

private theorem nestRootFO_rel {env : Env md} (ctx : NestCtxFO md)
    (hct : ctx.trie = mkTrieOfEnv env) (holes : List (Expr md)) :
    ∀ (css : List (List (ConstantVal md × Nat))) (stF : NestStateFO md) (st : NestState md),
      NestStateRel stF st →
      SilentStateRel
        (nestRootFO ctx natOps holes css stF)
        (nestRoot (fastOpsSilentNat natOps fastCheckFuel false) env (ctx.toNestCtx env.find?)
          holes css st)
  | [], _, _, hrel => by
    rw [nestRootFO, nestRoot]
    exact SilentStateRel.okI hrel
  | cs :: css, stF, st, hrel => by
    rw [nestRootFO, nestRoot]
    simp only [NestCtx.hiAt, NestCtxFO.toNestCtx_names, NestCtxFO.toNestCtx_nP,
      NestCtxFO.toNestCtx_lps, NestCtxFO.toNestCtx_params]
    rcases SilentStateRel.cases' (nestCtorsRootFO_rel natOps ctx hct holes
        (levelParamsToLevels ctx.lps) (levelParamsToLevels_eq' _) cs stF st hrel) with
      ⟨hF, hS⟩ | ⟨o, stF1, st1, hF, hS, hrel1⟩
    · simp only [hF, hS, SilentM.error_bind]
      exact SilentStateRel.errI
    · simp only [hF, hS, SilentM.ok_bind]
      rcases SilentStateRel.cases' (nestRootFO_rel ctx hct holes css stF1 st1 hrel1) with
        ⟨hF2, hS2⟩ | ⟨os, stF2, st2, hF2, hS2, hrel2⟩
      · simp only [hF2, hS2, SilentM.error_bind]
        exact SilentStateRel.errI
      · simp only [hF2, hS2, SilentM.ok_bind, SilentM.pure_eq]
        exact SilentStateRel.okI hrel2

private theorem mapNestSeedDsFO_eq (names : List (Key md)) (lvls : List Level) (nP : Nat)
    (params holes : List (Expr md)) :
    ∀ ds : List (Expr md),
      mapNestSeedDsFO names lvls nP (params ++ holes) ds =
        ds.map fun x =>
          (x.replaceAppsMemo (nestCanonSub names lvls nP) 0 nP).replaceFVarsMemo
            (nestKeyMap params holes)
  | [] => rfl
  | _ :: rest => by
    simp only [mapNestSeedDsFO, List.map_cons, replaceFVarsTableFO_zero_append,
      replaceAppsCanonFO_eq_memo, mapNestSeedDsFO_eq names lvls nP params holes rest]

private theorem nestSeedOfFO_eq (ctx : NestCtxFO md) (find? : Key md → Option (ConstantInfo md))
    (holes : List (Expr md)) (I : Key md) (us : List Level) (ds : List (Expr md)) (nPc : Nat) :
    nestSeedOfFO ctx holes I us ds nPc = nestSeedOf (ctx.toNestCtx find?) holes I us ds nPc := by
  simp only [nestSeedOfFO, nestSeedOf, NestCtxFO.toNestCtx_names, NestCtxFO.toNestCtx_lps,
    NestCtxFO.toNestCtx_nP, NestCtxFO.toNestCtx_params, levelParamsToLevels_eq', mapNestSeedDsFO_eq]

private theorem foldMaxWalkFuelFO_eq :
    ∀ (ds : List (Expr md)) (acc : Nat),
      foldMaxWalkFuelFO ds acc = ds.foldl (fun a d => max a (whnfWalkFuel d)) acc
  | [], _ => rfl
  | d :: ds, acc => by
    simp only [foldMaxWalkFuelFO, List.foldl_cons, natMaxFO_eq, whnfWalkFuelFO_eq,
      foldMaxWalkFuelFO_eq ds]

private theorem nestSeedsFO_rel {env : Env md} (ctx : NestCtxFO md)
    (hct : ctx.trie = mkTrieOfEnv env) :
    ∀ (ks : List (NestKey md × Nat)) (stF : NestStateFO md) (st : NestState md),
      NestStateRel stF st →
      SilentStOnlyRel
        (nestSeedsFO ctx natOps ks stF)
        (nestSeeds (fastOpsSilentNat natOps fastCheckFuel false) env (ctx.toNestCtx env.find?) ks st)
  | [], _, _, hrel => by
    rw [nestSeedsFO, nestSeeds]
    exact hrel
  | (key, nPc) :: ks, stF, st, hrel => by
    rw [nestSeedsFO, nestSeeds]
    have hhi : ctx.hiAt 0 = (ctx.toNestCtx env.find?).hiAt 0 := rfl
    have hnm : ctx.names = (ctx.toNestCtx env.find?).names := rfl
    rw [allBvarZeroFvarLeFO_eq, allExprsMemberFreeFO_eq, hhi, hnm]
    cases hdsOk : ((key.ds.all fun x => x.bvarB == 0 && decide (x.fvarB ≤ (ctx.toNestCtx env.find?).hiAt 0)) &&
        key.ds.all fun x => x.memberFree (ctx.toNestCtx env.find?).names) with
    | false =>
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, silentM_throw_bind, silentM_throw_eq]
      exact SilentStOnlyRel.errI
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, foldMaxWalkFuelFO_eq,
        nestInstTypeFO_eq ctx hct, NestCtxFO.hiAt, NestCtx.hiAt,
        NestCtxFO.toNestCtx_names, NestCtxFO.toNestCtx_nP]
      cases (nestInstType (ctx.toNestCtx env.find?) (ctx.nP + ctx.names.length + 0) key :
          SilentM md (Nat × Expr md)) with
      | error u =>
        simp only [SilentM.error_bind]
        exact SilentStOnlyRel.errI
      | ok p =>
        obtain ⟨_, cty⟩ := p
        simp only [SilentM.ok_bind]
        rcases SilentStateRel.cases' (nestContKeyFO_of_pos natOps ctx hct
            (key.ds.foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack)
            (nestPosFO_rel natOps ctx hct _) [] 0 key.cname key.lvls key.ds nPc cty stF st hrel) with
          ⟨hF, hS⟩ | ⟨_, stF1, st1, hF, hS, hrel1⟩
        · simp only [hF, hS, SilentM.error_bind]
          exact SilentStOnlyRel.errI
        · simp only [hF, hS, SilentM.ok_bind]
          exact nestSeedsFO_rel ctx hct ks stF1 st1 hrel1

end PosWalk

/-! ## Helper equalities for reused `NativeFast` operations -/

section ReusedNative

variable (natOps : Bool)

private theorem mapFvarTypeD_eq' :
    ∀ es : List (Expr md), mapFvarTypeD es = es.map Expr.fvarTypeD
  | [] => rfl
  | _ :: rest => by simp only [mapFvarTypeD, List.map_cons, mapFvarTypeD_eq' rest]

private theorem mapCtorNames_eq' :
    ∀ cs : List (ConstantVal md × Nat), mapCtorNames cs = cs.map (·.1.name)
  | [] => rfl
  | _ :: rest => by simp only [mapCtorNames, List.map_cons, mapCtorNames_eq' rest]

private theorem ctorNamesFO_eq' :
    ∀ cs : List (ConstantVal md × Nat), ctorNamesFO cs = cs.map (·.1.name)
  | [] => rfl
  | _ :: rest => by simp only [ctorNamesFO, List.map_cons, ctorNamesFO_eq' rest]

private theorem openPisAtFvarsFO_eq' :
    ∀ (n : Nat) (e : Expr md) (i : Nat), openPisAtFvarsFO n e i = openPisAtFvars n e i
  | 0, _, _ => rfl
  | n + 1, e, i => by
    cases e with
    | forallE dom body _ =>
      simp only [openPisAtFvarsFO, openPisAtFvars, instantiate1FO_eq, openPisAtFvarsFO_eq' n]
      cases openPisAtFvars n (body.instantiate1 (.fvar i dom)) (i + 1) <;> rfl
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl

private theorem mkBVarDescAcc_eq' (top : Nat) :
    ∀ (n : Nat) (acc : List (Expr md)),
      mkBVarDescAcc top n acc = ((List.range n).map fun k => Expr.bvar (top - 1 - k)) ++ acc
  | 0, _ => rfl
  | n + 1, acc => by
    simp only [mkBVarDescAcc, mkBVarDescAcc_eq' top n, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]

private theorem mkBVarDesc_eq' (n : Nat) :
    (mkBVarDesc (md := md) n) = (List.range n).map (fun k => Expr.bvar (n - 1 - k)) := by
  simp only [mkBVarDesc, mkBVarDescAcc_eq', List.append_nil]

private theorem structPsAtFO_eq' (o nP : Nat) :
    (structPsAtFO (md := md) o nP) = structPsAt o nP := by
  simp only [structPsAtFO, structPsAt, mkBVarDescAcc_eq', List.append_nil]

private theorem structCtorResidOkFO_eq' (T : Key md) (lps : List LevelParam) (nP o nIdx : Nat)
    (cbody : Expr md) :
    structCtorResidOkFO T lps nP o nIdx cbody = structCtorResidOk T lps nP o nIdx cbody := by
  simp only [structCtorResidOkFO, structCtorResidOk, Expr.getAppArgsFast_eq, exprEqFO_eq,
    levelParamsToLevels_eq', natBeq_eq_beq, exprListEqFO_eq, structPsAtFO_eq']

private theorem allFvarTypeDResolveIdx_eq' {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) :
    ∀ xs : List (Expr md),
      allFvarTypeDResolveIdx trie xs = xs.all (fun x => x.fvarTypeD.constsResolve env)
  | [] => rfl
  | _ :: rest => by
    simp only [allFvarTypeDResolveIdx, List.all_cons, constsResolveIdx_eq hag,
      allFvarTypeDResolveIdx_eq' hag rest]

private theorem mapLiftLooseBVars_eq' (amount cutoff : Nat) :
    ∀ es : List (Expr md),
      mapLiftLooseBVars amount cutoff es = es.map (Expr.liftLooseBVars amount cutoff)
  | [] => rfl
  | _ :: rest => by
    simp only [mapLiftLooseBVars, List.map_cons, liftLooseBVarsFO_eq,
      mapLiftLooseBVars_eq' amount cutoff rest]

private theorem allNestedPinsOkIdx_eq' {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (rP : Nat) (lps : List LevelParam) :
    ∀ ps : List (Expr md),
      allNestedPinsOkIdx trie rP lps ps =
        ps.all (fun p => !p.hasFvar && p.looseBVarsBounded rP && p.constsResolve env &&
          p.allLevelParamsDefined lps)
  | [] => rfl
  | _ :: rest => by
    simp only [allNestedPinsOkIdx, List.all_cons, hasFvarFO_eq, looseBVarsBoundedFO_eq,
      constsResolveIdx_eq hag, exprAllLevelParamsDefinedFO_eq,
      allNestedPinsOkIdx_eq' hag rP lps rest, Bool.and_assoc]

private theorem allLevelsParamsDefined_eq' (lps : List LevelParam) :
    ∀ ls : List Level,
      allLevelsParamsDefined lps ls = ls.all (fun l => l.allParamsDefined lps)
  | [] => rfl
  | _ :: rest => by
    simp only [allLevelsParamsDefined, List.all_cons, levelAllParamsDefinedFO_eq,
      allLevelsParamsDefined_eq' lps rest]

private theorem recRulePlainFO_eq' (recTy : Expr md) (mI rP cnP : Nat) (cjLps : List LevelParam) :
    recRulePlainFO recTy mI rP cnP cjLps = Expr.recRulePlain recTy mI rP cnP cjLps := by
  unfold recRulePlainFO Expr.recRulePlain
  rw [stripPisFO_eq]
  cases recTy.stripPis mI with
  | none => simp
  | some p =>
    rcases p with ⟨_, body⟩
    dsimp only
    cases body with
    | forallE dom _ _ =>
      dsimp only
      rw [Expr.getAppArgsFast_eq, mkBVarDescAcc_eq', List.append_nil, exprListEqFO_eq]
      cases dom.getAppFn with
      | const _ ls =>
        dsimp only
        have hlv : levelListEqFO ls (levelParamsToLevels cjLps) =
            decide (ls = cjLps.map Level.param) := by
          rw [levelListEqFO_eq, levelParamsToLevels_eq', Bool.eq_iff_iff, beq_iff_eq,
            decide_eq_true_eq]
        rw [hlv]
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ => rfl
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl

private theorem recRuleKOfIdx_eq' {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (ctor : Key md) :
    recRuleKOfIdx trie ctor = recRuleKOf env.find? ctor := by
  unfold recRuleKOfIdx recRuleKOf
  rw [hag ctor]
  cases env.find? ctor with
  | none => rfl
  | some ci =>
    cases ci with
    | ctorInfo cvj _ _ =>
      dsimp only
      cases (cvj.type.piResult).getAppFn with
      | const T _ =>
        dsimp only; rw [hag T]
        cases env.find? T with
        | none => rfl
        | some ciT => cases ciT <;> simp only [natBeq_eq_beq]
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ => rfl
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _
    | projInfo _ => rfl

private theorem recRuleEtaOfIdx_eq' {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (recName ctor : Key md) :
    recRuleEtaOfIdx trie recName ctor = recRuleEtaOf env.find? recName ctor := by
  unfold recRuleEtaOfIdx recRuleEtaOf
  rw [hag ctor]
  cases env.find? ctor with
  | none => rfl
  | some ci =>
    cases ci with
    | ctorInfo cvj _ _ =>
      dsimp only
      cases (cvj.type.piResult).getAppFn with
      | const T _ =>
        dsimp only; rw [hag T]
        cases env.find? T with
        | none => rfl
        | some ciT => cases ciT <;> simp only [optKeyEqFO_eq, keyIsProjFnShapeFO_eq, natListEqFO_eq]
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ => rfl
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _
    | projInfo _ => rfl

private theorem sumRulesIdx_eq' {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (recName : Key md) (nP mI rP : Nat) (recTy : Expr md) :
    ∀ (cs : List (ConstantVal md × Nat)) (rhss : List (Expr md)),
      sumRulesIdx trie recName nP mI rP recTy cs rhss =
        sumRules env.find? recName nP mI rP recTy cs rhss
  | [], _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, rhs :: rhss => by
    simp only [sumRulesIdx, sumRules, recRuleBitsIdx, recRuleBits, recRuleKOfIdx_eq' hag,
      recRuleEtaOfIdx_eq' hag, recRulePlainFO_eq',
      sumRulesIdx_eq' hag recName nP mI rP recTy cs rhss]

private theorem checkConstantValFast_eq' (env : Env md) (cv : ConstantVal md) :
    checkConstantValFast (mkTrieOfEnv env) cv natOps =
      checkConstantVal (fastOpsSilentNat natOps fastCheckFuel false) env cv := by
  have hag := mkTrieOfEnv_agree env
  unfold checkConstantValFast checkConstantVal
  rw [hag cv.name]
  simp only [keyListContainsFO_eq, keyIsProjFnShapeFO_eq, natListNodupFO_eq,
    looseBVarsBoundedFO_eq, hasFvarFO_eq, fo_annotate natOps, fo_inferType natOps,
    fo_ensureSort natOps, ↓silentM_throw_bind, ↓silentM_pure_bind, silentM_throw_eq,
    silentM_pure_eq, silentM_bind_eq, ite_not_bool]
  cases (env.find? cv.name).isSome with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases reservedBasisNames.contains cv.name with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases cv.name.isProjFnShape with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases LevelParam.nodup cv.levelParams with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          cases cv.type.looseBVarsBounded 0 with
          | false => rfl
          | true =>
            simp only [↓reduceIte]
            cases cv.type.hasFvar with
            | true => rfl
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases annotateFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env))
                  false 0 cv.type with
              | error u => cases u; rfl
              | ok type' =>
                dsimp only
                rw [exprAllLevelParamsDefinedFO_eq, exprAllLevelParamsDefinedFO_eq,
                  constsResolveIdx_eq hag]
                cases (cv.type.allLevelParamsDefined cv.levelParams &&
                    type'.allLevelParamsDefined cv.levelParams) with
                | false => rfl
                | true =>
                  simp only [↓reduceIte]
                  cases type'.constsResolve env with
                  | false => rfl
                  | true =>
                    simp only [↓reduceIte]
                    cases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env))
                        0 type' with
                    | error u => cases u; rfl
                    | ok stype =>
                      dsimp only
                      cases ensureSortFinal fastCheckFuel
                          (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) 0 stype with
                      | error u => cases u; rfl
                      | ok _ => rfl

private theorem checkConstantValFast_eq_F (env : Env md) (cv : ConstantVal md) :
    checkConstantValFast (mkTrieOfEnv env) cv natOps =
      checkConstantValF (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env) cv := by
  rw [checkConstantValFast_eq' natOps, checkConstantValF_eq]

private theorem checkStructDomsAtFast_eq' (env : Env md) (off : Nat)
    (fvs doms : List (Expr md)) :
    ∀ n : Nat,
      checkStructDomsAtFast (mkTrieOfEnv env) off fvs doms natOps n =
        checkStructDomsAt (fastOpsSilentNat natOps fastCheckFuel false) env off fvs doms n
  | 0 => rfl
  | j + 1 => by
    unfold checkStructDomsAtFast checkStructDomsAt
    simp only [fo_isDefEq natOps, ↓unwrapOr_bind_silent, ↓silentM_throw_bind, ↓silentM_pure_bind,
      silentM_throw_eq, silentM_pure_eq, silentM_bind_eq]
    cases fvs[j]? with
    | none => rfl
    | some a =>
      cases doms[j]? with
      | none => rfl
      | some b =>
        dsimp only
        cases isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env))
            (off + j) a.fvarTypeD b with
        | error u => cases u; rfl
        | ok ok =>
          cases ok with
          | false => rfl
          | true => exact checkStructDomsAtFast_eq' env off fvs doms j

private theorem checkStructDomsAtFast_eq_block (env : Env md) (off : Nat)
    (fvs doms : List (Expr md)) :
    ∀ n : Nat,
      checkStructDomsAtFast (mkTrieOfEnv env) off fvs doms natOps n =
        checkBlockDomsAt (fastOpsSilentNat natOps fastCheckFuel false) env off fvs doms n
  | 0 => rfl
  | j + 1 => by
    unfold checkStructDomsAtFast checkBlockDomsAt
    simp only [fo_isDefEq natOps, ↓unwrapOr_bind_silent, ↓silentM_throw_bind, ↓silentM_pure_bind,
      silentM_throw_eq, silentM_pure_eq, silentM_bind_eq]
    cases fvs[j]? with
    | none => rfl
    | some a =>
      cases doms[j]? with
      | none => rfl
      | some b =>
        dsimp only
        cases isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env))
            (off + j) a.fvarTypeD b with
        | error u => cases u; rfl
        | ok ok =>
          cases ok with
          | false => rfl
          | true => exact checkStructDomsAtFast_eq_block env off fvs doms j

private theorem whnfTelescopeFast_eq' (env : Env md) :
    ∀ (i n : Nat) (e : Expr md),
      whnfTelescopeFast (mkTrieOfEnv env) natOps i n e =
        whnfTelescope (fastOpsSilentNat natOps fastCheckFuel false) env i n e
  | i, 0, e => by
    unfold whnfTelescopeFast whnfTelescope
    simp only [fo_whnf natOps, silentM_bind_eq, silentM_pure_eq, silentM_throw_eq]
    cases whnfFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) i e with
    | error u => cases u; rfl
    | ok w => cases w <;> rfl
  | i, n + 1, e => by
    unfold whnfTelescopeFast whnfTelescope
    simp only [fo_whnf natOps, silentM_bind_eq, silentM_pure_eq, silentM_throw_eq]
    cases whnfFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) i e with
    | error u => cases u; rfl
    | ok e' =>
      cases e' with
      | forallE dom body bm =>
        dsimp only
        rw [instantiate1FO_eq, whnfTelescopeFast_eq' env (i + 1) n]
        cases whnfTelescope (fastOpsSilentNat natOps fastCheckFuel false) env (i + 1) n
            (body.instantiate1 (.fvar i dom)) with
        | error u => cases u; rfl
        | ok _ => rfl
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
      | letE _ _ _ _ | lit _ | proj _ _ _ => rfl

private theorem checkSumTeleFallbackFast_eq' (env : Env md) (cv : ConstantVal md) (n : Nat)
    (cvTa₀ : ConstantVal md) :
    checkSumTeleFallbackFast (mkTrieOfEnv env) cv n cvTa₀ natOps =
      (do
        let (bs, s) ← whnfTelescope (fastOpsSilentNat natOps fastCheckFuel false) env 0 n cvTa₀.type
        let cvTa ← checkConstantVal (fastOpsSilentNat natOps fastCheckFuel false) env
          { cv with type := closeTelescope bs 0 (.sort s) }
        pure (cvTa, s)) := by
  unfold checkSumTeleFallbackFast
  rw [whnfTelescopeFast_eq' natOps, silentM_bind_eq]
  cases whnfTelescope (fastOpsSilentNat natOps fastCheckFuel false) env 0 n cvTa₀.type with
  | error u => cases u; rfl
  | ok r =>
    dsimp only
    rw [checkConstantValFast_eq' natOps, silentM_bind_eq]
    cases checkConstantVal (fastOpsSilentNat natOps fastCheckFuel false) env
        { cv with type := closeTelescope r.1 0 (.sort r.2) } with
    | error u => cases u; rfl
    | ok _ => rfl

private theorem checkSumTeleFast_eq' (env : Env md) (cv : ConstantVal md) (n : Nat)
    (cvTa₀ : ConstantVal md) :
    checkSumTeleFast (mkTrieOfEnv env) cv n cvTa₀ natOps =
      checkSumTele (fastOpsSilentNat natOps fastCheckFuel false) env cv n cvTa₀ := by
  unfold checkSumTeleFast checkSumTele
  rw [stripPisFO_eq]
  cases cvTa₀.type.stripPis n with
  | none => exact checkSumTeleFallbackFast_eq' natOps env cv n cvTa₀
  | some p =>
    rcases p with ⟨_, snd⟩
    cases snd with
    | sort _ => rfl
    | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ =>
      exact checkSumTeleFallbackFast_eq' natOps env cv n cvTa₀

private theorem checkStructFieldSortsIFast_eq' (env : Env md) (isProp large : Bool)
    (s : Level) (nP : Nat) (fvs idxArgs : List (Expr md)) :
    ∀ n : Nat,
      checkStructFieldSortsIFast (mkTrieOfEnv env) isProp large s nP fvs idxArgs natOps n =
        checkStructFieldSortsI (fastOpsSilentNat natOps fastCheckFuel false) env isProp large s
          nP fvs idxArgs n
  | 0 => rfl
  | j + 1 => by
    unfold checkStructFieldSortsIFast checkStructFieldSortsI
    simp only [fo_inferType natOps, fo_ensureSort natOps, fo_leqLevel natOps, ↓unwrapOr_bind_silent,
      ↓silentM_throw_bind, ↓silentM_pure_bind, silentM_throw_eq, silentM_pure_eq,
      silentM_bind_err, silentM_bind_ok, silentM_bind_eq,
      checkStructFieldSortsIFast_eq' env isProp large s nP fvs idxArgs j]
    rcases fvs[j]? with _ | fv
    · rfl
    dsimp only
    rcases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) (nP + j)
        fv.fvarTypeD with u | ty
    · cases u; rfl
    dsimp only
    rcases ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) (nP + j)
        ty with err | u
    · cases err; rfl
    dsimp only
    cases isProp with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      rcases Level.leqPure fastCheckFuel u s with _ | b
      · rfl
      dsimp only [liftOptSilent]
      cases b with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        rcases checkStructFieldSortsI (fastOpsSilentNat natOps fastCheckFuel false) env false large s
            nP fvs idxArgs j with err | _
        · cases err; rfl
        rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases large with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rcases checkStructFieldSortsI (fastOpsSilentNat natOps fastCheckFuel false) env true false s
            nP fvs idxArgs j with err | _
        · cases err; rfl
        rfl
      | true =>
        simp only [↓reduceIte, levelIsZeroFO_eq, exprListContainsFO_eq]
        cases (u.isZero || idxArgs.contains fv) with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          rcases checkStructFieldSortsI (fastOpsSilentNat natOps fastCheckFuel false) env true true s
              nP fvs idxArgs j with err | _
          · cases err; rfl
          rfl

private theorem structProjGuardFold_eq' (cty : Expr md) (nP : Nat) (sorts : List Level)
    (base : Level) :
    ∀ n : Nat,
      structProjGuardFold cty nP sorts base n =
        (List.range n).foldl (fun acc j =>
          if structUsedLater cty nP j then .max acc (sorts.getD j .zero) else acc) base
  | 0 => rfl
  | j + 1 => by
    simp only [structProjGuardFold, structProjGuardFold_eq' cty nP sorts base j,
      structUsedLaterFO_eq', List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem structProjGuardsAcc_eq' (cty : Expr md) (nP : Nat) (sorts : List Level) :
    ∀ (n : Nat) (acc : List Level),
      structProjGuardsAcc cty nP sorts n acc =
        ((List.range n).map fun i =>
          (List.range i).foldl (fun acc j =>
            if structUsedLater cty nP j then .max acc (sorts.getD j .zero) else acc)
            (sorts.getD i .zero)) ++ acc
  | 0, _ => rfl
  | i + 1, acc => by
    simp only [structProjGuardsAcc, structProjGuardsAcc_eq' cty nP sorts i, structProjGuardFold_eq',
      List.range_succ, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append]

private theorem structProjGuardsFO_eq' (cty : Expr md) (nP nF : Nat) (sorts : List Level) :
    structProjGuardsFO cty nP nF sorts = structProjGuards cty nP nF sorts := by
  simp only [structProjGuardsFO, structProjGuards, structProjGuardsAcc_eq', List.append_nil]

private theorem instPisAtLiftFO_eq' :
    ∀ (as : List (Expr md)) (e : Expr md), instPisAtLiftFO as e = Expr.instPisAtLift as e
  | [], _ => rfl
  | a :: as, e => by
    cases e with
    | forallE _ body _ =>
      simp only [instPisAtLiftFO, Expr.instPisAtLift, instantiate1LiftFO_eq]
      exact instPisAtLiftFO_eq' as (body.instantiate1Lift a)
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl

private theorem structProjBodiesGoFO_eq' (T : Key md) :
    ∀ (k i : Nat) (e : Expr md), structProjBodiesGoFO T k i e = structProjBodiesGo T k i e
  | 0, _, _ => rfl
  | k + 1, i, e => by
    cases e with
    | forallE fdom body _ =>
      simp only [structProjBodiesGoFO, structProjBodiesGo, instantiate1LiftFO_eq,
        structProjBodiesGoFO_eq' T k (i + 1)]
      cases structProjBodiesGo T k (i + 1) (body.instantiate1Lift (structProjArgP T i)) <;> rfl
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl

private theorem structProjBodiesFO_eq' (T : Key md) (nP nF : Nat) (cty : Expr md) :
    structProjBodiesFO T nP nF cty = structProjBodies T nP nF cty := by
  unfold structProjBodiesFO structProjBodies structProjPs
  rw [instPisAtLiftFO_eq']
  have hps : (mkBVarDescAcc (md := md) (nP + 1) nP []) =
      (List.range nP).map (fun k => Expr.bvar (nP - k)) := by
    simp only [mkBVarDescAcc_eq', List.append_nil, Nat.add_sub_cancel]
  rw [hps]
  cases Expr.instPisAtLift ((List.range nP).map fun k => Expr.bvar (nP - k)) cty with
  | none => rfl
  | some r =>
    simp only [Option.bind_some, structProjBodiesGoFO_eq']
    cases structProjBodiesGo T nF 0 r <;> rfl

private theorem allProjBodyOkIdx_eq' (lps : List LevelParam) {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (nP : Nat) :
    ∀ bs : List (Expr md),
      allProjBodyOkIdx lps trie nP bs =
        bs.all (fun b => !b.hasFvar && b.allLevelParamsDefined lps &&
          b.constsResolve env && b.looseBVarsBounded (nP + 1))
  | [] => rfl
  | _ :: rest => by
    simp only [allProjBodyOkIdx, List.all_cons, hasFvarFO_eq, looseBVarsBoundedFO_eq,
      exprAllLevelParamsDefinedFO_eq, constsResolveIdx_eq hag,
      allProjBodyOkIdx_eq' lps hag nP rest, Bool.and_assoc]

private theorem allProjFnFreeIdx_eq' {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (T : Key md) :
    ∀ n : Nat,
      allProjFnFreeIdx trie T n = (List.range n).all fun j => (env.find? (projFnName T j)).isNone
  | 0 => rfl
  | n + 1 => by
    simp only [allProjFnFreeIdx, allProjFnFreeIdx_eq' hag T n, hag, List.range_succ,
      List.all_append, List.all_cons, List.all_nil, Bool.and_true]

private theorem checkStructProjTableFast_eq' (T C : Key md) (lps : List LevelParam)
    (nP nF : Nat) (resSort : Level) (guards : List Level) (off : Nat)
    (cvCa : ConstantVal md) (env : Env md) :
    checkStructProjTableFast T C lps nP nF resSort guards off cvCa env =
      (checkStructProjTable T C lps nP nF resSort guards off cvCa env : SilentM md (Env md)) := by
  have hag := mkTrieOfEnv_agree env
  unfold checkStructProjTableFast checkStructProjTable
  simp only [silentM_unwrapOr_eq, structProjBodiesFO_eq']
  rw [silentM_bind_eq]
  cases structProjBodies T nP nF cvCa.type with
  | none => rfl
  | some bodies =>
    dsimp only
    rw [natBeq_eq_beq, allProjBodyOkIdx_eq' lps hag nP, Array.all_toList, allProjFnFreeIdx_eq' hag,
      hag]
    by_cases h1 : bodies.size = nF ∧ bodies.all (fun b => !b.hasFvar &&
        b.allLevelParamsDefined lps && b.constsResolve env && b.looseBVarsBounded (nP + 1)) = true
    · have hb1 : (bodies.size == nF && bodies.all (fun b => !b.hasFvar &&
          b.allLevelParamsDefined lps && b.constsResolve env &&
          b.looseBVarsBounded (nP + 1))) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq]; exact h1
      rw [hb1, ite_eq_left_of_eq_true _ _ (eq_true h1)]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases (List.range nF).all (fun j => (env.find? (projFnName T j)).isNone) with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases env.find? (projTableName T) <;> rfl
    · have hb1 : (bodies.size == nF && bodies.all (fun b => !b.hasFvar &&
          b.allLevelParamsDefined lps && b.constsResolve env &&
          b.looseBVarsBounded (nP + 1))) = false := by
        cases h : (bodies.size == nF && bodies.all (fun b => !b.hasFvar &&
            b.allLevelParamsDefined lps && b.constsResolve env &&
            b.looseBVarsBounded (nP + 1))) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact absurd h h1
      rw [hb1, ite_eq_right_of_eq_false _ _ (eq_false h1)]
      rfl

end ReusedNative

/-! ## Section 7: `BlockInstall` equalities -/

section WithNatOps

variable (natOps : Bool)

private theorem blockCapsAtFO_eq (p : BlockShape md) (mi : Nat) (isRec : Bool) :
    blockCapsAtFO p mi isRec = blockCapsAt p mi isRec := by
  unfold blockCapsAtFO blockCapsAt BlockShape.memberNames BlockShape.k
  rw [blockMemberNamesFO_eq]
  dsimp only
  generalize (p.members.getD mi default) = ms
  rcases ms with ⟨cvT, nIdx, ctors⟩
  dsimp only
  rcases ctors with _ | ⟨c, _ | ⟨c', rest⟩⟩
  · rfl
  · simp only [natBeq_eq_beq]
  · simp only [ctorNamesFO_eq']

private theorem anyCtorRawRecFO_eq (names : List (Key md)) :
    ∀ cs : List (ConstantVal md × Nat),
      anyCtorRawRecFO names cs = cs.any fun c => c.1.type.piDomsMentionAny names
  | [] => rfl
  | _ :: rest => by
    simp only [anyCtorRawRecFO, List.any_cons, piDomsMentionAnyFO_eq,
      anyCtorRawRecFO_eq names rest]

private theorem anyMemberRawRecFO_eq (names : List (Key md)) :
    ∀ ms : List (MemberShape md),
      anyMemberRawRecFO names ms = ms.any fun m => m.ctors.any fun c => c.1.type.piDomsMentionAny names
  | [] => rfl
  | _ :: rest => by
    simp only [anyMemberRawRecFO, List.any_cons, anyCtorRawRecFO_eq,
      anyMemberRawRecFO_eq names rest]

private theorem blockRawRecFO_eq (p : BlockParts md) : blockRawRecFO p = blockRawRec p := by
  simp only [blockRawRecFO, blockRawRec, BlockShape.memberNames, blockMemberNamesFO_eq,
    anyMemberRawRecFO_eq]

private theorem checkBlockTeleFast_eq (env : Env md) (nP : Nat) (ms : MemberShape md) :
    checkBlockTeleFast (mkTrieOfEnv env) nP ms natOps =
      checkBlockTele (fastOpsSilentNat natOps fastCheckFuel false) env nP ms := by
  unfold checkBlockTeleFast checkBlockTele
  rw [checkConstantValFast_eq' natOps, silentM_bind_eq]
  cases checkConstantVal (fastOpsSilentNat natOps fastCheckFuel false) env ms.cvT with
  | error u => cases u; rfl
  | ok cvTa₀ =>
    dsimp only
    rw [checkSumTeleFast_eq' natOps, silentM_bind_eq]
    cases checkSumTele (fastOpsSilentNat natOps fastCheckFuel false) env ms.cvT (nP + ms.nIdx) cvTa₀ with
    | error u => cases u; rfl
    | ok p =>
      dsimp only
      rw [stripPisFO_eq, unwrapOr_bind_silent]
      cases p.1.type.stripPis (nP + ms.nIdx) with
      | none => rfl
      | some q =>
        dsimp only
        rw [exprEqFO_eq]
        cases (q.2 == Expr.sort p.2) <;> rfl

private theorem checkBlockTelesFast_eq (env : Env md) (nP : Nat) :
    ∀ ms : List (MemberShape md),
      checkBlockTelesFast (mkTrieOfEnv env) nP natOps ms =
        checkBlockTeles (fastOpsSilentNat natOps fastCheckFuel false) env nP ms
  | [] => rfl
  | m :: rest => by
    unfold checkBlockTelesFast checkBlockTeles
    rw [checkBlockTeleFast_eq natOps, silentM_bind_eq]
    cases checkBlockTele (fastOpsSilentNat natOps fastCheckFuel false) env nP m with
    | error u => cases u; rfl
    | ok _ =>
      dsimp only
      rw [checkBlockTelesFast_eq env nP rest, silentM_bind_eq]
      cases checkBlockTeles (fastOpsSilentNat natOps fastCheckFuel false) env nP rest with
      | error u => cases u; rfl
      | ok _ => rfl

private theorem checkBlockAgreeFast_eq (env : Env md) (nP : Nat)
    (cvTa0 : ConstantVal md) (s0 : Level) :
    ∀ cvs : List (ConstantVal md × Level),
      checkBlockAgreeFast (mkTrieOfEnv env) nP cvTa0 s0 natOps cvs =
        checkBlockAgree (fastOpsSilentNat natOps fastCheckFuel false) env nP cvTa0 s0 cvs
  | [] => rfl
  | (cvTa, s) :: rest => by
    unfold checkBlockAgreeFast checkBlockAgree
    simp only [openPisAtFvarsFO_eq', ↓unwrapOr_bind_silent, ↓liftFueled_bind_silent,
      ↓silentM_throw_bind, ↓silentM_pure_bind, silentM_throw_eq, silentM_pure_eq,
      silentM_bind_eq]
    cases openPisAtFvars nP cvTa0.type 0 with
    | none => rfl
    | some tq0 =>
      cases openPisAtFvars nP cvTa.type 0 with
      | none => rfl
      | some tq =>
        dsimp only
        rw [natBeq_eq_beq]
        cases (tq.1.length == tq0.1.length) with
        | false => rfl
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mapFvarTypeD_eq',
            checkStructDomsAtFast_eq_block natOps]
          cases checkBlockDomsAt (fastOpsSilentNat natOps fastCheckFuel false) env 0 tq.1
              (tq0.1.map Expr.fvarTypeD) nP with
          | error u => cases u; rfl
          | ok _ =>
            dsimp only
            rw [levelIsEquivFO_eq]
            cases Level.isEquiv s s0 with
            | none => rfl
            | some ok =>
              cases ok with
              | false => rfl
              | true =>
                simp only [↓reduceIte]
                exact checkBlockAgreeFast_eq env nP cvTa0 s0 rest

private theorem consBlockIndsFO_eq (p₁ : BlockShape md) (isRec : Bool) :
    ∀ (cvs : List (ConstantVal md)) (i : Nat) (env : Env md),
      consBlockIndsFO p₁ isRec cvs i env = consBlockInds p₁ isRec cvs i env
  | [], _, _ => rfl
  | cv :: rest, i, env => by
    simp only [consBlockIndsFO, consBlockInds, blockCapsAtFO_eq,
      consBlockIndsFO_eq p₁ isRec rest (i + 1)]

private theorem mapCVPairFstFO_eq :
    ∀ cvs : List (ConstantVal md × Level), mapCVPairFstFO cvs = cvs.map (·.1)
  | [] => rfl
  | _ :: rest => by simp only [mapCVPairFstFO, List.map_cons, mapCVPairFstFO_eq rest]

private theorem checkBlockIndsFast_eq (env : Env md) (p : BlockParts md) (isRec : Bool) :
    checkBlockIndsFast env (mkTrieOfEnv env) p isRec natOps =
      checkBlockInds (fastOpsSilentNat natOps fastCheckFuel false) env p isRec := by
  unfold checkBlockIndsFast checkBlockInds
  cases p.members with
  | nil => rfl
  | cons ms0 rest =>
    dsimp only
    rw [checkBlockTeleFast_eq natOps, silentM_bind_eq]
    cases checkBlockTele (fastOpsSilentNat natOps fastCheckFuel false) env p.nP ms0 with
    | error u => cases u; rfl
    | ok r0 =>
      dsimp only
      rw [checkBlockTelesFast_eq natOps, silentM_bind_eq]
      cases checkBlockTeles (fastOpsSilentNat natOps fastCheckFuel false) env p.nP rest with
      | error u => cases u; rfl
      | ok cvs =>
        dsimp only
        rw [checkBlockAgreeFast_eq natOps, silentM_bind_eq]
        cases checkBlockAgree (fastOpsSilentNat natOps fastCheckFuel false) env p.nP r0.1 r0.2 cvs with
        | error u => cases u; rfl
        | ok _ =>
          simp only [blockWithSortFO_eq, mapCVPairFstFO_eq, consBlockIndsFO_eq, silentM_pure_eq]

private theorem checkBlockFieldSortsFast_eq (env : Env md) (isProp : Bool) (s : Level) (nP : Nat)
    (fvs idxArgs : List (Expr md)) :
    ∀ n : Nat,
      checkBlockFieldSortsFast (mkTrieOfEnv env) isProp s nP fvs idxArgs natOps n =
        checkBlockFieldSorts (fastOpsSilentNat natOps fastCheckFuel false) env isProp s nP
          fvs idxArgs n
  | 0 => rfl
  | j + 1 => by
    unfold checkBlockFieldSortsFast checkBlockFieldSorts
    simp only [fo_inferType natOps, fo_ensureSort natOps, fo_leqLevel natOps,
      ↓unwrapOr_bind_silent, ↓silentM_throw_bind, ↓silentM_pure_bind,
      silentM_throw_eq, silentM_pure_eq, silentM_bind_eq, fvarTypeDFO_eq,
      checkBlockFieldSortsFast_eq env isProp s nP fvs idxArgs j]
    cases fvs[j]? with
    | none => rfl
    | some fv =>
      dsimp only
      cases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env))
          (nP + j) fv.fvarTypeD with
      | error u => cases u; rfl
      | ok ty =>
        dsimp only
        cases ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env))
            (nP + j) ty with
        | error u => cases u; rfl
        | ok u =>
          dsimp only
          cases isProp with
          | false =>
            simp only [Bool.not_false, ↓reduceIte]
            cases Level.leqPure fastCheckFuel u s with
            | none => rfl
            | some b =>
              dsimp only [liftOptSilent]
              cases b with
              | false => rfl
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  levelIsZeroFO_eq, exprListContainsFO_eq]
                cases checkBlockFieldSorts (fastOpsSilentNat natOps fastCheckFuel false) env
                    false s nP fvs idxArgs j with
                | error u => cases u; rfl
                | ok _ => rfl
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              levelIsZeroFO_eq, exprListContainsFO_eq]
            cases checkBlockFieldSorts (fastOpsSilentNat natOps fastCheckFuel false) env
                true s nP fvs idxArgs j with
            | error u => cases u; rfl
            | ok _ => rfl

private theorem allIdxArgsOkIdx_eq {trie₀ : FinalTrie md} {env₀ : Env md}
    (hag₀ : EnvAgree trie₀ 0 env₀) (memberNames : List (Key md)) :
    ∀ es : List (Expr md),
      allIdxArgsOkIdx trie₀ memberNames es =
        es.all fun e => e.constsResolve env₀ && e.memberFree memberNames
  | [] => rfl
  | _ :: rest => by
    simp only [allIdxArgsOkIdx, List.all_cons, constsResolveIdx_eq hag₀, memberFreeFO_eq,
      allIdxArgsOkIdx_eq hag₀ memberNames rest, Bool.and_assoc]

private theorem checkBlockCtorFast_eq {trie₀ : FinalTrie md} {env₀ : Env md}
    (hag₀ : EnvAgree trie₀ 0 env₀) (env₁ : Env md) (p : BlockShape md)
    (ms : MemberShape md) (cvTa cvC : ConstantVal md) (nF : Nat) :
    checkBlockCtorFast trie₀ (mkTrieOfEnv env₁) p ms cvTa cvC nF natOps =
      checkBlockCtor (fastOpsSilentNat natOps fastCheckFuel false) env₀ env₁ p ms cvTa cvC nF := by
  have hag₁ := mkTrieOfEnv_agree env₁
  unfold checkBlockCtorFast checkBlockCtor
  rw [checkConstantValFast_eq' natOps, silentM_bind_eq]
  cases checkConstantVal (fastOpsSilentNat natOps fastCheckFuel false) env₁ cvC with
  | error u => cases u; rfl
  | ok cvCa =>
    dsimp only
    rw [stripPisFO_eq, unwrapOr_bind_silent]
    cases cvCa.type.stripPis (p.nP + nF) with
    | none => rfl
    | some r1 =>
      dsimp only
      rw [blockLpsFO_eq, structCtorResidOkFO_eq']
      cases structCtorResidOk ms.cvT.name p.lps p.nP nF ms.nIdx r1.2 with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, silentM_pure_bind,
          openPisAtFvarsFO_eq', unwrapOr_bind_silent]
        cases openPisAtFvars p.nP cvCa.type 0 with
        | none => rfl
        | some cq =>
          dsimp only
          cases openPisAtFvars p.nP cvTa.type 0 with
          | none => rfl
          | some tq =>
            dsimp only
            rw [mapFvarTypeD_eq', checkStructDomsAtFast_eq' natOps, silentM_bind_eq]
            cases checkStructDomsAt (fastOpsSilentNat natOps fastCheckFuel false) env₁ 0 cq.1
                (tq.1.map Expr.fvarTypeD) p.nP with
            | error u => cases u; rfl
            | ok _ =>
              dsimp only
              cases openPisAtFvars nF cq.2 p.nP with
              | none => rfl
              | some xq =>
                dsimp only
                rw [Expr.getAppArgsFast_eq, exprEqFO_eq, levelParamsToLevels_eq',
                  exprListEqFO_eq, natBeq_eq_beq]
                cases (xq.2.getAppFn == Expr.const ms.cvT.name (p.lps.map .param) &&
                    xq.2.getAppArgs.take p.nP == cq.1 &&
                    xq.2.getAppArgs.length == p.nP + ms.nIdx) with
                | false => rfl
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, silentM_pure_bind,
                    allFvarTypeDResolveIdx_eq' hag₁]
                  cases xq.1.all (fun x => x.fvarTypeD.constsResolve env₁) with
                  | false => rfl
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, silentM_pure_bind,
                      blockMemberNamesFO_eq, allIdxArgsOkIdx_eq hag₀, BlockShape.memberNames]
                    rcases Bool.eq_false_or_eq_true ((xq.2.getAppArgs.drop p.nP).all
                        (fun e => e.constsResolve env₀ &&
                          e.memberFree (p.members.map (·.cvT.name)))) with hb | hb
                    · simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                        silentM_pure_bind, checkBlockFieldSortsFast_eq natOps, silentM_bind_eq]
                      cases checkBlockFieldSorts (fastOpsSilentNat natOps fastCheckFuel false)
                          env₁ p.isProp p.resSort p.nP xq.1 (xq.2.getAppArgs.drop p.nP) nF with
                      | error u => cases u; rfl
                      | ok _ => rfl
                    · simp only [hb, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
                      rfl

private theorem checkBlockMemberCtorsFast_eq {trie₀ : FinalTrie md} {env₀ : Env md}
    (hag₀ : EnvAgree trie₀ 0 env₀) (env₁ : Env md) (p : BlockShape md)
    (ms : MemberShape md) (cvTa : ConstantVal md) :
    ∀ cs : List (ConstantVal md × Nat),
      checkBlockMemberCtorsFast trie₀ (mkTrieOfEnv env₁) p ms cvTa natOps cs =
        checkBlockMemberCtors (fastOpsSilentNat natOps fastCheckFuel false) env₀ env₁ p ms cvTa cs
  | [] => rfl
  | c :: cs => by
    unfold checkBlockMemberCtorsFast checkBlockMemberCtors
    rw [checkBlockCtorFast_eq natOps hag₀, silentM_bind_eq]
    cases checkBlockCtor (fastOpsSilentNat natOps fastCheckFuel false) env₀ env₁ p ms cvTa c.1 c.2 with
    | error u => cases u; rfl
    | ok r =>
      dsimp only
      rw [checkBlockMemberCtorsFast_eq hag₀ env₁ p ms cvTa cs, silentM_bind_eq]
      cases checkBlockMemberCtors (fastOpsSilentNat natOps fastCheckFuel false) env₀ env₁ p ms cvTa cs with
      | error u => cases u; rfl
      | ok _ => rfl

private theorem checkBlockCtorsFast_eq {trie₀ : FinalTrie md} {env₀ : Env md}
    (hag₀ : EnvAgree trie₀ 0 env₀) (env₁ : Env md) (p : BlockShape md) :
    ∀ (ms : List (MemberShape md)) (cvTas : List (ConstantVal md)),
      checkBlockCtorsFast trie₀ (mkTrieOfEnv env₁) p natOps ms cvTas =
        checkBlockCtors (fastOpsSilentNat natOps fastCheckFuel false) env₀ env₁ p (ms.zip cvTas)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | m :: restM, cvTa :: restC => by
    simp only [checkBlockCtorsFast, List.zip_cons_cons, checkBlockCtors,
      checkBlockMemberCtorsFast_eq natOps hag₀, silentM_bind_eq]
    cases checkBlockMemberCtors (fastOpsSilentNat natOps fastCheckFuel false) env₀ env₁ p m cvTa m.ctors with
    | error u => cases u; rfl
    | ok _ =>
      dsimp only
      rw [checkBlockCtorsFast_eq hag₀ env₁ p restM restC]
      cases checkBlockCtors (fastOpsSilentNat natOps fastCheckFuel false) env₀ env₁ p
          (restM.zip restC) with
      | error u => cases u; rfl
      | ok _ => rfl

private theorem checkAbsCtorSortsFast_eq {env : Env md} (ctx : NestCtxFO md)
    (hct : ctx.trie = mkTrieOfEnv env) :
    ∀ (cs : List (ConstantVal md × Nat)) (os : List (List NestFieldKind × Expr md)),
      checkAbsCtorSortsFast ctx natOps cs os =
        checkAbsCtorSorts (fastOpsSilentNat natOps fastCheckFuel false) env
          (ctx.toNestCtx env.find?) cs os
  | [], _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, o :: os => by
    unfold checkAbsCtorSortsFast checkAbsCtorSorts
    simp only [exprAllLevelParamsDefinedFO_eq, NestCtxFO.toNestCtx, NestCtxFO.hiAt, NestCtx.hiAt,
      openPisAtFvarsFO_eq', ↓unwrapOr_bind_silent, ↓silentM_throw_bind, ↓silentM_pure_bind,
      silentM_throw_eq, silentM_pure_eq, silentM_bind_eq]
    cases o.2.allLevelParamsDefined ctx.lps with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases openPisAtFvars c.2 o.2 (ctx.nP + ctx.names.length + 0) with
      | none => rfl
      | some xq =>
        dsimp only
        rw [hct, levelIsZeroFO_eq, ← Level.isEquiv_zero_beq_true,
          checkStructFieldSortsIFast_eq' natOps]
        cases checkStructFieldSortsI (fastOpsSilentNat natOps fastCheckFuel false) env
            (Level.isEquiv ctx.sort .zero == some true) false ctx.sort
            (ctx.nP + ctx.names.length + 0) xq.1 [] c.2 with
        | error u => cases u; rfl
        | ok _ => exact checkAbsCtorSortsFast_eq ctx hct cs os

private theorem checkAbsCtorSortsAllFast_eq {env : Env md} (ctx : NestCtxFO md)
    (hct : ctx.trie = mkTrieOfEnv env) :
    ∀ (css : List (List (ConstantVal md × Nat))) (oss : List (List (List NestFieldKind × Expr md))),
      checkAbsCtorSortsAllFast ctx natOps css oss =
        checkAbsCtorSortsAll (fastOpsSilentNat natOps fastCheckFuel false) env
          (ctx.toNestCtx env.find?) css oss
  | [], _ => rfl
  | _ :: _, [] => rfl
  | cs :: css, os :: oss => by
    simp only [checkAbsCtorSortsAllFast, checkAbsCtorSortsAll]
    rw [checkAbsCtorSortsFast_eq natOps ctx hct, silentM_bind_eq]
    cases checkAbsCtorSorts (fastOpsSilentNat natOps fastCheckFuel false) env
        (ctx.toNestCtx env.find?) cs os with
    | error u => cases u; rfl
    | ok _ => exact checkAbsCtorSortsAllFast_eq ctx hct css oss

private def NestCtxPairRel (env : Env md)
    (rF : SilentM md (NestCtxFO md × List (Expr md)))
    (r : SilentM md (NestCtx md × List (Expr md))) : Prop :=
  match rF, r with
  | .error _, .error _ => True
  | .ok (ctxF, hsF), .ok (ctx, hs) =>
    ctxF.trie = mkTrieOfEnv env ∧ ctxF.toNestCtx env.find? = ctx ∧ hsF = hs
  | _, _ => False

private theorem blockNestCtxFO_rel (env : Env md) (p : BlockShape md)
    (cvTas : List (ConstantVal md)) :
    NestCtxPairRel env
      (blockNestCtxFO p cvTas (mkTrieOfEnv env))
      (blockNestCtx p cvTas env.find? : SilentM md (NestCtx md × List (Expr md))) := by
  unfold blockNestCtxFO blockNestCtx
  cases cvTas with
  | nil => trivial
  | cons cvTa0 rest =>
    simp only [List.head?_cons, openPisAtFvarsFO_eq', ↓unwrapOr_bind_silent,
      silentM_pure_eq, silentM_bind_eq]
    cases openPisAtFvars p.nP cvTa0.type 0 with
    | none => trivial
    | some pq =>
      dsimp only
      let ctxF : NestCtxFO md :=
        ⟨blockMemberNamesFO p.members, blockLpsFO p, p.nP, blockNIdxsFO p.members,
         pq.1, p.resSort, mkTrieOfEnv env⟩
      have hctx : ctxF.toNestCtx env.find? = p.nestCtx pq.1 env.find? := by
        simp only [ctxF, NestCtxFO.toNestCtx, BlockShape.nestCtx, BlockShape.memberNames,
          BlockShape.nIdxs, blockMemberNamesFO_eq, blockLpsFO_eq, blockNIdxsFO_eq]
      rw [nestHolesFO_eq ctxF rfl, hctx]
      cases nestHoles (p.nestCtx pq.1 env.find?) with
      | none => trivial
      | some hs => exact ⟨rfl, hctx, rfl⟩

private theorem mapMemberCtorsFO_eq :
    ∀ ms : List (MemberShape md), mapMemberCtorsFO ms = ms.map (·.ctors)
  | [] => rfl
  | _ :: rest => by simp only [mapMemberCtorsFO, List.map_cons, mapMemberCtorsFO_eq rest]

private theorem mapOutKinds1FO_eq :
    ∀ os : List (List NestFieldKind × Expr md), mapOutKinds1FO os = os.map (·.1)
  | [] => rfl
  | _ :: rest => by simp only [mapOutKinds1FO, List.map_cons, mapOutKinds1FO_eq rest]

private theorem mapOutKindsFO_eq :
    ∀ oss : List (List (List NestFieldKind × Expr md)),
      mapOutKindsFO oss = oss.map (·.map (·.1))
  | [] => rfl
  | _ :: rest => by
    simp only [mapOutKindsFO, List.map_cons, mapOutKinds1FO_eq, mapOutKindsFO_eq rest]

private theorem mapOutNfs1FO_eq :
    ∀ os : List (List NestFieldKind × Expr md), mapOutNfs1FO os = os.map (·.2)
  | [] => rfl
  | _ :: rest => by simp only [mapOutNfs1FO, List.map_cons, mapOutNfs1FO_eq rest]

private theorem mapOutNfsFO_eq :
    ∀ oss : List (List (List NestFieldKind × Expr md)),
      mapOutNfsFO oss = oss.map (·.map (·.2))
  | [] => rfl
  | _ :: rest => by
    simp only [mapOutNfsFO, List.map_cons, mapOutNfs1FO_eq, mapOutNfsFO_eq rest]

private theorem checkBlockPositivityFast_rel (env₁ : Env md) (p : BlockParts md)
    (cvTas : List (ConstantVal md)) (ctorsAs : List (List (ConstantVal md × Nat))) :
    SilentStateRel
      (match checkBlockPositivityFast (mkTrieOfEnv env₁) p cvTas ctorsAs natOps with
       | .error u => .error u
       | .ok (k, n, st) => .ok ((k, n), st))
      (match checkBlockPositivity (fastOpsSilentNat natOps fastCheckFuel false)
          env₁ env₁.find? p cvTas ctorsAs with
       | .error u => .error u
       | .ok (k, n, st) => .ok ((k, n), st)) := by
  unfold checkBlockPositivityFast checkBlockPositivity
  have hctx := blockNestCtxFO_rel env₁ p.toBlockShape cvTas
  simp only [silentM_bind_eq, silentM_pure_eq]
  cases hF : blockNestCtxFO p.toBlockShape cvTas (mkTrieOfEnv env₁) with
  | error _ =>
    cases hS : (blockNestCtx p.toBlockShape cvTas env₁.find? : SilentM md (NestCtx md × List (Expr md))) with
    | error _ => trivial
    | ok _ => rw [hF, hS] at hctx; dsimp only [NestCtxPairRel] at hctx
  | ok pF =>
    cases hS : (blockNestCtx p.toBlockShape cvTas env₁.find? : SilentM md (NestCtx md × List (Expr md))) with
    | error _ => rw [hF, hS] at hctx; dsimp only [NestCtxPairRel] at hctx
    | ok pS =>
      rw [hF, hS] at hctx
      rcases pF with ⟨ctxF, holesF⟩; rcases pS with ⟨ctxS, holesS⟩
      rcases hctx with ⟨hct, rfl, rfl⟩
      dsimp only
      rw [mapMemberCtorsFO_eq, nestUniformFO_eq ctxF env₁.find?]
      cases (nestUniform (ctxF.toNestCtx env₁.find?) (p.members.map (·.ctors)) : SilentM md Unit) with
      | error u => cases u; trivial
      | ok _ =>
        dsimp only
        rw [nestUniformFO_eq ctxF env₁.find?]
        cases (nestUniform (ctxF.toNestCtx env₁.find?) ctorsAs : SilentM md Unit) with
        | error u => cases u; trivial
        | ok _ =>
          dsimp only
          have hr := nestRootFO_rel natOps ctxF hct holesF ctorsAs {} {} NestStateRel.empty
          cases hRF : nestRootFO ctxF natOps holesF ctorsAs {} with
          | error _ =>
            cases hRS : nestRoot (fastOpsSilentNat natOps fastCheckFuel false) env₁
                (ctxF.toNestCtx env₁.find?) holesF ctorsAs {} with
            | error _ => trivial
            | ok _ => rw [hRF, hRS] at hr; dsimp only [SilentStateRel] at hr
          | ok rF =>
            cases hRS : nestRoot (fastOpsSilentNat natOps fastCheckFuel false) env₁
                (ctxF.toNestCtx env₁.find?) holesF ctorsAs {} with
            | error _ => rw [hRF, hRS] at hr; dsimp only [SilentStateRel] at hr
            | ok rS =>
              rw [hRF, hRS] at hr
              rcases rF with ⟨outsF, stF⟩; rcases rS with ⟨outsS, stS⟩
              rcases hr with ⟨rfl, hrel⟩
              dsimp only
              rw [checkAbsCtorSortsAllFast_eq natOps ctxF hct]
              cases checkAbsCtorSortsAll (fastOpsSilentNat natOps fastCheckFuel false) env₁
                  (ctxF.toNestCtx env₁.find?) ctorsAs outsF with
              | error u => cases u; trivial
              | ok _ =>
                exact ⟨by simp only [mapOutKindsFO_eq, mapOutNfsFO_eq], hrel⟩

private theorem checkBlockIdxSortsFast_eq (env₁ : Env md) (p : BlockShape md) :
    ∀ (ms : List (MemberShape md)) (cvTas : List (ConstantVal md)),
      checkBlockIdxSortsFast (mkTrieOfEnv env₁) p natOps ms cvTas =
        checkBlockIdxSorts (fastOpsSilentNat natOps fastCheckFuel false) env₁ p (ms.zip cvTas)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | m :: restM, cvTa :: restC => by
    simp only [checkBlockIdxSortsFast, List.zip_cons_cons, checkBlockIdxSorts,
      openPisAtFvarsFO_eq', ↓unwrapOr_bind_silent, silentM_bind_eq, silentM_pure_eq]
    cases openPisAtFvars (p.nP + m.nIdx) cvTa.type 0 with
    | none => rfl
    | some tq =>
      dsimp only
      rw [checkStructFieldSortsIFast_eq' natOps]
      cases checkStructFieldSortsI (fastOpsSilentNat natOps fastCheckFuel false) env₁ true false
          p.resSort p.nP (tq.1.drop p.nP) [] m.nIdx with
      | error u => cases u; rfl
      | ok _ =>
        dsimp only
        rw [checkBlockIdxSortsFast_eq env₁ p restM restC]
        cases checkBlockIdxSorts (fastOpsSilentNat natOps fastCheckFuel false) env₁ p
            (restM.zip restC) with
        | error u => cases u; rfl
        | ok _ => rfl

/-! ## Section 8: `RecCheck` equalities -/

private theorem targetAbsFO_eq (names : List (Key md)) (lvls : List Level) (holes : List (Expr md)) :
    ∀ e : Expr md, targetAbsFO names lvls holes e = targetAbs names lvls holes e
  | .bvar _ | .fvar _ _ | .sort _ | .lit _ => rfl
  | .const n us => by
    simp only [targetAbsFO, targetAbs, levelListEqFO_eq, keyListFindIdxFO_zero] <;> rfl
  | .app a b => by
    simp only [targetAbsFO, targetAbs, targetAbsFO_eq names lvls holes a,
      targetAbsFO_eq names lvls holes b]
  | .lam t b _ => by
    simp only [targetAbsFO, targetAbs, targetAbsFO_eq names lvls holes t,
      targetAbsFO_eq names lvls holes b]
  | .forallE t b _ => by
    simp only [targetAbsFO, targetAbs, targetAbsFO_eq names lvls holes t,
      targetAbsFO_eq names lvls holes b]
  | .letE t v b _ => by
    simp only [targetAbsFO, targetAbs, targetAbsFO_eq names lvls holes t,
      targetAbsFO_eq names lvls holes v, targetAbsFO_eq names lvls holes b]
  | .proj _ _ e => by
    simp only [targetAbsFO, targetAbs, targetAbsFO_eq names lvls holes e]

private theorem targetHolesGoFO_eq (base : Nat) :
    ∀ (t : Nat) (tys : List (Expr md)),
      targetHolesGoFO base t tys =
        (List.range tys.length).map fun j => Expr.fvar (base + (t + j)) (tys.getD j default)
  | _, [] => rfl
  | t, ty :: rest => by
    have hrange : ∀ (n : Nat) (f : Nat → Expr md),
        (List.range (n + 1)).map f = f 0 :: (List.range n).map (fun j => f (j + 1)) := by
      intro n f; induction n with
      | zero => rfl
      | succ n ihn =>
        rw [List.range_succ, List.map_append, ihn, List.range_succ, List.map_append]; simp
    rw [List.length_cons, hrange, targetHolesGoFO, targetHolesGoFO_eq base (t + 1) rest]
    simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    apply List.map_congr_left
    intro j _
    congr 1; omega

private theorem targetHolesGoFO_zero (base : Nat) (tys : List (Expr md)) :
    targetHolesGoFO base 0 tys = targetHoles tys base := by
  simpa [targetHoles] using targetHolesGoFO_eq base 0 tys

private theorem targetCanonParamsFO_eq (params : List (Expr md)) (e : Expr md) :
    replaceFVarsTableFO 0 params e = targetCanonParams params e := by
  unfold targetCanonParams
  rw [replaceFVarsTableFO_eq, Expr.replaceFVarsMemo_eq]
  apply replaceFVars_congr
  intro i
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  by_cases h : i < params.length
  · simp [h]
  · simp [h, List.getElem?_eq_none (Nat.le_of_not_lt h)]

private theorem mapTargetCanonParamsFO_eq (params : List (Expr md)) :
    ∀ ds : List (Expr md),
      mapReplaceFVarsTableFO 0 params ds = ds.map (targetCanonParams params)
  | [] => rfl
  | _ :: rest => by
    simp only [mapReplaceFVarsTableFO, List.map_cons, targetCanonParamsFO_eq,
      mapTargetCanonParamsFO_eq params rest]

private theorem targetLevelsEquivFO_eq :
    ∀ (us vs : List Level),
      (match targetLevelsEquivFO us vs with | none => .error () | some b => .ok b : SilentM md Bool) =
        targetLevelsEquiv us vs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | u :: us, v :: vs => by
    simp only [targetLevelsEquivFO, targetLevelsEquiv, levelIsEquivFO_eq, liftFueled_bind_silent]
    cases Level.isEquiv u v with
    | none => rfl
    | some b =>
      cases b with
      | false => rfl
      | true => exact targetLevelsEquivFO_eq us vs

private theorem targetParamsDefEqFast_eq_aux (env : Env md) (p : BlockShape md)
    (formerTys : List (Expr md)) (dep : Nat) :
    ∀ (xs ys : List (Expr md)),
      targetParamsDefEqFast (mkTrieOfEnv env) (p.members.map (·.cvT.name))
          (p.lps.map .param) p.members.length formerTys dep natOps xs ys =
        targetParamsDefEq (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys dep xs ys
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [targetParamsDefEqFast, targetParamsDefEq, BlockShape.memberNames, BlockShape.k,
      targetHolesGoFO_zero, targetAbsFO_eq, targetAbsMemo_eq, fo_isDefEq natOps, silentM_bind_eq,
      silentM_pure_eq]
    cases isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env))
        (dep + p.members.length)
        (targetAbs (p.members.map (·.cvT.name)) (p.lps.map .param) (targetHoles formerTys dep) x)
        (targetAbs (p.members.map (·.cvT.name)) (p.lps.map .param) (targetHoles formerTys dep) y) with
    | error u => cases u; rfl
    | ok ok =>
      cases ok with
      | false => rfl
      | true => exact targetParamsDefEqFast_eq_aux env p formerTys dep xs ys

private theorem targetParamsDefEqFast_eq (env : Env md) (p : BlockShape md)
    (formerTys : List (Expr md)) (dep : Nat) (xs ys : List (Expr md)) :
      targetParamsDefEqFast (mkTrieOfEnv env) (blockMemberNamesFO p.members)
          (levelParamsToLevels (blockLpsFO p)) p.members.length formerTys dep natOps xs ys =
        targetParamsDefEq (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys dep xs ys := by
  rw [blockMemberNamesFO_eq, blockLpsFO_eq, levelParamsToLevels_eq']
  exact targetParamsDefEqFast_eq_aux natOps env p formerTys dep xs ys

private theorem targetClassMatchFast_eq (env : Env md) (p : BlockShape md)
    (formerTys pfvs : List (Expr md)) (lvls₁ : List Level) (ds₁ : List (Expr md))
    (lvls₂ : List Level) (ds₂ : List (Expr md)) :
    targetClassMatchFast (mkTrieOfEnv env) (blockMemberNamesFO p.members)
        (levelParamsToLevels (blockLpsFO p)) p.members.length formerTys pfvs lvls₁ ds₁ lvls₂ ds₂ natOps =
      targetClassMatch (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys pfvs
        lvls₁ ds₁ lvls₂ ds₂ := by
  unfold targetClassMatchFast targetClassMatch
  rw [silentM_bind_eq, ← targetLevelsEquivFO_eq (md := md)]
  cases targetLevelsEquivFO lvls₁ lvls₂ with
  | none => rfl
  | some ok =>
    cases ok with
    | false => rfl
    | true =>
      simp only [↓reduceIte, mapTargetCanonParamsFO_eq]
      exact targetParamsDefEqFast_eq natOps env p formerTys pfvs.length ds₁
        (ds₂.map (targetCanonParams pfvs))

private theorem anyCtorNameEqFO_eq (target : Key md) :
    ∀ cs : List (ConstantVal md × Nat),
      anyCtorNameEqFO target cs = cs.any (·.1.name == target)
  | [] => rfl
  | _ :: rest => by
    simp only [anyCtorNameEqFO, List.any_cons, keyEqFO_eq, anyCtorNameEqFO_eq target rest]

private theorem targetMajorNfsFast_eq (env : Env md) (p : BlockShape md)
    (formerTys pfvs : List (Expr md)) (lvls : List Level) (ds : List (Expr md))
    (ctors : List (ConstantVal md × Nat)) :
    ∀ es : List (NestCtorNf md),
      targetMajorNfsFast (mkTrieOfEnv env) (blockMemberNamesFO p.members)
          (levelParamsToLevels (blockLpsFO p)) p.members.length formerTys pfvs lvls ds ctors natOps es =
        targetMajorNfs (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys pfvs
          lvls ds ctors es
  | [] => rfl
  | e :: es => by
    unfold targetMajorNfsFast targetMajorNfs
    rw [anyCtorNameEqFO_eq]
    cases ctors.any (·.1.name == e.ctor) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, silentM_pure_bind,
        targetMajorNfsFast_eq env p formerTys pfvs lvls ds ctors es, silentM_bind_eq]
      cases targetMajorNfs (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys pfvs
          lvls ds ctors es with
      | error u => cases u; rfl
      | ok _ => rfl
    | true =>
      simp only [↓reduceIte, targetClassMatchFast_eq natOps, silentM_bind_eq]
      cases targetClassMatch (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys pfvs
          lvls ds e.lvls e.ds with
      | error u => cases u; rfl
      | ok hit =>
        dsimp only
        rw [targetMajorNfsFast_eq env p formerTys pfvs lvls ds ctors es]
        cases targetMajorNfs (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys pfvs
            lvls ds ctors es with
        | error u => cases u; rfl
        | ok _ => rfl

private theorem targetCtorsOf_eq_nestContainerIdx {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (I : Key md) :
    nestContainerIdx trie I = targetCtorsOf (mkFEnv env) I := by
  unfold nestContainerIdx targetCtorsOf
  rw [hag I, mkFEnv_find?]
  cases env.find? I with
  | none => rfl
  | some ci =>
    cases ci with
    | indInfo _ caps =>
      dsimp only
      have hcoll : collectContainerCtorsIdx trie I caps.ctors =
          caps.ctors.mapM fun n => ((mkFEnv env).find? n).bind (nestCtorEntry I) := by
        rw [collectContainerCtorsIdx_eq hag]
        congr 1; funext n; rw [mkFEnv_find?]
      rw [hcoll]
      cases caps.ctors.mapM (fun n => ((mkFEnv env).find? n).bind (nestCtorEntry I)) with
      | none => rfl
      | some cs =>
        cases cs with
        | nil => rfl
        | cons c0 rest => simp only [mapShapeCtors_eq']
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _
    | recInfo _ _ _ _ | projInfo _ => rfl

private theorem targetOutsideInstIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (I : Key md) (us : List Level) (ds : List (Expr md)) :
    targetOutsideInstIdx trie I us ds =
      (targetOutsideInst (mkFEnv env) I us ds : SilentM md (Nat × Level)) := by
  unfold targetOutsideInstIdx targetOutsideInst
  rw [hag I, mkFEnv_find?]
  simp only [↓unwrapOr_bind_silent, ↓silentM_throw_bind, ↓silentM_pure_bind,
    silentM_throw_eq, silentM_pure_eq, silentM_bind_eq]
  cases env.find? I with
  | none => rfl
  | some ci =>
    cases ci with
    | indInfo cvI _ =>
      dsimp only
      rw [natBeq_eq_beq, stripPisFO_eq]
      by_cases hlen : us.length = cvI.levelParams.length
      · simp only [hlen, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases cvI.type.stripPis ds.length with
        | none => rfl
        | some _ =>
          simp only [Option.isNone_some, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
            exprInstLevelParamsFO_eq, instPisWithFO_eq]
          cases instPisWith ds (cvI.type.instantiateLevelParams cvI.levelParams us) with
          | none => rfl
          | some ty =>
            simp only [piBindersFO_eq]
            cases ty.piBinders with
            | mk bs body => cases body <;> rfl
      · simp [hlen]
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _
    | recInfo _ _ _ _ | projInfo _ => rfl

private theorem anyNestOccZeroFO_eq (names : List (Key md)) :
    ∀ ds : List (Expr md),
      anyNestOccZeroFO names ds = ds.any fun x => x.nestOccMemo names 0 0
  | [] => rfl
  | _ :: rest => by
    simp only [anyNestOccZeroFO, List.any_cons, nestOccFO_eq_memo, anyNestOccZeroFO_eq names rest]

private theorem targetMajorOfIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (p : BlockShape md)
    (ctorsAs : List (List (ConstantVal md × Nat))) (pfvs fvs : List (Expr md)) (mty : Expr md) :
    targetMajorOfIdx trie p ctorsAs pfvs fvs mty =
      (targetMajorOf (mkFEnv env) p ctorsAs pfvs fvs mty : SilentM md (TargetMajor md)) := by
  unfold targetMajorOfIdx targetMajorOf BlockShape.memberNames
  simp only [Expr.getAppArgsFast_eq, blockMemberNamesFO_eq, keyListFindIdxFO_zero, blockLpsFO_eq,
    levelParamsToLevels_eq', levelListEqFO_eq, exprListEqFO_eq, keyEqFO_eq, natBeq_eq_beq,
    allBvarZeroFvarLeFO_eq, anyNestOccZeroFO_eq, targetCtorsOf_eq_nestContainerIdx hag,
    targetOutsideInstIdx_eq hag, levelIsEquivFO_eq, ↓unwrapOr_bind_silent,
    ↓liftFueled_bind_silent, ↓silentM_throw_bind, ↓silentM_pure_bind,
    silentM_throw_eq, silentM_pure_eq, silentM_bind_eq]
  cases mty.getAppFn with
  | const I us =>
    dsimp only
    cases (p.members.map (·.cvT.name)).findIdx? (· == I) with
    | some t =>
      dsimp only
      cases p.members[t]? with
      | none => rfl
      | some ms =>
        cases ctorsAs[t]? with
        | none => rfl
        | some ctorsA => rfl
    | none =>
      dsimp only
      cases (I == quotName) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases targetCtorsOf (mkFEnv env) I with
        | none => rfl
        | some q =>
          rcases q with ⟨nPc, ctors⟩
          dsimp only
          rw [ite_not_bool, ite_not_bool]
          split
          · split
            · cases (targetOutsideInst (mkFEnv env) I us (List.take nPc mty.getAppArgs) :
                  SilentM md (Nat × Level)) with
              | error u => cases u; rfl
              | ok r =>
                rcases r with ⟨nIdx, sI⟩
                dsimp only
                cases Level.isEquiv sI p.resSort with
                | none => rfl
                | some b => cases b <;> rfl
            · rfl
          · rfl
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
  | letE _ _ _ _ | lit _ | proj _ _ _ => rfl

private theorem targetPinTysFast_eq (env : Env md) (d : Nat) :
    ∀ xs : List (Expr md),
      targetPinTysFast (mkTrieOfEnv env) d natOps xs =
        targetPinTys (fastOpsSilentNat natOps fastCheckFuel false) env d xs
  | [] => rfl
  | x :: xs => by
    unfold targetPinTysFast targetPinTys
    simp only [fo_inferType natOps, silentM_bind_eq]
    cases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) d x with
    | error u => cases u; rfl
    | ok _ => exact targetPinTysFast_eq env d xs

private theorem targetMajorPinsFast_eq (env : Env md) (rP : Nat) (M : TargetMajor md) :
    targetMajorPinsFast (mkTrieOfEnv env) rP M natOps =
      targetMajorPins (fastOpsSilentNat natOps fastCheckFuel false) env rP M := by
  unfold targetMajorPinsFast targetMajorPins
  cases M.member with
  | some _ => rfl
  | none =>
    simp only [Option.isNone_none, ↓reduceIte, targetPinTysFast_eq natOps, fo_inferType natOps,
      silentM_bind_eq, silentM_pure_eq]
    cases targetPinTys (fastOpsSilentNat natOps fastCheckFuel false) env rP M.ds with
    | error u => cases u; rfl
    | ok _ =>
      cases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) rP
          (Expr.mkAppN (.const M.ind M.lvls) M.ds) with
      | error u => cases u; rfl
      | ok _ => rfl

private theorem mapRecNamesFO_eq :
    ∀ rs : List (RecShape md), mapRecNamesFO rs = rs.map (·.cvR.name)
  | [] => rfl
  | _ :: rest => by simp only [mapRecNamesFO, List.map_cons, mapRecNamesFO_eq rest]

private theorem mapRawCtorNamesFO_eq :
    ∀ cs : List (ConstantVal md × Nat × Nat), mapRawCtorNamesFO cs = cs.map (·.1.name)
  | [] => rfl
  | _ :: rest => by simp only [mapRawCtorNamesFO, List.map_cons, mapRawCtorNamesFO_eq rest]

private theorem targetRecPinsFO_eq (p : BlockShape md) (block : List (ConstantInfo md)) :
    targetRecPinsFO p block = (targetRecPins p block : SilentM md Unit) := by
  unfold targetRecPinsFO targetRecPins BlockShape.k BlockShape.allCtors
  simp only [blockRecLpsOkFO_eq, blockRecNamesUnreservedFO_eq, mapRecNamesFO_eq, keysNodupFO_eq,
    blockSplitFO_eq, ↓silentM_throw_bind, ↓silentM_pure_bind, silentM_throw_eq, silentM_pure_eq]
  cases blockRecLpsOk p with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases blockRecNamesUnreserved p with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hnd : (p.recs.map (·.cvR.name)).Nodup
      · simp only [hnd, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases blockSplit block with
        | none => rfl
        | some q =>
          rcases q with ⟨cvTs, cs, rs⟩
          dsimp only
          rw [natBeq_eq_beq, natBeq_eq_beq, blockAllCtorsFO_eq, mapCtorNames_eq',
            mapRawCtorNamesFO_eq, keyListEqFO_eq]
      · simp only [hnd, decide_false, Bool.not_false, ↓reduceIte]

private theorem targetCtorAtFO_eq (M : TargetMajor md) (c : ConstantVal md) :
    targetCtorAtFO M c = targetCtorAt M c := by
  unfold targetCtorAtFO targetCtorAt
  cases M.member <;> simp [exprInstLevelParamsFO_eq]

private theorem binderListEraseEqFO_eq :
    ∀ (xs ys : List (Expr md × BinderMeta)),
      binderListEraseEqFO xs ys =
        (xs.map (fun b => (b.1.eraseFvarTypes, b.2)) == ys.map (fun b => (b.1.eraseFvarTypes, b.2)))
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [binderListEraseEqFO, List.map_cons, exprEqFO_eq, eraseFvarTypesFO_eq,
      binderMetaEqFO_eq, binderListEraseEqFO_eq xs ys]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq, Prod.mk.injEq, and_assoc]

private theorem exprListEraseEqFO_eq :
    ∀ (xs ys : List (Expr md)),
      exprListEraseEqFO xs ys = (xs.map Expr.eraseFvarTypes == ys.map Expr.eraseFvarTypes)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [exprListEraseEqFO, List.map_cons, exprEqFO_eq, eraseFvarTypesFO_eq,
      exprListEraseEqFO_eq xs ys]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq]

private theorem targetK53Fast_eq (env : Env md) (p : BlockShape md) (formerTys : List (Expr md))
    (Mc : TargetMajor md) (tele : List (Expr md × BinderMeta)) (majDom f : Expr md) :
    targetK53Fast (mkTrieOfEnv env) (blockMemberNamesFO p.members)
        (levelParamsToLevels (blockLpsFO p)) p.members.length formerTys Mc tele majDom f natOps =
      targetK53 (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys Mc tele majDom f := by
  unfold targetK53Fast targetK53
  simp only [targetClassMatchFast_eq natOps]
  rw [stripPisFO_eq]
  cases f.stripPis tele.length with
  | none => rfl
  | some q =>
    rcases q with ⟨teleW, leafW⟩
    dsimp only
    rw [binderListEraseEqFO_eq]
    simp only [bne]
    by_cases hc : (teleW.map (fun b => (b.1.eraseFvarTypes, b.2)) ==
        tele.map (fun b => (b.1.eraseFvarTypes, b.2))) = true
    rotate_left
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.not_false, ↓reduceIte, silentM_pure_eq]
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases leafW.getAppFn with
      | const I' us' =>
        cases majDom.getAppFn with
        | const I _ =>
          simp only [Expr.getAppArgsFast_eq, keyEqFO_eq, natBeq_eq_beq, exprListEraseEqFO_eq,
            blockMemberNamesFO_eq, nestOccFO_eq_memo, BlockShape.memberNames] <;> rfl
        | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
        | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
      | letE _ _ _ _ | lit _ | proj _ _ _ => rfl

private theorem targetPiDomsWithFO_eq :
    ∀ (xs : List (Expr md)) (e : Expr md), targetPiDomsWithFO xs e = targetPiDomsWith xs e
  | [], _ => rfl
  | x :: xs, e => by
    cases e with
    | forallE d b _ =>
      simp only [targetPiDomsWithFO, targetPiDomsWith, instantiate1FO_eq, targetPiDomsWithFO_eq xs]
      cases targetPiDomsWith xs (b.instantiate1 x) <;> rfl
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl

private theorem nestedRuleSynIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (lps : List LevelParam) (tyA : Expr md) (mI rP cnP : Nat) :
    nestedRuleSynIdx trie lps tyA mI rP cnP =
      nestedRuleSyn (·.constsResolve env) lps tyA mI rP cnP := by
  unfold nestedRuleSynIdx nestedRuleSyn
  rw [natBle_eq_decide]
  by_cases hle : rP ≤ mI
  · simp only [hle, decide_true, ↓reduceIte, stripPisFO_eq]
    cases tyA.stripPis mI with
    | none => rfl
    | some q =>
      rcases q with ⟨tele, body⟩
      dsimp only
      cases body with
      | forallE dom _ _ =>
        dsimp only
        cases dom.getAppFn with
        | const _D lvls =>
          dsimp only
          simp only [Expr.getAppArgsFast_eq, mapLowerBVarsFO_eq, exprListEqFO_eq,
            mapLiftLooseBVars_eq', mkBVarDesc_eq', allNestedPinsOkIdx_eq' hag,
            allLevelsParamsDefined_eq', natBeq_eq_beq]
          split <;> split <;> first
            | rfl
            | (rename_i h1 h2
               simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at h1 h2
               first | exact absurd h1 h2 | exact absurd h2 h1)
        | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
        | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
      | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
  · simp [hle]

private theorem auxRuleFireRIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (cv : ConstantVal md) (mI rP nPc : Nat) :
    auxRuleFireRIdx trie cv mI rP nPc = auxRuleFireR (·.constsResolve env) cv mI rP nPc := by
  simp only [auxRuleFireRIdx, auxRuleFireR, nestedRuleSynIdx_eq hag] <;> rfl

private theorem mapAuxRecRulesFO_eq (fire : RecRuleFire md) :
    ∀ rs : List (RecRule md),
      mapAuxRecRulesFO fire rs = rs.map fun rl => { rl with fire := fire, k := false }
  | [] => rfl
  | _ :: rest => by simp only [mapAuxRecRulesFO, List.map_cons, mapAuxRecRulesFO_eq fire rest]

private theorem tgtStoredRulesIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (cv : ConstantVal md) (mI rP : Nat) (M : TargetMajor md)
    (rhss : List (Expr md)) :
    tgtStoredRulesIdx trie cv mI rP M rhss =
      tgtStoredRules env.find? (·.constsResolve env) cv mI rP M rhss := by
  unfold tgtStoredRulesIdx tgtStoredRules
  rw [sumRulesIdx_eq' hag]
  cases M.member with
  | some _ => rfl
  | none => simp only [mapAuxRecRulesFO_eq, auxRuleFireRIdx_eq hag]

private theorem anyRecOutsideFO_eq (k : Nat) :
    ∀ rs : List (RecShape md), anyRecOutsideFO k rs = rs.any fun rc => !(rc.tgt < k)
  | [] => rfl
  | _ :: rest => by
    simp only [anyRecOutsideFO, List.any_cons, natBlt_eq_decide, anyRecOutsideFO_eq k rest]

private theorem blockNestedBitFO_eq (p : BlockShape md) (kinds : List (List (List NestFieldKind))) :
    blockNestedBitFO p kinds = blockNestedBit p kinds := by
  simp only [blockNestedBitFO, blockNestedBit, BlockShape.k, nestKindsFlatFO_eq, anyRecOutsideFO_eq] <;> rfl

private theorem consBlockRecsBareF_mkFEnv (p : BlockShape md) :
    ∀ (m : Nat) (cs : List (ConstantVal md × Nat)) (env : Env md),
      consBlockRecsBareF p m cs (mkFEnv env) = mkFEnv (consBlockRecsBare p m cs env)
  | _, [], _ => rfl
  | m, (cvRa, _) :: rest, env => by
    simp only [consBlockRecsBareF, consBlockRecsBare, mkFEnv_push_eq]
    exact consBlockRecsBareF_mkFEnv p (m + 1) rest _

private theorem consBlockRecsBareTrieFO_eq (p : BlockShape md) (Ms : List (TargetMajor md)) :
    ∀ (m : Nat) (cvGs : List (ConstantVal md)) (recCls : List Nat) (env : Env md),
      consBlockRecsBareTrieFO p m cvGs recCls (mkTrieOfEnv env) =
        mkTrieOfEnv (consBlockRecsBare p m
          ((cvGs.zip recCls).map fun q => (q.1, (Ms.getD q.2 default).nIdx)) env)
  | _, [], _, _ => rfl
  | _, _ :: _, [], _ => rfl
  | m, cvRa :: restC, _ :: restR, env => by
    simp only [consBlockRecsBareTrieFO, List.zip_cons_cons, List.map_cons, consBlockRecsBare]
    exact consBlockRecsBareTrieFO_eq p Ms (m + 1) restC restR
      ⟨.recInfo cvRa (p.majorIdxAt m) (p.rulePrefixAt m) [] :: env.consts⟩

private theorem consBlockRecsTIdx_eq {trie : FinalTrie md} {env₂ : Env md}
    (hag : EnvAgree trie 0 env₂) (p : BlockShape md) :
    ∀ (m : Nat) (out : List (ConstantVal md × TargetMajor md × List (Expr md))) (env : Env md),
      consBlockRecsTIdx trie p m out env =
        consBlockRecsT env₂.find? (·.constsResolve env₂) p m out env
  | _, [], _ => rfl
  | m, (cv, M, rhss) :: rest, env => by
    simp only [consBlockRecsTIdx, consBlockRecsT, tgtStoredRulesIdx_eq hag,
      consBlockRecsTIdx_eq hag p (m + 1) rest]

/-! ## Section 9: `GenRec` equalities -/

private theorem mapClassBinderFO_eq :
    ∀ xs : List (Expr md), mapClassBinderFO xs = xs.map classBinder
  | [] => rfl
  | _ :: rest => by
    simp only [mapClassBinderFO, List.map_cons, classBinder, fvarTypeDFO_eq,
      mapClassBinderFO_eq rest]

private theorem mapGenBinderFO_eq (g : ClassGen md) :
    ∀ xs : List (Expr md), mapGenBinderFO (classGenBmFO g) xs = xs.map g.binder
  | [] => rfl
  | x :: rest => by
    simp only [mapGenBinderFO, List.map_cons, mapGenBinderFO_eq g rest, fvarTypeDFO_eq]
    rfl

private theorem gr_mapM_range_succ {β : Type} (f : Nat → Option β) (n : Nat) :
    (List.range (n + 1)).mapM f =
      (f 0).bind fun x => ((List.range n).mapM fun j => f (j + 1)).bind fun xs => some (x :: xs) := by
  rw [List.range_succ_eq_map, List.mapM_cons, List.mapM_map]
  rfl

private theorem classGenMotVarFO_eq (g : ClassGen md) (c : Nat) :
    classGenMotVarFO g c = g.motVar c := by
  unfold classGenMotVarFO ClassGen.motVar classGenSlotVarFO ClassGen.slotVar
  rw [classReadMotiveSlotGoFO_zero]
  cases ClassRead.motiveSlot ⟨g.slots, []⟩ c <;> rfl

private theorem classGenMajorFO_eq (g : ClassGen md) (c d : Nat) :
    classGenMajorFO g c d = g.major c d := by
  simp only [classGenMajorFO, ClassGen.major, instPisWithFO_eq, openPisAtFvarsFO_eq']
  cases instPisWith (g.cls.getD c default).ds (g.formerTys.getD c default) with
  | none => rfl
  | some ty =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases openPisAtFvars (g.cls.getD c default).nIdx ty d with
    | none => rfl
    | some q => rfl

private theorem classGenMotiveTyFO_eq (g : ClassGen md) (c d : Nat) :
    classGenMotiveTyFO g c d = g.motiveTy c d := by
  unfold classGenMotiveTyFO ClassGen.motiveTy
  rw [classGenMajorFO_eq]
  cases g.major c d with
  | none => rfl
  | some p =>
    simp only [closeTelescopeFO_eq, mapClassBinderFO_eq]; rfl

private theorem classGenIhPartsFO_eq (g : ClassGen md) (t tele : Nat) (w : Expr md) (d : Nat) :
    classGenIhPartsFO g t tele w d = g.ihParts t tele w d := by
  unfold classGenIhPartsFO ClassGen.ihParts
  rw [openPisAtFvarsFO_eq']
  cases openPisAtFvars tele w d with
  | none => rfl
  | some p => simp only [Expr.getAppArgsFast_eq]; rfl

private theorem gr_find?_congr {α : Type} {P : α → Bool} (Q : α → Bool) (h : ∀ a, P a = Q a)
    (l : List α) : l.find? P = l.find? Q := by
  rw [funext h]

private theorem gr_filterMap_congr {α β : Type} {f : α → Option β} (g : α → Option β)
    (h : ∀ a, f a = g a) (l : List α) : l.filterMap f = l.filterMap g := by
  rw [funext h]

private theorem gr_mapM_congr {α β : Type} {f : α → Option β} (g : α → Option β)
    (h : ∀ a, f a = g a) (l : List α) : l.mapM f = l.mapM g := by
  rw [funext h]

private theorem gr_filterMapM_congr {α β : Type} {f : α → Option (Option β)}
    (g : α → Option (Option β)) (h : ∀ a, f a = g a) (l : List α) :
    l.filterMapM f = l.filterMapM g := by
  rw [funext h]

/-- The `recs` selector of `ClassGen.minorTy`. -/
private def gr_recsF (kinds : List ClassField) (i : Nat) : Option (Nat × Nat × Nat) :=
  match kinds.getD i .ordinary with
  | .recursive t tele => some (i, t, tele)
  | .ordinary => none

private theorem classGenMinorRecsAcc_eq (kinds : List ClassField) :
    ∀ (n : Nat) (acc : List (Nat × Nat × Nat)),
      classGenMinorRecsAcc kinds n acc = (List.range n).filterMap (gr_recsF kinds) ++ acc
  | 0, _ => rfl
  | i + 1, acc => by
    have hf : gr_recsF kinds i = (match kinds.getD i .ordinary with
        | .recursive t tele => some (i, t, tele)
        | .ordinary => none) := rfl
    unfold classGenMinorRecsAcc
    rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hf]
    cases kinds.getD i .ordinary with
    | ordinary =>
      dsimp only
      rw [classGenMinorRecsAcc_eq kinds i acc]; simp
    | recursive t tele =>
      dsimp only
      rw [classGenMinorRecsAcc_eq kinds i ((i, t, tele) :: acc)]
      simp [List.append_assoc]

private theorem gr_recs0 (kinds : List ClassField) (n : Nat) :
    (List.range n).filterMap (gr_recsF kinds) = classGenMinorRecsAcc kinds n [] := by
  rw [classGenMinorRecsAcc_eq, List.append_nil]

/-- One IH binder of `ClassGen.minorTy`. -/
private def gr_ihB (g : ClassGen md) (fvs ws : List (Expr md)) (e : Nat) (r : Nat × Nat × Nat) :
    Option (Expr md × BinderMeta) :=
  match r with
  | (i, t, tele) => do
    let (xs, idx) ← g.ihParts t tele (ws.getD i default) e
    pure (closeTelescope (xs.map g.binder) e
      (Expr.mkAppN (g.motVar t) (idx ++ [Expr.mkAppN (fvs.getD i default) xs])), g.bm)

private theorem classGenMinorIhsFO_eq (g : ClassGen md) (fvs ws : List (Expr md)) (d nF : Nat) :
    ∀ (l : Nat) (recs : List (Nat × Nat × Nat)),
      classGenMinorIhsFO g fvs ws d nF (classGenBmFO g) l recs =
        (List.range recs.length).mapM fun j => gr_ihB g fvs ws (d + nF + (l + j)) (recs.getD j default)
  | _, [] => rfl
  | l, (i, t, tele) :: rest => by
    have ih := classGenMinorIhsFO_eq g fvs ws d nF (l + 1) rest
    have hsh : ∀ j, l + 1 + j = l + (j + 1) := by intro j; omega
    simp only [hsh] at ih
    rw [List.length_cons, gr_mapM_range_succ]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    rw [classGenMinorIhsFO, ← ih, gr_ihB]
    dsimp only
    rw [classGenIhPartsFO_eq]
    cases g.ihParts t tele (ws.getD i default) (d + nF + l) with
    | none => rfl
    | some p =>
      rcases p with ⟨xs, idx⟩
      simp only [closeTelescopeFO_eq, mapGenBinderFO_eq, classGenMotVarFO_eq]
      cases classGenMinorIhsFO g fvs ws d nF (classGenBmFO g) (l + 1) rest <;> rfl

private theorem classGenMinorTyFO_eq (g : ClassGen md) (c : Nat) (x : ClassCtor md) (d : Nat) :
    classGenMinorTyFO g c x d = g.minorTy c x d := by
  unfold classGenMinorTyFO ClassGen.minorTy
  simp only [openPisAtFvarsFO_eq']
  cases openPisAtFvars x.nF x.tyD d with
  | none => rfl
  | some q =>
    rcases q with ⟨fvs, res⟩
    simp only [Option.bind_eq_bind, Option.bind_some, targetPiDomsWithFO_eq]
    cases targetPiDomsWith fvs x.tyN with
    | none => rfl
    | some ws =>
      simp only [Option.bind_some]
      rw [gr_filterMap_congr (gr_recsF x.kinds)]
      · rw [gr_recs0]
        rw [gr_mapM_congr (fun j => gr_ihB g fvs ws (d + x.nF + (0 + j))
          ((classGenMinorRecsAcc x.kinds x.nF []).getD j default))]
        · rw [← classGenMinorIhsFO_eq]
          cases classGenMinorIhsFO g fvs ws d x.nF (classGenBmFO g) 0
              (classGenMinorRecsAcc x.kinds x.nF []) with
          | none => rfl
          | some ihs =>
            simp only [Option.bind_some, Option.pure_def, closeTelescopeFO_eq, mapGenBinderFO_eq,
              classGenMotVarFO_eq, Expr.getAppArgsFast_eq]
        · intro a; rw [Nat.zero_add]; rfl
      · intro i; rfl

private theorem findClassCtorFO_eq (C : Key md) :
    ∀ xs : List (ClassCtor md), findClassCtorFO C xs = xs.find? (·.cv.name == C)
  | [] => rfl
  | x :: rest => by
    simp only [findClassCtorFO, List.find?_cons, keyEqFO_eq]
    cases (x.cv.name == C) <;> simp [findClassCtorFO_eq C rest]

/-- Number of motive slots strictly before slot `s`. -/
private def gr_motCount (g : ClassGen md) (s : Nat) : Nat :=
  ((List.range s).filter fun s' =>
    match g.slots.getD s' default with | .motive _ => true | _ => false).length

/-- The per-slot binder of `ClassGen.prefixBinders`. -/
private def gr_slotB (g : ClassGen md) (s : Nat) : Option (Expr md × BinderMeta) := do
  let d := g.nP + s
  match g.slots.getD s default with
  | .motive _ =>
    let c := gr_motCount g s
    pure ((← g.motiveTy c d), g.bm)
  | .minor c C _ =>
    let x ← (g.ctors.getD c []).find? (·.cv.name == C)
    pure ((← g.minorTy c x d), g.bm)

private theorem gr_prefixBinders_eq (g : ClassGen md) :
    g.prefixBinders =
      ((List.range g.slots.length).mapM (gr_slotB g)).bind fun slotBs =>
        some (g.params.map g.binder ++ slotBs) := rfl

private theorem classGenPrefixSlotsFO_eq (g : ClassGen md) :
    ∀ (rest : List (ClassSlot md)) (s : Nat), g.slots.drop s = rest →
      classGenPrefixSlotsFO g (classGenBmFO g) s (gr_motCount g s) rest =
        (List.range rest.length).mapM fun j => gr_slotB g (s + j)
  | [], _, _ => rfl
  | sl :: rest, s, h => by
    have h1 : g.slots.drop (s + 1) = rest := by
      have := congrArg (List.drop 1) h
      simpa [List.drop_drop, Nat.add_comm] using this
    have h2 : g.slots[s]? = some sl := by
      have := congrArg (fun l => l[0]?) h
      simpa [List.getElem?_drop] using this
    have h2' : g.slots.getD s default = sl := by
      rw [List.getD_eq_getElem?_getD, h2]; rfl
    have ih := classGenPrefixSlotsFO_eq g rest (s + 1) h1
    have hsh : ∀ j, s + 1 + j = s + (j + 1) := by intro j; omega
    simp only [hsh] at ih
    rw [List.length_cons, gr_mapM_range_succ, Nat.add_zero]
    have hcnt : gr_motCount g (s + 1) =
        gr_motCount g s + (match sl with | .motive _ => 1 | _ => 0) := by
      unfold gr_motCount
      rw [List.range_succ, List.filter_append, List.length_append]
      cases sl <;> simp [h2]
    cases sl with
    | motive k =>
      simp only [Nat.add_zero] at hcnt
      rw [hcnt] at ih
      unfold classGenPrefixSlotsFO
      dsimp only
      rw [ih, classGenMotiveTyFO_eq]
      simp only [gr_slotB, h2']
      cases g.motiveTy (gr_motCount g s) (g.nP + s) with
      | none => rfl
      | some mty =>
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        split
        · rename_i heq; rw [heq]; rfl
        · rename_i more heq; rw [heq]; rfl
    | minor c C ihs =>
      simp only [Nat.add_zero] at hcnt
      rw [hcnt] at ih
      unfold classGenPrefixSlotsFO
      dsimp only
      rw [ih, findClassCtorFO_eq]
      simp only [gr_slotB, h2']
      cases (g.ctors.getD c []).find? (·.cv.name == C) with
      | none => rfl
      | some x =>
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, classGenMinorTyFO_eq]
        cases g.minorTy c x (g.nP + s) with
        | none => rfl
        | some mty =>
          simp only [Option.bind_some]
          split
          · rename_i heq; rw [heq]; rfl
          · rename_i more heq; rw [heq]; rfl

private theorem classGenPrefixBindersFO_eq (g : ClassGen md) :
    classGenPrefixBindersFO g = g.prefixBinders := by
  rw [gr_prefixBinders_eq]
  unfold classGenPrefixBindersFO
  have h := classGenPrefixSlotsFO_eq g g.slots 0 List.drop_zero
  have h0 : gr_motCount g 0 = 0 := rfl
  rw [h0] at h
  simp only [Nat.zero_add] at h
  have hf : (fun j => gr_slotB g j) = gr_slotB g := rfl
  rw [hf] at h
  dsimp only
  rw [h, mapGenBinderFO_eq]
  cases (List.range g.slots.length).mapM (gr_slotB g) <;> rfl

private theorem classGenRecTyFO_eq (g : ClassGen md) (c : Nat) :
    classGenRecTyFO g c = classGenRecTy g c := by
  unfold classGenRecTyFO classGenRecTy
  dsimp only
  rw [classGenMajorFO_eq]
  cases g.major c g.pre.length with
  | none => rfl
  | some p =>
    simp only [closeTelescopeFO_eq, mapGenBinderFO_eq, classGenMotVarFO_eq]; rfl

private theorem findMinorSlotIdxFO_eq (c : Nat) (C : Key md) :
    ∀ (s : Nat) (slots : List (ClassSlot md)),
      findMinorSlotIdxFO c C s slots =
        (((List.range slots.length).map (s + ·)).zip slots |>.find? fun (_, sl) =>
          match sl with | .minor c' C' _ => c' == c && C' == C | _ => false).map (·.1)
  | _, [] => rfl
  | s, sl :: rest => by
    have hrange : ∀ (n : Nat) (f : Nat → Nat),
        (List.range (n + 1)).map f = f 0 :: (List.range n).map (fun j => f (j + 1)) := by
      intro n f; induction n with
      | zero => rfl
      | succ n ihn =>
        rw [List.range_succ, List.map_append, ihn, List.range_succ, List.map_append]; simp
    rw [List.length_cons, hrange, List.zip_cons_cons, List.find?_cons]
    have hsh : (List.range rest.length).map (fun j => s + (j + 1)) =
        (List.range rest.length).map (fun j => s + 1 + j) := by
      apply List.map_congr_left; intro j _; omega
    rw [hsh]
    cases sl with
    | motive _ =>
      simp only [findMinorSlotIdxFO, findMinorSlotIdxFO_eq c C (s + 1) rest]
    | minor c' C' ihs =>
      simp only [findMinorSlotIdxFO, natBeq_eq_beq, keyEqFO_eq, Nat.add_zero]
      cases (c' == c && C' == C) with
      | true => rfl
      | false => exact findMinorSlotIdxFO_eq c C (s + 1) rest

private theorem mkClassPvarsAcc_eq (g : ClassGen md) :
    ∀ (n : Nat) (acc : List (Expr md)),
      mkClassPvarsAcc g n acc =
        ((List.range n).map fun i =>
          if i < g.nP then g.params.getD i default else g.slotVar (i - g.nP)) ++ acc
  | 0, _ => rfl
  | i + 1, acc => by
    simp only [mkClassPvarsAcc, mkClassPvarsAcc_eq g i, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append,
      natBlt_eq_decide, classGenSlotVarFO, ClassGen.slotVar]
    by_cases h : i < g.nP <;> simp [h]

private theorem classRecOfGoFO_eq (recCls : List Nat) (cvGs : List (ConstantVal md)) (t : Nat) :
    ∀ (rem r : Nat),
      classRecOfGoFO recCls cvGs t rem r =
        (((List.range rem).map (r + ·)).find? fun idx => recCls.getD idx 0 == t).map
          fun idx => (cvGs.getD idx default).name
  | 0, _ => rfl
  | rem + 1, r => by
    have hrange : ∀ (n : Nat) (f : Nat → Nat),
        (List.range (n + 1)).map f = f 0 :: (List.range n).map (fun j => f (j + 1)) := by
      intro n f; induction n with
      | zero => rfl
      | succ n ihn =>
        rw [List.range_succ, List.map_append, ihn, List.range_succ, List.map_append]; simp
    rw [hrange, List.find?_cons]
    have hsh : (List.range rem).map (fun j => r + (j + 1)) =
        (List.range rem).map (fun j => r + 1 + j) := by
      apply List.map_congr_left; intro j _; omega
    rw [hsh]
    simp only [classRecOfGoFO, natBeq_eq_beq, Nat.add_zero]
    cases (recCls.getD r 0 == t) with
    | true => rfl
    | false => exact classRecOfGoFO_eq recCls cvGs t rem (r + 1)

private theorem classRecOfFO_eq (recCls : List Nat) (cvGs : List (ConstantVal md)) (t : Nat) :
    classRecOfFO recCls cvGs t = classRecOf recCls cvGs t := by
  unfold classRecOfFO classRecOf
  rw [classRecOfGoFO_eq]
  simp

private theorem gr_filterMapM_map {α : Type} (f : Nat → Option (Option α)) (h : Nat → Nat) :
    ∀ l : List Nat, (l.map h).filterMapM f = l.filterMapM (fun j => f (h j))
  | [] => rfl
  | y :: ys => by
    simp only [List.map_cons, List.filterMapM_cons, gr_filterMapM_map f h ys]

private theorem gr_filterMapM_range_succ {α : Type} (f : Nat → Option (Option α)) (n : Nat) :
    (List.range (n + 1)).filterMapM f =
      (f 0).bind fun o => match o with
        | none => (List.range n).filterMapM (fun j => f (j + 1))
        | some b => ((List.range n).filterMapM (fun j => f (j + 1))).bind fun bs => some (b :: bs) := by
  rw [List.range_succ_eq_map, List.filterMapM_cons, gr_filterMapM_map]
  rfl

/-- The minor-slot predicate of `classGenRule`. -/
private def gr_slotP (c : Nat) (C : Key md) (q : Nat × ClassSlot md) : Bool :=
  match q.2 with
  | .minor c' C' _ => c' == c && C' == C
  | _ => false

private theorem gr_findMinorSlot0 (c : Nat) (C : Key md) (slots : List (ClassSlot md)) :
    findMinorSlotIdxFO c C 0 slots =
      (((List.range slots.length).zip slots).find? (gr_slotP c C)).map (·.1) := by
  rw [findMinorSlotIdxFO_eq]
  have hm : (List.range slots.length).map (0 + ·) = List.range slots.length := by simp
  rw [hm, gr_find?_congr (gr_slotP c C)]
  intro q
  rcases q with ⟨_, sl⟩
  rfl

/-- One IH of `classGenRule`. -/
private def gr_ruleB (g : ClassGen md) (recOf : Nat → Option (Key md)) (rlvls : List Level)
    (rP nF : Nat) (fvs ws pvars : List (Expr md)) (kinds : List ClassField) (i : Nat) :
    Option (Option (Expr md)) :=
  match kinds.getD i .ordinary with
  | .ordinary => some none
  | .recursive t tele => do
    let f := fvs.getD i default
    let (xs, idx) ← g.ihParts t tele (ws.getD i default) (rP + nF)
    let r ← recOf t
    pure (some (closeLams (xs.map g.binder) (rP + nF)
      (Expr.mkAppN (.const r rlvls) (pvars ++ idx ++ [Expr.mkAppN f xs]))))

private theorem classGenRuleIhsFO_eq (g : ClassGen md) (recCls : List Nat)
    (cvGs : List (ConstantVal md)) (rlvls : List Level) (rP nF : Nat)
    (fvs ws pvars : List (Expr md)) (kinds : List ClassField) :
    ∀ (rem i : Nat),
      classGenRuleIhsFO g recCls cvGs rlvls rP nF (classGenBmFO g) fvs ws pvars kinds rem i =
        (List.range rem).filterMapM fun j =>
          gr_ruleB g (classRecOf recCls cvGs) rlvls rP nF fvs ws pvars kinds (i + j)
  | 0, _ => rfl
  | rem + 1, i => by
    have ih := classGenRuleIhsFO_eq g recCls cvGs rlvls rP nF fvs ws pvars kinds rem (i + 1)
    have hsh : ∀ j, i + 1 + j = i + (j + 1) := by intro j; omega
    simp only [hsh] at ih
    rw [classGenRuleIhsFO, gr_filterMapM_range_succ]
    simp only [Nat.add_zero]
    rw [← ih, gr_ruleB]
    cases kinds.getD i .ordinary with
    | ordinary => rfl
    | recursive t tele =>
      dsimp only
      rw [classGenIhPartsFO_eq, classRecOfFO_eq]
      cases g.ihParts t tele (ws.getD i default) (rP + nF) with
      | none => rfl
      | some p =>
        rcases p with ⟨xs, idx⟩
        cases classRecOf recCls cvGs t with
        | none => rfl
        | some r =>
          simp only [closeLamsFO_eq, mapGenBinderFO_eq]
          cases classGenRuleIhsFO g recCls cvGs rlvls rP nF (classGenBmFO g) fvs ws pvars kinds rem
              (i + 1) <;> rfl

private theorem classGenRuleFO_eq (g : ClassGen md) (recCls : List Nat)
    (cvGs : List (ConstantVal md)) (rlvls : List Level) (c : Nat) (x : ClassCtor md) :
    classGenRuleFO g recCls cvGs rlvls c x =
      classGenRule g (classRecOf recCls cvGs) rlvls c x := by
  unfold classGenRuleFO classGenRule
  dsimp only
  rw [gr_find?_congr (gr_slotP c x.cv.name), gr_findMinorSlot0]
  · cases ((List.range g.slots.length).zip g.slots).find? (gr_slotP c x.cv.name) with
    | none => rfl
    | some p =>
      rcases p with ⟨s, sl⟩
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, openPisAtFvarsFO_eq']
      cases openPisAtFvars x.nF x.tyD g.pre.length with
      | none => rfl
      | some q =>
        rcases q with ⟨fvs, res⟩
        simp only [Option.bind_some, targetPiDomsWithFO_eq]
        cases targetPiDomsWith fvs x.tyN with
        | none => rfl
        | some ws =>
          simp only [Option.bind_some, mkClassPvarsAcc_eq, List.append_nil]
          rw [gr_filterMapM_congr (fun j => gr_ruleB g (classRecOf recCls cvGs) rlvls g.pre.length
            x.nF fvs ws ((List.range g.pre.length).map fun i =>
              if i < g.nP then g.params.getD i default else g.slotVar (i - g.nP)) x.kinds (0 + j))]
          · rw [← classGenRuleIhsFO_eq]
            cases classGenRuleIhsFO g recCls cvGs rlvls g.pre.length x.nF (classGenBmFO g) fvs ws
                ((List.range g.pre.length).map fun i =>
                  if i < g.nP then g.params.getD i default else g.slotVar (i - g.nP))
                x.kinds x.nF 0 with
            | none => rfl
            | some ihs =>
              simp only [Option.bind_some, Option.pure_def, closeLamsFO_eq, mapGenBinderFO_eq,
                classGenSlotVarFO, ClassGen.slotVar]
          · intro a; rw [Nat.zero_add]; rfl
  · intro q; rfl

/-- The hit selector of `classMinorSlot` (shifted by `s`). -/
private def gr_hitsF (c : Nat) (C : Key md) (slots : List (ClassSlot md)) (s j : Nat) :
    Option (Nat × List (Nat × Nat)) :=
  match (slots[j]? : Option (ClassSlot md)) with
  | some (.minor c' C' ihs) => if c' == c && C' == C then some (s + j, ihs) else none
  | _ => none

private theorem classMinorSlotHitsFO_eq (c : Nat) (C : Key md) :
    ∀ (s : Nat) (slots : List (ClassSlot md)),
      classMinorSlotHitsFO c C s slots = (List.range slots.length).filterMap (gr_hitsF c C slots s)
  | _, [] => rfl
  | s, sl :: rest => by
    rw [List.length_cons, filterMap_range_succ_shift]
    have hsh : (fun i => gr_hitsF c C (sl :: rest) s (i + 1)) = gr_hitsF c C rest (s + 1) := by
      funext i
      unfold gr_hitsF
      rw [List.getElem?_cons_succ, show s + (i + 1) = s + 1 + i by omega]
    rw [hsh, ← classMinorSlotHitsFO_eq c C (s + 1) rest]
    cases sl with
    | motive _ => rfl
    | minor c' C' ihs =>
      simp only [gr_hitsF, classMinorSlotHitsFO, List.getElem?_cons_zero, natBeq_eq_beq,
        keyEqFO_eq, Nat.add_zero]
      cases (c' == c && C' == C) <;> rfl

private theorem classMinorSlotFO_eq (rd : ClassRead md) (c : Nat) (C : Key md) :
    classMinorSlotFO rd c C = (classMinorSlot rd c C : SilentM md (Nat × List (Nat × Nat))) := by
  unfold classMinorSlotFO classMinorSlot
  dsimp only
  rw [gr_filterMap_congr (gr_hitsF c C rd.slots 0), ← classMinorSlotHitsFO_eq]
  · cases classMinorSlotHitsFO c C 0 rd.slots with
    | nil => rfl
    | cons x rest => cases rest <;> rfl
  · intro j
    unfold gr_hitsF
    rw [Nat.zero_add]
    rfl

private theorem filterIhsByFieldFO_eq (i : Nat) :
    ∀ ihs : List (Nat × Nat), filterIhsByFieldFO i ihs = ihs.filter (·.1 == i)
  | [] => rfl
  | q :: rest => by
    simp only [filterIhsByFieldFO, List.filter_cons, natBeq_eq_beq]
    cases (q.1 == i) <;> simp [filterIhsByFieldFO_eq i rest]

private theorem isSingleIhHitFO_eq (hits : List (Nat × Nat)) (i t : Nat) :
    isSingleIhHitFO hits i t = (hits == [(i, t)]) := by
  cases hits with
  | nil => rfl
  | cons q rest =>
    cases rest with
    | cons _ _ => simp [isSingleIhHitFO]
    | nil =>
      rcases q with ⟨a, b⟩
      simp only [isSingleIhHitFO, natBeq_eq_beq]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq, Prod.mk.injEq, and_true]

private theorem classFieldsOfFO_eq (p : BlockShape md) (params : List (Expr md))
    (auxList : List (AuxClassEntry md)) (C : Key md) (ihs : List (Nat × Nat)) :
    ∀ (i : Nat) (fvs : List (Expr md)),
      classFieldsOfFO (blockMemberNamesFO p.members) (levelParamsToLevels (blockLpsFO p))
          p.nP params auxList ihs i fvs =
        (classFieldsOf p params auxList C ihs i fvs : SilentM md (List ClassField))
  | _, [] => rfl
  | i, fv :: fvs => by
    unfold classFieldsOfFO classFieldsOf BlockShape.memberNames
    simp only [fvarTypeDFO_eq, piBindersFO_eq, filterIhsByFieldFO_eq, blockMemberNamesFO_eq,
      nestOccFO_eq_memo, ↓unwrapOr_bind_silent, ↓silentM_throw_bind, ↓silentM_pure_bind,
      silentM_throw_eq, silentM_pure_eq, silentM_bind_eq]
    cases fv.fvarTypeD.nestOccMemo (p.members.map (·.cvT.name)) 0 0 with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      cases (ihs.filter (·.1 == i)).isEmpty with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [← blockMemberNamesFO_eq, classFieldsOfFO_eq p params auxList C ihs (i + 1) fvs]
        cases (classFieldsOf p params auxList C ihs (i + 1) fvs : SilentM md (List ClassField)) with
        | error u => cases u; rfl
        | ok _ => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases fv.fvarTypeD.piBinders.2.getAppFn with
      | const I us =>
        simp only [blockLpsFO_eq, levelParamsToLevels_eq', Expr.getAppArgsFast_eq,
          auxTargetClassIdx?FO_eq]
        cases auxTargetClassIdx? (p.members.map (·.cvT.name)) (p.lps.map .param) p.nP params
            auxList I us fv.fvarTypeD.piBinders.2.getAppArgs with
        | none => rfl
        | some t =>
          dsimp only
          rw [isSingleIhHitFO_eq]
          cases (ihs.filter (·.1 == i) == [(i, t)]) with
          | false => rfl
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [← blockMemberNamesFO_eq, ← levelParamsToLevels_eq', ← blockLpsFO_eq,
              classFieldsOfFO_eq p params auxList C ihs (i + 1) fvs]
            cases (classFieldsOf p params auxList C ihs (i + 1) fvs : SilentM md (List ClassField)) with
            | error u => cases u; rfl
            | ok _ => rfl
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
      | letE _ _ _ _ | lit _ | proj _ _ _ => rfl

private theorem classLeafAtFO_eq (M : TargetMajor md) (leaf : Expr md) :
    classLeafAtFO M leaf = classLeafAt M leaf := by
  unfold classLeafAtFO classLeafAt
  cases leaf.getAppFn <;> simp [keyEqFO_eq]

private theorem classFieldAgreeEntriesFast_eq (env : Env md) (p : BlockShape md)
    (formerTys : List (Expr md)) (Mc : TargetMajor md) (fvs : List (Expr md))
    (tele : List (Expr md × BinderMeta)) (majDom : Expr md) (i : Nat)
    (f : NestCtorNf md → PUnit → SilentM md (ForInStep PUnit))
    (hf : ∀ e u, f e u =
      match targetPiDomsWith fvs e.ty with
      | none => .error ()
      | some ws =>
        match targetK53 (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys Mc
            tele majDom (ws.getD i default) with
        | .error _ => .error ()
        | .ok b => if b then .ok (.yield PUnit.unit) else .error ()) :
    ∀ E : List (NestCtorNf md),
      classFieldAgreeEntriesFast (mkTrieOfEnv env) (blockMemberNamesFO p.members)
          (levelParamsToLevels (blockLpsFO p)) p.members.length formerTys Mc fvs tele majDom i
          natOps E =
        (forIn E PUnit.unit f : SilentM md PUnit)
  | [] => rfl
  | e :: es => by
    rw [List.forIn_cons, hf]
    unfold classFieldAgreeEntriesFast
    rw [targetPiDomsWithFO_eq]
    cases targetPiDomsWith fvs e.ty with
    | none => rfl
    | some ws =>
      dsimp only
      rw [targetK53Fast_eq natOps]
      cases targetK53 (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys Mc tele majDom
          (ws.getD i default) with
      | error u => cases u; rfl
      | ok b =>
        cases b with
        | false => rfl
        | true => exact classFieldAgreeEntriesFast_eq env p formerTys Mc fvs tele majDom i f hf es

private theorem classFieldsAgreeFast_eq (env : Env md) (p : BlockShape md)
    (formerTys : List (Expr md)) (Ms : List (TargetMajor md)) (fvs : List (Expr md))
    (C : Key md) (E : List (NestCtorNf md)) :
    ∀ (i : Nat) (ks : List ClassField),
      classFieldsAgreeFast (mkTrieOfEnv env) (blockMemberNamesFO p.members)
          (levelParamsToLevels (blockLpsFO p)) p.members.length formerTys Ms fvs E natOps i ks =
        classFieldsAgree (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys Ms fvs C E i ks
  | _, [] => rfl
  | i, .ordinary :: ks => classFieldsAgreeFast_eq env p formerTys Ms fvs C E (i + 1) ks
  | i, .recursive t tele :: ks => by
    unfold classFieldsAgreeFast classFieldsAgree
    simp only [fvarTypeDFO_eq, piBindersFO_eq, classLeafAtFO_eq, ↓silentM_throw_bind,
      ↓silentM_pure_bind, silentM_throw_eq, silentM_pure_eq, silentM_bind_eq]
    cases classLeafAt (Ms.getD t default) (fvs.getD i default).fvarTypeD.piBinders.2 with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [← classFieldAgreeEntriesFast_eq natOps env p formerTys (Ms.getD t default) fvs
        (fvs.getD i default).fvarTypeD.piBinders.1 (fvs.getD i default).fvarTypeD.piBinders.2 i]
      · cases classFieldAgreeEntriesFast (mkTrieOfEnv env) (blockMemberNamesFO p.members)
            (levelParamsToLevels (blockLpsFO p)) p.members.length formerTys (Ms.getD t default) fvs
            (fvs.getD i default).fvarTypeD.piBinders.1 (fvs.getD i default).fvarTypeD.piBinders.2 i
            natOps E with
        | error u => cases u; rfl
        | ok _ => exact classFieldsAgreeFast_eq env p formerTys Ms fvs C E (i + 1) ks
      · intro e u
        cases targetPiDomsWith fvs e.ty with
        | none => rfl
        | some ws =>
          simp only [silentM_unwrapOr_eq]
          cases targetK53 (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys
              (Ms.getD t default) (fvs.getD i default).fvarTypeD.piBinders.1
              (fvs.getD i default).fvarTypeD.piBinders.2 (ws.getD i default) with
          | error u => cases u; rfl
          | ok b => rfl

private theorem filterNfsByCtorFO_eq (C : Key md) :
    ∀ nfs : List (NestCtorNf md), filterNfsByCtorFO C nfs = nfs.filter (·.ctor == C)
  | [] => rfl
  | e :: rest => by
    simp only [filterNfsByCtorFO, List.filter_cons, keyEqFO_eq]
    cases (e.ctor == C) <;> simp [filterNfsByCtorFO_eq C rest]

private def gr_isRec : ClassField → Bool
  | .recursive .. => true
  | .ordinary => false

private theorem gr_countRec (ks : List ClassField) (P : ClassField → Bool)
    (hP : ∀ k, P k = gr_isRec k) : countRecFieldsFO ks = (ks.filter P).length := by
  rw [funext hP]
  induction ks with
  | nil => rfl
  | cons k ks ih => cases k <;> simp [countRecFieldsFO, gr_isRec, ih, List.filter_cons]

private theorem classCtorOfFast_eq (env : Env md) (p : BlockShape md) (params : List (Expr md))
    (auxList : List (AuxClassEntry md)) (formerTys : List (Expr md)) (rd : ClassRead md)
    (Ms : List (TargetMajor md)) (c : Nat) (cA : ConstantVal md × Nat) :
    classCtorOfFast (mkTrieOfEnv env) p (blockMemberNamesFO p.members)
        (levelParamsToLevels (blockLpsFO p)) params auxList formerTys rd Ms c cA natOps =
      classCtorOf (fastOpsSilentNat natOps fastCheckFuel false) env p params auxList
        formerTys rd Ms c cA := by
  unfold classCtorOfFast classCtorOf BlockShape.k
  rw [classMinorSlotFO_eq, silentM_bind_eq]
  cases (classMinorSlot rd c cA.1.name : SilentM md (Nat × List (Nat × Nat))) with
  | error u => cases u; rfl
  | ok p0 =>
    dsimp only
    rw [filterNfsByCtorFO_eq, unwrapOr_bind_silent]
    cases ((Ms.getD c default).nfs.filter (·.ctor == cA.1.name)) with
    | nil => rfl
    | cons e0 restE =>
      simp only [List.head?_cons, openPisAtFvarsFO_eq', unwrapOr_bind_silent]
      cases openPisAtFvars cA.2 e0.ty (p.nP + p.members.length) with
      | none => rfl
      | some q =>
        dsimp only
        rw [classFieldsOfFO_eq p params auxList cA.1.name p0.2, silentM_bind_eq]
        cases (classFieldsOf p params auxList cA.1.name p0.2 0 q.1 :
            SilentM md (List ClassField)) with
        | error u => cases u; rfl
        | ok kinds =>
          dsimp only
          rw [natBeq_eq_beq, ← gr_countRec kinds]
          · cases (p0.2.length == countRecFieldsFO kinds) with
            | false => rfl
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, silentM_pure_bind]
              rw [classFieldsAgreeFast_eq natOps env p formerTys Ms q.1 cA.1.name (e0 :: restE)]
              cases classFieldsAgree (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys
                  Ms q.1 cA.1.name (e0 :: restE) 0 kinds with
              | error u => cases u; rfl
              | ok _ =>
                dsimp only
                rw [targetCtorAtFO_eq, instPisWithFO_eq]
                cases instPisWith (Ms.getD c default).ds (targetCtorAt (Ms.getD c default) cA.1) <;>
                  rfl
          · intro k; cases k <;> rfl

private theorem classCtorsOfFast_eq (env : Env md) (p : BlockShape md) (params : List (Expr md))
    (auxList : List (AuxClassEntry md)) (formerTys : List (Expr md)) (rd : ClassRead md)
    (Ms : List (TargetMajor md)) (c : Nat) :
    ∀ cs : List (ConstantVal md × Nat),
      classCtorsOfFast (mkTrieOfEnv env) p (blockMemberNamesFO p.members)
          (levelParamsToLevels (blockLpsFO p)) params auxList formerTys rd Ms c natOps cs =
        classCtorsOf (fastOpsSilentNat natOps fastCheckFuel false) env p params auxList
          formerTys rd Ms c cs
  | [] => rfl
  | cA :: cs => by
    unfold classCtorsOfFast classCtorsOf
    rw [classCtorOfFast_eq natOps, silentM_bind_eq]
    cases classCtorOf (fastOpsSilentNat natOps fastCheckFuel false) env p params auxList
        formerTys rd Ms c cA with
    | error u => cases u; rfl
    | ok _ =>
      dsimp only
      rw [classCtorsOfFast_eq env p params auxList formerTys rd Ms c cs, silentM_bind_eq]
      cases classCtorsOf (fastOpsSilentNat natOps fastCheckFuel false) env p params auxList
          formerTys rd Ms c cs with
      | error u => cases u; rfl
      | ok _ => rfl

private theorem classesCtorsFast_eq (env : Env md) (p : BlockShape md) (params : List (Expr md))
    (auxList : List (AuxClassEntry md)) (formerTys : List (Expr md)) (rd : ClassRead md)
    (Ms : List (TargetMajor md)) :
    ∀ (c : Nat) (rem : List (TargetMajor md)),
      classesCtorsFast (mkTrieOfEnv env) p (blockMemberNamesFO p.members)
          (levelParamsToLevels (blockLpsFO p)) params auxList formerTys rd Ms natOps c rem =
        classesCtors (fastOpsSilentNat natOps fastCheckFuel false) env p params auxList
          formerTys rd Ms c rem
  | _, [] => rfl
  | c, M :: rest => by
    unfold classesCtorsFast classesCtors
    rw [classCtorsOfFast_eq natOps, silentM_bind_eq]
    cases classCtorsOf (fastOpsSilentNat natOps fastCheckFuel false) env p params auxList
        formerTys rd Ms c M.ctors with
    | error u => cases u; rfl
    | ok _ =>
      dsimp only
      rw [classesCtorsFast_eq env p params auxList formerTys rd Ms (c + 1) rest, silentM_bind_eq]
      cases classesCtors (fastOpsSilentNat natOps fastCheckFuel false) env p params auxList
          formerTys rd Ms (c + 1) rest with
      | error u => cases u; rfl
      | ok _ => rfl

private theorem classMajorsFast_eq (env : Env md) (p : BlockShape md)
    (ctorsAs : List (List (ConstantVal md × Nat))) (pfvs : List (Expr md)) :
    ∀ keys : List (ClassKey md),
      classMajorsFast (mkTrieOfEnv env) p ctorsAs pfvs natOps keys =
        classMajors (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env) p ctorsAs pfvs keys
  | [] => rfl
  | key :: keys => by
    have hag := mkTrieOfEnv_agree env
    unfold classMajorsFast classMajors
    rw [targetMajorOfIdx_eq hag, silentM_bind_eq]
    cases (targetMajorOf (mkFEnv env) p ctorsAs pfvs pfvs
        (Expr.mkAppN (.const key.ind key.lvls) key.ds) : SilentM md (TargetMajor md)) with
    | error u => cases u; rfl
    | ok M =>
      dsimp only
      rw [mkFEnv_env, targetMajorPinsFast_eq natOps, silentM_bind_eq]
      cases targetMajorPins (fastOpsSilentNat natOps fastCheckFuel false) env p.nP M with
      | error u => cases u; rfl
      | ok _ =>
        dsimp only
        rw [classMajorsFast_eq env p ctorsAs pfvs keys, silentM_bind_eq]
        cases classMajors (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env) p
            ctorsAs pfvs keys with
        | error u => cases u; rfl
        | ok _ => rfl

private theorem classesNfsFast_eq (env : Env md) (p : BlockShape md)
    (formerTys : List (Expr md)) (tbl : List (NestCtorNf md)) :
    ∀ Ms : List (TargetMajor md),
      classesNfsFast (mkTrieOfEnv env) (blockMemberNamesFO p.members)
          (levelParamsToLevels (blockLpsFO p)) p.members.length formerTys tbl natOps Ms =
        classesNfs (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys tbl Ms
  | [] => rfl
  | M :: Ms => by
    unfold classesNfsFast classesNfs
    rw [targetMajorNfsFast_eq natOps, silentM_bind_eq]
    cases targetMajorNfs (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys
        M.pfvs M.lvls M.ds M.ctors tbl with
    | error u => cases u; rfl
    | ok _ =>
      dsimp only
      rw [classesNfsFast_eq env p formerTys tbl Ms, silentM_bind_eq]
      cases classesNfs (fastOpsSilentNat natOps fastCheckFuel false) env p formerTys tbl Ms with
      | error u => cases u; rfl
      | ok _ => rfl

private theorem classFormerTyIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (cvTas : List (ConstantVal md)) (M : TargetMajor md) :
    classFormerTyIdx trie cvTas M =
      (classFormerTy (mkFEnv env) cvTas M : SilentM md (Expr md)) := by
  unfold classFormerTyIdx classFormerTy
  cases M.member with
  | some _ => rfl
  | none =>
    rw [hag M.ind, mkFEnv_find?]
    cases env.find? M.ind with
    | none => rfl
    | some ci => cases ci <;> simp [exprInstLevelParamsFO_eq]

private theorem classFormerTysIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (cvTas : List (ConstantVal md)) :
    ∀ Ms : List (TargetMajor md),
      classFormerTysIdx trie cvTas Ms =
        (Ms.mapM (classFormerTy (mkFEnv env) cvTas) : SilentM md (List (Expr md)))
  | [] => rfl
  | M :: rest => by
    simp only [classFormerTysIdx, List.mapM_cons, classFormerTyIdx_eq hag, silentM_bind_eq,
      silentM_pure_eq]
    cases (classFormerTy (mkFEnv env) cvTas M : SilentM md (Expr md)) with
    | error u => cases u; rfl
    | ok _ =>
      dsimp only
      rw [classFormerTysIdx_eq hag cvTas rest]
      cases (rest.mapM (classFormerTy (mkFEnv env) cvTas) : SilentM md (List (Expr md))) with
      | error u => cases u; rfl
      | ok _ => rfl

private theorem classRecTyOkFast_eq (env : Env md) (g : ClassGen md) (k : Nat)
    (rc : RecShape md) (cvRi : ConstantVal md) (c : Nat) :
    classRecTyOkFast (mkTrieOfEnv env) g k rc cvRi c natOps =
      classRecTyOk (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env) g k rc cvRi c := by
  unfold classRecTyOkFast classRecTyOk
  dsimp only
  rw [natBeq_eq_beq, natBeq_eq_beq, natBeq_eq_beq, classGenRecTyFO_eq]
  cases (g.cls.getD c default).member with
  | none =>
    dsimp only
    rw [Option.getD_none]
    cases (rc.tgt == k) with
    | false => rfl
    | true =>
      cases (rc.rP == g.nP + g.slots.length && rc.mI == rc.rP + (g.cls.getD c default).nIdx) with
      | false => rfl
      | true =>
        cases classGenRecTy g c with
        | none => rfl
        | some gty =>
          rw [unwrapOr_bind_silent]
          dsimp only
          rw [checkConstantValFast_eq_F natOps]
          cases checkConstantValF (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env)
              { rc.cvR with type := gty } with
          | error u => cases u; rfl
          | ok cvG =>
            simp only [silentM_bind_ok, exprEqFO_eq, exprEqPWFO_eq, mkFEnv_env, fo_isDefEq natOps]
            cases (cvG.type == gty || exprEqPW gty cvG.type) with
            | false => rfl
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, silentM_pure_bind]
              cases isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) 0
                  cvRi.type cvG.type with
              | error u => cases u; rfl
              | ok ok => cases ok <;> rfl
  | some m =>
    dsimp only
    rw [Option.getD_some]
    cases (rc.tgt == m) with
    | false => rfl
    | true =>
      cases (rc.rP == g.nP + g.slots.length && rc.mI == rc.rP + (g.cls.getD c default).nIdx) with
      | false => rfl
      | true =>
        cases classGenRecTy g c with
        | none => rfl
        | some gty =>
          rw [unwrapOr_bind_silent]
          dsimp only
          rw [checkConstantValFast_eq_F natOps]
          cases checkConstantValF (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env)
              { rc.cvR with type := gty } with
          | error u => cases u; rfl
          | ok cvG =>
            simp only [silentM_bind_ok, exprEqFO_eq, exprEqPWFO_eq, mkFEnv_env, fo_isDefEq natOps]
            cases (cvG.type == gty || exprEqPW gty cvG.type) with
            | false => rfl
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, silentM_pure_bind]
              cases isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) 0
                  cvRi.type cvG.type with
              | error u => cases u; rfl
              | ok ok => cases ok <;> rfl

private theorem classRecTysOkFast_eq (env : Env md) (g : ClassGen md) (k : Nat) :
    ∀ (rcs : List (RecShape md)) (cvs : List (ConstantVal md)) (cs : List Nat),
      classRecTysOkFast (mkTrieOfEnv env) g k natOps rcs cvs cs =
        classRecTysOk (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env) g k rcs cvs cs
  | [], [], [] => rfl
  | [], [], _ :: _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | rc :: rcs, cvRi :: cvs, c :: cs => by
    unfold classRecTysOkFast classRecTysOk
    dsimp only
    rw [classRecTyOkFast_eq natOps, silentM_bind_eq]
    cases classRecTyOk (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env) g k rc cvRi c with
    | error u => cases u; rfl
    | ok _ =>
      dsimp only
      rw [classRecTysOkFast_eq env g k rcs cvs cs, silentM_bind_eq]
      cases classRecTysOk (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env) g k rcs cvs cs with
      | error u => cases u; rfl
      | ok _ => rfl

private theorem allBindersResolveIdx_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) :
    ∀ bs : List (Expr md × BinderMeta),
      allBindersResolveIdx trie bs = bs.all fun b => b.1.constsResolveF (mkFEnv env)
  | [] => rfl
  | _ :: rest => by
    simp only [allBindersResolveIdx, List.all_cons, constsResolveIdx_eq hag, constsResolveF_eq,
      allBindersResolveIdx_eq hag rest]

private theorem allBindersPwEqFO_eq (pw : PropWhen) :
    ∀ bs : List (Expr md × BinderMeta),
      allBindersPwEqFO pw bs = bs.all fun b => b.2.pw == pw
  | [] => rfl
  | _ :: rest => by
    simp only [allBindersPwEqFO, List.all_cons, pwEqFO_eq, allBindersPwEqFO_eq pw rest]

private theorem classRuleOkFast_eq (envT envR : Env md) (cvR : ConstantVal md) (pw : PropWhen)
    (n : Nat) (gen : Expr md) :
    classRuleOkFast (mkTrieOfEnv envT) (mkTrieOfEnv envR) cvR pw n gen natOps =
      classRuleOk (fastOpsSilentNat natOps fastCheckFuel false) .plain (mkFEnv envT) (mkFEnv envR)
        cvR pw n gen := by
  have hagT := mkTrieOfEnv_agree envT
  have hagR := mkTrieOfEnv_agree envR
  unfold classRuleOkFast classRuleOk StructWalkers.plain
  dsimp only
  simp only [looseBVarsBoundedFO_eq, hasFvarFO_eq, mkFEnv_env, fo_annotate natOps,
    fo_inferType natOps, exprAllLevelParamsDefinedFO_eq, constsResolveIdx_eq hagR,
    constsResolveF_eq, stripLamsFO_eq, allBindersResolveIdx_eq hagT, allBindersPwEqFO_eq,
    ↓unwrapOr_bind_silent, ↓silentM_throw_bind, ↓silentM_pure_bind,
    silentM_throw_eq, silentM_pure_eq, silentM_bind_eq]
  cases (gen.looseBVarsBounded 0 && !gen.hasFvar) with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases annotateFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv envR)) false 0 gen with
    | error u => cases u; rfl
    | ok genA =>
      dsimp only
      cases genA.allLevelParamsDefined cvR.levelParams with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases genA.constsResolve envR with
        | false => rfl
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv envR)) 0 genA with
          | error u => cases u; rfl
          | ok _ =>
            dsimp only
            cases genA.stripLams n with
            | none => rfl
            | some q =>
              rcases q with ⟨rbs, body⟩
              dsimp only
              cases rbs.all (fun b => b.1.constsResolve envT) with
              | false => rfl
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases rbs.all (fun b => b.2.pw == pw) with
                | false => rfl
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, exprEqFO_eq, exprEqPWFO_eq]
                  cases (genA == gen || exprEqPW gen genA) <;> rfl

private theorem classRulesOkFast_eq (envT envR : Env md) (g : ClassGen md) (recCls : List Nat)
    (cvGs : List (ConstantVal md)) (cvR : ConstantVal md) (pw : PropWhen) (c : Nat) :
    ∀ xs : List (ClassCtor md),
      classRulesOkFast (mkTrieOfEnv envT) (mkTrieOfEnv envR) g recCls cvGs cvR pw c natOps xs =
        classRulesOk (fastOpsSilentNat natOps fastCheckFuel false) .plain (mkFEnv envT) (mkFEnv envR)
          g (classRecOf recCls cvGs) cvR pw c xs
  | [] => rfl
  | x :: xs => by
    unfold classRulesOkFast classRulesOk
    simp only [levelParamsToLevels_eq', classGenRuleFO_eq, unwrapOr_bind_silent]
    cases classGenRule g (classRecOf recCls cvGs) (cvR.levelParams.map .param) c x with
    | none => rfl
    | some gen =>
      dsimp only
      rw [classRuleOkFast_eq natOps, silentM_bind_eq]
      cases classRuleOk (fastOpsSilentNat natOps fastCheckFuel false) .plain (mkFEnv envT)
          (mkFEnv envR) cvR pw (g.nP + g.slots.length + x.nF) gen with
      | error u => cases u; rfl
      | ok _ =>
        dsimp only
        rw [classRulesOkFast_eq envT envR g recCls cvGs cvR pw c xs, silentM_bind_eq]
        cases classRulesOk (fastOpsSilentNat natOps fastCheckFuel false) .plain (mkFEnv envT)
            (mkFEnv envR) g (classRecOf recCls cvGs) cvR pw c xs with
        | error u => cases u; rfl
        | ok _ => rfl

private theorem classRecsRulesOkFast_eq (envT envR : Env md) (g : ClassGen md) (recCls : List Nat)
    (cvGsAll : List (ConstantVal md)) (pw : PropWhen) :
    ∀ (cvs : List (ConstantVal md)) (cs : List Nat),
      classRecsRulesOkFast (mkTrieOfEnv envT) (mkTrieOfEnv envR) g recCls cvGsAll pw natOps cvs cs =
        classRecsRulesOk (fastOpsSilentNat natOps fastCheckFuel false) .plain (mkFEnv envT)
          (mkFEnv envR) g (classRecOf recCls cvGsAll) pw cvs cs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | cvG :: cvs, c :: cs => by
    unfold classRecsRulesOkFast classRecsRulesOk
    dsimp only
    rw [classRulesOkFast_eq natOps, silentM_bind_eq]
    cases classRulesOk (fastOpsSilentNat natOps fastCheckFuel false) .plain (mkFEnv envT)
        (mkFEnv envR) g (classRecOf recCls cvGsAll) cvG pw c (g.ctors.getD c []) with
    | error u => cases u; rfl
    | ok _ =>
      dsimp only
      rw [classRecsRulesOkFast_eq envT envR g recCls cvGsAll pw cvs cs, silentM_bind_eq]
      cases classRecsRulesOk (fastOpsSilentNat natOps fastCheckFuel false) .plain (mkFEnv envT)
          (mkFEnv envR) g (classRecOf recCls cvGsAll) pw cvs cs with
      | error u => cases u; rfl
      | ok _ => rfl

private theorem classStreamRecsFast_eq (env : Env md) :
    ∀ rcs : List (RecShape md),
      classStreamRecsFast (mkTrieOfEnv env) natOps rcs =
        classStreamRecs (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env) rcs
  | [] => rfl
  | rc :: rcs => by
    unfold classStreamRecsFast classStreamRecs
    rw [checkConstantValFast_eq_F natOps, silentM_bind_eq]
    cases checkConstantValF (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env) rc.cvR with
    | error u => cases u; rfl
    | ok _ =>
      dsimp only
      rw [classStreamRecsFast_eq env rcs, silentM_bind_eq]
      cases classStreamRecs (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env) rcs with
      | error u => cases u; rfl
      | ok _ => rfl

private theorem classKeyCanonFO_eq (params : List (Expr md)) (k : ClassKey md) :
    classKeyCanonFO params k = classKeyCanon params k := by
  simp only [classKeyCanonFO, classKeyCanon, mapTargetCanonParamsFO_eq]

private theorem classSeedsFO_eq (ctx : NestCtxFO md) (find? : Key md → Option (ConstantInfo md))
    (holes : List (Expr md)) :
    ∀ Ms : List (TargetMajor md),
      classSeedsFO ctx holes Ms = classSeeds (ctx.toNestCtx find?) holes Ms
  | [] => rfl
  | M :: rest => by
    have ih := classSeedsFO_eq ctx find? holes rest
    unfold classSeeds at ih ⊢
    rw [classSeedsFO, List.filterMap_cons, ih]
    cases M.member with
    | some _ => rfl
    | none => simp only [Option.isNone_none, ↓reduceIte, nestSeedOfFO_eq ctx find?]

private theorem annotateListFast_eq (env : Env md) (d : Nat) :
    ∀ xs : List (Expr md),
      annotateListFast (mkTrieOfEnv env) d natOps xs =
        xs.mapM ((fastOpsSilentNat natOps fastCheckFuel false).annotate env d)
  | [] => rfl
  | x :: xs => by
    simp only [annotateListFast, List.mapM_cons, fo_annotate natOps, silentM_bind_eq,
      silentM_pure_eq]
    cases annotateFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env)) false d x with
    | error u => cases u; rfl
    | ok _ =>
      dsimp only
      rw [annotateListFast_eq env d xs]
      cases xs.mapM ((fastOpsSilentNat natOps fastCheckFuel false).annotate env d) with
      | error u => cases u; rfl
      | ok _ => rfl

private theorem classKeyOfFast_eq (env : Env md) (nP : Nat) (params : List (Expr md))
    (k : ClassKey md) :
    classKeyOfFast (mkTrieOfEnv env) nP params k natOps =
      classKeyOf (fastOpsSilentNat natOps fastCheckFuel false) env nP params k := by
  unfold classKeyOfFast classKeyOf
  dsimp only
  rw [classKeyCanonFO_eq, allBvarZeroFvarLeFO_eq]
  cases (classKeyCanon params k).ds.all (fun x => x.bvarB == 0 && x.fvarB ≤ nP) with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, silentM_pure_bind,
      annotateListFast_eq natOps, silentM_bind_eq, silentM_pure_eq]
    cases (classKeyCanon params k).ds.mapM
        ((fastOpsSilentNat natOps fastCheckFuel false).annotate env nP) with
    | error u => cases u; rfl
    | ok _ => rfl

private theorem mapClassKeysOfFast_eq (env : Env md) (nP : Nat) (params : List (Expr md)) :
    ∀ ks : List (ClassKey md),
      mapClassKeysOfFast (mkTrieOfEnv env) nP params natOps ks =
        ks.mapM (classKeyOf (fastOpsSilentNat natOps fastCheckFuel false) env nP params)
  | [] => rfl
  | k :: ks => by
    simp only [mapClassKeysOfFast, List.mapM_cons, classKeyOfFast_eq natOps, silentM_bind_eq,
      silentM_pure_eq]
    cases classKeyOf (fastOpsSilentNat natOps fastCheckFuel false) env nP params k with
    | error u => cases u; rfl
    | ok _ =>
      dsimp only
      rw [mapClassKeysOfFast_eq env nP params ks]
      cases ks.mapM (classKeyOf (fastOpsSilentNat natOps fastCheckFuel false) env nP params) with
      | error u => cases u; rfl
      | ok _ => rfl

private theorem checkFirstKMembersFO_eq :
    ∀ (i rem : Nat) (Ms : List (TargetMajor md)),
      checkFirstKMembersFO i rem Ms =
        ((Ms.take rem).map (·.member) == ((List.range rem).map (i + ·)).map some)
  | _, 0, _ => rfl
  | _, _ + 1, [] => by rw [List.range_succ_eq_map]; rfl
  | i, rem + 1, M :: rest => by
    have hrange : ∀ (n : Nat) (f : Nat → Nat),
        (List.range (n + 1)).map f = f 0 :: (List.range n).map (fun j => f (j + 1)) := by
      intro n f; induction n with
      | zero => rfl
      | succ n ihn =>
        rw [List.range_succ, List.map_append, ihn, List.range_succ, List.map_append]; simp
    rw [hrange]
    have hsh : (List.range rem).map (fun j => i + (j + 1)) =
        (List.range rem).map (fun j => i + 1 + j) := by
      apply List.map_congr_left; intro j _; omega
    rw [hsh]
    simp only [checkFirstKMembersFO, List.take_succ_cons, List.map_cons, optNatEqFO_eq,
      Nat.add_zero, checkFirstKMembersFO_eq (i + 1) rem rest]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq]

private theorem checkFirstKMembersFO_zero (k : Nat) (Ms : List (TargetMajor md)) :
    checkFirstKMembersFO 0 k Ms = ((Ms.take k).map (·.member) == (List.range k).map some) := by
  rw [checkFirstKMembersFO_eq]; simp

private theorem allMembersNoneFO_eq :
    ∀ Ms : List (TargetMajor md), allMembersNoneFO Ms = Ms.all (·.member.isNone)
  | [] => rfl
  | M :: rest => by
    cases h : M.member <;> simp [allMembersNoneFO, allMembersNoneFO_eq rest, h]

private theorem mapTargetMajorsToAuxFO_eq :
    ∀ Ms : List (TargetMajor md),
      mapTargetMajorsToAuxFO Ms = Ms.map fun M => ⟨M.ind, M.lvls, M.ds⟩
  | [] => rfl
  | _ :: rest => by
    simp only [mapTargetMajorsToAuxFO, List.map_cons, mapTargetMajorsToAuxFO_eq rest]

private theorem isRangeNatListFO_eq :
    ∀ (start len : Nat) (xs : List Nat),
      isRangeNatListFO start len xs = (xs == (List.range len).map (start + ·))
  | _, 0, [] => rfl
  | _, 0, _ :: _ => rfl
  | _, _ + 1, [] => by rw [List.range_succ_eq_map]; rfl
  | start, len + 1, x :: rest => by
    have hrange : ∀ (n : Nat) (f : Nat → Nat),
        (List.range (n + 1)).map f = f 0 :: (List.range n).map (fun j => f (j + 1)) := by
      intro n f; induction n with
      | zero => rfl
      | succ n ihn =>
        rw [List.range_succ, List.map_append, ihn, List.range_succ, List.map_append]; simp
    rw [hrange]
    have hsh : (List.range len).map (fun j => start + (j + 1)) =
        (List.range len).map (fun j => start + 1 + j) := by
      apply List.map_congr_left; intro j _; omega
    rw [hsh]
    simp only [isRangeNatListFO, natBeq_eq_beq, Nat.add_zero, isRangeNatListFO_eq (start + 1) len rest]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, List.cons.injEq]

private theorem isRangeNatListFO_zero (len : Nat) (xs : List Nat) :
    isRangeNatListFO 0 len xs = (xs == List.range len) := by
  rw [isRangeNatListFO_eq]; simp

private theorem gr_classReadClasses (rd : ClassRead md) :
    classReadClassesFO rd.slots = rd.classes := by
  rw [classReadClassesFO_eq]; rfl

private theorem zipAuxPairsFO_eq :
    ∀ (as bs : List (AuxClassEntry md)), zipAuxPairsFO as bs = as.zip bs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by simp [zipAuxPairsFO, zipAuxPairsFO_eq as bs]

private theorem auxMatesAgreeInnerFO_eq (p1 : AuxClassEntry md × AuxClassEntry md) :
    ∀ (ps : List (AuxClassEntry md × AuxClassEntry md)),
      auxMatesAgreeInnerFO p1 ps = ps.all fun p2 =>
        !(p1.1.lvls == p2.1.lvls && p1.1.ds == p2.1.ds) ||
          (p1.2.lvls == p2.2.lvls && p1.2.ds == p2.2.ds)
  | [] => rfl
  | p2 :: rest => by
    simp only [auxMatesAgreeInnerFO, List.all_cons, levelListEqFO_eq, exprListEqFO_eq,
      auxMatesAgreeInnerFO_eq p1 rest]

private theorem auxMatesAgreeOuterFO_eq (all : List (AuxClassEntry md × AuxClassEntry md)) :
    ∀ (ps : List (AuxClassEntry md × AuxClassEntry md)),
      auxMatesAgreeOuterFO all ps = ps.all fun p1 => all.all fun p2 =>
        !(p1.1.lvls == p2.1.lvls && p1.1.ds == p2.1.ds) ||
          (p1.2.lvls == p2.2.lvls && p1.2.ds == p2.2.ds)
  | [] => rfl
  | p1 :: rest => by
    simp only [auxMatesAgreeOuterFO, List.all_cons, auxMatesAgreeInnerFO_eq,
      auxMatesAgreeOuterFO_eq all rest]

private theorem auxMatesAgreeFO_eq (auxList gotAux : List (AuxClassEntry md)) :
    auxMatesAgreeFO auxList gotAux = auxMatesAgree auxList gotAux := by
  unfold auxMatesAgreeFO auxMatesAgree
  rw [zipAuxPairsFO_eq, auxMatesAgreeOuterFO_eq]

private theorem checkBlockClassesFast_eq (env₁ : Env md) (p : BlockShape md)
    (params : List (Expr md)) (ctorsAs : List (List (ConstantVal md × Nat))) :
    checkBlockClassesFast (mkTrieOfEnv env₁) p params ctorsAs natOps =
      checkBlockClasses (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env₁) env₁
        p params ctorsAs := by
  have hag := mkTrieOfEnv_agree env₁
  unfold checkBlockClassesFast checkBlockClasses BlockShape.k BlockShape.allCtors
    BlockShape.memberNames
  dsimp only
  rw [classReadIdx_eq hag, unwrapOr_bind_silent]
  cases classRead p.nP (classNPcOf p (mkFEnv env₁)) p.recs with
  | none => rfl
  | some rd =>
    dsimp only
    rw [gr_classReadClasses rd, mapClassKeysOfFast_eq natOps, silentM_bind_eq]
    cases rd.classes.mapM (classKeyOf (fastOpsSilentNat natOps fastCheckFuel false) env₁ p.nP params) with
    | error u => cases u; rfl
    | ok keys =>
      dsimp only
      rw [classMajorsFast_eq natOps, silentM_bind_eq]
      cases classMajors (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env₁) p
          ctorsAs params keys with
      | error u => cases u; rfl
      | ok Ms =>
        dsimp only
        rw [checkFirstKMembersFO_zero, allMembersNoneFO_eq]
        cases ((Ms.take p.members.length).map (·.member) == (List.range p.members.length).map some) with
        | false => rfl
        | true =>
          cases (Ms.drop p.members.length).all (·.member.isNone) with
          | false => rfl
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, silentM_pure_bind,
              blockMemberNamesFO_eq, blockAllCtorsFO_eq, computeAuxClassesIdx_eq hag]
            have hfind : (mkFEnv env₁).find? = env₁.find? := funext (mkFEnv_find? env₁)
            rw [hfind, silentM_bind_eq]
            cases (computeAuxClasses env₁.find? (p.members.map (·.cvT.name)) p.nP params
                (p.members.map (·.ctors)).flatten p.recs.length : SilentM md (List (AuxClassEntry md))) with
            | error u => cases u; rfl
            | ok auxList =>
              dsimp only
              rw [mapTargetMajorsToAuxFO_eq, checkAuxClassesMatchFO_eq, silentM_bind_eq]
              cases (checkAuxClassesMatch auxList ((Ms.drop p.members.length).map fun M =>
                  ⟨M.ind, M.lvls, M.ds⟩) : SilentM md Unit) with
              | error u => cases u; rfl
              | ok _ =>
                dsimp only
                rw [auxMatesAgreeFO_eq, natBeq_eq_beq, isRangeNatListFO_zero]
                cases auxMatesAgree auxList ((Ms.drop p.members.length).map fun M =>
                    ⟨M.ind, M.lvls, M.ds⟩) with
                | false => rfl
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, silentM_pure_bind]
                  cases (p.recs.length == Ms.length && rd.recCls == List.range Ms.length) <;> rfl

private theorem countMinorSlotsFO_eq :
    ∀ slots : List (ClassSlot md),
      countMinorSlotsFO slots = (slots.filter ClassSlot.isMinor).length
  | [] => rfl
  | sl :: rest => by
    rw [List.filter_cons]
    cases sl <;> simp [countMinorSlotsFO, ClassSlot.isMinor, countMinorSlotsFO_eq rest]

private theorem sumClassCtorLensFO_eq :
    ∀ ctors : List (List (ClassCtor md)), sumClassCtorLensFO ctors = (ctors.map List.length).sum
  | [] => rfl
  | cs :: rest => by
    simp only [sumClassCtorLensFO, List.map_cons, List.sum_cons, sumClassCtorLensFO_eq rest]

private theorem mapCVTypesFO_eq :
    ∀ cvs : List (ConstantVal md), mapCVTypesFO cvs = cvs.map (·.type)
  | [] => rfl
  | _ :: rest => by simp only [mapCVTypesFO, List.map_cons, mapCVTypesFO_eq rest]

private def GenRecOutRel
    (rF : SilentM md (List (ConstantVal md × TargetMajor md × List (Expr md)) ×
      FinalTrie md × List (ConstantVal md)))
    (r : SilentM md (List (ConstantVal md × TargetMajor md × List (Expr md)) ×
      FEnv md × List (ConstantVal md))) : Prop :=
  match rF, r with
  | .error _, .error _ => True
  | .ok (outF, trieRF, cvRisF), .ok (out, feR, cvRis) =>
    outF = out ∧ feR = mkFEnv feR.env ∧ trieRF = mkTrieOfEnv feR.env ∧ cvRisF = cvRis
  | _, _ => False

private theorem genRecCheckFast_rel (env₂ : Env md) (p : BlockShape md) (nestedBit : Bool)
    (singleCtorSubsingleton : Bool) (params : List (Expr md)) (tbl : List (NestCtorNf md))
    (rd : ClassRead md) (Ms : List (TargetMajor md)) (auxList : List (AuxClassEntry md))
    (cvTas : List (ConstantVal md)) (block : List (ConstantInfo md)) :
    GenRecOutRel
      (genRecCheckFast (mkTrieOfEnv env₂) p nestedBit singleCtorSubsingleton params tbl
        rd Ms auxList cvTas block natOps)
      (genRecCheck (ShadowOps.ofOps (fastOpsSilentNat natOps fastCheckFuel false)) (mkFEnv env₂)
        p nestedBit singleCtorSubsingleton params tbl rd Ms auxList cvTas block) := by
  have hag₂ := mkTrieOfEnv_agree env₂
  unfold genRecCheckFast genRecCheck ShadowOps.ofOps BlockShape.k
  rw [targetRecPinsFO_eq, silentM_bind_eq]
  cases (targetRecPins p block : SilentM md Unit) with
  | error u => cases u; trivial
  | ok _ =>
    dsimp only
    rw [classStreamRecsFast_eq natOps, silentM_bind_eq]
    cases classStreamRecs (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env₂) p.recs with
    | error u => cases u; trivial
    | ok cvRis =>
      dsimp only
      rw [natBlt_eq_decide]
      by_cases hk : 0 < p.members.length
      · simp only [hk, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, silentM_pure_bind,
          blockElimOnlyAtZeroFO_eq, boolEqFO_eq]
        cases (p.large == !blockElimOnlyAtZero p auxList.length (nestedBit || !auxList.isEmpty)
            singleCtorSubsingleton) with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          cases p.large <;> trivial
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, silentM_pure_bind,
            mapCVTypesFO_eq, mkFEnv_env, classesNfsFast_eq natOps, silentM_bind_eq]
          cases classesNfs (fastOpsSilentNat natOps fastCheckFuel false) env₂ p
              (cvTas.map (·.type)) tbl Ms with
          | error u => cases u; trivial
          | ok Ms1 =>
            dsimp only
            rw [classesCtorsFast_eq natOps]
            cases classesCtors (fastOpsSilentNat natOps fastCheckFuel false) env₂ p params auxList
                (cvTas.map (·.type)) rd Ms1 0 Ms1 with
            | error u => cases u; trivial
            | ok ctors =>
              dsimp only
              rw [countMinorSlotsFO_eq, sumClassCtorLensFO_eq, natBeq_eq_beq]
              cases ((rd.slots.filter ClassSlot.isMinor).length == (ctors.map List.length).sum) with
              | false => trivial
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, silentM_pure_bind,
                  classFormerTysIdx_eq hag₂, silentM_bind_eq]
                cases (Ms1.mapM (classFormerTy (mkFEnv env₂) cvTas) : SilentM md (List (Expr md))) with
                | error u => cases u; trivial
                | ok formerTysC =>
                  dsimp only
                  let g0 : ClassGen md :=
                    ⟨p.nP, params, Ms1, formerTysC, rd.slots, ctors,
                     structElimLevel p.elim p.large, []⟩
                  rw [classGenPrefixBindersFO_eq]
                  cases g0.prefixBinders with
                  | none => trivial
                  | some pre =>
                    simp only [silentM_unwrapOr_eq]
                    let g := { g0 with pre := pre }
                    rw [classRecTysOkFast_eq natOps]
                    cases classRecTysOk (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env₂)
                        g p.members.length p.recs cvRis rd.recCls with
                    | error u => cases u; trivial
                    | ok cvGs =>
                      dsimp only
                      let envR := consBlockRecsBare p 0
                        ((cvGs.zip rd.recCls).map fun q => (q.1, (Ms1.getD q.2 default).nIdx)) env₂
                      have hfeR : classFeR p Ms1 cvGs rd.recCls (mkFEnv env₂) = mkFEnv envR := by
                        unfold classFeR
                        exact consBlockRecsBareF_mkFEnv p 0 _ env₂
                      have htrieR : consBlockRecsBareTrieFO p 0 cvGs rd.recCls (mkTrieOfEnv env₂) =
                          mkTrieOfEnv envR :=
                        consBlockRecsBareTrieFO_eq p Ms1 0 cvGs rd.recCls env₂
                      rw [htrieR, hfeR, classRecsRulesOkFast_eq natOps]
                      cases classRecsRulesOk (fastOpsSilentNat natOps fastCheckFuel false) .plain
                          (mkFEnv env₂) (mkFEnv envR) g (classRecOf rd.recCls cvGs)
                          (Level.zeronessOf (structElimLevel p.elim p.large)) cvGs rd.recCls with
                      | error u => cases u; trivial
                      | ok out => exact ⟨rfl, rfl, rfl, rfl⟩
      · simp only [hk, decide_false, Bool.not_false, ↓reduceIte]; trivial

/-! ## Section 10: `StreamRecs` and `BlockTail` equalities (`checkBlockFast_eq`) -/

private theorem streamRulesShapeFO_eq (recName : Key md) :
    ∀ (rs : List (RecRule md)) (cs : List (ConstantVal md × Nat)),
      streamRulesShapeFO rs cs = (streamRulesShape recName rs cs : SilentM md Unit)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | r :: rs, c :: cs => by
    unfold streamRulesShapeFO streamRulesShape
    simp only [keyEqFO_eq, natBeq_eq_beq, ↓silentM_throw_bind, ↓silentM_pure_bind,
      silentM_throw_eq, silentM_pure_eq]
    cases (r.ctor == c.1.name && r.nfields == c.2) with
    | false => rfl
    | true => exact streamRulesShapeFO_eq recName rs cs

private theorem streamRuleBindsFO_eq (recName : Key md) (rP : Nat) (r : RecRule md) :
    streamRuleBindsFO rP r = (streamRuleBinds recName rP r : SilentM md Unit) := by
  unfold streamRuleBindsFO streamRuleBinds
  rw [stripLamsFO_eq]
  cases (r.rhs.stripLams (rP + r.nfields)).isSome <;> rfl

private theorem streamRuleAgreeFast_eq (envR : Env md) (recName ctorName : Key md)
    (lps : List LevelParam) (s g : Expr md) :
    streamRuleAgreeFast (mkTrieOfEnv envR) lps s g natOps =
      streamRuleAgree (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv envR)
        recName ctorName lps s g := by
  have hagR := mkTrieOfEnv_agree envR
  unfold streamRuleAgreeFast streamRuleAgree
  simp only [exprEqGeranFO_eq, looseBVarsBoundedFO_eq, hasFvarFO_eq, exprAllLevelParamsDefinedFO_eq,
    mkFEnv_env, fo_annotate natOps, fo_inferType natOps, fo_isDefEq natOps,
    ↓silentM_throw_bind, ↓silentM_pure_bind, silentM_throw_eq, silentM_pure_eq, silentM_bind_eq]
  cases exprEqGeran s g with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (s.looseBVarsBounded 0 && !s.hasFvar) with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases s.allLevelParamsDefined lps with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases annotateFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv envR)) false 0 s with
        | error u => cases u; rfl
        | ok sA =>
          dsimp only
          rw [constsResolveIdx_eq hagR, constsResolveF_eq]
          cases sA.allLevelParamsDefined lps with
          | false => rfl
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases sA.constsResolve envR with
            | false => rfl
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv envR)) 0 sA with
              | error u => cases u; rfl
              | ok st =>
                dsimp only
                cases inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv envR)) 0 g with
                | error u => cases u; rfl
                | ok gt =>
                  dsimp only
                  cases isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv envR))
                      0 st gt with
                  | error u => cases u; rfl
                  | ok ok1 =>
                    cases ok1 with
                    | false => rfl
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      cases isDefEqFinal fastCheckFuel
                          (mkFinalEnvAt0With natOps (mkTrieOfEnv envR)) 0 sA g with
                      | error u => cases u; rfl
                      | ok ok2 => cases ok2 <;> rfl

private theorem streamRulesCheckFast_eq (envR : Env md) (recName : Key md)
    (lps : List LevelParam) (rP : Nat) :
    ∀ (rs : List (RecRule md)) (gs : List (Expr md)),
      streamRulesCheckFast (mkTrieOfEnv envR) lps rP natOps rs gs =
        streamRulesCheck (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv envR)
          recName lps rP rs gs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | r :: rs, g :: gs => by
    unfold streamRulesCheckFast streamRulesCheck
    rw [streamRuleBindsFO_eq recName, silentM_bind_eq]
    cases (streamRuleBinds recName rP r : SilentM md Unit) with
    | error u => cases u; rfl
    | ok _ =>
      dsimp only
      rw [streamRuleAgreeFast_eq natOps envR recName r.ctor, silentM_bind_eq]
      cases streamRuleAgree (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv envR)
          recName r.ctor lps r.rhs g with
      | error u => cases u; rfl
      | ok _ => exact streamRulesCheckFast_eq envR recName lps rP rs gs

private theorem streamRecKCheckFO_eq (p : BlockShape md) (auxCount : Nat) (rc : RecShape md)
    (M : TargetMajor md) :
    streamRecKCheckFO p auxCount rc M = (streamRecKCheck p auxCount rc M : SilentM md Unit) := by
  unfold streamRecKCheckFO streamRecKCheck
  rw [recKExpectedFO_eq]
  generalize recKExpected p auxCount M.member = eK
  generalize rc.rules = rules
  induction rules with
  | nil => rfl
  | cons rl rest ih =>
    cases eK <;> cases hk : rl.k <;>
      simp [streamRecKCheckRulesFO, List.forIn_cons, hk] at ih ⊢ <;> exact ih

private theorem streamRecCheckFast_eq (envR : Env md) (p : BlockShape md) (auxCount : Nat)
    (rc : RecShape md) (g : ConstantVal md × TargetMajor md × List (Expr md)) :
    streamRecCheckFast (mkTrieOfEnv envR) p auxCount rc g natOps =
      streamRecCheck (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv envR) p auxCount rc g := by
  unfold streamRecCheckFast streamRecCheck
  rw [streamRulesShapeFO_eq rc.cvR.name, silentM_bind_eq]
  cases (streamRulesShape rc.cvR.name rc.rules g.2.1.ctors : SilentM md Unit) with
  | error u => cases u; rfl
  | ok _ =>
    dsimp only
    rw [streamRecKCheckFO_eq, silentM_bind_eq]
    cases (streamRecKCheck p auxCount rc g.2.1 : SilentM md Unit) with
    | error u => cases u; rfl
    | ok _ => exact streamRulesCheckFast_eq natOps envR g.1.name g.1.levelParams rc.rP rc.rules g.2.2

private theorem streamRecsCheckFast_eq (envR : Env md) (p : BlockShape md) (auxCount : Nat) :
    ∀ (rcs : List (RecShape md)) (gs : List (ConstantVal md × TargetMajor md × List (Expr md))),
      streamRecsCheckFast (mkTrieOfEnv envR) p auxCount natOps rcs gs =
        streamRecsCheck (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv envR) p auxCount rcs gs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | rc :: rcs, g :: gs => by
    simp only [streamRecsCheckFast, streamRecsCheck]
    rw [streamRecCheckFast_eq natOps, silentM_bind_eq]
    cases streamRecCheck (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv envR) p auxCount rc g with
    | error u => cases u; rfl
    | ok _ => exact streamRecsCheckFast_eq envR p auxCount rcs gs

private def BlockPassRel (qF : BlockPassFO md) (q : BlockPass md (Env md)) : Prop :=
  qF.env₁ = q.env₁ ∧
  qF.trie₁ = mkTrieOfEnv q.env₁ ∧
  qF.cvTas = q.cvTas ∧
  qF.p = q.p ∧
  qF.ctorsAs = q.ctorsAs ∧
  qF.sortsss = q.sortsss ∧
  qF.singleCtorSub = q.singleCtorSub ∧
  qF.kinds = q.kinds ∧
  qF.nfs = q.nfs ∧
  qF.params = q.params ∧
  qF.rd = q.rd ∧
  qF.cls = q.cls ∧
  qF.auxList = q.auxList ∧
  qF.tbl = q.tbl.toList

private def SilentPassRel (rF : SilentM md (BlockPassFO md))
    (r : SilentM md (BlockPass md (Env md))) : Prop :=
  match rF, r with
  | .error _, .error _ => True
  | .ok qF, .ok q => BlockPassRel qF q
  | _, _ => False

private theorem checkBlockPassFast_rel (env : Env md) (p₀ : BlockParts md) (isRec : Bool) :
    SilentPassRel
      (checkBlockPassFast env p₀ isRec natOps)
      (checkBlockPass (fastOpsSilentNat natOps fastCheckFuel false) env p₀ isRec) := by
  have hag₀ := mkTrieOfEnv_agree env
  unfold checkBlockPassFast checkBlockPass
  dsimp only
  rw [checkBlockIndsFast_eq natOps, silentM_bind_eq]
  cases checkBlockInds (fastOpsSilentNat natOps fastCheckFuel false) env p₀ isRec with
  | error u => cases u; trivial
  | ok r1 =>
    rcases r1 with ⟨env₁, cvTas, p₁⟩
    dsimp only
    let pC := p₀.complete p₁
    rw [checkBlockCtorsFast_eq natOps hag₀, silentM_bind_eq]
    cases checkBlockCtors (fastOpsSilentNat natOps fastCheckFuel false) env env₁ pC.toBlockShape
        (pC.members.zip cvTas) with
    | error u => cases u; trivial
    | ok r2 =>
      rcases r2 with ⟨ctorsAs, sortsss, singleCtorSub⟩
      dsimp only
      have hctx := blockNestCtxFO_rel env₁ pC.toBlockShape cvTas
      rw [silentM_bind_eq]
      cases hCF : blockNestCtxFO pC.toBlockShape cvTas (mkTrieOfEnv env₁) with
      | error _ =>
        cases hCS : (blockNestCtx pC.toBlockShape cvTas env₁.find? :
            SilentM md (NestCtx md × List (Expr md))) with
        | error _ => trivial
        | ok _ => rw [hCF, hCS] at hctx; exact False.elim hctx
      | ok cF =>
        cases hCS : (blockNestCtx pC.toBlockShape cvTas env₁.find? :
            SilentM md (NestCtx md × List (Expr md))) with
        | error _ => rw [hCF, hCS] at hctx; exact False.elim hctx
        | ok cS =>
          rw [hCF, hCS] at hctx
          rcases cF with ⟨ctxF, holesF⟩; rcases cS with ⟨ctxS, holesS⟩
          rcases hctx with ⟨hct, rfl, rfl⟩
          dsimp only
          have hpar : ctxF.params = (ctxF.toNestCtx env₁.find?).params := rfl
          rw [hpar, checkBlockClassesFast_eq natOps, silentM_bind_eq]
          cases checkBlockClasses (fastOpsSilentNat natOps fastCheckFuel false) (mkFEnv env₁) env₁
              pC.toBlockShape (ctxF.toNestCtx env₁.find?).params ctorsAs with
          | error u => cases u; trivial
          | ok r3 =>
            rcases r3 with ⟨rd, Ms, auxList⟩
            dsimp only
            have hpos := checkBlockPositivityFast_rel natOps env₁ pC cvTas ctorsAs
            rw [silentM_bind_eq]
            cases hPF : checkBlockPositivityFast (mkTrieOfEnv env₁) pC cvTas ctorsAs natOps with
            | error _ =>
              cases hPS : checkBlockPositivity (fastOpsSilentNat natOps fastCheckFuel false)
                  env₁ env₁.find? pC cvTas ctorsAs with
              | error _ => trivial
              | ok _ => rw [hPF, hPS] at hpos; exact False.elim hpos
            | ok qPF =>
              cases hPS : checkBlockPositivity (fastOpsSilentNat natOps fastCheckFuel false)
                  env₁ env₁.find? pC cvTas ctorsAs with
              | error _ => rw [hPF, hPS] at hpos; exact False.elim hpos
              | ok qPS =>
                rw [hPF, hPS] at hpos
                rcases qPF with ⟨kindsF, nfsF, posF⟩; rcases qPS with ⟨kindsS, nfsS, posS⟩
                rcases hpos with ⟨heqkn, hrel0⟩
                cases heqkn
                dsimp only
                rw [classSeedsFO_eq ctxF env₁.find?]
                have hs := nestSeedsFO_rel natOps ctxF hct
                  (classSeeds (ctxF.toNestCtx env₁.find?) holesF Ms) posF posS hrel0
                rw [silentM_bind_eq]
                cases hSF : nestSeedsFO ctxF natOps
                    (classSeeds (ctxF.toNestCtx env₁.find?) holesF Ms) posF with
                | error _ =>
                  cases hSS : nestSeeds (fastOpsSilentNat natOps fastCheckFuel false) env₁
                      (ctxF.toNestCtx env₁.find?)
                      (classSeeds (ctxF.toNestCtx env₁.find?) holesF Ms) posS with
                  | error _ => trivial
                  | ok _ => rw [hSF, hSS] at hs; exact False.elim hs
                | ok stF =>
                  cases hSS : nestSeeds (fastOpsSilentNat natOps fastCheckFuel false) env₁
                      (ctxF.toNestCtx env₁.find?)
                      (classSeeds (ctxF.toNestCtx env₁.find?) holesF Ms) posS with
                  | error _ => rw [hSF, hSS] at hs; exact False.elim hs
                  | ok stS =>
                    rw [hSF, hSS] at hs
                    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs.2.2⟩

private theorem checkBlockTablesFast_eq (p : BlockShape md) :
    ∀ (ms : List (MemberShape md)) (cs : List (List (ConstantVal md × Nat)))
      (ss : List (List (List Level))) (env : Env md),
      checkBlockTablesFast p p.lps ms cs ss env =
        (checkBlockTables p (ms.zip (cs.zip ss)) env : SilentM md (Env md))
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | _ :: _, _ :: _, [], _ => rfl
  | m :: restM, ctorsA :: restC, sortss :: restS, env => by
    simp only [checkBlockTablesFast, List.zip_cons_cons, checkBlockTables, silentM_bind_eq,
      silentM_pure_eq]
    cases ctorsA with
    | nil => exact checkBlockTablesFast_eq p restM restC restS env
    | cons cA restCA =>
      cases restCA with
      | cons _ _ => exact checkBlockTablesFast_eq p restM restC restS env
      | nil =>
        cases sortss with
        | nil => exact checkBlockTablesFast_eq p restM restC restS env
        | cons sorts restSO =>
          cases restSO with
          | cons _ _ => exact checkBlockTablesFast_eq p restM restC restS env
          | nil =>
            dsimp only
            rw [natBeq_eq_beq]
            cases (m.nIdx == 0) with
            | false => exact checkBlockTablesFast_eq p restM restC restS env
            | true =>
              simp only [↓reduceIte, structProjGuardsFO_eq',
                checkStructProjTableFast_eq']
              cases (checkStructProjTable m.cvT.name cA.1.name p.lps p.nP cA.2 p.resSort
                  (structProjGuards cA.1.type p.nP cA.2 sorts) 1 cA.1 env : SilentM md (Env md)) with
              | error u => cases u; rfl
              | ok env' => exact checkBlockTablesFast_eq p restM restC restS env'

private theorem checkBlockTailFast_eq (block : List (ConstantInfo md))
    (qF : BlockPassFO md) (q : BlockPass md (Env md)) (hrel : BlockPassRel qF q) :
    checkBlockTailFast block qF natOps =
      checkBlockTail (fastOpsSilentNat natOps fastCheckFuel false) block q := by
  rcases qF with ⟨env₁F, trie₁F, cvTasF, pF, ctorsAsF, sortsssF, subF, kindsF, nfsF, paramsF,
    rdF, clsF, auxF, tblF⟩
  simp only [BlockPassRel] at hrel
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hrel
  unfold checkBlockTailFast checkBlockTail checkBlockRec
  dsimp only
  rw [checkBlockIdxSortsFast_eq natOps, silentM_bind_eq]
  cases checkBlockIdxSorts (fastOpsSilentNat natOps fastCheckFuel false) q.env₁ q.p.toBlockShape
      (q.p.members.zip q.cvTas) with
  | error u => cases u; rfl
  | ok _ =>
    dsimp only
    have hag₂ := mkTrieOfEnv_agree (consBlockCtors q.p.nP q.ctorsAs q.env₁)
    rw [blockNestedBitFO_eq, silentM_bind_eq]
    have hgen := genRecCheckFast_rel natOps (consBlockCtors q.p.nP q.ctorsAs q.env₁)
      q.p.toBlockShape (blockNestedBit q.p.toBlockShape q.kinds) q.singleCtorSub q.params
      q.tbl.toList q.rd q.cls q.auxList q.cvTas block
    revert hgen
    cases genRecCheckFast (mkTrieOfEnv (consBlockCtors q.p.nP q.ctorsAs q.env₁)) q.p.toBlockShape
        (blockNestedBit q.p.toBlockShape q.kinds) q.singleCtorSub q.params q.tbl.toList
        q.rd q.cls q.auxList q.cvTas block natOps with
    | error u =>
      cases u
      cases genRecCheck (ShadowOps.ofOps (fastOpsSilentNat natOps fastCheckFuel false))
          (mkFEnv (consBlockCtors q.p.nP q.ctorsAs q.env₁)) q.p.toBlockShape
          (blockNestedBit q.p.toBlockShape q.kinds) q.singleCtorSub q.params q.tbl.toList
          q.rd q.cls q.auxList q.cvTas block with
      | error u' => intro _; cases u'; rfl
      | ok _ => intro hgen; exact False.elim hgen
    | ok gF =>
      cases genRecCheck (ShadowOps.ofOps (fastOpsSilentNat natOps fastCheckFuel false))
          (mkFEnv (consBlockCtors q.p.nP q.ctorsAs q.env₁)) q.p.toBlockShape
          (blockNestedBit q.p.toBlockShape q.kinds) q.singleCtorSub q.params q.tbl.toList
          q.rd q.cls q.auxList q.cvTas block with
      | error _ => intro hgen; exact False.elim hgen
      | ok gS =>
        intro hgen
        rcases gF with ⟨outF, trieRF, cvRisF⟩
        rcases gS with ⟨outS, feR, cvRisS⟩
        rcases hgen with ⟨rfl, hfeR, rfl, rfl⟩
        dsimp only
        rw [streamRecsCheckFast_eq natOps, ← hfeR, silentM_bind_eq]
        cases streamRecsCheck (fastOpsSilentNat natOps fastCheckFuel false) feR
            q.p.toBlockShape q.auxList.length q.p.recs outF with
        | error u => cases u; rfl
        | ok _ =>
          dsimp only
          rw [consBlockRecsTIdx_eq hag₂, blockLpsFO_eq, checkBlockTablesFast_eq]

/-- **Exact equivalence for `checkBlockFast`**: identical result to
`checkBlock (fastOpsSilentNat natOps fastCheckFuel false) env block p₀` on every input. -/
theorem checkBlockFast_eq (env : Env md) (block : List (ConstantInfo md))
    (p₀ : BlockParts md) (natOps : Bool := true) :
    checkBlockFast env block p₀ natOps =
      checkBlock (fastOpsSilentNat natOps fastCheckFuel false) env block p₀ := by
  unfold checkBlockFast checkBlock BlockShape.allCtors BlockShape.memberNames
  simp only [blockMemberNamesFO_eq, blockAllCtorsFO_eq, mapCtorNames_eq', keysNodupFO_eq,
    keyListContainsFO_eq, blockRawRecFO_eq, ↓silentM_throw_bind, ↓silentM_pure_bind,
    silentM_throw_eq, silentM_pure_eq, silentM_bind_eq]
  by_cases hA : ((p₀.members.map (·.ctors)).flatten.map (·.1.name)).Nodup <;>
  by_cases hB : (p₀.members.map (·.cvT.name)).Nodup <;>
  simp only [hA, hB, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.not_true, Bool.not_false, Bool.false_eq_true, and_true, and_false,
    true_and, false_and, ↓reduceIte]
  cases hbt : (p₀.members.map (·.cvT.name)).contains boolTrueName <;>
  cases hbf : (p₀.members.map (·.cvT.name)).contains boolFalseName <;>
  simp only [Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, Bool.not_true,
    Bool.not_false, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  have hp := checkBlockPassFast_rel natOps env p₀ (blockRawRec p₀)
  revert hp
  cases checkBlockPassFast env p₀ (blockRawRec p₀) natOps with
  | error u =>
    cases u
    cases checkBlockPass (fastOpsSilentNat natOps fastCheckFuel false) env p₀ (blockRawRec p₀) with
    | error u' => intro _; cases u'; rfl
    | ok _ => intro hp; exact False.elim hp
  | ok qF =>
    cases checkBlockPass (fastOpsSilentNat natOps fastCheckFuel false) env p₀ (blockRawRec p₀) with
    | error _ => intro hp; exact False.elim hp
    | ok qS => intro hp; exact checkBlockTailFast_eq natOps block qF qS hp

end WithNatOps

end Ix.Kernel

/-- info: 'Ix.Kernel.blockParts?FO_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.blockParts?FO_eq

/-- info: 'Ix.Kernel.checkBlockFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Kernel.checkBlockFast_eq
