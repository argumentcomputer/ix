module

public import IxCK.Kernel.Verify.Inductives.BlockRunKit
public import IxCK.Kernel.Semantics.Inductives.DeclUniformRecJ

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

@[expose] public section

/-!
# Inverting the uniform installer's recursor stage (`BlockRunRec`)

Generic over the monad observation `X : ExcObs md m` and a soundness bundle
`hO : OpsPackW X ops J W P`:
* `checkBlockClasses_inv`: an accepted `checkBlockClasses ops (mkFEnv env₁) env₁ …`
  run gives `ClassesRunJ` (Gates G3/G7).
* `genRecCheck_inv`: an accepted `genRecCheck (ShadowOps.ofOps ops) (mkFEnv env) …`
  run gives `GenRecRunJ` (Gates G4/G5), the bare recursor environment `genRecEnvR`,
  `P` of it, and closed generated types and rule right-hand sides.
* `streamRecsCheck_inv`: an accepted `streamRecsCheck ops (mkFEnv envR) …` run
  gives `StreamRecsRunJ` (Gates G1/G6, `#645`).
* `uniformRecs_inv`: the three at the installer's environments give
  `UniformRecsRunJ`.
-/

namespace Ix.Kernel.BlockRun

open Ix.Kernel
open Ix.Kernel.Semantics

/-- Close a goal whose hypothesis `h` says a `throw` (possibly followed by a bind) succeeded. -/
macro "gr_throw " h:ident : tactic =>
  `(tactic| first
    | exact absurd $h (ExcObs.throw_bind_ne _ _ _ _)
    | exact absurd $h (ExcObs.throw_ne _ _ _))

/-! ## Generic list and loop helpers -/

section Helpers

variable {m : Type → Type} [Monad m] [LawfulMonad m] [MonadExcept (CheckError md) m]
  {X : ExcObs md m}

theorem gr_mapM_ok {α β : Type} {f : α → m β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = X.ok ys →
      ys.length = xs.length ∧ ∀ (i : Nat) (x : α) (y : β), xs[i]? = some x → ys[i]? = some y →
        f x = X.ok y
  | [], ys, h => by
    rw [List.mapM_nil] at h
    obtain rfl := X.pure_ok h
    exact ⟨rfl, fun _ _ _ hx => nomatch hx⟩
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := X.bind_ok h
    obtain ⟨ys', hys, h⟩ := X.bind_ok h
    obtain rfl := X.pure_ok h
    obtain ⟨hlen, hall⟩ := gr_mapM_ok hys
    refine ⟨by simp [hlen], fun i x' y' h1 h2 => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1; subst h2; exact hy
    | succ i => exact hall i x' y' h1 h2

/-- A `for` loop over a list whose body always yields: every element's body ran. -/
theorem gr_forIn_ok {α : Type} {f : α → PUnit → m (ForInStep PUnit)} {Q : α → Prop}
    (hf : ∀ a s, f a PUnit.unit = X.ok s → s = .yield PUnit.unit ∧ Q a) :
    ∀ {l : List α} {b : PUnit}, forIn l PUnit.unit f = X.ok b → ∀ a ∈ l, Q a
  | [], _, _ => fun _ ha => nomatch ha
  | a :: l, b, h => by
    rw [List.forIn_cons] at h
    obtain ⟨s, hs, h⟩ := X.bind_ok h
    obtain ⟨rfl, hq⟩ := hf a s hs
    intro a' ha'
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact hq
    · exact gr_forIn_ok hf h a' ha'

theorem gr_filterMap_singleton {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {b : β}, l.filterMap f = [b] →
      (∃ a ∈ l, f a = some b) ∧
      ∀ a₁ ∈ l, ∀ a₂ ∈ l, (f a₁).isSome = true → (f a₂).isSome = true → a₁ = a₂
  | [], _, h => nomatch h
  | x :: l, b, h => by
    rw [List.filterMap_cons] at h
    cases hfx : f x with
    | none =>
      rw [hfx] at h
      obtain ⟨⟨a, ha, hfa⟩, huniq⟩ := gr_filterMap_singleton h
      refine ⟨⟨a, List.mem_cons_of_mem _ ha, hfa⟩, fun a₁ h₁ a₂ h₂ hs₁ hs₂ => ?_⟩
      rcases List.mem_cons.mp h₁ with rfl | h₁
      · rw [hfx] at hs₁; exact nomatch hs₁
      rcases List.mem_cons.mp h₂ with rfl | h₂
      · rw [hfx] at hs₂; exact nomatch hs₂
      exact huniq a₁ h₁ a₂ h₂ hs₁ hs₂
    | some b' =>
      rw [hfx] at h
      simp only [List.cons.injEq] at h
      obtain ⟨rfl, hnil⟩ := h
      have hnone : ∀ a ∈ l, f a = none := by
        intro a ha
        cases hfa : f a with
        | none => rfl
        | some y =>
          have : y ∈ l.filterMap f := List.mem_filterMap.mpr ⟨a, ha, hfa⟩
          rw [hnil] at this; exact nomatch this
      refine ⟨⟨x, List.mem_cons_self, hfx⟩, fun a₁ h₁ a₂ h₂ hs₁ hs₂ => ?_⟩
      have e₁ : a₁ = x := by
        rcases List.mem_cons.mp h₁ with rfl | h₁
        · rfl
        · rw [hnone a₁ h₁] at hs₁; exact nomatch hs₁
      have e₂ : a₂ = x := by
        rcases List.mem_cons.mp h₂ with rfl | h₂
        · rfl
        · rw [hnone a₂ h₂] at hs₂; exact nomatch hs₂
      rw [e₁, e₂]

theorem gr_filter_isRec {F : ClassField → Bool} (hF : ∀ t tl, F (.recursive t tl) = true)
    (hF' : F .ordinary = false) : ∀ ks : List ClassField, ks.filter F = ks.filter ClassField.isRec
  | [] => rfl
  | k :: ks => by
    have hk : F k = ClassField.isRec k := by
      cases k with
      | ordinary => exact hF'
      | recursive t tl => exact hF t tl
    simp only [List.filter_cons, hk, gr_filter_isRec hF hF' ks]

theorem gr_len_isRec {F : ClassField → Bool} {n : Nat} {ks : List ClassField}
    (h : (n == (ks.filter F).length) = true)
    (hF : ∀ t tl, F (.recursive t tl) = true) (hF' : F .ordinary = false) :
    n = (ks.filter ClassField.isRec).length := by
  have h' := beq_iff_eq.mp h
  rw [h', gr_filter_isRec hF hF' ks]

theorem gr_getElem?_some_of_len {α β : Type} {l : List α} {l' : List β} {i : Nat} {a : α}
    (hlen : l'.length = l.length) (h : l[i]? = some a) : ∃ b, l'[i]? = some b := by
  have hi : i < l.length := by
    rcases Nat.lt_or_ge i l.length with hi | hi
    · exact hi
    · rw [List.getElem?_eq_none hi] at h; exact nomatch h
  exact ⟨l'[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩

end Helpers

/-! ## Environments -/

theorem genRecEnvR_classFeR (p : BlockShape md) (Ms : List (TargetMajor md))
    (cvGs : List (ConstantVal md)) (recCls : List Nat) (env : Env md) :
    classFeR p Ms cvGs recCls (mkFEnv env) = mkFEnv (genRecEnvR p Ms cvGs recCls env) := by
  unfold classFeR genRecEnvR
  rw [consBlockRecsBareF_mkFEnv]

theorem pred_consBlockRecsBare {P : Env md → Prop} (hP : BlockEnvPred md P) (p : BlockShape md) :
    ∀ (k : Nat) (xs : List (ConstantVal md × Nat)) (env : Env md),
      P env → (∀ x ∈ xs, x.1.type.hasFvar = false) → P (consBlockRecsBare p k xs env)
  | _, [], _, hp, _ => hp
  | k, (cv, nIdx) :: rest, _, hp, hfv =>
    pred_consBlockRecsBare hP p (k + 1) rest _
      (hP.rec_ hp (hfv (cv, nIdx) List.mem_cons_self) (fun _ h => nomatch h))
      (fun x hx => hfv x (List.mem_cons_of_mem _ hx))

theorem pred_genRecEnvR {P : Env md → Prop} (hP : BlockEnvPred md P) (p : BlockShape md)
    (Ms : List (TargetMajor md)) (cvGs : List (ConstantVal md)) (recCls : List Nat)
    {env : Env md} (hp : P env) (hcl : ∀ cv ∈ cvGs, cv.type.hasFvar = false) :
    P (genRecEnvR p Ms cvGs recCls env) := by
  unfold genRecEnvR
  refine pred_consBlockRecsBare hP p 0 _ env hp ?_
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  exact hcl q.1 (List.of_mem_zip hq).1

/-! ## Stage inversions -/

section Inv

variable {m : Type → Type} [Monad m] [LawfulMonad m] [MonadExcept (CheckError md) m]
  {X : ExcObs md m} {ops : CheckerOps md m} {J : Judgements md}
  {W : Env md → Nat → Expr md → Expr md → Prop} {P : Env md → Prop}

theorem targetLevelsEquiv_true :
    ∀ {us vs : List Level}, (targetLevelsEquiv us vs : m Bool) = X.ok true →
      Forall₂ (fun u v => Level.isEquiv u v = some true) us vs
  | [], [], _ => .nil
  | u :: us, v :: vs, h => by
    simp only [targetLevelsEquiv] at h
    obtain ⟨b, hb, h⟩ := X.bind_ok h
    have hb' := X.liftFueled_ok hb
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact absurd (X.pure_ok h) Bool.false_ne_true
    | true =>
      simp only [↓reduceIte] at h
      exact .cons hb' (targetLevelsEquiv_true h)
  | [], _ :: _, h | _ :: _, [], h => by
    simp only [targetLevelsEquiv] at h
    exact absurd (X.pure_ok h) Bool.false_ne_true

theorem targetParamsDefEq_true (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {p : BlockShape md} {formerTys : List (Expr md)} {dep : Nat} :
    ∀ {xs ys : List (Expr md)}, targetParamsDefEq ops env p formerTys dep xs ys = X.ok true →
      Forall₂ (fun x y => J.defeq env (dep + p.k)
        (targetAbs p.memberNames (p.lps.map .param) (targetHoles formerTys dep) x)
        (targetAbs p.memberNames (p.lps.map .param) (targetHoles formerTys dep) y)) xs ys
  | [], [], _ => .nil
  | x :: xs, y :: ys, h => by
    simp only [targetParamsDefEq] at h
    obtain ⟨b, hb, h⟩ := X.bind_ok h
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact absurd (X.pure_ok h) Bool.false_ne_true
    | true =>
      simp only [↓reduceIte] at h
      have hd := hO.defeq env _ _ _ hP hb
      rw [targetAbsMemo_eq, targetAbsMemo_eq] at hd
      exact .cons hd (targetParamsDefEq_true hO hP h)
  | [], _ :: _, h | _ :: _, [], h => by
    simp only [targetParamsDefEq] at h
    exact absurd (X.pure_ok h) Bool.false_ne_true

theorem targetClassMatch_true (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {p : BlockShape md} {formerTys pfvs : List (Expr md)} {lvls₁ : List Level}
    {ds₁ : List (Expr md)} {lvls₂ : List Level} {ds₂ : List (Expr md)}
    (h : targetClassMatch ops env p formerTys pfvs lvls₁ ds₁ lvls₂ ds₂ = X.ok true) :
    ClassMatchJ J env p formerTys pfvs lvls₁ ds₁ lvls₂ ds₂ := by
  unfold targetClassMatch at h
  obtain ⟨b, hb, h⟩ := X.bind_ok h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact absurd (X.pure_ok h) Bool.false_ne_true
  | true =>
    simp only [↓reduceIte] at h
    exact ⟨targetLevelsEquiv_true hb, targetParamsDefEq_true hO hP h⟩

theorem targetMajorNfs_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {p : BlockShape md} {formerTys pfvs : List (Expr md)} {lvls : List Level}
    {ds : List (Expr md)} {ctors : List (ConstantVal md × Nat)} :
    ∀ {tbl es : List (NestCtorNf md)},
      targetMajorNfs ops env p formerTys pfvs lvls ds ctors tbl = X.ok es →
      ∀ e ∈ es, e ∈ tbl ∧ ctors.any (·.1.name == e.ctor) = true ∧
        ClassMatchJ J env p formerTys pfvs lvls ds e.lvls e.ds
  | [], es, h => by
    simp only [targetMajorNfs] at h
    obtain rfl := X.pure_ok h
    exact fun _ he => nomatch he
  | e :: tbl, es, h => by
    simp only [targetMajorNfs] at h
    have hstep : ∃ (hit : Bool) (rest : List (NestCtorNf md)),
        targetMajorNfs ops env p formerTys pfvs lvls ds ctors tbl = X.ok rest ∧
        es = (if hit = true then e :: rest else rest) ∧
        (hit = true → ctors.any (·.1.name == e.ctor) = true ∧
          ClassMatchJ J env p formerTys pfvs lvls ds e.lvls e.ds) := by
      by_cases hany : ctors.any (·.1.name == e.ctor) = true
      · simp only [hany, ↓reduceIte] at h
        obtain ⟨hit, hhit, h⟩ := X.bind_ok h
        obtain ⟨rest, hrest, h⟩ := X.bind_ok h
        refine ⟨hit, rest, hrest, (X.pure_ok h).symm, fun hh => ?_⟩
        subst hh
        exact ⟨hany, targetClassMatch_true hO hP hhit⟩
      · simp only [hany, ↓reduceIte, Bool.false_eq_true] at h
        obtain ⟨hit, hhit, h⟩ := X.bind_ok h
        obtain rfl := X.pure_ok hhit
        obtain ⟨rest, hrest, h⟩ := X.bind_ok h
        exact ⟨false, rest, hrest, (X.pure_ok h).symm, fun hh => nomatch hh⟩
    obtain ⟨hit, rest, hrest, rfl, hhit⟩ := hstep
    have ih := targetMajorNfs_inv hO hP hrest
    intro e' he'
    cases hit with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at he'
      obtain ⟨a, b, c⟩ := ih e' he'
      exact ⟨List.mem_cons_of_mem _ a, b, c⟩
    | true =>
      simp only [↓reduceIte] at he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨List.mem_cons_self, hhit rfl⟩
      · obtain ⟨a, b, c⟩ := ih e' he'
        exact ⟨List.mem_cons_of_mem _ a, b, c⟩

theorem targetLevelsEquiv_refl :
    ∀ (ls : List Level), (targetLevelsEquiv ls ls : m Bool) = X.ok true
  | [] => X.pure_eq true
  | l :: ls => by
    simp only [targetLevelsEquiv]
    have hlv : Level.isEquiv l l = some true := by
      unfold Level.isEquiv
      simp only [beq_self_eq_true, ↓reduceIte, pure]
    rw [hlv]
    simp only [liftFueled, pure_bind, ↓reduceIte]
    exact targetLevelsEquiv_refl ls

theorem targetParamsDefEq_ne_false_of_abs_eq (hO : OpsPackW X ops J W P) {env : Env md}
    (hP : P env) {p : BlockShape md} {formerTys : List (Expr md)} {dep : Nat} :
    ∀ {xs ys : List (Expr md)},
      xs.map (targetAbsMemo p.memberNames (p.lps.map .param) (targetHoles formerTys dep)) =
        ys.map (targetAbsMemo p.memberNames (p.lps.map .param) (targetHoles formerTys dep)) →
      targetParamsDefEq ops env p formerTys dep xs ys ≠ X.ok false
  | [], [], _ => fun h => Bool.false_ne_true (X.ok_inj ((X.pure_eq true).symm.trans h)).symm
  | _ :: _, [], heq => nomatch heq
  | [], _ :: _, heq => nomatch heq
  | x :: xs, y :: ys, heq => by
    simp only [List.map_cons, List.cons.injEq] at heq
    obtain ⟨hxy, hrest⟩ := heq
    intro h
    unfold targetParamsDefEq at h
    obtain ⟨b, hb, h⟩ := X.bind_ok h
    rw [hxy] at hb
    cases b with
    | false => exact hO.defeqRefl env (dep + p.k) _ hP hb
    | true =>
      simp only [↓reduceIte] at h
      exact targetParamsDefEq_ne_false_of_abs_eq hO hP hrest h

theorem targetClassMatch_ne_false_of_abs_eq (hO : OpsPackW X ops J W P) {env : Env md}
    (hP : P env) {p : BlockShape md} {formerTys pfvs : List (Expr md)}
    {lvls : List Level} {ds₁ ds₂ : List (Expr md)}
    (heq : ds₁.map (targetAbsMemo p.memberNames (p.lps.map .param)
        (targetHoles formerTys pfvs.length)) =
      (ds₂.map (targetCanonParams pfvs)).map (targetAbsMemo p.memberNames (p.lps.map .param)
        (targetHoles formerTys pfvs.length))) :
    targetClassMatch ops env p formerTys pfvs lvls ds₁ lvls ds₂ ≠ X.ok false := by
  intro h
  unfold targetClassMatch at h
  obtain ⟨b, hb, h⟩ := X.bind_ok h
  have hbt : b = true := X.ok_inj (hb.symm.trans (targetLevelsEquiv_refl lvls))
  subst hbt
  simp only [↓reduceIte] at h
  exact targetParamsDefEq_ne_false_of_abs_eq hO hP heq h

theorem targetMajorNfs_mem_of_ne_false {env : Env md} {p : BlockShape md}
    {formerTys pfvs : List (Expr md)} {lvls : List Level} {ds : List (Expr md)}
    {ctors : List (ConstantVal md × Nat)} :
    ∀ {tbl es : List (NestCtorNf md)},
      targetMajorNfs ops env p formerTys pfvs lvls ds ctors tbl = X.ok es →
      ∀ e ∈ tbl, ctors.any (·.1.name == e.ctor) = true →
        targetClassMatch ops env p formerTys pfvs lvls ds e.lvls e.ds ≠ X.ok false →
        e ∈ es
  | [], _, _, _, he, _, _ => nomatch he
  | e₀ :: rest, es, h, e, he, hct, hne => by
    simp only [targetMajorNfs] at h
    by_cases hany : ctors.any (·.1.name == e₀.ctor) = true
    · simp only [hany, ↓reduceIte] at h
      obtain ⟨hit, hhit, h⟩ := X.bind_ok h
      obtain ⟨es', hrest, h⟩ := X.bind_ok h
      obtain rfl := (X.pure_ok h).symm
      rcases List.mem_cons.mp he with rfl | he'
      · cases hit with
        | false => exact absurd hhit hne
        | true => simp only [↓reduceIte]; exact List.mem_cons_self
      · have ih := targetMajorNfs_mem_of_ne_false hrest e he' hct hne
        cases hit with
        | false => exact ih
        | true => simp only [↓reduceIte]; exact List.mem_cons_of_mem _ ih
    · simp only [hany, ↓reduceIte, Bool.false_eq_true] at h
      obtain ⟨hit, hhit, h⟩ := X.bind_ok h
      obtain rfl := X.pure_ok hhit
      obtain ⟨es', hrest, h⟩ := X.bind_ok h
      obtain rfl := (X.pure_ok h).symm
      rcases List.mem_cons.mp he with rfl | he'
      · exact absurd hct hany
      · exact targetMajorNfs_mem_of_ne_false hrest e he' hct hne

theorem classesNfs_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {p : BlockShape md} {formerTys : List (Expr md)} {tbl : List (NestCtorNf md)} :
    ∀ {Ms Ms' : List (TargetMajor md)}, classesNfs ops env p formerTys tbl Ms = X.ok Ms' →
      Ms'.length = Ms.length ∧
      (∀ (c : Nat) (M M' : TargetMajor md), Ms[c]? = some M → Ms'[c]? = some M' →
        M' = { M with nfs := M'.nfs } ∧
        (∀ e ∈ M'.nfs, e ∈ tbl ∧ M.ctors.any (·.1.name == e.ctor) = true ∧
          ClassMatchJ J env p formerTys M.pfvs M.lvls M.ds e.lvls e.ds) ∧
        (∀ e ∈ tbl, M.ctors.any (·.1.name == e.ctor) = true →
          e.lvls = M.lvls →
          M.ds.map (targetAbsMemo p.memberNames (p.lps.map .param)
              (targetHoles formerTys M.pfvs.length)) =
            (e.ds.map (targetCanonParams M.pfvs)).map (targetAbsMemo p.memberNames (p.lps.map .param)
              (targetHoles formerTys M.pfvs.length)) →
          e ∈ M'.nfs)) ∧
      (∀ (c : Nat) (M' : TargetMajor md), Ms'[c]? = some M' →
        ∀ e ∈ tbl, M'.ctors.any (·.1.name == e.ctor) = true →
          targetClassMatch ops env p formerTys M'.pfvs M'.lvls M'.ds e.lvls e.ds = X.ok true →
          e ∈ M'.nfs)
  | [], Ms', h => by
    simp only [classesNfs] at h
    obtain rfl := X.pure_ok h
    exact ⟨rfl, (fun _ _ _ hM => nomatch hM), fun _ _ hM => nomatch hM⟩
  | M :: Ms, Ms', h => by
    simp only [classesNfs] at h
    obtain ⟨es, hes, h⟩ := X.bind_ok h
    obtain ⟨rest, hrest, h⟩ := X.bind_ok h
    obtain rfl := X.pure_ok h
    obtain ⟨hlen, hall, hmatchR⟩ := classesNfs_inv hO hP hrest
    refine ⟨by simp [hlen], fun c M1 M2 h1 h2 => ?_, fun c M2 h2 => ?_⟩
    · cases c with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
        subst h1; subst h2
        exact ⟨rfl, targetMajorNfs_inv hO hP hes, fun e he hct hlv habs =>
          targetMajorNfs_mem_of_ne_false hes e he hct
            (hlv ▸ targetClassMatch_ne_false_of_abs_eq hO hP habs)⟩
      | succ c => exact hall c M1 M2 h1 h2
    · cases c with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h2
        subst h2
        intro e he hct hm
        exact targetMajorNfs_mem_of_ne_false hes e he hct
          (fun hf => Bool.false_ne_true (X.ok_inj (hm.symm.trans hf)).symm)
      | succ c => exact hmatchR c M2 h2

theorem classMinorSlot_inv {rd : ClassRead md} {c : Nat} {C : Key md} {s : Nat}
    {ihs : List (Nat × Nat)} (h : (classMinorSlot rd c C : m (Nat × List (Nat × Nat))) = X.ok (s, ihs)) :
    MinorSlotR rd c C s ihs := by
  unfold classMinorSlot at h
  dsimp only at h
  split at h
  · rename_i x hx
    obtain rfl := X.pure_ok h
    obtain ⟨⟨s0, hs0, hf0⟩, huniq⟩ := gr_filterMap_singleton hx
    have hslot : rd.slots[s0]? = some (.minor c C ihs) ∧ s0 = s := by
      cases hsl : rd.slots[s0]? with
      | none => simp only [hsl] at hf0; exact nomatch hf0
      | some sl =>
        cases sl with
        | motive _ => simp only [hsl] at hf0; exact nomatch hf0
        | minor c' C' ihs' =>
          simp only [hsl] at hf0
          by_cases hcC : (c' == c && C' == C) = true
          · simp only [hcC, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf0
            obtain ⟨rfl, rfl⟩ := hf0
            obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hcC
            rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2]
            exact ⟨rfl, rfl⟩
          · simp only [hcC, ↓reduceIte, Bool.false_eq_true] at hf0; exact nomatch hf0
    obtain ⟨hsl, rfl⟩ := hslot
    refine ⟨hsl, fun s' c' C' ihs' hs' hc hC => ?_⟩
    subst hc; subst hC
    have hlt : s' < rd.slots.length := by
      rcases Nat.lt_or_ge s' rd.slots.length with hlt | hge
      · exact hlt
      · rw [List.getElem?_eq_none hge] at hs'; exact nomatch hs'
    refine huniq s' (List.mem_range.mpr hlt) s0 hs0 ?_ ?_
    · simp [hs']
    · rw [hf0]; rfl
  · exact absurd h (X.throw_ne _ _)

theorem classFieldsOf_inv {p : BlockShape md} {params : List (Expr md)}
    {auxList : List (AuxClassEntry md)} {C : Key md} {ihs : List (Nat × Nat)} :
    ∀ {i : Nat} {fvs : List (Expr md)} {kinds : List ClassField},
      (classFieldsOf p params auxList C ihs i fvs : m (List ClassField)) = X.ok kinds →
      kinds.length = fvs.length ∧
      ∀ (j : Nat) (fv : Expr md) (k : ClassField), fvs[j]? = some fv → kinds[j]? = some k →
        FieldKindR p params auxList ihs (i + j) fv k
  | _, [], kinds, h => by
    simp only [classFieldsOf] at h
    obtain rfl := X.pure_ok h
    exact ⟨rfl, fun _ _ _ hf => nomatch hf⟩
  | i, fv :: fvs, kinds, h => by
    simp only [classFieldsOf] at h
    rcases hpb : fv.fvarTypeD.piBinders with ⟨tele, leaf⟩
    simp only [hpb] at h
    have hstep : ∃ (k : ClassField) (rest : List ClassField),
        (classFieldsOf p params auxList C ihs (i + 1) fvs : m (List ClassField)) = X.ok rest ∧
        kinds = k :: rest ∧ FieldKindR p params auxList ihs i fv k := by
      by_cases hocc : fv.fvarTypeD.nestOccMemo p.memberNames 0 0 = true
      · simp only [hocc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hfn : leaf.getAppFn with
        | const I us =>
          simp only [hfn] at h
          obtain ⟨t, ht, h⟩ := X.bind_ok h
          have ht' := X.unwrapOr_ok ht
          by_cases hhits : (ihs.filter (·.1 == i) == [(i, t)]) = true
          · simp only [hhits, ↓reduceIte] at h
            obtain ⟨k, hk, h⟩ := X.bind_ok h
            obtain rfl := X.pure_ok hk
            obtain ⟨rest, hrest, h⟩ := X.bind_ok h
            obtain rfl := X.pure_ok h
            refine ⟨_, rest, hrest, rfl, Or.inr ⟨hocc, I, us, t, ?_, ?_, hhits, ?_⟩⟩
            · rw [hpb]; exact hfn
            · rw [hpb]; exact ht'
            · rw [hpb]
          · simp only [hhits, Bool.false_eq_true, ↓reduceIte] at h
            gr_throw h
        | _ => simp only [hfn] at h; gr_throw h
      · have hocc' := not_eq_true_eq_false hocc
        simp only [hocc', Bool.not_false, ↓reduceIte] at h
        by_cases hh : (ihs.filter (·.1 == i)).isEmpty = true
        · simp only [hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨k, hk, h⟩ := X.bind_ok h
          obtain rfl := X.pure_ok hk
          obtain ⟨rest, hrest, h⟩ := X.bind_ok h
          obtain rfl := X.pure_ok h
          exact ⟨_, rest, hrest, rfl, Or.inl ⟨hocc', hh, rfl⟩⟩
        · have hh' := not_eq_true_eq_false hh
          simp only [hh', Bool.not_false, ↓reduceIte] at h
          gr_throw h
    obtain ⟨k, rest, hrest, rfl, hkind⟩ := hstep
    obtain ⟨hlen, hall⟩ := classFieldsOf_inv hrest
    refine ⟨by simp [hlen], fun j fv' k' h1 h2 => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1; subst h2
      exact hkind
    | succ j =>
      rw [show i + (j + 1) = i + 1 + j by omega]
      exact hall j fv' k' h1 h2

theorem targetK53_true (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {p : BlockShape md} {formerTys : List (Expr md)} {tbl : List (NestCtorNf md)}
    {Ms : List (TargetMajor md)} {Mc : TargetMajor md} {tele : List (Expr md × BinderMeta)}
    {majDom f : Expr md}
    (hNfs : ∀ (t : Nat) (Mt : TargetMajor md), Ms[t]? = some Mt →
      ∀ e' ∈ tbl, Mt.ctors.any (·.1.name == e'.ctor) = true →
        targetClassMatch ops env p formerTys Mt.pfvs Mt.lvls Mt.ds e'.lvls e'.ds = X.ok true →
        e' ∈ Mt.nfs)
    (h : targetK53 ops env p formerTys Mc tele majDom f = X.ok true) :
    K53J J env p formerTys tbl Ms Mc tele majDom f := by
  unfold targetK53 at h
  cases hs : f.stripPis tele.length with
  | none => simp only [hs] at h; exact absurd (X.pure_ok h) Bool.false_ne_true
  | some q =>
    obtain ⟨teleW, leafW⟩ := q
    simp only [hs] at h
    split at h
    · exact absurd (X.pure_ok h) Bool.false_ne_true
    · rename_i hne
      cases h1 : leafW.getAppFn with
      | const I' us' =>
        cases h2 : majDom.getAppFn with
        | const I us =>
          simp only [h1, h2] at h
          split at h
          · rename_i hc
            refine ⟨teleW, leafW, I', us', I, us, hs, not_eq_true_eq_false hne, h1, h2, hc,
              targetClassMatch_true hO hP h, fun M' hM' hpf hlvM hdsM e' he' hct hlv hds => ?_⟩
            obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp hM'
            exact hNfs t M' ht e' he' hct (by rw [hpf, hlvM, hdsM, hlv, hds]; exact h)
          · exact absurd (X.pure_ok h) Bool.false_ne_true
        | _ => simp only [h1, h2] at h; exact absurd (X.pure_ok h) Bool.false_ne_true
      | _ => simp only [h1] at h; exact absurd (X.pure_ok h) Bool.false_ne_true

theorem classFieldsAgree_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {p : BlockShape md} {formerTys : List (Expr md)} {tbl : List (NestCtorNf md)}
    {Ms : List (TargetMajor md)} {fvs : List (Expr md)} {C : Key md} {E : List (NestCtorNf md)}
    (hNfs : ∀ (t : Nat) (Mt : TargetMajor md), Ms[t]? = some Mt →
      ∀ e' ∈ tbl, Mt.ctors.any (·.1.name == e'.ctor) = true →
        targetClassMatch ops env p formerTys Mt.pfvs Mt.lvls Mt.ds e'.lvls e'.ds = X.ok true →
        e' ∈ Mt.nfs) :
    ∀ {i : Nat} {ks : List ClassField},
      classFieldsAgree ops env p formerTys Ms fvs C E i ks = X.ok () →
      ∀ (j t tl : Nat), ks[j]? = some (.recursive t tl) →
        classLeafAt (Ms.getD t default) (fvs.getD (i + j) default).fvarTypeD.piBinders.2 = true ∧
        ∀ e ∈ E, ∃ ws : List (Expr md), targetPiDomsWith fvs e.ty = some ws ∧
          K53J J env p formerTys tbl Ms (Ms.getD t default)
            (fvs.getD (i + j) default).fvarTypeD.piBinders.1
            (fvs.getD (i + j) default).fvarTypeD.piBinders.2 (ws.getD (i + j) default)
  | _, [], _ => fun _ _ _ hk => nomatch hk
  | i, .ordinary :: ks, h => by
    simp only [classFieldsAgree] at h
    have ih := classFieldsAgree_inv hO hP hNfs h
    intro j t tl hk
    cases j with
    | zero => simp at hk
    | succ j =>
      rw [show i + (j + 1) = i + 1 + j by omega]
      exact ih j t tl hk
  | i, .recursive t0 tl0 :: ks, h => by
    simp only [classFieldsAgree] at h
    rcases hpb : (fvs.getD i default).fvarTypeD.piBinders with ⟨tele, majDom⟩
    simp only [hpb] at h
    split at h
    · rename_i hleaf
      obtain ⟨u, hfor, h⟩ := X.bind_ok h
      have hE : ∀ e ∈ E, ∃ ws : List (Expr md), targetPiDomsWith fvs e.ty = some ws ∧
          K53J J env p formerTys tbl Ms (Ms.getD t0 default) tele majDom (ws.getD i default) := by
        refine gr_forIn_ok ?_ hfor
        intro a s hs
        obtain ⟨ws, hws, hs⟩ := X.bind_ok hs
        obtain ⟨b, hb, hs⟩ := X.bind_ok hs
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hs
          exact absurd hs (X.throw_bind_ne _ _ _)
        | true =>
          simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, pure_bind] at hs
          exact ⟨(X.pure_ok hs).symm, ws, X.unwrapOr_ok hws, targetK53_true hO hP hNfs hb⟩
      have ih := classFieldsAgree_inv hO hP hNfs h
      intro j t tl hk
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, ClassField.recursive.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        simp only [Nat.add_zero, hpb]
        exact ⟨hleaf, hE⟩
      | succ j =>
        rw [show i + (j + 1) = i + 1 + j by omega]
        exact ih j t tl hk
    · exact absurd h (X.throw_bind_ne _ _ _)

theorem classCtorOf_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {p : BlockShape md} {params : List (Expr md)} {auxList : List (AuxClassEntry md)}
    {formerTys : List (Expr md)} {tbl : List (NestCtorNf md)} {rd : ClassRead md}
    {Ms : List (TargetMajor md)} {c : Nat} {cA : ConstantVal md × Nat} {x : ClassCtor md}
    (hNfs : ∀ (t : Nat) (Mt : TargetMajor md), Ms[t]? = some Mt →
      ∀ e' ∈ tbl, Mt.ctors.any (·.1.name == e'.ctor) = true →
        targetClassMatch ops env p formerTys Mt.pfvs Mt.lvls Mt.ds e'.lvls e'.ds = X.ok true →
        e' ∈ Mt.nfs)
    (h : classCtorOf ops env p params auxList formerTys rd Ms c cA = X.ok x) :
    ClassCtorJ J env p params auxList formerTys tbl rd Ms c cA x := by
  unfold classCtorOf at h
  obtain ⟨⟨s, ihs⟩, hms, h⟩ := X.bind_ok h
  have hslot := classMinorSlot_inv hms
  dsimp only at h
  obtain ⟨e0, he0, h⟩ := X.bind_ok h
  have he0' := X.unwrapOr_ok he0
  obtain ⟨⟨fvs, body⟩, hop, h⟩ := X.bind_ok h
  have hop' := X.unwrapOr_ok hop
  dsimp only at h
  obtain ⟨kinds, hk, h⟩ := X.bind_ok h
  obtain ⟨hklen, hkall⟩ := classFieldsOf_inv hk
  split at h
  · rename_i hn
    obtain ⟨u, hag, h⟩ := X.bind_ok h
    obtain ⟨tyD, htyD, h⟩ := X.bind_ok h
    obtain rfl := X.pure_ok h
    cases hE : (Ms.getD c default).nfs.filter (·.ctor == cA.1.name) with
    | nil => rw [hE] at he0'; exact nomatch he0'
    | cons e0' rest =>
      rw [hE] at he0'
      simp only [List.head?_cons, Option.some.injEq] at he0'
      subst he0'
      rw [hE] at hag
      refine ⟨s, ihs, e0', rest, fvs, body, hslot, hE, hop', hklen, ?_,
        gr_len_isRec hn (fun _ _ => rfl) rfl, ?_, X.unwrapOr_ok htyD, rfl, rfl, rfl⟩
      · intro i fv k h1 h2
        have := hkall i fv k h1 h2
        rw [Nat.zero_add] at this
        exact this
      · intro i t tl hki
        have := classFieldsAgree_inv hO hP hNfs hag i t tl hki
        rw [Nat.zero_add] at this
        exact this
  · exact absurd h (X.throw_bind_ne _ _ _)

theorem classCtorsOf_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {p : BlockShape md} {params : List (Expr md)} {auxList : List (AuxClassEntry md)}
    {formerTys : List (Expr md)} {tbl : List (NestCtorNf md)} {rd : ClassRead md}
    {Ms : List (TargetMajor md)} {c : Nat}
    (hNfs : ∀ (t : Nat) (Mt : TargetMajor md), Ms[t]? = some Mt →
      ∀ e' ∈ tbl, Mt.ctors.any (·.1.name == e'.ctor) = true →
        targetClassMatch ops env p formerTys Mt.pfvs Mt.lvls Mt.ds e'.lvls e'.ds = X.ok true →
        e' ∈ Mt.nfs) :
    ∀ {cs : List (ConstantVal md × Nat)} {xs : List (ClassCtor md)},
      classCtorsOf ops env p params auxList formerTys rd Ms c cs = X.ok xs →
      xs.length = cs.length ∧
      ∀ (j : Nat) (cA : ConstantVal md × Nat) (x : ClassCtor md), cs[j]? = some cA →
        xs[j]? = some x → ClassCtorJ J env p params auxList formerTys tbl rd Ms c cA x
  | [], xs, h => by
    simp only [classCtorsOf] at h
    obtain rfl := X.pure_ok h
    exact ⟨rfl, fun _ _ _ hc => nomatch hc⟩
  | cA :: cs, xs, h => by
    simp only [classCtorsOf] at h
    obtain ⟨x, hx, h⟩ := X.bind_ok h
    obtain ⟨rest, hrest, h⟩ := X.bind_ok h
    obtain rfl := X.pure_ok h
    obtain ⟨hlen, hall⟩ := classCtorsOf_inv hO hP hNfs hrest
    refine ⟨by simp [hlen], fun j cA' x' h1 h2 => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1; subst h2
      exact classCtorOf_inv hO hP hNfs hx
    | succ j => exact hall j cA' x' h1 h2

theorem classesCtors_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {p : BlockShape md} {params : List (Expr md)} {auxList : List (AuxClassEntry md)}
    {formerTys : List (Expr md)} {tbl : List (NestCtorNf md)} {rd : ClassRead md}
    {Ms : List (TargetMajor md)}
    (hNfs : ∀ (t : Nat) (Mt : TargetMajor md), Ms[t]? = some Mt →
      ∀ e' ∈ tbl, Mt.ctors.any (·.1.name == e'.ctor) = true →
        targetClassMatch ops env p formerTys Mt.pfvs Mt.lvls Mt.ds e'.lvls e'.ds = X.ok true →
        e' ∈ Mt.nfs) :
    ∀ {c : Nat} {MsSub : List (TargetMajor md)} {xss : List (List (ClassCtor md))},
      classesCtors ops env p params auxList formerTys rd Ms c MsSub = X.ok xss →
      xss.length = MsSub.length ∧
      ∀ (i : Nat) (M : TargetMajor md) (xs : List (ClassCtor md)),
        MsSub[i]? = some M → xss[i]? = some xs →
        xs.length = M.ctors.length ∧
        ∀ (j : Nat) (cA : ConstantVal md × Nat) (x : ClassCtor md),
          M.ctors[j]? = some cA → xs[j]? = some x →
          ClassCtorJ J env p params auxList formerTys tbl rd Ms (c + i) cA x
  | _, [], xss, h => by
    simp only [classesCtors] at h
    obtain rfl := X.pure_ok h
    exact ⟨rfl, fun _ _ _ hM => nomatch hM⟩
  | c, M :: rest, xss, h => by
    simp only [classesCtors] at h
    obtain ⟨xs, hxs, h⟩ := X.bind_ok h
    obtain ⟨xssR, hrest, h⟩ := X.bind_ok h
    obtain rfl := X.pure_ok h
    obtain ⟨hl1, hall1⟩ := classCtorsOf_inv hO hP hNfs hxs
    obtain ⟨hlR, hallR⟩ := classesCtors_inv hO hP hNfs hrest
    refine ⟨by simp [hlR], fun i M' xs' h1 h2 => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1; subst h2
      exact ⟨hl1, hall1⟩
    | succ i =>
      rw [show c + (i + 1) = c + 1 + i by omega]
      exact hallR i M' xs' h1 h2

theorem classFormerTy_inv {env : Env md} {cvTas : List (ConstantVal md)} {M : TargetMajor md}
    {fT : Expr md} (h : (classFormerTy (mkFEnv env) cvTas M : m (Expr md)) = X.ok fT) :
    ClassFormerTyR env cvTas M fT := by
  unfold classFormerTy at h
  cases hm : M.member with
  | some t => simp only [hm] at h; exact Or.inl ⟨t, hm, (X.pure_ok h).symm⟩
  | none =>
    simp only [hm, mkFEnv_find?] at h
    cases hf : env.find? M.ind with
    | none => simp only [hf] at h; exact absurd h (X.throw_ne _ _)
    | some ci =>
      cases ci with
      | indInfo cv caps =>
        simp only [hf] at h
        exact Or.inr ⟨hm, cv, caps, hf, (X.pure_ok h).symm⟩
      | _ => simp only [hf] at h; exact absurd h (X.throw_ne _ _)

theorem classStreamRecs_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env) :
    ∀ {rcs : List (RecShape md)} {cvs : List (ConstantVal md)},
      classStreamRecs ops (mkFEnv env) rcs = X.ok cvs →
      cvs.length = rcs.length ∧
      ∀ (i : Nat) (rc : RecShape md) (cvRi : ConstantVal md), rcs[i]? = some rc →
        cvs[i]? = some cvRi → ConstantValCheckJ J env rc.cvR cvRi
  | [], cvs, h => by
    simp only [classStreamRecs] at h
    obtain rfl := X.pure_ok h
    exact ⟨rfl, fun _ _ _ hr => nomatch hr⟩
  | rc :: rcs, cvs, h => by
    simp only [classStreamRecs] at h
    obtain ⟨cv, hcv, h⟩ := X.bind_ok h
    obtain ⟨rest, hrest, h⟩ := X.bind_ok h
    obtain rfl := X.pure_ok h
    obtain ⟨hc, _⟩ := checkConstantValF_inv hO hP hcv
    obtain ⟨hlen, hall⟩ := classStreamRecs_inv hO hP hrest
    refine ⟨by simp [hlen], fun i rc' cv' h1 h2 => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1; subst h2
      exact hc
    | succ i => exact hall i rc' cv' h1 h2

theorem classRecTysOk_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {g : ClassGen md} {k : Nat} :
    ∀ {rcs : List (RecShape md)} {cvRis : List (ConstantVal md)} {cs : List Nat}
      {cvGs : List (ConstantVal md)},
      classRecTysOk ops (mkFEnv env) g k rcs cvRis cs = X.ok cvGs →
      cvGs.length = rcs.length ∧ cs.length = rcs.length ∧ cvRis.length = rcs.length ∧
      ∀ (i : Nat) (rc : RecShape md) (cvRi : ConstantVal md) (c : Nat) (cvG : ConstantVal md),
        rcs[i]? = some rc → cvRis[i]? = some cvRi → cs[i]? = some c → cvGs[i]? = some cvG →
        RecTyJ J env g k rc cvRi c cvG
  | [], [], [], cvGs, h => by
    simp only [classRecTysOk] at h
    obtain rfl := X.pure_ok h
    exact ⟨rfl, rfl, rfl, fun _ _ _ _ _ hr => nomatch hr⟩
  | rc :: rcs, cvRi :: cvRis, c :: cs, cvGs, h => by
    simp only [classRecTysOk] at h
    obtain ⟨cvG, hty, h⟩ := X.bind_ok h
    obtain ⟨rest, hrest, h⟩ := X.bind_ok h
    obtain rfl := X.pure_ok h
    have hone : RecTyJ J env g k rc cvRi c cvG := by
      unfold classRecTyOk at hty
      by_cases htgt : (rc.tgt == (g.cls.getD c default).member.getD k) = true
      · simp only [htgt, ↓reduceIte] at hty
        by_cases hrpmI : (rc.rP == g.nP + g.slots.length &&
            rc.mI == rc.rP + (g.cls.getD c default).nIdx) = true
        · simp only [hrpmI, ↓reduceIte] at hty
          obtain ⟨hrP, hmI⟩ := Bool.and_eq_true _ _ |>.mp hrpmI
          obtain ⟨gty, hgty, hty⟩ := X.bind_ok hty
          obtain ⟨cvG', hccv, hty⟩ := X.bind_ok hty
          have hdiv : (cvG'.type = gty ∨ exprEqPW gty cvG'.type = true) ∧
              J.defeq env 0 cvRi.type cvG'.type ∧ cvG' = cvG := by
            by_cases hEq : (cvG'.type == gty || exprEqPW gty cvG'.type) = true
            · simp only [hEq, ↓reduceIte, pure_bind] at hty
              obtain ⟨ok, hde, hty⟩ := X.bind_ok hty
              cases ok with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hty
                exact absurd hty (X.throw_bind_ne _ _ _)
              | true =>
                simp only [↓reduceIte] at hty
                have hEq' : cvG'.type = gty ∨ exprEqPW gty cvG'.type = true :=
                  (Bool.or_eq_true _ _ |>.mp hEq).imp_left beq_iff_eq.mp
                exact ⟨hEq', hO.defeq env 0 cvRi.type cvG'.type hP hde, X.pure_ok hty⟩
            · simp only [hEq, ↓reduceIte] at hty
              exact absurd hty (X.throw_bind_ne _ _ _)
          obtain ⟨hdivG, hdeR, rfl⟩ := hdiv
          obtain ⟨hcG, hfvG⟩ := checkConstantValF_inv hO hP hccv
          exact ⟨htgt, beq_iff_eq.mp hrP, beq_iff_eq.mp hmI, gty, X.unwrapOr_ok hgty, hcG, hfvG,
            hdivG, hdeR⟩
        · simp only [hrpmI, Bool.false_eq_true, ↓reduceIte] at hty
          gr_throw hty
      · simp only [htgt, Bool.false_eq_true, ↓reduceIte] at hty
        gr_throw hty
    obtain ⟨hl1, hl2, hl3, hall⟩ := classRecTysOk_inv hO hP hrest
    refine ⟨by simp [hl1], by simp [hl2], by simp [hl3],
      fun i rc' cvRi' c' cvG' h1 h2 h3 h4 => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2 h3 h4
      subst h1; subst h2; subst h3; subst h4
      exact hone
    | succ i => exact hall i rc' cvRi' c' cvG' h1 h2 h3 h4
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h
  | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h => by
    simp only [classRecTysOk] at h
    exact absurd h (X.throw_ne _ _)

theorem classRuleOk_inv (hO : OpsPackW X ops J W P) {env envR : Env md} (hPR : P envR)
    {cvR : ConstantVal md} {pw : PropWhen} {n : Nat} {gen rhs : Expr md}
    (h : classRuleOk ops StructWalkers.plain (mkFEnv env) (mkFEnv envR) cvR pw n gen = X.ok rhs) :
    gen.looseBVarsBounded 0 = true ∧ gen.hasFvar = false ∧
    J.annot envR 0 gen rhs ∧
    rhs.hasFvar = false ∧
    rhs.allLevelParamsDefined cvR.levelParams = true ∧
    rhs.constsResolve envR = true ∧
    (∃ ty, J.infer envR 0 rhs ty) ∧
    (∃ (rbs : List (Expr md × BinderMeta)) (rbody : Expr md),
      rhs.stripLams n = some (rbs, rbody) ∧
      (∀ b ∈ rbs, b.1.constsResolve env = true) ∧
      (∀ b ∈ rbs, (b.2.pw == pw) = true)) ∧
    (rhs = gen ∨ exprEqPW gen rhs = true) := by
  unfold classRuleOk at h
  simp only [StructWalkers.plain, constsResolveF_eq, mkFEnv_env] at h
  by_cases hcl : (gen.looseBVarsBounded 0 && !gen.hasFvar) = true
  case neg => simp only [hcl, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hcl, ↓reduceIte] at h
  obtain ⟨hlb, hnfv⟩ := Bool.and_eq_true _ _ |>.mp hcl
  have hfvF := bang_eq_true_eq_false hnfv
  obtain ⟨genA, hann, h⟩ := X.bind_ok h
  by_cases hlp : genA.allLevelParamsDefined cvR.levelParams = true
  case neg => simp only [hlp, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hlp, ↓reduceIte] at h
  by_cases hres : genA.constsResolve envR = true
  case neg => simp only [hres, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hres, ↓reduceIte] at h
  obtain ⟨ty, hinf, h⟩ := X.bind_ok h
  obtain ⟨⟨rbs, rbody⟩, hst, h⟩ := X.bind_ok h
  have hst' := X.unwrapOr_ok hst
  dsimp only at h
  by_cases hrbs : rbs.all (fun b => b.1.constsResolve env) = true
  case neg => simp only [hrbs, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hrbs, ↓reduceIte] at h
  by_cases hpw : rbs.all (fun b => b.2.pw == pw) = true
  case neg => simp only [hpw, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hpw, ↓reduceIte] at h
  by_cases hEq : (genA == gen || exprEqPW gen genA) = true
  case neg => simp only [hEq, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hEq, ↓reduceIte] at h
  obtain rfl := X.pure_ok h
  have hdivG : genA = gen ∨ exprEqPW gen genA = true :=
    (Bool.or_eq_true _ _ |>.mp hEq).imp_left beq_iff_eq.mp
  exact ⟨hlb, hfvF, hO.annot envR 0 gen genA hPR hann,
    hO.annotClosed envR gen genA hPR hann hfvF, hlp, hres,
    ⟨ty, hO.infer envR 0 genA ty hPR hinf⟩,
    ⟨rbs, rbody, hst', List.all_eq_true.mp hrbs, List.all_eq_true.mp hpw⟩, hdivG⟩

theorem classRulesOk_inv (hO : OpsPackW X ops J W P) {env envR : Env md} (hPR : P envR)
    {g : ClassGen md} {recOf : Nat → Option (Key md)} {cvR : ConstantVal md} {c : Nat} :
    ∀ {xs : List (ClassCtor md)} {rs : List (Expr md)},
      classRulesOk ops StructWalkers.plain (mkFEnv env) (mkFEnv envR) g recOf cvR
        (Level.zeronessOf g.elim) c xs = X.ok rs →
      rs.length = xs.length ∧
      ∀ (j : Nat) (x : ClassCtor md) (rhs : Expr md), xs[j]? = some x → rs[j]? = some rhs →
        GenRuleJ J env envR g recOf cvR c x rhs
  | [], rs, h => by
    simp only [classRulesOk] at h
    obtain rfl := X.pure_ok h
    exact ⟨rfl, fun _ _ _ hx => nomatch hx⟩
  | x :: xs, rs, h => by
    simp only [classRulesOk] at h
    obtain ⟨gen, hgen, h⟩ := X.bind_ok h
    obtain ⟨r, hr, h⟩ := X.bind_ok h
    obtain ⟨rest, hrest, h⟩ := X.bind_ok h
    obtain rfl := X.pure_ok h
    have hone : GenRuleJ J env envR g recOf cvR c x r := by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := classRuleOk_inv hO hPR hr
      exact ⟨gen, X.unwrapOr_ok hgen, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
    obtain ⟨hlen, hall⟩ := classRulesOk_inv hO hPR hrest
    refine ⟨by simp [hlen], fun j x' r' h1 h2 => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1; subst h2
      exact hone
    | succ j => exact hall j x' r' h1 h2

theorem classRecsRulesOk_inv (hO : OpsPackW X ops J W P) {env envR : Env md} (hPR : P envR)
    {g : ClassGen md} {recOf : Nat → Option (Key md)} :
    ∀ {cvGs : List (ConstantVal md)} {cs : List Nat}
      {out : List (ConstantVal md × TargetMajor md × List (Expr md))},
      classRecsRulesOk ops StructWalkers.plain (mkFEnv env) (mkFEnv envR) g recOf
        (Level.zeronessOf g.elim) cvGs cs = X.ok out →
      out.length = min cvGs.length cs.length ∧
      ∀ (i : Nat) (cvG : ConstantVal md) (c : Nat)
        (entry : ConstantVal md × TargetMajor md × List (Expr md)),
        cvGs[i]? = some cvG → cs[i]? = some c → out[i]? = some entry →
        entry.1 = cvG ∧ entry.2.1 = g.cls.getD c default ∧
        entry.2.2.length = (g.ctors.getD c []).length ∧
        ∀ (j : Nat) (x : ClassCtor md) (rhs : Expr md),
          (g.ctors.getD c [])[j]? = some x → entry.2.2[j]? = some rhs →
          GenRuleJ J env envR g recOf cvG c x rhs
  | [], cs, out, h => by
    simp only [classRecsRulesOk] at h
    obtain rfl := X.pure_ok h
    exact ⟨by simp, fun _ _ _ _ h1 => nomatch h1⟩
  | _ :: _, [], out, h => by
    simp only [classRecsRulesOk] at h
    obtain rfl := X.pure_ok h
    exact ⟨by simp, fun _ _ _ _ _ h2 => nomatch h2⟩
  | cvG :: cvs, c :: cs, out, h => by
    simp only [classRecsRulesOk] at h
    obtain ⟨rhss, hrhss, h⟩ := X.bind_ok h
    obtain ⟨rest, hrest, h⟩ := X.bind_ok h
    obtain rfl := X.pure_ok h
    obtain ⟨hl1, hall1⟩ := classRulesOk_inv hO hPR hrhss
    obtain ⟨hlR, hallR⟩ := classRecsRulesOk_inv hO hPR hrest
    refine ⟨by simp [hlR, Nat.succ_min_succ], fun i cvG' c' entry h1 h2 h3 => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2 h3
      subst h1; subst h2; subst h3
      exact ⟨rfl, rfl, hl1, hall1⟩
    | succ i => exact hallR i cvG' c' entry h1 h2 h3

theorem targetRecPins_inv {p : BlockShape md} {block : List (ConstantInfo md)}
    (h : (targetRecPins p block : m Unit) = X.ok ()) :
    blockRecLpsOk p = true ∧ blockRecNamesUnreserved p = true ∧
    (p.recs.map (·.cvR.name)).Nodup ∧
    ∃ (cvTs : List (ConstantVal md)) (cs : List (ConstantVal md × Nat × Nat))
      (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))),
      blockSplit block = some (cvTs, cs, rs) ∧
      (cvTs.length == p.k && rs.length == p.recs.length &&
        p.allCtors.map (·.1.name) == cs.map (·.1.name)) = true := by
  unfold targetRecPins at h
  by_cases h1 : blockRecLpsOk p = true
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : blockRecNamesUnreserved p = true
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : (p.recs.map (·.cvR.name)).Nodup
      · simp only [h3, ↓reduceIte] at h
        cases hs : blockSplit block with
        | none => simp only [hs] at h; gr_throw h
        | some q =>
          obtain ⟨cvTs, cs, rs⟩ := q
          simp only [hs] at h
          by_cases h4 : (cvTs.length == p.k && rs.length == p.recs.length &&
              p.allCtors.map (·.1.name) == cs.map (·.1.name)) = true
          · exact ⟨h1, h2, h3, cvTs, cs, rs, rfl, h4⟩
          · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
            gr_throw h
      · simp only [h3, ↓reduceIte] at h
        gr_throw h
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      gr_throw h
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    gr_throw h

/-- **`genRecCheck` inversion**: the run at `mkFEnv env` (the installer's
`consBlockCtors nP ctorsAs env₁`) gives the generated-family record, the bare
recursor environment, `P` of it, and closed generated types and rules. -/
theorem genRecCheck_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {p : BlockShape md} {nestedBit sub : Bool} {params : List (Expr md)}
    {tbl : List (NestCtorNf md)} {rd : ClassRead md} {Ms : List (TargetMajor md)}
    {auxList : List (AuxClassEntry md)} {cvTas : List (ConstantVal md)}
    {block : List (ConstantInfo md)}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))} {feR : FEnv md}
    {cvRis : List (ConstantVal md)}
    (h : genRecCheck (ShadowOps.ofOps ops) (mkFEnv env) p nestedBit sub params tbl rd Ms auxList
      cvTas block = X.ok (out, feR, cvRis)) :
    ∃ (g : ClassGen md) (cvGs : List (ConstantVal md)),
      GenRecRunJ J env p nestedBit sub params tbl rd Ms auxList cvTas block g cvGs cvRis out ∧
      feR = mkFEnv (genRecEnvR p g.cls cvGs rd.recCls env) ∧
      P (genRecEnvR p g.cls cvGs rd.recCls env) ∧
      ∀ e ∈ out, e.1.type.hasFvar = false ∧ ∀ r ∈ e.2.2, r.hasFvar = false := by
  unfold genRecCheck at h
  simp only [ShadowOps.ofOps] at h
  obtain ⟨u0, hpins, h⟩ := X.bind_ok h
  obtain ⟨hlps, hunres, hnodup, hsplit⟩ := targetRecPins_inv hpins
  obtain ⟨cvRis', hcvRis, h⟩ := X.bind_ok h
  obtain ⟨hRlen, hRall⟩ := classStreamRecs_inv hO hP hcvRis
  by_cases hk : 0 < p.k
  case neg =>
    simp only [hk, ↓reduceIte] at h
    gr_throw h
  simp only [hk, ↓reduceIte] at h
  by_cases hel : (p.large ==
      !blockElimOnlyAtZero p auxList.length (nestedBit || !auxList.isEmpty) sub) = true
  case neg =>
    simp only [hel, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hpl : p.large = true
    · simp only [hpl, ↓reduceIte] at h
      gr_throw h
    · simp only [hpl, Bool.false_eq_true, ↓reduceIte] at h
      gr_throw h
  simp only [hel, ↓reduceIte] at h
  obtain ⟨Ms', hMs', h⟩ := X.bind_ok h
  obtain ⟨hMlen, hMall, hNfsM⟩ := classesNfs_inv hO hP hMs'
  obtain ⟨ctors, hctors, h⟩ := X.bind_ok h
  obtain ⟨hClen, hCall⟩ := classesCtors_inv hO hP hNfsM hctors
  by_cases hmin : ((rd.slots.filter ClassSlot.isMinor).length == (ctors.map List.length).sum) = true
  case neg =>
    simp only [hmin, Bool.false_eq_true, ↓reduceIte] at h
    gr_throw h
  simp only [hmin, ↓reduceIte] at h
  obtain ⟨formerTysC, hfT, h⟩ := X.bind_ok h
  obtain ⟨hfTlen, hfTall⟩ := gr_mapM_ok hfT
  obtain ⟨pre, hpre, h⟩ := X.bind_ok h
  have hpre' := X.unwrapOr_ok hpre
  obtain ⟨cvGs, hcvGs, h⟩ := X.bind_ok h
  obtain ⟨hGlen, hclsLen, hRisLen, hGall⟩ := classRecTysOk_inv hO hP hcvGs
  obtain ⟨u1, hu1, h⟩ := X.bind_ok h
  rw [genRecEnvR_classFeR] at h
  obtain ⟨out', hout, h⟩ := X.bind_ok h
  obtain ⟨u2, hu2, h⟩ := X.bind_ok h
  have htup := X.pure_ok h
  simp only [Prod.mk.injEq] at htup
  obtain ⟨rfl, rfl, rfl⟩ := htup
  have hclG : ∀ cv ∈ cvGs, cv.type.hasFvar = false := by
    intro cv hcv
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hcv
    obtain ⟨rc, hrc⟩ := gr_getElem?_some_of_len hGlen.symm hi
    obtain ⟨cvRi, hcvRi⟩ := gr_getElem?_some_of_len (hRisLen.trans hGlen.symm) hi
    obtain ⟨c, hc⟩ := gr_getElem?_some_of_len (hclsLen.trans hGlen.symm) hi
    obtain ⟨_, _, _, _, _, _, hfv, _, _⟩ := hGall i rc cvRi c cv hrc hcvRi hc hi
    exact hfv
  have hPR := pred_genRecEnvR hO.pred p Ms' cvGs rd.recCls hP hclG
  obtain ⟨hOlen, hOall⟩ := classRecsRulesOk_inv hO hPR hout
  have hOlen' : out'.length = p.recs.length := by
    rw [hOlen, hGlen, hclsLen, Nat.min_self]
  refine ⟨⟨p.nP, params, Ms', formerTysC, rd.slots, ctors, structElimLevel p.elim p.large, pre⟩,
    cvGs, ?_, rfl, hPR, ?_⟩
  · exact {
      lps_ok := hlps
      names_unreserved := hunres
      names_nodup := hnodup
      split_ok := hsplit
      cvRis_len := hRlen
      cvRis_ok := hRall
      k_pos := hk
      elim_gate := hel
      cls_len := hMlen
      cls_ok := hMall
      ctors_len := hClen
      ctors_ok := fun c M xs h1 h2 => by
        have := hCall c M xs h1 h2
        rw [Nat.zero_add] at this
        exact this
      minors_count := beq_iff_eq.mp hmin
      formerTys_len := hfTlen
      formerTys_ok := fun c M fT h1 h2 => classFormerTy_inv (hfTall c M fT h1 h2)
      g_nP := rfl
      g_params := rfl
      g_slots := rfl
      g_elim := rfl
      pre_ok := hpre'
      cvGs_len := hGlen
      recCls_len := hclsLen
      recTys_ok := hGall
      out_len := hOlen'
      out_ok := hOall }
  · intro e he
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
    obtain ⟨cvG, hcvG⟩ := gr_getElem?_some_of_len (hGlen.trans hOlen'.symm) hi
    obtain ⟨c, hc⟩ := gr_getElem?_some_of_len (hclsLen.trans hOlen'.symm) hi
    obtain ⟨h1, _, h3, hrules⟩ := hOall i cvG c e hcvG hc hi
    refine ⟨h1 ▸ hclG cvG (List.mem_of_getElem? hcvG), fun r hr => ?_⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hr
    obtain ⟨x, hx⟩ := gr_getElem?_some_of_len h3.symm hj
    obtain ⟨_, _, _, _, _, hfv, _⟩ := hrules j x r hx hj
    exact hfv

end Inv

/-! ## Stage `streamRecsCheck` -/

section Stream

variable {m : Type → Type} [Monad m] [LawfulMonad m] [MonadExcept (CheckError md) m]
  {X : ExcObs md m} {ops : CheckerOps md m} {J : Judgements md}
  {W : Env md → Nat → Expr md → Expr md → Prop} {P : Env md → Prop}

/-- A unit-state `forIn` run whose every successful step yields and certifies `Q`. -/
private theorem rs_forIn_all {α : Type} {Q : α → Prop} {f : α → PUnit → m (ForInStep PUnit)}
    (hf : ∀ a s, f a PUnit.unit = X.ok s → s = .yield PUnit.unit ∧ Q a) :
    ∀ {l : List α} {b : PUnit}, forIn l PUnit.unit f = X.ok b → ∀ a ∈ l, Q a
  | [], _, _ => fun _ ha => absurd ha List.not_mem_nil
  | a :: l, b, h => by
    rw [List.forIn_cons] at h
    obtain ⟨s, hs, h⟩ := X.bind_ok h
    obtain ⟨rfl, hq⟩ := hf a s hs
    intro x hx
    cases hx with
    | head => exact hq
    | tail _ hx => exact rs_forIn_all hf h x hx

private theorem rs_rulesShape {recName : Key md} :
    ∀ {rs : List (RecRule md)} {cs : List (ConstantVal md × Nat)} {u : Unit},
      (streamRulesShape recName rs cs : m Unit) = X.ok u →
      rs.length = cs.length ∧
      ∀ (j : Nat) (r : RecRule md) (c : ConstantVal md × Nat), rs[j]? = some r → cs[j]? = some c →
        (r.ctor == c.1.name && r.nfields == c.2) = true
  | [], [], _, _ => ⟨rfl, fun _ _ _ h => by simp at h⟩
  | [], _ :: _, _, h => by unfold streamRulesShape at h; exact absurd h (X.throw_ne _ _)
  | _ :: _, [], _, h => by unfold streamRulesShape at h; exact absurd h (X.throw_ne _ _)
  | r :: rs, c :: cs, u, h => by
    unfold streamRulesShape at h
    by_cases hc : (r.ctor == c.1.name && r.nfields == c.2) = true
    case neg => simp only [hc, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
    simp only [hc, ↓reduceIte, pure_bind] at h
    obtain ⟨hl, hall⟩ := rs_rulesShape h
    refine ⟨by simp [hl], ?_⟩
    intro j r' c' h1 h2
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1 h2; exact hc
    | succ j =>
      simp only [List.getElem?_cons_succ] at h1 h2
      exact hall j r' c' h1 h2

private theorem rs_kCheck {p : BlockShape md} {auxCount : Nat} {rc : RecShape md}
    {M : TargetMajor md} {u : Unit} (h : (streamRecKCheck p auxCount rc M : m Unit) = X.ok u) :
    ∀ rl ∈ rc.rules, (rl.k && !recKExpected p auxCount M.member) = false := by
  unfold streamRecKCheck at h
  simp only at h
  obtain ⟨⟨⟩, h, -⟩ := X.bind_ok h
  refine rs_forIn_all (X := X) ?_ h
  intro a s hs
  by_cases hc : (a.k && !recKExpected p auxCount M.member) = true
  · simp only [hc, ↓reduceIte] at hs; exact absurd hs (X.throw_bind_ne _ _ _)
  · simp only [hc, ↓reduceIte] at hs
    exact ⟨(X.pure_ok hs).symm, Bool.eq_false_iff.mpr hc⟩

private theorem rs_ruleBinds {recName : Key md} {rP : Nat} {r : RecRule md} {u : Unit}
    (h : (streamRuleBinds recName rP r : m Unit) = X.ok u) :
    (r.rhs.stripLams (rP + r.nfields)).isSome = true := by
  unfold streamRuleBinds at h
  by_cases hc : (r.rhs.stripLams (rP + r.nfields)).isSome = true
  · exact hc
  · simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; exact absurd h (X.throw_ne _ _)

private theorem rs_ruleAgree (hO : OpsPackW X ops J W P) {envR : Env md} (hP : P envR)
    {recName ctorName : Key md} {lps : List LevelParam} {s g : Expr md} {u : Unit}
    (h : streamRuleAgree ops (mkFEnv envR) recName ctorName lps s g = X.ok u) :
    RuleAgreeJ J envR lps s g := by
  unfold streamRuleAgree at h
  simp only [mkFEnv_env, constsResolveF_eq] at h
  by_cases he : exprEqGeran s g = true
  · exact Or.inl he
  simp only [he, ↓reduceIte, Bool.false_eq_true] at h
  by_cases h1 : (s.looseBVarsBounded 0 && !s.hasFvar) = true
  case neg => simp only [h1, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : s.allLevelParamsDefined lps = true
  case neg => simp only [h2, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [h2, ↓reduceIte] at h
  obtain ⟨sA, hsA, h⟩ := X.bind_ok h
  by_cases h3 : sA.allLevelParamsDefined lps = true
  case neg => simp only [h3, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : sA.constsResolve envR = true
  case neg => simp only [h4, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [h4, ↓reduceIte] at h
  obtain ⟨st, hst, h⟩ := X.bind_ok h
  obtain ⟨gt, hgt, h⟩ := X.bind_ok h
  obtain ⟨b1, hb1, h⟩ := X.bind_ok h
  cases b1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  | true =>
  simp only [↓reduceIte] at h
  obtain ⟨b2, hb2, h⟩ := X.bind_ok h
  cases b2 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h; exact absurd h (X.throw_ne _ _)
  | true =>
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  exact Or.inr ⟨h1.1, h1.2, h2, sA, st, gt, hO.annot envR 0 s sA hP hsA, h3, h4,
    hO.infer envR 0 sA st hP hst, hO.infer envR 0 g gt hP hgt,
    hO.defeq envR 0 st gt hP hb1, hO.defeq envR 0 sA g hP hb2⟩

private theorem rs_rulesCheck (hO : OpsPackW X ops J W P) {envR : Env md} (hP : P envR)
    {recName : Key md} {lps : List LevelParam} {rP : Nat} :
    ∀ {rs : List (RecRule md)} {gs : List (Expr md)} {u : Unit},
      streamRulesCheck ops (mkFEnv envR) recName lps rP rs gs = X.ok u →
      rs.length = gs.length ∧
      ∀ (j : Nat) (rl : RecRule md) (gen : Expr md), rs[j]? = some rl → gs[j]? = some gen →
        (rl.rhs.stripLams (rP + rl.nfields)).isSome = true ∧ RuleAgreeJ J envR lps rl.rhs gen
  | [], [], _, _ => ⟨rfl, fun _ _ _ h => by simp at h⟩
  | [], _ :: _, _, h => by unfold streamRulesCheck at h; exact absurd h (X.throw_ne _ _)
  | _ :: _, [], _, h => by unfold streamRulesCheck at h; exact absurd h (X.throw_ne _ _)
  | r :: rs, g :: gs, u, h => by
    unfold streamRulesCheck at h
    obtain ⟨⟨⟩, hb, h⟩ := X.bind_ok h
    obtain ⟨⟨⟩, ha, h⟩ := X.bind_ok h
    obtain ⟨hl, hall⟩ := rs_rulesCheck hO hP h
    refine ⟨by simp [hl], ?_⟩
    intro j rl gen h1 h2
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1 h2
      exact ⟨rs_ruleBinds hb, rs_ruleAgree hO hP ha⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at h1 h2
      exact hall j rl gen h1 h2

private theorem rs_recCheck (hO : OpsPackW X ops J W P) {envR : Env md} (hP : P envR)
    {p : BlockShape md} {auxCount : Nat} {rc : RecShape md}
    {entry : ConstantVal md × TargetMajor md × List (Expr md)} {u : Unit}
    (h : streamRecCheck ops (mkFEnv envR) p auxCount rc entry = X.ok u) :
    rc.rules.length = entry.2.1.ctors.length ∧
    rc.rules.length = entry.2.2.length ∧
    (∀ rl ∈ rc.rules, (rl.k && !recKExpected p auxCount entry.2.1.member) = false) ∧
    ∀ (j : Nat) (rl : RecRule md) (cA : ConstantVal md × Nat) (gen : Expr md),
      rc.rules[j]? = some rl → entry.2.1.ctors[j]? = some cA → entry.2.2[j]? = some gen →
      (rl.ctor == cA.1.name && rl.nfields == cA.2) = true ∧
      (rl.rhs.stripLams (rc.rP + rl.nfields)).isSome = true ∧
      RuleAgreeJ J envR entry.1.levelParams rl.rhs gen := by
  unfold streamRecCheck at h
  obtain ⟨⟨⟩, hs, h⟩ := X.bind_ok h
  obtain ⟨⟨⟩, hk, h⟩ := X.bind_ok h
  obtain ⟨hl1, hsh⟩ := rs_rulesShape hs
  obtain ⟨hl2, hru⟩ := rs_rulesCheck hO hP h
  refine ⟨hl1, hl2, rs_kCheck hk, fun j rl cA gen h1 h2 h3 => ?_⟩
  obtain ⟨hb, ha⟩ := hru j rl gen h1 h3
  exact ⟨hsh j rl cA h1 h2, hb, ha⟩

theorem streamRecsCheck_inv (hO : OpsPackW X ops J W P) {envR : Env md} (hP : P envR)
    {p : BlockShape md} {auxCount : Nat} :
    ∀ {recs : List (RecShape md)} {out : List (ConstantVal md × TargetMajor md × List (Expr md))},
      streamRecsCheck ops (mkFEnv envR) p auxCount recs out = X.ok () →
      StreamRecsRunJ J envR p auxCount recs out
  | [], [], _ => ⟨rfl, fun _ _ _ h _ => by simp at h⟩
  | [], _ :: _, h => by unfold streamRecsCheck at h; exact absurd h (X.throw_ne _ _)
  | _ :: _, [], h => by unfold streamRecsCheck at h; exact absurd h (X.throw_ne _ _)
  | rc :: rcs, g :: gs, h => by
    unfold streamRecsCheck at h
    obtain ⟨⟨⟩, hr, h⟩ := X.bind_ok h
    have ih := streamRecsCheck_inv hO hP h
    refine ⟨by simp [ih.len_eq], ?_⟩
    intro i rc' entry h1 h2
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1 h2
      exact rs_recCheck hO hP hr
    | succ i =>
      simp only [List.getElem?_cons_succ] at h1 h2
      exact ih.recs_ok i rc' entry h1 h2

end Stream

/-! ## Stage `checkBlockClasses` -/

section Classes

variable {m : Type → Type} [Monad m] [LawfulMonad m] [MonadExcept (CheckError md) m]
  {X : ExcObs md m} {ops : CheckerOps md m} {J : Judgements md}
  {W : Env md → Nat → Expr md → Expr md → Prop} {P : Env md → Prop}

/-! ## `Forall₂` plumbing -/

private theorem rc_fa2_imp {α β : Type} {R S : α → β → Prop} (hRS : ∀ a b, R a b → S a b) :
    ∀ {l₁ : List α} {l₂ : List β}, Forall₂ R l₁ l₂ → Forall₂ S l₁ l₂
  | [], [], .nil => .nil
  | _, _, .cons hr hrest => .cons (hRS _ _ hr) (rc_fa2_imp hRS hrest)

private theorem rc_fa2_length {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, Forall₂ R l₁ l₂ → l₁.length = l₂.length
  | [], [], .nil => rfl
  | _, _, .cons _ hrest => by
    simp only [List.length_cons, rc_fa2_length hrest]

private theorem rc_fa2_get {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, Forall₂ R l₁ l₂ →
      ∀ {i : Nat} {a : α}, l₁[i]? = some a → ∃ b, l₂[i]? = some b ∧ R a b
  | [], [], .nil, _, _, h => by simp at h
  | _, _, .cons hr _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, hr⟩
  | _, _, .cons _ hrest, _ + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h
    simpa only [List.getElem?_cons_succ] using rc_fa2_get hrest h

/-! ## Generic `mapM` inversion -/

private theorem rc_mapM_inv {α β : Type} {f : α → m β} :
    ∀ {l : List α} {bs : List β}, l.mapM f = X.ok bs → Forall₂ (fun a b => f a = X.ok b) l bs
  | [], bs, h => by
    rw [List.mapM_nil] at h
    obtain rfl := X.pure_ok h
    exact .nil
  | a :: l, bs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := X.bind_ok h
    obtain ⟨bs', hbs, h⟩ := X.bind_ok h
    obtain rfl := X.pure_ok h
    exact .cons hb (rc_mapM_inv hbs)

/-! ## `classKeyOf` -/

private theorem rc_classKeyOf_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {nP : Nat} {params : List (Expr md)} {k k' : ClassKey md}
    (h : classKeyOf ops env nP params k = X.ok k') : ClassKeyJ J env nP params k k' := by
  unfold classKeyOf at h
  by_cases hc : (classKeyCanon params k).ds.all (fun x => x.bvarB == 0 && x.fvarB ≤ nP) = true
  case neg => simp only [hc, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hc, ↓reduceIte] at h
  obtain ⟨ds, hds, h⟩ := X.bind_ok h
  obtain rfl := X.pure_ok h
  exact ⟨hc, rc_fa2_imp (fun a b hab => hO.annot env nP a b hP hab) (rc_mapM_inv hds), rfl, rfl⟩

/-! ## `targetOutsideInst` / `targetMajorOf` -/

private theorem rc_targetOutsideInst_inv {env : Env md} {I : Key md} {us : List Level}
    {ds : List (Expr md)} {nIdx : Nat} {s : Level}
    (h : (targetOutsideInst (mkFEnv env) I us ds : m (Nat × Level)) = X.ok (nIdx, s)) :
    TargetOutsideInstR env I us ds nIdx s := by
  unfold targetOutsideInst at h
  simp only [mkFEnv_find?] at h
  obtain ⟨cvI, hcv, h⟩ := X.bind_ok h
  have hcv' := X.unwrapOr_ok hcv
  split at hcv'
  case h_2 => exact nomatch hcv'
  rename_i cv caps hfI
  obtain rfl := Option.some.inj hcv'
  by_cases hlen : us.length = cv.levelParams.length
  case neg => simp only [hlen, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hlen, ↓reduceIte] at h
  by_cases hsp : (cv.type.stripPis ds.length).isSome = true
  case neg => simp only [hsp, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hsp, ↓reduceIte] at h
  obtain ⟨ty, hty, h⟩ := X.bind_ok h
  obtain ⟨s', hs, h⟩ := X.bind_ok h
  have hs' := X.unwrapOr_ok hs
  split at hs'
  case h_2 => exact nomatch hs'
  rename_i s0 hsort
  obtain rfl := Option.some.inj hs'
  have hpr := X.pure_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpr
  exact ⟨cv, caps, ty, hfI, hlen, hsp, X.unwrapOr_ok hty, hsort, rfl⟩

private theorem rc_targetMajorOf_inv {env : Env md} {p : BlockShape md}
    {ctorsAs : List (List (ConstantVal md × Nat))} {pfvs fvs : List (Expr md)} {mty : Expr md}
    {M : TargetMajor md}
    (h : (targetMajorOf (mkFEnv env) p ctorsAs pfvs fvs mty : m (TargetMajor md)) = X.ok M) :
    TargetMajorR env p ctorsAs pfvs fvs mty M := by
  unfold targetMajorOf at h
  cases hfn : mty.getAppFn with
  | const I us =>
    simp only [hfn] at h
    refine ⟨I, us, hfn, ?_⟩
    cases hidx : p.memberNames.findIdx? (· == I) with
    | some t =>
      simp only [hidx] at h
      left
      obtain ⟨ms, hms, h⟩ := X.bind_ok h
      obtain ⟨ctorsA, hca, h⟩ := X.bind_ok h
      by_cases hc : (us == p.lps.map .param && mty.getAppArgs.take p.nP == fvs.take p.nP) = true
      case neg => simp only [hc, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
      simp only [hc, ↓reduceIte] at h
      obtain rfl := X.pure_ok h
      exact ⟨t, ms, ctorsA, rfl, X.unwrapOr_ok hms, X.unwrapOr_ok hca, hc, rfl⟩
    | none =>
      simp only [hidx] at h
      right
      by_cases hq : (I == quotName) = true
      · simp only [hq, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
      simp only [hq, ↓reduceIte] at h
      cases htc : targetCtorsOf (mkFEnv env) I with
      | none => simp only [htc] at h; exact absurd h (X.throw_ne _ _)
      | some pr =>
        obtain ⟨nPc, ctors⟩ := pr
        simp only [htc] at h
        by_cases h1 : ((mty.getAppArgs.take nPc).length == nPc &&
            (mty.getAppArgs.take nPc).all (fun x => x.bvarB == 0 && x.fvarB ≤ p.nP)) = true
        case neg => simp only [h1, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
        simp only [h1, ↓reduceIte] at h
        by_cases h2 : (mty.getAppArgs.take nPc).any (fun x => x.nestOccMemo p.memberNames 0 0) = true
        case neg => simp only [h2, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
        simp only [h2, ↓reduceIte] at h
        obtain ⟨⟨nIdx, sI⟩, hoi, h⟩ := X.bind_ok h
        obtain ⟨ok, hok, h⟩ := X.bind_ok h
        cases ok with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact absurd h (X.throw_bind_ne _ _ _)
        | true =>
          simp only [↓reduceIte] at h
          obtain rfl := X.pure_ok h
          exact ⟨rfl, not_eq_true_eq_false hq, nPc, ctors, nIdx, sI, rfl, h1, h2,
            rc_targetOutsideInst_inv hoi, X.liftFueled_ok hok, rfl⟩
  | _ => simp only [hfn] at h; exact absurd h (X.throw_ne _ _)

/-! ## `targetMajorPins` / `classMajors` -/

private theorem rc_targetPinTys_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {d : Nat} : ∀ {xs : List (Expr md)}, targetPinTys ops env d xs = X.ok () →
      ∀ x ∈ xs, ∃ t, J.infer env d x t
  | [], _ => fun _ hx => nomatch hx
  | y :: ys, h => by
    simp only [targetPinTys] at h
    obtain ⟨t, ht, h⟩ := X.bind_ok h
    have hrest := rc_targetPinTys_inv hO hP h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨t, hO.infer _ _ _ _ hP ht⟩
    · exact hrest x hx

private theorem rc_targetMajorPins_inv (hO : OpsPackW X ops J W P) {env : Env md} (hP : P env)
    {rP : Nat} {M : TargetMajor md} (h : targetMajorPins ops env rP M = X.ok ()) :
    TargetPinsJ J env rP M := by
  intro hn
  unfold targetMajorPins at h
  simp only [hn, ↓reduceIte] at h
  obtain ⟨⟨⟩, h1, h⟩ := X.bind_ok h
  obtain ⟨t, h2, _⟩ := X.bind_ok h
  exact ⟨rc_targetPinTys_inv hO hP h1, t, hO.infer _ _ _ _ hP h2⟩

private theorem rc_classMajors_inv (hO : OpsPackW X ops J W P) {env₁ : Env md} (hP : P env₁)
    {p : BlockShape md} {ctorsAs : List (List (ConstantVal md × Nat))} {pfvs : List (Expr md)} :
    ∀ {keys : List (ClassKey md)} {Ms : List (TargetMajor md)},
      classMajors ops (mkFEnv env₁) p ctorsAs pfvs keys = X.ok Ms →
      Forall₂ (fun (key : ClassKey md) (M : TargetMajor md) =>
        TargetMajorR env₁ p ctorsAs pfvs pfvs (Expr.mkAppN (.const key.ind key.lvls) key.ds) M ∧
        TargetPinsJ J env₁ p.nP M) keys Ms
  | [], Ms, h => by
    simp only [classMajors] at h
    obtain rfl := X.pure_ok h
    exact .nil
  | key :: keys, Ms, h => by
    simp only [classMajors] at h
    obtain ⟨M, hM, h⟩ := X.bind_ok h
    obtain ⟨⟨⟩, hpin, h⟩ := X.bind_ok h
    obtain ⟨rest, hrest, h⟩ := X.bind_ok h
    obtain rfl := X.pure_ok h
    rw [mkFEnv_env] at hpin
    exact .cons ⟨rc_targetMajorOf_inv hM, rc_targetMajorPins_inv hO hP hpin⟩
      (rc_classMajors_inv hO hP hrest)

/-! ## `computeAuxClasses` / `checkAuxClassesMatch` -/

private theorem rc_computeAuxClasses_inv {env : Env md} {p : BlockShape md}
    {params : List (Expr md)} {auxList : List (AuxClassEntry md)}
    (h : (computeAuxClasses (mkFEnv env).find? p.memberNames p.nP params p.allCtors
      p.recs.length : m (List (AuxClassEntry md))) = X.ok auxList) :
    AuxClassesR env p params auxList := by
  rw [mkFEnv_find?_fun] at h
  unfold computeAuxClasses at h
  by_cases hl : (params.length == p.nP) = true
  case neg => simp only [hl, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hl, ↓reduceIte] at h
  obtain ⟨bodies, hb, h⟩ := X.bind_ok h
  obtain ⟨seed, hs, h⟩ := X.bind_ok h
  exact ⟨beq_iff_eq.mp hl, bodies, seed, X.unwrapOr_ok hb, X.unwrapOr_ok hs, X.unwrapOr_ok h⟩

private theorem rc_checkAuxClassesMatch_inv {derived got : List (AuxClassEntry md)}
    (h : (checkAuxClassesMatch derived got : m Unit) = X.ok ()) :
    (got.length == derived.length &&
      (derived.zip got).all (fun q => AuxClassEntry.equiv q.1 q.2)) = true := by
  unfold checkAuxClassesMatch at h
  split at h
  next hc => exact hc
  split at h
  · exact absurd h (X.throw_ne _ _)
  · exact absurd h (X.throw_ne _ _)

/-! ## The stage -/

theorem checkBlockClasses_inv (hO : OpsPackW X ops J W P) {env₁ : Env md} (hP : P env₁)
    {p : BlockShape md} {params : List (Expr md)}
    {ctorsAs : List (List (ConstantVal md × Nat))} {rd : ClassRead md}
    {Ms : List (TargetMajor md)} {auxList : List (AuxClassEntry md)}
    (h : checkBlockClasses ops (mkFEnv env₁) env₁ p params ctorsAs = X.ok (rd, Ms, auxList)) :
    ClassesRunJ J env₁ p params ctorsAs rd Ms auxList := by
  unfold checkBlockClasses at h
  obtain ⟨rd', hrd, h⟩ := X.bind_ok h
  have hrd' := X.unwrapOr_ok hrd
  obtain ⟨keys, hkeys, h⟩ := X.bind_ok h
  obtain ⟨Ms', hMs, h⟩ := X.bind_ok h
  by_cases hmem : ((Ms'.take p.k).map (·.member) == (List.range p.k).map some) = true
  case neg => simp only [hmem, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hmem, ↓reduceIte] at h
  by_cases hnone : (Ms'.drop p.k).all (·.member.isNone) = true
  case neg => simp only [hnone, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hnone, ↓reduceIte] at h
  obtain ⟨aux', haux, h⟩ := X.bind_ok h
  obtain ⟨⟨⟩, hmatch, h⟩ := X.bind_ok h
  by_cases hmates : auxMatesAgree aux' ((Ms'.drop p.k).map fun M => ⟨M.ind, M.lvls, M.ds⟩) = true
  case neg => simp only [hmates, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hmates, ↓reduceIte] at h
  by_cases hrec : (p.recs.length == Ms'.length && rd'.recCls == List.range Ms'.length) = true
  case neg => simp only [hrec, ↓reduceIte] at h; exact absurd h (X.throw_bind_ne _ _ _)
  simp only [hrec, ↓reduceIte] at h
  have hpr := X.pure_ok h
  cases hpr
  have hK0 := rc_mapM_inv hkeys
  have hK := rc_fa2_imp (fun a b hab => rc_classKeyOf_inv hO hP hab) hK0
  have hM := rc_classMajors_inv hO hP hMs
  exact {
    read_ok := hrd'
    majors_len := ((rc_fa2_length hK).trans (rc_fa2_length hM)).symm
    majors_ok := fun c key M hk hMc => by
      obtain ⟨key', hk', hKJ⟩ := rc_fa2_get hK hk
      obtain ⟨M', hM', hTM, hPin⟩ := rc_fa2_get hM hk'
      rw [hMc] at hM'
      obtain rfl := Option.some.inj hM'
      exact ⟨key', hKJ, hTM, hPin⟩
    members_ok := hmem
    aux_none := hnone
    aux_ok := rc_computeAuxClasses_inv haux
    aux_match := rc_checkAuxClassesMatch_inv hmatch
    aux_mates_agree := fun i j a a' Mi Mj hai haj hMi hMj hlv hds => by
      have hiA := (List.getElem?_eq_some_iff.mp hai)
      have hjA := (List.getElem?_eq_some_iff.mp haj)
      have hiM := (List.getElem?_eq_some_iff.mp hMi)
      have hjM := (List.getElem?_eq_some_iff.mp hMj)
      let got := (Ms.drop p.k).map fun M => (⟨M.ind, M.lvls, M.ds⟩ : AuxClassEntry md)
      have hmemI : (a, (⟨Mi.ind, Mi.lvls, Mi.ds⟩ : AuxClassEntry md)) ∈ auxList.zip got := by
        refine List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip, List.length_map]; exact Nat.lt_min.mpr ⟨hiA.1, hiM.1⟩, ?_⟩
        simp only [List.getElem_zip, got, List.getElem_map, hiA.2, hiM.2]
      have hmemJ : (a', (⟨Mj.ind, Mj.lvls, Mj.ds⟩ : AuxClassEntry md)) ∈ auxList.zip got := by
        refine List.mem_iff_getElem.mpr ⟨j, by rw [List.length_zip, List.length_map]; exact Nat.lt_min.mpr ⟨hjA.1, hjM.1⟩, ?_⟩
        simp only [List.getElem_zip, got, List.getElem_map, hjA.2, hjM.2]
      have h1 := List.all_eq_true.mp hmates _ hmemI
      have h2 := List.all_eq_true.mp h1 _ hmemJ
      simp only [hlv, hds, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
        Bool.and_eq_true, beq_iff_eq] at h2
      exact h2
    recs_one := hrec }

end Classes

/-! ## The bundled recursor stage -/

section Bundle

variable {m : Type → Type} [Monad m] [LawfulMonad m] [MonadExcept (CheckError md) m]
  {X : ExcObs md m} {ops : CheckerOps md m} {J : Judgements md}
  {W : Env md → Nat → Expr md → Expr md → Prop} {P : Env md → Prop}

/-- **The installer's recursor stage, inverted**: `checkBlockClasses` at `env₁`,
`genRecCheck` at `consBlockCtors p.nP ctorsAs env₁` and `streamRecsCheck` at its
bare recursor environment give `UniformRecsRunJ`, the bare environment, `P` of it,
and closed generated types and rule right-hand sides (for `consBlockRecsT`). -/
theorem uniformRecs_inv (hO : OpsPackW X ops J W P) {env₁ : Env md} (hP₁ : P env₁)
    {p : BlockShape md} {ctorsAs : List (List (ConstantVal md × Nat))}
    (hP₂ : P (consBlockCtors p.nP ctorsAs env₁)) {nestedBit sub : Bool}
    {params : List (Expr md)} {tbl : List (NestCtorNf md)} {cvTas : List (ConstantVal md)}
    {block : List (ConstantInfo md)} {rd : ClassRead md} {Ms : List (TargetMajor md)}
    {auxList : List (AuxClassEntry md)}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))} {feR : FEnv md}
    {cvRis : List (ConstantVal md)}
    (hc : checkBlockClasses ops (mkFEnv env₁) env₁ p params ctorsAs = X.ok (rd, Ms, auxList))
    (hg : genRecCheck (ShadowOps.ofOps ops) (mkFEnv (consBlockCtors p.nP ctorsAs env₁)) p
      nestedBit sub params tbl rd Ms auxList cvTas block = X.ok (out, feR, cvRis))
    (hs : streamRecsCheck ops feR p auxList.length p.recs out = X.ok ()) :
    ∃ (g : ClassGen md) (cvGs : List (ConstantVal md)),
      UniformRecsRunJ J env₁ p nestedBit sub params ctorsAs tbl cvTas block rd Ms auxList g
        cvGs cvRis out ∧
      feR = mkFEnv (genRecEnvR p g.cls cvGs rd.recCls (consBlockCtors p.nP ctorsAs env₁)) ∧
      P (genRecEnvR p g.cls cvGs rd.recCls (consBlockCtors p.nP ctorsAs env₁)) ∧
      ∀ e ∈ out, e.1.type.hasFvar = false ∧ ∀ r ∈ e.2.2, r.hasFvar = false := by
  obtain ⟨g, cvGs, hgen, rfl, hPR, hcl⟩ := genRecCheck_inv hO hP₂ hg
  exact ⟨g, cvGs, ⟨checkBlockClasses_inv hO hP₁ hc, hgen, streamRecsCheck_inv hO hPR hs⟩,
    rfl, hPR, hcl⟩

end Bundle

end Ix.Kernel.BlockRun
