import IxCC.Cfg.Rc.Proof.Deep.BasicSteps
import IxCC.Cfg.Rc.Proof.Deep.ReuseSteps
import IxCC.Cfg.Rc.Proof.Deep.StageSim
import IxCC.Cfg.Rc.Proof.Physical.CaseEntry
import IxCC.Cfg.Rc.Proof.Physical.CaseSelection
import IxCC.Cfg.Rc.Proof.Physical.JumpEntry
import IxCC.Cfg.Rc.Proof.Physical.TailCall
import IxCC.Cfg.Rc.Proof.Physical.TailResult
import IxCC.Cfg.Rc.Proof.Physical.NumericInputs
import IxCC.Cfg.Rc.Proof.Physical.ResultEval
import IxCC.Cfg.Rc.Proof.Physical.PublicEval
import IxCC.Cfg.Rc.Proof.Physical.PublicRoot
import IxCC.Cfg.Rc.Proof.Physical.PublicEntry
import IxCC.Cfg.Rc.Proof.Native.CallEntry
import IxCC.Own.Plain.Proof.Owned.DeepArr
import IxCC.Own.Plain.Proof.Owned.DeepSimulation
import IxCC.Fir.Proof.Mono

/-! # Control-Flow, Call/Tail-Call & Top-Level Entry Simulation for Deep Uniqueness (O2)

Completes the physical simulation for `checkScopedProgramDeep` + `Public.lowerAuto`:
* `deep_case_result`, `deep_jump_result`, `deep_call_result`, `deep_tail_result`
* `deep_eval_physical`, `deep_checked_physical`
* `deep_entry_eval_sim`, `deep_public_entry_eval_sim`, `deep_numeric_entry`

Top-level simulation returns the exact same `Sem.Sim (ReturnedOutput ...)` witness as
`public_entry_eval_sim`, plugging directly into `Recheck/Rc/Proof/UnifiedSound.lean`. -/

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Native.Spec

open IxCC.Cfg.Rc.Native IxCC.Rt.Rc
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar
open IxCC.Rt.Rc.Procs IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx DeepCtx JCtx checkDeepCode)

/-! ## Private Call/Arg Helpers (from `DeepSimulation.lean`) -/

private theorem deep_selectUniqueVals_nil_us :
    ∀ (bs : List Bool) (vs : List RVal), Own.Plain.selectUniqueVals bs [] vs = []
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | true :: bs, _ :: vs => deep_selectUniqueVals_nil_us bs vs
  | false :: bs, _ :: vs => deep_selectUniqueVals_nil_us bs vs

private theorem deep_selectUniqueVals_zipAnd :
    ∀ (bs us ds : List Bool) (vs : List RVal) (v : RVal),
      v ∈ Own.Plain.selectUniqueVals bs (Own.Plain.zipAnd us ds) vs →
      v ∈ Own.Plain.selectUniqueVals bs us vs ∧ v ∈ Own.Plain.selectUniqueVals bs ds vs
  | bs, us, ds, [], _, h => by
    cases bs <;> cases us <;> cases ds <;> simp [Own.Plain.selectUniqueVals] at h
  | true :: bs, [], _, _ :: vs, _, h => by
    simp [Own.Plain.zipAnd, Own.Plain.selectUniqueVals, deep_selectUniqueVals_nil_us] at h
  | true :: bs, _ :: _, [], _ :: vs, _, h => by
    simp [Own.Plain.zipAnd, Own.Plain.selectUniqueVals, deep_selectUniqueVals_nil_us] at h
  | true :: bs, _ :: us, _ :: ds, _ :: vs, v, h => by
    simp only [Own.Plain.zipAnd, Own.Plain.selectUniqueVals] at h ⊢
    exact deep_selectUniqueVals_zipAnd bs us ds vs v h
  | false :: _, [], _, _ :: _, _, h => by
    simp [Own.Plain.zipAnd, Own.Plain.selectUniqueVals, deep_selectUniqueVals_nil_us] at h
  | false :: _, _ :: _, [], _ :: _, _, h => by
    simp [Own.Plain.zipAnd, Own.Plain.selectUniqueVals, deep_selectUniqueVals_nil_us] at h
  | false :: bs, u :: us, d :: ds, w :: vs, v, h => by
    cases u <;> cases d <;> simp only [Own.Plain.zipAnd, Bool.and_false, Bool.and_true,
      Own.Plain.selectUniqueVals, List.mem_cons] at h ⊢
    · exact deep_selectUniqueVals_zipAnd bs us ds vs v h
    · exact ⟨(deep_selectUniqueVals_zipAnd bs us ds vs v h).1,
        Or.inr (deep_selectUniqueVals_zipAnd bs us ds vs v h).2⟩
    · exact ⟨Or.inr (deep_selectUniqueVals_zipAnd bs us ds vs v h).1,
        (deep_selectUniqueVals_zipAnd bs us ds vs v h).2⟩
    · rcases h with rfl | h'
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr (deep_selectUniqueVals_zipAnd bs us ds vs v h').1,
        Or.inr (deep_selectUniqueVals_zipAnd bs us ds vs v h').2⟩
  | [], [], _, _ :: _, _, h => by simp [Own.Plain.zipAnd, Own.Plain.selectUniqueVals] at h
  | [], _ :: _, [], _ :: _, _, h => by simp [Own.Plain.zipAnd, Own.Plain.selectUniqueVals] at h
  | [], u :: us, d :: ds, w :: vs, v, h => by
    cases u <;> cases d <;> simp only [Own.Plain.zipAnd, Bool.and_false, Bool.and_true,
      Own.Plain.selectUniqueVals, List.mem_cons] at h ⊢
    · exact deep_selectUniqueVals_zipAnd [] us ds vs v h
    · exact ⟨(deep_selectUniqueVals_zipAnd [] us ds vs v h).1,
        Or.inr (deep_selectUniqueVals_zipAnd [] us ds vs v h).2⟩
    · exact ⟨Or.inr (deep_selectUniqueVals_zipAnd [] us ds vs v h).1,
        (deep_selectUniqueVals_zipAnd [] us ds vs v h).2⟩
    · rcases h with rfl | h'
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr (deep_selectUniqueVals_zipAnd [] us ds vs v h').1,
        Or.inr (deep_selectUniqueVals_zipAnd [] us ds vs v h').2⟩

private theorem deep_evalArgs_mem_arg {ρo : Own.Env} :
    ∀ {args : List Fir.Arg} {vs : List RVal}, Own.evalArgs ρo args = some vs →
      ∀ v, v ∈ vs → ∃ a, a ∈ args ∧ Own.evalArg ρo a = some v
  | [], _, hev, _, hm => by simp [Own.evalArgs] at hev; subst hev; cases hm
  | a :: as, vs, hev, v, hm => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some v0 =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : v0 :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨a', hm'', ha'⟩ := deep_evalArgs_mem_arg has v hm'
          exact ⟨a', List.mem_cons_of_mem _ hm'', ha'⟩

private theorem deep_evalArgs_mem_idx {ρo : Own.Env} :
    ∀ {args : List Fir.Arg} {vs : List RVal}, Own.evalArgs ρo args = some vs →
      ∀ v, v ∈ vs → ∃ (i : Nat) (a : Fir.Arg), args[i]? = some a ∧ Own.evalArg ρo a = some v
  | [], _, hev, _, hm => by simp [Own.evalArgs] at hev; subst hev; cases hm
  | a :: as, vs, hev, v, hm => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some v0 =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : v0 :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨0, a, rfl, ha⟩
        · obtain ⟨i, a', hi, ha'⟩ := deep_evalArgs_mem_idx has v hm'
          exact ⟨i + 1, a', by simpa using hi, ha'⟩

private theorem deep_evalArgs_mem_split {ρo : Own.Env} :
    ∀ (bs : List Bool) (args : List Fir.Arg) (vs : List RVal),
      Own.evalArgs ρo args = some vs →
      ∀ v, v ∈ vs →
        v ∈ Own.Plain.selectOwnedVals bs vs ∨
        ∃ a, a ∈ (bs.zip args).filterMap (fun p => if p.1 then some p.2 else none) ∧
          Own.evalArg ρo a = some v
  | _, [], _, hev, _, hm => by simp [Own.evalArgs] at hev; subst hev; cases hm
  | [], _ :: _, _, _, _, hm => Or.inl (by rw [Own.Plain.selectOwnedVals_nil_left]; exact hm)
  | b :: bs, a :: as, vs, hev, v, hm => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some v0 =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : v0 :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        cases b with
        | false =>
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact Or.inl List.mem_cons_self
          · rcases deep_evalArgs_mem_split bs as vs' has v hm' with h1 | ⟨a', h2, h3⟩
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr ⟨a', by simp [List.zip_cons_cons, h2], h3⟩
        | true =>
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact Or.inr ⟨a, by simp [List.zip_cons_cons], ha⟩
          · rcases deep_evalArgs_mem_split bs as vs' has v hm' with h1 | ⟨a', h2, h3⟩
            · exact Or.inl h1
            · exact Or.inr ⟨a', by simp [List.zip_cons_cons, h2], h3⟩

private theorem deep_checkCallBorrowed_zip {Γ : Ctx} :
    ∀ {bs : List Bool} {args : List Fir.Arg},
      Γ.checkCallBorrowed bs args = .ok () →
      ∀ x, Fir.Arg.var x ∈ (bs.zip args).filterMap (fun p => if p.1 then some p.2 else none) →
        Γ.borrowable x = true
  | [], _, _, _, hm => by simp at hm
  | _ :: _, [], _, _, hm => by simp at hm
  | false :: bs, _ :: as, h, x, hm => by
    simp only [Own.Plain.Ctx.checkCallBorrowed] at h
    simp only [List.zip_cons_cons, List.filterMap_cons, Bool.false_eq_true, ↓reduceIte] at hm
    exact deep_checkCallBorrowed_zip h x hm
  | true :: bs, a :: as, h, x, hm => by
    simp only [List.zip_cons_cons, List.filterMap_cons, ↓reduceIte, List.mem_cons] at hm
    cases a with
    | var y =>
      simp only [Own.Plain.Ctx.checkCallBorrowed] at h
      cases hb : Γ.borrowable y with
      | false => simp [hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | true =>
        simp only [hb, ↓reduceIte] at h
        rcases hm with hEq | hm'
        · cases hEq; exact hb
        · exact deep_checkCallBorrowed_zip h x hm'
    | lit _ | erased =>
      simp only [Own.Plain.Ctx.checkCallBorrowed] at h
      rcases hm with hEq | hm'
      · cases hEq
      · exact deep_checkCallBorrowed_zip h x hm'

private theorem deep_takeOwnedUniqDunArgs_dunSubUniq :
    ∀ {Γa Γb : DeepCtx} {bs us ds : List Bool} {as : List Fir.Arg},
      (∀ z, Γa.isDun z = true → Γa.ctx.isUniq z = true) →
      Γa.takeOwnedUniqDunArgs bs us ds as = .ok Γb →
      ∀ z, Γb.isDun z = true → Γb.ctx.isUniq z = true
  | _, _, _, _, _, [], hsub, h, z, hz => by
    simp only [DeepCtx.takeOwnedUniqDunArgs, Except.ok.injEq] at h; subst h; exact hsub z hz
  | _, _, true :: _, _, _, _ :: _, hsub, h, z, hz => by
    simp only [DeepCtx.takeOwnedUniqDunArgs] at h
    exact deep_takeOwnedUniqDunArgs_dunSubUniq hsub h z hz
  | Γa, Γb, false :: bs, us, ds, a :: as, hsub, h, z, hz => by
    cases a with
    | lit _ | erased =>
      simp only [DeepCtx.takeOwnedUniqDunArgs] at h
      exact deep_takeOwnedUniqDunArgs_dunSubUniq hsub h z hz
    | var z0 =>
      simp only [DeepCtx.takeOwnedUniqDunArgs] at h
      split at h
      · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · split at h
        · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · cases htz : Γa.take z0 with
          | error _ => simp [htz, bind, Except.bind] at h
          | ok Γm =>
            simp only [htz, bind, Except.bind] at h
            obtain ⟨htzc, hiz, hniz⟩ := DeepCtx.take_ctx htz
            apply deep_takeOwnedUniqDunArgs_dunSubUniq _ h z hz
            intro y hy
            rcases Ctx.take_ok htzc with ⟨hiz0, hEqM⟩ | ⟨hiz0, _, _, hEqM⟩
            · rw [DeepCtx.isDun, hiz hiz0] at hy; rw [hEqM]; exact hsub y hy
            · rw [DeepCtx.isDun, hniz hiz0] at hy
              obtain ⟨hyne, hyd⟩ := Own.Plain.natSet_contains_erase.mp hy
              rw [hEqM]; simp only [Ctx.isUniq, Src.NatMap.contains, Src.NatMap.get?_erase, hyne, ↓reduceIte]
              exact hsub y hyd
  | Γa, Γb, [], us, ds, a :: as, hsub, h, z, hz => by
    cases a with
    | lit _ | erased =>
      simp only [DeepCtx.takeOwnedUniqDunArgs] at h
      exact deep_takeOwnedUniqDunArgs_dunSubUniq hsub h z hz
    | var z0 =>
      simp only [DeepCtx.takeOwnedUniqDunArgs] at h
      split at h
      · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · split at h
        · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · cases htz : Γa.take z0 with
          | error _ => simp [htz, bind, Except.bind] at h
          | ok Γm =>
            simp only [htz, bind, Except.bind] at h
            obtain ⟨htzc, hiz, hniz⟩ := DeepCtx.take_ctx htz
            apply deep_takeOwnedUniqDunArgs_dunSubUniq _ h z hz
            intro y hy
            rcases Ctx.take_ok htzc with ⟨hiz0, hEqM⟩ | ⟨hiz0, _, _, hEqM⟩
            · rw [DeepCtx.isDun, hiz hiz0] at hy; rw [hEqM]; exact hsub y hy
            · rw [DeepCtx.isDun, hniz hiz0] at hy
              obtain ⟨hyne, hyd⟩ := Own.Plain.natSet_contains_erase.mp hy
              rw [hEqM]; simp only [Ctx.isUniq, Src.NatMap.contains, Src.NatMap.get?_erase, hyne, ↓reduceIte]
              exact hsub y hyd

private theorem deep_clearBorrowedUniqDun_dunSubUniq :
    ∀ (Γ : DeepCtx) (bs : List Bool) (args : List Fir.Arg),
      (∀ z, Γ.isDun z = true → Γ.ctx.isUniq z = true) →
      ∀ z, (Γ.clearBorrowedUniqDun bs args).isDun z = true →
        (Γ.clearBorrowedUniqDun bs args).ctx.isUniq z = true
  | Γ, bs, [], hsub, z, hz => by cases bs <;> exact hsub z hz
  | Γ, [], a :: _, hsub, z, hz => by cases a <;> exact hsub z hz
  | Γ, false :: bs, a :: as, hsub, z, hz => by
    have h1 : Γ.clearBorrowedUniqDun (false :: bs) (a :: as) = Γ.clearBorrowedUniqDun bs as := by
      cases a <;> rfl
    rw [h1] at hz ⊢
    exact deep_clearBorrowedUniqDun_dunSubUniq Γ bs as hsub z hz
  | Γ, true :: bs, a :: as, hsub, z, hz => by
    cases a with
    | lit _ | erased => exact deep_clearBorrowedUniqDun_dunSubUniq Γ bs as hsub z hz
    | var x =>
      cases hix : Γ.ctx.isImm x with
      | true =>
        simp only [DeepCtx.clearBorrowedUniqDun, hix, ↓reduceIte] at hz ⊢
        exact deep_clearBorrowedUniqDun_dunSubUniq Γ bs as hsub z hz
      | false =>
        simp only [DeepCtx.clearBorrowedUniqDun, hix, Bool.false_eq_true, ↓reduceIte] at hz ⊢
        apply deep_clearBorrowedUniqDun_dunSubUniq _ bs as _ z hz
        intro y hy
        have h1 := ((DeepCtx.clearNonImmDun_ctx (Γ.clearUniqDun x)).2 y).mp hy
        obtain ⟨hyne, hyd⟩ := Own.Plain.natSet_contains_erase.mp h1.2
        simp only [DeepCtx.clearNonImmDun, DeepCtx.clearUniqDun, Ctx.isUniq, Ctx.clearUniq,
          Src.NatMap.contains, Src.NatMap.get?_erase, hyne, ↓reduceIte]
        exact hsub y hyd

private theorem deep_takeOwnedUniqDunArgs_owned_idx :
    ∀ {Γa Γb : DeepCtx} {bs us ds : List Bool} {as : List Fir.Arg} {i : Nat} {z : Fir.Var},
      Γa.takeOwnedUniqDunArgs bs us ds as = .ok Γb →
      as[i]? = some (.var z) → bs[i]? ≠ some true → Γa.ctx.isImm z = false →
      0 < Γa.ctx.tokens z ∧ Γb.isDun z = false
  | _, _, _, _, _, [], _, _, _, ha, _, _ => by simp at ha
  | Γa, Γb, true :: bs, us, ds, a :: as, i, z, h, ha, hb, hni => by
    cases i with
    | zero => simp at hb
    | succ i' =>
      simp only [DeepCtx.takeOwnedUniqDunArgs] at h
      exact deep_takeOwnedUniqDunArgs_owned_idx h (by simpa using ha) (by simpa using hb) hni
  | Γa, Γb, false :: bs, us, ds, a :: as, i, z, h, ha, hb, hni => by
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; subst a
      simp only [DeepCtx.takeOwnedUniqDunArgs] at h
      split at h
      · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · split at h
        · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · cases htz : Γa.take z with
          | error _ => simp [htz, bind, Except.bind] at h
          | ok Γm =>
            simp only [htz, bind, Except.bind] at h
            obtain ⟨htzc, _, hniz⟩ := DeepCtx.take_ctx htz
            obtain ⟨_, hsubR⟩ := DeepCtx.takeOwnedUniqDunArgs_ctx h
            rcases Ctx.take_ok htzc with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
            · rw [hi] at hni; cases hni
            · refine ⟨by simp [Ctx.tokens_eq, hn], ?_⟩
              cases hbd : Γb.isDun z with
              | false => rfl
              | true =>
                have hm := hsubR z hbd
                rw [DeepCtx.isDun, hniz hni] at hm
                exact absurd (Own.Plain.natSet_contains_erase.mp hm).1 (by simp)
    | succ i' =>
      cases a with
      | lit _ | erased =>
        simp only [DeepCtx.takeOwnedUniqDunArgs] at h
        exact deep_takeOwnedUniqDunArgs_owned_idx h (by simpa using ha) (by simpa using hb) hni
      | var z0 =>
        simp only [DeepCtx.takeOwnedUniqDunArgs] at h
        split at h
        · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · split at h
          · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          · cases htz : Γa.take z0 with
            | error _ => simp [htz, bind, Except.bind] at h
            | ok Γm =>
              simp only [htz, bind, Except.bind] at h
              obtain ⟨htzc, _, _⟩ := DeepCtx.take_ctx htz
              have hwk := Ctx.take_weaker htzc
              have hniM : Γm.ctx.isImm z = false := by rw [hwk.isImm z]; exact hni
              obtain ⟨htokM, hbd⟩ :=
                deep_takeOwnedUniqDunArgs_owned_idx h (by simpa using ha) (by simpa using hb) hniM
              have hle := hwk.tokens z
              exact ⟨by omega, hbd⟩
  | Γa, Γb, [], us, ds, a :: as, i, z, h, ha, _, hni => by
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; subst a
      simp only [DeepCtx.takeOwnedUniqDunArgs] at h
      split at h
      · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · split at h
        · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · cases htz : Γa.take z with
          | error _ => simp [htz, bind, Except.bind] at h
          | ok Γm =>
            simp only [htz, bind, Except.bind] at h
            obtain ⟨htzc, _, hniz⟩ := DeepCtx.take_ctx htz
            obtain ⟨_, hsubR⟩ := DeepCtx.takeOwnedUniqDunArgs_ctx h
            rcases Ctx.take_ok htzc with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
            · rw [hi] at hni; cases hni
            · refine ⟨by simp [Ctx.tokens_eq, hn], ?_⟩
              cases hbd : Γb.isDun z with
              | false => rfl
              | true =>
                have hm := hsubR z hbd
                rw [DeepCtx.isDun, hniz hni] at hm
                exact absurd (Own.Plain.natSet_contains_erase.mp hm).1 (by simp)
    | succ i' =>
      cases a with
      | lit _ | erased =>
        simp only [DeepCtx.takeOwnedUniqDunArgs] at h
        exact deep_takeOwnedUniqDunArgs_owned_idx h (by simpa using ha) (by simp) hni
      | var z0 =>
        simp only [DeepCtx.takeOwnedUniqDunArgs] at h
        split at h
        · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · split at h
          · simp [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          · cases htz : Γa.take z0 with
            | error _ => simp [htz, bind, Except.bind] at h
            | ok Γm =>
              simp only [htz, bind, Except.bind] at h
              obtain ⟨htzc, _, _⟩ := DeepCtx.take_ctx htz
              have hwk := Ctx.take_weaker htzc
              have hniM : Γm.ctx.isImm z = false := by rw [hwk.isImm z]; exact hni
              obtain ⟨htokM, hbd⟩ :=
                deep_takeOwnedUniqDunArgs_owned_idx h (by simpa using ha) (by simp) hniM
              have hle := hwk.tokens z
              exact ⟨by omega, hbd⟩

/-! ## Case & Jump Steps -/

private theorem deep_ownCase_erase (x : Fir.Var) (key : Key.CtorKey) {Δ : JCtx} {Γ : DeepCtx}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known}
    {jUniqs : Own.Plain.JUniq} {jDuns : Own.Plain.JDun} {allowUniqReset : Bool}
    {slotBase : Nat} {sf : DropDeep.FunSites} :
    ∀ (alts : List Own.Plain.Alt) (d : Option Own.Plain.Code),
    Own.Plain.checkDeepAlts Δ Γ x alts borrows uniqs duns retUniq retDun ctors known
      jUniqs jDuns allowUniqReset false = .ok () →
    Own.Plain.checkDeepOpt Δ Γ d borrows uniqs duns retUniq retDun ctors known
      jUniqs jDuns allowUniqReset false = .ok () →
    DropDeep.DeepSitesOkAlts slotBase borrows uniqs duns ctors known jUniqs jDuns sf Γ x alts →
    DropDeep.DeepSitesOkOpt slotBase borrows uniqs duns ctors known jUniqs jDuns sf Γ d →
    ∀ fbody, firCase key (Own.Plain.eraseAlts alts) (Own.Plain.eraseOpt d) = some fbody →
    ∃ body Γb, ownCase key alts d = some body ∧ Own.Plain.eraseCode body = fbody ∧
      checkDeepCode Δ Γb body borrows uniqs duns retUniq retDun ctors known
        jUniqs jDuns allowUniqReset false = .ok () ∧
      DropDeep.DeepSitesOk slotBase borrows uniqs duns ctors known jUniqs jDuns sf Γb body ∧
      (Γb = Γ ∨ Γb = Γ.setCtor x key)
  | [], none, _, _, _, _, fbody, h => by simp [Own.Plain.eraseAlts, Own.Plain.eraseOpt, firCase] at h
  | [], some c, _, ho, _, hso, fbody, h => by
    simp only [Own.Plain.eraseAlts, Own.Plain.eraseOpt, firCase, Option.some.injEq] at h
    exact ⟨c, Γ, rfl, h, by simpa [Own.Plain.checkDeepOpt] using ho, hso, Or.inl rfl⟩
  | .mk tag b :: rest, d, ha, ho, hsa, hso, fbody, h => by
    obtain ⟨tb, tr⟩ := Own.Plain.checkDeepAlts_cons ha
    simp only [Own.Plain.eraseAlts, firCase] at h
    by_cases ht : tag = key
    · subst ht
      simp only [↓reduceIte, Option.some.injEq] at h
      exact ⟨b, Γ.setCtor x tag, by simp [ownCase], h, tb, hsa.1, Or.inr rfl⟩
    · simp only [ht, ↓reduceIte] at h
      obtain ⟨body, Γb, chosen, erased, typed, hsb, hΓb⟩ :=
        deep_ownCase_erase x key rest d tr ho hsa.2 hso fbody h
      exact ⟨body, Γb, by simp [ownCase, ht, chosen], erased, typed, hsb, hΓb⟩

private theorem case_layout_slot {slotBase : Nat} {F : Fir.Program} {P : Program}
    {source : Cfg.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry} {x : Fir.Var}
    {alts : List Own.Plain.Alt} {default : Option Own.Plain.Code} {key : Key.CtorKey}
    {body : Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (before : AtSlot slotBase F P source ρ saved (.case x alts default) rslots)
    (selected : ownCase key alts default = some body) :
    ∃ fd block edges fallback edge targetBlock,
      P.base.fun? source.fn = some fd ∧ fd.blocks[source.blk]? = some block ∧
      source.rest = [] ∧ block.term = .switch x edges fallback ∧
      Cfg.selectEdge key edges fallback = some edge ∧ edge.args = [] ∧ edge.back = false ∧
      fd.blocks[edge.target]? = some targetBlock ∧ targetBlock.params = [] ∧
      AtSlot slotBase F P {source with blk := edge.target, rest := targetBlock.body} ρ saved body rslots := by
  obtain ⟨fd, scope, params, acc, next, first, lo, lookup, range, layout, cursor,
    env, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := before
  simp only [skeleton, Cfg.Proof.Impl] at layout
  simp only [skeleton, Cfg.Proof.spine] at cursor
  simp only [names, Bool.and_eq_true] at scopedNames
  simp only [varsBelow, Bool.and_eq_true] at vb
  simp only [reuseCtorsOk, Bool.and_eq_true] at rc
  obtain ⟨label, supply, choice, bodyLayout, bodyNames, bodyVb, bodyRc⟩ :=
    case_arms_layout alts default next first layout.2.1 layout.2.2 scopedNames.1 scopedNames.2
      vb.1 vb.2 rc.1 rc.2 selected
  obtain ⟨terminal, targetLookup⟩ := Cfg.Proof.impl_head bodyLayout
  let edges := Cfg.Lower.armEdges next (skeletonAlts P.base.size first alts F.ctors slotBase)
  let fallback := default.map fun _ =>
    ({target := next + Cfg.Lower.countAlts (skeletonAlts P.base.size first alts F.ctors slotBase)} : Cfg.Edge)
  let block : Cfg.Block := {params, body := acc.reverse, term := .switch x edges fallback}
  let targetBlock : Cfg.Block := {
    params := []
    body := Cfg.Proof.spine (skeleton P.base.size supply body F.ctors slotBase)
    term := terminal }
  refine ⟨fd, block, edges, fallback, {target := label}, targetBlock, lookup, ?_, cursor, rfl,
    choice, rfl, rfl, ?_, rfl, ?_⟩
  · cases default <;>
      simpa only [Cfg.Fun.block?, Cfg.Proof.caseTerm, skeletonOpt, edges, fallback, block,
        Option.map_none, Option.map_some] using layout.1
  · simpa only [Cfg.Fun.block?, List.reverse_nil, List.nil_append] using targetLookup
  · exact ⟨fd, scope, [], [], label + 1, supply, lo, lookup, range, bodyLayout, rfl,
      env, below, loSlot, slotSub, bodyNames, bodyVb, bodyRc, joins⟩

private theorem case_entry_slot {slotBase : Nat} {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    (consuming : consumeAll P = .ok pairs) (switches : Rt.checkSwitches P.base = .ok ())
    (rawChecked : Raw.rawOk P.raw (consumed P pairs) = true)
    {source : Cfg.Frame} {target : Lir.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {x : Fir.Var} {alts : List Own.Plain.Alt} {default : Option Own.Plain.Code}
    {key : Key.CtorKey} {body : Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (sourceState : AtSlot slotBase F P source ρ saved (.case x alts default) rslots)
    (selected : ownCase key alts default = some body)
    {addresses : AddressMap} {heap : Own.Heap} {bound : Nat} {function : Cfg.Fun}
    (frame : FrameState P pairs lp addresses heap.size bound function source target)
    (range : source.fn < P.base.size) (real : bound ≤ Rt.Proof.supOf function)
    (done : ∀ block, function.blocks[source.blk]? = some block →
      Rt.Proof.FusedDone (tablesOf P pairs) function block source)
    {value : Own.RVal} (lookup : ρ.get? x = some value) {fields : List Own.RVal}
    (constructor : value.asCtor (tablesOf P pairs).known heap = some (key, fields))
    {mem : X86.Memory} (liveHeap : Gen.HeapLive heap addresses mem)
    (compatibleHeap : HeapCtorOk (tablesOf P pairs) heap)
    (running : target.dsts = []) (context : Lir.Word) (callers : List Lir.Frame) :
    (∃ after final cost,
      AtSlot slotBase F P after ρ saved body rslots ∧
      FrameState P pairs lp addresses heap.size bound function after final ∧
      Sem.Star (Lir.semStep lp) {mem, ctx := context, stack := target :: callers} cost
        {mem, ctx := context, stack := final :: callers} ∧
      final.dsts = [] ∧ after.fn = source.fn ∧
      (∀ block, function.blocks[after.blk]? = some block →
        Rt.Proof.FusedDone (tablesOf P pairs) function block after)) ∨
    Sem.Fails (Lir.semStep lp) {mem, ctx := context, stack := target :: callers} := by
  have lexical : EnvSub ρ source.env := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := sourceState; exact sub
  obtain ⟨fd, block, edges, fallback, edge, targetBlock, sourceLookup, blockLookup,
    finished, terminal, choice, noArgs, forward, targetLookup, noParams, enteredLayout⟩ :=
    case_layout_slot sourceState selected
  obtain ⟨original, actual, originalLookup, receipt, actualLookup⟩ := consumed_entry consuming range
  have originalEqual : original = fd := Option.some.inj (originalLookup.symm.trans sourceLookup)
  subst original
  have actualEqual : actual = function := Option.some.inj (actualLookup.symm.trans frame.lookup)
  subst actual
  have member : edge ∈ block.term.edges := by
    rw [terminal]
    simp only [Cfg.Term.edges, List.mem_append, List.mem_map, Option.mem_toList]
    rw [Rt.Proof.selectEdge_dflt] at choice
    cases initial : Cfg.selectEdge key edges none with
    | some chosen => rw [initial] at choice; cases choice; exact .inl (Rt.Proof.selectEdge_mem initial)
    | none => rw [initial] at choice; exact .inr choice
  have same : Lir.atState mem context target.fn target.label target.pos target.env callers =
      ({mem, ctx := context, stack := target :: callers} : Lir.State) := by
    cases target; simp_all [Lir.atState]
  rcases ConsumedCursor.switch_reaches consuming switches rawChecked frame range sourceLookup blockLookup
      finished terminal liveHeap compatibleHeap real done (lexical x value lookup) constructor choice
      context callers with reached | failure
  · obtain ⟨native, starts, off, chunks, low, pe, le, targetEnv, nativeLookup, layout, start,
      held, lower, edgeOk, back, resolved, reached, words, wordsRaws⟩ := reached
    have fits := termOk_edge (termOk_source consuming rawChecked range sourceLookup blockLookup) member
    have arguments : Own.evalArgs ρ edge.args = some [] := by simp [noArgs, Own.evalArgs]
    rcases consumed_take_edge receipt frame.lookup blockLookup nativeLookup layout start held lower
        member targetLookup edgeOk resolved lexical lexical words wordsRaws fits arguments
        (by simp [noParams]) (by simp [noParams]) reached with failure | success
    · exact .inr (same ▸ failure)
    · obtain ⟨offset, charges, currentLabel, values, finalEnv, targetStart, labelLower, represented,
        binding, trace, actualBack, costBound, charged, entered, savedEnv, registers, raws,
        lexicalRegisters, lexicalRaws⟩ := success
      simp only [noParams, List.map_nil, Own.bindAll] at entered registers raws
      let after : Cfg.Frame := {source with blk := edge.target, rest := targetBlock.body}
      let final : Lir.Frame := {fn := source.fn, label := offset, pos := 0, env := finalEnv}
      rw [same] at trace
      refine .inl ⟨after, final, charges + (decide (offset ≤ currentLabel)).toNat, enteredLayout,
        ⟨frame.lookup, entered, registers, raws, frame.bounded, frame.compatible⟩,
        trace, rfl, rfl, ?_⟩
      intro consumedTarget foundTarget
      obtain ⟨targetBody, mapping, actualTarget⟩ := (consumeFunction_parts receipt).2.2.2.2.2 targetLookup
      rw [foundTarget] at actualTarget; cases actualTarget
      intro init condition left right fused empty
      have originalEmpty : targetBlock.body = [] := empty
      have actualEmpty : targetBody = [] := by
        simpa only [originalEmpty, List.mapM_nil, pure, Except.pure, Except.ok.injEq] using mapping.symm
      obtain ⟨x, op, alts, default, nonempty, _⟩ := Rt.Proof.fusable_some fused
      simp [actualEmpty] at nonempty
  · exact .inr (same ▸ failure)

private theorem jump_entry_slot {slotBase : Nat} {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    (consuming : consumeAll P = .ok pairs) (rawChecked : Raw.rawOk P.raw (consumed P pairs) = true)
    {source : Cfg.Frame} {target : Lir.Frame} {ρ : Own.Env} {saved rest : List Own.Plain.JEntry}
    {j : Fir.JoinId} {args : List Fir.Arg} {entry : Own.Plain.JEntry} {rslots : Src.NatMap Own.RVal}
    (sourceState : AtSlot slotBase F P source ρ saved (.jmp j args) rslots)
    (found : Own.Plain.lookupJ j saved = some (entry, rest))
    {values : List Own.RVal} (arguments : Own.evalArgs ρ args = some values)
    (arity : values.length = entry.params.length)
    {addresses : AddressMap} {heapSize bound : Nat} {function : Cfg.Fun}
    (frame : FrameState P pairs lp addresses heapSize bound function source target)
    (range : source.fn < P.base.size)
    (paramsReal : ∀ fd, P.base.fun? source.fn = some fd →
      ∀ (label : Nat) (block : Cfg.Block), fd.blocks[label]? = some block →
        ∀ x ∈ block.params.map Prod.fst, x < bound)
    (running : target.dsts = []) (mem : X86.Memory) (context : Lir.Word) (callers : List Lir.Frame) :
    (∃ after final cost,
      AtSlot slotBase F P after (Own.bindAll entry.env entry.params values) (entry.after rest) entry.body .leaf ∧
      FrameState P pairs lp addresses heapSize bound function after final ∧
      Sem.Star (Lir.semStep lp) {mem, ctx := context, stack := target :: callers} cost
        {mem, ctx := context, stack := final :: callers} ∧
      entry.charged.toNat ≤ cost ∧ final.dsts = [] ∧
      after.fn = source.fn ∧
      (∀ block, function.blocks[after.blk]? = some block →
        Rt.Proof.FusedDone (tablesOf P pairs) function block after)) ∨
    Sem.Fails (Lir.semStep lp) {mem, ctx := context, stack := target :: callers} := by
  obtain ⟨fd, scope, params, acc, next, first, lo, lookup, sourceRange, sourceLayout, cursor,
    sub, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := sourceState
  obtain ⟨bj, scope', ps, loEntry, loBody, bodyFirst, label, idEq, previous, lower,
    paramsEq, chargeRec, bodyLayout, savedSub, savedBelow, psLower, bodyLower, bodySlot, psUpper,
    bodyNames, bodyVb, bodyRc⟩ := joins.lookup found
  let edge : Cfg.Edge := {target := bj, args, back := entry.charged}
  let block : Cfg.Block := {params, body := acc.reverse, term := .jump edge}
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Proof.jumpTerm, Cfg.Fun.block?, label, edge, block] using sourceLayout
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  obtain ⟨terminal, targetLookup⟩ := Cfg.Proof.impl_head bodyLayout
  let targetBlock : Cfg.Block := {
    params := ps
    body := Cfg.Proof.spine (skeleton P.base.size bodyFirst entry.body F.ctors slotBase)
    term := terminal }
  have targetLookup' : fd.blocks[bj]? = some targetBlock := by
    simpa only [Cfg.Fun.block?, List.reverse_nil, List.nil_append] using targetLookup
  obtain ⟨original, actual, originalLookup, receipt, actualLookup⟩ := consumed_entry consuming range
  have originalEqual : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst original
  have actualEqual : actual = function := Option.some.inj (actualLookup.symm.trans frame.lookup)
  subst actual
  have member : edge ∈ block.term.edges := by simp [block, Cfg.Term.edges]
  obtain ⟨native, starts, off, chunks, low, pe, le, nativeLookup, layout, start, held,
      nativeLower, edgeOk, back, resolved, reached⟩ :=
    frame.cursor.jump_reaches consuming range lookup frame.lookup blockLookup finished
      (show block.term = .jump edge from rfl) mem context callers
  have length : targetBlock.params.length = values.length := by
    dsimp only [targetBlock]; rw [arity, paramsEq]; simp
  have real := paramsReal fd lookup bj targetBlock targetLookup'
  have fits := termOk_edge (termOk_source consuming rawChecked range lookup blockLookup) member
  rcases consumed_take_edge receipt frame.lookup blockLookup nativeLookup layout start held nativeLower
      member targetLookup' edgeOk resolved sub savedSub frame.words frame.raws fits arguments length real
      reached with failure | success
  · right
    have same : Lir.atState mem context target.fn target.label target.pos target.env callers =
        ({mem, ctx := context, stack := target :: callers} : Lir.State) := by
      cases target; simp_all [Lir.atState]
    rw [same] at failure; exact failure
  · obtain ⟨offset, charges, currentLabel, words, targetEnv, targetStart, labelLower, represented,
      binding, trace, actualBack, costBound, charged, entered, savedEnv, registers, raws,
      lexicalRegisters, lexicalRaws⟩ := success
    let after : Cfg.Frame := { source with
      blk := bj
      rest := targetBlock.body
      env := Own.bindAll source.env (ps.map Prod.fst) values }
    let final : Lir.Frame := {fn := source.fn, label := offset, pos := 0, env := targetEnv}
    have restored : AtSlot slotBase F P after (Own.bindAll entry.env entry.params values)
        (entry.after rest) entry.body .leaf := by
      refine ⟨fd, _, ps, [], bj + 1, bodyFirst, loBody, lookup, sourceRange, bodyLayout, rfl,
        ?_, ?_, bodySlot, SlotSub.leaf slotBase _, bodyNames, bodyVb, bodyRc, ?_⟩
      · rw [paramsEq]; exact Cfg.Proof.Sub.bindAll savedSub _ _
      · apply Cfg.Proof.below_bindAll
          (fun y value hy => Nat.lt_of_lt_of_le (savedBelow y value hy) bodyLower) ?_ values
        intro y hy; rw [paramsEq] at hy
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy; exact psUpper p hp
      · have agree : ∀ y, y < loEntry →
            (Own.bindAll source.env (ps.map Prod.fst) values).get? y = source.env.get? y := by
          intro y hy
          apply Cfg.Proof.bindAll_get_notin
          intro member; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp member
          exact (Nat.not_lt_of_ge (psLower p hp)) hy
        have tail := (previous.agree agree).mono bodyLower
        unfold Own.Plain.JEntry.after
        cases recCase : entry.isRec with
        | false => simpa [recCase] using tail
        | true =>
          simp only [↓reduceIte]
          have self := Joins.cons (e := {entry with charged := true}) (ps := ps) (bj := bj)
            (previous.agree agree) bodyLower paramsEq (fun _ => recCase)
            (by simpa [recCase] using bodyLayout)
            (fun y value hy => by rw [agree y (savedBelow y value hy)]; exact savedSub y value hy)
            savedBelow psLower bodyLower bodySlot psUpper bodyNames bodyVb bodyRc
          simpa [recCase] using self
    have frameArgs := Cfg.Proof.evalArgs_sub sub arguments
    obtain ⟨blockBody, _, actualBlock⟩ := (consumeFunction_parts receipt).2.2.2.2.2 blockLookup
    have compatible := frame.compatible.args (Rt.Proof.edge_live actualBlock member) frameArgs
    have same : Lir.atState mem context target.fn target.label target.pos target.env callers =
        ({mem, ctx := context, stack := target :: callers} : Lir.State) := by
      cases target; simp_all [Lir.atState]
    rw [same] at trace
    refine .inl ⟨after, final, charges + (decide (offset ≤ currentLabel)).toNat, restored,
      ⟨frame.lookup, entered, registers, raws,
        frame.bounded.bindAll _ (frame.bounded.args args frameArgs),
        frame.compatible.bindAll _ _ compatible⟩,
      trace, costBound, rfl, rfl, ?_⟩
    · intro consumedTarget foundTarget
      obtain ⟨targetBody, mapping, actualTarget⟩ := (consumeFunction_parts receipt).2.2.2.2.2 targetLookup'
      rw [foundTarget] at actualTarget; cases actualTarget
      intro init condition left right fused empty
      have originalEmpty : targetBlock.body = [] := empty
      have actualEmpty : targetBody = [] := by
        simpa only [originalEmpty, List.mapM_nil, pure, Except.pure, Except.ok.injEq] using mapping.symm
      obtain ⟨x, op, alts, default, nonempty, _⟩ := Rt.Proof.fusable_some fused
      simp [actualEmpty] at nonempty

private theorem rewriteStmt_user_call_eq (l : Layout) (fs : DropDeep.FunSites)
    {x f : Nat} {as : List Lir.Arg} (hf : f < l.sourceCount) :
    StaticFree.rewriteStmt l fs (.call [x] f as) = .call [x] f as := by
  have hneDec : f ≠ l.decWrapper := by simp only [Layout.decWrapper]; omega
  have hltR : ¬ (l.resetUWrapper 0 ≤ f) := by
    simp only [Layout.resetUWrapper, Layout.init, Layout.incProc]; omega
  unfold StaticFree.rewriteStmt
  cases as with
  | nil => rfl
  | cons a1 rest =>
    cases rest with
    | nil => cases a1 <;> simp [hneDec]
    | cons a2 rest2 =>
      cases rest2 with
      | nil =>
        cases a1 with
        | imm _ => rfl
        | v _ =>
          cases a2 with
          | v _ => rfl
          | imm _ =>
            have hbf : (decide (l.resetUWrapper 0 ≤ f) && decide (f < l.resetUWrapper l.ctors.length)) = false := by
              rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; exact .inl hltR
            simp [hbf]
      | cons _ _ => cases a1 <;> cases a2 <;> rfl

private theorem consumed_entry_words_deep {config : Rt.Config} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func} {sites : DropDeep.ProgramSites}
    (consuming : consumeAll P = .ok pairs)
    (lowered : Rt.Lower.functions (tablesOf P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (main : Nat) {f : Nat} (range : f < P.base.size)
    {fd : Cfg.Fun} {block : Cfg.Block} (lookup : P.base.fun? f = some fd)
    (blockLookup : fd.blocks[0]? = some block)
    {values : List Own.RVal} {words : List Lir.Word} {addresses : AddressMap} {bound : Nat}
    (represented : SlotsRel addresses ((block.params.map Prod.fst).map ((tablesOf P pairs).rawVar f))
      values words)
    (arity : block.params.length = values.length)
    (real : ∀ x ∈ block.params.map Prod.fst, x < bound)
    (mem : X86.Memory) (context : Lir.Word) (callers : List Lir.Frame) :
    let sourceEnv := Own.bindAll .leaf (block.params.map Prod.fst) values
    let lpS := Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main
    let lpD := Public.Spec.deepStage P sites (Public.Spec.rawSource config P pairs) main
    ∃ consumedFd callee targetEnv offset,
      (consumed P pairs).fun? f = some consumedFd ∧
      Lir.enter lpD f words = some callee ∧
      Sem.Star (Lir.semStep lpD) {mem, ctx := context, stack := callee :: callers} 0
        (Lir.atState mem context f offset 0 targetEnv callers) ∧
      ConsumedCursor P pairs lpS {fn := f, blk := 0, rest := block.body, env := sourceEnv}
        {fn := f, label := offset, pos := 0, env := targetEnv} ∧
      FusedWords addresses (Omit (tablesOf P pairs) f consumedFd) bound sourceEnv targetEnv ∧
      RawWords ((tablesOf P pairs).rawVar f) sourceEnv targetEnv := by
  dsimp only
  obtain ⟨original, consumedFd, starts, originalLookup, receipt, consumedLookup, targetLookup, hlow⟩ :=
    Public.Spec.source_raw_layout consuming lowered main range
  have sameOriginal : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst original
  obtain ⟨body', bodyEq, consumedBlock⟩ := (consumeFunction_parts receipt).2.2.2.2.2 blockLookup
  have wordArity : words.length = block.params.length := represented.length_eq.symm.trans arity.symm
  let lpM := Public.Spec.maskedStage P (Public.Spec.rawSource config P pairs) main
  have hfnM : lpM.funcs[f]? = some (Public.Spec.rawSource config P pairs f) := by
    rw [Public.Spec.maskedStage_get_lt P _ main range]; exact targetLookup
  obtain ⟨callee, prior, targetEnv, offset, enteredM, binding, traceM, cursorM⟩ :=
    Cursor.enter consumedLookup hfnM hlow consumedBlock
      (Own.bindAll .leaf (block.params.map Prod.fst) values) words wordArity mem context callers
  have hunm : Public.Spec.isMasked (layoutOf P) f = false :=
    Public.Spec.isMasked_of_lt_source (layoutOf P) range
  have enteredD := Public.Spec.masked_enter_to_deep (sites := sites) hunm enteredM
  have htop : Public.Spec.TopUnmasked (layoutOf P) (Lir.atState mem context f offset 0 targetEnv callers) := by
    simpa [Public.Spec.TopUnmasked, Lir.atState] using hunm
  have traceD := Public.Spec.masked_star_to_deep (sites := sites) traceM htop
  have cursorS : ConsumedCursor P pairs
      (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main)
      {fn := f, blk := 0, rest := block.body, env := Own.bindAll .leaf (block.params.map Prod.fst) values}
      {fn := f, label := offset, pos := 0, env := targetEnv} := by
    refine ⟨body', bodyEq, ?_⟩
    obtain ⟨fd', blk', fn', starts, off, chunk, state, final,
      hfd, hblk, hfn, hl, hst, hheld, hact, hext, hlab, hopen, hsup, hpre, htfn, htlbl, htpos⟩ := cursorM
    refine ⟨fd', blk', fn', starts, off, chunk, state, final,
      hfd, hblk, ?_, hl, hst, hheld, hact, hext, hlab, hopen, hsup, hpre, htfn, htlbl, htpos⟩
    rw [← Public.Spec.maskedStage_get_lt P _ main range]; exact hfn
  refine ⟨consumedFd, callee, targetEnv, offset, consumedLookup, enteredD, traceD, cursorS, ?_⟩
  exact slots_boundParams FusedWords.empty RawWords.empty represented (by simpa using arity) real binding

section Control
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
  {jUniqsMap : Src.NatMap Own.Plain.JUniq} {jDunsMap : Src.NatMap Own.Plain.JDun}
  {sites : DropDeep.ProgramSites}

/-- **`case x alts dflt`** under `DeepOwnedState`. -/
theorem deep_case_result
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    {x : Fir.Var} {alts : List Own.Plain.Alt} {dflt : Option Own.Plain.Code}
    (next : ∀ body : Own.Plain.Code,
      (Own.Plain.eraseCode body).size < (Own.Plain.eraseCode (.case x alts dflt)).size →
      DeepPhysicalCode F P config pairs main clock sourceJoins body borrows bodies uniqs duns sites) :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.case x alts dflt)
      borrows bodies uniqs duns sites := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins
    (.case x (Own.Plain.eraseAlts alts) (Own.Plain.eraseOpt dflt))) F.ctors retUniq retDun iso
    (!Own.Plain.mapHasEnsureUnique bodies)
  rw [Fir.eval_case]
  obtain ⟨hneed, typedAlts, typedOpt⟩ := Own.Plain.checkDeepCode_case before.typed
  cases lookup : sourceEnv.get? x with
  | none => simp only [Sem.Result.ofOption, Sem.Result.bind]; trivial
  | some logical =>
    simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
    cases constructor : logical.asCtor F.known with
    | none => trivial
    | some pair =>
      obtain ⟨key, fields⟩ := pair
      simp only []
      rw [firCase_eval]
      cases selected : firCase key (Own.Plain.eraseAlts alts) (Own.Plain.eraseOpt dflt) with
      | none => trivial
      | some fbody =>
        simp only []
        obtain ⟨body, Γb, chosen, erased, typed, hsitesBody, hΓb⟩ :=
          deep_ownCase_erase x key alts dflt typedAlts typedOpt before.sitesOk.1 before.sitesOk.2 fbody selected
        have havail := Own.Plain.Ctx.need_avail hneed
        obtain ⟨value, actualLogical, ownedLookup, logicalLookup, den⟩ := before.owned.flat.den x havail
        have equal : actualLogical = logical := Option.some.inj (logicalLookup.symm.trans lookup)
        subst actualLogical
        obtain ⟨ownFields, ownCtor, _⟩ :=
          (Own.Plain.Values.asCtor_den F.known den).1 key fields constructor
        have known : (tablesOf P pairs).known = F.known :=
          congrArg Own.Tables.known (generate_tables (checkScopedProgramDeep_generate admission.gate))
        have ctor : value.asCtor (tablesOf P pairs).known H = some (key, ownFields) := by
          rw [known]; exact ownCtor
        obtain ⟨fd, _, _, _, _, _, _, fdLookup, range, _⟩ := before.layout
        have programSize : P.base.size = F.size :=
          generate_size (checkScopedProgramDeep_generate admission.gate)
        have nativeRange : source.fn < P.base.size := by simpa only [programSize] using range
        obtain ⟨original, actual, originalLookup, receipt, actualLookup⟩ :=
          consumed_entry admission.consuming nativeRange
        have originalEqual : original = fd := Option.some.inj (originalLookup.symm.trans fdLookup)
        subst original
        have actualEqual : actual = function :=
          Option.some.inj (actualLookup.symm.trans before.frame.lookup)
        subst actual
        have real := checked_consumed_sup_deep admission.gate range sourceLookup fdLookup receipt
        have frameMask := Public.Spec.frameState_toMasked admission.consuming before.frame
        rcases case_entry_slot admission.consuming admission.switches admission.rawOk before.layout chosen
            frameMask nativeRange real before.fused ownedLookup ctor
            heap.ready.idle.live heap.compatible before.running context callers with
            success | failure
        · obtain ⟨after, final, cost, layout, frameMaskAfter, traceMask, running, sameFn, fused⟩ := success
          have frame := Public.Spec.frameState_ofMasked admission.consuming frameMaskAfter
          have hffn : final.fn = after.fn := by
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htfn, _, _⟩ := frame.cursor
            exact htfn
          have htop : Public.Spec.TopUnmasked (layoutOf P)
              { mem := memory, ctx := context, stack := final :: callers } := by
            show Public.Spec.isMasked (layoutOf P) final.fn = false
            rw [hffn, sameFn]
            exact Public.Spec.isMasked_of_lt_source (layoutOf P) nativeRange
          have trace := Public.Spec.masked_star_to_deep (sites := sites) traceMask htop
          have caseScope : Own.Plain.scopeOk (Own.Plain.signatures F) live
              (Own.Plain.stackArities sourceJoins)
              (.case x (Own.Plain.eraseAlts alts) (Own.Plain.eraseOpt dflt)) = true := before.scope
          have parts : x ∈ live ∧ Own.Plain.scopeAlts (Own.Plain.signatures F) live
              (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseAlts alts) = true ∧
              Own.Plain.scopeOpt (Own.Plain.signatures F) live (Own.Plain.stackArities sourceJoins)
                (Own.Plain.eraseOpt dflt) = true := by
            simpa [Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using caseScope
          have ownedB : Own.Plain.DeepOwnedState (Own.Plain.signatures F) H external live Γb
              sourceEnv ownedEnv roots lex Δ sourceJoins ownedJoins borrows uniqs duns retUniq
              retDun F.ctors F.known iso rslots slotVals jUniqs jDuns
              (!Own.Plain.mapHasEnsureUnique bodies) := by
            rcases hΓb with rfl | rfl
            · exact before.owned
            · exact before.owned.setCtor parts.1 ownedLookup ownCtor
          have hpbrwB : Γb.ctx.pbrw = Γ.ctx.pbrw := by rcases hΓb with rfl | rfl <;> rfl
          have activation : DeepActivation F P pairs
              (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main) H addresses
              external live Γb Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins body
              (funcFirst bodies after.fn sourceFunction) function after final
              borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
              (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD after.fn {}) :=
            ⟨ownedB, typed, layout, by simpa only [sameFn] using frame,
              by rw [erased]; exact firCase_scope parts.2.1 parts.2.2 selected, running, fused,
              by simpa only [sameFn] using hsitesBody,
              by simpa only [sameFn, hpbrwB] using before.sitesStack⟩
          have smaller : (Own.Plain.eraseCode body).size <
              (Own.Plain.eraseCode (.case x alts dflt)).size := by
            have size := firCase_size selected
            rw [erased]; simp only [Own.Plain.eraseCode, Fir.Code.size]; omega
          rw [← erased]
          exact DeepResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
            (Own.Plain.IsoPreserved.refl H iso) (HeapHistory.refl _ _) (by omega)
            (next body smaller H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns
              live Γb Δ sourceEnv ownedEnv roots lex ownedJoins sourceFunction function after final
              memory context base bump limit regionBytes slots lists callers
              (by simpa only [sameFn] using sourceLookup) activation heap)
        · exact DeepResultAt.of_fails (Public.Spec.masked_fails_to_deep (sites := sites) failure)

/-- **`jmp j args`** under `DeepOwnedState`. -/
theorem deep_jump_result
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    (smaller : ∀ k, k < clock → DeepPhysicalAtClock F P config pairs main k borrows bodies uniqs duns sites)
    {j : Fir.JoinId} {args : List Fir.Arg}
    (next : ∀ entry rest, Fir.lookupJ j sourceJoins = some (entry, rest) → entry.charged = false →
      ∀ body : Own.Plain.Code, Own.Plain.eraseCode body = entry.body →
        DeepPhysicalCode F P config pairs main clock (entry.after rest) body borrows bodies uniqs duns sites) :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.jmp j args)
      borrows bodies uniqs duns sites := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins (.jmp j args))
    F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies)
  rw [Fir.eval_jmp]
  obtain ⟨captured, Γ₁, Γ₂, hΔ, h1, h2, h3⟩ := Own.Plain.checkDeepCode_jmp before.typed
  cases found : Fir.lookupJ j sourceJoins with
  | none => simp only [Sem.Result.ofOption, Sem.Result.bind]; trivial
  | some pair =>
    obtain ⟨entry, rest⟩ := pair
    simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
    obtain ⟨vs, ws, eo, resto, ownArgs, sourceArgs, lengths, ownedLookup, params, charged, body⟩ :=
      deep_jump_body_sites before.owned before.sitesStack hΔ h1 h2 h3 found
    obtain ⟨skeys, hsk, hsr⟩ := before.owned.flat.slotRoots
    have hsnil : skeys = [] := by
      obtain ⟨h1C, _⟩ := DeepCtx.takeOwnedUniqDunArgs_ctx h1
      obtain ⟨h2C, _⟩ := DeepCtx.takeVars_ctx h2
      have hr1 : Γ₁.ctx.rset = Γ.ctx.rset := (Own.Plain.Ctx.takeOwnedUniqueArgs_weaker h1C).rset
      exact (hsk.same ((Own.Plain.Ctx.takeVars_weaker h2C).rset.trans hr1)).closed_nil
        (Own.Plain.closed_rset h3)
    subst hsnil
    have hsv := Own.Plain.EnvRoots.nil_inv hsr
    subst hsv
    simp only [sourceArgs, Sem.Result.bind_ok]
    by_cases length : ws.length = entry.params.length
    · obtain ⟨Δb, Γb, lexd, lexb, owned', state, typed, erased, scope, hsitesBody, sitesStackB⟩ := body length
      have refs : Own.Plain.SameRefs roots owned' := by
        have h1 := balance_sameRefs before.owned.flat.counts state.flat.counts
        intro l; have := h1 l; simpa using this
      have sourceRange : source.fn < F.size := by
        obtain ⟨_, _, _, _, _, _, _, _, range, _⟩ := before.layout; exact range
      have programSize : P.base.size = F.size :=
        generate_size (checkScopedProgramDeep_generate admission.gate)
      have nativeRange : source.fn < P.base.size := by simpa only [programSize] using sourceRange
      have arity : vs.length = eo.params.length := by rw [params, lengths]; exact length
      have realParams : ∀ fd, P.base.fun? source.fn = some fd →
          ∀ (label : Nat) (block : Cfg.Block), fd.blocks[label]? = some block →
            ∀ x ∈ block.params.map Prod.fst, x < funcFirst bodies source.fn sourceFunction :=
        fun fd fdLookup label block blockLookup =>
          checked_block_params_deep admission.gate sourceRange sourceLookup fdLookup blockLookup
      have frameMask := Public.Spec.frameState_toMasked admission.consuming before.frame
      rcases jump_entry_slot admission.consuming admission.rawOk before.layout ownedLookup ownArgs arity
          frameMask nativeRange realParams before.running memory context callers with
          entered | failure
      · obtain ⟨after, final, cost, afterLayout, afterFrameMask, traceMask, costBound, running, sameFn,
          fused⟩ := entered
        have afterFrame := Public.Spec.frameState_ofMasked admission.consuming afterFrameMask
        have hffn : final.fn = after.fn := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htfn, _, _⟩ := afterFrame.cursor
          exact htfn
        have htop : Public.Spec.TopUnmasked (layoutOf P)
            { mem := memory, ctx := context, stack := final :: callers } := by
          show Public.Spec.isMasked (layoutOf P) final.fn = false
          rw [hffn, sameFn]
          exact Public.Spec.isMasked_of_lt_source (layoutOf P) nativeRange
        have trace := Public.Spec.masked_star_to_deep (sites := sites) traceMask htop
        have activation : DeepActivation F P pairs
            (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main) H addresses
            external (lexd ++ entry.params) Γb Δb (Fir.bindAll entry.env entry.params ws)
            (Own.bindAll eo.env eo.params vs) owned' lexb (entry.after rest) (eo.after resto)
            eo.body (funcFirst bodies after.fn sourceFunction) function after final
            borrows uniqs duns retUniq retDun iso .leaf [] jUniqs jDuns
            (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD after.fn {}) :=
          ⟨state, typed, afterLayout, by simpa only [sameFn] using afterFrame,
            by rw [erased]; exact scope, running, fused,
            by simpa only [sameFn] using hsitesBody,
            by simpa only [sameFn] using sitesStackB⟩
        have heap' : HeapState P pairs H addresses memory external (owned' ++ [])
            context base bump limit regionBytes slots lists :=
          ⟨by simpa only [List.append_nil] using (by rw [← holdRoots_sameRefs refs]; simpa using heap.ready),
            heap.ordered, heap.compatible, heap.extent⟩
        have lookupAfter : F.fun? after.fn = some sourceFunction := by
          simpa only [sameFn] using sourceLookup
        have hreach := Own.Plain.ReachablePreserved.refl H external
        have hiso := Own.Plain.IsoPreserved.refl H iso
        have history : HeapHistory H.size addresses H.size addresses := ⟨Nat.le_refl _, fun _ _ => rfl⟩
        simp only [Fir.jumpTo, length, ↓reduceIte]
        rw [← erased]
        cases isCharged : entry.charged with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact DeepResultAt.prefix trace hreach hiso history (by omega)
            (next entry rest found isCharged eo.body erased H addresses external retUniq retDun iso
              .leaf [] jUniqs jDuns (lexd ++ entry.params) Γb Δb _ _ owned' lexb _ sourceFunction
              function after final memory context base bump limit regionBytes slots lists callers
              lookupAfter activation heap')
        | true =>
          simp only [↓reduceIte]
          apply DeepResultAt.charge trace
            (by simpa only [charged, isCharged, Bool.toNat_true] using costBound)
            hreach hiso history
          intro k clockEq
          exact smaller k (by omega) (entry.after rest) eo.body H addresses external retUniq retDun
            iso .leaf [] jUniqs jDuns (lexd ++ entry.params) Γb Δb _ _ owned' lexb _ sourceFunction
            function after final memory context base bump limit regionBytes slots lists callers
            lookupAfter activation heap'
      · exact DeepResultAt.of_fails (Public.Spec.masked_fails_to_deep (sites := sites) failure)
    · simp only [Fir.jumpTo, length, ↓reduceIte]; trivial

/-! ## Function Entry & Self-Tail Entry Activations -/

theorem checked_deep_owned_body
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {f : Nat} {source : Fir.Fun} (sourceLookup : F.fun? f = some source) :
    ∃ body, f < F.size ∧ bodies.get? f = some body ∧ Own.Plain.eraseCode body = source.body ∧
      checkDeepCode .leaf
        (DeepCtx.entryWith (source.params.map Prod.fst) (borrows.getD f [])
          (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1)
        body borrows uniqs duns (uniqs.getD f ([], false)).2 (duns.getD f ([], false)).2
        F.ctors F.known (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf)
        (!Own.Plain.mapHasEnsureUnique bodies) false = .ok () ∧
      Own.Plain.fresh [] (source.params.map Prod.fst) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (source.params.map Prod.fst)
        (Own.Plain.stackArities []) (Own.Plain.eraseCode body) = true := by
  have range := checkScopedProgramDeep_dense checked sourceLookup
  obtain ⟨domain, _, checkedBodies, _, _, _⟩ := checkScopedProgramDeep_ownedParts checked
  obtain ⟨body, bodyLookup, erased, typed⟩ := checkedBodies f source range sourceLookup
  obtain ⟨_, fresh, scope⟩ := Own.Plain.programDomain_function domain range sourceLookup
  refine ⟨body, range, bodyLookup, erased, typed, fresh, ?_⟩
  rw [erased]; exact scope

theorem deep_entry_activation
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    (hsites : DeepSitesProgramOk F bodies borrows uniqs duns jUniqsMap jDunsMap sites)
    (consuming : consumeAll P = .ok pairs)
    (lowered : Rt.Lower.functions (tablesOf P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok functions)
    (main : Nat) {f : Nat} {source : Fir.Fun} (sourceLookup : F.fun? f = some source)
    {H : Own.Heap} {external : Nat → Nat} {addresses : AddressMap} {iso : Nat → Prop}
    {values : List Own.RVal} {logical : List Fir.Val} {words : List Lir.Word}
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Balance H external (Own.Plain.selectOwnedVals (borrows.getD f []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD f []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f []) (uniqs.getD f ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD f []) values) v
        (!Own.Plain.mapHasEnsureUnique bodies))
    (hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f [])
        (Own.Plain.zipAnd (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1) values →
      Own.Plain.DeepUniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD f []) values) v
        (!Own.Plain.mapHasEnsureUnique bodies))
    (hisoC : Own.Plain.IsoClosed H iso)
    (hisoArgs : ∀ k, iso k → ∀ v, v ∈ values → v ≠ .loc k)
    (represented : SlotsRel addresses ((tablesOf P pairs).rawParams f 0) values words)
    (compatible : ∀ value ∈ values, ValueCtorOk (tablesOf P pairs) value)
    (arity : values.length = source.params.length)
    (mem : X86.Memory) (context : Lir.Word) (callers : List Lir.Frame) :
    let lpS := Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main
    let lpD := Public.Spec.deepStage P sites (Public.Spec.rawSource config P pairs) main
    let params := source.params.map Prod.fst
    let bs := borrows.getD f []
    let us := (uniqs.getD f ([], false)).1
    let retU := (uniqs.getD f ([], false)).2
    let ds := (duns.getD f ([], false)).1
    let retD := (duns.getD f ([], false)).2
    ∃ fd block consumedFd callee targetEnv offset body,
      P.base.fun? f = some fd ∧ fd.blocks[0]? = some block ∧
      Own.Plain.eraseCode body = source.body ∧
      Lir.enter lpD f words = some callee ∧
      Sem.Star (Lir.semStep lpD) {mem, ctx := context, stack := callee :: callers} 0
        (Lir.atState mem context f offset 0 targetEnv callers) ∧
      DeepActivation F P pairs lpS H addresses external params (DeepCtx.entryWith params bs us ds) .leaf
        (Fir.bindAll .leaf params logical) (Own.bindAll .leaf params values)
        (Own.Plain.selectOwnedVals bs values) [] [] []
        body (funcFirst bodies f source) consumedFd
        {fn := f, blk := 0, rest := block.body, env := Own.bindAll .leaf params values}
        {fn := f, label := offset, pos := 0, env := targetEnv}
        borrows uniqs duns retU retD iso .leaf []
        (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf)
        (!Own.Plain.mapHasEnsureUnique bodies) source.vars (sites.getD f {}) := by
  dsimp only
  obtain ⟨body, range, bodyLookup, erased, typed, fresh, scope⟩ :=
    checked_deep_owned_body checked sourceLookup
  have generation := checkScopedProgramDeep_generate checked
  have rangeP : f < P.base.size := by rw [generate_size generation]; exact range
  obtain ⟨fd, block, lookup, blockLookup, params, length, _, bounds⟩ :=
    checked_entry_block_deep checked range sourceLookup bodyLookup
  have real := functionBounds_params bounds blockLookup
  rw [rawParams_consumed consuming rangeP lookup blockLookup] at represented
  obtain ⟨consumedFd, callee, targetEnv, offset, consumedLookup, entered, trace, cursor, registers,
    raws⟩ :=
    consumed_entry_words_deep (sites := sites) consuming lowered main rangeP lookup blockLookup represented
      (length.trans arity.symm) real mem context callers
  rw [params] at cursor registers raws
  have atEntry := checked_entry_at_deep_slot checked range sourceLookup bodyLookup
    lookup blockLookup values
  refine ⟨fd, block, consumedFd, callee, targetEnv, offset, body, lookup, blockLookup, erased,
    entered, trace, ?_⟩
  refine ⟨Own.Plain.deepOwnedState_entry_exact (Own.Plain.signatures F) H external _
      (borrows.getD f []) (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1
      values logical den (by simpa using arity) fresh balance hbrw borrows uniqs duns
      (uniqs.getD f ([], false)).2 (duns.getD f ([], false)).2 F.ctors F.known iso
      (!Own.Plain.mapHasEnsureUnique bodies) huniq hdun hisoC hisoArgs
      (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf),
    typed, atEntry, ⟨consumedLookup, cursor, registers, raws,
      (Own.Plain.envBounded_empty H.size).bindAll _ (Own.Plain.dens_bounded den),
      FusedCtorOk.empty.bindAll _ _ compatible⟩,
    scope, rfl, ?_, hsites range sourceLookup bodyLookup, .nil _ _ _ _⟩
  intro actualBlock actualBlockLookup
  obtain ⟨original, actual, originalLookup, receipt, actualLookup⟩ := consumed_entry consuming rangeP
  have sameOriginal : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst original
  have sameActual : actual = consumedFd := Option.some.inj (actualLookup.symm.trans consumedLookup)
  subst actual
  obtain ⟨body', bodyRun, entryBlock⟩ := (consumeFunction_parts receipt).2.2.2.2.2 blockLookup
  have sameBlock : actualBlock = {block with body := body'} :=
    Option.some.inj (actualBlockLookup.symm.trans entryBlock)
  subst actualBlock
  intro init condition left right fused empty
  have emptyBody : block.body = [] := empty
  rw [emptyBody] at bodyRun
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at bodyRun
  have bodyNil : body' = [] := bodyRun.symm
  obtain ⟨x, op, alts, default, actualBody, _⟩ := Rt.Proof.fusable_some fused
  simp only [bodyNil] at actualBody
  have lengths := congrArg List.length actualBody
  simp at lengths

theorem deep_self_entry_activation
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    (hsites : DeepSitesProgramOk F bodies borrows uniqs duns jUniqsMap jDunsMap sites)
    (consuming : consumeAll P = .ok pairs)
    (rawChecked : Raw.rawOk P.raw (consumed P pairs) = true)
    {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat} {iso : Nat → Prop}
    {source : Cfg.Frame} {target : Lir.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {rslots : Src.NatMap Own.RVal}
    {args : List Fir.Arg} {sourceFunction : Fir.Fun} {function : Cfg.Fun}
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (sourceState : AtSlot sourceFunction.vars F P source ρ saved (.tcall source.fn args) rslots)
    (frame : FrameState P pairs (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main)
      addresses H.size (funcFirst bodies source.fn sourceFunction) function source target)
    {fields : List RVal} {logical : List Fir.Val}
    (arguments : Own.evalArgs ρ args = some fields)
    (den : Sem.Forall2 (Own.Proof.Den H) fields logical)
    (balance : Balance H external (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD source.fn []) fields →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD source.fn [])
        (uniqs.getD source.fn ([], false)).1 fields →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields) v
        (!Own.Plain.mapHasEnsureUnique bodies))
    (hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD source.fn [])
        (Own.Plain.zipAnd (uniqs.getD source.fn ([], false)).1 (duns.getD source.fn ([], false)).1) fields →
      Own.Plain.DeepUniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields) v
        (!Own.Plain.mapHasEnsureUnique bodies))
    (hisoC : Own.Plain.IsoClosed H iso)
    (hisoArgs : ∀ k, iso k → ∀ v, v ∈ fields → v ≠ .loc k)
    (arity : fields.length = sourceFunction.params.length)
    (running : target.dsts = []) (mem : X86.Memory) (context : Lir.Word)
    (callers : List Lir.Frame) :
    let lpS := Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main
    let lpD := Public.Spec.deepStage P sites (Public.Spec.rawSource config P pairs) main
    let bs := borrows.getD source.fn []
    let us := (uniqs.getD source.fn ([], false)).1
    let retU := (uniqs.getD source.fn ([], false)).2
    let ds := (duns.getD source.fn ([], false)).1
    let retD := (duns.getD source.fn ([], false)).2
    (∃ after final cost body,
      Own.Plain.eraseCode body = sourceFunction.body ∧
      DeepActivation F P pairs lpS H addresses external (sourceFunction.params.map Prod.fst)
        (DeepCtx.entryWith (sourceFunction.params.map Prod.fst) bs us ds) .leaf
        (Fir.bindAll .leaf (sourceFunction.params.map Prod.fst) logical)
        (Own.bindAll .leaf (sourceFunction.params.map Prod.fst) fields)
        (Own.Plain.selectOwnedVals bs fields) [] [] []
        body (funcFirst bodies source.fn sourceFunction) function after final
        borrows uniqs duns retU retD iso .leaf []
        (jUniqsMap.getD source.fn .leaf) (jDunsMap.getD source.fn .leaf)
        (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD source.fn {}) ∧
      after.fn = source.fn ∧
      Sem.Star (Lir.semStep lpD) {mem, ctx := context, stack := target :: callers} cost
        {mem, ctx := context, stack := final :: callers} ∧ 1 ≤ cost) ∨
    Sem.Fails (Lir.semStep lpD) {mem, ctx := context, stack := target :: callers} := by
  obtain ⟨fd, scopeNames, params, acc, next, supply, low, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, names, vb, rc, joins⟩ := sourceState
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  let edge : Cfg.Edge := {target := 0, args, back := true}
  let block : Cfg.Block := {params, body := acc.reverse, term := .jump edge}
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Proof.tcallTerm, ↓reduceIte, Cfg.Fun.block?] using layout
  have member : edge ∈ block.term.edges := by simp [block, Cfg.Term.edges]
  have programSize : P.base.size = F.size :=
    generate_size (checkScopedProgramDeep_generate checked)
  have nativeRange : source.fn < P.base.size := by simpa only [programSize] using range
  obtain ⟨body, _, bodyLookup, erased, typed, fresh, sourceScope⟩ :=
    checked_deep_owned_body checked sourceLookup
  obtain ⟨entryFd, entryBlock, entryLookup, entryBlockLookup, entryParams, entryLength, _, bounds⟩ :=
    checked_entry_block_deep checked range sourceLookup bodyLookup
  have sameEntry : entryFd = fd := Option.some.inj (entryLookup.symm.trans lookup)
  subst entryFd
  obtain ⟨original, actual, originalLookup, receipt, actualLookup⟩ := consumed_entry consuming nativeRange
  have sameOriginal : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst original
  have sameActual : actual = function := Option.some.inj (actualLookup.symm.trans frame.lookup)
  subst actual
  have frameMask := Public.Spec.frameState_toMasked consuming frame
  obtain ⟨native, starts, off, chunks, lowLabel, pe, le, nativeLookup, lowering, start, held,
      nativeLower, edgeOk, back, resolved, reached⟩ :=
    frameMask.cursor.jump_reaches consuming nativeRange lookup frameMask.lookup blockLookup finished rfl mem context callers
  have length : entryBlock.params.length = fields.length := entryLength.trans arity.symm
  have fits := termOk_edge (termOk_source consuming rawChecked nativeRange lookup blockLookup) member
  rcases consumed_take_edge receipt frameMask.lookup blockLookup nativeLookup lowering start held nativeLower
      member entryBlockLookup edgeOk resolved sub (Cfg.Proof.sub_leaf source.env) frameMask.words frameMask.raws
      fits arguments length (functionBounds_params bounds entryBlockLookup) reached with failure | success
  · right
    have same : Lir.atState mem context target.fn target.label target.pos target.env callers =
        {mem, ctx := context, stack := target :: callers} := by
      cases target; simp_all [Lir.atState]
    rw [same] at failure
    exact Public.Spec.masked_fails_to_deep (sites := sites) failure
  · obtain ⟨offset, charges, label, argumentWords, targetEnv, targetStart, labelLower, represented,
      binding, traceMask, actualBack, costBound, charged, enteredMask, savedSub, registers, raws,
      lexicalWords, lexicalRaws⟩ := success
    have frameArgs := Cfg.Proof.evalArgs_sub sub arguments
    obtain ⟨blockBody, _, actualBlock⟩ := (consumeFunction_parts receipt).2.2.2.2.2 blockLookup
    have compatible := frame.compatible.args (Rt.Proof.edge_live actualBlock member) frameArgs
    have entryAt := checked_entry_at_deep_slot checked range sourceLookup bodyLookup
      lookup entryBlockLookup fields
    have entryAt' := entryAt.extend (Cfg.Proof.Sub.bindAll (Cfg.Proof.sub_leaf source.env)
      (sourceFunction.params.map Prod.fst) fields)
    rw [entryParams] at enteredMask registers raws savedSub lexicalWords lexicalRaws
    let after : Cfg.Frame := {
      fn := source.fn, blk := 0, rest := entryBlock.body
      env := Own.bindAll source.env (sourceFunction.params.map Prod.fst) fields }
    let final : Lir.Frame := {fn := source.fn, label := offset, pos := 0, env := targetEnv}
    have afterFrameMask : FrameState P pairs
        (Public.Spec.maskedStage P (Public.Spec.rawSource config P pairs) main)
        addresses H.size (funcFirst bodies source.fn sourceFunction) function after final :=
      ⟨frameMask.lookup, enteredMask, registers, raws,
        frame.bounded.bindAll _ (Own.Plain.dens_bounded den),
        frame.compatible.bindAll _ _ compatible⟩
    have afterFrame := Public.Spec.frameState_ofMasked consuming afterFrameMask
    have same : Lir.atState mem context target.fn target.label target.pos target.env callers =
        {mem, ctx := context, stack := target :: callers} := by
      cases target; simp_all [Lir.atState]
    rw [same] at traceMask
    have htop : Public.Spec.TopUnmasked (layoutOf P)
        { mem := mem, ctx := context, stack := final :: callers } := by
      show Public.Spec.isMasked (layoutOf P) final.fn = false
      exact Public.Spec.isMasked_of_lt_source (layoutOf P) nativeRange
    have trace := Public.Spec.masked_star_to_deep (sites := sites) traceMask htop
    refine .inl ⟨after, final, charges + (decide (offset ≤ label)).toNat, body, erased, ?_, rfl,
      trace, costBound⟩
    refine ⟨Own.Plain.deepOwnedState_entry_exact (Own.Plain.signatures F) H external _
        (borrows.getD source.fn []) (uniqs.getD source.fn ([], false)).1 (duns.getD source.fn ([], false)).1
        fields logical den (by simpa using arity) fresh balance hbrw borrows uniqs duns
        (uniqs.getD source.fn ([], false)).2 (duns.getD source.fn ([], false)).2 F.ctors F.known iso
        (!Own.Plain.mapHasEnsureUnique bodies) huniq hdun hisoC hisoArgs
        (jUniqsMap.getD source.fn .leaf) (jDunsMap.getD source.fn .leaf),
      typed, entryAt', afterFrame, sourceScope, rfl, ?_,
      hsites range sourceLookup bodyLookup, .nil _ _ _ _⟩
    intro consumedTarget foundTarget
    obtain ⟨entryBody, mapping, actualTarget⟩ :=
      (consumeFunction_parts receipt).2.2.2.2.2 entryBlockLookup
    rw [foundTarget] at actualTarget; cases actualTarget
    intro init condition left right fused empty
    have originalEmpty : entryBlock.body = [] := empty
    have actualEmpty : entryBody = [] := by
      simpa only [originalEmpty, List.mapM_nil, pure, Except.pure, Except.ok.injEq] using mapping.symm
    obtain ⟨x, op, alts, default, nonempty, _⟩ := Rt.Proof.fusable_some fused
    simp [actualEmpty] at nonempty

/-! ## Tail Calls and Regular Calls -/

/-- **`tcall f args`** under `DeepOwnedState`. -/
theorem deep_tail_result
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    (hsites : DeepSitesProgramOk F bodies borrows uniqs duns jUniqsMap jDunsMap sites)
    (smaller : ∀ k, k < clock → DeepPhysicalAtClock F P config pairs main k borrows bodies uniqs duns sites)
    {f : Fir.FunId} {args : List Fir.Arg} :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.tcall f args)
      borrows bodies uniqs duns sites := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins (.tcall f args))
    F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies)
  have scope : (Own.Plain.signatures F).lookup f = some args.length ∧
      args.all (Own.Plain.argIn live) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true] using before.scope
  obtain ⟨calleeSource, calleeRange, calleeLookup, calleeArity⟩ :=
    Own.Plain.signatures_lookup scope.1
  obtain ⟨hretU, hretD, Γ₁, taken, htb, closed⟩ := Own.Plain.checkDeepCode_tcall before.typed
  obtain ⟨htC, _⟩ := DeepCtx.takeOwnedUniqDunArgs_ctx taken
  let bs := borrows.getD f []
  let us := (uniqs.getD f ([], false)).1
  let retU := (uniqs.getD f ([], false)).2
  let ds := (duns.getD f ([], false)).1
  let retD := (duns.getD f ([], false)).2
  obtain ⟨fields, logical, owned₁, ownArgs, sourceArgs, den, inv₁, refs, hw₁, hbrw, huniq, havArgs⟩ :=
    Own.Plain.takeOwnedUniqueArgs_tail_sem before.owned.flat htC htb closed
  obtain ⟨toks₁, tokens₁, roots₁⟩ := inv₁.roots
  have none := Own.Plain.closed_nil tokens₁ closed
  subst none
  have empty := Own.Plain.EnvRoots.nil_inv roots₁
  subst empty
  obtain ⟨skeys, hsk, hsr⟩ := before.owned.flat.slotRoots
  have hsnil := (hsk.same hw₁.rset).closed_nil (Own.Plain.closed_rset closed)
  subst hsnil
  have hsv := Own.Plain.EnvRoots.nil_inv hsr
  subst hsv
  have hisoArgs : ∀ l, iso l → ∀ v, v ∈ fields → v ≠ .loc l := by
    intro l hl v hv hEq; subst hEq
    obtain ⟨a, hma, ha⟩ := deep_evalArgs_mem_arg ownArgs (.loc l) hv
    cases a with
    | lit _ | erased => simp [Own.evalArg] at ha
    | var y => exact before.owned.isoNoVar l hl y (havArgs y hma) ha
  have hdunCall : ∀ v, v ∈ Own.Plain.selectUniqueVals bs (Own.Plain.zipAnd us ds) fields →
      Own.Plain.DeepUniqVal F.ctors H external (Own.Plain.selectOwnedVals bs fields) v
        (!Own.Plain.mapHasEnsureUnique bodies) := by
    intro v hv
    have hdv0 := Own.Plain.takeOwnedUniqDunArgs_deepUniq before.owned.dunOk ownArgs taken v
      (deep_selectUniqueVals_zipAnd bs us ds fields v hv).2
    exact ⟨hdv0.1.sameRefs (fun l => by simpa using refs l), hdv0.2⟩
  have refs' : Own.Plain.SameRefs roots (Own.Plain.selectOwnedVals bs fields) := by simpa using refs
  have balance : Balance H external (Own.Plain.selectOwnedVals bs fields) :=
    refs'.balance (by simpa using before.owned.flat.counts)
  have calleeHeap : HeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals bs fields ++ []) context base bump limit regionBytes slots lists :=
    ⟨by simpa only [List.append_nil] using (by rw [← holdRoots_sameRefs refs']; simpa using heap.ready),
      heap.ordered, heap.compatible, heap.extent⟩
  have arity := source_call_arity scope.1 calleeLookup sourceArgs
  have fieldsArity : fields.length = calleeSource.params.length :=
    (Own.evalArgs_length ownedEnv ownArgs).trans calleeArity.symm
  have lexical := before.lexical.1
  have frameArgs : Own.evalArgs source.env args = some fields := Cfg.Proof.evalArgs_sub lexical ownArgs
  have hreach := Own.Plain.ReachablePreserved.refl H external
  have hiso := Own.Plain.IsoPreserved.refl H iso
  have history : HeapHistory H.size addresses H.size addresses := ⟨Nat.le_refl _, fun _ _ => rfl⟩
  rw [Fir.eval_tcall, sourceArgs]
  simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
  rw [Fir.evalCall_of F clock calleeLookup logical]
  unfold Fir.callFun
  simp only [arity, ↓reduceIte]
  have entryLayout := before.layout
  obtain ⟨fd, scopeNames, params, acc, next, supply, low, lookup, sourceRange, layout, cursor,
    sub, below, loSlot, slotSub, names, vb, rc, saved⟩ := before.layout
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  let sourceBlock : Cfg.Block :=
    {params, body := acc.reverse, term := Cfg.Proof.tcallTerm source.fn f args}
  have blockLookup : fd.blocks[source.blk]? = some sourceBlock := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Fun.block?] using layout
  have programSize : P.base.size = F.size :=
    generate_size (checkScopedProgramDeep_generate admission.gate)
  have nativeRange : source.fn < P.base.size := by simpa only [programSize] using sourceRange
  by_cases self : f = source.fn
  · subst f
    have sameCallee : calleeSource = sourceFunction :=
      Option.some.inj (calleeLookup.symm.trans sourceLookup)
    subst calleeSource
    rcases deep_self_entry_activation admission.gate hsites admission.consuming admission.rawOk
        sourceLookup entryLayout before.frame ownArgs den balance hbrw huniq hdunCall
        before.owned.isoClosed hisoArgs fieldsArity before.running memory context callers with
        entered | failure
    · obtain ⟨after, final, cost, body, erased, activation, sameFn, trace, charged⟩ := entered
      apply DeepResultAt.charge trace charged hreach hiso history
      intro next' clockEq
      have execution := smaller next' (by omega) [] body H addresses external retU retD iso .leaf []
        (jUniqsMap.getD source.fn .leaf) (jDunsMap.getD source.fn .leaf)
        (sourceFunction.params.map Prod.fst)
        (DeepCtx.entryWith (sourceFunction.params.map Prod.fst) bs us ds) .leaf
        (Fir.bindAll .leaf (sourceFunction.params.map Prod.fst) logical)
        (Own.bindAll .leaf (sourceFunction.params.map Prod.fst) fields)
        (Own.Plain.selectOwnedVals bs fields) [] [] sourceFunction
        function after final memory context base bump limit regionBytes slots lists callers
        (by rw [sameFn]; exact sourceLookup) (by simpa only [sameFn] using activation) calleeHeap
      rw [erased] at execution
      exact DeepResultAt.weaken (fun hr => ⟨hretU hr, rfl, rfl⟩) (fun hr => ⟨hretD hr, rfl, rfl⟩)
        (fun _ h => h) rfl execution
    · exact DeepResultAt.of_fails failure
  · have terminal : sourceBlock.term = .tcall f args := by
      simp [sourceBlock, Cfg.Proof.tcallTerm, self]
    obtain ⟨original, actual, originalLookup, receipt, consumedLookup⟩ :=
      consumed_entry admission.consuming nativeRange
    have sameOriginal : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
    subst original
    have sameActual : actual = function :=
      Option.some.inj (consumedLookup.symm.trans before.frame.lookup)
    subst actual
    obtain ⟨consumedBody, _, consumedBlock⟩ :=
      (consumeFunction_parts receipt).2.2.2.2.2 blockLookup
    have argsLive : ∀ arg ∈ args, Rt.Proof.LiveArg (Rt.Proof.Fused (tablesOf P pairs) function) arg :=
      fused_term_live consumedBlock (fun x member => by
        simp only [Rt.Proof.otherUses, List.mem_append]
        exact .inr (by simpa [sourceBlock, Cfg.Proof.tcallTerm, self, Cfg.Check.termVars]
          using Rt.Proof.argVars_of_mem member))
    have compatible := before.frame.compatible.args argsLive frameArgs
    have htfn : target.fn = source.fn := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htfn, _, _⟩ := before.frame.cursor
      exact htfn
    have frameMask := Public.Spec.frameState_toMasked admission.consuming before.frame
    obtain ⟨rest, consumeRest, position⟩ := frameMask.cursor
    rw [finished] at consumeRest
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
    subst rest
    have fits := tcall_fits admission.consuming admission.rawOk nativeRange lookup blockLookup terminal
    rcases position.tail_receipt frameMask.lookup consumedBlock rfl terminal frameMask.words
        frameMask.raws fits frameArgs before.running memory context callers with success | failure
    · obtain ⟨argumentWords, nativeFunction, output, operands, represented, functionLookupM,
        outputLookup, pos, term, evaluated⟩ := success
      have functionLookupS :
          (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main).funcs[target.fn]? =
          some nativeFunction := by
        rw [← Public.Spec.maskedStage_get_lt P _ main (htfn ▸ nativeRange)]
        exact functionLookupM
      have hfnSrc : nativeFunction = Public.Spec.rawSource config P pairs target.fn := by
        rw [Public.Spec.sourceStage_get] at functionLookupS
        simp only [htfn ▸ nativeRange, ↓reduceIte, Option.some.injEq] at functionLookupS
        exact functionLookupS.symm
      have functionLookupD :
          (Public.Spec.deepStage P sites (Public.Spec.rawSource config P pairs) main).funcs[target.fn]? =
          some (StaticFree.rewriteFunc (layoutOf P) (sites.getD target.fn {}) nativeFunction) := by
        rw [Public.Spec.deepStage_get_lt P sites _ main (htfn ▸ nativeRange), hfnSrc]
      have outputLookupD :
          (StaticFree.rewriteFunc (layoutOf P) (sites.getD target.fn {}) nativeFunction).blocks[target.label]? =
          some (StaticFree.rewriteBlock (layoutOf P) (sites.getD target.fn {}) output) := by
        simp [StaticFree.rewriteFunc, List.getElem?_toArray, List.getElem?_map, Array.getElem?_toList,
          outputLookup]
      have posD : target.pos = (StaticFree.rewriteBlock (layoutOf P) (sites.getD target.fn {}) output).body.size := by
        simpa [StaticFree.rewriteBlock] using pos
      have termD : (StaticFree.rewriteBlock (layoutOf P) (sites.getD target.fn {}) output).term =
          .tail f operands := term
      obtain ⟨originalFd, block, consumedFd, callee, targetEnv, offset, body, calleeCfgLookup,
        calleeBlockLookup, erased, entered, traceEntry, activation⟩ :=
        deep_entry_activation admission.gate hsites admission.consuming admission.lowering main
          calleeLookup (iso := iso) den balance hbrw huniq hdunCall
          before.owned.isoClosed hisoArgs represented compatible
          fieldsArity memory context callers
      have called := Lir.step_tail (mem := memory) (ctx := context) (rest := callers)
        functionLookupD outputLookupD posD termD evaluated entered
      have trace := (Lir.star_of_step called).trans traceEntry
      simp only [Bool.toNat_true, Nat.add_zero] at trace
      apply DeepResultAt.charge trace (Nat.le_refl 1) hreach hiso history
      intro next' clockEq
      have execution := smaller next' (by omega) [] body H addresses external retU retD iso .leaf []
        (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf)
        (calleeSource.params.map Prod.fst)
        (DeepCtx.entryWith (calleeSource.params.map Prod.fst) bs us ds) .leaf
        (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical)
        (Own.bindAll .leaf (calleeSource.params.map Prod.fst) fields)
        (Own.Plain.selectOwnedVals bs fields) [] [] calleeSource
        consumedFd
        {fn := f, blk := 0, rest := block.body,
          env := Own.bindAll .leaf (calleeSource.params.map Prod.fst) fields}
        {fn := f, label := offset, pos := 0, env := targetEnv}
        memory context base bump limit regionBytes slots lists callers
        calleeLookup activation calleeHeap
      rw [erased] at execution
      exact DeepResultAt.weaken (fun hr => ⟨hretU hr, rfl, rfl⟩) (fun hr => ⟨hretD hr, rfl, rfl⟩)
        (fun _ h => h) rfl execution
    · exact DeepResultAt.of_fails (Public.Spec.masked_fails_to_deep (sites := sites) failure)

/-- **`x := f(args)`** under `DeepOwnedState`. -/
theorem deep_call_result
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    (hsites : DeepSitesProgramOk F bodies borrows uniqs duns jUniqsMap jDunsMap sites)
    (smaller : ∀ k, k < clock → DeepPhysicalAtClock F P config pairs main k borrows bodies uniqs duns sites)
    {x f : Nat} {args : List Fir.Arg} {k : Own.Plain.Code}
    (next : DeepPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs duns sites) :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.bind x (.call f args) k)
      borrows bodies uniqs duns sites := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.call f args) (Own.Plain.eraseCode k)))
    F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies)
  have scopeParts : x ∉ live ∧
      ((Own.Plain.signatures F).lookup f = some args.length ∧ args.all (Own.Plain.argIn live) = true) ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Own.Plain.rhsIn, Bool.and_eq_true, and_assoc]
      using before.scope
  obtain ⟨fresh, ⟨signature, _⟩, bodyScope⟩ := scopeParts
  obtain ⟨calleeSource, sourceRange, calleeLookup, calleeArity⟩ :=
    Own.Plain.signatures_lookup signature
  have programSize : P.base.size = F.size :=
    generate_size (checkScopedProgramDeep_generate admission.gate)
  have range : f < P.base.size := by simpa only [programSize] using sourceRange
  obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkDeepCode_bindStep before.typed
  have hsitesK := before.sitesOk Γ' hbind
  simp only [DeepCtx.bindStepDeep] at hbind
  obtain ⟨Γ₁, ht, hrest⟩ := Own.Plain.except_bind_ok hbind
  obtain ⟨_, hchk, hΓ⟩ := Own.Plain.except_bind_ok hrest
  have hΓ := Own.Plain.except_pure_ok hΓ
  subst hΓ
  let bs := borrows.getD f []
  let us := (uniqs.getD f ([], false)).1
  let retU := (uniqs.getD f ([], false)).2
  let ds := (duns.getD f ([], false)).1
  let retD := (duns.getD f ([], false)).2
  obtain ⟨htC, hsub1D⟩ := DeepCtx.takeOwnedUniqDunArgs_ctx ht
  obtain ⟨hclrCtx, hclrSubD, hclrBrw⟩ := DeepCtx.clearBorrowedUniqDun_ctx Γ₁ bs args
  let Γ₂ : DeepCtx := (Γ₁.clearBorrowedUniqDun bs args).release
  have hΓ₂ctx : Γ₂.ctx = (Γ₁.ctx.clearBorrowedUniq bs args).release := by
    simp only [Γ₂, DeepCtx.release, hclrCtx]
  obtain ⟨fields, logical, owned₁, ownArgs, sourceArgs, den, inv₁, hs₁, hw₁, hbrw, huniq, havArgs⟩ :=
    Own.Plain.takeOwnedUniqueArgs_call_sem before.owned.flat htC hchk
  have hle₁ : ∀ l, refsIn l owned₁ ≤ refsIn l roots := fun l => by
    have := hs₁ l; rw [refsIn_append] at this; omega
  have hwkClr := Own.Plain.Ctx.clearBorrowedUniq_weaker Γ₁.ctx bs args
  have hownClr := Own.Plain.Ctx.clearBorrowedUniq_own Γ₁.ctx bs args
  obtain ⟨toks₁, htok₁, hroots₁⟩ := inv₁.roots
  have hrootsClr : ∃ toks, Own.Plain.Ctx.Tokens (Γ₁.ctx.clearBorrowedUniq bs args) toks ∧
      Own.Plain.EnvRoots ownedEnv toks owned₁ :=
    ⟨toks₁, htok₁.same hownClr.1 hownClr.2, hroots₁⟩
  have pre₁ := before.owned.flat.pre.weaker (hwkClr.trans hw₁) hrootsClr hle₁
  have pre₂ := pre₁.release
  have refsAll : Own.Plain.SameRefs (roots ++ slotVals)
      (Own.Plain.selectOwnedVals bs fields ++ (owned₁ ++ slotVals)) := by
    intro l; have h1 := hs₁ l; simp only [refsIn_append] at h1 ⊢; dsimp only [bs]; omega
  have balance : Balance H (holdRoots external (owned₁ ++ slotVals))
      (Own.Plain.selectOwnedVals bs fields) :=
    balance_hold.mp (refsAll.balance before.owned.flat.counts)
  have hdunCall : ∀ v, v ∈ Own.Plain.selectUniqueVals bs (Own.Plain.zipAnd us ds) fields →
      Own.Plain.DeepUniqVal F.ctors H (holdRoots external (owned₁ ++ slotVals))
        (Own.Plain.selectOwnedVals bs fields) v (!Own.Plain.mapHasEnsureUnique bodies) := by
    intro v hv
    obtain ⟨hvU, hvD⟩ := deep_selectUniqueVals_zipAnd bs us ds fields v hv
    have huCall := huniq v hvU
    have hd0 := Own.Plain.takeOwnedUniqDunArgs_deepUniq before.owned.dunOk ownArgs ht v hvD
    refine ⟨huCall, fun q hrq => ?_⟩
    obtain ⟨bq, hcq, hextq, hleaf⟩ := hd0.2 q hrq
    refine ⟨bq, hcq, ?_, hleaf⟩
    simp only [holdRoots]
    cases hrq with
    | root hvEq =>
      subst hvEq; obtain ⟨_, _, hextCall, _, _⟩ := huCall; exact hextCall
    | @step p rc' m' bp' _ _ hcp' hmq' =>
      have hbalQ := before.owned.flat.counts q
      have hdynQ : dynCount H q = 1 := by simp [dynCount, hcq]
      have hposE : 0 < edgeCount H q := by
        have h1 := refsIn_fields_le hcp' q; have h2 := refsIn_pos hmq'; omega
      have hleQ := hle₁ q
      rw [refsIn_append] at hbalQ ⊢; omega
  let keepDun : Fir.Var → Prop := fun y => Γ₂.isDun y = true
  let isoC : Nat → Prop := fun l => before.owned.localIso keepDun l ∨ pre₂.localPriv l
  have hisoC_closed : Own.Plain.IsoClosed H isoC :=
    Own.Plain.IsoClosed.union (before.owned.localIso_closed keepDun)
      (Own.Plain.IsoClosed.of_noEdge (fun l hl => (pre₂.localPriv_facts hl).1)
        (fun l hl => (pre₂.localPriv_facts hl).2))
  have hprivArgs : ∀ l, pre₂.localPriv l → ∀ v, v ∈ fields → v ≠ .loc l := by
    intro l hl v hv hEq; subst hEq
    rcases hl with hp | ⟨s, cls, u, hrs, hsl⟩ | ⟨z, huz, hiz, hvz⟩
    · exact False.elim hp
    · rcases deep_evalArgs_mem_split bs args fields ownArgs (.loc l) hv with hownV | ⟨a, hma, ha⟩
      · obtain ⟨skeys, hsk, hsroots⟩ := before.owned.flat.slotRoots
        have hrs0 : Γ.ctx.rset.get? s = some (cls, u) := by
          rw [← (hwkClr.trans hw₁).rset]; exact hrs
        obtain ⟨sv, hsv, hcase⟩ := before.owned.flat.rsetOk s cls u hrs0
        have : sv = .loc l := Option.some.inj (hsv.symm.trans hsl); subst this
        rcases hcase with ⟨hc0, _⟩ | ⟨_, _, hEq', _, _, _, _, _, hrefsL⟩
        · cases hc0
        · cases hEq'
          have hmS : RVal.loc l ∈ slotVals :=
            hsroots.member ((hsk.mem s).mpr (by simp [Src.NatMap.contains, hrs0])) hsv
          have hp1 := refsIn_pos hmS; have hp2 := refsIn_pos hownV
          rw [refsIn_append, hs₁ l, refsIn_append] at hrefsL; dsimp only [bs] at hp2; omega
      · cases a with
        | lit _ | erased => simp [Own.evalArg] at ha
        | var y =>
          have hbrwY := deep_checkCallBorrowed_zip hchk y hma
          obtain ⟨skeys, hsk, hsroots⟩ := before.owned.flat.slotRoots
          have hrs0 : Γ.ctx.rset.get? s = some (cls, u) := by
            rw [← (hwkClr.trans hw₁).rset]; exact hrs
          obtain ⟨sv, hsv, hcase⟩ := before.owned.flat.rsetOk s cls u hrs0
          have : sv = .loc l := Option.some.inj (hsv.symm.trans hsl); subst this
          rcases hcase with ⟨hc0, _⟩ | ⟨_, _, hEq', _, _, _, hextL, hedgeL, hrefsL⟩
          · cases hc0
          · cases hEq'
            have hmS : RVal.loc l ∈ slotVals :=
              hsroots.member ((hsk.mem s).mpr (by simp [Src.NatMap.contains, hrs0])) hsv
            have hpS := refsIn_pos hmS
            simp only [Ctx.borrowable_eq, Bool.or_eq_true, decide_eq_true_eq] at hbrwY
            rcases hbrwY with (hi | hpb) | htk
            · obtain ⟨u', hu', himm⟩ := before.owned.flat.immOk y (by rw [← hw₁.isImm y]; exact hi)
              have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
              exact himm l rfl
            · obtain ⟨u', hu', hreach⟩ := before.owned.flat.pbrwOk y (by rw [← hw₁.isPbrw y]; exact hpb)
              have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
              exact Own.Plain.ReachableFrom.not_of_zero hextL hedgeL hreach
            · have hpO := refsIn_pos (hroots₁.member (htok₁.mem htk) ha)
              rw [refsIn_append, hs₁ l, refsIn_append] at hrefsL; omega
    · rcases deep_evalArgs_mem_split bs args fields ownArgs (.loc l) hv with hownV | ⟨a, hma, ha⟩
      · obtain ⟨_, v', hv', hvu⟩ := pre₂.uniqOk z huz
        have : v' = .loc l := Option.some.inj (hv'.symm.trans hvz); subst this
        obtain ⟨_, _, _, _, hrefsL⟩ := hvu
        have hrefs0 : refsIn l (roots ++ slotVals) = 1 := by
          obtain ⟨_, v0, hv0, hvu0⟩ := before.owned.flat.uniqOk z ((hwkClr.trans hw₁).isUniq z huz)
          have : v0 = .loc l := Option.some.inj (hv0.symm.trans hvz); subst this
          obtain ⟨_, _, _, _, hr0⟩ := hvu0; exact hr0
        have hp1 := refsIn_pos hownV
        rw [refsIn_append, hs₁ l, refsIn_append] at hrefs0
        rw [refsIn_append] at hrefsL; dsimp only [bs] at hp1; omega
      · cases a with
        | lit _ | erased => simp [Own.evalArg] at ha
        | var y =>
          have hneYZ : y ≠ z := fun hEq => by
            subst hEq
            exact Own.Plain.Ctx.clearBorrowedUniq_avoids Γ₁.ctx bs args huz hiz (.var y) hma rfl
          have hbrwY := deep_checkCallBorrowed_zip hchk y hma
          obtain ⟨hmeta, v', hv', hvu⟩ := pre₂.uniqOk z huz
          have : v' = .loc l := Option.some.inj (hv'.symm.trans hvz); subst this
          obtain ⟨_, _, hextL, hedgeL, hrefsL⟩ := hvu
          simp only [Ctx.borrowable_eq, Bool.or_eq_true, decide_eq_true_eq] at hbrwY
          rcases hbrwY with (hi | hpb) | htk
          · obtain ⟨u', hu', himm⟩ := before.owned.flat.immOk y (by rw [← hw₁.isImm y]; exact hi)
            have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
            exact himm l rfl
          · obtain ⟨u', hu', hreach⟩ := before.owned.flat.pbrwOk y (by rw [← hw₁.isPbrw y]; exact hpb)
            have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
            exact Own.Plain.ReachableFrom.not_of_zero hextL hedgeL hreach
          · have hyMem : y ∈ toks₁ := htok₁.mem htk
            have hzTok : Γ₁.ctx.tokens z = 1 := by
              have h1 := (hmeta hiz).1
              change (Γ₁.ctx.clearBorrowedUniq bs args).tokens z = 1 at h1
              rw [Ctx.tokens_eq, hownClr.1] at h1; exact h1
            have hzMem : z ∈ toks₁ := htok₁.mem (by omega)
            have h2 := Own.Plain.envRoots_distinct_ne hroots₁ hneYZ hyMem hzMem ha hvz
            rw [refsIn_append] at hrefsL; omega
  have hisoC_args : ∀ l, isoC l → ∀ v, v ∈ fields → v ≠ .loc l := by
    intro l hl v hv hEq; subst hEq
    rcases hl with hloc | hpriv
    · rcases hloc with hp | ⟨s, cls, u, hrs, hsl⟩ | ⟨y, vy, hky, hyd, hni, hvy, hrl⟩
      · obtain ⟨a, hma, ha⟩ := deep_evalArgs_mem_arg ownArgs (.loc l) hv
        cases a with
        | lit _ | erased => simp [Own.evalArg] at ha
        | var z => exact before.owned.isoNoVar l hp z (havArgs z hma) ha
      · obtain ⟨a, hma, ha⟩ := deep_evalArgs_mem_arg ownArgs (.loc l) hv
        cases a with
        | lit _ | erased => simp [Own.evalArg] at ha
        | var z => exact before.owned.avail_avoid_slot hrs hsl z (havArgs z hma) ha
      · obtain ⟨i, a, hiA, ha⟩ := deep_evalArgs_mem_idx ownArgs (.loc l) hv
        cases a with
        | lit _ | erased => simp [Own.evalArg] at ha
        | var z =>
          cases hbsi : bs[i]? with
          | some b =>
            cases b with
            | true =>
              have hex : ∃ y', (Γ₁.clearBorrowedUniqDun bs args).isDun y' = true ∧
                  (Γ₁.clearBorrowedUniqDun bs args).ctx.isImm y' = false := by
                refine ⟨y, hky, ?_⟩
                rw [hclrCtx, hwkClr.isImm y, hw₁.isImm y]; exact hni
              have hiz1 : Γ₁.ctx.isImm z = true := hclrBrw hex i (.var z) hbsi hiA
              have hiz0 : Γ.ctx.isImm z = true := by rw [← hw₁.isImm z]; exact hiz1
              obtain ⟨vz, hvz, himmZ⟩ := before.owned.flat.immOk z hiz0
              have : vz = .loc l := Option.some.inj (hvz.symm.trans ha); subst vz
              exact himmZ l rfl
            | false =>
              cases hiz0 : Γ.ctx.isImm z with
              | true =>
                obtain ⟨vz, hvz, himmZ⟩ := before.owned.flat.immOk z hiz0
                have : vz = .loc l := Option.some.inj (hvz.symm.trans ha); subst vz
                exact himmZ l rfl
              | false =>
                obtain ⟨htokZ, hbdF⟩ := deep_takeOwnedUniqDunArgs_owned_idx ht hiA
                  (by dsimp only [bs] at hbsi; simp [hbsi]) hiz0
                have hy1 : Γ₁.isDun y = true := hclrSubD y hky
                have hneYZ : y ≠ z := fun he => by subst he; rw [hy1] at hbdF; cases hbdF
                exact before.owned.tok_avoid_dun hneYZ htokZ ha hyd hni hvy l hrl rfl
          | none =>
            cases hiz0 : Γ.ctx.isImm z with
            | true =>
              obtain ⟨vz, hvz, himmZ⟩ := before.owned.flat.immOk z hiz0
              have : vz = .loc l := Option.some.inj (hvz.symm.trans ha); subst vz
              exact himmZ l rfl
            | false =>
              obtain ⟨htokZ, hbdF⟩ := deep_takeOwnedUniqDunArgs_owned_idx ht hiA
                (by dsimp only [bs] at hbsi; simp [hbsi]) hiz0
              have hy1 : Γ₁.isDun y = true := hclrSubD y hky
              have hneYZ : y ≠ z := fun he => by subst he; rw [hy1] at hbdF; cases hbdF
              exact before.owned.tok_avoid_dun hneYZ htokZ ha hyd hni hvy l hrl rfl
    · exact hprivArgs l hpriv (.loc l) hv rfl
  have lexical := before.lexical.1
  have frameArgs : Own.evalArgs source.env args = some fields := Cfg.Proof.evalArgs_sub lexical ownArgs
  obtain ⟨sourceTail, callHead, resume⟩ := before.layout.bind_continuation
  have head : source.rest = .bind x (.fir (.call f args)) :: sourceTail := callHead
  have ordinary : reserved P.base.size (.bind x (.fir (.call f args))) = false := by
    simp [reserved, show f ≠ P.base.size by omega, show f ≠ P.base.size + 1 by omega]
  have nonReuse : isReuseOp P.base.size (.bind x (.fir (.call f args))) = false := by
    simp [isReuseOp, show f ≠ P.base.size + 2 by omega, show f ≠ P.base.size + 3 by omega]
  have destination := checked_binding_real_deep admission.gate before.layout.toAt sourceLookup
    ordinary nonReuse
  have arity := source_call_arity signature calleeLookup sourceArgs
  have hsrcLt : source.fn < P.base.size := consumed_lookup_lt admission.consuming before.frame.lookup
  have htfn : target.fn = source.fn := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htfn, _, _⟩ := before.frame.cursor
    exact htfn
  rw [Fir.eval_bindCall, sourceArgs]
  simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
  rw [Fir.evalCall_of F clock calleeLookup logical]
  unfold Fir.callFun
  simp only [arity, ↓reduceIte]
  rcases Public.Spec.deepStage_cursor_call (sites := sites) hsrcLt before.frame.cursor head
      (consume_user_call range) memory context callers with called | failure
  · obtain ⟨operands, nativeFunction, output, operandsLowered, functionLookup,
      outputLookup, position, stmtRaw, continuation⟩ := called
    have statement : output.body[target.pos]'position = .call [x] f operands := by
      have hfLt : f < (layoutOf P).sourceCount := range
      rw [rewriteStmt_user_call_eq (layoutOf P) _ hfLt] at stmtRaw
      exact stmtRaw
    have liveArgs := consumed_call_live before.frame.cursor head (consume_user_call range)
      before.frame.lookup
    have flows := before.frame.cursor.instrOk head (consume_user_call range) admission.rawOk hsrcLt
    simp only [Raw.instrOk, Bool.and_eq_true, beq_iff_eq] at flows
    have notRawX : (tablesOf P pairs).rawVar source.fn x = false := by
      rw [tablesOf_rawVar, flows.2]; exact rawOk_retRaw admission.rawOk f
    obtain ⟨argumentWords, evaluated, represented, _⟩ :=
      slot_operands_words before.frame.words before.frame.raws operandsLowered flows.1 liveArgs frameArgs
    have compatible := before.frame.compatible.args liveArgs frameArgs
    have fieldsArity : fields.length = calleeSource.params.length :=
      (Own.evalArgs_length ownedEnv ownArgs).trans calleeArity.symm
    let saved : Lir.Frame := {target with pos := target.pos + 1, dsts := [x]}
    obtain ⟨fd, block, consumedFd, callee, targetEnv, offset, body, lookup, blockLookup, erased,
      entered, traceEntry, activation⟩ :=
      deep_entry_activation admission.gate hsites admission.consuming admission.lowering main
        calleeLookup (iso := isoC) den balance hbrw huniq hdunCall
        hisoC_closed hisoC_args represented compatible fieldsArity
        memory context (saved :: callers)
    have calledStep := Lir.step_call (mem := memory) (ctx := context) (rest := callers)
      functionLookup outputLookup position statement evaluated entered
    have trace := (Lir.star_of_step calledStep).trans traceEntry
    simp only [Bool.toNat_true, Nat.add_zero] at trace
    have savedFrame : FrameState P pairs
        (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main)
        addresses H.size (funcFirst bodies source.fn sourceFunction) function
        {source with rest := sourceTail} saved :=
      ⟨before.frame.lookup, continuation.withEnvs source.env target.env [x], before.frame.words,
        before.frame.raws, before.frame.bounded, before.frame.compatible⟩
    have fused : ∀ value block, function.blocks[source.blk]? = some block →
        Rt.Proof.FusedDone (tablesOf P pairs) function block
          {source with rest := sourceTail, env := source.env.insert x value} :=
      fun value => consumed_call_done before.frame.lookup before.frame.cursor head
        (consume_user_call range) (source.env.insert x value)
    have nested : holdRoots external (roots ++ slotVals) =
        holdRoots (holdRoots external (owned₁ ++ slotVals))
          (Own.Plain.selectOwnedVals bs fields ++ []) := by
      rw [holdRoots_sameRefs refsAll]
      funext location; simp only [holdRoots, refsIn_append, List.append_nil, bs]; omega
    have calleeHeap : HeapState P pairs H addresses memory (holdRoots external (owned₁ ++ slotVals))
        (Own.Plain.selectOwnedVals bs fields ++ []) context base bump limit regionBytes slots lists :=
      ⟨by rw [← nested]; exact heap.ready, heap.ordered, heap.compatible, heap.extent⟩
    cases clock with
    | zero =>
      simp only [Sem.later_zero, Sem.Result.bind]
      exact .inl (Sem.Reaches.timeout_of_star trace (by omega))
    | succ smallerClock =>
      simp only [Sem.later_succ]
      let calleeCfg : Cfg.Frame := {
        fn := f, blk := 0, rest := block.body
        env := Own.bindAll .leaf (calleeSource.params.map Prod.fst) fields }
      let calleeNative : Lir.Frame := {fn := f, label := offset, pos := 0, env := targetEnv}
      have execution := smaller smallerClock (Nat.lt_succ_self _) [] body H addresses
        (holdRoots external (owned₁ ++ slotVals)) retU retD isoC .leaf []
        (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf)
        (calleeSource.params.map Prod.fst)
        (DeepCtx.entryWith (calleeSource.params.map Prod.fst) bs us ds) .leaf
        (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical)
        (Own.bindAll .leaf (calleeSource.params.map Prod.fst) fields)
        (Own.Plain.selectOwnedVals bs fields) [] []
        calleeSource consumedFd calleeCfg calleeNative memory context base bump limit regionBytes
        slots lists (saved :: callers) calleeLookup activation calleeHeap
      rw [erased] at execution
      cases result : Fir.eval F smallerClock
          (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical) [] calleeSource.body with
      | ok value =>
        rw [result] at execution
        simp only [Sem.Result.bind]
        rcases execution with ⟨returned, calleeCost, calleeTrace⟩ | failed
        · have reachCallee := returned.reachable
          have hpriv' : Own.Plain.PrivPreserved H returned.heap pre₂.localPriv := fun l hl =>
            ⟨(returned.isoPreserved l (Or.inr hl)).1,
             (returned.isoPreserved l (Or.inr hl)).2.trans (pre₂.localPriv_facts hl).2⟩
          have pre₃ := pre₂.call (Own.Plain.release_borrowed pre₁.epochs) reachCallee hpriv'
          have hbalAfter : Balance returned.heap external ((returned.value :: owned₁) ++ slotVals) := by
            have hr' := Own.Plain.balance_resume returned.balance
            refine Own.Plain.SameRefs.balance ?_ hr'
            intro l; simp only [List.cons_append, refsIn_append, refsIn]; omega
          have hretNoPriv' : ∀ l, pre₂.localPriv l → returned.value ≠ .loc l :=
            fun l hl => returned.retNoIso l (Or.inr hl)
          have hsub1U := deep_takeOwnedUniqDunArgs_dunSubUniq before.owned.dunSubUniq ht
          have hsub2U : ∀ y, Γ₂.isDun y = true → Γ₂.ctx.isUniq y = true :=
            deep_clearBorrowedUniqDun_dunSubUniq Γ₁ bs args hsub1U
          let Γres := if retU && retD then Γ₂.addDunOwn x else if retU then Γ₂.addUniqOwn x else Γ₂.addOwn x 1
          have buildState :
              Own.Plain.OwnedState (Own.Plain.signatures F) returned.heap external (live ++ [x]) Γres.ctx
                (sourceEnv.insert x value) (ownedEnv.insert x returned.value) (returned.value :: owned₁)
                [] .leaf [] [] borrows uniqs retUniq F.ctors F.known (fun _ => False) rslots slotVals
                jUniqs (!Own.Plain.mapHasEnsureUnique bodies) →
              (retU = true → retD = true →
                Own.Plain.DeepUniqVal F.ctors returned.heap external
                  ((returned.value :: owned₁) ++ slotVals) returned.value
                  (!Own.Plain.mapHasEnsureUnique bodies)) →
              Own.Plain.DeepOwnedState (Own.Plain.signatures F) returned.heap external (live ++ [x])
                Γres (sourceEnv.insert x value) (ownedEnv.insert x returned.value)
                (returned.value :: owned₁) lex Δ sourceJoins ownedJoins borrows uniqs duns retUniq
                retDun F.ctors F.known iso rslots slotVals jUniqs jDuns
                (!Own.Plain.mapHasEnsureUnique bodies) := by
            intro flat' hvDun'
            have hsub' : ∀ y, Γres.isDun y = true → Γres.ctx.isUniq y = true := by
              intro y hy
              cases hru : retU <;> cases hrd : retD <;>
                simp only [Γres, hru, hrd, Bool.and_true, Bool.and_false, ↓reduceIte,
                  Bool.false_eq_true] at hy ⊢
              · exact hsub2U y hy
              · exact hsub2U y hy
              · by_cases hyx : y = x
                · subst y; simp [DeepCtx.addUniqOwn, Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert,
                    Src.NatMap.contains, Src.NatMap.get?_insert]
                · simp only [DeepCtx.addUniqOwn, Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert,
                    Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx]
                  exact hsub2U y hy
              · by_cases hyx : y = x
                · subst y; simp [DeepCtx.addDunOwn, Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert,
                    Src.NatMap.contains, Src.NatMap.get?_insert]
                · simp only [DeepCtx.isDun, DeepCtx.addDunOwn, Src.NatSet.insert, Src.NatMap.contains,
                    Src.NatMap.get?_insert_ne _ _ hyx] at hy
                  simp only [DeepCtx.addDunOwn, Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert,
                    Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx]
                  exact hsub2U y hy
            have hdun' : ∀ y, Γres.isDun y = true →
                ∃ u, (ownedEnv.insert x returned.value).get? y = some u ∧
                  Own.Plain.DeepUniqVal F.ctors returned.heap external
                    ((returned.value :: owned₁) ++ slotVals) u (!Own.Plain.mapHasEnsureUnique bodies) := by
              apply before.owned.transportDun keepDun flat'
                (returned.isoPreserved.mono (fun _ h => Or.inl h)) hsub'
              intro y hyd hnim
              by_cases hyx : y = x
              · subst y; right
                refine ⟨returned.value, Src.NatMap.get?_insert_self .., ?_⟩
                by_cases hru : retU = true
                · by_cases hrd : retD = true
                  · exact hvDun' hru hrd
                  · have hrdF : retD = false := Bool.eq_false_iff.mpr hrd
                    simp only [Γres, hru, hrdF, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                      DeepCtx.addUniqOwn] at hyd
                    have hx0 := hsub1D x (hclrSubD x hyd)
                    rw [before.owned.not_isDun_of_fresh fresh] at hx0; cases hx0
                · have hruF : retU = false := Bool.eq_false_iff.mpr hru
                  simp only [Γres, hruF, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                    DeepCtx.addOwn] at hyd
                  have hx0 := hsub1D x (hclrSubD x hyd)
                  rw [before.owned.not_isDun_of_fresh fresh] at hx0; cases hx0
              · left
                have hy2 : Γ₂.isDun y = true := by
                  cases hru : retU <;> cases hrd : retD <;>
                    simp only [Γres, hru, hrd, Bool.and_true, Bool.and_false,
                      Bool.false_eq_true, ↓reduceIte, DeepCtx.addOwn, DeepCtx.addUniqOwn] at hyd
                  · exact hyd
                  · exact hyd
                  · exact hyd
                  · simpa [DeepCtx.isDun, DeepCtx.addDunOwn, Src.NatSet.insert, Src.NatMap.contains,
                      Src.NatMap.get?_insert_ne _ _ hyx] using hyd
                have hnim2 : Γ₂.ctx.isImm y = false := by
                  cases hru : retU <;> cases hrd : retD <;>
                    simp only [Γres, hru, hrd, Bool.and_true, Bool.and_false,
                      Bool.false_eq_true, ↓reduceIte] at hnim <;> exact hnim
                have hnim0 : Γ.ctx.isImm y = false := by
                  rw [hΓ₂ctx] at hnim2
                  exact (hw₁.isImm y).symm.trans ((hwkClr.isImm y).symm.trans hnim2)
                exact ⟨hy2, hsub1D y (hclrSubD y hy2), hnim0, Src.NatMap.get?_insert_ne _ _ hyx⟩
            have hiso0' : Own.Plain.IsoClosed returned.heap iso := by
              refine ⟨fun l hl => returned.isoClosed.1 l (Or.inl (Or.inl hl)),
                fun p rc' m' bp' hnp hcp l hl => ?_⟩
              by_cases hpC : isoC p
              · have hcp0 := (returned.isoPreserved p hpC).1.symm.trans hcp
                exact before.owned.isoClosed.2 p rc' m' bp' hnp hcp0 l hl
              · exact returned.isoClosed.2 p rc' m' bp' hpC hcp l (Or.inl (Or.inl hl))
            have hrsetEq : Γres.ctx.rset = Γ.ctx.rset := by
              have h2 : Γ₂.ctx.rset = Γ.ctx.rset := by rw [hΓ₂ctx]; exact (hwkClr.trans hw₁).rset
              cases hru : retU <;> cases hrd : retD <;>
                simp only [Γres, hru, hrd, Bool.and_true, Bool.and_false, Bool.false_eq_true,
                  ↓reduceIte, DeepCtx.addDunOwn, DeepCtx.addUniqOwn, DeepCtx.addOwn,
                  Ctx.addUniqOwn, Ctx.addOwn] <;> exact h2
            have hpbrwEq : Γres.ctx.pbrw = Γ.ctx.pbrw := by
              have h2 : Γ₂.ctx.pbrw = Γ.ctx.pbrw := by rw [hΓ₂ctx]; exact (hwkClr.trans hw₁).pbrw
              cases hru : retU <;> cases hrd : retD <;>
                simp only [Γres, hru, hrd, Bool.and_true, Bool.and_false, Bool.false_eq_true,
                  ↓reduceIte, DeepCtx.addDunOwn, DeepCtx.addUniqOwn, DeepCtx.addOwn,
                  Ctx.addUniqOwn, Ctx.addOwn] <;> exact h2
            refine ⟨flat', hiso0', fun l hl y hy => ?_,
              fun l hl s hs => before.owned.isoNoSlot l hl s (by rw [← hrsetEq]; exact hs),
              hsub', hdun', by rw [hpbrwEq]; exact before.owned.stack.bind x returned.value value fresh,
              before.owned.scope.bind x⟩
            by_cases hyx : y = x
            · subst y; rw [Src.NatMap.get?_insert_self]
              intro h; exact returned.retNoIso l (Or.inl (Or.inl hl)) (Option.some.inj h)
            · rw [Src.NatMap.get?_insert_ne _ _ hyx]
              apply before.owned.isoNoVar l hl y
              apply (hwkClr.trans hw₁).avail
              have hav2 : Γ₂.ctx.avail y = true := by
                cases hru : retU <;> cases hrd : retD <;>
                  simp only [Γres, hru, hrd, Bool.and_true, Bool.and_false,
                    Bool.false_eq_true, ↓reduceIte, DeepCtx.addDunOwn, DeepCtx.addUniqOwn,
                    DeepCtx.addOwn, Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq,
                    Ctx.isPbrw, Ctx.addUniqOwn, Ctx.addOwn, Src.NatMap.get?_insert_ne _ _ hyx] at hy ⊢ <;>
                  exact hy
              rw [hΓ₂ctx] at hav2
              have he1 : ∀ z e, (Γ₁.ctx.clearBorrowedUniq bs args).brw.get? z = some e →
                  e ≤ (Γ₁.ctx.clearBorrowedUniq bs args).epoch := fun z e hz => by
                rw [(hwkClr.trans hw₁).epoch]
                exact before.owned.flat.epochs z e (by rw [← (hwkClr.trans hw₁).brw]; exact hz)
              simp only [Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw,
                Ctx.release, Bool.or_eq_true] at hav2 ⊢
              rcases hav2 with ((hi | htk) | hb) | hpb
              · exact Or.inl (Or.inl (Or.inl hi))
              · exact Or.inl (Or.inl (Or.inr htk))
              · have := he1 y ((Γ₁.ctx.clearBorrowedUniq bs args).epoch + 1) (eq_of_beq hb); omega
              · exact Or.inr hpb
          have state : Own.Plain.DeepOwnedState (Own.Plain.signatures F) returned.heap external
              (live ++ [x]) Γres (sourceEnv.insert x value) (ownedEnv.insert x returned.value)
              (returned.value :: owned₁) lex Δ sourceJoins ownedJoins borrows uniqs duns retUniq
              retDun F.ctors F.known iso rslots slotVals jUniqs jDuns
              (!Own.Plain.mapHasEnsureUnique bodies) := by
            by_cases hru : retU = true
            · have hvU : Own.Plain.UniqVal F.ctors returned.heap external
                  ((returned.value :: owned₁) ++ slotVals) returned.value
                  (!Own.Plain.mapHasEnsureUnique bodies) := by
                have hvU0 := returned.uniqRet hru
                cases hvEq : returned.value with
                | lit _ | erased => trivial
                | ctor0 c => simpa [hvEq, Own.Plain.UniqVal] using hvU0
                | loc l =>
                  rw [hvEq] at hvU0
                  obtain ⟨b, hc, hextH, hedge, _⟩ := hvU0
                  simp only [holdRoots, refsIn_append] at hextH
                  exact ⟨b, hc, by omega, hedge,
                    by simp only [List.cons_append, refsIn_append, refsIn, ↓reduceIte]; omega⟩
              have hflat0 := pre₃.bindUniqOwned fresh returned.den hbalAfter hvU hretNoPriv'
              have hctxMatch : Γres.ctx = (Γ₁.ctx.clearBorrowedUniq bs args).release.addUniqOwn x := by
                simp only [Γres, hru]; cases retD <;> simp [DeepCtx.addDunOwn, DeepCtx.addUniqOwn, hΓ₂ctx]
              refine buildState (by rw [hctxMatch]; exact hflat0) (fun _ hrd => ?_)
              have hdR := returned.dunRet hrd
              refine ⟨hvU, fun q hrq => ?_⟩
              obtain ⟨bq, hcq, hextH, hleaf⟩ := hdR.2 q hrq
              simp only [holdRoots] at hextH
              exact ⟨bq, hcq, by omega, hleaf⟩
            · have hruF : retU = false := Bool.eq_false_iff.mpr hru
              have hflat0 := pre₃.bindOwned fresh returned.den hbalAfter hretNoPriv'
              have hctxMatch : Γres.ctx = (Γ₁.ctx.clearBorrowedUniq bs args).release.addOwn x 1 := by
                simp only [Γres, hruF, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                  DeepCtx.addOwn, hΓ₂ctx]
              exact buildState (by rw [hctxMatch]; exact hflat0) (fun h => absurd h hru)
          have hpbrwRes : Γres.ctx.pbrw = Γ.ctx.pbrw := by
            have h2p : Γ₂.ctx.pbrw = Γ.ctx.pbrw := by
              rw [hΓ₂ctx]; exact hwkClr.pbrw.trans hw₁.pbrw
            dsimp only [Γres]
            split
            · exact h2p
            · split <;> exact h2p
          have retMask : Rt.Proof.RetAt
              (Public.Spec.maskedStage P (Public.Spec.rawSource config P pairs) main)
              returned.frame returned.word := by
            obtain ⟨hdst, F', B', la, hF', hB', hpos, hterm, heval⟩ :=
              (Public.Spec.deepStage_retAt_iff returned.fnLt).mp returned.terminator
            rw [← Public.Spec.maskedStage_get_lt P _ main returned.fnLt] at hF'
            exact ⟨hdst, F', B', la, hF', hB', hpos, hterm, heval⟩
          obtain ⟨returnStepMask, resumedFrameMask⟩ :=
            returned.history.resume (Public.Spec.frameState_toMasked admission.consuming savedFrame)
              rfl destination notRawX returned.represented returned.bounded returned.compatible
              retMask returned.memory context callers
          have resumedFrame := Public.Spec.frameState_ofMasked admission.consuming resumedFrameMask
          let finalSource : Cfg.Frame :=
            {source with rest := sourceTail, env := source.env.insert x returned.value}
          let finalTarget : Lir.Frame :=
            {saved with env := saved.env.insert x returned.word, dsts := []}
          have htopRet : Public.Spec.TopUnmasked (layoutOf P)
              { mem := returned.memory, ctx := context, stack := finalTarget :: callers } := by
            show Public.Spec.isMasked (layoutOf P) finalTarget.fn = false
            have : finalTarget.fn = source.fn := htfn
            rw [this]
            exact Public.Spec.isMasked_of_lt_source (layoutOf P) hsrcLt
          have returnTrace := Public.Spec.masked_star_to_deep (sites := sites)
            (Lir.star_of_step returnStepMask) htopRet
          have rootEq : holdRoots (holdRoots external (owned₁ ++ slotVals)) [returned.value] =
              holdRoots external ((returned.value :: owned₁) ++ slotVals) := by
            funext location
            simp only [holdRoots, List.cons_append, refsIn_append, refsIn]; omega
          have resumedHeap : HeapState P pairs returned.heap returned.addresses returned.memory
              external ((returned.value :: owned₁) ++ slotVals) context base returned.bump limit
              regionBytes returned.slots returned.lists :=
            ⟨by rw [← rootEq]; exact returned.state.ready, returned.state.ordered,
              returned.state.compatible, returned.state.extent⟩
          have hreach := reachCallee.of_holdRoots
          have hiso' := returned.isoPreserved.mono (fun _ h => Or.inl (Or.inl h))
          have allTrace := trace.trans (calleeTrace.trans returnTrace)
          have resumed : DeepActivation F P pairs
              (Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main) returned.heap
              returned.addresses external (live ++ [x]) Γres Δ
              (sourceEnv.insert x value) (ownedEnv.insert x returned.value)
              (returned.value :: owned₁) lex sourceJoins ownedJoins k
              (funcFirst bodies source.fn sourceFunction) function
              finalSource finalTarget borrows uniqs duns retUniq retDun iso rslots slotVals
              jUniqs jDuns (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars
              (sites.getD source.fn {}) :=
            ⟨state, typed, resume returned.value, resumedFrame, bodyScope, rfl, fused returned.value,
              hsitesK, hpbrwRes ▸ before.sitesStack.bind x returned.value value fresh⟩
          exact DeepResultAt.prefix allTrace hreach hiso' returned.history (by omega)
            (next returned.heap returned.addresses external retUniq retDun iso rslots slotVals
              jUniqs jDuns (live ++ [x]) Γres Δ
              (sourceEnv.insert x value) (ownedEnv.insert x returned.value)
              (returned.value :: owned₁) lex ownedJoins sourceFunction function finalSource
              finalTarget returned.memory context base returned.bump limit regionBytes
              returned.slots returned.lists callers sourceLookup resumed resumedHeap)
        · exact DeepResultAt.of_fails (fails_prefix trace failed)
      | timeout =>
        rw [result] at execution; simp only [Sem.Result.bind]
        exact Sem.Forward.TimeoutOrFail.star trace fun enough => execution.down (by omega)
      | resource _ =>
        rw [result] at execution; simp only [Sem.Result.bind]
        exact fails_prefix trace execution
      | trap =>
        rw [result] at execution; simp only [Sem.Result.bind]
        rcases execution with ⟨cost, terminal, calleeTrace, trapped⟩ | failed
        · exact .inl ⟨_, terminal, trace.trans calleeTrace, trapped⟩
        · exact .inr (fails_prefix trace failed)
      | stuck => trivial
  · have same : Lir.atState memory context target.fn target.label target.pos target.env callers =
        ({mem := memory, ctx := context, stack := target :: callers} : Lir.State) :=
      (Rt.Proof.state_eq (s := {mem := memory, ctx := context, stack := target :: callers}) rfl
        before.running).symm
    rw [same] at failure
    exact DeepResultAt.of_fails failure

/-! ## Whole-Code Induction & Top-Level Public Entry Simulation -/

theorem deep_bind_result
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    (hsites : DeepSitesProgramOk F bodies borrows uniqs duns jUniqsMap jDunsMap sites)
    (smaller : ∀ k, k < clock → DeepPhysicalAtClock F P config pairs main k borrows bodies uniqs duns sites)
    {x : Fir.Var} {rhs : Fir.Rhs} {k : Own.Plain.Code}
    (next : DeepPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs duns sites) :
    DeepPhysicalCode F P config pairs main clock sourceJoins (.bind x rhs k)
      borrows bodies uniqs duns sites := by
  cases rhs with
  | arg arg => exact deep_argument_result admission arg next
  | ctor ctor args =>
    by_cases zero : ctor.arity = 0
    · exact deep_fieldless_result admission ctor args zero next
    · exact deep_allocation_result admission (by omega) next
  | proj y key i => exact deep_projection_result admission y key i next
  | prim op args => exact deep_primitive_result admission op args next
  | call f args => exact deep_call_result admission hsites smaller next

end Control

/-- **Whole-code physical induction for deep uniqueness (`checkScopedProgramDeep`).** -/
theorem deep_eval_physical {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun} {sites : DropDeep.ProgramSites}
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    (hsites : DeepSitesProgramOk F bodies borrows uniqs duns jUniqsMap jDunsMap sites)
    (main clock : Nat)
    (smaller : ∀ next, next < clock →
      DeepPhysicalAtClock F P config pairs main next borrows bodies uniqs duns sites)
    (sourceJoins : List Fir.JEntry) (code : Own.Plain.Code) :
    DeepPhysicalCode F P config pairs main clock sourceJoins code borrows bodies uniqs duns sites := by
  match code with
  | .act (.inc x n) k =>
    exact deep_physical_inc admission (deep_eval_physical admission hsites main clock smaller sourceJoins k)
  | .act (.dec x) k =>
    exact deep_physical_dec admission (deep_eval_physical admission hsites main clock smaller sourceJoins k)
  | .reset s x ctor fields uniq k =>
    exact deep_physical_reset admission (deep_eval_physical admission hsites main clock smaller sourceJoins k)
  | .reuse x s ctor args uniq k =>
    exact deep_physical_reuse admission (deep_eval_physical admission hsites main clock smaller sourceJoins k)
  | .dropSlot s k =>
    exact deep_physical_dropSlot admission (deep_eval_physical admission hsites main clock smaller sourceJoins k)
  | .ensureUnique dst src k =>
    intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
      ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
      limit regionBytes slots lists callers sourceLookup before heap
    exfalso
    obtain ⟨_, _, _, _, _, first, _, _, _, _, cursor, _⟩ := before.layout
    have head : source.rest = ensureUniqMarker P.base.size dst src ::
        Cfg.Proof.spine (skeleton P.base.size first k F.ctors sourceFunction.vars) := cursor
    obtain ⟨_, _, hcons, _, _⟩ := before.frame.cursor.next head
    simp [consume, reserved_ensureUniqMarker, isReuseOp_ensureUniqMarker,
      isEnsureUniqOp_ensureUniqMarker, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hcons
  | .bind x rhs k =>
    exact deep_bind_result admission hsites smaller
      (deep_eval_physical admission hsites main clock smaller sourceJoins k)
  | .jp j params captured rec body cont =>
    apply deep_physical_declare
    intro sourceEnv
    exact deep_eval_physical admission hsites main clock smaller
      ({id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
        isRec := rec} :: sourceJoins) cont
  | .jmp j args =>
    apply deep_jump_result admission smaller
    intro entry rest found free body erased
    have := Fir.jump_measure found free
    exact deep_eval_physical admission hsites main clock smaller (entry.after rest) body
  | .case x alts dflt =>
    apply deep_case_result admission
    intro body smallerBody
    exact deep_eval_physical admission hsites main clock smaller sourceJoins body
  | .ret arg => exact deep_physical_return admission arg
  | .tcall f args => exact deep_tail_result admission hsites smaller
  | .trap => exact deep_physical_trap admission
termination_by ((Own.Plain.eraseCode code).size + Fir.jweight sourceJoins, sizeOf code)
decreasing_by
  all_goals simp_wf
  all_goals rw [Prod.lex_def]
  all_goals first
    | (right; refine ⟨rfl, ?_⟩; omega)
    | (right; refine ⟨rfl, ?_⟩; simp only [Own.Plain.Code.reset.sizeOf_spec]; omega)
    | (right; refine ⟨rfl, ?_⟩; simp only [Own.Plain.Code.dropSlot.sizeOf_spec]; omega)
    | (left; rw [erased]; simp only [Own.Plain.eraseCode, Fir.Code.size] at *; omega)
    | (left; simp only [Own.Plain.eraseCode, Fir.Code.size] at *; omega)
    | (left; simp only [Own.Plain.eraseCode, Fir.Code.size, Fir.jweight, Fir.JEntry.weight,
        Bool.false_eq_true, ↓reduceIte] at *; omega)

theorem deep_checked_physical {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun} {sites : DropDeep.ProgramSites}
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    (hsites : DeepSitesProgramOk F bodies borrows uniqs duns jUniqsMap jDunsMap sites)
    (main : Nat) :
    ∀ clock, DeepPhysicalAtClock F P config pairs main clock borrows bodies uniqs duns sites := by
  intro clock
  induction clock using Nat.strongRecOn with
  | ind clock smaller => exact deep_eval_physical admission hsites main clock smaller

theorem deep_entry_result
    {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {jUniqsMap : Src.NatMap Own.Plain.JUniq} {jDunsMap : Src.NatMap Own.Plain.JDun}
    {sites : DropDeep.ProgramSites}
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    (hsites : DeepSitesProgramOk F bodies borrows uniqs duns jUniqsMap jDunsMap sites)
    {main clock : Nat}
    (complete : DeepPhysicalAtClock F P config pairs main clock borrows bodies uniqs duns sites)
    {f : Nat} {sourceFunction : Fir.Fun} (sourceLookup : F.fun? f = some sourceFunction)
    {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
    {values : List Own.RVal} {logical : List Fir.Val} {words : List Lir.Word}
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Balance H external (Own.Plain.selectOwnedVals (borrows.getD f []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD f []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f []) (uniqs.getD f ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD f []) values) v)
    (hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f [])
        (Own.Plain.zipAnd (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1) values →
      Own.Plain.DeepUniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD f []) values) v)
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values words)
    (entry : ∀ r ∈ (tablesOf P pairs).rawParams f 0, r = false)
    (compatible : ∀ value ∈ values, ValueCtorOk (tablesOf P pairs) value)
    (arity : values.length = sourceFunction.params.length)
    {memory : X86.Memory} {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (heap : HeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD f []) values)
      context base bump limit regionBytes slots lists)
    (callers : List Lir.Frame) :
    let lpD := Public.Spec.deepStage P sites (Public.Spec.rawSource config P pairs) main
    ∃ callee, Lir.enter lpD f words = some callee ∧
      DeepResultAt P pairs lpD H addresses external context base limit regionBytes clock
        {mem := memory, ctx := context, stack := callee :: callers} callers
        (Fir.evalCall F (clock + 1) f logical) F.ctors false false (fun _ => False)
        (!Own.Plain.mapHasEnsureUnique bodies) := by
  dsimp only
  have huniqW : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f []) (uniqs.getD f ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD f []) values) v
        (!Own.Plain.mapHasEnsureUnique bodies) := by
    intro v hv; have hu := huniq v hv
    cases v with | loc _ | lit _ | erased => exact hu | ctor0 _ => exact fun _ => hu rfl
  have hdunW : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f [])
        (Own.Plain.zipAnd (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1) values →
      Own.Plain.DeepUniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD f []) values) v
        (!Own.Plain.mapHasEnsureUnique bodies) := by
    intro v hv
    obtain ⟨hu, hreach⟩ := hdun v hv
    refine ⟨?_, fun q hrq => ?_⟩
    · cases v with | loc _ | lit _ | erased => exact hu | ctor0 _ => exact fun _ => hu rfl
    · obtain ⟨b, hc, hext, hleaf⟩ := hreach q hrq
      exact ⟨b, hc, hext, fun c hcm _ => hleaf c hcm rfl⟩
  obtain ⟨fd, block, consumedFd, callee, targetEnv, offset, code, lookup, blockLookup, erased,
    entered, trace, activation⟩ := deep_entry_activation admission.gate hsites
      admission.consuming admission.lowering main sourceLookup den balance hbrw huniqW hdunW
      ⟨fun _ h => False.elim h, fun _ _ _ _ _ _ _ h => False.elim h⟩
      (fun _ h => False.elim h)
      (SlotsRel.of_tagged entry represented) compatible arity memory context callers
  have body := complete [] code H addresses external (uniqs.getD f ([], false)).2
    (duns.getD f ([], false)).2 (fun _ => False) .leaf []
    (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf)
    (sourceFunction.params.map Prod.fst)
    (DeepCtx.entryWith (sourceFunction.params.map Prod.fst) (borrows.getD f [])
      (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1) .leaf
    (Fir.bindAll .leaf (sourceFunction.params.map Prod.fst) logical)
    (Own.bindAll .leaf (sourceFunction.params.map Prod.fst) values)
    (Own.Plain.selectOwnedVals (borrows.getD f []) values) [] [] sourceFunction
    consumedFd
    {fn := f, blk := 0, rest := block.body, env := Own.bindAll .leaf (sourceFunction.params.map Prod.fst) values}
    {fn := f, label := offset, pos := 0, env := targetEnv}
    memory context base bump limit regionBytes slots lists callers sourceLookup activation
    (by simpa only [List.append_nil] using heap)
  rw [erased] at body
  refine ⟨callee, entered, ?_⟩
  have sourceArity : logical.length = sourceFunction.params.length := den.length.symm.trans arity
  rw [Fir.evalCall_of F (clock + 1) sourceLookup, Fir.callFun]
  simp only [sourceArity, ↓reduceIte, Sem.later]
  exact DeepResultAt.weaken (ctors' := F.ctors) (strictCtor0' := !Own.Plain.mapHasEnsureUnique bodies)
    (fun h => by cases h) (fun h => by cases h) (fun _ h => False.elim h) rfl
    (DeepResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
      (Own.Plain.IsoPreserved.refl H (fun _ => False))
      (HeapHistory.refl _ _) (Nat.le_refl _) body)

theorem deep_entry_eval_sim
    {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {jUniqsMap : Src.NatMap Own.Plain.JUniq} {jDunsMap : Src.NatMap Own.Plain.JDun}
    {sites : DropDeep.ProgramSites}
    {main : Nat} {sourceFunction : Fir.Fun}
    {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
    {values : List Own.RVal} {logical : List Fir.Val} {words : List Lir.Word}
    {memory : X86.Memory} {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    (hsites : DeepSitesProgramOk F bodies borrows uniqs duns jUniqsMap jDunsMap sites)
    (sourceLookup : F.fun? main = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Balance H external (Own.Plain.selectOwnedVals (borrows.getD main []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD main []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD main []) (uniqs.getD main ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD main []) values) v)
    (hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD main [])
        (Own.Plain.zipAnd (uniqs.getD main ([], false)).1 (duns.getD main ([], false)).1) values →
      Own.Plain.DeepUniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD main []) values) v)
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values words)
    (entry : ∀ r ∈ (tablesOf P pairs).rawParams main 0, r = false)
    (compatible : ∀ value ∈ values, ValueCtorOk (tablesOf P pairs) value)
    (arity : values.length = sourceFunction.params.length)
    (heap : HeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD main []) values)
      context base bump limit regionBytes slots lists) :
    let raw := Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main
    let lpD := Public.Spec.deepStage P sites (Public.Spec.rawSource config P pairs) main
    Sem.Sim (ReturnedOutput P pairs raw H addresses external context base limit regionBytes)
      Nat.succ (fun clock => Fir.run F clock main logical)
      (fun clock => Lir.eval lpD clock words memory context) := by
  dsimp only
  let raw := Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) main
  let lpD := Public.Spec.deepStage P sites (Public.Spec.rawSource config P pairs) main
  have zero : Fir.run F 0 main logical = .timeout := by
    have sourceArity : logical.length = sourceFunction.params.length := den.length.symm.trans arity
    simp only [Fir.run_eq, Fir.evalCall_of F 0 sourceLookup, Fir.callFun, sourceArity, ↓reduceIte]; rfl
  refine {
    forward := fun clock regular => by
      cases clock with
      | zero => exact False.elim (regular zero)
      | succ k =>
        obtain ⟨callee, entered, execution⟩ := deep_entry_result admission hsites
          (deep_checked_physical admission hsites main k) sourceLookup den balance hbrw huniq hdun
          represented entry compatible arity heap []
        have initialized : Lir.State.initial lpD words memory context =
            some {mem := memory, ctx := context, stack := [callee]} := by
          change (Lir.enter lpD main words).bind
            (fun frame => some ({mem := memory, ctx := context, stack := [frame]} : Lir.State)) = _
          rw [entered]; rfl
        have runs := Lir.runs_eval initialized
        have hrun : Fir.run F (k + 1) main logical = Fir.evalCall F (k + 1) main logical :=
          Fir.run_eq F (k + 1) main logical
        rw [hrun] at regular ⊢
        cases hres : Fir.evalCall F (k + 1) main logical with
        | ok resVal =>
          rw [hres] at execution
          rcases execution with ⟨after, cost, trace⟩ | failed
          · refine ⟨cost, ?_⟩
            rw [runs.eq (after.toReturned.finish trace)]
            exact .ok ⟨after.toSourceStageReturned, rfl⟩
          · obtain ⟨tc, res, reached⟩ := Sem.Forward.reaches_of_fails failed
            exact ⟨tc, by rw [runs.eq reached]; exact .resource res⟩
        | timeout => exact False.elim (regular hres)
        | resource res =>
          rw [hres] at execution
          obtain ⟨tc, r', reached⟩ := Sem.Forward.reaches_of_fails execution
          exact ⟨tc, by rw [runs.eq reached]; exact .resource r'⟩
        | trap =>
          rw [hres] at execution
          rcases execution with ⟨cost, final, trace, trapped⟩ | failed
          · have finalStep := Lir.semStep_trap.2 trapped
            have reached : Sem.Reaches (Lir.semStep lpD)
                {mem := memory, ctx := context, stack := [callee]} cost .trap :=
              .of_final trace (finalStep ▸ .trap) (Nat.le_refl _)
            exact ⟨cost, by rw [runs.eq reached]; exact .trap⟩
          · obtain ⟨tc, res, reached⟩ := Sem.Forward.reaches_of_fails failed
            exact ⟨tc, by rw [runs.eq reached]; exact .resource res⟩
        | stuck => exact ⟨0, .stuck⟩
    timeout := fun k timedOut => by
      obtain ⟨callee, entered, execution⟩ := deep_entry_result admission hsites
        (deep_checked_physical admission hsites main k) sourceLookup den balance hbrw huniq hdun
        represented entry compatible arity heap []
      have initialized : Lir.State.initial lpD words memory context =
          some {mem := memory, ctx := context, stack := [callee]} := by
        change (Lir.enter lpD main words).bind
          (fun frame => some ({mem := memory, ctx := context, stack := [frame]} : Lir.State)) = _
        rw [entered]; rfl
      rw [Fir.run_eq] at timedOut
      rw [timedOut] at execution
      rcases execution with timeout | ⟨res, failed⟩
      · exact .inl ((Lir.runs_eval initialized).eq timeout)
      · exact .inr ⟨res, (Lir.runs_eval initialized).eq failed⟩ }

private theorem inlinedDeepPublicProgram_main_upd (l : Layout) (sites : DropDeep.ProgramSites)
    (funcs : List Lir.Func) (main root : Nat) :
    Public.Spec.inlinedDeepPublicProgram l sites funcs root =
      { Public.Spec.inlinedDeepPublicProgram l sites funcs main with main := root } := by
  have h0 : rawDeepProgram l sites funcs root = { rawDeepProgram l sites funcs main with main := root } := rfl
  have h1 : ∀ p m, Inline.inlineProgram l { p with main := m } = { Inline.inlineProgram l p with main := m } := fun _ _ => rfl
  have h2 : ∀ p m, Prune.pruneUnusedReuse l { p with main := m } = { Prune.pruneUnusedReuse l p with main := m } := fun _ _ => rfl
  have h3 : ∀ p m, InlineWrappers.inlineProgram l { p with main := m } = { InlineWrappers.inlineProgram l p with main := m } := fun _ _ => rfl
  have h4 : ∀ p m, FastDec.install l { p with main := m } = { FastDec.install l p with main := m } := fun _ _ => rfl
  have h5 : ∀ p m, StaticFree.inlineProgram l { p with main := m } = { StaticFree.inlineProgram l p with main := m } := fun _ _ => rfl
  have h6 : ∀ p m, Prune.pruneDeadRuntime l { p with main := m } = { Prune.pruneDeadRuntime l p with main := m } := fun _ _ => rfl
  have h7 : ∀ p m, StaticFree.pruneDeadStaticFree l { p with main := m } = { StaticFree.pruneDeadStaticFree l p with main := m } := fun _ _ => rfl
  unfold Public.Spec.inlinedDeepPublicProgram inlinedDeepProgram
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

theorem deep_accepted_root_eval_stages {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {jUniqsMap : Src.NatMap Own.Plain.JUniq} {jDunsMap : Src.NatMap Own.Plain.JDun}
    (huse : useDeepStaticFree F bodies borrows uniqs = true)
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    (accepted : Public.lowerAuto config F bodies P borrows uniqs = .ok lowered)
    (hauto : (duns, jUniqsMap, jDunsMap) = Own.Plain.inferDeepAuto F bodies borrows uniqs) :
    let sites := DropDeep.collectProgram F bodies borrows uniqs duns jUniqsMap jDunsMap
    ∃ pairs functions,
      DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns jUniqsMap jDunsMap ∧
      ∀ root, root < P.base.size → ∀ words memory context,
        Sem.Sim Eq (Inline.inlineClock lowered.runtime.program)
          (fun clock => Lir.eval (Public.Spec.deepStage P sites (Public.Spec.rawSource config P pairs) root)
            clock words memory context)
          (fun clock => Lir.eval {lowered.runtime.program with main := root} clock words memory context) := by
  dsimp only
  obtain ⟨original, native, equal, _⟩ := Public.Spec.lowerAuto_parts accepted
  obtain ⟨main, pairs, functions, _, switches, entry, hok, consuming, rawChecked, lowering, length, program, _⟩ :=
    lowerAuto_parts_deep huse native
  have hsitesEq : sitesAuto F bodies borrows uniqs =
      DropDeep.collectProgram F bodies borrows uniqs duns jUniqsMap jDunsMap := by
    unfold sitesAuto; rw [← hauto]
  rw [hsitesEq] at program
  let sites := DropDeep.collectProgram F bodies borrows uniqs duns jUniqsMap jDunsMap
  have splitEq : lowered.runtime.program =
      (Public.Spec.inlinedDeepPublicProgram (layoutOf P) sites functions main).splitCriticalEdges := by
    rw [equal]; exact Public.Spec.assemble_split_deep program
  have split : Lir.ProgSim (Public.Spec.inlinedDeepPublicProgram (layoutOf P) sites functions main)
      lowered.runtime.program
      (Public.Spec.labels (Public.Spec.inlinedDeepPublicProgram (layoutOf P) sites functions main)) :=
    splitEq ▸ Public.Spec.program_split _
  refine ⟨pairs, functions, ⟨checked, consuming, lowering, switches, rawChecked, fun _ => hauto⟩, ?_⟩
  intro root hroot words memory context
  have splitRoot : Lir.ProgSim (Public.Spec.inlinedDeepPublicProgram (layoutOf P) sites functions root)
      {lowered.runtime.program with main := root}
      (Public.Spec.labels (Public.Spec.inlinedDeepPublicProgram (layoutOf P) sites functions main)) := by
    rw [inlinedDeepPublicProgram_main_upd (layoutOf P) sites functions main root]
    exact ⟨rfl, split.funcs⟩
  have stage12 : ∀ clock,
      Lir.eval (Public.Spec.deepStage P sites (Public.Spec.rawSource config P pairs) root)
        clock words memory context ≠ .stuck →
      Lir.eval (Public.Spec.rawDeepPublicProgram (layoutOf P) sites functions root)
        clock words memory context =
        Lir.eval (Public.Spec.deepStage P sites (Public.Spec.rawSource config P pairs) root)
          clock words memory context := by
    intro clock regular
    have first := program_eval_transfer (Public.Spec.source_raw_pruned_deep (sites := sites) lowering root)
      clock words memory context regular
    have second := program_eval_transfer (Public.Spec.source_pruned_split_deep (sites := sites) lowering root)
      clock words memory context (by rw [first]; exact regular)
    exact second.trans first
  have hsimInl := Public.Spec.sim_rawDeep_to_inlinedDeep (sites := sites) length hok hroot splitEq
    words memory context
  have hsimInl3 : Sem.Sim Eq (Inline.inlineClock lowered.runtime.program)
      (fun clock => Lir.eval (Public.Spec.rawDeepPublicProgram (layoutOf P) sites functions root)
        clock words memory context)
      (fun clock => Lir.eval {lowered.runtime.program with main := root} clock words memory context) := {
    forward := fun k hk => by
      obtain ⟨k', hr'⟩ := hsimInl.forward k hk
      by_cases hst : Lir.eval (Public.Spec.inlinedDeepPublicProgram (layoutOf P) sites functions root)
          k' words memory context = .stuck
      · rw [hst] at hr'; exact ⟨0, by rw [hr'.of_stuck]; exact .stuck⟩
      · have htr := program_eval_transfer splitRoot k' words memory context hst
        exact ⟨k', by rw [htr]; exact hr'⟩
    timeout := fun k hk => by
      rcases hsimInl.timeout k hk with hto | ⟨r, hfail⟩
      · exact .inl ((program_eval_transfer splitRoot k words memory context (by rw [hto]; intro h; cases h)).trans hto)
      · exact .inr ⟨r, (program_eval_transfer splitRoot k words memory context (by rw [hfail]; intro h; cases h)).trans hfail⟩ }
  exact {
    forward := fun k hk => by
      by_cases hst : Lir.eval (Public.Spec.deepStage P sites (Public.Spec.rawSource config P pairs) root)
          k words memory context = .stuck
      · exact ⟨0, hst ▸ .stuck⟩
      · have heq := stage12 k hst
        obtain ⟨k', hr'⟩ := hsimInl3.forward k (by rw [heq]; exact hk)
        exact ⟨k', heq ▸ hr'⟩
    timeout := fun k hk =>
      hsimInl3.timeout k ((stage12 _ (by rw [hk]; intro h; cases h)).trans hk) }

/-- **End-to-end physical simulation for deep-uniqueness public lowering (`Public.lowerAuto`)**,
returning the exact same `Sem.Sim (ReturnedOutput ...)` witness as `public_entry_eval_sim`. -/
theorem deep_public_entry_eval_sim
    {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {jUniqsMap : Src.NatMap Own.Plain.JUniq} {jDunsMap : Src.NatMap Own.Plain.JDun}
    {lowered : Public.Lowered} {root : Nat} {sourceFunction : Fir.Fun}
    {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
    {values : List Own.RVal} {logical : List Fir.Val} {words : List Lir.Word}
    {memory : X86.Memory} {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (admission : DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap)
    (accepted : Public.lowerAuto config F bodies P borrows uniqs = .ok lowered)
    (sourceLookup : F.fun? root = some sourceFunction)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Balance H external (Own.Plain.selectOwnedVals (borrows.getD root []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD root []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root []) (uniqs.getD root ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values) v)
    (hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD root [])
        (Own.Plain.zipAnd (uniqs.getD root ([], false)).1 (duns.getD root ([], false)).1) values →
      Own.Plain.DeepUniqVal F.ctors H external (Own.Plain.selectOwnedVals (borrows.getD root []) values) v)
    (represented : Rt.Proof.ListRel (fun value word => valueWord addresses value = some word) values words)
    (entry : ∀ r ∈ (tablesOf P pairs).rawParams root 0, r = false)
    (compatible : ∀ value ∈ values, ValueCtorOk (tablesOf P pairs) value)
    (arity : values.length = sourceFunction.params.length)
    (heap : HeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD root []) values)
      context base bump limit regionBytes slots lists) :
    let raw := Public.Spec.sourceStage P (Public.Spec.rawSource config P pairs) root
    Sem.Sim (ReturnedOutput P pairs raw H addresses external context base limit regionBytes)
      (Inline.inlineEntryClock lowered.runtime.program)
      (fun clock => Fir.run F clock root logical)
      (fun clock => Lir.eval {lowered.runtime.program with main := root} clock words memory context) := by
  have hroot : root < P.base.size := by
    rw [generate_size (checkScopedProgramDeep_generate admission.gate)]
    exact checkScopedProgramDeep_dense admission.gate sourceLookup
  cases huse : useDeepStaticFree F bodies borrows uniqs with
  | true =>
    have hauto := admission.hauto huse
    let sites := DropDeep.collectProgram F bodies borrows uniqs duns jUniqsMap jDunsMap
    have h1 := deep_entry_eval_sim (sites := sites) admission
      (deepSitesProgramOk_collect F bodies borrows uniqs duns jUniqsMap jDunsMap)
      sourceLookup den balance hbrw huniq hdun represented entry compatible arity heap
    obtain ⟨pairs', functions', admission', transfer⟩ :=
      deep_accepted_root_eval_stages huse admission.gate accepted hauto
    have same : pairs' = pairs := Except.ok.inj (admission'.consuming.symm.trans admission.consuming)
    subst pairs'
    have h2 := transfer root hroot words memory context
    exact (Sem.Sim.comp (Lir.eval_mono _ words memory context) h1 h2).mono
      (by rintro a c ⟨b, hr, rfl⟩; exact hr)
  | false =>
    obtain ⟨original, native, hEq, _⟩ := Public.Spec.lowerAuto_parts accepted
    have hlowNat : Native.lower config F bodies P borrows uniqs = .ok original := by
      unfold Native.lowerAuto at native
      cases hc : checkProgramAuto F bodies P borrows uniqs with
      | false =>
        simp only [hc, Bool.false_eq_true, ↓reduceIte, throw, throwThe,
          MonadExceptOf.throw, bind, Except.bind] at native
        cases native
      | true =>
        simp only [hc, huse, Bool.false_eq_true, ↓reduceIte] at native
        exact native
    obtain ⟨_, _, _, hchkProg, _⟩ := lower_parts hlowNat
    have hlowPub : Public.lower config F bodies P borrows uniqs = .ok lowered := by
      rw [← Public.Spec.lowerAuto_eq_lower_of_not_deep huse hchkProg]
      exact accepted
    have hgate := admission.gate
    simp only [checkScopedProgramDeep, Bool.and_eq_true] at hgate
    have hscoped : checkScopedProgram F bodies P borrows uniqs = true := by
      simp [checkScopedProgram, hchkProg, hgate.1.2, hgate.2]
    have admSh : CodeAdmission F bodies P config pairs functions borrows uniqs :=
      ⟨hscoped, admission.consuming, admission.lowering, admission.switches, admission.rawOk⟩
    exact public_entry_eval_sim admSh hlowPub sourceLookup den balance hbrw huniq
      represented entry compatible arity heap

private theorem selectUniqueVals_mem_deep :
    ∀ (bs us : List Bool) (vs : List RVal) (v : RVal),
      v ∈ Own.Plain.selectUniqueVals bs us vs → v ∈ vs
  | bs, us, [], _, h => by cases bs <;> cases us <;> simp [Own.Plain.selectUniqueVals] at h
  | true :: bs, [], _ :: vs, _, h => by
    simp [Own.Plain.selectUniqueVals, deep_selectUniqueVals_nil_us] at h
  | true :: bs, _ :: us, _ :: vs, v, h =>
    List.mem_cons_of_mem _ (selectUniqueVals_mem_deep bs us vs v (by simpa [Own.Plain.selectUniqueVals] using h))
  | false :: _, [], _ :: _, _, h => by
    simp [Own.Plain.selectUniqueVals, deep_selectUniqueVals_nil_us] at h
  | false :: bs, u :: us, w :: vs, v, h => by
    cases u with
    | false =>
      exact List.mem_cons_of_mem _ (selectUniqueVals_mem_deep bs us vs v (by simpa [Own.Plain.selectUniqueVals] using h))
    | true =>
      simp only [Own.Plain.selectUniqueVals, List.mem_cons] at h
      rcases h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (selectUniqueVals_mem_deep bs us vs v h')
  | [], [], _ :: _, _, h => by simp [Own.Plain.selectUniqueVals] at h
  | [], u :: us, w :: vs, v, h => by
    cases u with
    | false =>
      exact List.mem_cons_of_mem _ (selectUniqueVals_mem_deep [] us vs v (by simpa [Own.Plain.selectUniqueVals] using h))
    | true =>
      simp only [Own.Plain.selectUniqueVals, List.mem_cons] at h
      rcases h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (selectUniqueVals_mem_deep [] us vs v h')

/-- Numeric-input `DeepUniqVal` fact: every literal argument in `Own.litArgs numbers` is
immediately deeply unique on any heap. -/
theorem numeric_selectUnique_dun (ctors : List Lam.CtorInfo) (H : Own.Heap)
    (external : Nat → Nat) (owned : List Own.RVal) (bs us : List Bool) (numbers : List Nat)
    (v : Own.RVal) (hv : v ∈ Own.Plain.selectUniqueVals bs us (Own.litArgs numbers)) :
    Own.Plain.DeepUniqVal ctors H external owned v := by
  have hmem := selectUniqueVals_mem_deep bs us (Own.litArgs numbers) v hv
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp hmem
  exact ⟨trivial, fun _ hr => False.elim (Own.Plain.ReachFromVal.imm_false (fun _ h => by cases h) hr)⟩

/-- Numeric entry helper for `checkScopedProgramDeep` + `Public.lowerAuto` (mirror of
`numeric_entry`). -/
theorem deep_numeric_entry {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {config : Rt.Config} {lowered : Public.Lowered} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {jUniqsMap : Src.NatMap Own.Plain.JUniq} {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    (accepted : Public.lowerAuto config F bodies P borrows uniqs = .ok lowered)
    {f : Nat} {sourceFunction : Fir.Fun} (_sourceLookup : F.fun? f = some sourceFunction)
    {numbers : List Nat} {words : List Lir.Word} (_encoded : Rt.natWords numbers = some words)
    (_arity : numbers.length = sourceFunction.params.length)
    (_exported : f ∈ P.base.exports)
    {size budget context : Lir.Word} {memory : X86.Memory}
    (region : Rt.Proof.RegionOk context size) (readable : Rt.Proof.LirRegion memory context size)
    (hauto : useDeepStaticFree F bodies borrows uniqs = true →
      (duns, jUniqsMap, jDunsMap) = Own.Plain.inferDeepAuto F bodies borrows uniqs := by intro _; rfl) :
    ∃ pairs functions left initialized base limit,
      DeepCodeAdmission F bodies P config pairs functions borrows uniqs duns jUniqsMap jDunsMap ∧
      (∀ clock, Lir.eval {lowered.runtime.program with main := lowered.runtime.init}
        clock [size, budget] memory context = .ok ([left], initialized)) ∧
      Rt.Proof.InitPost context budget memory initialized ∧
      HeapState P pairs ({} : Own.Heap) (fun _ => none) initialized (fun _ => 0) (Own.litArgs numbers)
        context base base limit size.toNat [] (fun _ => []) := by
  obtain ⟨main, pairs, functions, admission, _⟩ := DeepCodeAdmission.of_publicAuto checked accepted hauto
  obtain ⟨left, initialized, base, limit, execution, post, emptyHeap⟩ :=
    Public.Spec.initialize_heap_auto accepted pairs region readable
  exact ⟨pairs, functions, left, initialized, base, limit, admission, execution, post,
    emptyHeap.numeric_roots numbers⟩

end IxCC.Cfg.Rc.Native.Spec
