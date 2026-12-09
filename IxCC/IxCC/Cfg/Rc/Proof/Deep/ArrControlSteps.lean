import IxCC.Cfg.Rc.Proof.Deep.ArrRhsSteps
import IxCC.Cfg.Rc.Proof.Array.ControlSteps
import IxCC.Cfg.Rc.Proof.Deep.ControlSteps
import IxCC.Cfg.Rc.Proof.Physical.SwitchCursor
import IxCC.Cfg.Rc.Proof.Physical.Jump
import IxCC.Cfg.Rc.Proof.Physical.TailCall
import IxCC.Cfg.Rc.Proof.Native.CallEntry

/-! # Control-Flow, Call & Tail-Call Physical Simulation for Deep Boxed Arrays (`ArrControlSteps.lean`)

Proves the control-flow and call steps for `Native.lowerDeepArr` / `Public.lowerDeepArr`:
1. `deepArr_case_result` (`case x alts dflt`)
2. `deepArr_jump_result` (`jmp j args`)
3. `deepArr_entry_activation` & `deepArr_self_entry_activation`
4. `deepArr_tail_result` (`tcall f args`, both self-tail and cross-function)
5. `deepArr_call_result` (`bind x (.call f args) k`) -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Deep

open IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.ArrayNative IxCC.Cfg.Rc.Proof.Array
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar
open IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx DeepCtx JCtx checkDeepCode)

/-! ## Section 1: Pure Ownership, Edge, Switch & Entry Helpers -/

section Helpers

private theorem arr_selectUniqueVals_nil_us :
    ∀ (bs : List Bool) (vs : List RVal), Own.Plain.selectUniqueVals bs [] vs = []
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | true :: bs, _ :: vs => arr_selectUniqueVals_nil_us bs vs
  | false :: bs, _ :: vs => arr_selectUniqueVals_nil_us bs vs

private theorem arr_selectUniqueVals_zipAnd :
    ∀ (bs us ds : List Bool) (vs : List RVal) (v : RVal),
      v ∈ Own.Plain.selectUniqueVals bs (Own.Plain.zipAnd us ds) vs →
      v ∈ Own.Plain.selectUniqueVals bs us vs ∧ v ∈ Own.Plain.selectUniqueVals bs ds vs
  | bs, us, ds, [], _, h => by
    cases bs <;> cases us <;> cases ds <;> simp [Own.Plain.selectUniqueVals] at h
  | true :: bs, [], _, _ :: vs, _, h => by
    simp [Own.Plain.zipAnd, Own.Plain.selectUniqueVals, arr_selectUniqueVals_nil_us] at h
  | true :: bs, _ :: _, [], _ :: vs, _, h => by
    simp [Own.Plain.zipAnd, Own.Plain.selectUniqueVals, arr_selectUniqueVals_nil_us] at h
  | true :: bs, _ :: us, _ :: ds, _ :: vs, v, h => by
    simp only [Own.Plain.zipAnd, Own.Plain.selectUniqueVals] at h ⊢
    exact arr_selectUniqueVals_zipAnd bs us ds vs v h
  | false :: _, [], _, _ :: _, _, h => by
    simp [Own.Plain.zipAnd, Own.Plain.selectUniqueVals, arr_selectUniqueVals_nil_us] at h
  | false :: _, _ :: _, [], _ :: _, _, h => by
    simp [Own.Plain.zipAnd, Own.Plain.selectUniqueVals, arr_selectUniqueVals_nil_us] at h
  | false :: bs, u :: us, d :: ds, w :: vs, v, h => by
    cases u <;> cases d <;> simp only [Own.Plain.zipAnd, Bool.and_false, Bool.and_true,
      Own.Plain.selectUniqueVals, List.mem_cons] at h ⊢
    · exact arr_selectUniqueVals_zipAnd bs us ds vs v h
    · exact ⟨(arr_selectUniqueVals_zipAnd bs us ds vs v h).1,
        Or.inr (arr_selectUniqueVals_zipAnd bs us ds vs v h).2⟩
    · exact ⟨Or.inr (arr_selectUniqueVals_zipAnd bs us ds vs v h).1,
        (arr_selectUniqueVals_zipAnd bs us ds vs v h).2⟩
    · rcases h with rfl | h'
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr (arr_selectUniqueVals_zipAnd bs us ds vs v h').1,
        Or.inr (arr_selectUniqueVals_zipAnd bs us ds vs v h').2⟩
  | [], [], _, _ :: _, _, h => by simp [Own.Plain.zipAnd, Own.Plain.selectUniqueVals] at h
  | [], _ :: _, [], _ :: _, _, h => by simp [Own.Plain.zipAnd, Own.Plain.selectUniqueVals] at h
  | [], u :: us, d :: ds, w :: vs, v, h => by
    cases u <;> cases d <;> simp only [Own.Plain.zipAnd, Bool.and_false, Bool.and_true,
      Own.Plain.selectUniqueVals, List.mem_cons] at h ⊢
    · exact arr_selectUniqueVals_zipAnd [] us ds vs v h
    · exact ⟨(arr_selectUniqueVals_zipAnd [] us ds vs v h).1,
        Or.inr (arr_selectUniqueVals_zipAnd [] us ds vs v h).2⟩
    · exact ⟨Or.inr (arr_selectUniqueVals_zipAnd [] us ds vs v h).1,
        (arr_selectUniqueVals_zipAnd [] us ds vs v h).2⟩
    · rcases h with rfl | h'
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr (arr_selectUniqueVals_zipAnd [] us ds vs v h').1,
        Or.inr (arr_selectUniqueVals_zipAnd [] us ds vs v h').2⟩

private theorem arr_evalArgs_mem_arg {ρo : Own.Env} :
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
        · obtain ⟨a', hm'', ha'⟩ := arr_evalArgs_mem_arg has v hm'
          exact ⟨a', List.mem_cons_of_mem _ hm'', ha'⟩

private theorem arr_evalArgs_mem_idx {ρo : Own.Env} :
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
        · obtain ⟨i, a', hi, ha'⟩ := arr_evalArgs_mem_idx has v hm'
          exact ⟨i + 1, a', by simpa using hi, ha'⟩

private theorem arr_evalArgs_mem_split {ρo : Own.Env} :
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
          · rcases arr_evalArgs_mem_split bs as vs' has v hm' with h1 | ⟨a', h2, h3⟩
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr ⟨a', by simp [List.zip_cons_cons, h2], h3⟩
        | true =>
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact Or.inr ⟨a, by simp [List.zip_cons_cons], ha⟩
          · rcases arr_evalArgs_mem_split bs as vs' has v hm' with h1 | ⟨a', h2, h3⟩
            · exact Or.inl h1
            · exact Or.inr ⟨a', by simp [List.zip_cons_cons, h2], h3⟩

private theorem arr_checkCallBorrowed_zip {Γ : Ctx} :
    ∀ {bs : List Bool} {args : List Fir.Arg},
      Γ.checkCallBorrowed bs args = .ok () →
      ∀ x, Fir.Arg.var x ∈ (bs.zip args).filterMap (fun p => if p.1 then some p.2 else none) →
        Γ.borrowable x = true
  | [], _, _, _, hm => by simp at hm
  | _ :: _, [], _, _, hm => by simp at hm
  | false :: bs, _ :: as, h, x, hm => by
    simp only [Own.Plain.Ctx.checkCallBorrowed] at h
    simp only [List.zip_cons_cons, List.filterMap_cons, Bool.false_eq_true, ↓reduceIte] at hm
    exact arr_checkCallBorrowed_zip h x hm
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
        · exact arr_checkCallBorrowed_zip h x hm'
    | lit _ | erased =>
      simp only [Own.Plain.Ctx.checkCallBorrowed] at h
      rcases hm with hEq | hm'
      · cases hEq
      · exact arr_checkCallBorrowed_zip h x hm'

private theorem arr_takeOwnedUniqDunArgs_dunSubUniq :
    ∀ {Γa Γb : DeepCtx} {bs us ds : List Bool} {as : List Fir.Arg},
      (∀ z, Γa.isDun z = true → Γa.ctx.isUniq z = true) →
      Γa.takeOwnedUniqDunArgs bs us ds as = .ok Γb →
      ∀ z, Γb.isDun z = true → Γb.ctx.isUniq z = true
  | _, _, _, _, _, [], hsub, h, z, hz => by
    simp only [DeepCtx.takeOwnedUniqDunArgs, Except.ok.injEq] at h; subst h; exact hsub z hz
  | _, _, true :: _, _, _, _ :: _, hsub, h, z, hz => by
    simp only [DeepCtx.takeOwnedUniqDunArgs] at h
    exact arr_takeOwnedUniqDunArgs_dunSubUniq hsub h z hz
  | Γa, Γb, false :: bs, us, ds, a :: as, hsub, h, z, hz => by
    cases a with
    | lit _ | erased =>
      simp only [DeepCtx.takeOwnedUniqDunArgs] at h
      exact arr_takeOwnedUniqDunArgs_dunSubUniq hsub h z hz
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
            apply arr_takeOwnedUniqDunArgs_dunSubUniq _ h z hz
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
      exact arr_takeOwnedUniqDunArgs_dunSubUniq hsub h z hz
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
            apply arr_takeOwnedUniqDunArgs_dunSubUniq _ h z hz
            intro y hy
            rcases Ctx.take_ok htzc with ⟨hiz0, hEqM⟩ | ⟨hiz0, _, _, hEqM⟩
            · rw [DeepCtx.isDun, hiz hiz0] at hy; rw [hEqM]; exact hsub y hy
            · rw [DeepCtx.isDun, hniz hiz0] at hy
              obtain ⟨hyne, hyd⟩ := Own.Plain.natSet_contains_erase.mp hy
              rw [hEqM]; simp only [Ctx.isUniq, Src.NatMap.contains, Src.NatMap.get?_erase, hyne, ↓reduceIte]
              exact hsub y hyd

private theorem arr_clearBorrowedUniqDun_dunSubUniq :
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
    exact arr_clearBorrowedUniqDun_dunSubUniq Γ bs as hsub z hz
  | Γ, true :: bs, a :: as, hsub, z, hz => by
    cases a with
    | lit _ | erased => exact arr_clearBorrowedUniqDun_dunSubUniq Γ bs as hsub z hz
    | var x =>
      cases hix : Γ.ctx.isImm x with
      | true =>
        simp only [DeepCtx.clearBorrowedUniqDun, hix, ↓reduceIte] at hz ⊢
        exact arr_clearBorrowedUniqDun_dunSubUniq Γ bs as hsub z hz
      | false =>
        simp only [DeepCtx.clearBorrowedUniqDun, hix, Bool.false_eq_true, ↓reduceIte] at hz ⊢
        apply arr_clearBorrowedUniqDun_dunSubUniq _ bs as _ z hz
        intro y hy
        have h1 := ((DeepCtx.clearNonImmDun_ctx (Γ.clearUniqDun x)).2 y).mp hy
        obtain ⟨hyne, hyd⟩ := Own.Plain.natSet_contains_erase.mp h1.2
        simp only [DeepCtx.clearNonImmDun, DeepCtx.clearUniqDun, Ctx.isUniq, Ctx.clearUniq,
          Src.NatMap.contains, Src.NatMap.get?_erase, hyne, ↓reduceIte]
        exact hsub y hyd

private theorem arr_takeOwnedUniqDunArgs_owned_idx :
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
      exact arr_takeOwnedUniqDunArgs_owned_idx h (by simpa using ha) (by simpa using hb) hni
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
        exact arr_takeOwnedUniqDunArgs_owned_idx h (by simpa using ha) (by simpa using hb) hni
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
                arr_takeOwnedUniqDunArgs_owned_idx h (by simpa using ha) (by simpa using hb) hniM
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
        exact arr_takeOwnedUniqDunArgs_owned_idx h (by simpa using ha) (by simp) hni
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
                arr_takeOwnedUniqDunArgs_owned_idx h (by simpa using ha) (by simp) hniM
              have hle := hwk.tokens z
              exact ⟨by omega, hbd⟩

private theorem arr_argsFit_false : ∀ (args : List Fir.Arg),
    Raw.argsFit (fun _ => false) [] args = true
  | [] => rfl
  | a :: rest => by
    simp only [Raw.argsFit, List.headD_nil, List.tail_nil, argFits_false_false, Bool.true_and]
    exact arr_argsFit_false rest

private theorem arr_slotsRel_of_forall2 {addresses : AddressMap} :
    ∀ {rs : List Bool} {vs : List Own.RVal} {ws : List Lir.Word},
      (∀ r ∈ rs, r = false) →
      Sem.Forall2 (fun v w => valueWord addresses v = some w) vs ws →
      SlotsRel addresses rs vs ws
  | rs, [], [], _, .nil => .nil rs
  | rs, v :: vs, w :: ws, hrs, .cons hvw hrest => by
    have hhd : rs.headD false = false := by
      cases rs with
      | nil => rfl
      | cons r rt => exact hrs r List.mem_cons_self
    have htl : ∀ r ∈ rs.tail, r = false := by
      cases rs with
      | nil => intro _ h; cases h
      | cons _ rt => intro r hr; exact hrs r (List.mem_cons_of_mem _ hr)
    exact .cons (by rw [hhd]; exact SlotVal.tagged.mpr hvw) (arr_slotsRel_of_forall2 htl hrest)

private theorem arr_forall2_of_slotsRel {addresses : AddressMap} :
    ∀ {rs : List Bool} {vs : List Own.RVal} {ws : List Lir.Word},
      (∀ r ∈ rs, r = false) →
      SlotsRel addresses rs vs ws →
      Sem.Forall2 (fun v w => valueWord addresses v = some w) vs ws
  | _, [], [], _, .nil _ => .nil
  | rs, v :: vs, w :: ws, hrs, .cons hvw hrest => by
    have hhd : rs.headD false = false := by
      cases rs with
      | nil => rfl
      | cons r rt => exact hrs r List.mem_cons_self
    have htl : ∀ r ∈ rs.tail, r = false := by
      cases rs with
      | nil => intro _ h; cases h
      | cons _ rt => intro r hr; exact hrs r (List.mem_cons_of_mem _ hr)
    rw [hhd, SlotVal.tagged] at hvw
    exact .cons hvw (arr_forall2_of_slotsRel htl hrest)

private theorem rewriteArrStmt_user_call_eq (l : Layout) (fs : DropDeep.FunSites)
    {x f : Nat} {as : List Lir.Arg} (hf : f < l.sourceCount) :
    StaticFree.rewriteArrStmt l fs (.call [x] f as) = .call [x] f as := by
  have hneDec : f ≠ l.decWrapper := by simp only [Layout.decWrapper]; omega
  unfold StaticFree.rewriteArrStmt
  cases as with
  | nil => rfl
  | cons a1 rest =>
    cases rest with
    | nil => cases a1 <;> simp [hneDec]
    | cons _ _ => cases a1 <;> rfl

private theorem firCase_hasToList_arr {key : Key.CtorKey} :
    ∀ {alts : List Fir.Alt} {d : Option Fir.Code} {fbody : Fir.Code},
      Fir.altsHaveToList alts = false →
      Fir.optHasToList d = false →
      firCase key alts d = some fbody →
      fbody.hasToList = false
  | [], none, _, _, _, h => by simp [firCase] at h
  | [], some c, _, _, hd, h => by
    simp only [firCase, Option.some.injEq] at h; subst h; simpa [Fir.optHasToList] using hd
  | .mk tag b :: rest, d, fbody, hal, hd, h => by
    simp only [Fir.altsHaveToList, Bool.or_eq_false_iff] at hal
    simp only [firCase] at h
    by_cases ht : tag = key
    · subst ht; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact hal.1
    · simp only [ht, ↓reduceIte] at h; exact firCase_hasToList_arr hal.2 hd h

private theorem operandsAt_arrTables_any (P : Program) (pairs : List (Nat × Cfg.Fun))
    (f g b : Nat) (args : List Fir.Arg) :
    Rt.Lower.operandsAt f ((arrTablesOf P pairs).rawParams g b) args = Rt.Lower.operands f args := by
  have hnil : (arrTablesOf P pairs).rawParams g b = [] := rfl
  rw [hnil]
  induction args with
  | nil => rfl
  | cons a rest ih =>
    simp only [Rt.Lower.operandsAt, Rt.Lower.operands, Rt.Lower.operandAt, List.headD_nil,
      List.tail_nil, Bool.false_eq_true, ↓reduceIte]
    rw [ih]; cases a <;> rfl

private theorem lookupJ_mem_arr {j : Fir.JoinId} :
    ∀ {js : List Fir.JEntry} {entry : Fir.JEntry} {rest : List Fir.JEntry},
      Fir.lookupJ j js = some (entry, rest) →
      entry ∈ js ∧ ∀ e ∈ rest, e ∈ js
  | [], _, _, h => by simp [Fir.lookupJ] at h
  | e :: es, entry, rest, h => by
    simp only [Fir.lookupJ] at h
    split at h
    · cases h; exact ⟨List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ hx⟩
    · obtain ⟨h1, h2⟩ := lookupJ_mem_arr h
      exact ⟨List.mem_cons_of_mem _ h1, fun x hx => List.mem_cons_of_mem _ (h2 x hx)⟩

private theorem deepArr_ownCase_erase (x : Fir.Var) (key : Key.CtorKey) {Δ : JCtx} {Γ : DeepCtx}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known}
    {jUniqs : Own.Plain.JUniq} {jDuns : Own.Plain.JDun} {allowUniqReset : Bool}
    {slotBase : Nat} {sf : DropDeep.FunSites} {sm : DropDeep.SetUniqMap} :
    ∀ (alts : List Own.Plain.Alt) (d : Option Own.Plain.Code),
    Own.Plain.checkDeepAlts Δ Γ x alts borrows uniqs duns retUniq retDun ctors known
      jUniqs jDuns allowUniqReset false = .ok () →
    Own.Plain.checkDeepOpt Δ Γ d borrows uniqs duns retUniq retDun ctors known
      jUniqs jDuns allowUniqReset false = .ok () →
    DropDeep.DeepSitesOkAlts slotBase borrows uniqs duns ctors known jUniqs jDuns sf Γ x alts →
    DropDeep.DeepSitesOkOpt slotBase borrows uniqs duns ctors known jUniqs jDuns sf Γ d →
    DropDeep.DeepSetUniqOkAlts borrows uniqs duns ctors known jUniqs jDuns sm Γ x alts →
    DropDeep.DeepSetUniqOkOpt borrows uniqs duns ctors known jUniqs jDuns sm Γ d →
    ∀ fbody, firCase key (Own.Plain.eraseAlts alts) (Own.Plain.eraseOpt d) = some fbody →
    ∃ body Γb, ownCase key alts d = some body ∧ Own.Plain.eraseCode body = fbody ∧
      checkDeepCode Δ Γb body borrows uniqs duns retUniq retDun ctors known
        jUniqs jDuns allowUniqReset false = .ok () ∧
      DropDeep.DeepSitesOk slotBase borrows uniqs duns ctors known jUniqs jDuns sf Γb body ∧
      DropDeep.DeepSetUniqOk borrows uniqs duns ctors known jUniqs jDuns sm Γb body ∧
      (Γb = Γ ∨ Γb = Γ.setCtor x key)
  | [], none, _, _, _, _, _, _, _, h => by simp [Own.Plain.eraseAlts, Own.Plain.eraseOpt, firCase] at h
  | [], some c, _, ho, _, hso, _, hsuo, _, h => by
    simp only [Own.Plain.eraseAlts, Own.Plain.eraseOpt, firCase, Option.some.injEq] at h
    exact ⟨c, Γ, rfl, h, by simpa [Own.Plain.checkDeepOpt] using ho, hso, hsuo, Or.inl rfl⟩
  | .mk tag b :: rest, d, ha, ho, hsa, hso, hsua, hsuo, fbody, h => by
    obtain ⟨tb, tr⟩ := Own.Plain.checkDeepAlts_cons ha
    simp only [Own.Plain.eraseAlts, firCase] at h
    by_cases ht : tag = key
    · subst ht
      simp only [↓reduceIte, Option.some.injEq] at h
      exact ⟨b, Γ.setCtor x tag, by simp [ownCase], h, tb, hsa.1, hsua.1, Or.inr rfl⟩
    · simp only [ht, ↓reduceIte] at h
      obtain ⟨body, Γb, chosen, erased, typed, hsb, hsub, hΓb⟩ :=
        deepArr_ownCase_erase x key rest d tr ho hsa.2 hso hsua.2 hsuo fbody h
      exact ⟨body, Γb, by simp [ownCase, ht, chosen], erased, typed, hsb, hsub, hΓb⟩

private theorem deepArr_case_layout_slot {slotBase : Nat} {F : Fir.Program} {P : Program}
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

/-- Edge transfer over `arrTablesOf P pairs` (all parameters/vars tagged; `rawParams = []`). -/
private theorem deepArr_take_edge {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {uniqSets : ArrayUniq.ProgramUniqSets}
    {fn blockId : Nat} {original actual : Cfg.Fun} {block targetBlock : Cfg.Block}
    {fnObj : Lir.Func} {starts : Src.NatMap Nat} {off low : Nat} {C : List Rt.Lower.PBlock}
    (consuming : ArrayNative.consumeFunction P (layoutOf P) (Raw.trivialArrLayout F) fn original uniqSets false = .ok actual)
    (actualLookup : (consumed P pairs).fun? fn = some actual)
    (blockLookup : original.blocks[blockId]? = some block)
    (functionLookup : lp.funcs[fn]? = some fnObj)
    (layout : Rt.Proof.Lowered (arrTablesOf P pairs) fn actual fnObj starts)
    (start : starts.get? blockId = some off) (held : Rt.Proof.Holds fn fnObj off starts C)
    (lower : off ≤ low) {e : Cfg.Edge} (member : e ∈ block.term.edges)
    (targetLookup : original.blocks[e.target]? = some targetBlock)
    {pe : Rt.Lower.PEdge} {le : Lir.Edge}
    (edge : Rt.Proof.EdgeOk C fn (arrTablesOf P pairs) e pe)
    (resolved : Rt.Lower.resolveEdge fn off starts pe = .ok le)
    {addresses : AddressMap} {bound : Nat} {lexical saved cfgEnv : Own.Env}
    {registerEnv : Lir.Env}
    (sub : EnvSub lexical cfgEnv) (savedSub : EnvSub saved cfgEnv)
    (registers : FusedWords addresses (Omit (arrTablesOf P pairs) fn actual) bound cfgEnv registerEnv)
    {values : List Own.RVal} (arguments : Own.evalArgs lexical e.args = some values)
    (arity : targetBlock.params.length = values.length)
    (real : ∀ x ∈ targetBlock.params.map Prod.fst, x < bound)
    {mem : X86.Memory} {context : Lir.Word} {callers : List Lir.Frame} {initial : Lir.State}
    (reached : Rt.Proof.ReachesEdge lp fn fnObj mem context callers low initial le registerEnv) :
    Sem.Fails (Lir.semStep lp) initial ∨
      ∃ offset charges label words after,
        starts.get? e.target = some offset ∧ low ≤ label ∧
        Sem.Forall2 (fun v w => valueWord addresses v = some w) values words ∧
        Lir.bindParams registerEnv (targetBlock.params.map Prod.fst) words = some after ∧
        Sem.Star (Lir.semStep lp) initial (charges + (decide (offset ≤ label)).toNat)
          (Lir.atState mem context fn offset 0 after callers) ∧
        e.back = decide (e.target ≤ blockId) ∧
        e.back.toNat ≤ charges + (decide (offset ≤ label)).toNat ∧
        (e.back = true → decide (offset ≤ label) = true) ∧
        DeepArrConsumedCursor F P pairs lp
          {fn, blk := e.target, rest := targetBlock.body,
            env := Own.bindAll cfgEnv (targetBlock.params.map Prod.fst) values}
          {fn, label := offset, pos := 0, env := after} uniqSets ∧
        EnvSub (Own.bindAll saved (targetBlock.params.map Prod.fst) values)
          (Own.bindAll cfgEnv (targetBlock.params.map Prod.fst) values) ∧
        FusedWords addresses (Omit (arrTablesOf P pairs) fn actual) bound
          (Own.bindAll cfgEnv (targetBlock.params.map Prod.fst) values) after := by
  obtain ⟨body', _, actualBlock⟩ := (arrConsume_function_parts consuming).2.2.2.2.2 blockLookup
  obtain ⟨targetBody, targetMapping, actualTarget⟩ := (arrConsume_function_parts consuming).2.2.2.2.2 targetLookup
  obtain ⟨offset, _, _, _, targetStart, _⟩ := layout.chunk actualTarget
  obtain ⟨physicalBlock, physicalLookup, params⟩ := layout.head actualTarget targetStart
  have headP : Rt.Proof.headParams actual e.target {targetBlock with body := targetBody} =
      targetBlock.params.map Prod.fst := by
    unfold Rt.Proof.headParams
    cases merged : Rt.Proof.mergedOf actual
    · simp
    · simp [Rt.Proof.merged_target merged actualBlock member]
  have back : e.back = true → offset ≤ low := by
    intro hb
    rw [layout.edges actualBlock member] at hb
    have := layout.mono targetStart start (of_decide_eq_true hb)
    omega
  obtain ⟨charges, label, pos, lowerL, trace, step⟩ := reached
  rcases edge with ⟨operands, lowered, rfl⟩ | ⟨cold, lowered, rfl, coldBlock⟩
  · simp only [Rt.Lower.resolveEdge, Rt.Lower.resolveTgt, targetStart, bind, Except.bind,
      pure, Except.pure, Except.ok.injEq] at resolved
    subst resolved
    rw [operandsAt_arrTables_any] at lowered
    have hlive : ∀ a ∈ e.args, Rt.Proof.LiveArg (Omit (arrTablesOf P pairs) fn actual) a := by
      intro a ha y hy
      rintro (hf | hr)
      · exact Rt.Proof.edge_live actualBlock member a ha y hy hf
      · simp [arrTablesOf_rawVar] at hr
    have cfgArgs : Own.evalArgs cfgEnv e.args = some values := Cfg.Proof.evalArgs_sub sub arguments
    obtain ⟨words, actualEval, hrelWords⟩ := evalOperands_fusedWords registers lowered hlive cfgArgs
    have hslots : SlotsRel addresses ((targetBlock.params.map Prod.fst).map ((arrTablesOf P pairs).rawVar fn))
        values words :=
      arr_slotsRel_of_forall2 (fun _ hr => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; rfl) hrelWords
    have hraws : RawWords ((arrTablesOf P pairs).rawVar fn) cfgEnv registerEnv :=
      RawWords.of_noRaw (fun _ => rfl)
    obtain ⟨after, binding, related, _⟩ :=
      slots_bindParams registers hraws hslots (by simpa using arity) real
    have jump := step words physicalBlock after actualEval physicalLookup
      ((params.trans headP) ▸ binding)
    have charged : e.back = true → decide (offset ≤ label) = true := fun hb =>
      decide_eq_true (Nat.le_trans (back hb) lowerL)
    have costBound : e.back.toNat ≤ charges + (decide (offset ≤ label)).toNat := by
      cases hb : e.back
      · simp
      · rw [charged hb]; simp
    refine .inr ⟨offset, charges, label, words, after, targetStart, lowerL, hrelWords, binding,
      trace.trans (Lir.star_of_step jump), layout.edges actualBlock member, costBound, charged,
      ⟨targetBody, targetMapping,
        Cursor.head actualLookup functionLookup layout actualTarget targetStart _ _⟩,
      Cfg.Proof.Sub.bindAll savedSub _ _, related⟩
  · simp only [Rt.Lower.resolveEdge, Rt.Lower.resolveTgt, Rt.Lower.loc, bind, Except.bind,
      pure, Except.pure, Except.ok.injEq] at resolved
    subst resolved
    obtain ⟨pblk, pres, pblkLookup⟩ := held coldBlock
    obtain ⟨pparams, pbody, pterm⟩ := Rt.Proof.resolveBlock_ok pres
    simp only [Rt.Lower.resolveTerm, pure, Except.pure, Except.ok.injEq] at pterm
    have jump := step [] pblk registerEnv rfl pblkLookup (by simp [pparams, Lir.bindParams])
    refine .inl ⟨charges + (decide (off + cold ≤ label)).toNat, _, .natOverflow,
      trace.trans (Lir.semStep_next.mpr jump |> Sem.Star.single), ?_⟩
    exact Lir.semStep_fail.2 (Lir.fail_at functionLookup pblkLookup
      (by rw [← Array.length_toList, pbody]; rfl) pterm.symm)

/-- Switch cursor step over `arrTablesOf P pairs` and `UnifiedAllocatorReady` (reusing `fused_switch`,
`arr_dynamic_switch`, and `scalar_switch`). -/
private theorem deepArr_switch_reaches {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (consuming : ArrayNative.consumeAll P (Raw.trivialArrLayout F) uniqSets false = .ok pairs)
    (switches : Rt.checkSwitches P.base = .ok ())
    (hnoArr : (!P.base.ctors.any (·.key == .arr)) = true)
    (hnoZ : P.base.known.natZero ≠ some .arr) (hnoS : P.base.known.natSucc ≠ some .arr)
    {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame}
    {addresses : AddressMap} {H : Own.Heap} {bound : Nat} {actual fd : Cfg.Fun}
    (frame : DeepArrFrameState F P pairs lp addresses H.size bound actual source target uniqSets)
    (range : source.fn < P.base.size) (sourceLookup : P.base.fun? source.fn = some fd)
    {block : Cfg.Block} (blockLookup : fd.blocks[source.blk]? = some block)
    (finished : source.rest = []) {x : Nat} {alts : List (Key.CtorKey × Cfg.Edge)}
    {default : Option Cfg.Edge} (terminal : block.term = .switch x alts default)
    {mem : X86.Memory} {context base bump limit : Lir.Word} {external : Nat → Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (compatibleHeap : ArrHeapCtorOk (arrTablesOf P pairs) H) (real : bound ≤ Rt.Proof.supOf actual)
    (done : ∀ blk, actual.blocks[source.blk]? = some blk →
      Rt.Proof.FusedDone (arrTablesOf P pairs) actual blk source)
    {value : Own.RVal} (lookup : source.env.get? x = some value)
    {key : Key.CtorKey} {fields : List Own.RVal}
    (constructor : value.asCtor (arrTablesOf P pairs).known H = some (key, fields))
    {edge : Cfg.Edge} (selected : Cfg.selectEdge key alts default = some edge)
    (callers : List Lir.Frame) :
    (∃ fnObj starts off C low pe le targetEnv,
      lp.funcs[source.fn]? = some fnObj ∧ Rt.Proof.Lowered (arrTablesOf P pairs) source.fn actual fnObj starts ∧
      starts.get? source.blk = some off ∧ Rt.Proof.Holds source.fn fnObj off starts C ∧ off ≤ low ∧
      Rt.Proof.EdgeOk C source.fn (arrTablesOf P pairs) edge pe ∧
      edge.back = decide (edge.target ≤ source.blk) ∧
      Rt.Lower.resolveEdge source.fn off starts pe = .ok le ∧
      Rt.Proof.ReachesEdge lp source.fn fnObj mem context callers low
        (Lir.atState mem context target.fn target.label target.pos target.env callers) le targetEnv ∧
      FusedWords addresses (Omit (arrTablesOf P pairs) source.fn actual) bound source.env targetEnv) ∨
    Sem.Fails (Lir.semStep lp)
      (Lir.atState mem context target.fn target.label target.pos target.env callers) := by
  obtain ⟨original, consumedFd, originalLookup, receipt, consumedLookup⟩ :=
    arrConsumeAll_entry consuming range
  have sameSource : original = fd := Option.some.inj (originalLookup.symm.trans sourceLookup)
  subst original
  have sameTarget : consumedFd = actual := Option.some.inj (consumedLookup.symm.trans frame.lookup)
  subst consumedFd
  obtain ⟨body, _, actualBlock⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  obtain ⟨rest, consumeRest, position⟩ := frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst rest
  have cursor : Cursor (arrTablesOf P pairs) (consumed P pairs) lp source target := by
    have equal : {source with rest := []} = source := by cases source; simp_all
    rw [equal] at position; exact position
  obtain ⟨pins, accepted⟩ := arr_admitted_switch_checks pairs switches sourceLookup blockLookup terminal
  obtain ⟨fd', block', fnObj, starts, off, C, state, final, hfd, hb, hF, layout, start,
    held, lowering, extension, labels, opened, supply, _, fn, label, pos⟩ := cursor
  have sameFd : fd' = actual := Option.some.inj (hfd.symm.trans frame.lookup)
  subst fd'
  have sameBlock : block' = {block with body} := Option.some.inj (hb.symm.trans actualBlock)
  subst block'
  rw [finished] at lowering
  have code := Rt.Proof.rest_nil lowering
  have noRaw : ∀ y, (arrTablesOf P pairs).rawVar source.fn y = false := fun _ => rfl
  cases fused : Rt.Lower.fusable (arrTablesOf P pairs) (Rt.Lower.useCounts actual) {block with body} with
  | some row =>
    obtain ⟨init, condition, left, right⟩ := row
    simp only [fused] at code
    rcases fused_switch hF held actualBlock fused finished (done _ actualBlock) code labels opened
        (Rt.Proof.Grows.refl _) extension (frame.words.toFused noRaw) terminal lookup constructor selected
        with success | failure
    · obtain ⟨pe, le, targetEnv, edgeOk, back, resolved, reached, words⟩ := success
      refine .inl ⟨fnObj, starts, off, C, off + state.cur, pe, le, targetEnv, hF, layout,
        start, held, Nat.le_add_right _ _, edgeOk, back, resolved, ?_, words.ofFused⟩
      simpa only [fn, label, pos] using reached
    · exact .inr (by simpa only [fn, label, pos] using failure)
  | none =>
    simp only [fused] at code
    simp only [terminal, Rt.Lower.term] at code
    have materialized : ¬ Rt.Proof.Fused (arrTablesOf P pairs) actual x := by
      intro omitted
      have impossible := (Rt.Proof.fused_once omitted actualBlock).2 alts default terminal
      rw [fused] at impossible; cases impossible
    have kept : ¬ Omit (arrTablesOf P pairs) source.fn actual x := by
      rintro (omitted | raw)
      · exact materialized omitted
      · simp [arrTablesOf_rawVar] at raw
    have fresh : bound ≤ state.fresh := Nat.le_trans real supply
    have hneArr : key ≠ .arr :=
      arr_selectEdge_ne_arr code (arr_keyKind_arr_none (by simpa using hnoArr) hnoZ hnoS) accepted selected
    have hdis : Rt.Proof.Dispatches (arrTablesOf P pairs) H value alts :=
      arr_compatible_dispatches pins accepted (frame.compatible x value lookup materialized)
        compatibleHeap constructor selected hneArr
    have reaches : ∃ pe le targetEnv,
        Rt.Proof.EdgeOk C source.fn (arrTablesOf P pairs) edge pe ∧
        edge.back = decide (edge.target ≤ source.blk) ∧
        Rt.Lower.resolveEdge source.fn off starts pe = .ok le ∧
        Rt.Proof.ReachesEdge lp source.fn fnObj mem context callers (off + state.cur)
          (Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env callers)
          le targetEnv ∧
        FusedWords addresses (Omit (arrTablesOf P pairs) source.fn actual) bound source.env targetEnv := by
      by_cases cell : ∃ location, value = .loc location
      · obtain ⟨location, rfl⟩ := cell
        obtain ⟨pe, le, targetEnv, h1, h2, h3, h4, h5, _⟩ :=
          arr_dynamic_switch hF held code labels opened (Rt.Proof.Grows.refl _) extension
            ready frame.words fresh kept lookup constructor selected hdis hneArr
        exact ⟨pe, le, targetEnv, h1, h2, h3, h4, h5⟩
      · have hvalOk : ValueCtorOk (arrTablesOf P pairs) value := by
          have hok := frame.compatible x value lookup materialized
          cases value with
          | lit _ | loc _ | erased => trivial
          | ctor0 c =>
            rcases hok with h1 | hArr
            · exact h1
            · exfalso
              simp only [Own.RVal.asCtor, Option.some.injEq, Prod.mk.injEq] at constructor
              rw [hArr] at constructor; exact hneArr constructor.1.symm
        obtain ⟨pe, le, targetEnv, h1, h2, h3, h4, h5, _⟩ :=
          scalar_switch hF held code labels opened (Rt.Proof.Grows.refl _) extension
            frame.words fresh kept lookup constructor selected hdis hvalOk (fun l eq => cell ⟨l, eq⟩)
        exact ⟨pe, le, targetEnv, h1, h2, h3, h4, h5⟩
    obtain ⟨pe, le, targetEnv, edgeOk, back, resolved, reached, words⟩ := reaches
    refine .inl ⟨fnObj, starts, off, C, off + state.cur, pe, le, targetEnv, hF, layout,
      start, held, Nat.le_add_right _ _, edgeOk, back, resolved, ?_, words⟩
    simpa only [fn, label, pos] using reached

private theorem deepArr_case_entry_slot {slotBase : Nat} {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program} {uniqSets : ArrayUniq.ProgramUniqSets}
    (consuming : ArrayNative.consumeAll P (Raw.trivialArrLayout F) uniqSets false = .ok pairs)
    (switches : Rt.checkSwitches P.base = .ok ())
    (hnoArr : (!P.base.ctors.any (·.key == .arr)) = true)
    (hnoZ : P.base.known.natZero ≠ some .arr) (hnoS : P.base.known.natSucc ≠ some .arr)
    {source : Cfg.Frame} {target : Lir.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {x : Fir.Var} {alts : List Own.Plain.Alt} {default : Option Own.Plain.Code}
    {key : Key.CtorKey} {body : Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (sourceState : AtSlot slotBase F P source ρ saved (.case x alts default) rslots)
    (selected : ownCase key alts default = some body)
    {addresses : AddressMap} {H : Own.Heap} {bound : Nat} {function : Cfg.Fun}
    (frame : DeepArrFrameState F P pairs lp addresses H.size bound function source target uniqSets)
    (range : source.fn < P.base.size) (real : bound ≤ Rt.Proof.supOf function)
    (done : ∀ block, function.blocks[source.blk]? = some block →
      Rt.Proof.FusedDone (arrTablesOf P pairs) function block source)
    {value : Own.RVal} (lookup : ρ.get? x = some value) {fields : List Own.RVal}
    (constructor : value.asCtor (arrTablesOf P pairs).known H = some (key, fields))
    {mem : X86.Memory} {context base bump limit : Lir.Word} {external : Nat → Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (compatibleHeap : ArrHeapCtorOk (arrTablesOf P pairs) H)
    (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ after final cost,
      AtSlot slotBase F P after ρ saved body rslots ∧
      DeepArrFrameState F P pairs lp addresses H.size bound function after final uniqSets ∧
      Sem.Star (Lir.semStep lp) {mem, ctx := context, stack := target :: callers} cost
        {mem, ctx := context, stack := final :: callers} ∧
      final.dsts = [] ∧ after.fn = source.fn ∧
      (∀ block, function.blocks[after.blk]? = some block →
        Rt.Proof.FusedDone (arrTablesOf P pairs) function block after)) ∨
    Sem.Fails (Lir.semStep lp) {mem, ctx := context, stack := target :: callers} := by
  have lexical : EnvSub ρ source.env := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := sourceState; exact sub
  obtain ⟨fd, block, edges, fallback, edge, targetBlock, sourceLookup, blockLookup,
    finished, terminal, choice, noArgs, forward, targetLookup, noParams, enteredLayout⟩ :=
    deepArr_case_layout_slot sourceState selected
  obtain ⟨original, actual, originalLookup, receipt, actualLookup⟩ := arrConsumeAll_entry consuming range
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
  rcases deepArr_switch_reaches consuming switches hnoArr hnoZ hnoS frame range sourceLookup blockLookup
      finished terminal ready compatibleHeap real done (lexical x value lookup) constructor choice
      callers with reached | failure
  · obtain ⟨native, starts, off, chunks, low, pe, le, targetEnv, nativeLookup, layout, start,
      held, lower, edgeOk, back, resolved, reached, words⟩ := reached
    have arguments : Own.evalArgs ρ edge.args = some [] := by simp [noArgs, Own.evalArgs]
    rcases deepArr_take_edge receipt frame.lookup blockLookup nativeLookup layout start held lower
        member targetLookup edgeOk resolved lexical lexical words arguments
        (by simp [noParams]) (by simp [noParams]) reached with failure | success
    · exact .inr (same ▸ failure)
    · obtain ⟨offset, charges, currentLabel, values, finalEnv, targetStart, labelLower, represented,
        binding, trace, actualBack, costBound, charged, entered, savedEnv, registers⟩ := success
      simp only [noParams, List.map_nil, Own.bindAll] at entered registers
      let after : Cfg.Frame := {source with blk := edge.target, rest := targetBlock.body}
      let final : Lir.Frame := {fn := source.fn, label := offset, pos := 0, env := finalEnv}
      rw [same] at trace
      refine .inl ⟨after, final, charges + (decide (offset ≤ currentLabel)).toNat, enteredLayout,
        ⟨frame.lookup, entered, registers, frame.bounded, frame.compatible⟩,
        trace, rfl, rfl, ?_⟩
      intro consumedTarget foundTarget
      obtain ⟨targetBody, mapping, actualTarget⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 targetLookup
      rw [foundTarget] at actualTarget; cases actualTarget
      intro init condition left right fused empty
      have originalEmpty : targetBlock.body = [] := empty
      have actualEmpty : targetBody = [] := by
        simpa only [originalEmpty, List.mapM_nil, pure, Except.pure, Except.ok.injEq] using mapping.symm
      obtain ⟨x, op, alts, default, nonempty, _⟩ := Rt.Proof.fusable_some fused
      simp [actualEmpty] at nonempty
  · exact .inr (same ▸ failure)

private theorem deepArr_jump_entry_slot {slotBase : Nat} {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program} {uniqSets : ArrayUniq.ProgramUniqSets}
    (consuming : ArrayNative.consumeAll P (Raw.trivialArrLayout F) uniqSets false = .ok pairs)
    {source : Cfg.Frame} {target : Lir.Frame} {ρ : Own.Env} {saved rest : List Own.Plain.JEntry}
    {j : Fir.JoinId} {args : List Fir.Arg} {entry : Own.Plain.JEntry} {rslots : Src.NatMap Own.RVal}
    (sourceState : AtSlot slotBase F P source ρ saved (.jmp j args) rslots)
    (found : Own.Plain.lookupJ j saved = some (entry, rest))
    {values : List Own.RVal} (arguments : Own.evalArgs ρ args = some values)
    (arity : values.length = entry.params.length)
    {addresses : AddressMap} {heapSize bound : Nat} {function : Cfg.Fun}
    (frame : DeepArrFrameState F P pairs lp addresses heapSize bound function source target uniqSets)
    (range : source.fn < P.base.size)
    (paramsReal : ∀ fd, P.base.fun? source.fn = some fd →
      ∀ (label : Nat) (block : Cfg.Block), fd.blocks[label]? = some block →
        ∀ x ∈ block.params.map Prod.fst, x < bound)
    (running : target.dsts = []) (mem : X86.Memory) (context : Lir.Word) (callers : List Lir.Frame) :
    (∃ after final cost,
      AtSlot slotBase F P after (Own.bindAll entry.env entry.params values) (entry.after rest) entry.body .leaf ∧
      DeepArrFrameState F P pairs lp addresses heapSize bound function after final uniqSets ∧
      Sem.Star (Lir.semStep lp) {mem, ctx := context, stack := target :: callers} cost
        {mem, ctx := context, stack := final :: callers} ∧
      entry.charged.toNat ≤ cost ∧ final.dsts = [] ∧
      after.fn = source.fn ∧
      (∀ block, function.blocks[after.blk]? = some block →
        Rt.Proof.FusedDone (arrTablesOf P pairs) function block after)) ∨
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
  obtain ⟨original, actual, originalLookup, receipt, actualLookup⟩ := arrConsumeAll_entry consuming range
  have originalEqual : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst original
  have actualEqual : actual = function := Option.some.inj (actualLookup.symm.trans frame.lookup)
  subst actual
  have member : edge ∈ block.term.edges := by simp [block, Cfg.Term.edges]
  obtain ⟨blockBody, _, actualBlock⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  obtain ⟨restC, hrestC, curPos⟩ := frame.cursor
  rw [finished] at hrestC
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrestC
  subst restC
  obtain ⟨native, starts, off, chunks, low, pe, le, nativeLookup, layout, start, held,
      nativeLower, edgeOk, back, resolved, reached⟩ :=
    curPos.jump_reaches frame.lookup actualBlock rfl (show ({block with body := blockBody}).term = .jump edge from rfl)
      mem context callers
  have length : targetBlock.params.length = values.length := by
    dsimp only [targetBlock]; rw [arity, paramsEq]; simp
  have real := paramsReal fd lookup bj targetBlock targetLookup'
  rcases deepArr_take_edge receipt frame.lookup blockLookup nativeLookup layout start held nativeLower
      member targetLookup' edgeOk resolved sub savedSub frame.words arguments length real
      reached with failure | success
  · right
    have same : Lir.atState mem context target.fn target.label target.pos target.env callers =
        ({mem, ctx := context, stack := target :: callers} : Lir.State) := by
      cases target; simp_all [Lir.atState]
    rw [same] at failure; exact failure
  · obtain ⟨offset, charges, currentLabel, words, targetEnv, targetStart, labelLower, represented,
      binding, trace, actualBack, costBound, charged, entered, savedEnv, registers⟩ := success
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
    have compatible := frame.compatible.args (Rt.Proof.edge_live actualBlock member) frameArgs
    have same : Lir.atState mem context target.fn target.label target.pos target.env callers =
        ({mem, ctx := context, stack := target :: callers} : Lir.State) := by
      cases target; simp_all [Lir.atState]
    rw [same] at trace
    refine .inl ⟨after, final, charges + (decide (offset ≤ currentLabel)).toNat, restored,
      ⟨frame.lookup, entered, registers,
        frame.bounded.bindAll _ (frame.bounded.args args frameArgs),
        frame.compatible.bindAll _ _ compatible⟩,
      trace, costBound, rfl, rfl, ?_⟩
    · intro consumedTarget foundTarget
      obtain ⟨targetBody, mapping, actualTarget⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 targetLookup'
      rw [foundTarget] at actualTarget; cases actualTarget
      intro init condition left right fused empty
      have originalEmpty : targetBlock.body = [] := empty
      have actualEmpty : targetBody = [] := by
        simpa only [originalEmpty, List.mapM_nil, pure, Except.pure, Except.ok.injEq] using mapping.symm
      obtain ⟨x, op, alts, default, nonempty, _⟩ := Rt.Proof.fusable_some fused
      simp [actualEmpty] at nonempty

private theorem deepArr_consumed_entry_words {config : Rt.Config} {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func} {sites : DropDeep.ProgramSites}
    {uniqSets : ArrayUniq.ProgramUniqSets} {ll : ListLayout}
    (consuming : ArrayNative.consumeAll P (Raw.trivialArrLayout F) uniqSets false = .ok pairs)
    (lowered : Rt.Lower.functions (arrTablesOf P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (main : Nat) {f : Nat} (range : f < P.base.size)
    {fd : Cfg.Fun} {block : Cfg.Block} (lookup : P.base.fun? f = some fd)
    (blockLookup : fd.blocks[0]? = some block)
    {values : List Own.RVal} {words : List Lir.Word} {addresses : AddressMap} {bound : Nat}
    (represented : Sem.Forall2 (fun v w => valueWord addresses v = some w) values words)
    (arity : block.params.length = values.length)
    (real : ∀ x ∈ block.params.map Prod.fst, x < bound)
    (mem : X86.Memory) (context : Lir.Word) (callers : List Lir.Frame) :
    let sourceEnv := Own.bindAll .leaf (block.params.map Prod.fst) values
    let lpS := arrSourceStage P (rawDeepArrSource config P pairs) main ll
    let lpD := deepArrStage P sites (rawDeepArrSource config P pairs) main ll
    ∃ consumedFd callee targetEnv offset,
      (consumed P pairs).fun? f = some consumedFd ∧
      Lir.enter lpD f words = some callee ∧
      Sem.Star (Lir.semStep lpD) {mem, ctx := context, stack := callee :: callers} 0
        (Lir.atState mem context f offset 0 targetEnv callers) ∧
      DeepArrConsumedCursor F P pairs lpS {fn := f, blk := 0, rest := block.body, env := sourceEnv}
        {fn := f, label := offset, pos := 0, env := targetEnv} uniqSets ∧
      FusedWords addresses (Omit (arrTablesOf P pairs) f consumedFd) bound sourceEnv targetEnv := by
  dsimp only
  obtain ⟨original, consumedFd, starts, originalLookup, receipt, consumedLookup, targetLookup, hlow⟩ :=
    deepArr_source_raw_layout (ll := ll) consuming lowered main range
  have sameOriginal : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst original
  obtain ⟨body', bodyEq, consumedBlock⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  have wordArity : words.length = block.params.length := represented.length.symm.trans arity.symm
  have hfnM : (arrMaskedStage P (rawDeepArrSource config P pairs) main ll).funcs[f]? =
      some (rawDeepArrSource config P pairs f) := by
    rw [arrMaskedStage_get_lt P _ main ll range]; exact targetLookup
  obtain ⟨callee, prior, targetEnv, offset, enteredM, binding, traceM, cursorM⟩ :=
    Cursor.enter consumedLookup hfnM hlow consumedBlock
      (Own.bindAll .leaf (block.params.map Prod.fst) values) words wordArity mem context callers
  have hunm : isMaskedArr (layoutOf P) f = false := isMaskedArr_of_lt_source (layoutOf P) range
  have enteredD := arrMasked_enter_to_deepArr (sites := sites) hunm enteredM
  have htop : TopUnmaskedArr (layoutOf P) (Lir.atState mem context f offset 0 targetEnv callers) := by
    simpa [TopUnmaskedArr, Lir.atState] using hunm
  have traceD := (arrMasked_star_to_deepArr (sites := sites) traceM htop).2
  have cursorM' : DeepArrConsumedCursor F P pairs
      (arrMaskedStage P (rawDeepArrSource config P pairs) main ll)
      {fn := f, blk := 0, rest := block.body, env := Own.bindAll .leaf (block.params.map Prod.fst) values}
      {fn := f, label := offset, pos := 0, env := targetEnv} uniqSets :=
    ⟨body', bodyEq, cursorM⟩
  have cursorS := cursorM'.ofMasked range
  have hslots : SlotsRel addresses ((block.params.map Prod.fst).map ((arrTablesOf P pairs).rawVar f))
      values words :=
    arr_slotsRel_of_forall2 (fun _ hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; rfl) represented
  refine ⟨consumedFd, callee, targetEnv, offset, consumedLookup, enteredD, traceD, cursorS, ?_⟩
  exact (slots_boundParams FusedWords.empty (RawWords.of_noRaw (fun _ => rfl)) hslots
    (by simpa using arity) real binding).1

private theorem deepArr_frame_resume {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {uniqSets : ArrayUniq.ProgramUniqSets}
    {oldSize newSize bound : Nat} {oldAddresses newAddresses : AddressMap}
    (history : HeapHistory oldSize oldAddresses newSize newAddresses)
    {function : Cfg.Fun} {source : Cfg.Frame} {caller returning : Lir.Frame}
    (before : DeepArrFrameState F P pairs lp oldAddresses oldSize bound function source caller uniqSets)
    {x : Nat} (destination : caller.dsts = [x]) (real : x < bound)
    {value : Own.RVal} {word : Lir.Word} (represented : valueWord newAddresses value = some word)
    (bounded : Own.Plain.Bounded newSize value)
    (compatible : ArrValueCtorOk (arrTablesOf P pairs) value)
    (returned : Rt.Proof.RetAt lp returning word)
    (memory : X86.Memory) (context : Lir.Word) (callers : List Lir.Frame) :
    let resumed := {caller with env := caller.env.insert x word, dsts := []}
    Lir.step lp {mem := memory, ctx := context, stack := returning :: caller :: callers} =
      .next {mem := memory, ctx := context, stack := resumed :: callers} false ∧
    DeepArrFrameState F P pairs lp newAddresses newSize bound function
      {source with env := source.env.insert x value} resumed uniqSets := by
  dsimp only
  obtain ⟨hdst, fnObj, blk, la, hfn, hblk, hpos, hterm, heval⟩ := returned
  have hstep : Lir.step lp {mem := memory, ctx := context, stack := returning :: caller :: callers} =
      .next {mem := memory, ctx := context, stack := {caller with env := caller.env.insert x word, dsts := []} :: callers} false :=
    Lir.step_ret_caller (p := lp) (mem := memory) (ctx := context)
      (fr := returning) (caller := caller) (rest' := callers) hfn hblk hpos hterm
      (vals := [word]) (by simp [Lir.evalArgs, heval]) (ρ := caller.env.insert x word)
      (by simp [destination, Lir.bindParams])
  have hwordsKeep := history.words before.words before.bounded
  have hbnd' : Own.Plain.EnvBounded newSize (source.env.insert x value) := by
    intro z v hz
    by_cases hzx : z = x
    · subst hzx; rw [Src.NatMap.get?_insert_self] at hz; cases hz; exact bounded
    · rw [Src.NatMap.get?_insert_ne _ _ hzx] at hz
      exact (before.bounded z v hz).mono history.growth
  refine ⟨hstep, ⟨before.lookup,
    before.cursor.withEnvs (source.env.insert x value) (caller.env.insert x word) [],
    hwordsKeep.bind real represented, hbnd', before.compatible.bind x compatible⟩⟩

end Helpers

/-! ## Section 2: Control-Flow, Entry & Call Physical Simulation Steps -/

section Control
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {duns : Own.Plain.DunSigs}
  {jUniqsMap : Src.NatMap Own.Plain.JUniq} {jDunsMap : Src.NatMap Own.Plain.JDun}
  {sites : DropDeep.ProgramSites} {uniqSets : ArrayUniq.ProgramUniqSets} {ll : ListLayout}

/-- **`case x alts dflt`** under `DeepArrActivation`. -/
theorem deepArr_case_result
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll)
    {x : Fir.Var} {alts : List Own.Plain.Alt} {dflt : Option Own.Plain.Code}
    (next : ∀ body : Own.Plain.Code,
      (Own.Plain.eraseCode body).size < (Own.Plain.eraseCode (.case x alts dflt)).size →
      DeepArrPhysicalCode F P config pairs main clock sourceJoins body borrows bodies uniqs duns
        sites uniqSets ll) :
    DeepArrPhysicalCode F P config pairs main clock sourceJoins (.case x alts dflt)
      borrows bodies uniqs duns sites uniqSets ll := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins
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
        obtain ⟨body, Γb, chosen, erased, typed, hsitesBody, hsetBody, hΓb⟩ :=
          deepArr_ownCase_erase x key alts dflt typedAlts typedOpt before.sitesOk.1 before.sitesOk.2
            before.setUniqOk.1 before.setUniqOk.2 fbody selected
        have havail := Own.Plain.Ctx.need_avail hneed
        obtain ⟨value, actualLogical, ownedLookup, logicalLookup, den⟩ := before.owned.flat.den x havail
        have equal : actualLogical = logical := Option.some.inj (logicalLookup.symm.trans lookup)
        subst actualLogical
        obtain ⟨ownFields, ownCtor, _⟩ :=
          (Own.Plain.Values.asCtor_den F.known den).1 key fields constructor
        have known : (arrTablesOf P pairs).known = F.known := by
          rw [arrTablesOf_known]
          exact congrArg Own.Tables.known (generate_tables (checkScopedProgramDeep_generate admission.gate))
        have ctor : value.asCtor (arrTablesOf P pairs).known H = some (key, ownFields) := by
          rw [known]; exact ownCtor
        obtain ⟨fd, _, _, _, _, _, _, fdLookup, range, _⟩ := before.layout
        have programSize : P.base.size = F.size :=
          generate_size (checkScopedProgramDeep_generate admission.gate)
        have nativeRange : source.fn < P.base.size := by simpa only [programSize] using range
        have real := deepArr_checked_sup_of_lookup admission.gate admission.consuming range
          sourceLookup before.frame.lookup
        have frameMask := before.frame.toMasked admission.consuming
        rcases deepArr_case_entry_slot admission.consuming admission.switches admission.noArrCtor
            admission.noArrNatZero admission.noArrNatSucc before.layout chosen frameMask nativeRange
            real before.fused ownedLookup ctor heap.arr.ready heap.arr.compatible before.running
            callers with success | failure
        · obtain ⟨after, final, cost, layout, frameMaskAfter, traceMask, running, sameFn, fused⟩ := success
          have frame := frameMaskAfter.ofMasked admission.consuming
          have hffn : final.fn = after.fn := frame.cursor.fn_eq
          have htop : TopUnmaskedArr (layoutOf P)
              { mem := memory, ctx := context, stack := final :: callers } := by
            show isMaskedArr (layoutOf P) final.fn = false
            rw [hffn, sameFn]
            exact isMaskedArr_of_lt_source (layoutOf P) nativeRange
          have trace := (arrMasked_star_to_deepArr (sites := sites) traceMask htop).2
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
          have activation : DeepArrActivation F P pairs
              (arrSourceStage P (rawDeepArrSource config P pairs) main ll) H addresses
              external live Γb Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins body
              (funcFirst bodies after.fn sourceFunction) function after final
              borrows uniqs duns retUniq retDun iso rslots slotVals jUniqs jDuns
              (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD after.fn {})
              uniqSets :=
            ⟨ownedB, typed, layout, by simpa only [sameFn] using frame,
              by rw [erased]; exact firCase_scope parts.2.1 parts.2.2 selected, running, fused,
              by simpa only [sameFn] using hsitesBody,
              by simpa only [sameFn] using hsetBody,
              by simpa only [sameFn, hpbrwB] using before.sitesStack,
              fun hno => by
                rw [erased]
                obtain ⟨hal, hd⟩ := code_hasToList_case (before.noToList hno)
                exact firCase_hasToList_arr hal hd selected,
              before.joinsNoToList⟩
          have smaller : (Own.Plain.eraseCode body).size <
              (Own.Plain.eraseCode (.case x alts dflt)).size := by
            have size := firCase_size selected
            rw [erased]; simp only [Own.Plain.eraseCode, Fir.Code.size]; omega
          rw [← erased]
          exact DeepArrResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
            (Own.Plain.IsoPreserved.refl H iso) (HeapHistory.refl _ _) (by omega)
            (next body smaller H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns
              live Γb Δ sourceEnv ownedEnv roots lex ownedJoins sourceFunction function after final
              memory context base bump limit regionBytes slots lists callers
              (by simpa only [sameFn] using sourceLookup) activation heap)
        · exact DeepArrResultAt.of_fails (arrMasked_fails_to_deepArr failure)

/-- **`jmp j args`** under `DeepArrActivation`. -/
theorem deepArr_jump_result
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll)
    (smaller : ∀ k, k < clock → DeepArrPhysicalAtClock F P config pairs main k borrows bodies uniqs
      duns sites uniqSets ll)
    {j : Fir.JoinId} {args : List Fir.Arg}
    (next : ∀ entry rest, Fir.lookupJ j sourceJoins = some (entry, rest) → entry.charged = false →
      ∀ body : Own.Plain.Code, Own.Plain.eraseCode body = entry.body →
        DeepArrPhysicalCode F P config pairs main clock (entry.after rest) body borrows bodies uniqs
          duns sites uniqSets ll) :
    DeepArrPhysicalCode F P config pairs main clock sourceJoins (.jmp j args)
      borrows bodies uniqs duns sites uniqSets ll := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins (.jmp j args))
    F.ctors retUniq retDun iso (!Own.Plain.mapHasEnsureUnique bodies)
  rw [Fir.eval_jmp]
  obtain ⟨captured, Γ₁, Γ₂, hΔ, h1, h2, h3⟩ := Own.Plain.checkDeepCode_jmp before.typed
  cases found : Fir.lookupJ j sourceJoins with
  | none => simp only [Sem.Result.ofOption, Sem.Result.bind]; trivial
  | some pair =>
    obtain ⟨entry, rest⟩ := pair
    simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
    obtain ⟨vs, ws, eo, resto, ownArgs, sourceArgs, lengths, ownedLookup, params, charged, body⟩ :=
      deepArr_jump_body before.owned before.sitesStack hΔ h1 h2 h3 found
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
    · obtain ⟨Δb, Γb, lexd, lexb, owned', state, typed, erased, scope, hsitesBody, hsetBody,
        sitesStackB⟩ := body length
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
      have frameMask := before.frame.toMasked admission.consuming
      rcases deepArr_jump_entry_slot admission.consuming before.layout ownedLookup ownArgs arity
          frameMask nativeRange realParams before.running memory context callers with
          entered | failure
      · obtain ⟨after, final, cost, afterLayout, afterFrameMask, traceMask, costBound, running, sameFn,
          fused⟩ := entered
        have afterFrame := afterFrameMask.ofMasked admission.consuming
        have hffn : final.fn = after.fn := afterFrame.cursor.fn_eq
        have htop : TopUnmaskedArr (layoutOf P)
            { mem := memory, ctx := context, stack := final :: callers } := by
          show isMaskedArr (layoutOf P) final.fn = false
          rw [hffn, sameFn]
          exact isMaskedArr_of_lt_source (layoutOf P) nativeRange
        have trace := (arrMasked_star_to_deepArr (sites := sites) traceMask htop).2
        obtain ⟨hEntryMem, hRestMem⟩ := lookupJ_mem_arr found
        have hnoEntry : F.hasToList = false → (Own.Plain.eraseCode eo.body).hasToList = false := fun hno => by
          rw [erased]; exact before.joinsNoToList hno entry hEntryMem
        have hnoAfter : F.hasToList = false → ∀ e ∈ entry.after rest, e.body.hasToList = false := by
          intro hno e he
          unfold Fir.JEntry.after at he
          cases hrec : entry.isRec with
          | false =>
            simp only [hrec, Bool.false_eq_true, ↓reduceIte] at he
            exact before.joinsNoToList hno e (hRestMem e he)
          | true =>
            simp only [hrec, ↓reduceIte, List.mem_cons] at he
            rcases he with rfl | he'
            · exact before.joinsNoToList hno entry hEntryMem
            · exact before.joinsNoToList hno e (hRestMem e he')
        have activation : DeepArrActivation F P pairs
            (arrSourceStage P (rawDeepArrSource config P pairs) main ll) H addresses
            external (lexd ++ entry.params) Γb Δb (Fir.bindAll entry.env entry.params ws)
            (Own.bindAll eo.env eo.params vs) owned' lexb (entry.after rest) (eo.after resto)
            eo.body (funcFirst bodies after.fn sourceFunction) function after final
            borrows uniqs duns retUniq retDun iso .leaf [] jUniqs jDuns
            (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD after.fn {})
            uniqSets :=
          ⟨state, typed, afterLayout, by simpa only [sameFn] using afterFrame,
            by rw [erased]; exact scope, running, fused,
            by simpa only [sameFn] using hsitesBody,
            by simpa only [sameFn] using hsetBody,
            by simpa only [sameFn] using sitesStackB,
            hnoEntry, hnoAfter⟩
        have heap' : DeepArrHeapState P pairs H addresses memory external (owned' ++ [])
            context base bump limit regionBytes slots lists :=
          ⟨⟨by simpa only [List.append_nil] using (by rw [← holdRoots_sameRefs refs]; simpa using heap.arr.ready),
            heap.arr.ordered, heap.arr.compatible, heap.arr.extent⟩, heap.boxed⟩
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
          exact DeepArrResultAt.prefix trace hreach hiso history (by omega)
            (next entry rest found isCharged eo.body erased H addresses external retUniq retDun iso
              .leaf [] jUniqs jDuns (lexd ++ entry.params) Γb Δb _ _ owned' lexb _ sourceFunction
              function after final memory context base bump limit regionBytes slots lists callers
              lookupAfter activation heap')
        | true =>
          simp only [↓reduceIte]
          apply DeepArrResultAt.charge trace
            (by simpa only [charged, isCharged, Bool.toNat_true] using costBound)
            hreach hiso history
          intro k clockEq
          exact smaller k (by omega) (entry.after rest) eo.body H addresses external retUniq retDun
            iso .leaf [] jUniqs jDuns (lexd ++ entry.params) Γb Δb _ _ owned' lexb _ sourceFunction
            function after final memory context base bump limit regionBytes slots lists callers
            lookupAfter activation heap'
      · exact DeepArrResultAt.of_fails (arrMasked_fails_to_deepArr failure)
    · simp only [Fir.jumpTo, length, ↓reduceIte]; trivial

/-- Function entry activation for `DeepArrActivation`. -/
theorem deepArr_entry_activation
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    (hsites : DeepSitesProgramOk F bodies borrows uniqs duns jUniqsMap jDunsMap sites)
    (hsetUniqs : DeepSetUniqProgramOk F bodies borrows uniqs duns jUniqsMap jDunsMap uniqSets.sets)
    (consuming : ArrayNative.consumeAll P (Raw.trivialArrLayout F) uniqSets false = .ok pairs)
    (lowered : Rt.Lower.functions (arrTablesOf P pairs) (consumed P pairs) (rootsOf config P)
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
    (represented : Sem.Forall2 (fun v w => valueWord addresses v = some w) values words)
    (compatible : ∀ value ∈ values, ArrValueCtorOk (arrTablesOf P pairs) value)
    (arity : values.length = source.params.length)
    (mem : X86.Memory) (context : Lir.Word) (callers : List Lir.Frame) :
    let lpS := arrSourceStage P (rawDeepArrSource config P pairs) main ll
    let lpD := deepArrStage P sites (rawDeepArrSource config P pairs) main ll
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
      DeepArrActivation F P pairs lpS H addresses external params (DeepCtx.entryWith params bs us ds) .leaf
        (Fir.bindAll .leaf params logical) (Own.bindAll .leaf params values)
        (Own.Plain.selectOwnedVals bs values) [] [] []
        body (funcFirst bodies f source) consumedFd
        {fn := f, blk := 0, rest := block.body, env := Own.bindAll .leaf params values}
        {fn := f, label := offset, pos := 0, env := targetEnv}
        borrows uniqs duns retU retD iso .leaf []
        (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf)
        (!Own.Plain.mapHasEnsureUnique bodies) source.vars (sites.getD f {}) uniqSets := by
  dsimp only
  obtain ⟨body, range, bodyLookup, erased, typed, fresh, scope⟩ :=
    checked_deep_owned_body checked sourceLookup
  have generation := checkScopedProgramDeep_generate checked
  have rangeP : f < P.base.size := by rw [generate_size generation]; exact range
  obtain ⟨fd, block, lookup, blockLookup, params, length, _, bounds⟩ :=
    checked_entry_block_deep checked range sourceLookup bodyLookup
  have real := functionBounds_params bounds blockLookup
  obtain ⟨consumedFd, callee, targetEnv, offset, consumedLookup, entered, trace, cursor, registers⟩ :=
    deepArr_consumed_entry_words (sites := sites) (ll := ll) consuming lowered main rangeP lookup
      blockLookup represented (length.trans arity.symm) real mem context callers
  rw [params] at cursor registers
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
    typed, atEntry, ⟨consumedLookup, cursor, registers,
      (Own.Plain.envBounded_empty H.size).bindAll _ (Own.Plain.dens_bounded den),
      (ArrFusedCtorOk.empty (arrTablesOf P pairs) _).bindAll _ _ compatible⟩,
    scope, rfl, ?_, hsites range sourceLookup bodyLookup,
    hsetUniqs range sourceLookup bodyLookup, .nil _ _ _ _,
    (fun hno => by rw [erased]; exact program_hasToList_fun hno range sourceLookup),
    (fun _ _ h => nomatch h)⟩
  intro actualBlock actualBlockLookup
  obtain ⟨original, actual, originalLookup, receipt, actualLookup⟩ := arrConsumeAll_entry consuming rangeP
  have sameOriginal : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst original
  have sameActual : actual = consumedFd := Option.some.inj (actualLookup.symm.trans consumedLookup)
  subst actual
  obtain ⟨body', bodyRun, entryBlock⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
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

/-- Self-tail entry activation for `DeepArrActivation`. -/
theorem deepArr_self_entry_activation
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    (hsites : DeepSitesProgramOk F bodies borrows uniqs duns jUniqsMap jDunsMap sites)
    (hsetUniqs : DeepSetUniqProgramOk F bodies borrows uniqs duns jUniqsMap jDunsMap uniqSets.sets)
    (consuming : ArrayNative.consumeAll P (Raw.trivialArrLayout F) uniqSets false = .ok pairs)
    {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat} {iso : Nat → Prop}
    {source : Cfg.Frame} {target : Lir.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {rslots : Src.NatMap Own.RVal}
    {args : List Fir.Arg} {sourceFunction : Fir.Fun} {function : Cfg.Fun}
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (sourceState : AtSlot sourceFunction.vars F P source ρ saved (.tcall source.fn args) rslots)
    (frame : DeepArrFrameState F P pairs (arrSourceStage P (rawDeepArrSource config P pairs) main ll)
      addresses H.size (funcFirst bodies source.fn sourceFunction) function source target uniqSets)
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
    let lpS := arrSourceStage P (rawDeepArrSource config P pairs) main ll
    let lpD := deepArrStage P sites (rawDeepArrSource config P pairs) main ll
    let bs := borrows.getD source.fn []
    let us := (uniqs.getD source.fn ([], false)).1
    let retU := (uniqs.getD source.fn ([], false)).2
    let ds := (duns.getD source.fn ([], false)).1
    let retD := (duns.getD source.fn ([], false)).2
    (∃ after final cost body,
      Own.Plain.eraseCode body = sourceFunction.body ∧
      DeepArrActivation F P pairs lpS H addresses external (sourceFunction.params.map Prod.fst)
        (DeepCtx.entryWith (sourceFunction.params.map Prod.fst) bs us ds) .leaf
        (Fir.bindAll .leaf (sourceFunction.params.map Prod.fst) logical)
        (Own.bindAll .leaf (sourceFunction.params.map Prod.fst) fields)
        (Own.Plain.selectOwnedVals bs fields) [] [] []
        body (funcFirst bodies source.fn sourceFunction) function after final
        borrows uniqs duns retU retD iso .leaf []
        (jUniqsMap.getD source.fn .leaf) (jDunsMap.getD source.fn .leaf)
        (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars (sites.getD source.fn {})
        uniqSets ∧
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
  obtain ⟨original, actual, originalLookup, receipt, actualLookup⟩ := arrConsumeAll_entry consuming nativeRange
  have sameOriginal : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst original
  have sameActual : actual = function := Option.some.inj (actualLookup.symm.trans frame.lookup)
  subst actual
  obtain ⟨blockBody, _, actualBlock⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  have frameMask := frame.toMasked consuming
  obtain ⟨restC, hrestC, curPos⟩ := frameMask.cursor
  rw [finished] at hrestC
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrestC
  subst restC
  obtain ⟨native, starts, off, chunks, lowLabel, pe, le, nativeLookup, lowering, start, held,
      nativeLower, edgeOk, back, resolved, reached⟩ :=
    curPos.jump_reaches frameMask.lookup actualBlock rfl
      (show ({block with body := blockBody}).term = .jump edge from rfl) mem context callers
  have length : entryBlock.params.length = fields.length := entryLength.trans arity.symm
  rcases deepArr_take_edge receipt frameMask.lookup blockLookup nativeLookup lowering start held nativeLower
      member entryBlockLookup edgeOk resolved sub (Cfg.Proof.sub_leaf source.env) frameMask.words
      arguments length (functionBounds_params bounds entryBlockLookup) reached with failure | success
  · right
    have same : Lir.atState mem context target.fn target.label target.pos target.env callers =
        {mem, ctx := context, stack := target :: callers} := by
      cases target; simp_all [Lir.atState]
    rw [same] at failure
    exact arrMasked_fails_to_deepArr failure
  · obtain ⟨offset, charges, label, argumentWords, targetEnv, targetStart, labelLower, represented,
      binding, traceMask, actualBack, costBound, charged, enteredMask, savedSub, registers⟩ := success
    have frameArgs := Cfg.Proof.evalArgs_sub sub arguments
    have compatible := frame.compatible.args (Rt.Proof.edge_live actualBlock member) frameArgs
    have entryAt := checked_entry_at_deep_slot checked range sourceLookup bodyLookup
      lookup entryBlockLookup fields
    have entryAt' := entryAt.extend (Cfg.Proof.Sub.bindAll (Cfg.Proof.sub_leaf source.env)
      (sourceFunction.params.map Prod.fst) fields)
    rw [entryParams] at enteredMask registers savedSub
    let after : Cfg.Frame := {
      fn := source.fn, blk := 0, rest := entryBlock.body
      env := Own.bindAll source.env (sourceFunction.params.map Prod.fst) fields }
    let final : Lir.Frame := {fn := source.fn, label := offset, pos := 0, env := targetEnv}
    have afterFrameMask : DeepArrFrameState F P pairs
        (arrMaskedStage P (rawDeepArrSource config P pairs) main ll)
        addresses H.size (funcFirst bodies source.fn sourceFunction) function after final uniqSets :=
      ⟨frameMask.lookup, enteredMask, registers,
        frame.bounded.bindAll _ (Own.Plain.dens_bounded den),
        frame.compatible.bindAll _ _ compatible⟩
    have afterFrame := afterFrameMask.ofMasked consuming
    have same : Lir.atState mem context target.fn target.label target.pos target.env callers =
        {mem, ctx := context, stack := target :: callers} := by
      cases target; simp_all [Lir.atState]
    rw [same] at traceMask
    have htop : TopUnmaskedArr (layoutOf P)
        { mem := mem, ctx := context, stack := final :: callers } := by
      show isMaskedArr (layoutOf P) final.fn = false
      exact isMaskedArr_of_lt_source (layoutOf P) nativeRange
    have trace := (arrMasked_star_to_deepArr (sites := sites) traceMask htop).2
    refine .inl ⟨after, final, charges + (decide (offset ≤ label)).toNat, body, erased, ?_, rfl,
      trace, costBound⟩
    refine ⟨Own.Plain.deepOwnedState_entry_exact (Own.Plain.signatures F) H external _
        (borrows.getD source.fn []) (uniqs.getD source.fn ([], false)).1 (duns.getD source.fn ([], false)).1
        fields logical den (by simpa using arity) fresh balance hbrw borrows uniqs duns
        (uniqs.getD source.fn ([], false)).2 (duns.getD source.fn ([], false)).2 F.ctors F.known iso
        (!Own.Plain.mapHasEnsureUnique bodies) huniq hdun hisoC hisoArgs
        (jUniqsMap.getD source.fn .leaf) (jDunsMap.getD source.fn .leaf),
      typed, entryAt', afterFrame, sourceScope, rfl, ?_,
      hsites range sourceLookup bodyLookup, hsetUniqs range sourceLookup bodyLookup, .nil _ _ _ _,
      (fun hno => by rw [erased]; exact program_hasToList_fun hno range sourceLookup),
      (fun _ _ h => nomatch h)⟩
    intro consumedTarget foundTarget
    obtain ⟨entryBody, mapping, actualTarget⟩ :=
      (arrConsume_function_parts receipt).2.2.2.2.2 entryBlockLookup
    rw [foundTarget] at actualTarget; cases actualTarget
    intro init condition left right fused empty
    have originalEmpty : entryBlock.body = [] := empty
    have actualEmpty : entryBody = [] := by
      simpa only [originalEmpty, List.mapM_nil, pure, Except.pure, Except.ok.injEq] using mapping.symm
    obtain ⟨x, op, alts, default, nonempty, _⟩ := Rt.Proof.fusable_some fused
    simp [actualEmpty] at nonempty

/-- **`tcall f args`** under `DeepArrActivation`. -/
theorem deepArr_tail_result
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll)
    (smaller : ∀ k, k < clock → DeepArrPhysicalAtClock F P config pairs main k borrows bodies uniqs
      duns sites uniqSets ll)
    {f : Fir.FunId} {args : List Fir.Arg} :
    DeepArrPhysicalCode F P config pairs main clock sourceJoins (.tcall f args)
      borrows bodies uniqs duns sites uniqSets ll := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins (.tcall f args))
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
    obtain ⟨a, hma, ha⟩ := arr_evalArgs_mem_arg ownArgs (.loc l) hv
    cases a with
    | lit _ | erased => simp [Own.evalArg] at ha
    | var y => exact before.owned.isoNoVar l hl y (havArgs y hma) ha
  have hdunCall : ∀ v, v ∈ Own.Plain.selectUniqueVals bs (Own.Plain.zipAnd us ds) fields →
      Own.Plain.DeepUniqVal F.ctors H external (Own.Plain.selectOwnedVals bs fields) v
        (!Own.Plain.mapHasEnsureUnique bodies) := by
    intro v hv
    have hdv0 := Own.Plain.takeOwnedUniqDunArgs_deepUniq before.owned.dunOk ownArgs taken v
      (arr_selectUniqueVals_zipAnd bs us ds fields v hv).2
    exact ⟨hdv0.1.sameRefs (fun l => by simpa using refs l), hdv0.2⟩
  have refs' : Own.Plain.SameRefs roots (Own.Plain.selectOwnedVals bs fields) := by simpa using refs
  have balance : Balance H external (Own.Plain.selectOwnedVals bs fields) :=
    refs'.balance (by simpa using before.owned.flat.counts)
  have calleeHeap : DeepArrHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals bs fields ++ []) context base bump limit regionBytes slots lists :=
    ⟨⟨by simpa only [List.append_nil] using (by rw [← holdRoots_sameRefs refs']; simpa using heap.arr.ready),
      heap.arr.ordered, heap.arr.compatible, heap.arr.extent⟩, heap.boxed⟩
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
    rcases deepArr_self_entry_activation admission.gate admission.sitesOk admission.setUniqsOk
        admission.consuming sourceLookup entryLayout before.frame ownArgs den balance hbrw huniq
        hdunCall before.owned.isoClosed hisoArgs fieldsArity before.running memory context callers with
        entered | failure
    · obtain ⟨after, final, cost, body, erased, activation, sameFn, trace, charged⟩ := entered
      apply DeepArrResultAt.charge trace charged hreach hiso history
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
      exact DeepArrResultAt.weaken (fun hr => ⟨hretU hr, rfl, rfl⟩) (fun hr => ⟨hretD hr, rfl, rfl⟩)
        (fun _ h => h) rfl execution
    · exact DeepArrResultAt.of_fails failure
  · have terminal : sourceBlock.term = .tcall f args := by
      simp [sourceBlock, Cfg.Proof.tcallTerm, self]
    obtain ⟨original, actual, originalLookup, receipt, consumedLookup⟩ :=
      arrConsumeAll_entry admission.consuming nativeRange
    have sameOriginal : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
    subst original
    have sameActual : actual = function :=
      Option.some.inj (consumedLookup.symm.trans before.frame.lookup)
    subst actual
    obtain ⟨consumedBody, _, consumedBlock⟩ :=
      (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
    have argsLive : ∀ arg ∈ args, Rt.Proof.LiveArg (Rt.Proof.Fused (arrTablesOf P pairs) function) arg :=
      fused_term_live consumedBlock (fun x member => by
        simp only [Rt.Proof.otherUses, List.mem_append]
        exact .inr (by simpa [sourceBlock, Cfg.Proof.tcallTerm, self, Cfg.Check.termVars]
          using Rt.Proof.argVars_of_mem member))
    have compatible := before.frame.compatible.args argsLive frameArgs
    have htfn : target.fn = source.fn := before.frame.cursor.fn_eq
    have frameMask := before.frame.toMasked admission.consuming
    obtain ⟨rest, consumeRest, position⟩ := frameMask.cursor
    rw [finished] at consumeRest
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
    subst rest
    have fits : Raw.argsFit ((arrTablesOf P pairs).rawVar source.fn)
        ((arrTablesOf P pairs).rawParams f 0) args = true := arr_argsFit_false args
    rcases position.tail_receipt frameMask.lookup consumedBlock rfl terminal frameMask.words
        (RawWords.of_noRaw (fun _ => rfl)) fits frameArgs before.running memory context callers with
        success | failure
    · obtain ⟨argumentWords, nativeFunction, output, operands, representedSlots, functionLookupM,
        outputLookup, pos, term, evaluated⟩ := success
      have represented : Sem.Forall2 (fun v w => valueWord addresses v = some w) fields argumentWords :=
        arr_forall2_of_slotsRel (fun _ hr => by cases hr) representedSlots
      have htfnLt : target.fn < P.base.size := htfn ▸ nativeRange
      rw [arrMaskedStage_get_lt P (rawDeepArrSource config P pairs) main ll htfnLt] at functionLookupM
      have hfnSrc : nativeFunction = rawDeepArrSource config P pairs target.fn := by
        rw [arrSourceStage_get] at functionLookupM
        simp only [htfnLt, ↓reduceIte, Option.some.injEq] at functionLookupM
        exact functionLookupM.symm
      have functionLookupD :
          (deepArrStage P sites (rawDeepArrSource config P pairs) main ll).funcs[target.fn]? =
          some (StaticFree.rewriteArrFunc (layoutOf P) (sites.getD target.fn {}) nativeFunction) := by
        rw [deepArrStage_get_lt P sites _ main ll htfnLt, hfnSrc]
      have outputLookupD :
          (StaticFree.rewriteArrFunc (layoutOf P) (sites.getD target.fn {}) nativeFunction).blocks[target.label]? =
          some (StaticFree.rewriteArrBlock (layoutOf P) (sites.getD target.fn {}) output) := by
        simp [StaticFree.rewriteArrFunc, List.getElem?_toArray, List.getElem?_map, Array.getElem?_toList,
          outputLookup]
      have posD : target.pos = (StaticFree.rewriteArrBlock (layoutOf P) (sites.getD target.fn {}) output).body.size := by
        simpa [StaticFree.rewriteArrBlock] using pos
      have termD : (StaticFree.rewriteArrBlock (layoutOf P) (sites.getD target.fn {}) output).term =
          .tail f operands := term
      obtain ⟨originalFd, block, consumedFd, callee, targetEnv, offset, body, calleeCfgLookup,
        calleeBlockLookup, erased, entered, traceEntry, activation⟩ :=
        deepArr_entry_activation admission.gate admission.sitesOk admission.setUniqsOk
          admission.consuming admission.lowering main calleeLookup (iso := iso) den balance hbrw
          huniq hdunCall before.owned.isoClosed hisoArgs represented compatible
          fieldsArity memory context callers
      have called := Lir.step_tail (mem := memory) (ctx := context) (rest := callers)
        functionLookupD outputLookupD posD termD evaluated entered
      have trace := (Lir.star_of_step called).trans traceEntry
      simp only [Bool.toNat_true, Nat.add_zero] at trace
      apply DeepArrResultAt.charge trace (Nat.le_refl 1) hreach hiso history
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
      exact DeepArrResultAt.weaken (fun hr => ⟨hretU hr, rfl, rfl⟩) (fun hr => ⟨hretD hr, rfl, rfl⟩)
        (fun _ h => h) rfl execution
    · exact DeepArrResultAt.of_fails (arrMasked_fails_to_deepArr failure)

/-- **`x := f(args)`** under `DeepArrActivation`. -/
theorem deepArr_call_result
    (admission : DeepArrCodeAdmission F bodies P config pairs functions borrows uniqs duns
      jUniqsMap jDunsMap sites uniqSets ll)
    (smaller : ∀ k, k < clock → DeepArrPhysicalAtClock F P config pairs main k borrows bodies uniqs
      duns sites uniqSets ll)
    {x f : Nat} {args : List Fir.Arg} {k : Own.Plain.Code}
    (next : DeepArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs duns
      sites uniqSets ll) :
    DeepArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.call f args) k)
      borrows bodies uniqs duns sites uniqSets ll := by
  intro H addresses external retUniq retDun iso rslots slotVals jUniqs jDuns live Γ Δ sourceEnv
    ownedEnv roots lex ownedJoins sourceFunction function source target memory context base bump
    limit regionBytes slots lists callers sourceLookup before heap
  show DeepArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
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
  have hsetK := before.setUniqOk.2 Γ' hbind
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
    obtain ⟨hvU, hvD⟩ := arr_selectUniqueVals_zipAnd bs us ds fields v hv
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
      pre₂.localPriv_closed
  have hprivArgs : ∀ l, pre₂.localPriv l → ∀ v, v ∈ fields → v ≠ .loc l := by
    intro l hl v hv hEq; subst hEq
    rcases hl with hp | ⟨s, cls, u, hrs, hsl⟩ | ⟨z, huz, hiz, hvz⟩ | ⟨z, vz, _, hzd, hzi, hvz, hrz⟩
    · exact False.elim hp
    · rcases arr_evalArgs_mem_split bs args fields ownArgs (.loc l) hv with hownV | ⟨a, hma, ha⟩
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
          have hbrwY := arr_checkCallBorrowed_zip hchk y hma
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
    · rcases arr_evalArgs_mem_split bs args fields ownArgs (.loc l) hv with hownV | ⟨a, hma, ha⟩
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
          have hbrwY := arr_checkCallBorrowed_zip hchk y hma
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
    · have hzd₁ : (Γ₁.ctx.clearBorrowedUniq bs args).isDun z = true := hzd
      have hzi₁ : (Γ₁.ctx.clearBorrowedUniq bs args).isImm z = false := hzi
      rcases arr_evalArgs_mem_split bs args fields ownArgs (.loc l) hv with hownV | ⟨a, hma, ha⟩
      · exact before.owned.flat.callArg_avoid_dun (hwkClr.trans hw₁)
          (htok₁.same hownClr.1 hownClr.2) hroots₁
          (fun k => by have := hs₁ k; rw [refsIn_append] at this; exact this)
          hzd₁ hzi₁ hvz hrz hownV
      · cases a with
        | lit _ | erased => simp [Own.evalArg] at ha
        | var y =>
          have hiy := Own.Plain.Ctx.clearBorrowedUniq_dun_imm Γ₁.ctx bs args hzd₁ hzi₁ y hma
          obtain ⟨u', hu', himm⟩ := before.owned.flat.immOk y (by rw [← hw₁.isImm y]; exact hiy)
          have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
          exact himm l rfl
  have hisoC_args : ∀ l, isoC l → ∀ v, v ∈ fields → v ≠ .loc l := by
    intro l hl v hv hEq; subst hEq
    rcases hl with hloc | hpriv
    · rcases hloc with hp | ⟨s, cls, u, hrs, hsl⟩ | ⟨y, vy, hky, hyd, hni, hvy, hrl⟩
      · obtain ⟨a, hma, ha⟩ := arr_evalArgs_mem_arg ownArgs (.loc l) hv
        cases a with
        | lit _ | erased => simp [Own.evalArg] at ha
        | var z => exact before.owned.isoNoVar l hp z (havArgs z hma) ha
      · obtain ⟨a, hma, ha⟩ := arr_evalArgs_mem_arg ownArgs (.loc l) hv
        cases a with
        | lit _ | erased => simp [Own.evalArg] at ha
        | var z => exact before.owned.avail_avoid_slot hrs hsl z (havArgs z hma) ha
      · obtain ⟨i, a, hiA, ha⟩ := arr_evalArgs_mem_idx ownArgs (.loc l) hv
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
                obtain ⟨htokZ, hbdF⟩ := arr_takeOwnedUniqDunArgs_owned_idx ht hiA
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
              obtain ⟨htokZ, hbdF⟩ := arr_takeOwnedUniqDunArgs_owned_idx ht hiA
                (by dsimp only [bs] at hbsi; simp [hbsi]) hiz0
              have hy1 : Γ₁.isDun y = true := hclrSubD y hky
              have hneYZ : y ≠ z := fun he => by subst he; rw [hy1] at hbdF; cases hbdF
              exact before.owned.tok_avoid_dun hneYZ htokZ ha hyd hni hvy l hrl rfl
    · exact hprivArgs l hpriv (.loc l) hv rfl
  have lexical := before.lexical.1
  have frameArgs : Own.evalArgs source.env args = some fields := Cfg.Proof.evalArgs_sub lexical ownArgs
  obtain ⟨sourceTail, callHead, resume⟩ := before.layout.bind_continuation
  have head : source.rest = .bind x (.fir (.call f args)) :: sourceTail := callHead
  have destination := deepArr_checked_bind_real admission.gate sourceLookup before.layout
  have arity := source_call_arity signature calleeLookup sourceArgs
  have hsrcLt : source.fn < P.base.size := arrConsumeAll_lookup_lt admission.consuming before.frame.lookup
  have htfn : target.fn = source.fn := before.frame.cursor.fn_eq
  rw [Fir.eval_bindCall, sourceArgs]
  simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
  rw [Fir.evalCall_of F clock calleeLookup logical]
  unfold Fir.callFun
  simp only [arity, ↓reduceIte]
  have hcons := arrConsume_user_call (P := P) (l := layoutOf P) (L := Raw.trivialArrLayout F)
    (f := source.fn) (x := x) (g := f) (args := args) uniqSets false range
  have frameMask := before.frame.toMasked admission.consuming
  obtain ⟨actual, restC, hcons', hrem, posMask⟩ := frameMask.cursor.next head
  rw [hcons] at hcons'; cases hcons'
  rcases posMask.call rfl memory context callers with called | failure
  · obtain ⟨operands, nativeFunction, output, operandsLowered, functionLookupM,
      outputLookupM, positionM, stmtM, contMask⟩ := called
    rw [operandsAt_arrTables] at operandsLowered
    have htfnLt : target.fn < P.base.size := htfn ▸ hsrcLt
    rw [arrMaskedStage_get_lt P (rawDeepArrSource config P pairs) main ll htfnLt] at functionLookupM
    obtain ⟨functionLookupD, outputLookupD, positionD, stmtRaw⟩ :=
      deepArrStage_source_stmt (sites := sites) htfnLt functionLookupM outputLookupM positionM stmtM
    have statement : (StaticFree.rewriteArrBlock (layoutOf P) (sites.getD target.fn {}) output).body[target.pos]'positionD =
        .call [x] f operands := by
      have hfLt : f < (layoutOf P).sourceCount := range
      rw [rewriteArrStmt_user_call_eq (layoutOf P) _ hfLt] at stmtRaw
      exact stmtRaw
    have liveArgsFused := deepArr_consumed_call_live before.frame.cursor head hcons before.frame.lookup
    have liveArgsOmit : ∀ a ∈ args, Rt.Proof.LiveArg (Omit (arrTablesOf P pairs) source.fn function) a := by
      intro a ha y hy
      rintro (hf | hr)
      · exact liveArgsFused a ha y hy hf
      · simp [arrTablesOf_rawVar] at hr
    obtain ⟨argumentWords, evaluated, represented⟩ :=
      evalOperands_fusedWords frameMask.words operandsLowered liveArgsOmit frameArgs
    have compatible := before.frame.compatible.args liveArgsFused frameArgs
    have fieldsArity : fields.length = calleeSource.params.length :=
      (Own.evalArgs_length ownedEnv ownArgs).trans calleeArity.symm
    let saved : Lir.Frame := {target with pos := target.pos + 1, dsts := [x]}
    obtain ⟨fd, block, consumedFd, callee, targetEnv, offset, body, lookup, blockLookup, erased,
      entered, traceEntry, activation⟩ :=
      deepArr_entry_activation admission.gate admission.sitesOk admission.setUniqsOk
        admission.consuming admission.lowering main calleeLookup (iso := isoC) den balance hbrw
        huniq hdunCall hisoC_closed hisoC_args represented compatible fieldsArity
        memory context (saved :: callers)
    have calledStep := Lir.step_call (mem := memory) (ctx := context) (rest := callers)
      functionLookupD outputLookupD positionD statement evaluated entered
    have trace := (Lir.star_of_step calledStep).trans traceEntry
    simp only [Bool.toNat_true, Nat.add_zero] at trace
    have savedFrameMask : DeepArrFrameState F P pairs
        (arrMaskedStage P (rawDeepArrSource config P pairs) main ll)
        addresses H.size (funcFirst bodies source.fn sourceFunction) function
        {source with rest := sourceTail} saved uniqSets :=
      ⟨before.frame.lookup, ⟨restC, hrem, contMask.withEnvs source.env target.env [x]⟩,
        before.frame.words, before.frame.bounded, before.frame.compatible⟩
    have fused : ∀ value block, function.blocks[source.blk]? = some block →
        Rt.Proof.FusedDone (arrTablesOf P pairs) function block
          {source with rest := sourceTail, env := source.env.insert x value} :=
      fun value => deepArr_consumed_call_done before.frame.lookup before.frame.cursor head
        hcons (source.env.insert x value)
    have nested : holdRoots external (roots ++ slotVals) =
        holdRoots (holdRoots external (owned₁ ++ slotVals))
          (Own.Plain.selectOwnedVals bs fields ++ []) := by
      rw [holdRoots_sameRefs refsAll]
      funext location; simp only [holdRoots, refsIn_append, List.append_nil, bs]; omega
    have calleeHeap : DeepArrHeapState P pairs H addresses memory (holdRoots external (owned₁ ++ slotVals))
        (Own.Plain.selectOwnedVals bs fields ++ []) context base bump limit regionBytes slots lists :=
      ⟨⟨by rw [← nested]; exact heap.arr.ready, heap.arr.ordered, heap.arr.compatible,
        heap.arr.extent⟩, heap.boxed⟩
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
             (returned.isoPreserved l (Or.inr hl)).2⟩
          have pre₃ := pre₂.call (Own.Plain.release_borrowed pre₁.epochs) reachCallee hpriv'
          have hbalAfter : Balance returned.heap external ((returned.value :: owned₁) ++ slotVals) := by
            have hr' := Own.Plain.balance_resume returned.balance
            refine Own.Plain.SameRefs.balance ?_ hr'
            intro l; simp only [List.cons_append, refsIn_append, refsIn]; omega
          have hretNoPriv' : ∀ l, pre₂.localPriv l → returned.value ≠ .loc l :=
            fun l hl => returned.retNoIso l (Or.inr hl)
          have hsub1U := arr_takeOwnedUniqDunArgs_dunSubUniq before.owned.dunSubUniq ht
          have hsub2U : ∀ y, Γ₂.isDun y = true → Γ₂.ctx.isUniq y = true :=
            arr_clearBorrowedUniqDun_dunSubUniq Γ₁ bs args hsub1U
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
              have hflat0 := pre₃.bindUniqOwned fresh returned.den hbalAfter hvU
                (fun l hl => hretNoPriv' l (pre₂.localPrivK_of_privPreserved pre₃ hpriv' hl))
              have hctxMatch : Γres.ctx = (Γ₁.ctx.clearBorrowedUniq bs args).release.addUniqOwn x := by
                simp only [Γres, hru]; cases retD <;> simp [DeepCtx.addDunOwn, DeepCtx.addUniqOwn, hΓ₂ctx]
              refine buildState (by rw [hctxMatch]; exact hflat0) (fun _ hrd => ?_)
              have hdR := returned.dunRet hrd
              refine ⟨hvU, fun q hrq => ?_⟩
              obtain ⟨bq, hcq, hextH, hleaf⟩ := hdR.2 q hrq
              simp only [holdRoots] at hextH
              exact ⟨bq, hcq, by omega, hleaf⟩
            · have hruF : retU = false := Bool.eq_false_iff.mpr hru
              have hflat0 := pre₃.bindOwned fresh returned.den hbalAfter
                (fun l hl => hretNoPriv' l (pre₂.localPrivK_of_privPreserved pre₃ hpriv' hl))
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
              (arrMaskedStage P (rawDeepArrSource config P pairs) main ll)
              returned.frame returned.word := by
            obtain ⟨hdst, F', B', la, hF', hB', hpos, hterm, heval⟩ :=
              (deepArrStage_retAt_iff returned.fnLt).mp returned.terminator
            rw [← arrMaskedStage_get_lt P _ main ll returned.fnLt] at hF'
            exact ⟨hdst, F', B', la, hF', hB', hpos, hterm, heval⟩
          obtain ⟨returnStepMask, resumedFrameMask⟩ :=
            deepArr_frame_resume returned.history savedFrameMask rfl destination
              returned.represented returned.bounded returned.compatible retMask returned.memory
              context callers
          have resumedFrame := resumedFrameMask.ofMasked admission.consuming
          let finalSource : Cfg.Frame :=
            {source with rest := sourceTail, env := source.env.insert x returned.value}
          let finalTarget : Lir.Frame :=
            {saved with env := saved.env.insert x returned.word, dsts := []}
          have htopRet : TopUnmaskedArr (layoutOf P)
              { mem := returned.memory, ctx := context, stack := finalTarget :: callers } := by
            show isMaskedArr (layoutOf P) finalTarget.fn = false
            have : finalTarget.fn = source.fn := htfn
            rw [this]
            exact isMaskedArr_of_lt_source (layoutOf P) hsrcLt
          have returnTrace := (arrMasked_star_to_deepArr (sites := sites)
            (Lir.star_of_step returnStepMask) htopRet).2
          have rootEq : holdRoots (holdRoots external (owned₁ ++ slotVals)) [returned.value] =
              holdRoots external ((returned.value :: owned₁) ++ slotVals) := by
            funext location
            simp only [holdRoots, List.cons_append, refsIn_append, refsIn]; omega
          have resumedHeap : DeepArrHeapState P pairs returned.heap returned.addresses returned.memory
              external ((returned.value :: owned₁) ++ slotVals) context base returned.bump limit
              regionBytes returned.slots returned.lists :=
            ⟨⟨by rw [← rootEq]; exact returned.state.arr.ready, returned.state.arr.ordered,
              returned.state.arr.compatible, returned.state.arr.extent⟩, returned.state.boxed⟩
          have hreach := reachCallee.of_holdRoots
          have hiso' := returned.isoPreserved.mono (fun _ h => Or.inl (Or.inl h))
          have allTrace := trace.trans (calleeTrace.trans returnTrace)
          have resumed : DeepArrActivation F P pairs
              (arrSourceStage P (rawDeepArrSource config P pairs) main ll) returned.heap
              returned.addresses external (live ++ [x]) Γres Δ
              (sourceEnv.insert x value) (ownedEnv.insert x returned.value)
              (returned.value :: owned₁) lex sourceJoins ownedJoins k
              (funcFirst bodies source.fn sourceFunction) function
              finalSource finalTarget borrows uniqs duns retUniq retDun iso rslots slotVals
              jUniqs jDuns (!Own.Plain.mapHasEnsureUnique bodies) sourceFunction.vars
              (sites.getD source.fn {}) uniqSets :=
            ⟨state, typed, resume returned.value, resumedFrame, bodyScope, rfl, fused returned.value,
              hsitesK, hsetK, hpbrwRes ▸ before.sitesStack.bind x returned.value value fresh,
              fun hno => (code_hasToList_bind (before.noToList hno)).2, before.joinsNoToList⟩
          exact DeepArrResultAt.prefix allTrace hreach hiso' returned.history (by omega)
            (next returned.heap returned.addresses external retUniq retDun iso rslots slotVals
              jUniqs jDuns (live ++ [x]) Γres Δ
              (sourceEnv.insert x value) (ownedEnv.insert x returned.value)
              (returned.value :: owned₁) lex ownedJoins sourceFunction function finalSource
              finalTarget returned.memory context base returned.bump limit regionBytes
              returned.slots returned.lists callers sourceLookup resumed resumedHeap)
        · exact DeepArrResultAt.of_fails (fails_prefix trace failed)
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
        ({mem := memory, ctx := context, stack := target :: callers} : Lir.State) := by
      have hr := before.running; cases target; simp_all [Lir.atState]
    rw [same] at failure
    exact DeepArrResultAt.of_fails (arrMasked_fails_to_deepArr failure)

end Control

end IxCC.Cfg.Rc.Proof.Deep
