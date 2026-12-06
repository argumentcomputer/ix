import IxCC.Cfg.Rc.Proof.Deep.Auto
import IxCC.Cfg.Rc.Proof.Simulation
import IxCC.Cfg.Rc.Proof.Language
import IxCC.Cfg.Rc.Proof.Retained
import IxCC.Cfg.Rc.Proof.Ordered
import IxCC.Cfg.Rc.Proof.Fuel

/-! # Abstract RC Cfg Simulation for `checkScopedProgramDeep` & `checkScopedProgramAuto`

Generalizes `checked_correct`, `checked_retained`, and `checked_refines_lang` to any program
admitted by `checkScopedProgramAuto` (either shallow `checkScopedProgram` or array-free
`checkScopedProgramDeep`), with zero modifications to existing `Cfg/Rc/Proof/*` files. -/

set_option autoImplicit false
namespace IxCC.Cfg.Rc
open IxCC.Sem (Result ClockMono Lang Sim)
open Cfg.Proof (Below Impl spine)

private theorem checked_dense_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {f : Nat} {fd : Cfg.Fun} (lookup : P.base.fun? f = some fd) : f < P.base.size := by
  have hgen := (checkProgramDeep_parts checked).2.2
  have size := generate_size hgen
  by_cases h : f < P.base.size
  · exact h
  · have absent := (generate_reserved_absent hgen (f := f) (by omega)).1
    rw [absent] at lookup
    cases lookup

private theorem checked_ordered_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true) :
    Cfg.Ordered P.base where
  dense := checked_dense_deep checked
  forward := by
    intro f fd b block edge lookup blockLookup member forward
    have hgen := (checkProgramDeep_parts checked).2.2
    have size := generate_size hgen
    have bound : f < F.size := by rw [← size]; exact checked_dense_deep checked lookup
    obtain ⟨actual, _, actualLookup, _, source, body, _, _, lowering, _, _⟩ :=
      generate_entry hgen bound
    have same : actual = fd := Option.some.inj (actualLookup.symm.trans lookup)
    have exactLower : fd = lowerFunction F.size f source body F.ctors := same.symm.trans lowering
    rw [exactLower] at blockLookup
    exact function_forward f _ blockLookup member forward

private theorem At.action_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {fr : Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {a : Own.Plain.Action} {k : Own.Plain.Code} {slots : Src.NatMap Own.RVal}
    (stateRel : At F P fr ρ saved (.act a k) slots)
    {stk : List (Frame × Fir.Var)} {H H' : Own.Heap}
    (effect : Own.Plain.evalAction ρ H a = .ok H') :
    ∃ next, step P (.run fr stk H) = .next (.run next stk H') false ∧ At F P next ρ saved k slots := by
  obtain ⟨fd, scope, params, acc, next, first, lo, slotBase, lookup, range, layout, cursor,
    env, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := stateRel
  have hgen := checkScopedProgramDeep_generate checked
  obtain ⟨fd', table, lookup', tableLookup, source, body, _, _, _, _, collected⟩ :=
    generate_entry hgen range
  have same : fd' = fd := Option.some.inj (lookup'.symm.trans lookup)
  subst fd'
  have size := generate_size hgen
  have functionCheck : checkFunction P.base.size (source.vars + Own.Plain.slotBound body) fd table = true := by
    apply (checkMarkers_iff ..).mpr
    simpa only [size, same] using collected
  let after : Frame := { fr with rest := spine (skeleton P.base.size (first + 1) k F.ctors slotBase) }
  refine ⟨after, checked_frame_action layout cursor functionCheck tableLookup (evalAction_sub env effect), ?_⟩
  exact ⟨fd, scope, params, marker P.base.size first a :: acc, next, first + 1, lo, slotBase,
    lookup, range, impl_after_action layout, rfl, env, below, loSlot, slotSub,
    scopedNames, vb, rc, joins⟩

private theorem At.reset_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {fr : Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {s : Nat} {x : Fir.Var} {ctor : Fir.CtorInfo} {fields : List (Option Fir.Var)} {uniq : Bool}
    {k : Own.Plain.Code} {slots : Src.NatMap Own.RVal}
    (stateRel : At F P fr ρ saved (.reset s x ctor fields uniq k) slots)
    {stk : List (Frame × Fir.Var)} {H H' : Own.Heap} {sv : Own.RVal}
    (effect : Own.Plain.evalResetMask ρ H x ctor (Own.Plain.fieldsMask fields) uniq = .ok (sv, H')) :
    ∃ after, step P (.run fr stk H) = .next (.run after stk H') false ∧
      At F P after ρ saved k (slots.insert s sv) := by
  obtain ⟨fd, scope, params, acc, next, first, lo, slotBase, lookup, range, layout, cursor,
    env, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := stateRel
  simp only [reuseCtorsOk, Bool.and_eq_true, decide_eq_true_eq] at rc
  have hctors : P.base.ctors = F.ctors := generate_ctors (checkScopedProgramDeep_generate checked)
  have hctor : heapCtorAt P.base.ctors (heapCtorIndex F.ctors ctor.key) = some ctor := by
    rw [hctors]; exact heapCtorAt_heapCtorIndex rc.1.1 rc.1.2
  let ins := resetMarker P.base.size (slotBase + s) x (heapCtorIndex F.ctors ctor.key)
    (Own.Plain.fieldsMask fields) uniq
  change Impl fd.block? fr.fn scope fr.blk params (ins :: acc) next
    (skeleton P.base.size first k F.ctors slotBase) at layout
  change fr.rest = ins :: spine (skeleton P.base.size first k F.ctors slotBase) at cursor
  let after : Frame := {
    fr with
    rest := spine (skeleton P.base.size first k F.ctors slotBase)
    env := fr.env.insert (slotBase + s) sv }
  refine ⟨after, step_reset cursor hctor (evalResetMask_sub env effect), ?_⟩
  refine ⟨fd, scope, params, ins :: acc, next, first, lo, slotBase,
    lookup, range, layout, rfl, ?_, below, loSlot, slotSub.insert_slot s sv,
    scopedNames, vb, rc.2, ?_⟩
  · intro y v hy
    have hlt := below y v hy
    rw [Src.NatMap.get?_insert_ne _ _ (by omega : y ≠ slotBase + s)]
    exact env y v hy
  · apply joins.agree
    intro y hy
    exact Src.NatMap.get?_insert_ne _ _ (by omega : y ≠ slotBase + s)

private theorem At.reuse_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {fr : Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {x : Fir.Var} {s : Nat} {ctor : Fir.CtorInfo} {args : List Fir.Arg} {uniq : Bool}
    {k : Own.Plain.Code} {slots : Src.NatMap Own.RVal}
    (stateRel : At F P fr ρ saved (.reuse x s ctor args uniq k) slots)
    {sv : Own.RVal} (hslot : slots.get? s = some sv)
    {stk : List (Frame × Fir.Var)} {H H' : Own.Heap} {v : Own.RVal}
    (effect : Own.Plain.evalReuseVal ρ H sv ctor args uniq = .ok (v, H')) :
    ∃ after, step P (.run fr stk H) = .next (.run after stk H') false ∧
      At F P after (ρ.insert x v) saved k (slots.erase s) := by
  obtain ⟨fd, scope, params, acc, next, first, lo, slotBase, lookup, range, layout, cursor,
    env, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := stateRel
  simp only [names, Bool.and_eq_true, decide_eq_true_eq] at scopedNames
  simp only [varsBelow, Bool.and_eq_true, decide_eq_true_eq] at vb
  simp only [reuseCtorsOk, Bool.and_eq_true, decide_eq_true_eq] at rc
  have hctors : P.base.ctors = F.ctors := generate_ctors (checkScopedProgramDeep_generate checked)
  have hctor : heapCtorAt P.base.ctors (heapCtorIndex F.ctors ctor.key) = some ctor := by
    rw [hctors]; exact heapCtorAt_heapCtorIndex rc.1.1 rc.1.2
  let ins := reuseMarker P.base.size x (slotBase + s) (heapCtorIndex F.ctors ctor.key) uniq args
  change Impl fd.block? fr.fn scope fr.blk params (ins :: acc) next
    (skeleton P.base.size first k F.ctors slotBase) at layout
  change fr.rest = ins :: spine (skeleton P.base.size first k F.ctors slotBase) at cursor
  let after : Frame := {
    fr with
    rest := spine (skeleton P.base.size first k F.ctors slotBase)
    env := fr.env.insert x v }
  refine ⟨after, step_reuse cursor hctor (slotSub s sv hslot) (evalReuseVal_sub env effect), ?_⟩
  refine ⟨fd, scope, params, ins :: acc, next, first, x + 1, slotBase,
    lookup, range, layout, rfl, Cfg.Proof.Sub.insert env x v, ?_, vb.1,
    (slotSub.erase s).insert_var vb.1 v, scopedNames.2, vb.2, rc.2, ?_⟩
  · intro y value hy
    by_cases eq : y = x
    · subst y; exact Nat.lt_succ_self x
    · rw [Src.NatMap.get?_insert_ne _ _ eq] at hy
      exact Nat.lt_of_lt_of_le (below y value hy) (by omega)
  · apply (joins.agree ?_).mono (show lo ≤ x + 1 by omega)
    intro y hy
    exact Src.NatMap.get?_insert_ne _ _ (by omega : y ≠ x)

private theorem At.dropSlot_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {fr : Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {s : Nat} {k : Own.Plain.Code} {slots : Src.NatMap Own.RVal}
    (stateRel : At F P fr ρ saved (.dropSlot s k) slots)
    {sv : Own.RVal} (hslot : slots.get? s = some sv)
    {stk : List (Frame × Fir.Var)} {H H' : Own.Heap}
    (effect : Own.Plain.evalDropVal H sv = .ok H') :
    ∃ next, step P (.run fr stk H) = .next (.run next stk H') false ∧
      At F P next ρ saved k (slots.erase s) := by
  obtain ⟨fd, scope, params, acc, next, first, lo, slotBase, lookup, range, layout, cursor,
    env, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := stateRel
  have hgen := checkScopedProgramDeep_generate checked
  obtain ⟨fd', table, lookup', tableLookup, source, body, _, _, _, _, collected⟩ :=
    generate_entry hgen range
  have same : fd' = fd := Option.some.inj (lookup'.symm.trans lookup)
  subst fd'
  have size := generate_size hgen
  have functionCheck : checkFunction P.base.size (source.vars + Own.Plain.slotBound body) fd table = true := by
    apply (checkMarkers_iff ..).mpr
    simpa only [size, same] using collected
  have hact : Own.Plain.evalAction fr.env H (.dec (slotBase + s)) = .ok H' := by
    simp only [Own.Plain.evalAction, slotSub s sv hslot]
    exact effect
  let after : Frame := { fr with rest := spine (skeleton P.base.size (first + 1) k F.ctors slotBase) }
  refine ⟨after, checked_frame_dropSlot layout cursor functionCheck tableLookup hact, ?_⟩
  exact ⟨fd, scope, params, marker P.base.size first (.dec (slotBase + s)) :: acc, next, first + 1,
    lo, slotBase, lookup, range, impl_after_dropSlot layout, rfl, env, below, loSlot,
    slotSub.erase s, scopedNames, vb, rc, joins⟩

private theorem At.bind_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {fr : Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {x : Fir.Var} {rhs : Fir.Rhs} {k : Own.Plain.Code} {slots : Src.NatMap Own.RVal}
    (stateRel : At F P fr ρ saved (.bind x rhs k) slots)
    (noCall : ∀ f args, rhs ≠ .call f args)
    {stk : List (Frame × Fir.Var)} {H H' : Own.Heap} {v : Own.RVal}
    (effect : Own.Plain.evalRhs { ctors := F.ctors, known := F.known } ρ H rhs = .ok (v, H')) :
    ∃ after, step P (.run fr stk H) = .next (.run after stk H') false ∧
      At F P after (ρ.insert x v) saved k slots := by
  obtain ⟨fd, scope, params, acc, next, first, lo, slotBase, lookup, range, layout, cursor,
    env, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := stateRel
  simp only [names, Bool.and_eq_true, decide_eq_true_eq] at scopedNames
  simp only [varsBelow, Bool.and_eq_true, decide_eq_true_eq] at vb
  change Impl fd.block? fr.fn scope fr.blk params (.bind x (Own.immRhs rhs) :: acc) next
    (skeleton P.base.size first k F.ctors slotBase) at layout
  change fr.rest = .bind x (Own.immRhs rhs) :: spine (skeleton P.base.size first k F.ctors slotBase) at cursor
  change reuseCtorsOk F.ctors k = true at rc
  let after : Frame := {
    fr with
    rest := spine (skeleton P.base.size first k F.ctors slotBase)
    env := fr.env.insert x v }
  have afterAt : At F P after (ρ.insert x v) saved k slots := by
    refine ⟨fd, scope, params, .bind x (Own.immRhs rhs) :: acc, next, first, x + 1, slotBase,
      lookup, range, layout, rfl, Cfg.Proof.Sub.insert env x v, ?_, vb.1,
      slotSub.insert_var vb.1 v, scopedNames.2, vb.2, rc, ?_⟩
    · intro y value hy
      by_cases eq : y = x
      · subst y; exact Nat.lt_succ_self x
      · rw [Src.NatMap.get?_insert_ne _ _ eq] at hy
        exact Nat.lt_of_lt_of_le (below y value hy) (by omega)
    · apply (joins.agree ?_).mono (show lo ≤ x + 1 by omega)
      intro y hy
      exact Src.NatMap.get?_insert_ne _ _ (by omega : y ≠ x)
  have tables := generate_tables (checkScopedProgramDeep_generate checked)
  cases hArr : rhs.isArrPrim with
  | true =>
    obtain ⟨op, args, rfl⟩ := Fir.Rhs.isArrPrim_eq_true hArr
    rw [Own.Plain.evalRhs_arr] at effect
    cases hvs : Own.evalArgs ρ args with
    | none => simp [hvs, Result.ofOption, Result.bind] at effect
    | some vs =>
      simp only [hvs, Result.ofOption, Result.bind_ok] at effect
      have hargs : Own.evalArgs fr.env args = some vs := Cfg.Proof.evalArgs_sub env hvs
      have hct : P.base.ctors = F.ctors := congrArg Own.Tables.ctors tables
      have hkn : P.base.known = F.known := congrArg Own.Tables.known tables
      rw [← hct, ← hkn] at effect
      exact ⟨after, step_arr_ok cursor hargs effect, afterAt⟩
  | false =>
    have ordinary : ∀ f args, Own.immRhs rhs ≠ .fir (.call f args) := by
      cases rhs <;> simp_all [Own.immRhs]
    have unreserved : reserved P.base.size (.bind x (Own.immRhs rhs)) = false := by
      cases rhs <;> simp_all [Own.immRhs, reserved]
    have nonReuse : isReuseOp P.base.size (.bind x (Own.immRhs rhs)) = false := by
      cases rhs <;> simp_all [Own.immRhs, isReuseOp]
    have nonEnsureUniq : isEnsureUniqOp P.base.size (.bind x (Own.immRhs rhs)) = false := by
      cases rhs <;> simp_all [Own.immRhs, isEnsureUniqOp]
    have nonArr : isArrInstr (.bind x (Own.immRhs rhs)) = false := by
      cases rhs with
      | prim op args =>
        cases op with
        | arr _ => simp [Fir.Rhs.isArrPrim, Lam.Prim.isArr] at hArr
        | _ => rfl
      | _ => rfl
    have effectOwn : Own.evalRhs .rc { ctors := F.ctors, known := F.known } ρ H (Own.immRhs rhs) = .ok (v, H') := by
      rw [Own.Plain.evalRhs_of_not_arr _ _ _ hArr] at effect
      cases rhs <;> simpa only [Own.immRhs] using effect
    have targetEffect : Own.evalRhs .rc P.base.tables fr.env H (Own.immRhs rhs) = .ok (v, H') := by
      rw [tables]
      exact Cfg.Proof.evalRhs_sub_ok env effectOwn
    refine ⟨after, ?_, afterAt⟩
    rw [step_ordinary cursor unreserved nonReuse nonEnsureUniq nonArr, Cfg.Proof.step_run_bind cursor ordinary, targetEffect]

private theorem At.bind_trap_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {fr : Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {x : Fir.Var} {rhs : Fir.Rhs} {k : Own.Plain.Code} {slots : Src.NatMap Own.RVal}
    (stateRel : At F P fr ρ saved (.bind x rhs k) slots)
    {stk : List (Frame × Fir.Var)} {H : Own.Heap}
    (hArr : rhs.isArrPrim = true)
    (effect : Own.Plain.evalRhs { ctors := F.ctors, known := F.known } ρ H rhs = .trap) :
    step P (.run fr stk H) = .trap := by
  obtain ⟨op, args, rfl⟩ := Fir.Rhs.isArrPrim_eq_true hArr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, cursor, env, _, _, _, _, _, _, _⟩ := stateRel
  change fr.rest = .bind x (.fir (.prim (.arr op) args)) :: _ at cursor
  rw [Own.Plain.evalRhs_arr] at effect
  cases hvs : Own.evalArgs ρ args with
  | none => simp [hvs, Result.ofOption, Result.bind] at effect
  | some vs =>
    simp only [hvs, Result.ofOption, Result.bind_ok] at effect
    have tables := generate_tables (checkScopedProgramDeep_generate checked)
    have hct : P.base.ctors = F.ctors := congrArg Own.Tables.ctors tables
    have hkn : P.base.known = F.known := congrArg Own.Tables.known tables
    rw [← hct, ← hkn] at effect
    exact step_arr_trap cursor (Cfg.Proof.evalArgs_sub env hvs) effect

private theorem case_reach_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    (clock : Nat)
    {fr : Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry} {x : Fir.Var}
    {alts : List Own.Plain.Alt} {d : Option Own.Plain.Code} {slots : Src.NatMap Own.RVal}
    (stateRel : At F P fr ρ saved (.case x alts d) slots) (H : Own.Heap)
    (stk : List (Frame × Fir.Var))
    (ih : ∀ (code : Own.Plain.Code), code.size < (Own.Plain.Code.case x alts d).size →
      ∀ after, At F P after ρ saved code slots →
        Reach P clock (.run after stk H) stk (Own.Plain.eval {source := F, bodies} clock ρ saved H code slots)) :
    Reach P clock (.run fr stk H) stk
      (Own.Plain.eval {source := F, bodies} clock ρ saved H (.case x alts d) slots) := by
  obtain ⟨fd, scope, params, acc, next, first, lo, slotBase, lookup, range, layout, cursor,
    env, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := stateRel
  simp only [skeleton, Impl] at layout
  simp only [skeleton, spine] at cursor
  simp only [names, Bool.and_eq_true] at scopedNames
  simp only [varsBelow, Bool.and_eq_true] at vb
  simp only [reuseCtorsOk, Bool.and_eq_true] at rc
  rw [Own.Plain.eval_case]
  cases hx : ρ.get? x with
  | none => simp only [Sem.Result.ofOption, Sem.Result.bind]; exact Reach.stuck
  | some value =>
    simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
    cases tag : value.asCtor F.known H with
    | none => exact Reach.stuck
    | some pair =>
      obtain ⟨key, fields⟩ := pair
      refine alts_reach F bodies P clock _ fr ρ saved H stk key alts d next first fd scope lo slotBase slots
        lookup range layout.2.1 layout.2.2 scopedNames.1 scopedNames.2 vb.1 vb.2 rc.1 rc.2
        env below loSlot slotSub joins
        (by simp only [Own.Plain.Code.size]; omega) ih ?_
      simp only [step, cursor]
      rw [Cfg.Proof.step_run_term cursor lookup layout.1]
      simp only [Cfg.Proof.termStep, Cfg.Proof.caseTerm, env x value hx]
      have known : P.base.known = F.known :=
        congrArg Own.Tables.known (generate_tables (checkScopedProgramDeep_generate checked))
      rw [known, tag]
      cases d <;> rfl

private theorem call_reach_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    (clock : Nat)
    (ih : ∀ k < clock, SimAt F bodies P k) (f : Nat) (vs : List Own.RVal)
    (stk : List (Frame × Fir.Var)) (H : Own.Heap) :
    Reach P clock (.call f vs stk H) stk (Own.Plain.evalCall {source := F, bodies} clock f vs H) := by
  rw [Own.Plain.evalCall_eq]
  cases hf : F.fun? f with
  | none => simp only [Result.ofOption, Result.bind]; exact Reach.stuck
  | some fd =>
    simp only [Result.ofOption, Result.bind_ok]
    cases hb : bodies.get? f with
    | none => simp only [Result.bind]; exact Reach.stuck
    | some body =>
      simp only [Result.bind_ok, Own.Plain.callFun]
      by_cases arity : vs.length = fd.params.length
      · simp only [arity, ↓reduceIte]
        obtain ⟨fr, step, frame⟩ := Native.Spec.checked_entry_step_deep checked
          (checkScopedProgramDeep_dense checked hf) hf hb vs arity stk H
        exact Reach.charge step (fun k smaller => ih k (by omega) _ _ _ _ _ _ _ frame)
      · simp only [arity, ↓reduceIte]
        exact Reach.stuck

private theorem At.tail_self_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    {fr : Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {args : List Fir.Arg} {slots : Src.NatMap Own.RVal}
    (stateRel : At F P fr ρ saved (.tcall fr.fn args) slots)
    {source : Fir.Fun} {body : Own.Plain.Code} (sourceLookup : F.fun? fr.fn = some source)
    (bodyLookup : bodies.get? fr.fn = some body) {vs : List Own.RVal}
    (values : Own.evalArgs ρ args = some vs) (arity : vs.length = source.params.length)
    (stk : List (Frame × Fir.Var)) (H : Own.Heap) :
    ∃ after, step P (.run fr stk H) = .next (.run after stk H) true ∧
      At F P after (Own.bindAll .leaf (source.params.map (·.1)) vs) [] body .leaf := by
  obtain ⟨fd, scope, params, acc, next, first, lo, slotBase, lookup, range, layout, cursor,
    env, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := stateRel
  obtain ⟨actual, _, actualLookup, _, source', body', sourceLookup', bodyLookup',
    lowering, _, _⟩ := generate_entry (checkScopedProgramDeep_generate checked) range
  have hs : source' = source := Option.some.inj (sourceLookup'.symm.trans sourceLookup)
  have hc : body' = body := Option.some.inj (bodyLookup'.symm.trans bodyLookup)
  subst source'; subst body'
  have targetEq : actual = fd := Option.some.inj (actualLookup.symm.trans lookup)
  have fdEq : fd = lowerFunction F.size fr.fn source body F.ctors := targetEq.symm.trans lowering
  rw [fdEq] at lookup layout
  let entryFirst := source.vars + Own.Plain.slotBound body
  let ownFd : Own.Fun := { Own.immFun source with
    body := skeleton F.size entryFirst body F.ctors source.vars
    vars := entryFirst + actionCount body }
  obtain ⟨term, entryBlock⟩ := Cfg.Proof.block_zero fr.fn ownFd
  change (lowerFunction F.size fr.fn source body F.ctors).block? 0 =
    some { params := ownFd.params.zip ownFd.sig.params, body := spine ownFd.body, term } at entryBlock
  have length : vs.length = (ownFd.params.zip ownFd.sig.params).length := by
    simp [ownFd, Own.immFun, arity]
  obtain ⟨entry, entryStep, entryRel⟩ := Native.Spec.checked_entry_step_deep checked range
    sourceLookup bodyLookup vs arity stk H
  have entryShape : entry = {
      fn := fr.fn
      blk := 0
      rest := spine ownFd.body
      env := Own.bindAll .leaf (ownFd.params.zip ownFd.sig.params |>.map (·.1)) vs } := by
    simp only [step, Cfg.step, lookup, entryBlock, length, ↓reduceIte,
      Sem.Step.next.injEq, State.run.injEq, and_true] at entryStep
    exact entryStep.symm
  rw [entryShape] at entryRel
  let targetEnv := Own.bindAll fr.env (ownFd.params.zip ownFd.sig.params |>.map (·.1)) vs
  let after : Frame := {
    fr with
    blk := 0
    rest := spine ownFd.body
    env := targetEnv }
  refine ⟨after, ?_, ?_⟩
  · simp only [skeleton, Impl] at layout
    simp only [skeleton, spine] at cursor
    simp only [step, cursor]
    rw [Cfg.Proof.step_run_term cursor lookup layout]
    simp only [Cfg.Proof.termStep, Cfg.Proof.tcallTerm, ↓reduceIte]
    rw [Cfg.Proof.takeEdge_eq entryBlock (Cfg.Proof.evalArgs_sub env values) length]
  · exact entryRel.extend (Cfg.Proof.Sub.bindAll (Cfg.Proof.sub_leaf fr.env) _ _)

private theorem eval_reach_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    (clock : Nat)
    (ihClock : ∀ k < clock, SimAt F bodies P k)
    (fr : Frame) (ρ : Own.Env) (saved : List Own.Plain.JEntry) (H : Own.Heap)
    (code : Own.Plain.Code) (slots : Src.NatMap Own.RVal) (stk : List (Frame × Fir.Var))
    (stateRel : At F P fr ρ saved code slots) :
    Reach P clock (.run fr stk H) stk (Own.Plain.eval {source := F, bodies} clock ρ saved H code slots) := by
  cases codeEq : code with
  | act action body =>
    rw [codeEq] at stateRel
    rw [Own.Plain.eval_act]
    rcases action_outcome ρ H action with effect | ⟨afterHeap, effect⟩
    · rw [effect]; exact Reach.stuck
    · rw [effect, Result.bind_ok]
      obtain ⟨after, step, frame⟩ := stateRel.action_deep checked effect
      exact Reach.free step (eval_reach_deep checked clock ihClock after ρ saved afterHeap body slots stk frame)
  | bind x rhs body =>
    rw [codeEq] at stateRel
    by_cases call : ∃ f args, rhs = .call f args
    · obtain ⟨f, args, rfl⟩ := call
      rw [Own.Plain.eval_bindCall]
      cases values : Own.evalArgs ρ args with
      | none => simp only [Result.ofOption, Result.bind]; exact Reach.stuck
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok]
        cases sourceLookup : F.fun? f with
        | none =>
          rw [Own.Plain.evalCall_eq, sourceLookup]
          simp only [Result.ofOption, Result.bind]
          exact Reach.stuck
        | some fd =>
          have size := generate_size (checkScopedProgramDeep_generate checked)
          have range : f < P.base.size := by rw [size]; exact checkScopedProgramDeep_dense checked sourceLookup
          obtain ⟨continuation, step, resume⟩ := stateRel.call_step range values stk H
          exact Reach.call step (call_reach_deep checked clock ihClock f vs _ H)
            (fun v afterHeap _ => eval_reach_deep checked clock ihClock
              {continuation with env := continuation.env.insert x v} (ρ.insert x v) saved afterHeap body slots stk (resume v))
    · have noCall : ∀ f args, rhs ≠ .call f args := fun f args eq => call ⟨f, args, eq⟩
      rw [Own.Plain.eval_bindRhs _ _ _ _ _ _ _ _ noCall]
      simp only [Own.Plain.Program.tables]
      rcases rhs_outcome {ctors := F.ctors, known := F.known} ρ H rhs with
        effect | effect | ⟨value, effect⟩
      · rw [effect]; exact Reach.stuck
      · cases hArr : rhs.isArrPrim with
        | false =>
          exfalso
          rcases rhs_outcome_scalar {ctors := F.ctors, known := F.known} ρ H hArr
            with h | ⟨_, h⟩ <;> rw [h] at effect <;> cases effect
        | true =>
          rw [effect]; simp only [Result.bind]
          exact ⟨0, _, .refl _, stateRel.bind_trap_deep checked hArr effect⟩
      · rw [effect, Result.bind_ok]
        obtain ⟨after, step, frame⟩ := stateRel.bind_deep checked noCall effect
        exact Reach.free step (eval_reach_deep checked clock ihClock after (ρ.insert x value.1) saved value.2 body slots stk frame)
  | reset s x ctor fields uniq body =>
    rw [codeEq] at stateRel
    rw [Own.Plain.eval_reset]
    rcases resetMask_outcome ρ H x ctor (Own.Plain.fieldsMask fields) uniq with effect | ⟨res, effect⟩
    · rw [effect]; exact Reach.stuck
    · rw [effect, Result.bind_ok]
      obtain ⟨after, step, frame⟩ := stateRel.reset_deep checked effect
      exact Reach.free step (eval_reach_deep checked clock ihClock after ρ saved res.2 body (slots.insert s res.1) stk frame)
  | reuse x s ctor args uniq body =>
    rw [codeEq] at stateRel
    rw [Own.Plain.eval_reuse]
    cases hslot : slots.get? s with
    | none => simp only [Result.ofOption, Result.bind]; exact Reach.stuck
    | some sv =>
      simp only [Result.ofOption, Result.bind_ok]
      rcases reuseVal_outcome ρ H sv ctor args uniq with effect | ⟨res, effect⟩
      · rw [effect]; exact Reach.stuck
      · rw [effect, Result.bind_ok]
        obtain ⟨after, step, frame⟩ := stateRel.reuse_deep checked hslot effect
        exact Reach.free step (eval_reach_deep checked clock ihClock after (ρ.insert x res.1) saved res.2 body (slots.erase s) stk frame)
  | dropSlot s body =>
    rw [codeEq] at stateRel
    rw [Own.Plain.eval_dropSlot]
    cases hslot : slots.get? s with
    | none => simp only [Result.ofOption, Result.bind]; exact Reach.stuck
    | some sv =>
      simp only [Result.ofOption, Result.bind_ok]
      rcases dropVal_outcome H sv with effect | ⟨afterHeap, effect⟩
      · rw [effect]; exact Reach.stuck
      · rw [effect, Result.bind_ok]
        obtain ⟨after, step, frame⟩ := stateRel.dropSlot_deep checked hslot effect
        exact Reach.free step (eval_reach_deep checked clock ihClock after ρ saved afterHeap body (slots.erase s) stk frame)
  | ensureUnique dst src body =>
    rw [codeEq] at stateRel
    rw [Own.Plain.eval_ensureUnique]
    rcases ensureUnique_outcome ρ H src with effect | ⟨res, effect⟩
    · rw [effect]; exact Reach.stuck
    · rw [effect, Result.bind_ok]
      obtain ⟨after, step, frame⟩ := stateRel.ensureUnique effect
      exact Reach.free step (eval_reach_deep checked clock ihClock after (ρ.insert dst res.1) saved res.2 body slots stk frame)
  | jp j ps captured rec body cont =>
    rw [codeEq] at stateRel
    rw [Own.Plain.eval_jp]
    exact eval_reach_deep checked clock ihClock fr ρ _ H cont slots stk stateRel.join
  | jmp j args =>
    rw [codeEq] at stateRel
    rw [Own.Plain.eval_jmp]
    cases found : Own.Plain.lookupJ j saved with
    | none => simp only [Result.ofOption, Result.bind]; exact Reach.stuck
    | some pair =>
      obtain ⟨entry, rest⟩ := pair
      simp only [Result.ofOption, Result.bind_ok]
      cases values : Own.evalArgs ρ args with
      | none => simp only [Result.bind]; exact Reach.stuck
      | some vs =>
        simp only [Result.bind_ok, Own.Plain.jumpTo]
        by_cases arity : vs.length = entry.params.length
        · simp only [arity, ↓reduceIte]
          obtain ⟨after, step, frame⟩ := stateRel.jump found values arity stk H
          cases charge : entry.charged with
          | true =>
            simp only [↓reduceIte]
            exact Reach.charge (by simpa [charge] using step)
              (fun k smaller => ihClock k (by omega) _ _ _ _ _ _ _ frame)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have jumpSize := Own.Plain.jump_measure found charge
            exact Reach.free (by simpa [charge] using step)
              (eval_reach_deep checked clock ihClock after (Own.bindAll entry.env entry.params vs)
                (entry.after rest) H entry.body .leaf stk frame)
        · simp only [arity, ↓reduceIte]; exact Reach.stuck
  | case x alts d =>
    rw [codeEq] at stateRel
    exact case_reach_deep checked clock stateRel H stk (fun body smaller after frame =>
      eval_reach_deep checked clock ihClock after ρ saved H body slots stk frame)
  | ret arg =>
    rw [codeEq] at stateRel
    rw [Own.Plain.eval_ret]
    cases value : Own.evalArg ρ arg with
    | none => simp only [Result.ofOption, Result.bind]; exact Reach.stuck
    | some v =>
      simp only [Result.ofOption, Result.bind_ok]
      exact ⟨0, .free (stateRel.ret value stk H) (.refl _)⟩
  | tcall f args =>
    rw [codeEq] at stateRel
    rw [Own.Plain.eval_tcall]
    cases values : Own.evalArgs ρ args with
    | none => simp only [Result.ofOption, Result.bind]; exact Reach.stuck
    | some vs =>
      simp only [Result.ofOption, Result.bind_ok]
      by_cases self : f = fr.fn
      · subst f
        rw [Own.Plain.evalCall_eq]
        cases sourceLookup : F.fun? fr.fn with
        | none => simp only [Result.ofOption, Result.bind]; exact Reach.stuck
        | some fd =>
          simp only [Result.ofOption, Result.bind_ok]
          cases bodyLookup : bodies.get? fr.fn with
          | none => simp only [Result.bind]; exact Reach.stuck
          | some body =>
            simp only [Result.bind_ok, Own.Plain.callFun]
            by_cases arity : vs.length = fd.params.length
            · simp only [arity, ↓reduceIte]
              obtain ⟨after, step, frame⟩ := stateRel.tail_self_deep checked sourceLookup bodyLookup values arity stk H
              exact Reach.charge step (fun k smaller => ihClock k (by omega) _ _ _ _ _ _ _ frame)
            · simp only [arity, ↓reduceIte]; exact Reach.stuck
      · exact Reach.free (stateRel.tail_other self values stk H) (call_reach_deep checked clock ihClock f vs stk H)
  | trap =>
    rw [codeEq] at stateRel
    rw [Own.Plain.eval_trap]
    exact ⟨0, _, .refl _, stateRel.trap stk H⟩
termination_by code.size + Own.Plain.jweight saved
decreasing_by
  all_goals simp_wf
  all_goals simp only [codeEq, Own.Plain.Code.size]
  all_goals simp_all only [Own.Plain.Code.size, Own.Plain.jweight,
    Own.Plain.JEntry.weight, Bool.false_eq_true, ↓reduceIte]
  all_goals omega

private theorem checked_call_reach_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    (clock f : Nat) (vs : List Own.RVal) (stk : List (Frame × Fir.Var)) (H : Own.Heap) :
    Reach P clock (.call f vs stk H) stk (Own.Plain.evalCall {source := F, bodies} clock f vs H) := by
  have sim : ∀ k, SimAt F bodies P k := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih => exact eval_reach_deep checked k ih
  exact call_reach_deep checked clock (fun k _ => sim k) f vs stk H

theorem checked_correct_deep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {duns : Own.Plain.DunSigs} {jUniqsMap : Src.NatMap Own.Plain.JUniq}
    {jDunsMap : Src.NatMap Own.Plain.JDun}
    (checked : checkScopedProgramDeep F bodies P borrows uniqs duns jUniqsMap jDunsMap = true)
    (f : Nat) (vs : List Own.RVal) (H : Own.Heap) :
    Sim Eq id (fun k => Own.Plain.evalCall {source := F, bodies} k f vs H)
      (fun k => run P k f vs H) := by
  refine Sem.Sim.ofStar (runs_run (checked_ordered_deep (checkScopedProgramDeep_parts checked).1) f vs H)
    (fun k hk hs => ?_) (fun k hk => ?_)
  · have hr := checked_call_reach_deep checked k f vs [] H
    generalize Own.Plain.evalCall {source := F, bodies} k f vs H = r at hr hk hs ⊢
    match r, hr with
    | .ok (v, H'), ⟨n, hn⟩ => exact ⟨n, _, _, hn, step_ret_nil P v H' ▸ .done, .ok rfl⟩
    | .trap, ⟨n, s', hn, ht⟩ => exact ⟨n, s', _, hn, ht ▸ .trap, .trap⟩
    | .timeout, _ => exact absurd rfl hk
    | .stuck, _ => exact absurd rfl hs
    | .resource _, h => exact h.elim
  · have hr := checked_call_reach_deep checked k f vs [] H
    simp only [id] at hk
    rw [hk] at hr
    obtain ⟨n, s', hn, hlt⟩ := hr
    exact ⟨n, s', hn, .inl hlt⟩

theorem checked_correct_auto {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgramAuto F bodies P borrows uniqs = true)
    (f : Nat) (vs : List Own.RVal) (H : Own.Heap) :
    Sim Eq id (fun k => Own.Plain.evalCall {source := F, bodies} k f vs H)
      (fun k => run P k f vs H) := by
  rcases checkScopedProgramAuto_cases checked with hsh | ⟨_, hdeep⟩
  · exact checked_correct hsh f vs H
  · exact checked_correct_deep hdeep f vs H

theorem checked_retained_auto {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgramAuto F bodies P borrows uniqs = true) :
    ∀ i, Sim Eq id
      (Own.Plain.plainRun {source := F, bodies} i) (cfgRun P i) := by
  intro i
  obtain ⟨r, ns⟩ := i
  show Sim _ _ (Own.Plain.plainRun {source := F, bodies} (r, ns)) (cfgRun P (r, ns))
  unfold Own.Plain.plainRun cfgRun
  have hgen := checkScopedProgramAuto_generate checked
  simp only [generate_exports hgen]
  cases hr : F.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    simp only
    cases hf : F.fun? f with
    | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      have range := checkScopedProgramAuto_dense checked hf
      obtain ⟨target, _, targetLookup, _, source, _, sourceLookup, _, lowering, _, _⟩ :=
        generate_entry hgen range
      have eq : source = fd := Option.some.inj (sourceLookup.symm.trans hf)
      subst source
      simp only [targetLookup, lowering, lowerFunction_params, List.length_map]
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]
        exact checked_correct_auto checked f (Own.Plain.litArgs ns) {}
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]
            exact Sim.okConst (R := Eq) rfl
          · simp only [hn, ↓reduceIte]
            exact Sim.laterConst (R := Eq) rfl (fun k h => h)
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (R := Eq) (g := fun _ _ => .stuck)
            (checked_correct_auto checked f (Own.Plain.litArgs (ns.take fd.params.length)) {})
            fun _ _ _ => rfl

theorem checked_refines_lang_auto {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgramAuto F bodies P borrows uniqs = true) :
    Sem.Refines ({source := F, bodies} : Own.Plain.Program) P :=
  Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i =>
    ⟨id, (checked_retained_auto checked i).mono fun _ _ h => by rw [h]; rfl⟩

end IxCC.Cfg.Rc
