import IxCC.Cfg.Rc.Proof.State

set_option autoImplicit false
namespace IxCC.Cfg.Rc
open IxCC.Sem (Result)
open Cfg.Proof (Below Impl spine)

theorem generate_tables {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {raw : RawLayout} {P : Program} (h : generate F bodies raw = some P) :
    P.base.tables = ({ ctors := F.ctors, known := F.known } : Own.Tables) := by
  unfold generate at h
  cases he : entries F bodies (List.range F.size) with
  | none => simp [he] at h
  | some es =>
    simp only [he, bind, Option.bind, Option.some.injEq] at h
    subst P
    rfl

/-- For an array-free binding in the counted Cfg, `rhs` is not an array primitive and its
lowered instruction is not an array instruction (`isArrInstr = false`). -/
theorem At.bind_not_arr {F : Fir.Program} {P : Program} {fr : Frame} {ρ : Own.Env}
    {saved : List Own.Plain.JEntry} {x : Fir.Var} {rhs : Fir.Rhs} {k : Own.Plain.Code}
    {slots : Src.NatMap Own.RVal}
    (_stateRel : At F P fr ρ saved (.bind x rhs k) slots)
    (hfree : (Own.Plain.eraseCode (.bind x rhs k)).arrFree = true) :
    rhs.isArrPrim = false ∧ isArrInstr (.bind x (Own.immRhs rhs)) = false := by
  have hna : rhs.isArrPrim = false := (by
    simpa [Own.Plain.eraseCode, Fir.Code.arrFree] using hfree :
      rhs.isArrPrim = false ∧ (Own.Plain.eraseCode k).arrFree = true).1
  refine ⟨hna, ?_⟩
  cases rhs with
  | prim op args =>
    cases op with
    | arr _ => simp [Fir.Rhs.isArrPrim, Lam.Prim.isArr] at hna
    | _ => rfl
  | _ => rfl

/-- All non-call computations (both scalar/ctor/proj and array primitives) step cleanly in
the counted Cfg. Only real variable x is inserted, preserving saved join environments below
the checked real-name bound. -/
theorem At.bind {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    {fr : Frame} {ρ : Own.Env}
    {saved : List Own.Plain.JEntry} {x : Fir.Var} {rhs : Fir.Rhs} {k : Own.Plain.Code}
    {slots : Src.NatMap Own.RVal}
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
      lookup, range, layout, rfl, Cfg.Proof.Sub.insert env x v, ?_, ⟨vb.1, loSlot.2⟩,
      slotSub.insert_var vb.1 v, scopedNames.2, vb.2, rc, ?_⟩
    · intro y value hy
      by_cases eq : y = x
      · subst y; exact Nat.lt_succ_self x
      · rw [Src.NatMap.get?_insert_ne _ _ eq] at hy
        exact Nat.lt_of_lt_of_le (below y value hy) (by omega)
    · apply (joins.agree ?_).mono (show lo ≤ x + 1 by omega)
      intro y hy
      exact Src.NatMap.get?_insert_ne _ _ (by omega : y ≠ x)
  cases hArr : rhs.isArrPrim with
  | true =>
    obtain ⟨op, args, rfl⟩ := Fir.Rhs.isArrPrim_eq_true hArr
    rw [Own.Plain.evalRhs_arr] at effect
    cases hvs : Own.evalArgs ρ args with
    | none => simp [hvs, Result.ofOption, Result.bind] at effect
    | some vs =>
      simp only [hvs, Result.ofOption, Result.bind_ok] at effect
      have hargs : Own.evalArgs fr.env args = some vs := Cfg.Proof.evalArgs_sub env hvs
      have tables := generate_tables (checkProgram_parts (checkScopedProgram_parts checked).1).2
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
    have tables := generate_tables (checkProgram_parts (checkScopedProgram_parts checked).1).2
    have targetEffect : Own.evalRhs .rc P.base.tables fr.env H (Own.immRhs rhs) = .ok (v, H') := by
      rw [tables]
      exact Cfg.Proof.evalRhs_sub_ok env effectOwn
    refine ⟨after, ?_, afterAt⟩
    rw [step_ordinary cursor unreserved nonReuse nonEnsureUniq nonArr, Cfg.Proof.step_run_bind cursor ordinary, targetEffect]

/-- An array primitive whose index is out of range traps in the counted Cfg. -/
theorem At.bind_trap {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {fr : Frame} {ρ : Own.Env}
    {saved : List Own.Plain.JEntry} {x : Fir.Var} {rhs : Fir.Rhs} {k : Own.Plain.Code}
    {slots : Src.NatMap Own.RVal}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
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
    have tables := generate_tables (checkProgram_parts (checkScopedProgram_parts checked).1).2
    have hct : P.base.ctors = F.ctors := congrArg Own.Tables.ctors tables
    have hkn : P.base.known = F.known := congrArg Own.Tables.known tables
    rw [← hct, ← hkn] at effect
    exact step_arr_trap cursor (Cfg.Proof.evalArgs_sub env hvs) effect


end IxCC.Cfg.Rc
