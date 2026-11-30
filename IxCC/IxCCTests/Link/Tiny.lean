import IxCC.Link.Instr

/-! # A unit both hypotheses hold of (`IxCCTests.Link.Tiny`)

Non-vacuity of `LinkStatement`'s hypotheses: `tinyUnit` has one entry, `natPred`, implemented as
`fun a => a - 1` by `natSub`, for which the unit has no entry. `NatLib.Spec` holds (`tiny_spec`), and
so does `NatLib.TotalBig` (`tiny_totalBig`): its `natSub` has no entry, so the instrumented run is the
plain one. `nat-unit witness tiny …` links it into the K5 fixtures (no O13/O14 site, accepted by
`runLinked`), so `LinkStatement` with this unit has satisfiable hypotheses and premise.

The real library unit is not such a witness yet: today's image has 329 O14 sites of its own and is
declined (`notes/nat-link.md`, "Non-vacuity"). -/

namespace IxCCTests.Link.Tiny

open IxCC IxCC.Fir IxCC.Link

/-- The unit's one function: `fun a => a - 1`. -/
def tinyFun : Fun :=
  { key := .const 0 [], params := [(0, .tobj)]
    body := .bind 1 (.prim .natSub [.var 0, .lit (.nat 1)]) (.ret (.var 1)), vars := 2 }

/-- **The tiny unit.** -/
def tinyUnit : UnitImage :=
  { prog := { funs := Src.NatMap.ofList [(0, tinyFun)], size := 1, exports := [0], ctors := [],
              known := {} }
    entries := [(.natPred, 0)] }

theorem tiny_fun? : tinyUnit.prog.fun? 0 = some tinyFun := rfl

theorem tiny_entry {op : Lam.Prim} {g : FunId} (h : tinyUnit.entry op = some g) :
    op = .natPred ∧ g = 0 := by
  unfold UnitImage.entry at h
  simp only [tinyUnit, List.lookup] at h
  split at h
  · next heq =>
    simp only [Option.some.injEq] at h
    exact ⟨by simpa using heq, h.symm⟩
  · cases h

theorem tiny_entry_sub : tinyUnit.entry .natSub = none := rfl

/-- The body, plain: `a - 1`. -/
theorem tiny_args (a : Nat) :
    evalArgs (bindAll .leaf [0] [.lit (.nat a)]) [.var 0, .lit (.nat 1)] =
      some [.lit (.nat a), .lit (.nat 1)] := rfl

theorem tiny_prim (a : Nat) :
    primResult tinyUnit.prog .natSub [.lit (.nat a), .lit (.nat 1)] = .ok (.lit (.nat (a - 1))) := rfl

theorem tiny_body (a k : Nat) :
    Fir.eval tinyUnit.prog k (bindAll .leaf [0] [.lit (.nat a)]) [] tinyFun.body =
      .ok (.lit (.nat (a - 1))) := by
  simp only [tinyFun]
  rw [Fir.eval_bind_prim, Fir.evalRhs_prim, tiny_args]
  simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
  rw [tiny_prim]
  simp only [Sem.Result.bind_ok]
  rw [Fir.eval_ret]
  rfl

/-- The body, instrumented: `natSub` has no entry, so it is the plain primitive. -/
theorem tiny_body_instr (a k : Nat) :
    Instr.eval (slowHook tinyUnit) tinyUnit.prog k (bindAll .leaf [0] [.lit (.nat a)]) []
      tinyFun.body = .ok (.lit (.nat (a - 1))) := by
  simp only [tinyFun]
  rw [Instr.eval_bindPrim]
  have hh : slowHook tinyUnit .natSub [.lit (.nat a), .lit (.nat 1)] = none := by
    unfold slowHook
    simp only [natArgs, Option.map_some]
    split <;> rfl
  have hp : Instr.primStep (slowHook tinyUnit) tinyUnit.prog k .natSub
      [.lit (.nat a), .lit (.nat 1)] = .ok (.lit (.nat (a - 1))) := by
    unfold Instr.primStep
    rw [hh]
    exact tiny_prim a
  rw [tiny_args]
  simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
  rw [hp]
  simp only [Sem.Result.bind_ok]
  rw [Instr.eval_ret]
  rfl

theorem tiny_run (a k : Nat) :
    Fir.run tinyUnit.prog (k + 1) 0 [.lit (.nat a)] = .ok (.lit (.nat (a - 1))) := by
  rw [Fir.run_eq, Fir.evalCall_of _ _ tiny_fun?]
  unfold Fir.callFun
  have hl : [Val.lit (.nat a)].length = tinyFun.params.length := rfl
  rw [ite_eq_left hl]
  exact tiny_body a k

theorem tiny_run_zero (a : Nat) : Fir.run tinyUnit.prog 0 0 [.lit (.nat a)] = .timeout := by
  rw [Fir.run_eq, Fir.evalCall_of _ _ tiny_fun?]
  unfold Fir.callFun
  have hl : [Val.lit (.nat a)].length = tinyFun.params.length := rfl
  rw [ite_eq_left hl]
  rfl

/-- `natPred`'s meaning on one literal. -/
theorem tiny_sem {ns : List Nat} {r : Src.PrimResult} (h : Lam.Prim.natPred.sem ns = some r) :
    ∃ a, ns = [a] ∧ r = .nat (a - 1) := by
  match ns, h with
  | [a], h =>
    refine ⟨a, rfl, ?_⟩
    simp only [Lam.Prim.sem, Option.some.injEq] at h
    rw [← h]
    rfl

/-- **`NatLib.Spec` holds of the tiny unit.** -/
theorem tiny_spec : NatLib.Spec tinyUnit := by
  intro op g ns r he hr
  obtain ⟨rfl, rfl⟩ := tiny_entry he
  obtain ⟨a, rfl, rfl⟩ := tiny_sem hr
  refine ⟨fun k v hv => ?_, fun k hw => ?_⟩
  · cases k with
    | zero => rw [show natArgsOf [a] = [.lit (.nat a)] from rfl, tiny_run_zero] at hv; cases hv
    | succ k =>
      rw [show natArgsOf [a] = [.lit (.nat a)] from rfl, tiny_run] at hv
      cases hv
      rfl
  · cases k with
    | zero => rw [show natArgsOf [a] = [.lit (.nat a)] from rfl, tiny_run_zero] at hw; exact hw
    | succ k => rw [show natArgsOf [a] = [.lit (.nat a)] from rfl, tiny_run] at hw; exact hw

/-- **`NatLib.TotalBig` holds of the tiny unit.** -/
theorem tiny_totalBig : NatLib.TotalBig tinyUnit := by
  intro op g ns r he hr
  obtain ⟨rfl, rfl⟩ := tiny_entry he
  obtain ⟨a, rfl, rfl⟩ := tiny_sem hr
  refine ⟨1, .lit (.nat (a - 1)), ?_⟩
  show Instr.evalCall (slowHook tinyUnit) tinyUnit.prog 1 0 [.lit (.nat a)] = _
  rw [Instr.evalCall_eq, tiny_fun?]
  simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
  unfold Instr.callFun
  have hl : [Val.lit (.nat a)].length = tinyFun.params.length := rfl
  rw [ite_eq_left hl]
  exact tiny_body_instr a 0

end IxCCTests.Link.Tiny
