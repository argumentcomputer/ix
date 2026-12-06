import IxCC.Cfg.Rc.Proof.Native.SimpleOutcomes
import IxCC.Cfg.Rc.Proof.Owned.Actions
import IxCC.Cfg.Rc.Proof.Physical.AllocationResult
import IxCC.Cfg.Rc.Proof.Physical.CaseResult
import IxCC.Cfg.Rc.Proof.Physical.JumpResult
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarOutcomesN
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ProjectionOutcomes
import IxCC.Cfg.Rc.Proof.Physical.CallResult
import IxCC.Cfg.Rc.Proof.Physical.TailResult
import IxCC.Cfg.Rc.Proof.Physical.ReuseResult
import IxCC.Fir.Proof.Mono

/-! Complete simulation of the actual source evaluator by the physical RC lowering, by induction
on the **Own** code the certificate carries (heap stage 2): any placement of `inc`/`dec` the
ownership checker accepted. The source side runs the code's erasure, so an `inc` or `dec` is a
source stutter, decided by the Own code's size; every other construct decreases the source
measure (the code's size plus the join stack's weight); a call or a charged jump uses the claim at
a smaller source clock. No execution, heap-capacity, or readback premise is added to the checked
admission contract. -/
set_option autoImplicit false
namespace IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar

section
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs}

/-- A binding, by its right-hand side. -/
theorem bind_resultN {natCells : Bool}
    (admission : CodeAdmission F bodies P config pairs functions borrows uniqs natCells)
    (smaller : ∀ k, k < clock → PhysicalAtClock F P config pairs main k borrows bodies uniqs natCells)
    {x : Fir.Var} {rhs : Fir.Rhs} {k : Own.Plain.Code}
    (next : PhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs natCells) :
    PhysicalCode F P config pairs main clock sourceJoins (.bind x rhs k) borrows bodies uniqs natCells := by
  cases rhs with
  | arg arg => exact argument_resultN admission arg next
  | ctor ctor args =>
    by_cases zero : ctor.arity = 0
    · exact fieldless_resultN admission ctor args zero next
    · exact allocation_resultN admission (by omega) next
  | proj y key i => exact projection_resultN admission y key i next
  | prim op args => exact primitive_resultN admission op args next
  | call f args => exact call_resultN admission smaller next

theorem bind_result (admission : CodeAdmission F bodies P config pairs functions borrows uniqs)
    (smaller : ∀ k, k < clock → PhysicalAtClock F P config pairs main k borrows bodies uniqs)
    {x : Fir.Var} {rhs : Fir.Rhs} {k : Own.Plain.Code}
    (next : PhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs) :
    PhysicalCode F P config pairs main clock sourceJoins (.bind x rhs k) borrows bodies uniqs :=
  bind_resultN admission smaller next

end

/-- **The physical simulation's induction over the typing context.** -/
theorem eval_physicalN {natCells : Bool} {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (admission : CodeAdmission F bodies P config pairs functions borrows uniqs natCells) (main clock : Nat)
    (smaller : ∀ next, next < clock → PhysicalAtClock F P config pairs main next borrows bodies uniqs natCells)
    (sourceJoins : List Fir.JEntry) (code : Own.Plain.Code) :
    PhysicalCode F P config pairs main clock sourceJoins code borrows bodies uniqs natCells := by
  match code with
  | .act (.inc x n) k =>
    exact physical_incN admission (eval_physicalN admission main clock smaller sourceJoins k)
  | .act (.dec x) k =>
    exact physical_decN admission (eval_physicalN admission main clock smaller sourceJoins k)
  | .reset s x ctor fields uniq k =>
    exact physical_resetN admission (eval_physicalN admission main clock smaller sourceJoins k)
  | .reuse x s ctor args uniq k =>
    exact physical_reuseN admission (eval_physicalN admission main clock smaller sourceJoins k)
  | .dropSlot s k =>
    exact physical_dropSlotN admission (eval_physicalN admission main clock smaller sourceJoins k)
  | .ensureUnique dst src k =>
    intro H addresses external retUniq priv rslots slotVals jUniqs live Γ Δ sourceEnv ownedEnv
      roots lex ownedJoins sourceFunction function source target memory context base bump limit
      regionBytes slots lists callers sourceLookup before heap
    exfalso
    obtain ⟨_, _, _, _, _, first, _, slotBase, _, _, _, cursor, _⟩ := before.layout
    have head : source.rest = ensureUniqMarker P.base.size dst src ::
        Cfg.Proof.spine (skeleton P.base.size first k F.ctors slotBase) := cursor
    obtain ⟨_, _, hcons, _, _⟩ := before.frame.cursor.next head
    simp [consume, reserved_ensureUniqMarker, isReuseOp_ensureUniqMarker,
      isEnsureUniqOp_ensureUniqMarker, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hcons
  | .bind x rhs k =>
    exact bind_resultN admission smaller
      (eval_physicalN admission main clock smaller sourceJoins k)
  | .jp j params captured rec body cont =>
    apply physical_declareN
    intro sourceEnv
    exact eval_physicalN admission main clock smaller
      ({id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
        isRec := rec} :: sourceJoins) cont
  | .jmp j args =>
    apply jump_resultN admission smaller
    intro entry rest found free body erased
    have := Fir.jump_measure found free
    exact eval_physicalN admission main clock smaller (entry.after rest) body
  | .case x alts dflt =>
    apply case_resultN admission
    intro body smallerBody
    exact eval_physicalN admission main clock smaller sourceJoins body
  | .ret arg => exact physical_returnN admission arg
  | .tcall f args => exact tail_resultN admission smaller
  | .trap => exact physical_trapN admission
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

theorem eval_physical {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (admission : CodeAdmission F bodies P config pairs functions borrows uniqs) (main clock : Nat)
    (smaller : ∀ next, next < clock → PhysicalAtClock F P config pairs main next borrows bodies uniqs)
    (sourceJoins : List Fir.JEntry) (code : Own.Plain.Code) :
    PhysicalCode F P config pairs main clock sourceJoins code borrows bodies uniqs :=
  eval_physicalN admission main clock smaller sourceJoins code

/-- **The physical simulation over the typing context**, at every clock. -/
theorem checked_physicalN {natCells : Bool} {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (admission : CodeAdmission F bodies P config pairs functions borrows uniqs natCells) (main : Nat) :
    ∀ clock, PhysicalAtClock F P config pairs main clock borrows bodies uniqs natCells := by
  intro clock
  induction clock using Nat.strongRecOn with
  | ind clock smaller =>
    exact eval_physicalN admission main clock smaller

theorem checked_physical {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (admission : CodeAdmission F bodies P config pairs functions borrows uniqs) (main : Nat) :
    ∀ clock, PhysicalAtClock F P config pairs main clock borrows bodies uniqs :=
  checked_physicalN admission main


/-- Successful public admission supplies the complete static contract. The
physical statement is derived here, rather than carried in that contract. -/
theorem public_physical {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {config : Rt.Config} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    (accepted : Public.lower config F bodies P borrows uniqs = .ok lowered) :
    ∃ main pairs functions,
      CodeAdmission F bodies P config pairs functions borrows uniqs ∧
      P.base.exports.head? = some main ∧
      ∀ clock, PhysicalAtClock F P config pairs main clock borrows bodies uniqs := by
  obtain ⟨main, pairs, functions, admission, entry⟩ := CodeAdmission.of_public checked accepted
  exact ⟨main, pairs, functions, admission, entry, checked_physical admission main⟩

end IxCC.Cfg.Rc.Native.Spec
