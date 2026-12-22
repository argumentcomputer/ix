import IxCC.Xv.Alloc.Check
import IxCC.Xv.Validate.Proof.Program
import IxCC.Xv.Validate.Proof.Traced

/-!
# Soundness of `Xv.Alloc.checkAlloc`

Proves exact equivalence between the readable forward certificate validator
`checkAlloc` and `Xv.Validate.func` (via `Validate.checkBlock_eq_list`),
yielding:

- `checkAlloc_ok_imp_validate_ok`: accepted certificates pass `Validate.func`
- `checkAlloc_ok_iff_validate_ok`: exact acceptance equivalence
- `checkAlloc_func_ok`: structural `Validate.FuncOk` invariants
- `checkAllocRun_ok_imp_validate_run_ok`: whole-program bridge to `Validate.run`
- `checkAlloc_eval_eq`, `checkAlloc_sim`, `checkAlloc_sound`,
  `checkAlloc_sound_traced`: semantic soundness via `Validate.program_sound`.

Verified with standard axioms only (`#guard_msgs in #print axioms`).
-/

set_option autoImplicit false

namespace IxCC.Xv.Alloc

open IxCC.Lir (VReg Word)
open IxCC.Xv

theorem checkBody_eq_walkBody (c : Validate.Ctx) :
    ∀ (a : Validate.AState) (insts : List (Inst VReg)) (lss : List (List Loc))
      (es : List (Nat × Edit)) (i : Nat),
      checkBody c a insts lss es i = Validate.walkBody c a insts lss es i
  | _, [], [], _, _ => rfl
  | a, inst :: insts, ls :: lss, es, i => by
      simp only [checkBody, Validate.walkBody, checkMoves, checkInst]
      cases takeAt i es with
      | mk now later =>
        simp only [bind, Except.bind]
        cases (Validate.stepEdits c a now).mapError (i, ·) with
        | error _ => rfl
        | ok a₁ =>
          dsimp only
          cases (Validate.stepInst c a₁ inst ls).mapError (i, ·) with
          | error _ => rfl
          | ok a₂ => exact checkBody_eq_walkBody c a₂ insts lss later (i + 1)
  | _, [], _ :: _, _, _ => rfl
  | _, _ :: _, [], _, _ => rfl

theorem checkBlock_eq_list (c : Validate.Ctx) (info : Validate.BlockInfo)
    (b : Block VReg) (o : BlockOut) :
    checkBlock c info b o = Validate.checkBlockList c info b o := by
  have hbody : checkBody = Validate.walkBody := by
    funext c' a insts lss es i
    exact checkBody_eq_walkBody c' a insts lss es i
  unfold checkBlock Validate.checkBlockList
  rw [hbody]
  simp only [checkMoves, checkTerm, checkEdgeTransfer]
  rfl

theorem checkBlock_eq_validate (c : Validate.Ctx) (info : Validate.BlockInfo)
    (b : Block VReg) (o : BlockOut) :
    checkBlock c info b o = Validate.checkBlock c info b o := by
  rw [checkBlock_eq_list, ← Validate.checkBlock_eq_list]

theorem checkBlocks_eq_validate (c : Validate.Ctx) (fi : Nat) (info : Validate.BlockInfo) :
    ∀ (bs : List (Block VReg)) (os : List BlockOut) (l : Nat),
      checkBlocks c fi info bs os l = Validate.checkBlocks c fi info bs os l
  | [], [], _ => rfl
  | b :: bs, o :: os, l => by
      simp only [checkBlocks, Validate.checkBlocks, checkBlock_eq_validate]
      cases Validate.checkBlock c info b o with
      | error _ => rfl
      | ok _ => exact checkBlocks_eq_validate c fi info bs os (l + 1)
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl

theorem checkAlloc_eq_validate (env : Xl.Env) (fi : Nat) (f : Func VReg) (o : Output) :
    checkAlloc env fi f o = Validate.func env fi f o := by
  unfold checkAlloc Validate.func
  cases o.blocks with
  | nil => simp [checkBlocks_eq_validate]
  | cons o0 rest => simp [checkBlocks_eq_validate]

/-- Accepted `checkAlloc` certificates are accepted by `Validate.func`. -/
theorem checkAlloc_ok_imp_validate_ok {env : Xl.Env} {fi : Nat} {f : Func VReg} {o : Output}
    (h : checkAlloc env fi f o = .ok ()) : Validate.func env fi f o = .ok () := by
  rwa [← checkAlloc_eq_validate]

theorem checkAlloc_ok_iff_validate_ok (env : Xl.Env) (fi : Nat) (f : Func VReg) (o : Output) :
    checkAlloc env fi f o = .ok () ↔ Validate.func env fi f o = .ok () := by
  rw [checkAlloc_eq_validate]

theorem checkAlloc_func_ok {env : Xl.Env} {fi : Nat} {f : Func VReg} {o : Output}
    (h : checkAlloc env fi f o = .ok ()) : Validate.FuncOk env f o :=
  Validate.func_ok (checkAlloc_ok_imp_validate_ok h)

private theorem checkAllocProgram_go_eq_validate (env : Xl.Env) :
    ∀ (fs : List (Func VReg)) (os : List Output) (i : Nat),
      checkAllocProgram.go env fs os i = Validate.program.go env fs os i
  | [], [], _ => rfl
  | f :: fs, o :: os, i => by
      simp only [checkAllocProgram.go, Validate.program.go, checkAlloc_eq_validate]
      cases Validate.func env i f o with
      | error _ => rfl
      | ok _ => exact checkAllocProgram_go_eq_validate env fs os (i + 1)
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl

theorem checkAllocProgram_eq_validate (env : Xl.Env) (p : VProgram) (outs : List Output) :
    checkAllocProgram env p outs = Validate.program env p outs :=
  checkAllocProgram_go_eq_validate env p.funcs.toList outs 0

theorem checkAllocProgram_ok_imp_validate_program_ok {env : Xl.Env} {p : VProgram}
    {outs : List Output} (h : checkAllocProgram env p outs = .ok ()) :
    Validate.program env p outs = .ok () := by
  rwa [← checkAllocProgram_eq_validate]

theorem checkAllocRun_eq_validate (env : Xl.Env) (p : VProgram) (outs : List Output) :
    checkAllocRun env p outs = Validate.run env p outs := by
  unfold checkAllocRun Validate.run
  rw [checkAllocProgram_eq_validate]
  rfl

theorem checkAllocRun_ok_imp_validate_run_ok {env : Xl.Env} {p : VProgram}
    {outs : List Output} {q : LProgram} (h : checkAllocRun env p outs = .ok q) :
    Validate.run env p outs = .ok q := by
  rwa [← checkAllocRun_eq_validate]

/-- Per-clock evaluation equality for allocations accepted by `checkAllocRun`. -/
theorem checkAlloc_eval_eq {env : Xl.Env} {p : VProgram} {outs : List Output} {q : LProgram}
    (h : checkAllocRun env p outs = .ok q) {k : Nat} {args : List Word}
    {mem : X86.Memory} {ctx : Word} (hk : Xv.eval p k args mem ctx ≠ .stuck) :
    Xl.eval q env k args mem ctx = Xv.eval p k args mem ctx :=
  Validate.program_eval_eq (checkAllocRun_ok_imp_validate_run_ok h) hk

/-- Whole-program simulation for allocations accepted by `checkAllocRun`. -/
theorem checkAlloc_sim {env : Xl.Env} {p : VProgram} {outs : List Output} {q : LProgram}
    (h : checkAllocRun env p outs = .ok q) (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Xv.eval p k args mem ctx) (fun k => Xl.eval q env k args mem ctx) :=
  Validate.program_sim (checkAllocRun_ok_imp_validate_run_ok h) args mem ctx

/-- End-to-end behavioural refinement soundness of `checkAllocRun` via `Validate.program_sound`. -/
theorem checkAlloc_sound {env : Xl.Env} {p : VProgram} {outs : List Output} {q : LProgram}
    (h : checkAllocRun env p outs = .ok q) (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Behaviour.Refines Eq (Sem.behaviour fun k => Xv.eval p k args mem ctx)
      (Sem.behaviour fun k => Xl.eval q env k args mem ctx) :=
  Validate.program_sound (checkAllocRun_ok_imp_validate_run_ok h) args mem ctx

/-- Traced behavioural refinement soundness of `checkAllocRun`. -/
theorem checkAlloc_sound_traced {env : Xl.Env} {p : VProgram} {outs : List Output} {q : LProgram}
    (h : checkAllocRun env p outs = .ok q) (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.TBehaviour.Refines Eq
      (Sem.tbehaviour fun k => (Sem.Traced.lift (Xv.eval p k args mem ctx) : Sem.Traced Empty _))
      (Sem.tbehaviour fun k => (Sem.Traced.lift (Xl.eval q env k args mem ctx) : Sem.Traced Empty _)) :=
  Validate.program_sound_traced (checkAllocRun_ok_imp_validate_run_ok h) args mem ctx

/-- info: 'IxCC.Xv.Alloc.checkAlloc_ok_imp_validate_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkAlloc_ok_imp_validate_ok

/-- info: 'IxCC.Xv.Alloc.checkAlloc_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkAlloc_sound

end IxCC.Xv.Alloc
