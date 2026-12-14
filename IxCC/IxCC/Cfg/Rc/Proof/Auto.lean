import IxCC.Cfg.Rc.Auto
import IxCC.Own.Plain.Proof.Auto
import IxCC.Cfg.Rc.Proof.Check
import IxCC.Cfg.Rc.Proof.Scoped
import IxCC.Lir.Proof.Gc

/-! # Proof bridges for `Cfg.Rc.Auto`

`checkProgramAuto` and `checkScopedProgramAuto` are `checkProgram` and `checkScopedProgram`
(the ownership gate is `checkOwnedJ` at `ownSigs` in both). `Public.lowerUnifiedAuto` is
`ArrayPublic.lower` followed by `Public.Lowered.stub`, which keeps every `.sysvExport` function
and evaluates exactly like the unstubbed program from it (`Lowered.stub_eval_sysvExport`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc

theorem checkProgramAuto_eq (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (candidate : Program) (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) :
    checkProgramAuto F bodies candidate borrows uniqs =
      checkProgram F bodies candidate borrows uniqs := rfl

theorem checkScopedProgramAuto_eq (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) :
    checkScopedProgramAuto F bodies P borrows uniqs =
      checkScopedProgram F bodies P borrows uniqs := rfl

theorem checkProgramAuto_parts {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {candidate : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (h : checkProgramAuto F bodies candidate borrows uniqs = true) :
    Own.Plain.checkOwnedAuto F bodies borrows uniqs = true ∧
      generate F bodies candidate.raw = some candidate := by
  simp only [checkProgramAuto, Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  cases hg : generate F bodies candidate.raw with
  | none => simp [hg] at h
  | some expected =>
    have eq : expected = candidate := (programEq_iff ..).mp (by simpa [hg] using h.2)
    rw [eq]

theorem checkScopedProgramAuto_parts {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (h : checkScopedProgramAuto F bodies P borrows uniqs = true) :
    checkProgramAuto F bodies P borrows uniqs = true ∧ programNames F bodies = true := by
  simp only [checkScopedProgramAuto, Bool.and_eq_true] at h
  exact h.1

theorem checkScopedProgramAuto_generate {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (h : checkScopedProgramAuto F bodies P borrows uniqs = true) :
    generate F bodies P.raw = some P :=
  (checkProgramAuto_parts (checkScopedProgramAuto_parts h).1).2

theorem checkScopedProgramAuto_dense {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (h : checkScopedProgramAuto F bodies P borrows uniqs = true)
    {f : Nat} {fd : Fir.Fun} (lookup : F.fun? f = some fd) : f < F.size := by
  simp only [checkScopedProgramAuto, Bool.and_eq_true] at h
  exact of_decide_eq_true ((List.all_eq_true.mp h.2) (f, fd) (Src.NatMap.mem_toList lookup))

theorem Public.lowerUnifiedAuto_eq (config : Rt.Config) (F : Fir.Program)
    (bodies : Src.NatMap Own.Plain.Code) (P : Program) (borrows : Own.Plain.BorrowSigs)
    (uniqs : Own.Plain.UniqSigs) (ll : Rt.Rc.Array.ListLayout) :
    Public.lowerUnifiedAuto config F bodies P borrows uniqs ll =
      (ArrayPublic.lower config F bodies P borrows uniqs ll).map
        (Public.Lowered.stub F ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩) := rfl

/-- An accepted `lowerUnifiedAuto` is the stub of an accepted `ArrayPublic.lower`. -/
theorem Public.lowerUnifiedAuto_ok {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {ll : Rt.Rc.Array.ListLayout} {lowered : Public.Lowered}
    (h : Public.lowerUnifiedAuto config F bodies P borrows uniqs ll = .ok lowered) :
    ∃ original, ArrayPublic.lower config F bodies P borrows uniqs ll = .ok original ∧
      lowered = original.stub F ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩ := by
  unfold Public.lowerUnifiedAuto at h
  cases hL : ArrayPublic.lower config F bodies P borrows uniqs ll with
  | error e => simp [hL, Except.map] at h
  | ok original =>
      simp only [hL, Except.map, Except.ok.injEq] at h
      exact ⟨original, rfl, h.symm⟩

namespace Public

variable {F : Fir.Program} {l : Native.Layout} {L : Lowered}

@[simp] theorem Lowered.stub_drop : (L.stub F l).drop = L.drop := rfl

@[simp] theorem Lowered.stub_init : (L.stub F l).runtime.init = L.runtime.init := rfl

@[simp] theorem Lowered.stub_roots : (L.stub F l).runtime.roots = L.runtime.roots := rfl

@[simp] theorem Lowered.stub_size :
    (L.stub F l).runtime.program.funcs.size = L.runtime.program.funcs.size :=
  Lir.Gc.stubUnreachable_size _ _

/-- A `.sysvExport` function is kept by the stub pass. -/
theorem Lowered.stub_get_sysvExport {g : Lir.FunId} {G : Lir.Func} {sym : String}
    (hG : L.runtime.program.funcs[g]? = some G) (hc : G.conv = .sysvExport sym) :
    (L.stub F l).runtime.program.funcs[g]? = some G := by
  show (Lir.Gc.stubUnreachable (stubRoots F l L.runtime.program) L.runtime.program).funcs[g]? =
    some G
  rw [Lir.Gc.stubUnreachable_get_of_reached
    (by unfold stubRoots; exact Lir.Gc.reached_of_sysvExport hG hc)]
  exact hG

/-- Evaluation from a `.sysvExport` function is unchanged by the stub pass. -/
theorem Lowered.stub_eval_sysvExport {g : Lir.FunId} {G : Lir.Func} {sym : String}
    (hG : L.runtime.program.funcs[g]? = some G) (hc : G.conv = .sysvExport sym)
    (k : Nat) (args : List Lir.Word) (mem : X86.Memory) (ctx : Lir.Word) :
    Lir.eval { (L.stub F l).runtime.program with main := g } k args mem ctx =
      Lir.eval { L.runtime.program with main := g } k args mem ctx :=
  Lir.Gc.eval_stubUnreachable
    (fun _ => by unfold stubRoots; exact Lir.Gc.reached_of_sysvExport hG hc) k args mem ctx

/-- For a program with array primitives, evaluation from the boxed `Array.ofList` wrapper (the
`--stdin` entry's callee) is unchanged by the stub pass. -/
theorem Lowered.stub_eval_ofList (harr : F.hasArrPrim = true)
    (k : Nat) (args : List Lir.Word) (mem : X86.Memory) (ctx : Lir.Word) :
    Lir.eval { (L.stub F l).runtime.program with main := ArrayNative.arrOpWrapperId l 10 }
        k args mem ctx =
      Lir.eval { L.runtime.program with main := ArrayNative.arrOpWrapperId l 10 }
        k args mem ctx :=
  Lir.Gc.eval_stubUnreachable
    (fun hlt => by
      unfold stubRoots
      simp only [harr, ↓reduceIte]
      exact Lir.Gc.reached_of_extra List.mem_cons_self hlt) k args mem ctx

end Public

end IxCC.Cfg.Rc
