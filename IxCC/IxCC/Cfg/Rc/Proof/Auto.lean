import IxCC.Cfg.Rc.Auto
import IxCC.Own.Plain.Proof.Auto
import IxCC.Cfg.Rc.Proof.Check
import IxCC.Cfg.Rc.Proof.Scoped

/-! # Proof bridges for `Cfg.Rc.Auto`

`checkProgramAuto` and `checkScopedProgramAuto` are `checkProgram` and `checkScopedProgram`
(the ownership gate is `checkOwnedJ` at `ownSigs` in both), and `Public.lowerUnifiedAuto` is
`ArrayPublic.lower`. -/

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

theorem Public.usesArrLowering_eq_true (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) :
    Public.usesArrLowering F bodies borrows uniqs = true := rfl

theorem Public.lowerUnifiedAuto_eq (config : Rt.Config) (F : Fir.Program)
    (bodies : Src.NatMap Own.Plain.Code) (P : Program) (borrows : Own.Plain.BorrowSigs)
    (uniqs : Own.Plain.UniqSigs) (ll : Rt.Rc.Array.ListLayout) :
    Public.lowerUnifiedAuto config F bodies P borrows uniqs ll =
      ArrayPublic.lower config F bodies P borrows uniqs ll := rfl

end IxCC.Cfg.Rc
