import IxCC.Cfg.Rc.Proof.Check
import IxCC.Cfg.Rc.Proof.Scoped
import IxCC.Own.Plain.Proof.Owned.Program
import IxCC.Own.Plain.Proof.OwnedAccepts

/-! # What the program gate says about the ownership code (heap stage 2)

The gate runs the ownership checker (`Cfg.Rc.checkProgram`'s Boolean is `Own.Plain.checkOwnedJ` at
the signature triple `Own.Plain.ownSigs`):
the source domain, the Boolean pins, and for every numbered function a body in the map that
erases to the source body and that the checker accepts from the function's parameters. -/

set_option autoImplicit false
namespace IxCC.Cfg.Rc

/-- The program gate admits only maps the ownership checker accepts at the signature triple
`ownSigs`. -/
theorem checkScopedProgram_checkOwnedJ {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (h : checkScopedProgram F bodies P borrows uniqs = true) :
    Own.Plain.checkOwnedJ F bodies borrows uniqs false (Own.Plain.ownSigs F bodies borrows uniqs false) =
      true :=
  (checkProgram_parts (checkScopedProgram_parts h).1).1

/-- The program gate admits only maps the inferring ownership checker accepts: `ownSigs` holds
exactly the join masks that checker selects (`checkOwnedJ_ownSigs`). -/
theorem checkScopedProgram_checkOwned {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (h : checkScopedProgram F bodies P borrows uniqs = true) :
    Own.Plain.checkOwned F bodies borrows uniqs = true :=
  Own.Plain.checkOwnedJ_ownSigs.symm.trans (checkScopedProgram_checkOwnedJ h)

/-- The checker's parts, read from the program gate, at the signature triple it validated. -/
theorem checkScopedProgram_ownedParts {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (h : checkScopedProgram F bodies P borrows uniqs = true) :
    Own.Plain.programDomain F = true ∧ Own.Plain.checkBoolPins F = true ∧
      Own.Plain.BodiesCheckedS F bodies borrows uniqs false
        (Own.Plain.ownSigs F bodies borrows uniqs false) ∧
      Own.Plain.borrowsValid F borrows = true ∧ Own.Plain.uniqsValid F borrows uniqs = true := by
  obtain ⟨d, p, b, bv, uv, _⟩ := Own.Plain.checkOwnedJ_parts (checkScopedProgram_checkOwnedJ h)
  exact ⟨d, p, b, bv, uv⟩

/-- **Nothing the program gate admitted before heap stage 2 is refused now.** Before, the gate's
Boolean was `Own.Plain.checkPlainMap` (the canonical placement, recomputed and compared) where
`checkProgram` now runs the ownership checker; the hypothesis is that gate, word for word with the
checker replaced. Proved from canonical acceptance (`checkPlainMap_checkOwned`). -/
theorem checkScopedProgram_owned {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program}
    (h : (Own.Plain.checkPlainMap F bodies &&
      (match generate F bodies with
        | none => false
        | some expected => programEq expected P) &&
      programNames F bodies && sourceDense F) = true) :
    checkScopedProgram F bodies P = true := by
  simp only [checkScopedProgram, checkProgram, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨plain, gen⟩, names⟩, dense⟩ := h
  refine ⟨⟨⟨Own.Plain.checkOwnedJ_ownSigs.trans (Own.Plain.checkPlainMap_checkOwned plain), ?_⟩,
    names⟩, dense⟩
  revert gen
  cases hg : generate F bodies with
  | none => intro h; simp at h
  | some expected =>
    intro equal
    have same : expected = P := (programEq_iff _ _).mp equal
    have empty : P.raw = {} := by rw [← same]; exact generate_raw hg
    simp only [empty, hg]
    exact equal

end IxCC.Cfg.Rc
