import IxCC.Cfg.Rc.Proof.Owned.Admission
import IxCC.Own.Plain.Proof.Owned.Inversion

/-! # The program gate in the big-`Nat` mode's index (lane N, R-2b-1)

`checkProgram`/`checkScopedProgram` (the compiled gate every verifier runs) call the ownership
checker in the default mode. The machine-level proofs of the big mode need the gate with the
checker in the mode (`Own.Plain.checkOwnedJ … nc (ownSigs … nc)`): `checkProgramN nc`,
`checkScopedProgramN nc` (`Check.lean`, `Scoped.lean`), today's text with the mode passed to the
checker, and today's gate at `false` (`checkScopedProgramN_false`, by `rfl`). No verifier runs them
at `true`: the compiled gate stays at `false` until a verifier accepts the big mode's tag.

Every fact the gate gives besides the checker's is mode-free (`generate`, `programNames`,
`sourceDense`): `checkScopedProgramN_parts`, `checkProgramN_generate`, `checkScopedProgramN_dense`;
the checker's parts in the mode: `checkScopedProgramN_ownedParts`. -/

set_option autoImplicit false
namespace IxCC.Cfg.Rc

variable {nc : Bool} {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}

/-- In the default mode the gate is today's. -/
theorem checkProgramN_false :
    checkProgramN false F bodies P borrows uniqs = checkProgram F bodies P borrows uniqs := rfl

/-- In the default mode the scoped gate is today's. -/
theorem checkScopedProgramN_false :
    checkScopedProgramN false F bodies P borrows uniqs =
      checkScopedProgram F bodies P borrows uniqs := rfl

theorem checkProgramN_parts (h : checkProgramN nc F bodies P borrows uniqs = true) :
    Own.Plain.checkOwnedJ F bodies borrows uniqs nc (Own.Plain.ownSigs F bodies borrows uniqs nc) = true ∧
      generate F bodies P.raw = some P := by
  simp only [checkProgramN, Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  cases hg : generate F bodies P.raw with
  | none => simp [hg] at h
  | some expected =>
    have eq : expected = P := (programEq_iff ..).mp (by simpa [hg] using h.2.2)
    rw [eq]

theorem checkScopedProgramN_parts (h : checkScopedProgramN nc F bodies P borrows uniqs = true) :
    checkProgramN nc F bodies P borrows uniqs = true ∧ programNames F bodies = true := by
  simp only [checkScopedProgramN, Bool.and_eq_true] at h
  exact h.1

/-- The scoped gate generates the program, in either mode. -/
theorem checkScopedProgramN_generate (h : checkScopedProgramN nc F bodies P borrows uniqs = true) :
    generate F bodies P.raw = some P :=
  (checkProgramN_parts (checkScopedProgramN_parts h).1).2

/-- `checked_source_dense`, in either mode. -/
theorem checkScopedProgramN_dense (h : checkScopedProgramN nc F bodies P borrows uniqs = true)
    {f : Nat} {fd : Fir.Fun} (lookup : F.fun? f = some fd) : f < F.size := by
  simp only [checkScopedProgramN, Bool.and_eq_true] at h
  exact of_decide_eq_true ((List.all_eq_true.mp h.2) (f, fd) (Src.NatMap.mem_toList lookup))

/-- `checkScopedProgram_ownedParts`, in either mode: the checker's parts in the gate's mode. -/
theorem checkScopedProgramN_ownedParts (h : checkScopedProgramN nc F bodies P borrows uniqs = true) :
    Own.Plain.programDomain F = true ∧ Own.Plain.checkBoolPins F = true ∧
      Own.Plain.BodiesCheckedS F bodies borrows uniqs nc (Own.Plain.ownSigs F bodies borrows uniqs nc) ∧
      Own.Plain.borrowsValid F borrows = true ∧ Own.Plain.uniqsValid F borrows uniqs = true := by
  obtain ⟨d, p, b, bv, uv, _⟩ :=
    Own.Plain.checkOwnedJ_parts (checkProgramN_parts (checkScopedProgramN_parts h).1).1
  exact ⟨d, p, b, bv, uv⟩

/-- `checked_names_full`, in either mode (the names are mode-free). -/
theorem checked_names_fullN {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {nc : Bool} (h : checkScopedProgramN nc F bodies P borrows uniqs = true)
    {f : Nat} (hf : f < F.size) {fd : Fir.Fun} {body : Own.Plain.Code}
    (source : F.fun? f = some fd) (code : bodies.get? f = some body) :
    ∃ lo, (∀ p ∈ fd.params.map (·.1), p < lo) ∧ lo ≤ fd.vars ∧
      names lo body = true ∧ varsBelow fd.vars body = true ∧
      reuseCtorsOk F.ctors body = true := by
  obtain ⟨hn, hp, hv, hr⟩ := programNames_parts (checkScopedProgramN_parts h).2 hf source code
  refine ⟨paramBound 0 (fd.params.map (·.1)), fun _ member => paramBound_mem 0 member, ?_, hn, hv, hr⟩
  apply paramBound_le (Nat.zero_le _)
  intro x hx
  obtain ⟨p, hmem, rfl⟩ := List.mem_map.mp hx
  exact of_decide_eq_true ((List.all_eq_true.mp hp) p hmem)

/-- In the big-`Nat` mode the gate refuses a body that builds a constructor cell with a `Nat`
key. -/
theorem checkProgramN_noNatCtor (h : checkProgramN true F bodies P borrows uniqs = true) :
    noNatCtor F bodies = true := by
  simp only [checkProgramN, Bool.and_eq_true] at h
  simpa using h.2.1

theorem checkScopedProgramN_noNatCtor
    (h : checkScopedProgramN true F bodies P borrows uniqs = true) : noNatCtor F bodies = true :=
  checkProgramN_noNatCtor (checkScopedProgramN_parts h).1

/-- Under `noNatCtor` every body builds no constructor cell with a `Nat` key. -/
theorem noNatCtor_body (h : noNatCtor F bodies = true) {f : Nat} {body : Own.Plain.Code}
    (code : bodies.get? f = some body) : codeNoNatCtor F.known body = true :=
  ((Bool.and_eq_true _ _).mp
    ((List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp h).2) (f, body)
      (Src.NatMap.mem_toList code))).1

/-- Under `noNatCtor` every non-tail call of a body targets a function of the program. -/
theorem noNatCtor_callsBelow (h : noNatCtor F bodies = true) {f : Nat} {body : Own.Plain.Code}
    (code : bodies.get? f = some body) : codeCallsBelow F.size body = true :=
  ((Bool.and_eq_true _ _).mp
    ((List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp h).2) (f, body)
      (Src.NatMap.mem_toList code))).2

/-- Under `noNatCtor`, `Nat.succ`'s key is neither the key of an array or natural cell (`.arr`)
nor `List.cons`'s. -/
theorem noNatCtor_succKey (h : noNatCtor F bodies = true) {k : Key.CtorKey}
    (hs : F.known.natSucc = some k) : k ≠ .arr ∧ F.known.listCons ≠ some k := by
  have h1 := (Bool.and_eq_true _ _ |>.mp h).1
  rw [hs] at h1
  simpa [bne_iff_ne, Bool.and_eq_true] using h1

/-- A binding other than a primitive and, in the big-`Nat` mode, the field of a `Nat.succ`
(`hs`, which holds of every binding in the default mode): the checker's step is `bindCtx` (the
mode changes only a primitive's signature, `bindStep`, and that projection's step,
`bindStepN`). -/
theorem checkCode_bindN {Δ : Own.Plain.JCtx} {Γ : Own.Plain.Ctx} {x : Fir.Var} {r : Fir.Rhs}
    {k : Own.Plain.Code} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {retUniq : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : Own.Plain.JUniq}
    {allowUniqReset natCells : Bool}
    (h : Own.Plain.checkCode Δ Γ (.bind x r k) borrows uniqs retUniq ctors known jUniqs
      allowUniqReset natCells = .ok ())
    (hr : ∀ op args, r ≠ .prim op args)
    (hs : Own.Plain.succProj natCells known.natSucc r = none) :
    ∃ Γ', Own.Plain.bindCtx Γ x r borrows uniqs ctors = .ok Γ' ∧
      Own.Plain.checkCode Δ Γ' k borrows uniqs retUniq ctors known jUniqs allowUniqReset
        natCells = .ok () := by
  obtain ⟨Γ', hb, hk⟩ := Own.Plain.checkCode_bindStep_of_none h hs
  refine ⟨Γ', ?_, hk⟩
  cases r with
  | prim op args => exact absurd rfl (hr op args)
  | _ => exact hb

/-- **A program the scoped gate accepts in mode `nc` refines Fir at every exported root**, its
ownership map run on a heap of the mode (`Own.Heap nc`): the checker's part of the gate
(`checkOwnedJ … nc (ownSigs … nc)`) and `Own.Plain.checkOwnedJ_export_refines`. At `true` this is
the statement a counted-cell candidate needs from the gate. -/
theorem checkScopedProgramN_export_refines
    (h : checkScopedProgramN nc F bodies P borrows uniqs = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports) {H : Own.Heap nc}
    {external : Nat → Nat} {vs : List Own.RVal} {ws : List Fir.Val}
    (hd : Sem.Forall2 (Own.Proof.Den H) vs ws) (hb : Own.Rc.Balance H external vs) :
    Own.Plain.ResultRel H external (Fir.evalCall F k f ws)
      (Own.Plain.evalCall { source := F, bodies, borrows, uniqs } k f vs H) :=
  Own.Plain.checkOwnedJ_export_refines (checkProgramN_parts (checkScopedProgramN_parts h).1).1
    k hf hexp hd hb

/-- **A program the scoped gate accepts in mode `nc` reclaims its heap at every exported root**:
with no external owner and an ordered heap of the mode, the call succeeds where Fir does, and
releasing its result frees every cell (`Own.Plain.checkOwnedJ_export_reclaims`). -/
theorem checkScopedProgramN_export_reclaims
    (h : checkScopedProgramN nc F bodies P borrows uniqs = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports) {H : Own.Heap nc}
    {vs : List Own.RVal} {ws : List Fir.Val}
    (hd : Sem.Forall2 (Own.Proof.Den H) vs ws) (hb : Own.Rc.Balance H (fun _ => 0) vs)
    (hh : Own.Rc.HeapOk H) {w : Fir.Val} (source : Fir.evalCall F k f ws = .ok w) :
    ∃ v after released,
      Own.Plain.evalCall { source := F, bodies, borrows, uniqs } k f vs H = .ok (v, after) ∧
      Own.Proof.Den after v w ∧ Own.Rc.dropAll after [v] = some released ∧
      ∀ l, l < released.size → released.cell? l = some .dead :=
  Own.Plain.checkOwnedJ_export_reclaims (checkProgramN_parts (checkScopedProgramN_parts h).1).1
    k hf hexp hd hb hh source

end IxCC.Cfg.Rc
