import IxCC.Own.Plain.Auto
import IxCC.Own.Plain.Proof.Owned.DeepSimulation
import IxCC.Own.Plain.Proof.Language
import IxCC.Own.Plain.Proof.Retained

/-! # Soundness & Reclamation Bridges for `Own.Plain.checkOwnedAuto` (O2 Live Wiring) -/

set_option autoImplicit false

namespace IxCC.Own.Plain
open IxCC.Sem (Result ClockMono Obs Lang Sim Forall2)
open IxCC.Own.Rc (Balance HeapOk dropAll)

theorem checkOwnedAuto_of_checkOwnedJ {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {natCells : Bool}
    (h : checkOwnedJ F candidate borrows uniqs natCells
      (ownSigs F candidate borrows uniqs natCells) = true) :
    checkOwnedAuto F candidate borrows uniqs natCells = true := by
  simp [checkOwnedAuto, h]

theorem checkOwnedAuto_of_checkOwned {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {natCells : Bool}
    (h : checkOwned F candidate borrows uniqs natCells = true) :
    checkOwnedAuto F candidate borrows uniqs natCells = true :=
  checkOwnedAuto_of_checkOwnedJ (checkOwnedJ_ownSigs_of_checkOwned h)

theorem checkOwnedAuto_arr_iff {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {natCells : Bool}
    (harr : firHasArrPrim F = true) :
    checkOwnedAuto F candidate borrows uniqs natCells =
      checkOwnedJ F candidate borrows uniqs natCells
        (ownSigs F candidate borrows uniqs natCells) := by
  unfold checkOwnedAuto
  cases checkOwnedJ F candidate borrows uniqs natCells
      (ownSigs F candidate borrows uniqs natCells) <;>
    simp [harr]

theorem checkOwnedAuto_cases {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {natCells : Bool}
    (h : checkOwnedAuto F candidate borrows uniqs natCells = true) :
    checkOwnedJ F candidate borrows uniqs natCells (ownSigs F candidate borrows uniqs natCells) =
        true ∨
      (firHasArrPrim F = false ∧ programDomain F = true ∧
        let (duns, jUniqsMap, jDunsMap) := inferDeepAuto F candidate borrows uniqs natCells
        checkDeepOwned F candidate borrows uniqs duns jUniqsMap jDunsMap natCells = true) := by
  unfold checkOwnedAuto at h
  cases hc : checkOwnedJ F candidate borrows uniqs natCells
      (ownSigs F candidate borrows uniqs natCells) with
  | true => exact Or.inl rfl
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    cases ha : firHasArrPrim F with
    | true => simp [ha] at h
    | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      exact Or.inr ⟨rfl, h.1, h.2⟩

theorem checkContractOwnedAuto_of_checkContractOwned {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {natCells : Bool}
    (h : checkContractOwned F candidate borrows uniqs natCells = true) :
    checkContractOwnedAuto F candidate borrows uniqs natCells = true := by
  simp [checkContractOwnedAuto, checkContractOwnedJ_ownSigs_of_checkContractOwned h]

theorem checkOwnedAuto_contract {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {natCells : Bool}
    (h : checkOwnedAuto F candidate borrows uniqs natCells = true) :
    checkContractOwnedAuto F candidate borrows uniqs natCells = true := by
  rcases checkOwnedAuto_cases h with hs | ⟨hfree, _, hd⟩
  · simp [checkContractOwnedAuto, checkOwnedJ_contract hs]
  · unfold checkContractOwnedAuto
    cases hc : checkContractOwnedJ F candidate borrows uniqs natCells
        (ownSigs F candidate borrows uniqs natCells) with
    | true => simp
    | false => simp [hfree, hd]

/-- **End-to-end refinement for `checkOwnedAuto`** at any exported entry point. -/
theorem checkOwnedAuto_export_refines {nc : Bool} {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (checked : checkOwnedAuto F candidate borrows uniqs nc = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports) {H : Heap nc} {external : Nat → Nat}
    {vs : List RVal} {ws : List Fir.Val} (hd : Forall2 (Proof.Den H) vs ws)
    (hb : Balance H external vs) :
    ResultRel H external (Fir.evalCall F k f ws)
      (evalCall { source := F, bodies := candidate, borrows, uniqs } k f vs H) := by
  rcases checkOwnedAuto_cases checked with hs | ⟨_, _, hd'⟩
  · exact checkOwnedJ_export_refines hs k hf hexp hd hb
  · exact checkDeepOwned_export_refines hd' k hf hexp hd hb

/-- **End-to-end heap reclamation for `checkOwnedAuto`** at any exported entry point. -/
theorem checkOwnedAuto_export_reclaims {nc : Bool} {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (checked : checkOwnedAuto F candidate borrows uniqs nc = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports) {H : Heap nc}
    {vs : List RVal} {ws : List Fir.Val} (hd : Forall2 (Proof.Den H) vs ws)
    (hb : Balance H (fun _ => 0) vs) (hh : HeapOk H) {w : Fir.Val}
    (source : Fir.evalCall F k f ws = .ok w) :
    ∃ v after released,
      evalCall { source := F, bodies := candidate, borrows, uniqs } k f vs H = .ok (v, after) ∧
      Proof.Den after v w ∧ dropAll after [v] = some released ∧
      ∀ l, l < released.size → released.cell? l = some .dead := by
  rcases checkOwnedAuto_cases checked with hs | ⟨_, _, hd'⟩
  · exact checkOwnedJ_export_reclaims hs k hf hexp hd hb hh source
  · exact checkDeepOwned_export_reclaims hd' k hf hexp hd hb hh source

/-- Exported numeric-entry simulation for `checkOwnedAuto` (`Fir.run` to `Own.Plain.run`). -/
theorem checkOwnedAuto_call_sim {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (checked : checkOwnedAuto F candidate borrows uniqs = true)
    {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports) (ns : List Nat) :
    Sim (fun w p => Proof.Den p.2 p.1 w) id
      (fun k => Fir.run F k f (Fir.litArgs ns))
      (fun k => run { source := F, bodies := candidate } k f (litArgs ns) {}) :=
  export_call_sim fun k =>
    checkOwnedAuto_export_refines checked k hf hexp (dens_lits {} ns) (balance_lits_empty ns)

/-- Retained observations for any map `checkOwnedAuto` accepts. -/
theorem checkOwnedAuto_retained {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (checked : checkOwnedAuto F candidate borrows uniqs = true)
    (exports : ∀ f, f ∈ F.exports → f < F.size) :
    ∀ i, Sim (fun w p => Proof.Den p.2 p.1 w) id
      (Fir.firRun F i) (plainRun { source := F, bodies := candidate } i) :=
  export_retained (fun k _ hf hexp ns =>
    checkOwnedAuto_export_refines checked k hf hexp (dens_lits {} ns) (balance_lits_empty ns))
    exports

/-- Language refinement for any map `checkOwnedAuto` accepts. -/
theorem checkOwnedAuto_refines_lang {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (checked : checkOwnedAuto F candidate borrows uniqs = true)
    (exports : ∀ f, f ∈ F.exports → f < F.size) :
    Sem.Refines F ({ source := F, bodies := candidate } : Program) :=
  Sem.Refines.of_sim (R := fun w p => Proof.Den p.2 p.1 w)
    (fun _ _ h => (obsV_den h).symm)
    fun i => ⟨id, checkOwnedAuto_retained checked exports i⟩

end IxCC.Own.Plain
