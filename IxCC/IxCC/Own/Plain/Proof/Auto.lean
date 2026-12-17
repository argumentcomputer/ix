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
    checkOwnedAuto F candidate borrows uniqs natCells = true := h

theorem checkOwnedAuto_of_checkOwned {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {natCells : Bool}
    (h : checkOwned F candidate borrows uniqs natCells = true) :
    checkOwnedAuto F candidate borrows uniqs natCells = true :=
  checkOwnedAuto_of_checkOwnedJ (checkOwnedJ_ownSigs_of_checkOwned h)

theorem checkOwnedAuto_arr_iff {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {natCells : Bool}
    (_harr : firHasArrPrim F = true) :
    checkOwnedAuto F candidate borrows uniqs natCells =
      checkOwnedJ F candidate borrows uniqs natCells
        (ownSigs F candidate borrows uniqs natCells) := rfl

theorem checkOwnedAuto_cases {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {natCells : Bool}
    (h : checkOwnedAuto F candidate borrows uniqs natCells = true) :
    checkOwnedJ F candidate borrows uniqs natCells (ownSigs F candidate borrows uniqs natCells) =
        true ∨
      (firHasArrPrim F = false ∧ programDomain F = true ∧
        let (duns, jUniqsMap, jDunsMap) := inferDeepAuto F candidate borrows uniqs natCells
        checkDeepOwned F candidate borrows uniqs duns jUniqsMap jDunsMap natCells = true) :=
  Or.inl h

theorem checkContractOwnedAuto_of_checkContractOwned {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {natCells : Bool}
    (h : checkContractOwned F candidate borrows uniqs natCells = true) :
    checkContractOwnedAuto F candidate borrows uniqs natCells = true :=
  checkContractOwnedJ_ownSigs_of_checkContractOwned h

theorem checkOwnedAuto_contract {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {natCells : Bool}
    (h : checkOwnedAuto F candidate borrows uniqs natCells = true) :
    checkContractOwnedAuto F candidate borrows uniqs natCells = true :=
  checkOwnedJ_contract h

/-- **End-to-end refinement for `checkOwnedAuto`** at any exported entry point. -/
theorem checkOwnedAuto_export_refines {nc : Bool} {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (checked : checkOwnedAuto F candidate borrows uniqs nc = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports) {H : Heap nc} {external : Nat → Nat}
    {vs : List RVal} {ws : List Fir.Val} (hd : Forall2 (Proof.Den H) vs ws)
    (hb : Balance H external vs) :
    ResultRel H external (Fir.evalCall F k f ws)
      (evalCall { source := F, bodies := candidate, borrows, uniqs } k f vs H) :=
  checkOwnedJ_export_refines checked k hf hexp hd hb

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
      ∀ l, l < released.size → released.cell? l = some .dead :=
  checkOwnedJ_export_reclaims checked k hf hexp hd hb hh source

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
