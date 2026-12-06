import IxCC.Own.Plain.Auto
import IxCC.Own.Plain.Proof.Owned.DeepSimulation
import IxCC.Own.Plain.Proof.Language
import IxCC.Own.Plain.Proof.Retained

/-! # Soundness & Reclamation Bridges for `Own.Plain.checkOwnedAuto` (O2 Live Wiring) -/

set_option autoImplicit false

namespace IxCC.Own.Plain
open IxCC.Sem (Result ClockMono Obs Lang Sim Forall2)
open IxCC.Own.Rc (Balance HeapOk dropAll)

theorem checkOwnedAuto_of_checkOwned {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {natCells : Bool}
    (h : checkOwned F candidate borrows uniqs natCells = true) :
    checkOwnedAuto F candidate borrows uniqs natCells = true := by
  simp [checkOwnedAuto, h]

theorem checkOwnedAuto_arr_iff {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {natCells : Bool}
    (harr : firHasArrPrim F = true) :
    checkOwnedAuto F candidate borrows uniqs natCells =
      checkOwned F candidate borrows uniqs natCells := by
  unfold checkOwnedAuto
  cases hc : checkOwned F candidate borrows uniqs natCells <;> simp [harr]

theorem checkOwnedAuto_cases {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {natCells : Bool}
    (h : checkOwnedAuto F candidate borrows uniqs natCells = true) :
    checkOwned F candidate borrows uniqs natCells = true ∨
      (firHasArrPrim F = false ∧ programDomain F = true ∧
        let (duns, jUniqsMap, jDunsMap) := inferDeepAuto F candidate borrows uniqs natCells
        checkDeepOwned F candidate borrows uniqs duns jUniqsMap jDunsMap natCells = true) := by
  unfold checkOwnedAuto at h
  cases hc : checkOwned F candidate borrows uniqs natCells with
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
  simp [checkContractOwnedAuto, h]

theorem checkOwnedAuto_contract {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {natCells : Bool}
    (h : checkOwnedAuto F candidate borrows uniqs natCells = true) :
    checkContractOwnedAuto F candidate borrows uniqs natCells = true := by
  rcases checkOwnedAuto_cases h with hs | ⟨hfree, _, hd⟩
  · exact checkContractOwnedAuto_of_checkContractOwned (checkOwned_contract hs)
  · unfold checkContractOwnedAuto
    cases hc : checkContractOwned F candidate borrows uniqs natCells with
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
  · exact checkOwnedFull_export_refines hs k hf hexp hd hb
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
  · exact checkOwnedFull_export_reclaims hs k hf hexp hd hb hh source
  · exact checkDeepOwned_export_reclaims hd' k hf hexp hd hb hh source

/-- Exported numeric-entry simulation for `checkOwnedAuto` (`Fir.run` to `Own.Plain.run`). -/
theorem checkOwnedAuto_call_sim {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (checked : checkOwnedAuto F candidate borrows uniqs = true)
    {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports) (ns : List Nat) :
    Sim (fun w p => Proof.Den p.2 p.1 w) id
      (fun k => Fir.run F k f (Fir.litArgs ns))
      (fun k => run { source := F, bodies := candidate } k f (litArgs ns) {}) where
  forward k _ := ⟨k, by
    have h := (checkOwnedAuto_export_refines checked k hf hexp
      (dens_lits {} ns) (balance_lits_empty ns)).refines
    rw [evalCall_sigs_irrel (b₂ := .leaf) (u₂ := .leaf)] at h
    exact h⟩
  timeout k h := by
    have related := (checkOwnedAuto_export_refines checked k hf hexp
      (dens_lits {} ns) (balance_lits_empty ns)).refines
    rw [evalCall_sigs_irrel (b₂ := .leaf) (u₂ := .leaf)] at related
    change Fir.evalCall F k f (Fir.litArgs ns) = .timeout at h
    rw [h] at related
    exact Result.Refines.timeout_iff.mp related

/-- Retained observations for any map `checkOwnedAuto` accepts. -/
theorem checkOwnedAuto_retained {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (checked : checkOwnedAuto F candidate borrows uniqs = true)
    (exports : ∀ f, f ∈ F.exports → f < F.size) :
    ∀ i, Sim (fun w p => Proof.Den p.2 p.1 w) id
      (Fir.firRun F i) (plainRun { source := F, bodies := candidate } i) := by
  intro i
  obtain ⟨r, ns⟩ := i
  show Sim _ _ (Fir.firRun F (r, ns)) (plainRun { source := F, bodies := candidate } (r, ns))
  unfold Fir.firRun plainRun
  simp only
  cases hr : F.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    simp only
    have hexp : f ∈ F.exports := List.mem_of_getElem? hr
    have hf := exports f hexp
    cases hfd : F.fun? f with
    | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      simp only
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]
        exact checkOwnedAuto_call_sim checked hf hexp ns
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]
            exact Sim.okConst (R := fun w (p : Own.RVal × Own.Heap) => Proof.Den p.2 p.1 w)
              (Proof.den_erased {})
          · simp only [hn, ↓reduceIte]
            exact Sim.laterConst (R := fun w (p : Own.RVal × Own.Heap) => Proof.Den p.2 p.1 w)
              (Proof.den_erased {}) (fun k h => h)
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (checkOwnedAuto_call_sim checked hf hexp (ns.take fd.params.length))
            fun _ _ _ => rfl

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
