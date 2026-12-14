import IxCC.Own.Plain.Certificate
import IxCC.Own.Plain.Proof.Auto
import IxCC.Own.Plain.Proof.Owned.Program
import IxCC.Own.Plain.Proof.OwnedAccepts

set_option autoImplicit false
namespace IxCC.Own.Plain.Certificate

theorem decode_implies_decodeWith {F : Fir.Program} {p : Proposal} {bodies : Src.NatMap Code}
    (h : decode F p = .ok bodies) : decodeWith F p = .ok (bodies, .leaf) := by
  cases hf : p.format <;> simp only [decode, decodeWith, hf] at h ⊢
  · simp [h, bind, Except.bind, pure, Except.pure]
  all_goals cases h

theorem decodeWith_implies_decodeFull {F : Fir.Program} {p : Proposal} {bodies : Src.NatMap Code}
    {borrows : BorrowSigs} (h : decodeWith F p = .ok (bodies, borrows)) :
    decodeFull F p = .ok (bodies, borrows, .leaf) := by
  cases hf : p.format <;> simp only [decodeWith, decodeFull, hf] at h ⊢
  · cases hb : bodyMap? F.ctors maxDepth p.bodies F.funs with
    | error e => simp [hb, bind, Except.bind] at h
    | ok bm =>
      simp only [hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl⟩ := h
      simp
  · cases hb : bodyMap? F.ctors maxDepth p.bodies F.funs with
    | error e => simp [hb, bind, Except.bind] at h
    | ok bm =>
      simp only [hb, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl⟩ := h
      simp
  all_goals cases h

theorem decode_implies_decodeFull {F : Fir.Program} {p : Proposal} {bodies : Src.NatMap Code}
    (h : decode F p = .ok bodies) : decodeFull F p = .ok (bodies, .leaf, .leaf) :=
  decodeWith_implies_decodeFull (decode_implies_decodeWith h)

/-- What an accepted admission consists of: the program within the parameter total, and the
decoded map, borrow masks, and uniqueness signatures within the captured-work budget and accepted
by the ownership checker. -/
theorem admit_ok {F : Fir.Program} {p : Proposal} {budget params : Nat} {P : Program}
    (accepted : admit F p budget params = .ok P) :
    ∃ bodies borrows uniqs, paramTotal F ≤ params ∧
      decodeFull F p = .ok (bodies, borrows, uniqs) ∧
      capturedWork bodies ≤ budget ∧ checkOwnedAuto F bodies borrows uniqs = true ∧
      P = { source := F, bodies, borrows, uniqs } := by
  unfold admit at accepted
  cases hp : checkParamTotal params F with
  | error e => simp only [hp, bind, Except.bind] at accepted; cases accepted
  | ok u =>
    simp only [hp, bind, Except.bind] at accepted
    cases hd : decodeFull F p with
    | error e => simp only [hd] at accepted; cases accepted
    | ok triple =>
      obtain ⟨bodies, borrows, uniqs⟩ := triple
      simp only [hd] at accepted
      cases hb : checkBudget budget bodies with
      | error e => simp only [hb] at accepted; cases accepted
      | ok u' =>
        simp only [hb] at accepted
        split at accepted
        · next checked =>
          cases accepted
          exact ⟨bodies, borrows, uniqs, checkParamTotal_ok.mp hp, rfl, checkBudget_ok.mp hb, checked, rfl⟩
        · cases accepted

theorem admit_of_full_auto {F : Fir.Program} {p : Proposal} {budget params : Nat}
    {bodies : Src.NatMap Code} {borrows : BorrowSigs} {uniqs : UniqSigs}
    (hp : paramTotal F ≤ params) (hd : decodeFull F p = .ok (bodies, borrows, uniqs))
    (hw : capturedWork bodies ≤ budget) (hc : checkOwnedAuto F bodies borrows uniqs = true) :
    admit F p budget params = .ok { source := F, bodies, borrows, uniqs } := by
  have hq : checkParamTotal params F = .ok () := checkParamTotal_ok.mpr hp
  have hb : checkBudget budget bodies = .ok () := checkBudget_ok.mpr hw
  simp [admit, hq, hd, hb, hc, bind, Except.bind, pure, Except.pure]

theorem admit_of_full {F : Fir.Program} {p : Proposal} {budget params : Nat}
    {bodies : Src.NatMap Code} {borrows : BorrowSigs} {uniqs : UniqSigs}
    (hp : paramTotal F ≤ params) (hd : decodeFull F p = .ok (bodies, borrows, uniqs))
    (hw : capturedWork bodies ≤ budget) (hc : checkOwned F bodies borrows uniqs = true) :
    admit F p budget params = .ok { source := F, bodies, borrows, uniqs } :=
  admit_of_full_auto hp hd hw (checkOwnedAuto_of_checkOwned hc)

theorem admit_of_with {F : Fir.Program} {p : Proposal} {budget params : Nat}
    {bodies : Src.NatMap Code} {borrows : BorrowSigs}
    (hp : paramTotal F ≤ params) (hd : decodeWith F p = .ok (bodies, borrows))
    (hw : capturedWork bodies ≤ budget) (hc : checkOwned F bodies borrows = true) :
    admit F p budget params = .ok { source := F, bodies, borrows } :=
  admit_of_full hp (decodeWith_implies_decodeFull hd) hw hc

theorem admit_of {F : Fir.Program} {p : Proposal} {budget params : Nat} {bodies : Src.NatMap Code}
    (hp : paramTotal F ≤ params) (hd : decode F p = .ok bodies) (hw : capturedWork bodies ≤ budget)
    (hc : checkOwned F bodies = true) : admit F p budget params = .ok { source := F, bodies } :=
  admit_of_with hp (decode_implies_decodeWith hd) hw hc

/-- **Acceptance is monotone in the budget**: a refusal for the budget is policy, not soundness;
any certificate admitted under a budget is admitted, as the same program, under a larger one. -/
theorem admit_mono {F : Fir.Program} {p : Proposal} {budget budget' params : Nat} {P : Program}
    (le : budget ≤ budget') (accepted : admit F p budget params = .ok P) :
    admit F p budget' params = .ok P := by
  obtain ⟨bodies, borrows, uniqs, hp, hd, hw, hc, rfl⟩ := admit_ok accepted
  exact admit_of_full_auto hp hd (Nat.le_trans hw le) hc

/-- **Acceptance is monotone in the parameter limit**: any certificate admitted under a limit is
admitted, as the same program, under a larger one. -/
theorem admit_params_mono {F : Fir.Program} {p : Proposal} {budget params params' : Nat} {P : Program}
    (le : params ≤ params') (accepted : admit F p budget params = .ok P) :
    admit F p budget params' = .ok P := by
  obtain ⟨bodies, borrows, uniqs, hp, hd, hw, hc, rfl⟩ := admit_ok accepted
  exact admit_of_full_auto (Nat.le_trans hp le) hd hw hc

/-- An admitted map is within the budget it was admitted under. -/
theorem admit_budget {F : Fir.Program} {p : Proposal} {budget params : Nat} {P : Program}
    (accepted : admit F p budget params = .ok P) : capturedWork P.bodies ≤ budget := by
  obtain ⟨bodies, _, _, _, _, hw, _, rfl⟩ := admit_ok accepted
  exact hw

/-- An admitted program is within the parameter limit it was admitted under. -/
theorem admit_paramTotal {F : Fir.Program} {p : Proposal} {budget params : Nat} {P : Program}
    (accepted : admit F p budget params = .ok P) : paramTotal F ≤ params := by
  obtain ⟨_, _, _, hp, _⟩ := admit_ok accepted
  exact hp

theorem admitContract_ok {F : Fir.Program} {p : Proposal} {budget params : Nat} {P : Program}
    (accepted : admitContract F p budget params = .ok P) :
    ∃ bodies borrows uniqs, paramTotal F ≤ params ∧
      decodeFull F p = .ok (bodies, borrows, uniqs) ∧
      capturedWork bodies ≤ budget ∧ checkContractOwnedAuto F bodies borrows uniqs = true ∧
      P = { source := F, bodies, borrows, uniqs } := by
  unfold admitContract at accepted
  cases hp : checkParamTotal params F with
  | error e => simp only [hp, bind, Except.bind] at accepted; cases accepted
  | ok u =>
    simp only [hp, bind, Except.bind] at accepted
    cases hd : decodeFull F p with
    | error e => simp only [hd] at accepted; cases accepted
    | ok triple =>
      obtain ⟨bodies, borrows, uniqs⟩ := triple
      simp only [hd] at accepted
      cases hb : checkBudget budget bodies with
      | error e => simp only [hb] at accepted; cases accepted
      | ok u' =>
        simp only [hb] at accepted
        split at accepted
        · next checked =>
          cases accepted
          exact ⟨bodies, borrows, uniqs, checkParamTotal_ok.mp hp, rfl, checkBudget_ok.mp hb, checked, rfl⟩
        · cases accepted

theorem admitContract_of_full_auto {F : Fir.Program} {p : Proposal} {budget params : Nat}
    {bodies : Src.NatMap Code} {borrows : BorrowSigs} {uniqs : UniqSigs}
    (hp : paramTotal F ≤ params) (hd : decodeFull F p = .ok (bodies, borrows, uniqs))
    (hw : capturedWork bodies ≤ budget) (hc : checkContractOwnedAuto F bodies borrows uniqs = true) :
    admitContract F p budget params = .ok { source := F, bodies, borrows, uniqs } := by
  have hq : checkParamTotal params F = .ok () := checkParamTotal_ok.mpr hp
  have hb : checkBudget budget bodies = .ok () := checkBudget_ok.mpr hw
  simp [admitContract, hq, hd, hb, hc, bind, Except.bind, pure, Except.pure]

theorem admitContract_of_full {F : Fir.Program} {p : Proposal} {budget params : Nat}
    {bodies : Src.NatMap Code} {borrows : BorrowSigs} {uniqs : UniqSigs}
    (hp : paramTotal F ≤ params) (hd : decodeFull F p = .ok (bodies, borrows, uniqs))
    (hw : capturedWork bodies ≤ budget) (hc : checkContractOwned F bodies borrows uniqs = true) :
    admitContract F p budget params = .ok { source := F, bodies, borrows, uniqs } :=
  admitContract_of_full_auto hp hd hw (checkContractOwnedAuto_of_checkContractOwned hc)

theorem admitContract_of_with {F : Fir.Program} {p : Proposal} {budget params : Nat}
    {bodies : Src.NatMap Code} {borrows : BorrowSigs}
    (hp : paramTotal F ≤ params) (hd : decodeWith F p = .ok (bodies, borrows))
    (hw : capturedWork bodies ≤ budget) (hc : checkContractOwned F bodies borrows = true) :
    admitContract F p budget params = .ok { source := F, bodies, borrows } :=
  admitContract_of_full hp (decodeWith_implies_decodeFull hd) hw hc

theorem admitContract_of {F : Fir.Program} {p : Proposal} {budget params : Nat}
    {bodies : Src.NatMap Code} (hp : paramTotal F ≤ params) (hd : decode F p = .ok bodies)
    (hw : capturedWork bodies ≤ budget) (hc : checkContractOwned F bodies = true) :
    admitContract F p budget params = .ok { source := F, bodies } :=
  admitContract_of_with hp (decode_implies_decodeWith hd) hw hc

/-- **Acceptance is monotone in the budget** (contract-aware admission). -/
theorem admitContract_mono {F : Fir.Program} {p : Proposal} {budget budget' params : Nat} {P : Program}
    (le : budget ≤ budget') (accepted : admitContract F p budget params = .ok P) :
    admitContract F p budget' params = .ok P := by
  obtain ⟨bodies, borrows, uniqs, hp, hd, hw, hc, rfl⟩ := admitContract_ok accepted
  exact admitContract_of_full_auto hp hd (Nat.le_trans hw le) hc

/-- **Acceptance is monotone in the parameter limit** (contract-aware admission). -/
theorem admitContract_params_mono {F : Fir.Program} {p : Proposal} {budget params params' : Nat}
    {P : Program} (le : params ≤ params') (accepted : admitContract F p budget params = .ok P) :
    admitContract F p budget params' = .ok P := by
  obtain ⟨bodies, borrows, uniqs, hp, hd, hw, hc, rfl⟩ := admitContract_ok accepted
  exact admitContract_of_full_auto (Nat.le_trans hp le) hd hw hc

/-- An admitted program is within the parameter limit it was admitted under (contract-aware
admission). -/
theorem admitContract_paramTotal {F : Fir.Program} {p : Proposal} {budget params : Nat} {P : Program}
    (accepted : admitContract F p budget params = .ok P) : paramTotal F ≤ params := by
  obtain ⟨_, _, _, hp, _⟩ := admitContract_ok accepted
  exact hp

/-- **Nothing admitted before heap stage 2 is refused now, within the limits.** -/
theorem admit_of_checkPlainMap {F : Fir.Program} {p : Proposal} {budget params : Nat}
    {bodies : Src.NatMap Code} (hp : paramTotal F ≤ params) (hd : decode F p = .ok bodies)
    (hw : capturedWork bodies ≤ budget) (hc : checkPlainMap F bodies = true) :
    admit F p budget params = .ok { source := F, bodies } :=
  admit_of hp hd hw (checkPlainMap_checkOwned hc)

/-- The same for contract-aware admission (`checkContractPlainMap_checkContractOwned`). -/
theorem admitContract_of_checkContractPlainMap {F : Fir.Program} {p : Proposal} {budget params : Nat}
    {bodies : Src.NatMap Code} (hp : paramTotal F ≤ params) (hd : decode F p = .ok bodies)
    (hw : capturedWork bodies ≤ budget) (hc : checkContractPlainMap F bodies = true) :
    admitContract F p budget params = .ok { source := F, bodies } :=
  admitContract_of hp hd hw (checkContractPlainMap_checkContractOwned hc)

/-- The only authority of decoded data is the ownership checker. -/
theorem admit_parts {F : Fir.Program} {p : Proposal} {P : Program}
    (accepted : admit F p = .ok P) :
    P.source = F ∧ checkOwnedAuto F P.bodies P.borrows P.uniqs = true := by
  obtain ⟨bodies, borrows, uniqs, _, _, _, hc, rfl⟩ := admit_ok accepted
  exact ⟨rfl, hc⟩

/-- The only authority of contract-aware decoded data is `checkContractOwnedAuto`. -/
theorem admitContract_parts {F : Fir.Program} {p : Proposal} {P : Program}
    (accepted : admitContract F p = .ok P) :
    P.source = F ∧ checkContractOwnedAuto F P.bodies P.borrows P.uniqs = true := by
  obtain ⟨bodies, borrows, uniqs, _, _, _, hc, rfl⟩ := admitContract_ok accepted
  exact ⟨rfl, hc⟩

theorem admit_implies_admitContract {F : Fir.Program} {p : Proposal} {P : Program}
    (accepted : admit F p = .ok P) :
    admitContract F p = .ok P := by
  obtain ⟨bodies, borrows, uniqs, hp, hd, hw, checked, rfl⟩ := admit_ok accepted
  exact admitContract_of_full_auto hp hd hw (checkOwnedAuto_contract checked)

theorem admit_parts_contract {F : Fir.Program} {p : Proposal} {P : Program}
    (accepted : admit F p = .ok P) :
    P.source = F ∧ checkContractOwnedAuto F P.bodies P.borrows P.uniqs = true :=
  admitContract_parts (admit_implies_admitContract accepted)

theorem admitContractHonoured_ok {F : Fir.Program} {p : Proposal} {budget params : Nat} {P : Program}
    (accepted : admitContractHonoured F p budget params = .ok P) :
    ∃ bodies borrows uniqs, paramTotal F ≤ params ∧
      decodeFull F p = .ok (bodies, borrows, uniqs) ∧
      capturedWork bodies ≤ budget ∧
      checkContractOwnedHonoured F bodies borrows uniqs = true ∧
      P = { source := F, bodies, borrows, uniqs } := by
  unfold admitContractHonoured at accepted
  cases hp : checkParamTotal params F with
  | error e => simp only [hp, bind, Except.bind] at accepted; cases accepted
  | ok u =>
    simp only [hp, bind, Except.bind] at accepted
    cases hd : decodeFull F p with
    | error e => simp only [hd] at accepted; cases accepted
    | ok triple =>
      obtain ⟨bodies, borrows, uniqs⟩ := triple
      simp only [hd] at accepted
      cases hb : checkBudget budget bodies with
      | error e => simp only [hb] at accepted; cases accepted
      | ok u' =>
        simp only [hb] at accepted
        split at accepted
        · next checked =>
          cases accepted
          exact ⟨bodies, borrows, uniqs, checkParamTotal_ok.mp hp, rfl, checkBudget_ok.mp hb, checked, rfl⟩
        · cases accepted

theorem admitContractHonoured_of_full {F : Fir.Program} {p : Proposal} {budget params : Nat}
    {bodies : Src.NatMap Code} {borrows : BorrowSigs} {uniqs : UniqSigs}
    (hp : paramTotal F ≤ params) (hd : decodeFull F p = .ok (bodies, borrows, uniqs))
    (hw : capturedWork bodies ≤ budget) (hc : checkContractOwnedHonoured F bodies borrows uniqs = true) :
    admitContractHonoured F p budget params = .ok { source := F, bodies, borrows, uniqs } := by
  have hq : checkParamTotal params F = .ok () := checkParamTotal_ok.mpr hp
  have hb : checkBudget budget bodies = .ok () := checkBudget_ok.mpr hw
  simp [admitContractHonoured, hq, hd, hb, hc, bind, Except.bind, pure, Except.pure]

theorem admitContractHonoured_mono {F : Fir.Program} {p : Proposal} {budget budget' params : Nat}
    {P : Program} (le : budget ≤ budget')
    (accepted : admitContractHonoured F p budget params = .ok P) :
    admitContractHonoured F p budget' params = .ok P := by
  obtain ⟨bodies, borrows, uniqs, hp, hd, hw, hc, rfl⟩ := admitContractHonoured_ok accepted
  exact admitContractHonoured_of_full hp hd (Nat.le_trans hw le) hc

theorem admitContractHonoured_params_mono {F : Fir.Program} {p : Proposal} {budget params params' : Nat}
    {P : Program} (le : params ≤ params')
    (accepted : admitContractHonoured F p budget params = .ok P) :
    admitContractHonoured F p budget params' = .ok P := by
  obtain ⟨bodies, borrows, uniqs, hp, hd, hw, hc, rfl⟩ := admitContractHonoured_ok accepted
  exact admitContractHonoured_of_full (Nat.le_trans hp le) hd hw hc

theorem admitContractHonoured_parts {F : Fir.Program} {p : Proposal} {P : Program}
    (accepted : admitContractHonoured F p = .ok P) :
    P.source = F ∧ checkContractOwned F P.bodies P.borrows P.uniqs = true ∧
      writtenHonoured F P.borrows P.uniqs = true := by
  obtain ⟨bodies, borrows, uniqs, _, _, _, hc, rfl⟩ := admitContractHonoured_ok accepted
  simp only [checkContractOwnedHonoured, Bool.and_eq_true] at hc
  exact ⟨rfl, hc.1, hc.2⟩

theorem admitContractHonoured_implies_admitContract {F : Fir.Program} {p : Proposal} {budget params : Nat}
    {P : Program} (accepted : admitContractHonoured F p budget params = .ok P) :
    admitContract F p budget params = .ok P := by
  obtain ⟨bodies, borrows, uniqs, hp, hd, hw, hc, rfl⟩ := admitContractHonoured_ok accepted
  simp only [checkContractOwnedHonoured, Bool.and_eq_true] at hc
  exact admitContract_of_full hp hd hw hc.1

/-! ## Admission in the big-`Nat` mode

`admitNatCells` judges a certificate under `formatNatCells` with the checker in the mode. It reads
no other tag (`admitNatCells_default`), as `admit` reads no `formatNatCells` one (`admit_natCells`),
so a certificate is judged in exactly one mode. What it admits refines Fir and reclaims its heap at
every exported root on a heap of the mode (`Own.Heap true`). -/

/-- The mode's decoder reads only the mode's tag. -/
theorem decodeNatCells_default {F : Fir.Program} {p : Proposal} (h : isNatCells p = false) :
    ∃ e, decodeNatCells F p = .error e := by
  have hf : p.format ≠ .natCells := by simpa [isNatCells] using h
  cases hp : p.format with
  | natCells => exact absurd hp hf
  | _ => exact ⟨_, by simp only [decodeNatCells, hp]; rfl⟩

/-- **What `admitNatCells` accepts**: a certificate under the mode's tag, within the parameter total
and the captured-work budget, whose decoded map the ownership checker accepts in the mode. -/
theorem admitNatCells_ok {F : Fir.Program} {p : Proposal} {budget params : Nat} {P : Program}
    (accepted : admitNatCells F p budget params = .ok P) :
    ∃ bodies borrows uniqs, paramTotal F ≤ params ∧
      decodeNatCells F p = .ok (bodies, borrows, uniqs) ∧
      capturedWork bodies ≤ budget ∧ checkOwnedAuto F bodies borrows uniqs true = true ∧
      P = { source := F, bodies, borrows, uniqs } := by
  unfold admitNatCells at accepted
  cases hp : checkParamTotal params F with
  | error e => simp only [hp, bind, Except.bind] at accepted; cases accepted
  | ok u =>
    simp only [hp, bind, Except.bind] at accepted
    cases hd : decodeNatCells F p with
    | error e => simp only [hd] at accepted; cases accepted
    | ok triple =>
      obtain ⟨bodies, borrows, uniqs⟩ := triple
      simp only [hd] at accepted
      cases hb : checkBudget budget bodies with
      | error e => simp only [hb] at accepted; cases accepted
      | ok u' =>
        simp only [hb] at accepted
        split at accepted
        · next checked =>
          cases accepted
          exact ⟨bodies, borrows, uniqs, checkParamTotal_ok.mp hp, rfl, checkBudget_ok.mp hb,
            checked, rfl⟩
        · split at accepted <;> cases accepted

/-- **`admitNatCells` refuses every default-mode certificate** (v1-v3). -/
theorem admitNatCells_default {F : Fir.Program} {p : Proposal} {budget params : Nat}
    (h : isNatCells p = false) : ∃ e, admitNatCells F p budget params = .error e := by
  cases ha : admitNatCells F p budget params with
  | error e => exact ⟨e, rfl⟩
  | ok P =>
    obtain ⟨_, _, _, _, hd, _⟩ := admitNatCells_ok ha
    obtain ⟨e, he⟩ := decodeNatCells_default (F := F) h
    rw [hd] at he
    cases he

/-- **A program `admitNatCells` admits refines Fir at every exported root**, on a heap of the
big-`Nat` mode. -/
theorem admitNatCells_export_refines {F : Fir.Program} {p : Proposal} {budget params : Nat}
    {P : Program} (accepted : admitNatCells F p budget params = .ok P) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports) {H : Heap true}
    {external : Nat → Nat} {vs : List RVal} {ws : List Fir.Val}
    (hd : Sem.Forall2 (Proof.Den H) vs ws) (hb : Rc.Balance H external vs) :
    ResultRel H external (Fir.evalCall F k f ws) (evalCall P k f vs H) := by
  obtain ⟨bodies, borrows, uniqs, _, _, _, hc, rfl⟩ := admitNatCells_ok accepted
  exact checkOwnedAuto_export_refines hc k hf hexp hd hb

/-- **A program `admitNatCells` admits reclaims its heap at every exported root**, on an ordered
heap of the big-`Nat` mode with no external owner: the call succeeds where Fir's does, and releasing
its result frees every cell. -/
theorem admitNatCells_export_reclaims {F : Fir.Program} {p : Proposal} {budget params : Nat}
    {P : Program} (accepted : admitNatCells F p budget params = .ok P) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports) {H : Heap true}
    {vs : List RVal} {ws : List Fir.Val}
    (hd : Sem.Forall2 (Proof.Den H) vs ws) (hb : Rc.Balance H (fun _ => 0) vs)
    (hh : Rc.HeapOk H) {w : Fir.Val} (source : Fir.evalCall F k f ws = .ok w) :
    ∃ v after released,
      evalCall P k f vs H = .ok (v, after) ∧
      Proof.Den after v w ∧ Rc.dropAll after [v] = some released ∧
      ∀ l, l < released.size → released.cell? l = some .dead := by
  obtain ⟨bodies, borrows, uniqs, _, _, _, hc, rfl⟩ := admitNatCells_ok accepted
  exact checkOwnedAuto_export_reclaims hc k hf hexp hd hb hh source

end IxCC.Own.Plain.Certificate
