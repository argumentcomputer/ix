import IxCC.Own.Plain.Proof.Owned.Simulation
import IxCC.Own.Plain.Proof.EvalShape
import IxCC.Own.Rc.Proof.LeakFreedom

/-! # Accepted body maps refine the source and reclaim

`checkContractOwned_refines` and `checkOwned_refines` have exactly the conclusions of the landed
`checked_contract_program_refines` and `checked_program_refines`; their premise is the ownership
checker instead of equality with the canonical producer's map. Full `@[borrowed]` + `@[unique]` +
`reset`/`reuse` programs are handled by `checkOwnedFull_export_refines` and
`checkOwnedFull_export_reclaims`. Reclamation follows from refinement and the producer-independent
heap-shape theorem (`call_heap_shape`), as it does today. -/

set_option autoImplicit false

namespace IxCC.Own.Plain

variable {nc : Bool}

open Rc
open IxCC.Sem (Result)

mutual
theorem erases_sound : ∀ (c : Code) (s : Fir.Code), erases c s = true → eraseCode c = s
  | .act _ k, s, h => by
    rw [erases] at h
    rw [eraseCode]
    exact erases_sound k s h
  | .bind x r k, s, h => by
    cases s with
    | bind x' r' k' =>
      simp only [erases, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hk⟩ := h
      rw [eraseCode, erases_sound k k' hk]
    | _ => simp [erases] at h
  | .reset _ _ _ _ _ k, s, h => by
    rw [erases] at h
    rw [eraseCode]
    exact erases_sound k s h
  | .reuse x _ c args _ k, s, h => by
    cases s with
    | bind x' r' k' =>
      cases r' with
      | ctor c' args' =>
        simp only [erases, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hk⟩ := h
        rw [eraseCode, erases_sound k k' hk]
      | _ => simp [erases] at h
    | _ => simp [erases] at h
  | .dropSlot _ k, s, h => by
    rw [erases] at h
    rw [eraseCode]
    exact erases_sound k s h
  | .ensureUnique dst src k, s, h => by
    cases s with
    | bind x' r' k' =>
      cases r' with
      | arg a' =>
        cases a' with
        | var y' =>
          simp only [erases, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨rfl, rfl⟩, hk⟩ := h
          rw [eraseCode, erases_sound k k' hk]
        | _ => simp [erases] at h
      | _ => simp [erases] at h
    | _ => simp [erases] at h
  | .jp j ps cs rec b k, s, h => by
    cases s with
    | jp j' ps' rec' b' k' =>
      simp only [erases, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hb⟩, hk⟩ := h
      rw [eraseCode, erases_sound b b' hb, erases_sound k k' hk]
    | _ => simp [erases] at h
  | .jmp j args, s, h => by
    cases s with
    | jmp j' args' =>
      simp only [erases, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | _ => simp [erases] at h
  | .case x alts d, s, h => by
    cases s with
    | case x' alts' d' =>
      simp only [erases, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, ha⟩, hd⟩ := h
      rw [eraseCode, erasesAlts_sound alts alts' ha, erasesOpt_sound d d' hd]
    | _ => simp [erases] at h
  | .ret a, s, h => by
    cases s with
    | ret a' =>
      simp only [erases, decide_eq_true_eq] at h
      subst h; rfl
    | _ => simp [erases] at h
  | .tcall f args, s, h => by
    cases s with
    | tcall f' args' =>
      simp only [erases, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | _ => simp [erases] at h
  | .trap, s, h => by
    cases s with
    | trap => rfl
    | _ => simp [erases] at h
theorem erasesAlts_sound : ∀ (alts : List Alt) (alts' : List Fir.Alt),
    erasesAlts alts alts' = true → eraseAlts alts = alts'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [erasesAlts] at h
  | _ :: _, [], h => by simp [erasesAlts] at h
  | .mk key b :: rest, .mk key' b' :: rest', h => by
    simp only [erasesAlts, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hb⟩, hr⟩ := h
    rw [eraseAlts, erases_sound b b' hb, erasesAlts_sound rest rest' hr]
theorem erasesOpt_sound : ∀ (d : Option Code) (d' : Option Fir.Code),
    erasesOpt d d' = true → eraseOpt d = d'
  | none, none, _ => rfl
  | none, some _, h => by simp [erasesOpt] at h
  | some _, none, h => by simp [erasesOpt] at h
  | some c, some s, h => by
    simp only [erasesOpt] at h
    rw [eraseOpt, erases_sound c s h]
end

theorem checkBodyE_ok {fd : Fir.Fun} {body : Code} {borrows : BorrowSigs} {selfBorrows : List Bool}
    {uniqs : UniqSigs} {selfUniq : List Bool × Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {allowUniqReset : Bool}
    (h : checkBodyE fd body borrows selfBorrows uniqs selfUniq ctors known allowUniqReset nc = .ok ()) :
    eraseCode body = fd.body ∧
      checkCode .leaf (Ctx.entryWith (fd.params.map (·.1)) selfBorrows selfUniq.1) body
        borrows uniqs selfUniq.2 ctors known
        (effectiveJUniq fd body borrows selfBorrows uniqs selfUniq ctors known allowUniqReset nc)
        allowUniqReset nc = .ok () := by
  unfold checkBodyE at h
  unfold effectiveJUniq
  cases he : erases body fd.body
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
    cases h
  · simp only [he, ↓reduceIte] at h
    refine ⟨erases_sound _ _ he, ?_⟩
    cases hju : checkCode .leaf (Ctx.entryWith (fd.params.map (·.1)) selfBorrows selfUniq.1) body
        borrows uniqs selfUniq.2 ctors known
        (inferJUniq (Ctx.entryWith (fd.params.map (·.1)) selfBorrows selfUniq.1) body borrows uniqs
          ctors known nc)
        allowUniqReset nc with
    | ok u =>
      cases u
      simp only [hju, Except.isOk, Except.toBool, ↓reduceIte]
    | error e =>
      simp only [hju] at h ⊢
      simp only [Except.isOk, Except.toBool, Bool.false_eq_true, ↓reduceIte]
      cases hleaf : checkCode .leaf (Ctx.entryWith (fd.params.map (·.1)) selfBorrows selfUniq.1) body
          borrows uniqs selfUniq.2 ctors known .leaf allowUniqReset nc with
      | ok u => cases u; rfl
      | error _ => simp [hleaf] at h

theorem checkFuns_ok {F : Fir.Program} {candidate : Src.NatMap Code} {borrows : BorrowSigs}
    {uniqs : UniqSigs} {allowUniqReset : Bool} :
    ∀ {fs : List Fir.FunId}, checkFuns F candidate fs borrows uniqs allowUniqReset nc = .ok () →
      ∀ f, f ∈ fs → ∀ fd, F.fun? f = some fd → ∃ body, candidate.get? f = some body ∧
        eraseCode body = fd.body ∧
        checkCode .leaf
          (Ctx.entryWith (fd.params.map (·.1)) (borrows.getD f []) (uniqs.getD f ([], false)).1)
          body borrows uniqs (uniqs.getD f ([], false)).2 F.ctors F.known
          (effectiveJUniq fd body borrows (borrows.getD f []) uniqs (uniqs.getD f ([], false))
            F.ctors F.known allowUniqReset nc)
          allowUniqReset nc = .ok ()
  | [], _, _, hf, _, _ => by simp at hf
  | g :: gs, h, f, hf, fd, hfd => by
    unfold checkFuns at h
    cases hg : F.fun? g with
    | none => rw [hg] at h; cases h
    | some gd =>
      cases hb : candidate.get? g with
      | none => rw [hg, hb] at h; cases h
      | some body =>
        simp only [hg, hb] at h
        cases hc : checkBodyE gd body borrows (borrows.getD g []) uniqs (uniqs.getD g ([], false))
            F.ctors F.known allowUniqReset nc with
        | error e => simp only [hc] at h; cases h
        | ok u =>
          simp only [hc] at h
          rcases List.mem_cons.mp hf with rfl | hf
          · have : gd = fd := Option.some.inj (hg.symm.trans hfd)
            subst this
            exact ⟨body, hb, checkBodyE_ok hc⟩
          · exact checkFuns_ok h f hf fd hfd

theorem checkMapE_ok {F : Fir.Program} {candidate : Src.NatMap Code} {borrows : BorrowSigs}
    {uniqs : UniqSigs}
    (h : checkMapE F candidate borrows uniqs nc = .ok ()) : BodiesChecked F candidate borrows uniqs nc := by
  unfold checkMapE at h
  cases hs : sameShape F.funs candidate
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    cases h
  · simp only [hs, ↓reduceIte] at h
    intro f fd hf hfd
    exact checkFuns_ok h f (List.mem_range.mpr hf) fd hfd

theorem borrowsValid_leaf (F : Fir.Program) : borrowsValid F .leaf = true := by
  unfold borrowsValid
  simp only [Bool.and_eq_true, List.all_eq_true]
  constructor
  · intro f _
    simp [Src.NatMap.getD, Src.NatMap.get?]
  · intro f _
    cases F.fun? f <;> simp [Src.NatMap.get?]

theorem borrowsValid_export {F : Fir.Program} {borrows : BorrowSigs}
    (h : borrowsValid F borrows = true) {f : Fir.FunId} (hf : f ∈ F.exports) :
    (borrows.getD f []).all (!·) = true := by
  unfold borrowsValid at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact List.all_eq_true.mpr (h.1 f hf)

theorem uniqsValid_leaf (F : Fir.Program) (borrows : BorrowSigs) :
    uniqsValid F borrows .leaf = true := by
  unfold uniqsValid
  simp only [Bool.and_eq_true, List.all_eq_true]
  constructor
  · intro f _
    simp [Src.NatMap.getD, Src.NatMap.get?]
  · intro f _
    cases F.fun? f <;> simp [Src.NatMap.get?]

theorem uniqsValid_export {F : Fir.Program} {borrows : BorrowSigs} {uniqs : UniqSigs}
    (h : uniqsValid F borrows uniqs = true) {f : Fir.FunId} (hf : f ∈ F.exports) :
    ((uniqs.getD f ([], false)).1).all (!·) = true := by
  unfold uniqsValid at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact List.all_eq_true.mpr (h.1 f hf)

theorem except_isOk {e : Except String Unit} (h : e.isOk = true) : e = .ok () := by
  cases e with
  | error _ => cases h
  | ok u => rfl

theorem checkOwned_contract {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (h : checkOwned F candidate borrows uniqs nc = true) :
    checkContractOwned F candidate borrows uniqs nc = true := by
  simp only [checkOwned, checkContractOwned, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨programDomain_implies_contractProgramDomain h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- What the checker established (with arbitrary borrow and uniqueness signatures). -/
theorem checkContractOwnedFull_parts {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (h : checkContractOwned F candidate borrows uniqs nc = true) :
    contractProgramDomain F = true ∧ checkBoolPins F = true ∧ borrowsValid F borrows = true ∧
      uniqsValid F borrows uniqs = true ∧ BodiesChecked F candidate borrows uniqs nc := by
  simp only [checkContractOwned, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, checkMapE_ok (except_isOk h.2)⟩

/-- What the checker established (with arbitrary borrow masks, zero `@[unique]` signatures). -/
theorem checkContractOwnedWith_parts {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} (h : checkContractOwned F candidate borrows (natCells := nc) = true) :
    contractProgramDomain F = true ∧ checkBoolPins F = true ∧ borrowsValid F borrows = true ∧
      BodiesChecked F candidate borrows (natCells := nc) := by
  obtain ⟨d, p, bv, _, b⟩ := checkContractOwnedFull_parts h
  exact ⟨d, p, bv, b⟩

/-- What the checker established (zero-borrow, zero-unique specialisation). -/
theorem checkContractOwned_parts {F : Fir.Program} {candidate : Src.NatMap Code}
    (h : checkContractOwned F candidate (natCells := nc) = true) :
    contractProgramDomain F = true ∧ checkBoolPins F = true ∧
      BodiesChecked F candidate (natCells := nc) := by
  obtain ⟨d, p, _, _, b⟩ := checkContractOwnedFull_parts h
  exact ⟨d, p, b⟩

/-- **The milestone-1 induction**, for an accepted map (with arbitrary `@[borrowed]` and `@[unique]` masks). -/
theorem owned_refines {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (checked : checkContractOwned F candidate borrows uniqs nc = true) :
    ∀ k, AtClockOwned F candidate k borrows uniqs (!mapHasEnsureUnique candidate) nc := by
  obtain ⟨domain, pins, _, _, bodies⟩ := checkContractOwnedFull_parts checked
  exact owned_refines_of domain (checkBoolPins_sound pins) bodies

private theorem uniqVal_weakenStrict {ctors : List Lam.CtorInfo} {H : Heap nc}
    {external : Nat → Nat} {owned : List RVal} {v : RVal} {b : Bool}
    (h : UniqVal ctors H external owned v true) : UniqVal ctors H external owned v b := by
  cases v with
  | loc _ | lit _ | erased => exact h
  | ctor0 _ => exact fun _ => h rfl

/-- **An accepted map with `@[borrowed]` and `@[unique]` signatures refines Fir's `evalCall`**. -/
theorem checkContractOwnedFull_refines {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (checked : checkContractOwned F candidate borrows uniqs nc = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) {H : Heap nc} {external : Nat → Nat}
    {vs : List RVal} {ws : List Fir.Val} (hd : Sem.Forall2 (Proof.Den H) vs ws)
    (hb : Balance H external (selectOwnedVals (borrows.getD f []) vs))
    (hbrw : ∀ v, v ∈ selectBorrowedVals (borrows.getD f []) vs → ReachableFrom H external v)
    (huniq : ∀ v, v ∈ selectUniqueVals (borrows.getD f []) (uniqs.getD f ([], false)).1 vs →
      UniqVal F.ctors H external (selectOwnedVals (borrows.getD f []) vs) v) :
    ResultRel H external (Fir.evalCall F k f ws)
      (evalCall { source := F, bodies := candidate, borrows, uniqs } k f vs H) := by
  obtain ⟨domain, _, _, _, bodies⟩ := checkContractOwnedFull_parts checked
  exact owned_call_of_smaller_with domain bodies (fun j _ => owned_refines checked j) hf hd hb hbrw
    (fun v hv => uniqVal_weakenStrict (huniq v hv))

theorem checkOwnedFull_refines {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (checked : checkOwned F candidate borrows uniqs nc = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) {H : Heap nc} {external : Nat → Nat}
    {vs : List RVal} {ws : List Fir.Val} (hd : Sem.Forall2 (Proof.Den H) vs ws)
    (hb : Balance H external (selectOwnedVals (borrows.getD f []) vs))
    (hbrw : ∀ v, v ∈ selectBorrowedVals (borrows.getD f []) vs → ReachableFrom H external v)
    (huniq : ∀ v, v ∈ selectUniqueVals (borrows.getD f []) (uniqs.getD f ([], false)).1 vs →
      UniqVal F.ctors H external (selectOwnedVals (borrows.getD f []) vs) v) :
    ResultRel H external (Fir.evalCall F k f ws)
      (evalCall { source := F, bodies := candidate, borrows, uniqs } k f vs H) :=
  checkContractOwnedFull_refines (checkOwned_contract checked) k hf hd hb hbrw huniq

/-- Exported entry points own all arguments and assume zero `@[unique]` preconditions
(`borrowsValid` + `uniqsValid`), so external calls refine unconditionally. -/
theorem checkOwnedFull_export_refines {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (checked : checkOwned F candidate borrows uniqs nc = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports) {H : Heap nc} {external : Nat → Nat}
    {vs : List RVal} {ws : List Fir.Val} (hd : Sem.Forall2 (Proof.Den H) vs ws)
    (hb : Balance H external vs) :
    ResultRel H external (Fir.evalCall F k f ws)
      (evalCall { source := F, bodies := candidate, borrows, uniqs } k f vs H) := by
  obtain ⟨_, _, hbv, huv, _⟩ := checkContractOwnedFull_parts (checkOwned_contract checked)
  have hallB := borrowsValid_export hbv hexp
  have hallU := uniqsValid_export huv hexp
  exact checkOwnedFull_refines checked k hf hd
    (by rw [selectOwnedVals_all_false _ _ hallB]; exact hb)
    (fun _ hm => by rw [selectBorrowedVals_all_false _ _ hallB] at hm; cases hm)
    (fun _ hm => by rw [selectUniqueVals_all_false _ _ _ hallU] at hm; cases hm)

/-- **Reclamation for accepted maps with `@[borrowed]`, `@[unique]`, and `reset`/`reuse`** at any
exported root. -/
theorem checkOwnedFull_export_reclaims {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (checked : checkOwned F candidate borrows uniqs nc = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports) {H : Heap nc}
    {vs : List RVal} {ws : List Fir.Val} (hd : Sem.Forall2 (Proof.Den H) vs ws)
    (hb : Balance H (fun _ => 0) vs) (hh : HeapOk H) {w : Fir.Val}
    (source : Fir.evalCall F k f ws = .ok w) :
    ∃ v after released,
      evalCall { source := F, bodies := candidate, borrows, uniqs } k f vs H = .ok (v, after) ∧
      Proof.Den after v w ∧ dropAll after [v] = some released ∧
      ∀ l, l < released.size → released.cell? l = some .dead := by
  have related := checkOwnedFull_export_refines checked k hf hexp hd hb
  rw [source] at related
  obtain ⟨v, after, success, den, balance, _⟩ := related.success
  have shape := call_heap_shape { source := F, bodies := candidate, borrows, uniqs } k f H vs hh (dens_bounded hd)
  obtain ⟨heapShape, _, _⟩ := shape v after success
  obtain ⟨released, dropped, dead⟩ := dropAll_reclaims heapShape balance
  exact ⟨v, after, released, success, den, dropped, dead⟩

/-- **An accepted map with `@[borrowed]` signatures refines Fir's `evalCall`**. -/
theorem checkContractOwnedWith_refines {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} (checked : checkContractOwned F candidate borrows (natCells := nc) = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) {H : Heap nc} {external : Nat → Nat}
    {vs : List RVal} {ws : List Fir.Val} (hd : Sem.Forall2 (Proof.Den H) vs ws)
    (hb : Balance H external (selectOwnedVals (borrows.getD f []) vs))
    (hbrw : ∀ v, v ∈ selectBorrowedVals (borrows.getD f []) vs → ReachableFrom H external v) :
    ResultRel H external (Fir.evalCall F k f ws)
      (evalCall { source := F, bodies := candidate, borrows } k f vs H) :=
  checkContractOwnedFull_refines checked k hf hd hb hbrw
    (fun _ hm => by simp [Src.NatMap.getD, Src.NatMap.get?, selectUniqueVals_all_false _ [] _ rfl] at hm)

theorem checkOwnedWith_refines {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} (checked : checkOwned F candidate borrows (natCells := nc) = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) {H : Heap nc} {external : Nat → Nat}
    {vs : List RVal} {ws : List Fir.Val} (hd : Sem.Forall2 (Proof.Den H) vs ws)
    (hb : Balance H external (selectOwnedVals (borrows.getD f []) vs))
    (hbrw : ∀ v, v ∈ selectBorrowedVals (borrows.getD f []) vs → ReachableFrom H external v) :
    ResultRel H external (Fir.evalCall F k f ws)
      (evalCall { source := F, bodies := candidate, borrows } k f vs H) :=
  checkContractOwnedWith_refines (checkOwned_contract checked) k hf hd hb hbrw

/-- Exported entry points own all arguments (`borrowsValid`), so external calls refine with zero
borrow precondition. -/
theorem checkOwnedWith_export_refines {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} (checked : checkOwned F candidate borrows (natCells := nc) = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports) {H : Heap nc} {external : Nat → Nat}
    {vs : List RVal} {ws : List Fir.Val} (hd : Sem.Forall2 (Proof.Den H) vs ws)
    (hb : Balance H external vs) :
    ResultRel H external (Fir.evalCall F k f ws)
      (evalCall { source := F, bodies := candidate, borrows } k f vs H) :=
  checkOwnedFull_export_refines checked k hf hexp hd hb

/-- **Reclamation for accepted maps with `@[borrowed]` signatures** at any exported root. -/
theorem checkOwnedWith_export_reclaims {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} (checked : checkOwned F candidate borrows (natCells := nc) = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports) {H : Heap nc}
    {vs : List RVal} {ws : List Fir.Val} (hd : Sem.Forall2 (Proof.Den H) vs ws)
    (hb : Balance H (fun _ => 0) vs) (hh : HeapOk H) {w : Fir.Val}
    (source : Fir.evalCall F k f ws = .ok w) :
    ∃ v after released,
      evalCall { source := F, bodies := candidate, borrows } k f vs H = .ok (v, after) ∧
      Proof.Den after v w ∧ dropAll after [v] = some released ∧
      ∀ l, l < released.size → released.cell? l = some .dead :=
  checkOwnedFull_export_reclaims checked k hf hexp hd hb hh source

/-- **An accepted map refines Fir's `evalCall`** (generalises `checked_contract_program_refines`:
same conclusion, the premise the ownership checker). -/
theorem checkContractOwned_refines {F : Fir.Program} {candidate : Src.NatMap Code}
    (checked : checkContractOwned F candidate (natCells := nc) = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) {H : Heap nc} {external : Nat → Nat}
    {vs : List RVal} {ws : List Fir.Val} (hd : Sem.Forall2 (Proof.Den H) vs ws)
    (hb : Balance H external vs) :
    ResultRel H external (Fir.evalCall F k f ws)
      (evalCall { source := F, bodies := candidate } k f vs H) :=
  checkContractOwnedWith_refines checked k hf hd
    (by simpa [Src.NatMap.getD, Src.NatMap.get?, selectOwnedVals_nil_left] using hb)
    (fun _ hm => by simp [Src.NatMap.getD, Src.NatMap.get?, selectBorrowedVals_nil_left] at hm)

/-- **An accepted map refines Fir's `evalCall`, in either mode**: the checker run in the mode
`nc` (`checkOwned … (natCells := nc)`), the heap read in it (`Heap nc`). At `false` it is
`checkOwned_refines`. -/
theorem checkOwned_refinesN {F : Fir.Program} {candidate : Src.NatMap Code}
    (checked : checkOwned F candidate (natCells := nc) = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) {H : Heap nc} {external : Nat → Nat}
    {vs : List RVal} {ws : List Fir.Val} (hd : Sem.Forall2 (Proof.Den H) vs ws)
    (hb : Balance H external vs) :
    ResultRel H external (Fir.evalCall F k f ws)
      (evalCall { source := F, bodies := candidate } k f vs H) :=
  checkContractOwned_refines (checkOwned_contract checked) k hf hd hb

/-- **An accepted map refines Fir's `evalCall`** (generalises `checked_program_refines`). -/
theorem checkOwned_refines {F : Fir.Program} {candidate : Src.NatMap Code}
    (checked : checkOwned F candidate = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) {H : Heap} {external : Nat → Nat}
    {vs : List RVal} {ws : List Fir.Val} (hd : Sem.Forall2 (Proof.Den H) vs ws)
    (hb : Balance H external vs) :
    ResultRel H external (Fir.evalCall F k f ws)
      (evalCall { source := F, bodies := candidate } k f vs H) :=
  checkOwned_refinesN checked k hf hd hb

/-- Today's `checkOwned_refines` is `checkOwned_refinesN` at the default mode, by definitional
unfolding. -/
example : type_of% @checkOwned_refines = type_of% (@checkOwned_refinesN false) := rfl

theorem checkContractOwned_shape {F : Fir.Program} {candidate : Src.NatMap Code}
    (checked : checkContractOwned F candidate (natCells := nc) = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) {H : Heap nc} {external : Nat → Nat}
    {vs : List RVal} {ws : List Fir.Val} (hd : Sem.Forall2 (Proof.Den H) vs ws)
    (hb : Balance H external vs) (hh : HeapOk H) {w : Fir.Val}
    (source : Fir.evalCall F k f ws = .ok w) :
    ∃ v after,
      evalCall { source := F, bodies := candidate } k f vs H = .ok (v, after) ∧
      Proof.Den after v w ∧ Balance after external [v] ∧ HeapOk after ∧
      H.size ≤ after.size ∧ ExternalPreserved H after external := by
  have related := checkContractOwned_refines checked k hf hd hb
  rw [source] at related
  obtain ⟨v, after, success, den, balance, preserved⟩ := related.success
  have shape := call_heap_shape { source := F, bodies := candidate } k f H vs hh (dens_bounded hd)
  obtain ⟨heapShape, size, _⟩ := shape v after success
  exact ⟨v, after, success, den, balance, heapShape, size, preserved⟩

/-- **Reclamation for accepted maps** (generalises `checked_program_reclaims`, contract domain):
with no external owner and an ordered heap, releasing the result frees every cell. -/
theorem checkContractOwned_reclaims {F : Fir.Program} {candidate : Src.NatMap Code}
    (checked : checkContractOwned F candidate (natCells := nc) = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) {H : Heap nc} {vs : List RVal} {ws : List Fir.Val}
    (hd : Sem.Forall2 (Proof.Den H) vs ws) (hb : Balance H (fun _ => 0) vs)
    (hh : HeapOk H) {w : Fir.Val} (source : Fir.evalCall F k f ws = .ok w) :
    ∃ v after released,
      evalCall { source := F, bodies := candidate } k f vs H = .ok (v, after) ∧
      Proof.Den after v w ∧ dropAll after [v] = some released ∧
      ∀ l, l < released.size → released.cell? l = some .dead := by
  obtain ⟨v, after, success, den, balance, shape, _, _⟩ :=
    checkContractOwned_shape checked k hf hd hb hh source
  obtain ⟨released, dropped, dead⟩ := dropAll_reclaims shape balance
  exact ⟨v, after, released, success, den, dropped, dead⟩

theorem checkOwned_shape {F : Fir.Program} {candidate : Src.NatMap Code}
    (checked : checkOwned F candidate (natCells := nc) = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) {H : Heap nc} {external : Nat → Nat}
    {vs : List RVal} {ws : List Fir.Val} (hd : Sem.Forall2 (Proof.Den H) vs ws)
    (hb : Balance H external vs) (hh : HeapOk H) {w : Fir.Val}
    (source : Fir.evalCall F k f ws = .ok w) :
    ∃ v after,
      evalCall { source := F, bodies := candidate } k f vs H = .ok (v, after) ∧
      Proof.Den after v w ∧ Balance after external [v] ∧ HeapOk after ∧
      H.size ≤ after.size ∧ ExternalPreserved H after external :=
  checkContractOwned_shape (checkOwned_contract checked) k hf hd hb hh source

/-- **Reclamation for accepted maps, in either mode** (the checker and the heap in the mode `nc`).
At `false` it is `checkOwned_reclaims`. -/
theorem checkOwned_reclaimsN {F : Fir.Program} {candidate : Src.NatMap Code}
    (checked : checkOwned F candidate (natCells := nc) = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) {H : Heap nc} {vs : List RVal} {ws : List Fir.Val}
    (hd : Sem.Forall2 (Proof.Den H) vs ws) (hb : Balance H (fun _ => 0) vs)
    (hh : HeapOk H) {w : Fir.Val} (source : Fir.evalCall F k f ws = .ok w) :
    ∃ v after released,
      evalCall { source := F, bodies := candidate } k f vs H = .ok (v, after) ∧
      Proof.Den after v w ∧ dropAll after [v] = some released ∧
      ∀ l, l < released.size → released.cell? l = some .dead :=
  checkContractOwned_reclaims (checkOwned_contract checked) k hf hd hb hh source

/-- **Reclamation for accepted maps** (generalises `checked_program_reclaims`). -/
theorem checkOwned_reclaims {F : Fir.Program} {candidate : Src.NatMap Code}
    (checked : checkOwned F candidate = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) {H : Heap} {vs : List RVal} {ws : List Fir.Val}
    (hd : Sem.Forall2 (Proof.Den H) vs ws) (hb : Balance H (fun _ => 0) vs)
    (hh : HeapOk H) {w : Fir.Val} (source : Fir.evalCall F k f ws = .ok w) :
    ∃ v after released,
      evalCall { source := F, bodies := candidate } k f vs H = .ok (v, after) ∧
      Proof.Den after v w ∧ dropAll after [v] = some released ∧
      ∀ l, l < released.size → released.cell? l = some .dead :=
  checkOwned_reclaimsN checked k hf hd hb hh source

/-- Today's `checkOwned_reclaims` is `checkOwned_reclaimsN` at the default mode, by definitional
unfolding. -/
example : type_of% @checkOwned_reclaims = type_of% (@checkOwned_reclaimsN false) := rfl

/-! ## Soundness of join-point `@[unique]` checked programs (`checkOwnedJ`) -/

theorem checkBodyEJ_ok {fd : Fir.Fun} {body : Code} {borrows : BorrowSigs} {selfBorrows : List Bool}
    {uniqs : UniqSigs} {selfUniq : List Bool × Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {allowUniqReset : Bool} {duns : DunSigs}
    {selfDun : List Bool × Bool} {jUniqs : JUniq} {jDuns : JDun}
    (h : checkBodyEJ fd body borrows selfBorrows uniqs selfUniq ctors known allowUniqReset nc
      duns selfDun jUniqs jDuns = .ok ()) :
    eraseCode body = fd.body ∧
      checkCode .leaf (Ctx.entryWith (fd.params.map (·.1)) selfBorrows selfUniq.1 selfDun.1) body
        borrows uniqs selfUniq.2 ctors known jUniqs allowUniqReset nc duns selfDun.2 jDuns = .ok () := by
  unfold checkBodyEJ at h
  cases he : erases body fd.body
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
    cases h
  · simp only [he, ↓reduceIte] at h
    exact ⟨erases_sound _ _ he, h⟩

theorem checkFunsJ_ok {F : Fir.Program} {candidate : Src.NatMap Code} {borrows : BorrowSigs}
    {uniqs : UniqSigs} {allowUniqReset : Bool} {sigs : OwnSigs} :
    ∀ {fs : List Fir.FunId}, checkFunsJ F candidate fs borrows uniqs allowUniqReset nc sigs = .ok () →
      ∀ f, f ∈ fs → ∀ fd, F.fun? f = some fd → ∃ body jUniqs jDuns, candidate.get? f = some body ∧
        eraseCode body = fd.body ∧
        checkCode .leaf
          (Ctx.entryWith (fd.params.map (·.1)) (borrows.getD f []) (uniqs.getD f ([], false)).1
            (sigs.duns.getD f ([], false)).1)
          body borrows uniqs (uniqs.getD f ([], false)).2 F.ctors F.known jUniqs allowUniqReset nc
          sigs.duns (sigs.duns.getD f ([], false)).2 jDuns = .ok ()
  | [], _, _, hf, _, _ => by simp at hf
  | g :: gs, h, f, hf, fd, hfd => by
    unfold checkFunsJ at h
    cases hg : F.fun? g with
    | none => rw [hg] at h; cases h
    | some gd =>
      cases hb : candidate.get? g with
      | none => rw [hg, hb] at h; cases h
      | some body =>
        simp only [hg, hb] at h
        cases hc : checkBodyEJ gd body borrows (borrows.getD g []) uniqs (uniqs.getD g ([], false))
            F.ctors F.known allowUniqReset nc sigs.duns (sigs.duns.getD g ([], false))
            (sigs.jUniqs.getD g .leaf) (sigs.jDuns.getD g .leaf) with
        | error e => simp only [hc] at h; cases h
        | ok u =>
          simp only [hc] at h
          rcases List.mem_cons.mp hf with rfl | hf
          · have : gd = fd := Option.some.inj (hg.symm.trans hfd)
            subst this
            obtain ⟨he, ht⟩ := checkBodyEJ_ok hc
            exact ⟨body, _, _, hb, he, ht⟩
          · exact checkFunsJ_ok h f hf fd hfd

theorem checkMapEJ_ok {F : Fir.Program} {candidate : Src.NatMap Code} {borrows : BorrowSigs}
    {uniqs : UniqSigs} {sigs : OwnSigs}
    (h : checkMapEJ F candidate borrows uniqs nc sigs = .ok ()) :
    BodiesCheckedJ F candidate borrows uniqs (!mapHasEnsureUnique candidate) nc sigs.duns := by
  unfold checkMapEJ at h
  cases hs : sameShape F.funs candidate
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    cases h
  · simp only [hs, ↓reduceIte] at h
    intro f fd hf hfd
    exact checkFunsJ_ok h f (List.mem_range.mpr hf) fd hfd

theorem checkFunsJ_okS {F : Fir.Program} {candidate : Src.NatMap Code} {borrows : BorrowSigs}
    {uniqs : UniqSigs} {sigs : OwnSigs} :
    ∀ {fs : List Fir.FunId},
      checkFunsJ F candidate fs borrows uniqs (!mapHasEnsureUnique candidate) nc sigs = .ok () →
      ∀ f, f ∈ fs → ∀ fd, F.fun? f = some fd → ∃ body, candidate.get? f = some body ∧
        eraseCode body = fd.body ∧
        checkCode .leaf
          (Ctx.entryWith (fd.params.map (·.1)) (borrows.getD f []) (uniqs.getD f ([], false)).1
            (sigs.duns.getD f ([], false)).1)
          body borrows uniqs (uniqs.getD f ([], false)).2 F.ctors F.known (sigs.jUniqs.getD f .leaf)
          (!mapHasEnsureUnique candidate) nc sigs.duns (sigs.duns.getD f ([], false)).2
          (sigs.jDuns.getD f .leaf) = .ok ()
  | [], _, _, hf, _, _ => by simp at hf
  | g :: gs, h, f, hf, fd, hfd => by
    unfold checkFunsJ at h
    cases hg : F.fun? g with
    | none => rw [hg] at h; cases h
    | some gd =>
      cases hb : candidate.get? g with
      | none => rw [hg, hb] at h; cases h
      | some body =>
        simp only [hg, hb] at h
        cases hc : checkBodyEJ gd body borrows (borrows.getD g []) uniqs (uniqs.getD g ([], false))
            F.ctors F.known (!mapHasEnsureUnique candidate) nc sigs.duns
            (sigs.duns.getD g ([], false)) (sigs.jUniqs.getD g .leaf) (sigs.jDuns.getD g .leaf) with
        | error e => simp only [hc] at h; cases h
        | ok u =>
          simp only [hc] at h
          rcases List.mem_cons.mp hf with rfl | hf
          · have : gd = fd := Option.some.inj (hg.symm.trans hfd)
            subst this
            obtain ⟨he, ht⟩ := checkBodyEJ_ok hc
            exact ⟨body, hb, he, ht⟩
          · exact checkFunsJ_okS h f hf fd hfd

/-- The checker at one triple establishes the bodies at exactly that triple. -/
theorem checkMapEJ_okS {F : Fir.Program} {candidate : Src.NatMap Code} {borrows : BorrowSigs}
    {uniqs : UniqSigs} {sigs : OwnSigs}
    (h : checkMapEJ F candidate borrows uniqs nc sigs = .ok ()) :
    BodiesCheckedS F candidate borrows uniqs nc sigs := by
  unfold checkMapEJ at h
  cases hs : sameShape F.funs candidate
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
    cases h
  · simp only [hs, ↓reduceIte] at h
    intro f fd hf hfd
    exact checkFunsJ_okS h f (List.mem_range.mpr hf) fd hfd

theorem checkOwnedJ_parts {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {sigs : OwnSigs}
    (h : checkOwnedJ F candidate borrows uniqs nc sigs = true) :
    programDomain F = true ∧ checkBoolPins F = true ∧ BodiesCheckedS F candidate borrows uniqs nc sigs ∧
      borrowsValid F borrows = true ∧ uniqsValid F borrows uniqs = true ∧
      dunsValid F borrows uniqs sigs.duns = true := by
  simp only [checkOwnedJ, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, checkMapEJ_okS (except_isOk h.2), h.1.1.1.2, h.1.1.2, h.1.2⟩

/-! ### The producer's triple `ownSigs`

Candidate C (`ownSigsC`) passes whenever the inferring checker accepts; `ownSigs` returns the first
candidate that passes, so it passes too. -/

@[simp] theorem ownSigsC_duns {F : Fir.Program} {candidate : Src.NatMap Code} {borrows : BorrowSigs}
    {uniqs : UniqSigs} : (ownSigsC F candidate borrows uniqs nc).duns = .leaf := rfl

@[simp] theorem ownSigsC_jDuns {F : Fir.Program} {candidate : Src.NatMap Code} {borrows : BorrowSigs}
    {uniqs : UniqSigs} : (ownSigsC F candidate borrows uniqs nc).jDuns = .leaf := rfl

/-! The lookups below are proved by structural case analysis on the trie and on `Nat` bits, without
`omega`, `LawfulBEq` or the `Nodup`/`mem_range` library lemmas, so the admission theorems built on
`ownSigs` depend on `propext` alone. -/

private theorem natMap_get?_parts {α : Type} (m : Src.NatMap α) (k : Nat) :
    m.get? k = (Src.NatMap.node m.parts.1 m.parts.2.1 m.parts.2.2).get? k := by
  cases m with
  | node v z o => rfl
  | leaf =>
    rw [Src.NatMap.get?_node_eq]
    show none = (if k == 0 then none else if k % 2 == 0 then Src.NatMap.leaf.get? (k / 2)
      else Src.NatMap.leaf.get? (k / 2))
    cases k == 0 <;> cases k % 2 == 0 <;> rfl

private theorem eq_of_halves {k k' : Nat} (hd : k' / 2 = k / 2) (hm : k' % 2 = k % 2) : k' = k := by
  rw [← Nat.div_add_mod k', ← Nat.div_add_mod k, hd, hm]

private theorem ne_zero_of_beq {k : Nat} (h : (k == 0) = false) : k ≠ 0 :=
  fun hk => by rw [hk] at h; cases h

private theorem mod_two_eq_one {k : Nat} (h : (k % 2 == 0) = false) : k % 2 = 1 := by
  have hlt : k % 2 < 2 := Nat.mod_lt k Nat.zero_lt_two
  match hk : k % 2, hlt with
  | 0, _ => rw [hk] at h; cases h
  | 1, _ => rfl
  | n + 2, hl =>
    exact (Nat.not_succ_le_zero n (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hl))).elim

private theorem natMap_setF_get?_self {α : Type} :
    ∀ (fuel : Nat) (m : Src.NatMap α) (k : Nat) (x : Option α), k < fuel →
      (Src.NatMap.setF fuel m k x).get? k = x
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, m, k, x, h => by
    rw [Src.NatMap.setF_succ_eq]
    generalize m.parts = p
    obtain ⟨v, z, o⟩ := p
    dsimp only
    cases hk0 : k == 0 with
    | true => simp only [Src.NatMap.get?_node_eq, hk0, ↓reduceIte]
    | false =>
      have hlt : k / 2 < fuel := Nat.lt_of_lt_of_le
        (Nat.div_lt_self (Nat.pos_of_ne_zero (ne_zero_of_beq hk0)) (by decide))
        (Nat.le_of_lt_succ h)
      cases he : k % 2 == 0 with
      | true =>
        simp only [Src.NatMap.get?_node_eq, hk0, he, Bool.false_eq_true, ↓reduceIte]
        exact natMap_setF_get?_self fuel z (k / 2) x hlt
      | false =>
        simp only [Src.NatMap.get?_node_eq, hk0, he, Bool.false_eq_true, ↓reduceIte]
        exact natMap_setF_get?_self fuel o (k / 2) x hlt

private theorem natMap_setF_get?_ne {α : Type} :
    ∀ (fuel : Nat) (m : Src.NatMap α) (k : Nat) (x : Option α) (k' : Nat), k < fuel → k' ≠ k →
      (Src.NatMap.setF fuel m k x).get? k' = m.get? k'
  | 0, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, m, k, x, k', h, hne => by
    rw [natMap_get?_parts m k', Src.NatMap.setF_succ_eq]
    generalize m.parts = p
    obtain ⟨v, z, o⟩ := p
    dsimp only
    cases hk0 : k == 0 with
    | true =>
      cases hk'0 : k' == 0 with
      | true => exact absurd ((of_decide_eq_true hk'0).trans (of_decide_eq_true hk0).symm) hne
      | false => simp only [Src.NatMap.get?_node_eq, hk'0, Bool.false_eq_true, ↓reduceIte]
    | false =>
      have hlt : k / 2 < fuel := Nat.lt_of_lt_of_le
        (Nat.div_lt_self (Nat.pos_of_ne_zero (ne_zero_of_beq hk0)) (by decide))
        (Nat.le_of_lt_succ h)
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hk'0 : k' == 0 with
      | true =>
        cases k % 2 == 0 with
        | true => simp only [Src.NatMap.get?_node_eq, hk'0, ↓reduceIte]
        | false => simp only [Src.NatMap.get?_node_eq, hk'0, Bool.false_eq_true, ↓reduceIte]
      | false =>
        cases he : k % 2 == 0 with
        | true =>
          cases he' : k' % 2 == 0 with
          | true =>
            simp only [Src.NatMap.get?_node_eq, hk'0, he', Bool.false_eq_true, ↓reduceIte]
            refine natMap_setF_get?_ne fuel z (k / 2) x (k' / 2) hlt fun hd => hne ?_
            exact eq_of_halves hd ((of_decide_eq_true he').trans (of_decide_eq_true he).symm)
          | false => simp only [Src.NatMap.get?_node_eq, hk'0, he', Bool.false_eq_true, ↓reduceIte]
        | false =>
          cases he' : k' % 2 == 0 with
          | true => simp only [Src.NatMap.get?_node_eq, hk'0, he', Bool.false_eq_true, ↓reduceIte]
          | false =>
            simp only [Src.NatMap.get?_node_eq, hk'0, he', Bool.false_eq_true, ↓reduceIte]
            refine natMap_setF_get?_ne fuel o (k / 2) x (k' / 2) hlt fun hd => hne ?_
            exact eq_of_halves hd ((mod_two_eq_one he').trans (mod_two_eq_one he).symm)


private theorem natMap_get?_insert_self {α : Type} (m : Src.NatMap α) (k : Nat) (x : α) :
    (m.insert k x).get? k = some x :=
  natMap_setF_get?_self (k + 1) m k (some x) (Nat.lt_succ_self k)

private theorem natMap_get?_insert_ne {α : Type} (m : Src.NatMap α) {k k' : Nat} (x : α)
    (h : k' ≠ k) : (m.insert k x).get? k' = m.get? k' :=
  natMap_setF_get?_ne (k + 1) m k (some x) k' (Nat.lt_succ_self k) h

private theorem foldl_append_c {α β : Type} (f : β → α → β) :
    ∀ (l₁ l₂ : List α) (b : β), (l₁ ++ l₂).foldl f b = l₂.foldl f (l₁.foldl f b)
  | [], _, _ => rfl
  | a :: l₁, l₂, b => foldl_append_c f l₁ l₂ (f b a)

private theorem lt_of_mem_range : ∀ {n f : Nat}, f ∈ List.range n → f < n
  | 0, _, h => by rw [List.range_zero] at h; cases h
  | n + 1, f, h => by
    rw [List.range_succ, List.mem_append, List.mem_singleton] at h
    cases h with
    | inl h => exact Nat.lt_succ_of_lt (lt_of_mem_range h)
    | inr h => rw [h]; exact Nat.lt_succ_self n

private theorem all_eq_true_of {β : Type} {p : β → Bool} :
    ∀ {l : List β}, (∀ x, x ∈ l → p x = true) → l.all p = true
  | [], _ => rfl
  | a :: l, h => by
    rw [List.all_cons, h a List.mem_cons_self,
      all_eq_true_of fun x hx => h x (List.mem_cons_of_mem a hx)]
    rfl

private theorem foldl_ownSigs_range_get? (F : Fir.Program) (candidate : Src.NatMap Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (acc : Src.NatMap JUniq) :
    ∀ (n : Nat) {f : Nat} {fd : Fir.Fun} {body : Code}, f < n → F.fun? f = some fd →
      candidate.get? f = some body →
      ((List.range n).foldl (init := acc) fun m g =>
        match F.fun? g, candidate.get? g with
        | some fd', some body' =>
          m.insert g (effectiveJUniq fd' body' borrows (borrows.getD g []) uniqs
            (uniqs.getD g ([], false)) F.ctors F.known (!mapHasEnsureUnique candidate) nc)
        | _, _ => m).get? f =
        some (effectiveJUniq fd body borrows (borrows.getD f []) uniqs (uniqs.getD f ([], false))
          F.ctors F.known (!mapHasEnsureUnique candidate) nc)
  | 0, _, _, _, hf, _, _ => absurd hf (Nat.not_lt_zero _)
  | n + 1, f, fd, body, hf, hfd, hbody => by
    rw [List.range_succ, foldl_append_c, List.foldl_cons, List.foldl_nil]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hf) with
    | inr he =>
      subst he
      rw [hfd, hbody]
      exact natMap_get?_insert_self _ _ _
    | inl hlt =>
      have ih := foldl_ownSigs_range_get? F candidate borrows uniqs acc n hlt hfd hbody
      cases F.fun? n with
      | none => exact ih
      | some _ =>
        cases candidate.get? n with
        | none => exact ih
        | some _ => rw [natMap_get?_insert_ne _ _ (Nat.ne_of_lt hlt)]; exact ih

/-- `ownSigsC` holds, for each numbered function, the join masks `effectiveJUniq` selects. -/
theorem ownSigsC_jUniqs_getD {F : Fir.Program} {candidate : Src.NatMap Code} {borrows : BorrowSigs}
    {uniqs : UniqSigs} {f : Nat} {fd : Fir.Fun} {body : Code}
    (hf : f < F.size) (hfd : F.fun? f = some fd) (hbody : candidate.get? f = some body) :
    (ownSigsC F candidate borrows uniqs nc).jUniqs.getD f .leaf =
      effectiveJUniq fd body borrows (borrows.getD f []) uniqs (uniqs.getD f ([], false))
        F.ctors F.known (!mapHasEnsureUnique candidate) nc := by
  have h : (ownSigsC F candidate borrows uniqs nc).jUniqs.get? f = _ :=
    foldl_ownSigs_range_get? (nc := nc) F candidate borrows uniqs .leaf F.size hf hfd hbody
  change ((ownSigsC F candidate borrows uniqs nc).jUniqs.get? f).getD .leaf = _
  rw [h]
  rfl

theorem checkBodyEJ_effective_iff {fd : Fir.Fun} {body : Code} {borrows : BorrowSigs}
    {selfBorrows : List Bool} {uniqs : UniqSigs} {selfUniq : List Bool × Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {allowUniqReset : Bool} :
    checkBodyEJ fd body borrows selfBorrows uniqs selfUniq ctors known allowUniqReset nc .leaf
        ([], false)
        (effectiveJUniq fd body borrows selfBorrows uniqs selfUniq ctors known allowUniqReset nc)
        .leaf = .ok () ↔
      checkBodyE fd body borrows selfBorrows uniqs selfUniq ctors known allowUniqReset nc = .ok () := by
  unfold checkBodyEJ checkBodyE effectiveJUniq
  cases he : erases body fd.body
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor <;> intro h <;> cases h
  · simp only [↓reduceIte]
    cases hju : checkCode .leaf (Ctx.entryWith (fd.params.map (·.1)) selfBorrows selfUniq.1) body
        borrows uniqs selfUniq.2 ctors known
        (inferJUniq (Ctx.entryWith (fd.params.map (·.1)) selfBorrows selfUniq.1) body borrows uniqs
          ctors known nc)
        allowUniqReset nc with
    | ok u => cases u; simp [hju, Except.isOk, Except.toBool]
    | error e =>
      cases hleaf : checkCode .leaf (Ctx.entryWith (fd.params.map (·.1)) selfBorrows selfUniq.1) body
          borrows uniqs selfUniq.2 ctors known .leaf allowUniqReset nc with
      | ok u => cases u; simp [hleaf, Except.isOk, Except.toBool]
      | error e' => simp [hleaf, Except.isOk, Except.toBool]

private theorem checkFunsJ_ownSigsC_iff {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} :
    ∀ (fs : List Fir.FunId), (∀ f, f ∈ fs → f < F.size) →
      (checkFunsJ F candidate fs borrows uniqs (!mapHasEnsureUnique candidate) nc
          (ownSigsC F candidate borrows uniqs nc) = .ok () ↔
        checkFuns F candidate fs borrows uniqs (!mapHasEnsureUnique candidate) nc = .ok ())
  | [], _ => by simp [checkFunsJ, checkFuns]
  | g :: gs, hrange => by
    have ih := checkFunsJ_ownSigsC_iff (F := F) (candidate := candidate) (borrows := borrows)
      (uniqs := uniqs) gs (fun f hf => hrange f (List.mem_cons_of_mem g hf))
    unfold checkFunsJ checkFuns
    cases hg : F.fun? g with
    | none => simp
    | some gd =>
      cases hb : candidate.get? g with
      | none => simp
      | some body =>
        have key : checkBodyEJ gd body borrows (borrows.getD g []) uniqs (uniqs.getD g ([], false))
            F.ctors F.known (!mapHasEnsureUnique candidate) nc
            (ownSigsC F candidate borrows uniqs nc).duns
            ((ownSigsC F candidate borrows uniqs nc).duns.getD g ([], false))
            ((ownSigsC F candidate borrows uniqs nc).jUniqs.getD g .leaf)
            ((ownSigsC F candidate borrows uniqs nc).jDuns.getD g .leaf) =
          checkBodyEJ gd body borrows (borrows.getD g []) uniqs (uniqs.getD g ([], false))
            F.ctors F.known (!mapHasEnsureUnique candidate) nc .leaf ([], false)
            (effectiveJUniq gd body borrows (borrows.getD g []) uniqs (uniqs.getD g ([], false))
              F.ctors F.known (!mapHasEnsureUnique candidate) nc) .leaf := by
          rw [ownSigsC_jUniqs_getD (hrange g List.mem_cons_self) hg hb]
          rfl
        simp only [key]
        cases hc : checkBodyE gd body borrows (borrows.getD g []) uniqs (uniqs.getD g ([], false))
            F.ctors F.known (!mapHasEnsureUnique candidate) nc with
        | ok u =>
          cases u
          rw [checkBodyEJ_effective_iff.mpr hc]
          exact ih
        | error e =>
          cases hcj : checkBodyEJ gd body borrows (borrows.getD g []) uniqs
              (uniqs.getD g ([], false)) F.ctors F.known (!mapHasEnsureUnique candidate) nc .leaf
              ([], false)
              (effectiveJUniq gd body borrows (borrows.getD g []) uniqs (uniqs.getD g ([], false))
                F.ctors F.known (!mapHasEnsureUnique candidate) nc) .leaf with
          | ok u =>
            cases u
            rw [checkBodyEJ_effective_iff.mp hcj] at hc
            cases hc
          | error e' => simp

theorem dunsValid_leaf (F : Fir.Program) (borrows : BorrowSigs) (uniqs : UniqSigs) :
    dunsValid F borrows uniqs .leaf = true := by
  unfold dunsValid
  rw [Bool.and_eq_true]
  refine ⟨all_eq_true_of fun _ _ => rfl, all_eq_true_of fun f _ => ?_⟩
  cases F.fun? f <;> rfl

/-- At candidate C the checker's body check decides exactly what the inferring
checker's does. -/
theorem checkMapEJ_ownSigsC_isOk {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} :
    (checkMapEJ F candidate borrows uniqs nc (ownSigsC F candidate borrows uniqs nc)).isOk =
      (checkMapE F candidate borrows uniqs nc).isOk := by
  have hmap : checkMapEJ F candidate borrows uniqs nc (ownSigsC F candidate borrows uniqs nc) = .ok () ↔
      checkMapE F candidate borrows uniqs nc = .ok () := by
    unfold checkMapEJ checkMapE
    cases hs : sameShape F.funs candidate
    · constructor <;> intro h <;> cases h
    · simp only [↓reduceIte]
      exact checkFunsJ_ownSigsC_iff _ (fun _ hf => lt_of_mem_range hf)
  cases h1 : checkMapE F candidate borrows uniqs nc with
  | ok u => cases u; rw [hmap.mpr h1]
  | error e =>
    cases h2 : checkMapEJ F candidate borrows uniqs nc (ownSigsC F candidate borrows uniqs nc) with
    | ok u => cases u; rw [hmap.mp h2] at h1; cases h1
    | error e' => rfl

theorem ownSigsC_accepts {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (h : (checkMapE F candidate borrows uniqs nc).isOk = true) :
    sigsAccepted F candidate borrows uniqs nc (ownSigsC F candidate borrows uniqs nc) = true := by
  simp only [sigsAccepted, Bool.and_eq_true]
  exact ⟨by rw [ownSigsC_duns]; exact dunsValid_leaf F borrows uniqs,
    checkMapEJ_ownSigsC_isOk.trans h⟩

/-- Whenever the inferring checker accepts the bodies, the producer's triple passes the two
signature-dependent conjuncts of `checkOwnedJ`. -/
theorem ownSigs_accepts {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (h : (checkMapE F candidate borrows uniqs nc).isOk = true) :
    dunsValid F borrows uniqs (ownSigs F candidate borrows uniqs nc).duns = true ∧
      (checkMapEJ F candidate borrows uniqs nc (ownSigs F candidate borrows uniqs nc)).isOk =
        true := by
  have hs : sigsAccepted F candidate borrows uniqs nc (ownSigs F candidate borrows uniqs nc) =
      true := by
    unfold ownSigs
    dsimp only
    split
    · assumption
    · exact ownSigsC_accepts h
  simpa only [sigsAccepted, Bool.and_eq_true] using hs

/-- Every map the inferring checker accepts is accepted at the producer's triple. -/
theorem checkOwnedJ_ownSigs_of_checkOwned {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (h : checkOwned F candidate borrows uniqs nc = true) :
    checkOwnedJ F candidate borrows uniqs nc (ownSigs F candidate borrows uniqs nc) = true := by
  simp only [checkOwned, Bool.and_eq_true] at h
  obtain ⟨hd, hm⟩ := ownSigs_accepts h.2
  simp only [checkOwnedJ, Bool.and_eq_true]
  exact ⟨⟨h.1, hd⟩, hm⟩

/-- Every map the contract-aware inferring checker accepts is accepted at the producer's
triple. -/
theorem checkContractOwnedJ_ownSigs_of_checkContractOwned {F : Fir.Program}
    {candidate : Src.NatMap Code} {borrows : BorrowSigs} {uniqs : UniqSigs}
    (h : checkContractOwned F candidate borrows uniqs nc = true) :
    checkContractOwnedJ F candidate borrows uniqs nc (ownSigs F candidate borrows uniqs nc) =
      true := by
  simp only [checkContractOwned, Bool.and_eq_true] at h
  obtain ⟨hd, hm⟩ := ownSigs_accepts h.2
  simp only [checkContractOwnedJ, Bool.and_eq_true]
  exact ⟨⟨h.1, hd⟩, hm⟩

theorem checkOwnedJ_contract {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {sigs : OwnSigs}
    (h : checkOwnedJ F candidate borrows uniqs nc sigs = true) :
    checkContractOwnedJ F candidate borrows uniqs nc sigs = true := by
  simp only [checkOwnedJ, checkContractOwnedJ, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨⟨programDomain_implies_contractProgramDomain h.1.1.1.1.1, h.1.1.1.1.2⟩, h.1.1.1.2⟩,
    h.1.1.2⟩, h.1.2⟩, h.2⟩

theorem checkContractOwnedJ_parts {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {sigs : OwnSigs}
    (h : checkContractOwnedJ F candidate borrows uniqs nc sigs = true) :
    contractProgramDomain F = true ∧ checkBoolPins F = true ∧ borrowsValid F borrows = true ∧
      uniqsValid F borrows uniqs = true ∧ dunsValid F borrows uniqs sigs.duns = true ∧
      BodiesCheckedJ F candidate borrows uniqs (!mapHasEnsureUnique candidate) nc sigs.duns := by
  simp only [checkContractOwnedJ, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, checkMapEJ_ok (except_isOk h.2)⟩

theorem ownedJ_refines {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {sigs : OwnSigs}
    (checked : checkContractOwnedJ F candidate borrows uniqs nc sigs = true) :
    ∀ k, AtClockOwned F candidate k borrows uniqs (!mapHasEnsureUnique candidate) nc sigs.duns := by
  obtain ⟨domain, pins, _, _, _, bodies⟩ := checkContractOwnedJ_parts checked
  exact owned_refines_of_J domain (checkBoolPins_sound pins) bodies

theorem zipAnd_all_false_left : ∀ (us ds : List Bool),
    us.all (!·) = true → (zipAnd us ds).all (!·) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | u :: us, d :: ds, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases u with
    | true => simp at h
    | false =>
      simp only [zipAnd, Bool.false_and, List.all_cons, Bool.not_false, Bool.true_and]
      exact zipAnd_all_false_left us ds h.2

/-- Exported entry points refine Fir at any signature triple the checker accepts: exports own
all arguments and assume no `@[unique]` (hence no deep-uniqueness) precondition. -/
theorem checkOwnedJ_export_refines {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {sigs : OwnSigs}
    (checked : checkOwnedJ F candidate borrows uniqs nc sigs = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports)
    {H : Heap nc} {external : Nat → Nat} {vs : List RVal} {ws : List Fir.Val}
    (hd : Sem.Forall2 (Proof.Den H) vs ws) (hb : Balance H external vs) :
    ResultRel H external (Fir.evalCall F k f ws)
      (evalCall { source := F, bodies := candidate, borrows, uniqs } k f vs H) := by
  have hc := checkOwnedJ_contract checked
  obtain ⟨domain, _, hbv, huv, _, bodies⟩ := checkContractOwnedJ_parts hc
  have hbrwAll := borrowsValid_export hbv hexp
  have huniqAll := uniqsValid_export huv hexp
  have hdunAll := zipAnd_all_false_left _ (sigs.duns.getD f ([], false)).1 huniqAll
  exact (owned_call_of_smaller_full_J domain bodies (fun j _ => ownedJ_refines hc j) hf hd
    (by simpa [selectOwnedVals_all_false _ _ hbrwAll] using hb)
    (fun _ hm => by simp [selectBorrowedVals_all_false _ _ hbrwAll] at hm)
    (fun _ hm => by simp [selectUniqueVals_all_false _ _ _ huniqAll] at hm)
    (fun _ hm => by simp [selectUniqueVals_all_false _ _ _ hdunAll] at hm)
    (priv := fun _ => False) (IsoClosed.empty H) (fun _ h => False.elim h)).toResultRel

theorem checkOwnedJ_export_reclaims {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {sigs : OwnSigs}
    (checked : checkOwnedJ F candidate borrows uniqs nc sigs = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports)
    {H : Heap nc} {vs : List RVal} {ws : List Fir.Val}
    (hd : Sem.Forall2 (Proof.Den H) vs ws) (hb : Balance H (fun _ => 0) vs)
    (hh : HeapOk H) {w : Fir.Val} (source : Fir.evalCall F k f ws = .ok w) :
    ∃ v after released,
      evalCall { source := F, bodies := candidate, borrows, uniqs } k f vs H = .ok (v, after) ∧
      Proof.Den after v w ∧ dropAll after [v] = some released ∧
      ∀ l, l < released.size → released.cell? l = some .dead := by
  have related := checkOwnedJ_export_refines checked k hf hexp hd hb
  rw [source] at related
  obtain ⟨v, after, success, den, balance, _⟩ := related.success
  have shape := call_heap_shape { source := F, bodies := candidate, borrows, uniqs } k f H vs hh (dens_bounded hd)
  obtain ⟨heapShape, _, _⟩ := shape v after success
  obtain ⟨released, dropped, dead⟩ := dropAll_reclaims heapShape balance
  exact ⟨v, after, released, success, den, dropped, dead⟩

/-! ## Contract-admitted refinement, reclamation, and written mode guarantee (O1, T2) -/

/-- Exported entry points own all arguments and assume zero `@unique` preconditions under
`checkContractOwned`, so contract-annotated programs refine Fir unconditionally at every export. -/
theorem checkContractOwnedFull_export_refines {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (checked : checkContractOwned F candidate borrows uniqs nc = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports) {H : Heap nc} {external : Nat → Nat}
    {vs : List RVal} {ws : List Fir.Val} (hd : Sem.Forall2 (Proof.Den H) vs ws)
    (hb : Balance H external vs) :
    ResultRel H external (Fir.evalCall F k f ws)
      (evalCall { source := F, bodies := candidate, borrows, uniqs } k f vs H) := by
  obtain ⟨_, _, hbv, huv, _⟩ := checkContractOwnedFull_parts checked
  have hallB := borrowsValid_export hbv hexp
  have hallU := uniqsValid_export huv hexp
  exact checkContractOwnedFull_refines checked k hf hd
    (by rw [selectOwnedVals_all_false _ _ hallB]; exact hb)
    (fun _ hm => by rw [selectBorrowedVals_all_false _ _ hallB] at hm; cases hm)
    (fun _ hm => by rw [selectUniqueVals_all_false _ _ _ hallU] at hm; cases hm)

/-- **Leak-freedom / reclamation for contract-admitted programs** at any exported root. -/
theorem checkContractOwnedFull_export_reclaims {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (checked : checkContractOwned F candidate borrows uniqs nc = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports) {H : Heap nc}
    {vs : List RVal} {ws : List Fir.Val} (hd : Sem.Forall2 (Proof.Den H) vs ws)
    (hb : Balance H (fun _ => 0) vs) (hh : HeapOk H) {w : Fir.Val}
    (source : Fir.evalCall F k f ws = .ok w) :
    ∃ v after released,
      evalCall { source := F, bodies := candidate, borrows, uniqs } k f vs H = .ok (v, after) ∧
      Proof.Den after v w ∧ dropAll after [v] = some released ∧
      ∀ l, l < released.size → released.cell? l = some .dead := by
  have related := checkContractOwnedFull_export_refines checked k hf hexp hd hb
  rw [source] at related
  obtain ⟨v, after, success, den, balance, _⟩ := related.success
  have shape := call_heap_shape { source := F, bodies := candidate, borrows, uniqs } k f H vs hh (dens_bounded hd)
  obtain ⟨heapShape, _, _⟩ := shape v after success
  obtain ⟨released, dropped, dead⟩ := dropAll_reclaims heapShape balance
  exact ⟨v, after, released, success, den, dropped, dead⟩

private theorem headD_eq_getD_zero {α : Type} (xs : List α) (d : α) :
    xs.headD d = xs.getD 0 d := by
  cases xs <;> rfl

private theorem getD_tail_eq_getD_succ {α : Type} (xs : List α) (i : Nat) (d : α) :
    xs.tail.getD i d = xs.getD (i + 1) d := by
  cases xs <;> simp [List.getD]

/-- Specification of `writtenParamsHonouredE`: every parameter index `i < ps.length` with written
`@borrowed` has `bs.getD i false = true`, and every written non-borrowed `@unique` has
`us.getD i false = true`. -/
theorem writtenParamsHonouredE_ok {who : String} :
    ∀ {idx : Nat} {ps : List (Fir.Var × Fir.Rep)} {cs : List Ixon.V3.BinderMode}
      {bs us : List Bool},
      writtenParamsHonouredE who idx ps cs bs us = .ok () →
      ∀ i, i < ps.length →
        ((cs.getD i .many).isBorrowed = true → bs.getD i false = true) ∧
        ((cs.getD i .many).isUnique = true → (cs.getD i .many).isBorrowed = false →
          us.getD i false = true)
  | _, [], _, _, _, _, i, hi => by simp at hi
  | idx, (v, rep) :: ps, cs, bs, us, h, i, hi => by
    unfold writtenParamsHonouredE at h
    dsimp only at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · next hnb =>
      simp only [bind, Except.bind] at h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · next hnu =>
        cases i with
        | zero =>
          rw [← headD_eq_getD_zero cs .many, ← headD_eq_getD_zero bs false, ← headD_eq_getD_zero us false]
          constructor
          · intro hcb
            cases hb0 : bs.headD false
            · rw [hcb, hb0] at hnb; exact absurd rfl hnb
            · rfl
          · intro hcu hnotb
            cases hu0 : us.headD false
            · rw [hcu, hnotb, hu0] at hnu; exact absurd rfl hnu
            · rfl
        | succ j =>
          have hj : j < ps.length := by simpa using hi
          have ih := writtenParamsHonouredE_ok h j hj
          simpa only [getD_tail_eq_getD_succ] using ih

theorem writtenFunHonouredE_ok {isExport : Bool} {f : Fir.FunId} {fd : Fir.Fun}
    {bs us : List Bool} {retU : Bool}
    (h : writtenFunHonouredE isExport f fd bs us retU = .ok ()) :
    (isExport = false → ∀ i, i < fd.params.length →
      ((fd.contracts.getD i .many).isBorrowed = true → bs.getD i false = true) ∧
      ((fd.contracts.getD i .many).isUnique = true → (fd.contracts.getD i .many).isBorrowed = false →
        us.getD i false = true)) ∧
    (fd.result.isUnique = true → retU = true) := by
  unfold writtenFunHonouredE at h
  cases isExport with
  | true =>
    simp only [↓reduceIte, pure, Except.pure] at h
    refine ⟨(fun hc => by cases hc), ?_⟩
    intro hr
    cases hru : retU
    · simp [hr, hru, throw, throwThe, MonadExceptOf.throw] at h
    · rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    cases hp : writtenParamsHonouredE (writtenLabel f fd) 0 fd.params fd.contracts bs us with
    | error e => simp [hp] at h
    | ok u =>
      cases u
      simp only [hp] at h
      refine ⟨fun _ => writtenParamsHonouredE_ok hp, ?_⟩
      intro hr
      cases hru : retU
      · simp [hr, hru, throw, throwThe, MonadExceptOf.throw] at h
      · rfl

theorem writtenFunsHonouredE_ok {F : Fir.Program} {borrows : BorrowSigs} {uniqs : UniqSigs} :
    ∀ {fs : List Fir.FunId}, writtenFunsHonouredE F borrows uniqs fs = .ok () →
      ∀ f, f ∈ fs → ∀ fd, F.fun? f = some fd →
        (f ∉ F.exports → ∀ i, i < fd.params.length →
          ((fd.contracts.getD i .many).isBorrowed = true → (borrows.getD f []).getD i false = true) ∧
          ((fd.contracts.getD i .many).isUnique = true → (fd.contracts.getD i .many).isBorrowed = false →
            (uniqs.getD f ([], false)).1.getD i false = true)) ∧
        (fd.result.isUnique = true → (uniqs.getD f ([], false)).2 = true)
  | [], _, _, hm, _, _ => by cases hm
  | g :: gs, h, f, hm, fd, hfd => by
    unfold writtenFunsHonouredE at h
    cases hg : F.fun? g with
    | none =>
      simp only [hg] at h
      rcases List.mem_cons.mp hm with rfl | hm'
      · rw [hg] at hfd; cases hfd
      · exact writtenFunsHonouredE_ok h f hm' fd hfd
    | some gd =>
      simp only [hg, bind, Except.bind] at h
      cases hfun : writtenFunHonouredE (F.exports.contains g) g gd (borrows.getD g [])
          (uniqs.getD g ([], false)).1 (uniqs.getD g ([], false)).2 with
      | error e => rw [hfun] at h; cases h
      | ok u =>
        cases u
        rw [hfun] at h
        rcases List.mem_cons.mp hm with rfl | hm'
        · have : gd = fd := Option.some.inj (hg.symm.trans hfd)
          subst this
          obtain ⟨hp, hr⟩ := writtenFunHonouredE_ok hfun
          refine ⟨fun hnot => hp ?_, hr⟩
          cases hc : F.exports.contains f
          · rfl
          · exact absurd (List.contains_iff_mem.mp hc) hnot
        · exact writtenFunsHonouredE_ok h f hm' fd hfd

/-- **Theorem T2 (Written modes are honoured):** when `writtenHonoured F borrows uniqs = true`,
every non-exported function's written `@borrowed` parameters are in `borrows`, its written
`@unique` parameters are in `uniqs`, and every function's written `@unique` result is in `uniqs`. -/
theorem writtenHonoured_spec {F : Fir.Program} {borrows : BorrowSigs} {uniqs : UniqSigs}
    (h : writtenHonoured F borrows uniqs = true) {f : Fir.FunId} (hf : f < F.size)
    {fd : Fir.Fun} (hfd : F.fun? f = some fd) :
    (f ∉ F.exports → ∀ i, i < fd.params.length →
      ((fd.contracts.getD i .many).isBorrowed = true → (borrows.getD f []).getD i false = true) ∧
      ((fd.contracts.getD i .many).isUnique = true → (fd.contracts.getD i .many).isBorrowed = false →
        (uniqs.getD f ([], false)).1.getD i false = true)) ∧
    (fd.result.isUnique = true → (uniqs.getD f ([], false)).2 = true) :=
  writtenFunsHonouredE_ok (except_isOk h) f (List.mem_range.mpr hf) fd hfd

/-- Refinement for `checkContractOwnedHonoured` at any exported root (T1 + T2). -/
theorem checkContractOwnedHonoured_export_refines {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (checked : checkContractOwnedHonoured F candidate borrows uniqs nc = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports) {H : Heap nc} {external : Nat → Nat}
    {vs : List RVal} {ws : List Fir.Val} (hd : Sem.Forall2 (Proof.Den H) vs ws)
    (hb : Balance H external vs) :
    ResultRel H external (Fir.evalCall F k f ws)
      (evalCall { source := F, bodies := candidate, borrows, uniqs } k f vs H) := by
  simp only [checkContractOwnedHonoured, Bool.and_eq_true] at checked
  exact checkContractOwnedFull_export_refines checked.1 k hf hexp hd hb

/-- Reclamation for `checkContractOwnedHonoured` at any exported root (T1 + T2). -/
theorem checkContractOwnedHonoured_export_reclaims {F : Fir.Program} {candidate : Src.NatMap Code}
    {borrows : BorrowSigs} {uniqs : UniqSigs}
    (checked : checkContractOwnedHonoured F candidate borrows uniqs nc = true) (k : Nat)
    {f : Fir.FunId} (hf : f < F.size) (hexp : f ∈ F.exports) {H : Heap nc}
    {vs : List RVal} {ws : List Fir.Val} (hd : Sem.Forall2 (Proof.Den H) vs ws)
    (hb : Balance H (fun _ => 0) vs) (hh : HeapOk H) {w : Fir.Val}
    (source : Fir.evalCall F k f ws = .ok w) :
    ∃ v after released,
      evalCall { source := F, bodies := candidate, borrows, uniqs } k f vs H = .ok (v, after) ∧
      Proof.Den after v w ∧ dropAll after [v] = some released ∧
      ∀ l, l < released.size → released.cell? l = some .dead := by
  simp only [checkContractOwnedHonoured, Bool.and_eq_true] at checked
  exact checkContractOwnedFull_export_reclaims checked.1 k hf hexp hd hb hh source

end IxCC.Own.Plain
