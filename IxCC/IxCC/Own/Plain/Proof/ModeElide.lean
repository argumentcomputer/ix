import IxCC.Own.Plain.ModeElide
import IxCC.Own.Plain.Proof.Owned.DeepUniq
import IxCC.Own.Plain.Proof.NoRcEval
import IxCC.Own.Rc.Unique

/-! # Soundness of Static Mode Elision & Fail-Closed `DefAsserts` Checks

Certifies:
1. **`erase_elideModeCode`**: `elideModeCode` unconditionally preserves FIR erasure.
2. **`evalEnsureUnique_of_unique` & `evalEnsureUnique_of_imm`**: replacing
   `.ensureUnique dst src k` with `.bind dst (.arg (.var src)) k` on a unique
   (`uniqueOf H (.loc l) = true`) or immediate value is exact operational equality
   (zero COW fallback!).
3. **`evalResetMask_uniq_eq`**: promoting `.reset s x ctor fields false` to `uniq = true`
   on a unique cell (`uniqueOf H (.loc l) = true`) is exact operational equality
   (zero dynamic `rc == 1` branch!).
4. **`evalReuseVal_uniq_eq`**: promoting `.reuse x s ctor args false` to `uniq = true`
   on a live slot location `.loc l` is exact operational equality
   (zero dynamic `slot == 0` fallback!).
5. **`codeNoDynamicRcB_iff`**: decidable `codeNoDynamicRcB` matches `codeNoDynamicRc`.
6. **`codeRcStats_zeroDynamicRc_of_noDynamicRc`**: `codeNoDynamicRc c` implies
   `incs = 0 ∧ ensureUniques = 0 ∧ dynResets = 0 ∧ dynReuses = 0`.
7. **`checkOwnNoRcCodeE_sound` & `checkOwnNoRcE_sound`**: any accepted body/program
   satisfies `codeNoDynamicRc`, passes `checkNoRcCode` and `checkSemanticNoRc`
   (connecting directly to `checkSemanticNoRc_eval_export_refines_reclaims`).
8. **`checkOwnNoAllocBodyE_sound` & `noAlloc_eval_size_eq`**: any body accepted by
   `checkOwnNoAllocBodyE` satisfies `codeNoHeapAllocB`, and under
   `natCells = false, strictNoReuse = true` every non-stuck execution satisfies
   `H'.size = H.size` (strictly zero heap allocations). -/

set_option autoImplicit false

namespace IxCC.Own.Plain.Proof.ModeElide

open IxCC.Own (Heap RVal Body)
open IxCC.Own.Rc (uniqueOf uniqueOf_loc)
open IxCC.Own.Plain
open IxCC.Own.Plain.ModeElide
open IxCC.Fir (Var Arg CtorInfo)

/-! ## Erasure preservation -/

mutual
theorem erase_elideModeCode (Γ : DeepCtx) (regionVars : Src.NatSet)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (jDuns : JDun) (natCells : Bool) :
    ∀ c : Code,
      eraseCode (elideModeCode Γ regionVars borrows uniqs duns ctors known jUniqs jDuns natCells c) =
        eraseCode c
  | .act (.inc x n) k => by
    unfold elideModeCode
    dsimp only
    split
    · exact erase_elideModeCode Γ regionVars borrows uniqs duns ctors known jUniqs jDuns natCells k
    · exact erase_elideModeCode _ regionVars borrows uniqs duns ctors known jUniqs jDuns natCells k
  | .act (.dec x) k => by
    unfold elideModeCode
    dsimp only
    split
    · exact erase_elideModeCode Γ regionVars borrows uniqs duns ctors known jUniqs jDuns natCells k
    · exact erase_elideModeCode _ regionVars borrows uniqs duns ctors known jUniqs jDuns natCells k
  | .bind x r k => by
    simp only [elideModeCode, eraseCode, erase_elideModeCode]
  | .reset s x ctor fields uniq k => by
    simp only [elideModeCode, eraseCode, erase_elideModeCode]
  | .reuse x s ctor args uniq k => by
    simp only [elideModeCode, eraseCode, erase_elideModeCode]
  | .dropSlot s k => by
    simp only [elideModeCode, eraseCode, erase_elideModeCode]
  | .ensureUnique dst src k => by
    unfold elideModeCode
    dsimp only
    split
    · simp only [eraseCode, erase_elideModeCode]
    · simp only [eraseCode, erase_elideModeCode]
  | .jp j ps captured rec b k => by
    simp only [elideModeCode, eraseCode, erase_elideModeCode]
  | .case x alts d => by
    simp only [elideModeCode, eraseCode, erase_elideModeAlts, erase_elideModeOpt]
  | .jmp j args => rfl
  | .ret a => rfl
  | .tcall g args => rfl
  | .trap => rfl

theorem erase_elideModeAlts (Γ : DeepCtx) (x : Var) (regionVars : Src.NatSet)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (jDuns : JDun) (natCells : Bool) :
    ∀ alts : List Alt,
      eraseAlts (elideModeAlts Γ x regionVars borrows uniqs duns ctors known jUniqs jDuns natCells alts) =
        eraseAlts alts
  | [] => rfl
  | .mk key b :: rest => by
    simp only [elideModeAlts, eraseAlts, erase_elideModeCode, erase_elideModeAlts]

theorem erase_elideModeOpt (Γ : DeepCtx) (regionVars : Src.NatSet)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (jDuns : JDun) (natCells : Bool) :
    ∀ d : Option Code,
      eraseOpt (elideModeOpt Γ regionVars borrows uniqs duns ctors known jUniqs jDuns natCells d) =
        eraseOpt d
  | none => rfl
  | some c => by
    simp only [elideModeOpt, eraseOpt, erase_elideModeCode]
end

/-! ## Exact operational identities for static RC/COW elision -/

/-- On a statically unique cell (`uniqueOf H (.loc l) = true`), `evalEnsureUnique` is an
exact no-op (zero COW clone, zero allocation, zero RC change). -/
theorem evalEnsureUnique_of_unique {nc : Bool} {ρ : Own.Env} {H : Heap nc}
    {src l : Var}
    (hρ : ρ.get? src = some (.loc l))
    (hu : uniqueOf H (.loc l) = true) :
    evalEnsureUnique ρ H src = .ok (.loc l, H) := by
  obtain ⟨b, hc⟩ := uniqueOf_loc.mp hu
  simp only [evalEnsureUnique, hρ, hc]

/-- On an immediate value (`lit`, `ctor0`, `erased`), `evalEnsureUnique` is an exact no-op. -/
theorem evalEnsureUnique_of_imm {nc : Bool} {ρ : Own.Env} {H : Heap nc}
    {src : Var} {v : RVal}
    (hρ : ρ.get? src = some v) (himm : ∀ l, v ≠ .loc l) :
    evalEnsureUnique ρ H src = .ok (v, H) := by
  cases v with
  | loc l => exact absurd rfl (himm l)
  | lit _ | ctor0 _ | erased => simp only [evalEnsureUnique, hρ]

/-- On a statically unique cell (`uniqueOf H (.loc l) = true`), dynamic `reset ... false`
and static `reset ... true` execute identically (zero `rc == 1` branch). -/
theorem evalResetMask_uniq_eq {nc : Bool} {ρ : Own.Env} {H : Heap nc}
    {x l : Var} {ctor : CtorInfo} {mask : Nat}
    (hρ : ρ.get? x = some (.loc l))
    (hu : uniqueOf H (.loc l) = true) :
    evalResetMask ρ H x ctor mask false = evalResetMask ρ H x ctor mask true := by
  obtain ⟨b, hc⟩ := uniqueOf_loc.mp hu
  simp only [evalResetMask, hρ, hc]

/-- On a live slot location `.loc l`, dynamic `reuse ... false` and static `reuse ... true`
execute identically (zero `slot == 0` fallback). -/
theorem evalReuseVal_uniq_eq {nc : Bool} {ρ : Own.Env} {H : Heap nc}
    {l : Nat} {ctor : CtorInfo} {args : List Arg} :
    evalReuseVal ρ H (.loc l) ctor args false =
      evalReuseVal ρ H (.loc l) ctor args true := by
  unfold evalReuseVal
  cases Own.evalArgs ρ args with
  | none => rfl
  | some vs => rfl

/-! ## Structural predicates & `RcStats` correspondence -/

mutual
theorem codeNoDynamicRcB_iff : ∀ c : Code, codeNoDynamicRcB c = true ↔ codeNoDynamicRc c
  | .act (.inc _ _) _ => by simp [codeNoDynamicRcB, codeNoDynamicRc]
  | .act (.dec _) k => by simp [codeNoDynamicRcB, codeNoDynamicRc, codeNoDynamicRcB_iff k]
  | .bind _ _ k => by simp [codeNoDynamicRcB, codeNoDynamicRc, codeNoDynamicRcB_iff k]
  | .reset _ _ _ _ u k => by
    simp [codeNoDynamicRcB, codeNoDynamicRc, Bool.and_eq_true, codeNoDynamicRcB_iff k]
  | .reuse _ _ _ _ u k => by
    simp [codeNoDynamicRcB, codeNoDynamicRc, Bool.and_eq_true, codeNoDynamicRcB_iff k]
  | .dropSlot _ k => by simp [codeNoDynamicRcB, codeNoDynamicRc, codeNoDynamicRcB_iff k]
  | .ensureUnique _ _ _ => by simp [codeNoDynamicRcB, codeNoDynamicRc]
  | .jp _ _ _ _ b k => by
    simp [codeNoDynamicRcB, codeNoDynamicRc, Bool.and_eq_true,
      codeNoDynamicRcB_iff b, codeNoDynamicRcB_iff k]
  | .case _ alts d => by
    simp [codeNoDynamicRcB, codeNoDynamicRc, Bool.and_eq_true,
      altsNoDynamicRcB_iff alts, optNoDynamicRcB_iff d]
  | .jmp .. | .ret .. | .tcall .. | .trap => by simp [codeNoDynamicRcB, codeNoDynamicRc]

theorem altsNoDynamicRcB_iff : ∀ alts : List Alt, altsNoDynamicRcB alts = true ↔ altsNoDynamicRc alts
  | [] => by simp [altsNoDynamicRcB, altsNoDynamicRc]
  | .mk _ b :: rest => by
    simp [altsNoDynamicRcB, altsNoDynamicRc, Bool.and_eq_true,
      codeNoDynamicRcB_iff b, altsNoDynamicRcB_iff rest]

theorem optNoDynamicRcB_iff : ∀ d : Option Code, optNoDynamicRcB d = true ↔ optNoDynamicRc d
  | none => by simp [optNoDynamicRcB, optNoDynamicRc]
  | some c => by simp [optNoDynamicRcB, optNoDynamicRc, codeNoDynamicRcB_iff c]
end

private theorem zeroDynamicRc_add {a b : RcStats}
    (ha : a.zeroDynamicRc = true) (hb : b.zeroDynamicRc = true) :
    (a.add b).zeroDynamicRc = true := by
  simp only [RcStats.zeroDynamicRc, RcStats.add, Bool.and_eq_true, beq_iff_eq] at ha hb ⊢
  omega

mutual
theorem codeRcStats_zeroDynamicRc_of_noDynamicRc :
    ∀ {c : Code}, codeNoDynamicRc c → (codeRcStats c).zeroDynamicRc = true
  | .act (.inc _ _) _, h => False.elim h
  | .act (.dec _) k, h =>
    zeroDynamicRc_add (a := { decs := 1 }) rfl (codeRcStats_zeroDynamicRc_of_noDynamicRc (c := k) h)
  | .bind _ r k, h => by
    have ih := codeRcStats_zeroDynamicRc_of_noDynamicRc (c := k) h
    cases r with
    | ctor c _ =>
      have : (if c.arity > 0 then ({ heapAllocs := 1 } : RcStats) else {}).zeroDynamicRc = true := by
        cases c.arity <;> rfl
      exact zeroDynamicRc_add this ih
    | prim op _ =>
      cases op with
      | arr aop =>
        have : (if isAllocArrOp aop then ({ arrAllocs := 1 } : RcStats) else {}).zeroDynamicRc = true := by
          cases isAllocArrOp aop <;> rfl
        exact zeroDynamicRc_add this ih
      | _ => exact ih
    | arg _ => exact ih
    | proj _ _ _ => exact ih
    | call _ _ => exact ih
  | .reset _ _ _ _ u k, h => by
    obtain ⟨rfl, hk⟩ := h
    exact zeroDynamicRc_add (a := { staticResets := 1 }) rfl (codeRcStats_zeroDynamicRc_of_noDynamicRc (c := k) hk)
  | .reuse _ _ _ _ u k, h => by
    obtain ⟨rfl, hk⟩ := h
    exact zeroDynamicRc_add (a := { staticReuses := 1 }) rfl (codeRcStats_zeroDynamicRc_of_noDynamicRc (c := k) hk)
  | .dropSlot _ k, h =>
    zeroDynamicRc_add (a := { dropSlots := 1 }) rfl (codeRcStats_zeroDynamicRc_of_noDynamicRc (c := k) h)
  | .ensureUnique _ _ _, h => False.elim h
  | .jp _ _ _ _ b k, h =>
    zeroDynamicRc_add (codeRcStats_zeroDynamicRc_of_noDynamicRc (c := b) h.1)
      (codeRcStats_zeroDynamicRc_of_noDynamicRc (c := k) h.2)
  | .case _ alts d, h =>
    zeroDynamicRc_add (altsRcStats_zeroDynamicRc_of_noDynamicRc (alts := alts) h.1)
      (optRcStats_zeroDynamicRc_of_noDynamicRc (d := d) h.2)
  | .jmp _ _, _ => rfl
  | .ret _, _ => rfl
  | .tcall _ _, _ => rfl
  | .trap, _ => rfl

theorem altsRcStats_zeroDynamicRc_of_noDynamicRc :
    ∀ {alts : List Alt}, altsNoDynamicRc alts → (altsRcStats alts).zeroDynamicRc = true
  | [], _ => rfl
  | .mk _ b :: rest, h =>
    zeroDynamicRc_add (codeRcStats_zeroDynamicRc_of_noDynamicRc (c := b) h.1)
      (altsRcStats_zeroDynamicRc_of_noDynamicRc (alts := rest) h.2)

theorem optRcStats_zeroDynamicRc_of_noDynamicRc :
    ∀ {d : Option Code}, optNoDynamicRc d → (optRcStats d).zeroDynamicRc = true
  | none, _ => rfl
  | some c, h => codeRcStats_zeroDynamicRc_of_noDynamicRc (c := c) h
end

private theorem closed_ok_irrel {Γ : Ctx} {s1 s2 : String} (h : Γ.closed s1 = .ok ()) :
    Γ.closed s2 = .ok () := by
  unfold Ctx.closed at h ⊢
  split at h
  · simp_all
  · split at h <;> cases h

/-! ## Soundness of `checkOwnNoRcCodeE` and `checkOwnNoRcE` -/

mutual
theorem checkOwnNoRcCodeE_sound {funLabel : String} {noRcFuns : Src.NatSet}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known}
    {jUniqs : JUniq} {jDuns : JDun} {natCells : Bool} :
    ∀ {Δ : JCtx} {Γ : DeepCtx} {c : Code},
      checkOwnNoRcCodeE funLabel noRcFuns Δ Γ c borrows uniqs duns retUniq retDun
        ctors known jUniqs jDuns natCells = .ok () →
      codeNoDynamicRc c ∧
      checkNoRcCode noRcFuns Δ Γ c borrows uniqs duns retUniq retDun
        ctors known jUniqs jDuns natCells = .ok ()
  | _, _, .act (.inc _ _) _, h => by simp [checkOwnNoRcCodeE] at h
  | Δ, Γ, .act (.dec x) k, h => by
    unfold checkOwnNoRcCodeE at h
    cases hd : Γ.isDun x with
    | false => simp [hd] at h
    | true =>
      simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hdec : Γ.dec x with
      | error _ => simp [hdec] at h
      | ok Γ' =>
        simp only [hdec] at h
        obtain ⟨hnd, hok⟩ := checkOwnNoRcCodeE_sound h
        exact ⟨hnd, by simp [checkNoRcCode, hd, hdec, hok, bind, Except.bind]⟩
  | Δ, Γ, .bind x r k, h => by
    unfold checkOwnNoRcCodeE at h
    cases hk : Γ.ctx.known x with
    | true => simp [hk] at h
    | false =>
      simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      have hguard : (match r with
        | .call g _ => noRcFuns.contains g
        | .prim (.arr aop) args => arrOpNoRcOk Γ aop args
        | _ => true) = true ∧
        ∃ Γ', Γ.bindStepDeepN x r borrows uniqs duns ctors natCells known.natSucc = .ok Γ' ∧
          checkOwnNoRcCodeE funLabel noRcFuns Δ Γ' k borrows uniqs duns retUniq retDun
            ctors known jUniqs jDuns natCells = .ok () := by
        cases r with
        | call g args =>
          dsimp only at h ⊢
          cases hc : noRcFuns.contains g with
          | false => simp [hc] at h
          | true =>
            simp only [hc, ↓reduceIte] at h
            cases hb : Γ.bindStepDeepN x (.call g args) borrows uniqs duns ctors natCells known.natSucc with
            | error _ => simp [hb] at h
            | ok Γ' => simp only [hb] at h; exact ⟨rfl, Γ', rfl, h⟩
        | prim op args =>
          cases op with
          | arr aop =>
            dsimp only at h ⊢
            cases ha : arrOpNoRcOk Γ aop args with
            | false => simp [ha] at h
            | true =>
              simp only [ha, ↓reduceIte] at h
              cases hb : Γ.bindStepDeepN x (.prim (.arr aop) args) borrows uniqs duns ctors natCells known.natSucc with
              | error _ => simp [hb] at h
              | ok Γ' => simp only [hb] at h; exact ⟨rfl, Γ', rfl, h⟩
          | _ =>
            dsimp only at h ⊢
            cases hb : Γ.bindStepDeepN x (.prim _ args) borrows uniqs duns ctors natCells known.natSucc with
            | error _ => simp [hb] at h
            | ok Γ' => simp only [hb] at h; exact ⟨rfl, Γ', rfl, h⟩
        | _ =>
          dsimp only at h ⊢
          cases hb : Γ.bindStepDeepN x _ borrows uniqs duns ctors natCells known.natSucc with
          | error _ => simp [hb] at h
          | ok Γ' => simp only [hb] at h; exact ⟨rfl, Γ', rfl, h⟩
      obtain ⟨hg, Γ', hb, hcont⟩ := hguard
      obtain ⟨hnd, hok⟩ := checkOwnNoRcCodeE_sound hcont
      refine ⟨hnd, ?_⟩
      unfold checkNoRcCode
      simp only [hk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
      cases r with
      | call g args => simp only [hg, ↓reduceIte, hb, hok]
      | prim op args =>
        cases op with
        | arr aop => simp only [hg, ↓reduceIte, hb, hok]
        | _ => simp only [hb, hok]
      | _ => simp only [hb, hok]
  | Δ, Γ, .reset s x ctor fields u k, h => by
    unfold checkOwnNoRcCodeE at h
    cases u with
    | false => simp at h
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hd : Γ.isDun x with
      | false => simp [hd] at h
      | true =>
        simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hr : Γ.reset ctors s x ctor fields true known with
        | error _ => simp [hr] at h
        | ok Γ' =>
          simp only [hr] at h
          obtain ⟨hnd, hok⟩ := checkOwnNoRcCodeE_sound h
          exact ⟨⟨rfl, hnd⟩, by simp [checkNoRcCode, hd, hr, hok, bind, Except.bind]⟩
  | Δ, Γ, .reuse x s ctor args u k, h => by
    unfold checkOwnNoRcCodeE at h
    cases u with
    | false => simp at h
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hr : Γ.reuse ctors x s ctor args true known with
      | error _ => simp [hr] at h
      | ok Γ' =>
        simp only [hr] at h
        obtain ⟨hnd, hok⟩ := checkOwnNoRcCodeE_sound h
        exact ⟨⟨rfl, hnd⟩, by simp [checkNoRcCode, hr, hok, bind, Except.bind]⟩
  | Δ, Γ, .dropSlot s k, h => by
    unfold checkOwnNoRcCodeE at h
    cases hs : Γ.ctx.rset.get? s with
    | none => simp [hs] at h
    | some pair =>
      rcases pair with ⟨cls, su⟩
      cases su with
      | false => simp [hs] at h
      | true =>
        simp only [hs] at h
        cases hd : Γ.dropSlot s with
        | error _ => simp [hd] at h
        | ok Γ' =>
          simp only [hd] at h
          obtain ⟨hnd, hok⟩ := checkOwnNoRcCodeE_sound h
          exact ⟨hnd, by simp [checkNoRcCode, hs, hd, hok, bind, Except.bind]⟩
  | _, _, .ensureUnique _ _ _, h => by simp [checkOwnNoRcCodeE] at h
  | Δ, Γ, .jp j ps captured rec b k, h => by
    unfold checkOwnNoRcCodeE at h
    cases hnd : nodupVars captured with
    | false => simp [hnd] at h
    | true =>
      simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hcap : Γ.ctx.needCaptured j captured with
      | error _ => simp [hcap] at h
      | ok u =>
        cases u; simp only [hcap] at h
        cases hb : checkOwnNoRcCodeE funLabel noRcFuns (if rec then Δ.insert j captured else Δ)
            (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j [])) b
            borrows uniqs duns retUniq retDun ctors known jUniqs jDuns natCells with
        | error _ => simp [hb] at h
        | ok u' =>
          cases u'; simp only [hb] at h
          obtain ⟨hndb, hokb⟩ := checkOwnNoRcCodeE_sound hb
          obtain ⟨hndk, hokk⟩ := checkOwnNoRcCodeE_sound h
          exact ⟨⟨hndb, hndk⟩, by
            simp [checkNoRcCode, hnd, hcap, hokb, hokk, bind, Except.bind]⟩
  | Δ, Γ, .jmp j args, h => by
    unfold checkOwnNoRcCodeE at h
    cases hd : Δ.get? j with
    | none => simp [hd] at h
    | some captured =>
      simp only [hd] at h
      cases h1 : Γ.takeOwnedUniqDunArgs [] (jUniqs.getD j []) (zipAnd (jUniqs.getD j []) (jDuns.getD j [])) args with
      | error _ => simp [h1] at h
      | ok Γ1 =>
        simp only [h1] at h
        cases h2 : Γ1.takeVars captured with
        | error _ => simp [h2] at h
        | ok Γ2 =>
          simp only [h2] at h
          split at h
          · cases h
          · next h3 =>
            have h3' := closed_ok_irrel (s2 := s!"jump to j{j}") h3
            exact ⟨trivial, by
              unfold checkNoRcCode
              rw [hd]
              simp only [bind, Except.bind, h1, h2, h3']⟩
  | Δ, Γ, .case x alts d, h => by
    unfold checkOwnNoRcCodeE at h
    cases hn : Γ.ctx.need x "scrutinised" with
    | error _ => simp [hn] at h
    | ok u =>
      cases u; simp only [hn] at h
      cases ha : checkOwnNoRcAltsE funLabel noRcFuns Δ Γ x alts borrows uniqs duns
          retUniq retDun ctors known jUniqs jDuns natCells with
      | error _ => simp [ha] at h
      | ok u' =>
        cases u'; simp only [ha] at h
        obtain ⟨hnda, hoka⟩ := checkOwnNoRcAltsE_sound ha
        obtain ⟨hndd, hokd⟩ := checkOwnNoRcOptE_sound h
        exact ⟨⟨hnda, hndd⟩, by simp [checkNoRcCode, hn, hoka, hokd, bind, Except.bind]⟩
  | Δ, Γ, .ret a, h => by
    unfold checkOwnNoRcCodeE at h
    cases a with
    | var y =>
      dsimp only at h
      have hruOk : retUniq = true → Γ.ctx.isUniq y = true := by
        intro h1; cases hu : Γ.ctx.isUniq y
        · simp only [h1, hu, Bool.not_false, Bool.and_self, ↓reduceIte] at h; cases h
        · rfl
      have hrdOk : retDun = true → Γ.isDun y = true := by
        intro h2; cases hd : Γ.isDun y
        · cases hru : retUniq
          · simp only [hru, h2, hd, Bool.false_and, Bool.true_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h; cases h
          · have hu := hruOk hru; simp only [hru, h2, hu, hd, Bool.true_and, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · rfl
      cases hru : retUniq <;> cases hrd : retDun
      · simp only [hru, hrd, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
        cases ht : Γ.takeArg (.var y) with
        | error _ => simp [ht] at h
        | ok Γ1 =>
          simp only [ht] at h
          cases hc : Γ1.ctx.closed "return" with
          | error _ => simp [hc] at h
          | ok u => cases u; exact ⟨trivial, by simp [checkNoRcCode, ht, hc, bind, Except.bind]⟩
      · have hd := hrdOk hrd
        simp only [hru, hrd, hd, Bool.false_and, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases ht : Γ.takeArg (.var y) with
        | error _ => simp [ht] at h
        | ok Γ1 =>
          simp only [ht] at h
          cases hc : Γ1.ctx.closed "return" with
          | error _ => simp [hc] at h
          | ok u => cases u; exact ⟨trivial, by simp [checkNoRcCode, hd, ht, hc, bind, Except.bind]⟩
      · have hu := hruOk hru
        simp only [hru, hrd, hu, Bool.false_and, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases ht : Γ.takeArg (.var y) with
        | error _ => simp [ht] at h
        | ok Γ1 =>
          simp only [ht] at h
          cases hc : Γ1.ctx.closed "return" with
          | error _ => simp [hc] at h
          | ok u => cases u; exact ⟨trivial, by simp [checkNoRcCode, hu, ht, hc, bind, Except.bind]⟩
      · have hu := hruOk hru; have hd := hrdOk hrd
        simp only [hru, hrd, hu, hd, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases ht : Γ.takeArg (.var y) with
        | error _ => simp [ht] at h
        | ok Γ1 =>
          simp only [ht] at h
          cases hc : Γ1.ctx.closed "return" with
          | error _ => simp [hc] at h
          | ok u => cases u; exact ⟨trivial, by simp [checkNoRcCode, hu, hd, ht, hc, bind, Except.bind]⟩
    | lit l =>
      dsimp only at h
      cases ht : Γ.takeArg (.lit l) with
      | error _ => simp [ht] at h
      | ok Γ1 =>
        simp only [ht] at h
        cases hc : Γ1.ctx.closed "return" with
        | error _ => simp [hc] at h
        | ok u =>
          cases u
          exact ⟨trivial, by unfold checkNoRcCode; simp only [ht, hc, bind, Except.bind]⟩
    | erased =>
      dsimp only at h
      cases ht : Γ.takeArg .erased with
      | error _ => simp [ht] at h
      | ok Γ1 =>
        simp only [ht] at h
        cases hc : Γ1.ctx.closed "return" with
        | error _ => simp [hc] at h
        | ok u =>
          cases u
          exact ⟨trivial, by unfold checkNoRcCode; simp only [ht, hc, bind, Except.bind]⟩
  | Δ, Γ, .tcall g args, h => by
    unfold checkOwnNoRcCodeE at h
    cases hg : noRcFuns.contains g with
    | false => simp [hg] at h
    | true =>
      simp only [hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hruOk : retUniq = true → (uniqs.getD g ([], false)).2 = true := by
        intro h1; cases hu : (uniqs.getD g ([], false)).2
        · simp only [h1, hu, Bool.not_false, Bool.and_self, ↓reduceIte] at h; cases h
        · rfl
      have hrdOk : retDun = true → (duns.getD g ([], false)).2 = true := by
        intro h2; cases hd : (duns.getD g ([], false)).2
        · cases hru : retUniq
          · simp only [hru, h2, hd, Bool.false_and, Bool.true_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h; cases h
          · have hu := hruOk hru; simp only [hru, h2, hu, hd, Bool.true_and, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · rfl
      have htail : ∃ Γ1,
          Γ.takeOwnedUniqDunArgs (borrows.getD g []) (uniqs.getD g ([], false)).1
            (duns.getD g ([], false)).1 args = .ok Γ1 ∧
          Γ1.ctx.checkTailBorrowed (borrows.getD g []) args = .ok () ∧
          Γ1.ctx.closed s!"tail call of f{g}" = .ok () := by
        cases hru : retUniq <;> cases hrd : retDun
        · simp only [hru, hrd, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
          cases ht : Γ.takeOwnedUniqDunArgs (borrows.getD g []) (uniqs.getD g ([], false)).1 (duns.getD g ([], false)).1 args with
          | error _ => simp [ht] at h
          | ok Γ1 =>
            simp only [ht] at h
            cases hb : Γ1.ctx.checkTailBorrowed (borrows.getD g []) args with
            | error _ => simp [hb] at h
            | ok u =>
              cases u; simp only [hb] at h
              cases hc : Γ1.ctx.closed (toString "tail call of f" ++ Nat.repr g) with
              | error _ => simp [hc] at h
              | ok v => cases v; exact ⟨Γ1, rfl, hb, closed_ok_irrel hc⟩
        · have hd := hrdOk hrd
          simp only [hru, hrd, hd, Bool.false_and, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases ht : Γ.takeOwnedUniqDunArgs (borrows.getD g []) (uniqs.getD g ([], false)).1 (duns.getD g ([], false)).1 args with
          | error _ => simp [ht] at h
          | ok Γ1 =>
            simp only [ht] at h
            cases hb : Γ1.ctx.checkTailBorrowed (borrows.getD g []) args with
            | error _ => simp [hb] at h
            | ok u =>
              cases u; simp only [hb] at h
              cases hc : Γ1.ctx.closed (toString "tail call of f" ++ Nat.repr g) with
              | error _ => simp [hc] at h
              | ok v => cases v; exact ⟨Γ1, rfl, hb, closed_ok_irrel hc⟩
        · have hu := hruOk hru
          simp only [hru, hrd, hu, Bool.false_and, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases ht : Γ.takeOwnedUniqDunArgs (borrows.getD g []) (uniqs.getD g ([], false)).1 (duns.getD g ([], false)).1 args with
          | error _ => simp [ht] at h
          | ok Γ1 =>
            simp only [ht] at h
            cases hb : Γ1.ctx.checkTailBorrowed (borrows.getD g []) args with
            | error _ => simp [hb] at h
            | ok u =>
              cases u; simp only [hb] at h
              cases hc : Γ1.ctx.closed (toString "tail call of f" ++ Nat.repr g) with
              | error _ => simp [hc] at h
              | ok v => cases v; exact ⟨Γ1, rfl, hb, closed_ok_irrel hc⟩
        · have hu := hruOk hru; have hd := hrdOk hrd
          simp only [hru, hrd, hu, hd, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases ht : Γ.takeOwnedUniqDunArgs (borrows.getD g []) (uniqs.getD g ([], false)).1 (duns.getD g ([], false)).1 args with
          | error _ => simp [ht] at h
          | ok Γ1 =>
            simp only [ht] at h
            cases hb : Γ1.ctx.checkTailBorrowed (borrows.getD g []) args with
            | error _ => simp [hb] at h
            | ok u =>
              cases u; simp only [hb] at h
              cases hc : Γ1.ctx.closed (toString "tail call of f" ++ Nat.repr g) with
              | error _ => simp [hc] at h
              | ok v => cases v; exact ⟨Γ1, rfl, hb, closed_ok_irrel hc⟩
      obtain ⟨Γ1, ht, hb, hc⟩ := htail
      refine ⟨trivial, ?_⟩
      unfold checkNoRcCode
      cases hru : retUniq <;> cases hrd : retDun
      · simp only [hg, ht, hb, hc, Bool.false_eq_true, Bool.false_and,
          ↓reduceIte, bind, Except.bind]
      · simp only [hg, hrdOk hrd, ht, hb, hc, Bool.not_true, Bool.false_eq_true,
          Bool.false_and, Bool.true_and, ↓reduceIte, bind, Except.bind]
      · simp only [hg, hruOk hru, ht, hb, hc, Bool.not_true, Bool.false_eq_true,
          Bool.false_and, Bool.true_and, ↓reduceIte, bind, Except.bind]
      · simp only [hg, hruOk hru, hrdOk hrd, ht, hb, hc, Bool.not_true, Bool.false_eq_true,
          Bool.true_and, ↓reduceIte, bind, Except.bind]
  | _, _, .trap, _ => ⟨trivial, rfl⟩

theorem checkOwnNoRcAltsE_sound {funLabel : String} {noRcFuns : Src.NatSet}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known}
    {jUniqs : JUniq} {jDuns : JDun} {natCells : Bool} :
    ∀ {Δ : JCtx} {Γ : DeepCtx} {x : Var} {alts : List Alt},
      checkOwnNoRcAltsE funLabel noRcFuns Δ Γ x alts borrows uniqs duns retUniq retDun
        ctors known jUniqs jDuns natCells = .ok () →
      altsNoDynamicRc alts ∧
      checkNoRcAlts noRcFuns Δ Γ x alts borrows uniqs duns retUniq retDun
        ctors known jUniqs jDuns natCells = .ok ()
  | _, _, _, [], _ => ⟨trivial, rfl⟩
  | Δ, Γ, x, .mk key b :: rest, h => by
    unfold checkOwnNoRcAltsE at h
    cases hb : checkOwnNoRcCodeE funLabel noRcFuns Δ (Γ.setCtor x key) b borrows uniqs duns
        retUniq retDun ctors known jUniqs jDuns natCells with
    | error _ => simp [hb] at h
    | ok u =>
      cases u; simp only [hb] at h
      obtain ⟨hndb, hokb⟩ := checkOwnNoRcCodeE_sound hb
      obtain ⟨hndr, hokr⟩ := checkOwnNoRcAltsE_sound h
      exact ⟨⟨hndb, hndr⟩, by simp [checkNoRcAlts, hokb, hokr, bind, Except.bind]⟩

theorem checkOwnNoRcOptE_sound {funLabel : String} {noRcFuns : Src.NatSet}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known}
    {jUniqs : JUniq} {jDuns : JDun} {natCells : Bool} :
    ∀ {Δ : JCtx} {Γ : DeepCtx} {d : Option Code},
      checkOwnNoRcOptE funLabel noRcFuns Δ Γ d borrows uniqs duns retUniq retDun
        ctors known jUniqs jDuns natCells = .ok () →
      optNoDynamicRc d ∧
      checkNoRcOpt noRcFuns Δ Γ d borrows uniqs duns retUniq retDun
        ctors known jUniqs jDuns natCells = .ok ()
  | _, _, none, _ => ⟨trivial, rfl⟩
  | _, _, some _, h => checkOwnNoRcCodeE_sound h
end

private theorem checkOwnNoRcCodeE_ok_of_label {lbl1 : String} {noRcFuns : Src.NatSet}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known}
    {jUniqs : JUniq} {jDuns : JDun} {natCells : Bool}
    {Δ : JCtx} {Γ : DeepCtx} {c : Code}
    (h : checkOwnNoRcCodeE lbl1 noRcFuns Δ Γ c borrows uniqs duns retUniq retDun
      ctors known jUniqs jDuns natCells = .ok ()) :
    checkNoRcCode noRcFuns Δ Γ c borrows uniqs duns retUniq retDun
      ctors known jUniqs jDuns natCells = .ok () :=
  (checkOwnNoRcCodeE_sound h).2

private theorem checkOwnNoRcFuns_sound {F : Fir.Program} {candidate : Src.NatMap Code}
    {noRcFuns : Src.NatSet} {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {jUniqsMap : Src.NatMap JUniq} {jDunsMap : Src.NatMap JDun} {natCells : Bool} :
    ∀ {fs : List Fir.FunId},
      checkOwnNoRcE.go F candidate noRcFuns borrows uniqs duns jUniqsMap jDunsMap natCells fs = .ok () →
      checkSemanticNoRcFuns F candidate noRcFuns borrows uniqs duns jUniqsMap jDunsMap natCells fs = .ok ()
  | [], _ => rfl
  | f :: fs, h => by
    unfold checkOwnNoRcE.go at h
    unfold checkSemanticNoRcFuns
    cases hf : noRcFuns.contains f with
    | false =>
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact checkOwnNoRcFuns_sound h
    | true =>
      simp only [hf, ↓reduceIte] at h ⊢
      cases hff : F.fun? f with
      | none => simp [hff] at h
      | some fd =>
        cases hbc : candidate.get? f with
        | none => simp [hff, hbc] at h
        | some body =>
          simp only [hff, hbc] at h ⊢
          cases her : erases body fd.body with
          | false => simp [her] at h
          | true =>
            simp only [her, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
            split at h
            · cases h
            · next hnr =>
              have hok := checkOwnNoRcCodeE_ok_of_label hnr
              simp only [hok]
              exact checkOwnNoRcFuns_sound h

/-- **Capstone bridge**: `checkOwnNoRcE = .ok ()` implies `checkSemanticNoRc = true`,
unlocking `checkSemanticNoRc_eval_export_refines_reclaims` (zero `.inc`, zero `.ensureUnique`,
all `reset`/`reuse` static-unique, all `.dec` strictly `PureFreeDrop`, full reclamation). -/
theorem checkOwnNoRcE_implies_checkSemanticNoRc {F : Fir.Program} {candidate : Src.NatMap Code}
    {noRcFuns : Src.NatSet} {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {jUniqsMap : Src.NatMap JUniq} {jDunsMap : Src.NatMap JDun} {natCells : Bool}
    (h : checkOwnNoRcE F candidate noRcFuns borrows uniqs duns jUniqsMap jDunsMap natCells = .ok ()) :
    checkSemanticNoRc F candidate noRcFuns borrows uniqs duns jUniqsMap jDunsMap natCells = true := by
  unfold checkOwnNoRcE at h
  cases hd : checkDeepOwnedHonoured F candidate borrows uniqs duns jUniqsMap jDunsMap natCells with
  | false => simp [hd] at h
  | true =>
    simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hfuns := checkOwnNoRcFuns_sound h
    simp only [checkSemanticNoRc, checkSemanticNoRcE, hd, ↓reduceIte, hfuns,
      Except.isOk, Except.toBool]

/-! ## Soundness of `checkOwnNoAllocBodyE` and strict zero-allocation theorem -/

private theorem checkOwnNoAllocBodyE_prim_nonArr {funLabel : String} {noAllocFuns : Src.NatSet}
    {natCells strictNoReuse : Bool} {x : Var} {op : Lam.Prim} {args : List Fir.Arg} {k : Code}
    (hop : op.isArr = false)
    (h : checkOwnNoAllocBodyE funLabel noAllocFuns natCells strictNoReuse (.bind x (.prim op args) k) = .ok ()) :
    (!natCells || scalarImmResult op) = true ∧
    checkOwnNoAllocBodyE funLabel noAllocFuns natCells strictNoReuse k = .ok () := by
  cases op with
  | arr _ => cases hop
  | natAdd | natSub | natMul | natDiv | natMod | natPow | natGcd
  | natBeq | natBle | natBlt | natLand | natLor | natXor | natShl | natShr | natPred
  | word _ _ =>
    unfold checkOwnNoAllocBodyE at h
    split at h
    · cases h
    · next hcf =>
      refine ⟨?_, h⟩
      cases hn : natCells <;> simp only [hn, Bool.true_and, Bool.false_and, Bool.not_false, Bool.not_true,
        Bool.true_or, Bool.false_or] at hcf ⊢
      exact (Bool.not_eq_false _).mp (fun hf => hcf (by simp [hf]))

private theorem codeNoHeapAllocB_prim_nonArr {natCells strictNoReuse : Bool} {x : Var}
    {op : Lam.Prim} {args : List Fir.Arg} {k : Code} (hop : op.isArr = false) :
    codeNoHeapAllocB natCells strictNoReuse (.bind x (.prim op args) k) =
      ((!natCells || scalarImmResult op) && codeNoHeapAllocB natCells strictNoReuse k) := by
  cases op with
  | arr _ => cases hop
  | _ => rfl

mutual
theorem checkOwnNoAllocBodyE_sound {funLabel : String} {noAllocFuns : Src.NatSet}
    {natCells strictNoReuse : Bool} :
    ∀ {c : Code},
      checkOwnNoAllocBodyE funLabel noAllocFuns natCells strictNoReuse c = .ok () →
      codeNoHeapAllocB natCells strictNoReuse c = true
  | .act _ k, h => checkOwnNoAllocBodyE_sound (c := k) h
  | .bind x r k, h => by
    cases r with
    | ctor c args =>
      unfold checkOwnNoAllocBodyE at h
      by_cases ha : c.arity > 0
      · simp [ha] at h
      · have hzero : (c.arity == 0) = true := by
          have : c.arity = 0 := by omega
          simp [this]
        simp only [ha, ↓reduceIte] at h
        simp only [codeNoHeapAllocB, hzero, Bool.true_and]
        exact checkOwnNoAllocBodyE_sound h
    | prim op args =>
      cases hop : op.isArr with
      | false =>
        obtain ⟨hok, hk⟩ := checkOwnNoAllocBodyE_prim_nonArr hop h
        rw [codeNoHeapAllocB_prim_nonArr hop, hok, Bool.true_and]
        exact checkOwnNoAllocBodyE_sound hk
      | true =>
        cases op with
        | arr aop =>
          unfold checkOwnNoAllocBodyE at h
          cases ha : arrOpNoAllocB (!strictNoReuse) aop with
          | false => simp [ha] at h
          | true =>
            simp only [ha, ↓reduceIte] at h
            have ihk := checkOwnNoAllocBodyE_sound h
            simp only [codeNoHeapAllocB, ha, ihk, Bool.and_self]
        | _ => cases hop
    | call g args =>
      unfold checkOwnNoAllocBodyE at h
      cases hg : noAllocFuns.contains g with
      | false => simp [hg] at h
      | true =>
        simp only [hg, ↓reduceIte] at h
        simp only [codeNoHeapAllocB]
        exact checkOwnNoAllocBodyE_sound h
    | arg _ =>
      unfold checkOwnNoAllocBodyE at h
      simp only [codeNoHeapAllocB]
      exact checkOwnNoAllocBodyE_sound h
    | proj _ _ _ =>
      unfold checkOwnNoAllocBodyE at h
      simp only [codeNoHeapAllocB]
      exact checkOwnNoAllocBodyE_sound h
  | .reset _ _ _ _ _ k, h => by
    unfold checkOwnNoAllocBodyE at h
    cases strictNoReuse with
    | true => simp at h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      simp only [codeNoHeapAllocB, Bool.not_false, Bool.true_and]
      exact checkOwnNoAllocBodyE_sound h
  | .reuse _ _ _ _ _ k, h => by
    unfold checkOwnNoAllocBodyE at h
    cases strictNoReuse with
    | true => simp at h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      simp only [codeNoHeapAllocB, Bool.not_false, Bool.true_and]
      exact checkOwnNoAllocBodyE_sound h
  | .dropSlot _ k, h => by
    unfold checkOwnNoAllocBodyE at h
    cases strictNoReuse with
    | true => simp at h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      simp only [codeNoHeapAllocB, Bool.not_false, Bool.true_and]
      exact checkOwnNoAllocBodyE_sound h
  | .ensureUnique .., h => by simp [checkOwnNoAllocBodyE] at h
  | .jp _ _ _ _ b k, h => by
    unfold checkOwnNoAllocBodyE at h
    cases hb : checkOwnNoAllocBodyE funLabel noAllocFuns natCells strictNoReuse b with
    | error _ => simp [hb] at h
    | ok u =>
      cases u; simp only [hb] at h
      simp only [codeNoHeapAllocB, Bool.and_eq_true]
      exact ⟨checkOwnNoAllocBodyE_sound hb, checkOwnNoAllocBodyE_sound h⟩
  | .case _ alts d, h => by
    unfold checkOwnNoAllocBodyE at h
    cases ha : checkOwnNoAllocAltsE funLabel noAllocFuns natCells strictNoReuse alts with
    | error _ => simp [ha] at h
    | ok u =>
      cases u; simp only [ha] at h
      simp only [codeNoHeapAllocB, Bool.and_eq_true]
      exact ⟨checkOwnNoAllocAltsE_sound ha, checkOwnNoAllocOptE_sound h⟩
  | .jmp _ _, _ => rfl
  | .ret _, _ => rfl
  | .tcall _ _, _ => rfl
  | .trap, _ => rfl

theorem checkOwnNoAllocAltsE_sound {funLabel : String} {noAllocFuns : Src.NatSet}
    {natCells strictNoReuse : Bool} :
    ∀ {alts : List Alt},
      checkOwnNoAllocAltsE funLabel noAllocFuns natCells strictNoReuse alts = .ok () →
      altsNoHeapAllocB natCells strictNoReuse alts = true
  | [], _ => rfl
  | .mk _ b :: rest, h => by
    unfold checkOwnNoAllocAltsE at h
    cases hb : checkOwnNoAllocBodyE funLabel noAllocFuns natCells strictNoReuse b with
    | error _ => simp [hb] at h
    | ok u =>
      cases u; simp only [hb] at h
      simp only [altsNoHeapAllocB, Bool.and_eq_true]
      exact ⟨checkOwnNoAllocBodyE_sound hb, checkOwnNoAllocAltsE_sound h⟩

theorem checkOwnNoAllocOptE_sound {funLabel : String} {noAllocFuns : Src.NatSet}
    {natCells strictNoReuse : Bool} :
    ∀ {d : Option Code},
      checkOwnNoAllocOptE funLabel noAllocFuns natCells strictNoReuse d = .ok () →
      optNoHeapAllocB natCells strictNoReuse d = true
  | none, _ => rfl
  | some _, h => checkOwnNoAllocBodyE_sound h
end

private theorem releaseOne_size {nc : Bool} {H H' : Heap nc} {v : RVal}
    {pend pend' : List RVal} (h : Rc.releaseOne H v pend = some (H', pend')) :
    H'.size = H.size := by
  unfold Rc.releaseOne at h
  cases v with
  | loc l =>
    cases hc : H.cell? l with
    | none => simp [hc] at h
    | some c =>
      cases c with
      | dead => simp [hc] at h
      | live rc m b =>
        cases m with
        | static =>
          simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]
        | dyn =>
          cases rc with
          | zero => simp [hc] at h
          | succ rc =>
            cases rc with
            | zero =>
              simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.1]; exact Rc.setCell_size ..
            | succ rc =>
              simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.1]; exact Rc.setCell_size ..
  | lit _ | ctor0 _ | erased =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]

private theorem dropAll_size {nc : Bool} (H : Heap nc) (vs : List RVal) {H' : Heap nc}
    (h : Rc.dropAll H vs = some H') : H'.size = H.size := by
  induction H, vs using Rc.dropAll.induct generalizing H' with
  | case1 H =>
    unfold Rc.dropAll at h
    exact congrArg Heap.size (Option.some.inj h).symm
  | case2 H v ps hr =>
    unfold Rc.dropAll at h
    rw [hr] at h; cases h
  | case3 H v ps Hm pm hr ih =>
    unfold Rc.dropAll at h
    rw [hr] at h
    exact (ih h).trans (releaseOne_size hr)

private theorem evalAction_size {nc : Bool} {ρ : Own.Env} {H H' : Heap nc} {a : Action}
    (h : evalAction ρ H a = .ok H') : H'.size = H.size := by
  cases a with
  | inc x n =>
    unfold evalAction at h
    cases hρ : ρ.get? x with
    | none => simp [hρ] at h
    | some v =>
      simp only [hρ] at h
      cases hi : Rc.inc H v n with
      | none => simp [hi, Sem.Result.ofOption] at h
      | some hm =>
        simp only [hi, Sem.Result.ofOption, Sem.Result.ok.injEq] at h
        subst h
        exact (Rc.changeCount_sameBodies hi).1.symm
  | dec x =>
    unfold evalAction at h
    cases hρ : ρ.get? x with
    | none => simp [hρ] at h
    | some v =>
      simp only [hρ] at h
      cases hd : Rc.dropAll H [v] with
      | none => simp [hd, Sem.Result.ofOption] at h
      | some hm =>
        simp only [hd, Sem.Result.ofOption, Sem.Result.ok.injEq] at h
        subst h
        exact dropAll_size H [v] hd

private theorem evalArr_noAlloc_size {H H' : Heap false} {op : Src.ArrOp}
    {vs : List RVal} {v : RVal} {lc : Option (CtorInfo × CtorInfo)}
    (hop : arrOpNoAllocB false op = true)
    (h : evalArr H op vs lc = .ok (v, H')) : H'.size = H.size := by
  cases op with
  | empty =>
    unfold evalArr at h
    cases he : Src.ArrOp.empty.eval (Own.pmodel H lc) (vs.map .val) with
    | ok pv =>
      cases pv with
      | val u =>
        simp only [he] at h
        cases hd : Rc.dropAll H (consumedVals (arrSig .empty).args vs) with
        | none => simp [hd, Sem.Result.ofOption] at h
        | some hm =>
          simp only [hd, Sem.Result.ofOption, Option.map_some] at h
          rw [placeVal_false, Sem.Result.ok.injEq, Prod.mk.injEq] at h
          rw [← h.2]
          exact dropAll_size H _ hd
      | arr us =>
        simp only [he] at h
        cases hp : pvals us with
        | none => simp [hp] at h
        | some rs =>
          cases rs with
          | nil =>
            simp only [hp, placeArr] at h
            cases hd : Rc.dropAll H (consumedVals (arrSig .empty).args vs) with
            | none => simp [hd, Sem.Result.ofOption] at h
            | some hm =>
              simp only [hd, Sem.Result.ofOption, Option.map_some, Sem.Result.ok.injEq,
                Prod.mk.injEq] at h
              rw [← h.2]
              exact dropAll_size H _ hd
          | cons _ _ =>
            cases vs with
            | nil => simp [Src.ArrOp.eval] at he
            | cons _ r =>
              cases r with
              | nil =>
                simp only [Src.ArrOp.eval, List.map_cons, List.map_nil] at he
                split at he
                · cases he; simp [pvals] at hp
                · cases he
              | cons _ _ => simp [Src.ArrOp.eval] at he
      | list _ =>
        cases vs with
        | nil => simp [Src.ArrOp.eval] at he
        | cons _ r =>
          cases r with
          | nil => simp [Src.ArrOp.eval] at he; split at he <;> cases he
          | cons _ _ => simp [Src.ArrOp.eval] at he
    | trap | stuck | timeout | resource _ => simp [he] at h
  | size =>
    unfold evalArr at h
    cases he : Src.ArrOp.size.eval (Own.pmodel H lc) (vs.map .val) with
    | ok pv =>
      cases pv with
      | val u =>
        simp only [he] at h
        cases hd : Rc.dropAll H (consumedVals (arrSig .size).args vs) with
        | none => simp [hd, Sem.Result.ofOption] at h
        | some hm =>
          simp only [hd, Sem.Result.ofOption, Option.map_some] at h
          rw [placeVal_false, Sem.Result.ok.injEq, Prod.mk.injEq] at h
          rw [← h.2]
          exact dropAll_size H _ hd
      | arr _ =>
        cases vs with
        | nil => simp [Src.ArrOp.eval] at he
        | cons _ r =>
          cases r with
          | nil => simp [Src.ArrOp.eval] at he; split at he <;> cases he
          | cons _ _ => simp [Src.ArrOp.eval] at he
      | list _ =>
        cases vs with
        | nil => simp [Src.ArrOp.eval] at he
        | cons _ r =>
          cases r with
          | nil => simp [Src.ArrOp.eval] at he; split at he <;> cases he
          | cons _ _ => simp [Src.ArrOp.eval] at he
    | trap | stuck | timeout | resource _ => simp [he] at h
  | get =>
    have hasVal : ∀ (a : RVal) (xs : List Own.PVal) (x : Own.PVal),
        (Own.pmodel H lc).asArr (.val a) = some xs → x ∈ xs → ∃ u, x = .val u := by
      intro a xs x ha hx
      change Option.map (List.map Own.PVal.val) (Own.RVal.asArr H a) = some xs at ha
      cases hraw : Own.RVal.asArr H a with
      | none => simp [hraw] at ha
      | some ys =>
        simp only [hraw, Option.map_some, Option.some.injEq] at ha
        subst ha; rw [List.mem_map] at hx; obtain ⟨u, _, rfl⟩ := hx; exact ⟨u, rfl⟩
    unfold evalArr at h
    cases he : Src.ArrOp.get.eval (Own.pmodel H lc) (vs.map .val) with
    | ok pv =>
      cases pv with
      | val u =>
        simp only [he] at h
        cases hd : Rc.dropAll H (consumedVals (arrSig .get).args vs) with
        | none => simp [hd, Sem.Result.ofOption] at h
        | some hm =>
          simp only [hd, Sem.Result.ofOption, Option.map_some] at h
          rw [placeVal_false, Sem.Result.ok.injEq, Prod.mk.injEq] at h
          rw [← h.2]
          exact dropAll_size H _ hd
      | arr us =>
        cases vs with
        | nil => simp [Src.ArrOp.eval] at he
        | cons a rest =>
          cases rest with
          | nil => simp [Src.ArrOp.eval] at he
          | cons i rest2 =>
            cases rest2 with
            | cons _ _ => simp [Src.ArrOp.eval] at he
            | nil =>
              simp only [Src.ArrOp.eval, List.map_cons, List.map_nil] at he
              split at he
              · next xs k ha _ =>
                cases hx : xs[k]? with
                | none => simp [hx] at he
                | some pv =>
                  simp only [hx, Sem.Result.ok.injEq] at he
                  obtain ⟨u, hu⟩ := hasVal a xs pv ha (List.mem_of_getElem? hx)
                  rw [he] at hu; cases hu
              · cases he
      | list us =>
        cases vs with
        | nil => simp [Src.ArrOp.eval] at he
        | cons a rest =>
          cases rest with
          | nil => simp [Src.ArrOp.eval] at he
          | cons i rest2 =>
            cases rest2 with
            | cons _ _ => simp [Src.ArrOp.eval] at he
            | nil =>
              simp only [Src.ArrOp.eval, List.map_cons, List.map_nil] at he
              split at he
              · next xs k ha _ =>
                cases hx : xs[k]? with
                | none => simp [hx] at he
                | some pv =>
                  simp only [hx, Sem.Result.ok.injEq] at he
                  obtain ⟨u, hu⟩ := hasVal a xs pv ha (List.mem_of_getElem? hx)
                  rw [he] at hu; cases hu
              · cases he
    | trap | stuck | timeout | resource _ => simp [he] at h
  | _ => simp [arrOpNoAllocB] at hop

private theorem evalRhs_prim_nonArr_size {T : Own.Tables} {ρ : Own.Env} {H H' : Heap false}
    {op : Lam.Prim} (hop : op.isArr = false) {args : List Fir.Arg} {v : RVal}
    (h : evalRhs T ρ H (.prim op args) = .ok (v, H')) : H'.size = H.size := by
  rw [evalRhs_prim_false T ρ H hop args] at h
  unfold Own.evalRhs at h
  cases ha : Own.evalArgs ρ args with
  | none => simp [ha] at h
  | some vs =>
    simp only [ha] at h
    cases hp : Own.primResult T op vs with
    | ok w =>
      simp only [hp, Sem.Result.map, Sem.Result.bind, Sem.Result.ok.injEq,
        Prod.mk.injEq] at h
      exact congrArg Heap.size h.2.symm
    | trap | stuck | timeout | resource _ =>
      simp [hp, Sem.Result.map, Sem.Result.bind] at h

private theorem evalRhs_noAlloc_size {T : Own.Tables} {ρ : Own.Env} {H H' : Heap false}
    {r : Fir.Rhs} {v : RVal}
    (hr : match r with
      | .ctor c _ => c.arity = 0
      | .prim (.arr op) _ => arrOpNoAllocB false op = true
      | _ => True)
    (h : evalRhs T ρ H r = .ok (v, H')) : H'.size = H.size := by
  cases r with
  | arg a =>
    unfold evalRhs Own.evalRhs at h
    cases ha : Own.evalArg ρ a with
    | none => simp [ha] at h
    | some w => simp only [ha, Sem.Result.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  | ctor c args =>
    have hc0 : c.arity = 0 := hr
    have hfl : c.fieldless = true := by simp [Fir.CtorInfo.fieldless, hc0]
    unfold evalRhs Own.evalRhs at h
    cases ha : Own.evalArgs ρ args with
    | none => simp [ha] at h
    | some vs =>
      simp only [ha, hfl, ↓reduceIte] at h
      by_cases hlen : vs.length = c.arity
      · simp only [hlen, ↓reduceIte, Sem.Result.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
      · simp [hlen] at h
  | proj x c i =>
    unfold evalRhs Own.evalRhs at h
    cases hρ : ρ.get? x with
    | none => simp [hρ] at h
    | some w =>
      cases hval : w.asCtor T.known H with
      | none => simp [hρ, hval] at h
      | some pair =>
        simp only [hρ, hval] at h
        by_cases hck : pair.1 = c
        · simp only [hck, ↓reduceIte] at h
          cases hf : pair.2[i]? with
          | none => simp [hf, Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind] at h
          | some fv =>
            simp only [hf, Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind, Sem.Result.ok.injEq, Prod.mk.injEq] at h
            rw [← h.2]
        · simp only [hck, ↓reduceIte] at h; cases h
  | prim op args =>
    cases op with
    | arr aop =>
      rw [evalRhs_arr] at h
      cases ha : Own.evalArgs ρ args with
      | none => simp [ha, Sem.Result.ofOption, Sem.Result.bind] at h
      | some vs =>
        simp only [ha, Sem.Result.ofOption, Sem.Result.bind_ok] at h
        exact evalArr_noAlloc_size hr h
    | _ => exact evalRhs_prim_nonArr_size rfl h
  | call _ _ =>
    unfold evalRhs Own.evalRhs at h
    cases h

private theorem evalCall_zero_ne_ok {P : Program} {g : Fir.FunId} {vs : List RVal}
    {H : Heap false} {p : RVal × Heap false} :
    evalCall P 0 g vs H ≠ .ok p := by
  unfold evalCall
  cases hfd : P.source.fun? g with
  | none => simp
  | some fd =>
    cases hbd : P.bodies.get? g with
    | none => simp
    | some body =>
      simp only
      by_cases hlen : vs.length = fd.params.length
      · simp [hlen]
      · simp [hlen]

private theorem evalCode_noAlloc_size_aux {P : Program} {noAllocFuns : Src.NatSet}
    (hfuns : ∀ g, noAllocFuns.contains g = true →
      ∃ body, P.bodies.get? g = some body ∧
        checkOwnNoAllocBodyE s!"f{g}" noAllocFuns false true body = .ok ()) :
    ∀ (k : Nat),
      (∀ (m : Nat) (lbl : String) (c : Code) (ρ : Own.Env) (J : List JEntry)
         (H H' : Heap false) (slots : Src.NatMap RVal) (v : RVal),
        c.size + jweight J ≤ m →
        checkOwnNoAllocBodyE lbl noAllocFuns false true c = .ok () →
        (∀ e ∈ J, checkOwnNoAllocBodyE lbl noAllocFuns false true e.body = .ok ()) →
        eval P k ρ J H c slots = .ok (v, H') →
        H'.size = H.size) ∧
      (∀ (g : Fir.FunId) (vs : List RVal) (H H' : Heap false) (v : RVal),
        noAllocFuns.contains g = true →
        evalCall P k g vs H = .ok (v, H') →
        H'.size = H.size) := by
  intro k
  induction k with
  | zero =>
    have hcall0 : ∀ (g : Fir.FunId) (vs : List RVal) (H H' : Heap false) (v : RVal),
        noAllocFuns.contains g = true → evalCall P 0 g vs H = .ok (v, H') → H'.size = H.size :=
      fun _ _ _ _ _ _ he => absurd he evalCall_zero_ne_ok
    refine ⟨?_, hcall0⟩
    intro m
    induction m with
    | zero =>
      intro _ c _ _ _ _ _ _ hm _ _ _
      have := Code.size_pos c
      omega
    | succ m ih =>
      intro lbl c ρ J H H' slots v hm hc hJ he
      cases c with
      | act a c' =>
        rw [eval] at he
        cases ha : evalAction ρ H a with
        | ok Hm =>
          simp only [ha] at he
          have hs := ih lbl c' ρ J Hm H' slots v (by simp only [Code.size] at hm; omega) hc hJ he
          exact hs.trans (evalAction_size ha)
        | timeout | resource _ | trap | stuck => simp [ha] at he
      | bind x r c' =>
        cases r with
        | call g args =>
          simp only [eval] at he
          cases ha : Own.evalArgs ρ args with
          | none => simp [ha] at he
          | some vs =>
            simp only [ha] at he
            cases hcg : evalCall P 0 g vs H with
            | ok p => exact absurd hcg evalCall_zero_ne_ok
            | timeout | resource _ | trap | stuck => simp [hcg] at he
        | ctor ci args =>
          unfold checkOwnNoAllocBodyE at hc
          by_cases ha : ci.arity > 0
          · simp [ha] at hc
          · have h0 : ci.arity = 0 := by omega
            simp only [ha, ↓reduceIte] at hc
            simp only [eval] at he
            cases hr : evalRhs P.tables ρ H (.ctor ci args) with
            | ok p =>
              simp only [hr] at he
              have hs := ih lbl c' (ρ.insert x p.1) J p.2 H' slots v
                (by simp only [Code.size] at hm; omega) hc hJ he
              exact hs.trans (evalRhs_noAlloc_size h0 hr)
            | timeout | resource _ | trap | stuck => simp [hr] at he
        | prim op args =>
          cases hop : op.isArr with
          | false =>
            have hc' := (checkOwnNoAllocBodyE_prim_nonArr hop hc).2
            simp only [eval] at he
            cases hr : evalRhs P.tables ρ H (.prim op args) with
            | ok p =>
              simp only [hr] at he
              exact (ih lbl c' (ρ.insert x p.1) J p.2 H' slots v
                (by simp only [Code.size] at hm; omega) hc' hJ he).trans
                (evalRhs_prim_nonArr_size hop hr)
            | timeout | resource _ | trap | stuck => simp [hr] at he
          | true =>
            cases op with
            | arr aop =>
              unfold checkOwnNoAllocBodyE at hc
              cases hok : arrOpNoAllocB false aop with
              | false => simp [hok] at hc
              | true =>
                simp only [Bool.not_true, hok, ↓reduceIte] at hc
                simp only [eval] at he
                cases hr : evalRhs P.tables ρ H (.prim (.arr aop) args) with
                | ok p =>
                  simp only [hr] at he
                  exact (ih lbl c' (ρ.insert x p.1) J p.2 H' slots v
                    (by simp only [Code.size] at hm; omega) hc hJ he).trans
                    (evalRhs_noAlloc_size hok hr)
                | timeout | resource _ | trap | stuck => simp [hr] at he
            | _ => cases hop
        | arg a =>
          simp only [eval] at he
          cases hr : evalRhs P.tables ρ H (.arg a) with
          | ok p =>
            simp only [hr] at he
            have hs := ih lbl c' (ρ.insert x p.1) J p.2 H' slots v
              (by simp only [Code.size] at hm; omega) hc hJ he
            exact hs.trans (evalRhs_noAlloc_size trivial hr)
          | timeout | resource _ | trap | stuck => simp [hr] at he
        | proj y ck i =>
          simp only [eval] at he
          cases hr : evalRhs P.tables ρ H (.proj y ck i) with
          | ok p =>
            simp only [hr] at he
            have hs := ih lbl c' (ρ.insert x p.1) J p.2 H' slots v
              (by simp only [Code.size] at hm; omega) hc hJ he
            exact hs.trans (evalRhs_noAlloc_size trivial hr)
          | timeout | resource _ | trap | stuck => simp [hr] at he
      | reset _ _ _ _ _ _ => simp [checkOwnNoAllocBodyE] at hc
      | reuse _ _ _ _ _ _ => simp [checkOwnNoAllocBodyE] at hc
      | dropSlot _ _ => simp [checkOwnNoAllocBodyE] at hc
      | ensureUnique _ _ _ => simp [checkOwnNoAllocBodyE] at hc
      | jp j ps cap rec body c' =>
        unfold checkOwnNoAllocBodyE at hc
        cases hb : checkOwnNoAllocBodyE lbl noAllocFuns false true body with
        | error _ => simp [hb] at hc
        | ok u =>
          cases u; simp only [hb] at hc
          rw [eval] at he
          have hJ' : ∀ e ∈ ({ id := j, charged := false, env := ρ, params := ps, body, isRec := rec } :: J),
              checkOwnNoAllocBodyE lbl noAllocFuns false true e.body = .ok () := by
            intro e hm'; rcases List.mem_cons.mp hm' with rfl | hr
            · exact hb
            · exact hJ e hr
          exact ih lbl c' ρ _ H H' slots v
            (by simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte] at hm ⊢; omega)
            hc hJ' he
      | jmp j args =>
        rw [eval] at he
        split at he
        · next e rest vs hl _ =>
          split at he
          · split at he
            · simp at he
            · next hch =>
              have hmem : e ∈ J := by
                have hlk : ∀ (xs : List JEntry), lookupJ j xs = some (e, rest) → e ∈ xs := by
                  intro xs; induction xs with
                  | nil => intro h; simp [lookupJ] at h
                  | cons x xs ihx =>
                    intro h; unfold lookupJ at h; split at h
                    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (ihx h)
                exact hlk J hl
              have hsub0 : ∀ (xs : List JEntry), lookupJ j xs = some (e, rest) → ∀ x ∈ rest, x ∈ xs := by
                intro xs; induction xs with
                | nil => intro h; simp [lookupJ] at h
                | cons y ys ihy =>
                  intro h x hx; unfold lookupJ at h; split at h
                  · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2] at hx; exact List.mem_cons_of_mem _ hx
                  · exact List.mem_cons_of_mem _ (ihy h x hx)
              have hJe : ∀ x ∈ e.after rest, checkOwnNoAllocBodyE lbl noAllocFuns false true x.body = .ok () := by
                intro x hx; unfold JEntry.after at hx
                by_cases hr : e.isRec = true
                · simp only [hr, ↓reduceIte, List.mem_cons] at hx
                  rcases hx with rfl | hrest
                  · exact hJ e hmem
                  · exact hJ x (hsub0 J hl x hrest)
                · have hrf : e.isRec = false := Bool.eq_false_iff.mpr hr
                  simp only [hrf, Bool.false_eq_true, ↓reduceIte] at hx
                  exact hJ x (hsub0 J hl x hx)
              have hw := lookupJ_weight j hl
              simp only [JEntry.weight, hch, Bool.false_eq_true, ↓reduceIte] at hw
              exact ih lbl e.body _ (e.after rest) H H' .leaf v
                (by rw [JEntry.jweight_after]; simp only [Code.size] at hm; omega) (hJ e hmem) hJe he
          · simp at he
        · simp at he
      | case x alts d =>
        unfold checkOwnNoAllocBodyE at hc
        cases ha : checkOwnNoAllocAltsE lbl noAllocFuns false true alts with
        | error _ => simp [ha] at hc
        | ok u =>
          cases u; simp only [ha] at hc
          rw [eval] at he
          cases hρ : ρ.get? x with
          | none => simp [hρ] at he
          | some w =>
            cases hv : w.asCtor P.source.known H with
            | none => simp [hρ, hv] at he
            | some pair =>
              simp only [hρ, hv] at he
              have halts : ∀ (as : List Alt),
                  Code.altsSize as + Code.optSize d + jweight J ≤ m →
                  checkOwnNoAllocAltsE lbl noAllocFuns false true as = .ok () →
                  evalAlts P 0 ρ J H pair.1 as d slots = .ok (v, H') →
                  H'.size = H.size := by
                intro as
                induction as with
                | nil =>
                  intro hma _ hea
                  rw [evalAlts.eq_def] at hea
                  cases d with
                  | none => simp at hea
                  | some dc =>
                    exact ih lbl dc ρ J H H' slots v
                      (by simp only [Code.altsSize, Code.optSize] at hma; omega) hc hJ hea
                | cons a rest iha =>
                  intro hma hca hea
                  cases a with
                  | mk key' body' =>
                    unfold checkOwnNoAllocAltsE at hca
                    cases hb' : checkOwnNoAllocBodyE lbl noAllocFuns false true body' with
                    | error _ => simp [hb'] at hca
                    | ok u' =>
                      cases u'; simp only [hb'] at hca
                      rw [evalAlts.eq_def] at hea
                      dsimp only at hea
                      split at hea
                      · exact ih lbl body' ρ J H H' slots v
                          (by simp only [Code.altsSize] at hma; omega) hb' hJ hea
                      · exact iha (by simp only [Code.altsSize] at hma; have := Code.size_pos body'; omega) hca hea
              exact halts alts (by simp only [Code.size] at hm; omega) ha he
      | ret a =>
        rw [eval] at he
        cases ha : Own.evalArg ρ a with
        | none => simp [ha] at he
        | some w => simp only [ha, Sem.Result.ok.injEq, Prod.mk.injEq] at he; rw [← he.2]
      | tcall g args =>
        rw [eval] at he
        cases ha : Own.evalArgs ρ args with
        | none => simp [ha] at he
        | some vs => simp only [ha] at he; exact hcall0 g vs H H' v (by unfold checkOwnNoAllocBodyE at hc; split at hc <;> simp_all) he
      | trap => rw [eval] at he; cases he
  | succ k ihk =>
    have hcall : ∀ (g : Fir.FunId) (vs : List RVal) (H H' : Heap false) (v : RVal),
        noAllocFuns.contains g = true → evalCall P (k + 1) g vs H = .ok (v, H') → H'.size = H.size := by
      intro g vs H H' v hg he
      obtain ⟨body, hbody, hchk⟩ := hfuns g hg
      rw [evalCall] at he
      cases hfd : P.source.fun? g with
      | none => simp [hfd, hbody] at he
      | some fd =>
        simp only [hfd, hbody] at he
        split at he
        · exact ihk.1 _ s!"f{g}" body _ [] H H' .leaf v (Nat.le_refl _) hchk
            (fun _ hm => by cases hm) he
        · cases he
    refine ⟨?_, hcall⟩
    intro m
    induction m with
    | zero =>
      intro _ c _ _ _ _ _ _ hm _ _ _
      have := Code.size_pos c
      omega
    | succ m ih =>
      intro lbl c ρ J H H' slots v hm hc hJ he
      cases c with
      | act a c' =>
        rw [eval] at he
        cases ha : evalAction ρ H a with
        | ok Hm =>
          simp only [ha] at he
          exact (ih lbl c' ρ J Hm H' slots v (by simp only [Code.size] at hm; omega) hc hJ he).trans
            (evalAction_size ha)
        | timeout | resource _ | trap | stuck => simp [ha] at he
      | bind x r c' =>
        cases r with
        | call g args =>
          have hg : noAllocFuns.contains g = true := by
            unfold checkOwnNoAllocBodyE at hc
            cases hcg : noAllocFuns.contains g with
            | false => simp [hcg] at hc
            | true => rfl
          have hc' : checkOwnNoAllocBodyE lbl noAllocFuns false true c' = .ok () := by
            unfold checkOwnNoAllocBodyE at hc; simp [hg] at hc; exact hc
          rw [eval] at he
          cases ha : Own.evalArgs ρ args with
          | none => simp [ha] at he
          | some vs =>
            simp only [ha] at he
            cases hcg : evalCall P (k + 1) g vs H with
            | ok p =>
              simp only [hcg] at he
              exact (ih lbl c' (ρ.insert x p.1) J p.2 H' slots v
                (by simp only [Code.size] at hm; omega) hc' hJ he).trans
                (hcall g vs H p.2 p.1 hg hcg)
            | timeout | resource _ | trap | stuck => simp [hcg] at he
        | ctor ci args =>
          unfold checkOwnNoAllocBodyE at hc
          by_cases ha : ci.arity > 0
          · simp [ha] at hc
          · have h0 : ci.arity = 0 := by omega
            simp only [ha, ↓reduceIte] at hc
            simp only [eval] at he
            cases hr : evalRhs P.tables ρ H (.ctor ci args) with
            | ok p =>
              simp only [hr] at he
              exact (ih lbl c' (ρ.insert x p.1) J p.2 H' slots v
                (by simp only [Code.size] at hm; omega) hc hJ he).trans
                (evalRhs_noAlloc_size h0 hr)
            | timeout | resource _ | trap | stuck => simp [hr] at he
        | prim op args =>
          cases hop : op.isArr with
          | false =>
            have hc' := (checkOwnNoAllocBodyE_prim_nonArr hop hc).2
            simp only [eval] at he
            cases hr : evalRhs P.tables ρ H (.prim op args) with
            | ok p =>
              simp only [hr] at he
              exact (ih lbl c' (ρ.insert x p.1) J p.2 H' slots v
                (by simp only [Code.size] at hm; omega) hc' hJ he).trans
                (evalRhs_prim_nonArr_size hop hr)
            | timeout | resource _ | trap | stuck => simp [hr] at he
          | true =>
            cases op with
            | arr aop =>
              unfold checkOwnNoAllocBodyE at hc
              cases hok : arrOpNoAllocB false aop with
              | false => simp [hok] at hc
              | true =>
                simp only [Bool.not_true, hok, ↓reduceIte] at hc
                simp only [eval] at he
                cases hr : evalRhs P.tables ρ H (.prim (.arr aop) args) with
                | ok p =>
                  simp only [hr] at he
                  exact (ih lbl c' (ρ.insert x p.1) J p.2 H' slots v
                    (by simp only [Code.size] at hm; omega) hc hJ he).trans
                    (evalRhs_noAlloc_size hok hr)
                | timeout | resource _ | trap | stuck => simp [hr] at he
            | _ => cases hop
        | arg a =>
          simp only [eval] at he
          cases hr : evalRhs P.tables ρ H (.arg a) with
          | ok p =>
            simp only [hr] at he
            exact (ih lbl c' (ρ.insert x p.1) J p.2 H' slots v
              (by simp only [Code.size] at hm; omega) hc hJ he).trans
              (evalRhs_noAlloc_size trivial hr)
          | timeout | resource _ | trap | stuck => simp [hr] at he
        | proj y ck i =>
          simp only [eval] at he
          cases hr : evalRhs P.tables ρ H (.proj y ck i) with
          | ok p =>
            simp only [hr] at he
            exact (ih lbl c' (ρ.insert x p.1) J p.2 H' slots v
              (by simp only [Code.size] at hm; omega) hc hJ he).trans
              (evalRhs_noAlloc_size trivial hr)
          | timeout | resource _ | trap | stuck => simp [hr] at he
      | reset _ _ _ _ _ _ => simp [checkOwnNoAllocBodyE] at hc
      | reuse _ _ _ _ _ _ => simp [checkOwnNoAllocBodyE] at hc
      | dropSlot _ _ => simp [checkOwnNoAllocBodyE] at hc
      | ensureUnique _ _ _ => simp [checkOwnNoAllocBodyE] at hc
      | jp j ps cap rec body c' =>
        unfold checkOwnNoAllocBodyE at hc
        cases hb : checkOwnNoAllocBodyE lbl noAllocFuns false true body with
        | error _ => simp [hb] at hc
        | ok u =>
          cases u; simp only [hb] at hc
          rw [eval] at he
          have hJ' : ∀ e ∈ ({ id := j, charged := false, env := ρ, params := ps, body, isRec := rec } :: J),
              checkOwnNoAllocBodyE lbl noAllocFuns false true e.body = .ok () := by
            intro e hm'; rcases List.mem_cons.mp hm' with rfl | hr
            · exact hb
            · exact hJ e hr
          exact ih lbl c' ρ _ H H' slots v
            (by simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte] at hm ⊢; omega)
            hc hJ' he
      | jmp j args =>
        rw [eval] at he
        split at he
        · next e rest vs hl _ =>
          split at he
          · have hmem : e ∈ J := by
              have hlk : ∀ (xs : List JEntry), lookupJ j xs = some (e, rest) → e ∈ xs := by
                intro xs; induction xs with
                | nil => intro h; simp [lookupJ] at h
                | cons x xs ihx =>
                  intro h; unfold lookupJ at h; split at h
                  · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (ihx h)
              exact hlk J hl
            have hsub0 : ∀ (xs : List JEntry), lookupJ j xs = some (e, rest) → ∀ x ∈ rest, x ∈ xs := by
              intro xs; induction xs with
              | nil => intro h; simp [lookupJ] at h
              | cons y ys ihy =>
                intro h x hx; unfold lookupJ at h; split at h
                · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2] at hx; exact List.mem_cons_of_mem _ hx
                · exact List.mem_cons_of_mem _ (ihy h x hx)
            have hJe : ∀ x ∈ e.after rest, checkOwnNoAllocBodyE lbl noAllocFuns false true x.body = .ok () := by
              intro x hx; unfold JEntry.after at hx
              by_cases hr : e.isRec = true
              · simp only [hr, ↓reduceIte, List.mem_cons] at hx
                rcases hx with rfl | hrest
                · exact hJ e hmem
                · exact hJ x (hsub0 J hl x hrest)
              · have hrf : e.isRec = false := Bool.eq_false_iff.mpr hr
                simp only [hrf, Bool.false_eq_true, ↓reduceIte] at hx
                exact hJ x (hsub0 J hl x hx)
            split at he
            · exact ihk.1 _ lbl e.body _ (e.after rest) H H' .leaf v (Nat.le_refl _)
                (hJ e hmem) hJe he
            · next hch =>
              have hw := lookupJ_weight j hl
              simp only [JEntry.weight, hch, Bool.false_eq_true, ↓reduceIte] at hw
              exact ih lbl e.body _ (e.after rest) H H' .leaf v
                (by rw [JEntry.jweight_after]; simp only [Code.size] at hm; omega) (hJ e hmem) hJe he
          · simp at he
        · simp at he
      | case x alts d =>
        unfold checkOwnNoAllocBodyE at hc
        cases ha : checkOwnNoAllocAltsE lbl noAllocFuns false true alts with
        | error _ => simp [ha] at hc
        | ok u =>
          cases u; simp only [ha] at hc
          rw [eval] at he
          cases hρ : ρ.get? x with
          | none => simp [hρ] at he
          | some w =>
            cases hv : w.asCtor P.source.known H with
            | none => simp [hρ, hv] at he
            | some pair =>
              simp only [hρ, hv] at he
              have halts : ∀ (as : List Alt),
                  Code.altsSize as + Code.optSize d + jweight J ≤ m →
                  checkOwnNoAllocAltsE lbl noAllocFuns false true as = .ok () →
                  evalAlts P (k + 1) ρ J H pair.1 as d slots = .ok (v, H') →
                  H'.size = H.size := by
                intro as
                induction as with
                | nil =>
                  intro hma _ hea
                  rw [evalAlts.eq_def] at hea
                  cases d with
                  | none => simp at hea
                  | some dc =>
                    exact ih lbl dc ρ J H H' slots v
                      (by simp only [Code.altsSize, Code.optSize] at hma; omega) hc hJ hea
                | cons a rest iha =>
                  intro hma hca hea
                  cases a with
                  | mk key' body' =>
                    unfold checkOwnNoAllocAltsE at hca
                    cases hb' : checkOwnNoAllocBodyE lbl noAllocFuns false true body' with
                    | error _ => simp [hb'] at hca
                    | ok u' =>
                      cases u'; simp only [hb'] at hca
                      rw [evalAlts.eq_def] at hea
                      dsimp only at hea
                      split at hea
                      · exact ih lbl body' ρ J H H' slots v
                          (by simp only [Code.altsSize] at hma; omega) hb' hJ hea
                      · exact iha (by simp only [Code.altsSize] at hma; have := Code.size_pos body'; omega) hca hea
              exact halts alts (by simp only [Code.size] at hm; omega) ha he
      | ret a =>
        rw [eval] at he
        cases ha : Own.evalArg ρ a with
        | none => simp [ha] at he
        | some w => simp only [ha, Sem.Result.ok.injEq, Prod.mk.injEq] at he; rw [← he.2]
      | tcall g args =>
        rw [eval] at he
        cases ha : Own.evalArgs ρ args with
        | none => simp [ha] at he
        | some vs => simp only [ha] at he; exact hcall g vs H H' v (by unfold checkOwnNoAllocBodyE at hc; split at hc <;> simp_all) he
      | trap => rw [eval] at he; cases he

/-- **Strict zero-heap-allocation theorem**: for any program whose functions in
`noAllocFuns` pass `checkOwnNoAllocBodyE ... (natCells := false) (strictNoReuse := true)`
(closed under calls/tail-calls), every terminating execution starting in `noAllocFuns`
satisfies **`H'.size = H.size`** (zero cells ever allocated). -/
theorem noAlloc_eval_size_eq {P : Program} {noAllocFuns : Src.NatSet}
    (hfuns : ∀ g, noAllocFuns.contains g = true →
      ∃ body, P.bodies.get? g = some body ∧
        checkOwnNoAllocBodyE s!"f{g}" noAllocFuns false true body = .ok ())
    (k : Nat) (g : Fir.FunId) (vs : List RVal) (H H' : Heap false) (v : RVal)
    (hg : noAllocFuns.contains g = true)
    (he : evalCall P k g vs H = .ok (v, H')) :
    H'.size = H.size :=
  (evalCode_noAlloc_size_aux hfuns k).2 g vs H H' v hg he

end IxCC.Own.Plain.Proof.ModeElide
