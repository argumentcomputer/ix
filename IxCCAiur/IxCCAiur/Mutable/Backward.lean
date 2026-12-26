import IxCCAiur.Mutable.RuntimeSpecs
import IxCC.Own.Plain.Proof.Auto
import IxCC.Own.Plain.Proof.Mono
import IxCC.Fir.Proof.Mono
import Aiur.Mutable.Circuit.Soundness

set_option autoImplicit false
set_option backward.do.legacy false

/-! # Certified Backward Soundness of Perceus/FBIP `IxCC.Fir → Aiur.Mutable` (`IxCCAiur.Mutable.Backward`)

Proves end-to-end backward soundness of the Perceus/FBIP compiler pipeline
`compileFirToMutable : IxCC.Fir.Program → Except String (IxCC.Own.Plain.Program × MutProgram Nat)`:

1. **Function & Code Simulation (`lowerOwnPlain_call_backward`):**
   Threads `IxCC.Own.Plain.OwnedState`, `HeapModel.SimHeap`, `RuntimeSpecs.RamRel`,
   variable/slot/join-point environment relations, and address stability (`AddrPreserved`)
   through `RuntimeSpecs.evalFn_strong_ind`, proving that every successful Mutable Aiur
   evaluation of a lowered function corresponds to a successful `.ok` evaluation in BOTH
   `IxCC.Own.Plain.evalCall` and `IxCC.Fir.evalCall` (with zero `.stuck` disjunct).
2. **Entry-Point Backward Soundness (`compileFirToMutable_entry_backward`):**
   Lifts function-level soundness through `entryE` (`main<i>`), proving `heap = []` and
   exact `ScalarOutputMatch` between the decoded Goldilocks/field output and `IxCC.Fir.Val`.
3. **End-to-End Goldilocks STARK Soundness (`compileFirToMutable_stark_sound_goldilocks` &
   `compileFirToMutable_stark_sound_goldilocks_general`):**
   Composes `Aiur.Mutable.Circuit.mutable_circuit_sound_goldilocks` / `mutable_circuit_sound`
   with `compileFirToMutable_entry_backward`, deriving `IxCC.Fir.evalCall` and
   `IxCC.Own.Plain.evalCall` directly from an `AcceptedMutTrace` over Goldilocks.
4. **Non-Vacuity Witness (`compileFirToMutable_entry_backward_nonvacuity`):**
   Concretely instantiates all premises on a `IxCC.Fir.Program` over Goldilocks.
-/

namespace IxCCAiur.Mutable

open Aiur.Mutable
open IxCCAiur.Mutable.HeapModel
open IxCC.Own (RVal)
open IxCC.Own.Rc (Balance ExternalRoot refsIn refsIn_append refsIn_eq_zero refsIn_pos
  refsIn_fields_le dynCount edgeCount holdRoots reuseCell_balance reuse_exclusive
  canDup_field dropAll releaseOne setCell CanDup)
open IxCC.Own.Plain

/-! ## 1. Structural Lowering, Naming, Monotonicity, and Pattern Lemmas -/

private theorem compileFirToMutable_parts {fir : IxCC.Fir.Program}
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (h : compileFirToMutable fir = .ok (P, prog)) :
    P.source = fir ∧
    IxCC.Own.Plain.checkOwnedAuto fir P.bodies P.borrows P.uniqs = true ∧
    lowerOwnPlain P = .ok prog := by
  unfold compileFirToMutable at h
  dsimp only at h
  cases hchk : IxCC.Own.Plain.checkOwnedAuto fir
      (IxCC.Own.Plain.Live.liveMapDeep fir).1
      (IxCC.Own.Plain.Live.liveMapDeep fir).2.1
      (IxCC.Own.Plain.Live.liveMapDeep fir).2.2.1 with
  | false =>
    simp [hchk, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | true =>
    simp only [hchk, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
    cases hlow : lowerOwnPlain
        { source := fir
          bodies := (IxCC.Own.Plain.Live.liveMapDeep fir).1
          borrows := (IxCC.Own.Plain.Live.liveMapDeep fir).2.1
          uniqs := (IxCC.Own.Plain.Live.liveMapDeep fir).2.2.1 } with
    | error err => simp [hlow] at h
    | ok pr =>
      simp only [hlow, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, hchk, hlow⟩

private theorem mem_funList_of_fun? {F : IxCC.Fir.Program} {f : IxCC.Fir.FunId}
    {fd : IxCC.Fir.Fun} (hf : f < F.size) (hfd : F.fun? f = some fd) :
    (f, fd) ∈ F.funList := by
  unfold IxCC.Fir.Program.funList
  rw [List.mem_filterMap]
  exact ⟨f, List.mem_range.mpr hf, by simp [hfd]⟩

private theorem freshLocals_spec :
    ∀ (n : Nat) (st st' : LowerState) (names : List String),
      freshLocals n st = .ok (names, st') →
      names = (List.range n).map (fun k => localName (st.nextLocal + k)) ∧
      st' = { st with nextLocal := st.nextLocal + n }
  | 0, st, st', names, h => by
    simp only [freshLocals, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | n + 1, st, st', names, h => by
    simp only [freshLocals, bind, StateT.bind, freshLocal, Except.bind] at h
    cases ht : freshLocals n { st with nextLocal := st.nextLocal + 1 } with
    | error err => simp [ht] at h
    | ok res =>
      rcases res with ⟨tl, stMid⟩
      simp only [ht, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨htl, hst⟩ := freshLocals_spec n { st with nextLocal := st.nextLocal + 1 } stMid tl ht
      refine ⟨?_, ?_⟩
      · rw [htl, List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, List.cons.injEq, true_and]
        apply List.map_congr_left
        intro k _
        simp only [Function.comp_def]
        congr 1
        omega
      · rw [hst]
        simp only [LowerState.mk.injEq, and_true]
        omega

private theorem range_localName_nodup (base n : Nat) :
    ((List.range n).map (fun k => localName (base + k))).Nodup := by
  refine List.nodup_range.map_on ?_
  intro i _ j _ h
  have := localName_inj h
  omega

mutual

private theorem codeE_state_mono (cx : Cx) (fid : IxCC.Fir.FunId) :
    ∀ (c : Code) (vm : VarMap) (jenv : List JEntryL) (activeSlots : List Nat)
      (st st' : LowerState) (e : MutExpr Nat),
      codeE cx fid vm jenv activeSlots c st = .ok (e, st') →
      st.lifted <+: st'.lifted ∧ st.nextLocal ≤ st'.nextLocal ∧ st.nextJp ≤ st'.nextJp
  | .act (.inc x n) k, vm, jenv, activeSlots, st, st', e, h => by
    unfold codeE at h
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some nx =>
      simp only [hlu] at h
      split at h
      · simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
        cases hk : codeE cx fid vm jenv activeSlots k st with
        | error err => simp [hk] at h
        | ok res =>
          simp only [hk, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact codeE_state_mono cx fid k vm jenv activeSlots st res.2 res.1 hk
      · simp [liftExcept, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, Except.bind] at h
  | .act (.dec x) k, vm, jenv, activeSlots, st, st', e, h => by
    unfold codeE at h
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some nx =>
      simp only [hlu, bind, StateT.bind, Except.bind] at h
      cases hk : codeE cx fid vm jenv activeSlots k st with
      | error err => simp [hk] at h
      | ok res =>
        simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact codeE_state_mono cx fid k vm jenv activeSlots st res.2 res.1 hk
  | .bind x r k, vm, jenv, activeSlots, st, st', e, h => by
    unfold codeE at h
    cases hr : rhsE cx vm r with
    | error err => simp [hr, liftExcept, bind, StateT.bind, Except.bind] at h
    | ok re =>
      simp only [hr, liftExcept, freshLocal, bind, StateT.bind, Except.bind] at h
      cases hk : codeE cx fid ((x, localName st.nextLocal) :: vm) jenv activeSlots k
          { st with nextLocal := st.nextLocal + 1 } with
      | error err => simp [hk] at h
      | ok res =>
        simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hl, hn, hj⟩ := codeE_state_mono cx fid k _ jenv activeSlots
          { st with nextLocal := st.nextLocal + 1 } res.2 res.1 hk
        dsimp only at hn hj
        exact ⟨hl, by omega, hj⟩
  | .reset s x ctor fields uniq k, vm, jenv, activeSlots, st, st', e, h => by
    unfold codeE at h
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some nx =>
      simp only [hlu, bind, StateT.bind, Except.bind] at h
      cases hr : resetE cx nx ctor fields uniq with
      | error err => simp [hr, liftExcept] at h
      | ok re =>
        simp only [hr, liftExcept] at h
        cases hk : codeE cx fid vm jenv (s :: activeSlots) k st with
        | error err => simp [hk] at h
        | ok res =>
          simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact codeE_state_mono cx fid k vm jenv (s :: activeSlots) st res.2 res.1 hk
  | .reuse x s ctor args uniq k, vm, jenv, activeSlots, st, st', e, h => by
    unfold codeE at h
    cases hact : activeSlots.contains s with
    | false =>
      simp only [hact, Bool.false_eq_true, ↓reduceIte, liftExcept, throw, throwThe,
        MonadExceptOf.throw, bind, StateT.bind, Except.bind] at h
      cases h
    | true =>
      simp only [hact, ↓reduceIte, bind, StateT.bind, Except.bind, pure, StateT.pure,
        Except.pure] at h
      cases hr : reuseE cx vm s ctor args uniq with
      | error err => simp [hr, liftExcept] at h
      | ok re =>
        simp only [hr, liftExcept, freshLocal] at h
        cases hk : codeE cx fid ((x, localName st.nextLocal) :: vm) jenv (activeSlots.erase s) k
            { st with nextLocal := st.nextLocal + 1 } with
        | error err => simp [hk] at h
        | ok res =>
          simp only [hk, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hl, hn, hj⟩ := codeE_state_mono cx fid k _ jenv (activeSlots.erase s)
            { st with nextLocal := st.nextLocal + 1 } res.2 res.1 hk
          dsimp only at hn hj
          exact ⟨hl, by omega, hj⟩
  | .dropSlot s k, vm, jenv, activeSlots, st, st', e, h => by
    unfold codeE at h
    cases hact : activeSlots.contains s with
    | false =>
      simp only [hact, Bool.false_eq_true, ↓reduceIte, liftExcept, throw, throwThe,
        MonadExceptOf.throw, bind, StateT.bind, Except.bind] at h
      cases h
    | true =>
      simp only [hact, ↓reduceIte, bind, StateT.bind, Except.bind, pure, StateT.pure,
        Except.pure] at h
      cases hk : codeE cx fid vm jenv (activeSlots.erase s) k st with
      | error err => simp [hk] at h
      | ok res =>
        simp only [hk, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact codeE_state_mono cx fid k vm jenv (activeSlots.erase s) st res.2 res.1 hk
  | .ensureUnique dst src k, vm, jenv, activeSlots, st, st', e, h => by
    unfold codeE at h
    cases hlu : vm.lookup src with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some nsrc =>
      simp only [hlu, freshLocal, bind, StateT.bind, Except.bind] at h
      cases hk : codeE cx fid ((dst, localName st.nextLocal) :: vm) jenv activeSlots k
          { st with nextLocal := st.nextLocal + 1 } with
      | error err => simp [hk] at h
      | ok res =>
        simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hl, hn, hj⟩ := codeE_state_mono cx fid k _ jenv activeSlots
          { st with nextLocal := st.nextLocal + 1 } res.2 res.1 hk
        dsimp only at hn hj
        exact ⟨hl, by omega, hj⟩
  | .jp j ps _captured isRec body k, vm, jenv, activeSlots, st, st', e, h => by
    unfold codeE at h
    simp only [freshJp, emitLifted, bind, StateT.bind, Except.bind] at h
    cases hp : freshLocals ps.length { st with nextJp := st.nextJp + 1 } with
    | error err => simp [hp] at h
    | ok pres =>
      rcases pres with ⟨paramNames, st1⟩
      simp only [hp] at h
      obtain ⟨_, hst1⟩ := freshLocals_spec ps.length { st with nextJp := st.nextJp + 1 } st1 paramNames hp
      cases hb : codeE cx fid (bindVm vm ps paramNames)
          (if isRec then ⟨j, jpFunName fid st.nextJp, liveNames vm jenv, ps.length⟩ :: jenv
           else jenv) [] body st1 with
      | error err => simp [hb] at h
      | ok bres =>
        rcases bres with ⟨bodyExpr, st2⟩
        simp only [hb] at h
        obtain ⟨hlb, hnb, hjb⟩ := codeE_state_mono cx fid body _ _ [] st1 st2 bodyExpr hb
        let st3 : LowerState := { st2 with lifted := st2.lifted ++ [{
            name := jpFunName fid st.nextJp
            params := (flParamName, mutOptCellTy) ::
              (liveNames vm jenv ++ paramNames).map (·, valTy)
            result := valTy
            body := bodyExpr
            isMutable := true
            noMemoize := false }] }
        obtain ⟨hlk, hnk, hjk⟩ := codeE_state_mono cx fid k vm _ activeSlots st3 st' e h
        have hpref : st.lifted <+: st'.lifted := by
          have h1 : st.lifted = st1.lifted := by rw [hst1]
          have h2 : st2.lifted <+: st3.lifted := List.prefix_append _ _
          rw [h1]
          exact hlb.trans (h2.trans hlk)
        rw [hst1] at hnb hjb
        dsimp only [st3] at hnb hjb hnk hjk
        exact ⟨hpref, by omega, by omega⟩
  | .jmp j as, vm, jenv, activeSlots, st, st', e, h => by
    unfold codeE at h
    cases hj : jenv.find? (·.id == j) with
    | none => simp [hj, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some ji =>
      simp only [hj] at h
      split at h
      · simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
        cases ha : argsE vm as with
        | error err => simp [ha, liftExcept] at h
        | ok argEs =>
          simp only [ha, liftExcept, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨List.prefix_refl _, Nat.le_refl _, Nat.le_refl _⟩
      · simp [liftExcept, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, Except.bind] at h
  | .case x alts d, vm, jenv, activeSlots, st, st', e, h => by
    unfold codeE at h
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some nx =>
      simp only [hlu, bind, StateT.bind, Except.bind] at h
      cases halts : altsE cx fid vm jenv activeSlots alts st with
      | error err => simp [halts] at h
      | ok ares =>
        rcases ares with ⟨altEs, st1⟩
        simp only [halts] at h
        cases hd : optE cx fid vm jenv activeSlots d st1 with
        | error err => simp [hd] at h
        | ok dres =>
          rcases dres with ⟨dE, st2⟩
          simp only [hd, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hl1, hn1, hj1⟩ := altsE_state_mono cx fid alts vm jenv activeSlots st st1 altEs halts
          obtain ⟨hl2, hn2, hj2⟩ := optE_state_mono cx fid d vm jenv activeSlots st1 st2 dE hd
          exact ⟨hl1.trans hl2, Nat.le_trans hn1 hn2, Nat.le_trans hj1 hj2⟩
  | .ret a, vm, jenv, activeSlots, st, st', e, h => by
    unfold codeE at h
    cases ha : argE vm a with
    | error err => simp [ha, liftExcept] at h
    | ok ae =>
      simp only [ha, liftExcept, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨List.prefix_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | .tcall g as, vm, jenv, activeSlots, st, st', e, h => by
    unfold codeE at h
    cases hf : cx.F.fun? g with
    | none => simp [hf, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some fd =>
      simp only [hf] at h
      split at h
      · simp only [bind, pure] at h
        split at h
        · cases ha : argsE vm as with
          | error err => simp [ha, liftExcept, bind, StateT.bind, Except.bind] at h
          | ok argEs =>
            simp only [ha, liftExcept, bind, pure, StateT.bind, StateT.pure,
              Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨List.prefix_refl _, Nat.le_refl _, Nat.le_refl _⟩
        · simp [liftExcept, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, Except.bind] at h
      · simp [liftExcept, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, Except.bind] at h
  | .trap, _, _, _, st, st', e, h => by
    simp only [codeE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.prefix_refl _, Nat.le_refl _, Nat.le_refl _⟩

private theorem altsE_state_mono (cx : Cx) (fid : IxCC.Fir.FunId) :
    ∀ (alts : List Alt) (vm : VarMap) (jenv : List JEntryL) (activeSlots : List Nat)
      (st st' : LowerState) (res : List (IxCC.Key.CtorKey × MutExpr Nat)),
      altsE cx fid vm jenv activeSlots alts st = .ok (res, st') →
      st.lifted <+: st'.lifted ∧ st.nextLocal ≤ st'.nextLocal ∧ st.nextJp ≤ st'.nextJp
  | [], _, _, _, st, st', res, h => by
    simp only [altsE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.prefix_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | .mk k b :: rest, vm, jenv, activeSlots, st, st', res, h => by
    unfold altsE at h
    simp only [bind, StateT.bind, Except.bind] at h
    cases hb : codeE cx fid vm jenv activeSlots b st with
    | error err => simp [hb] at h
    | ok bres =>
      rcases bres with ⟨be, st1⟩
      simp only [hb] at h
      cases hr : altsE cx fid vm jenv activeSlots rest st1 with
      | error err => simp [hr] at h
      | ok rres =>
        rcases rres with ⟨re, st2⟩
        simp only [hr, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hl1, hn1, hj1⟩ := codeE_state_mono cx fid b vm jenv activeSlots st st1 be hb
        obtain ⟨hl2, hn2, hj2⟩ := altsE_state_mono cx fid rest vm jenv activeSlots st1 st2 re hr
        exact ⟨hl1.trans hl2, Nat.le_trans hn1 hn2, Nat.le_trans hj1 hj2⟩

private theorem optE_state_mono (cx : Cx) (fid : IxCC.Fir.FunId) :
    ∀ (d : Option Code) (vm : VarMap) (jenv : List JEntryL) (activeSlots : List Nat)
      (st st' : LowerState) (res : Option (MutExpr Nat)),
      optE cx fid vm jenv activeSlots d st = .ok (res, st') →
      st.lifted <+: st'.lifted ∧ st.nextLocal ≤ st'.nextLocal ∧ st.nextJp ≤ st'.nextJp
  | none, _, _, _, st, st', res, h => by
    simp only [optE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.prefix_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | some c, vm, jenv, activeSlots, st, st', res, h => by
    unfold optE at h
    simp only [bind, StateT.bind, Except.bind] at h
    cases hc : codeE cx fid vm jenv activeSlots c st with
    | error err => simp [hc] at h
    | ok cres =>
      rcases cres with ⟨ce, st1⟩
      simp only [hc, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact codeE_state_mono cx fid c vm jenv activeSlots st st1 ce hc

end

private theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (a, b) :: rest, k, v, h => by
    simp only [List.lookup] at h
    by_cases hka : k = a
    · subst hka
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · have hbf : (k == a) = false := beq_false_of_ne hka
      simp only [hbf] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

private theorem bindVm_lookup_of_not_mem :
    ∀ (vm : VarMap) (ps : List IxCC.Fir.Var) (nms : List String) (x : IxCC.Fir.Var),
      x ∉ ps → (bindVm vm ps nms).lookup x = vm.lookup x
  | vm, [], _, _, _ => rfl
  | vm, _ :: _, [], _, _ => rfl
  | vm, p :: ps, nm :: nms, x, hnot => by
    have hne : x ≠ p := fun he => hnot (by simp [he])
    have hrest : x ∉ ps := fun hm => hnot (List.mem_cons_of_mem _ hm)
    simp only [bindVm]
    rw [bindVm_lookup_of_not_mem ((p, nm) :: vm) ps nms x hrest]
    simp [List.lookup, beq_false_of_ne hne]

private theorem bindVm_lookup_getElem :
    ∀ (vm : VarMap) (ps : List IxCC.Fir.Var) (nms : List String) (i : Nat),
      ps.Nodup → (hlen : ps.length = nms.length) → (hi : i < ps.length) →
      (bindVm vm ps nms).lookup ps[i] = some (nms[i]'(hlen ▸ hi))
  | _, [], _, _, _, _, hi => by simp at hi
  | _, _ :: _, [], _, _, hlen, _ => by simp at hlen
  | vm, p :: ps, nm :: nms, 0, hnd, _, _ => by
    rw [List.nodup_cons] at hnd
    simp only [bindVm, List.getElem_cons_zero]
    rw [bindVm_lookup_of_not_mem ((p, nm) :: vm) ps nms p hnd.1]
    simp [List.lookup]
  | vm, p :: ps, nm :: nms, i + 1, hnd, hlen, hi => by
    rw [List.nodup_cons] at hnd
    simp only [bindVm, List.getElem_cons_succ]
    exact bindVm_lookup_getElem ((p, nm) :: vm) ps nms i hnd.2 (by simpa using hlen) (by simpa using hi)

private theorem bindVm_mem :
    ∀ (vm : VarMap) (ps : List IxCC.Fir.Var) (nms : List String) (q : IxCC.Fir.Var × String),
      q ∈ bindVm vm ps nms → q ∈ vm ∨ q.2 ∈ nms
  | _, [], _, _, h => Or.inl h
  | _, _ :: _, [], _, h => Or.inl h
  | vm, p :: ps, nm :: nms, q, h => by
    rcases bindVm_mem ((p, nm) :: vm) ps nms q h with hvm | hnms
    · rcases List.mem_cons.mp hvm with rfl | hrest
      · exact Or.inr List.mem_cons_self
      · exact Or.inl hrest
    · exact Or.inr (List.mem_cons_of_mem _ hnms)

private theorem mem_liveNames_iff (vm : VarMap) (jenv : List JEntryL) (nm : String) :
    nm ∈ liveNames vm jenv ↔ nm ∈ vm.map Prod.snd ∨ nm ∈ jenv.flatMap (·.capNames) := by
  simp [liveNames, List.mem_eraseDups]

private theorem nodup_eraseDupsBy_aux {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l acc : List α), acc.Nodup → (List.eraseDupsBy.loop (· == ·) l acc).Nodup
  | [], acc, hacc => by
    simpa [List.eraseDupsBy.loop] using List.nodup_reverse.mpr hacc
  | x :: xs, acc, hacc => by
    unfold List.eraseDupsBy.loop
    split
    · exact nodup_eraseDupsBy_aux xs acc hacc
    · rename_i hm
      apply nodup_eraseDupsBy_aux xs (x :: acc)
      rw [List.nodup_cons]
      refine ⟨?_, hacc⟩
      intro hmem
      have htrue : (acc.any (x == ·)) = true :=
        List.any_eq_true.mpr ⟨x, hmem, beq_self_eq_true x⟩
      rw [hm] at htrue
      cases htrue

private theorem nodup_liveNames (vm : VarMap) (jenv : List JEntryL) :
    (liveNames vm jenv).Nodup :=
  nodup_eraseDupsBy_aux _ [] List.nodup_nil

private theorem underscore_ne_fl {s : String} (hs : s.toList.head? = some '_') :
    s ≠ flParamName := by
  intro he
  subst he
  simp [flParamName] at hs

private theorem underscore_ne_localName {s : String} (hs : s.toList.head? = some '_') (n : Nat) :
    s ≠ localName n := by
  intro he
  subst he
  simp [localName] at hs

private theorem underscore_ne_slotName {s : String} (hs : s.toList.head? = some '_') (k : Nat) :
    s ≠ slotName k := by
  intro he
  subst he
  simp [slotName] at hs

private theorem localName_ne_of_lt {n m : Nat} (h : n < m) : localName n ≠ localName m :=
  fun he => by have := localName_inj he; omega

private theorem entryParamNames_nodup (n : Nat) :
    ((List.range n).map entryParamName).Nodup := by
  refine List.nodup_range.map_on ?_
  intro i _ j _ h
  exact entryParamName_inj h

private theorem find?_of_ctorEntryAux :
    ∀ (base : Nat) (l : List IxCC.Lam.CtorInfo) (k : IxCC.Key.CtorKey)
      (idx : Nat) (e : IxCC.Lam.CtorInfo),
      ctorEntryAux base l k = some (idx, e) →
      l.find? (·.key == k) = some e
  | _, [], _, _, _, h => by simp [ctorEntryAux] at h
  | base, x :: xs, k, idx, e, h => by
    unfold ctorEntryAux at h
    by_cases hk : (x.key == k) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      simp [hk]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      have hbf : (x.key == k) = false := Bool.eq_false_iff.mpr hk
      simp only [List.find?_cons, hbf]
      exact find?_of_ctorEntryAux (base + 1) xs k idx e h

private theorem find?_of_ctorEntry? {ctors : List IxCC.Lam.CtorInfo} {k : IxCC.Key.CtorKey}
    {idx : Nat} {e : IxCC.Lam.CtorInfo} (h : ctorEntry? ctors k = some (idx, e)) :
    ctors.find? (·.key == k) = some e :=
  find?_of_ctorEntryAux 0 ctors k idx e h

private theorem ctorEntry?_eq_of_key {ctors : List IxCC.Lam.CtorInfo} {k : IxCC.Key.CtorKey}
    {idx₁ idx₂ : Nat} {e₁ e₂ : IxCC.Lam.CtorInfo}
    (h₁ : ctorEntry? ctors k = some (idx₁, e₁))
    (h₂ : ctorEntry? ctors k = some (idx₂, e₂)) :
    idx₁ = idx₂ ∧ e₁ = e₂ := by
  rw [h₁] at h₂
  simpa using h₂

private theorem ctorKey_eq_of_entry_idx {ctors : List IxCC.Lam.CtorInfo}
    {k₁ k₂ : IxCC.Key.CtorKey} {idx : Nat} {e₁ e₂ : IxCC.Lam.CtorInfo}
    (h₁ : ctorEntry? ctors k₁ = some (idx, e₁))
    (h₂ : ctorEntry? ctors k₂ = some (idx, e₂)) :
    k₁ = k₂ ∧ e₁ = e₂ := by
  have hk₁ : ctorIdx? ctors k₁ = some idx := by simp [ctorIdx?, h₁]
  have hk₂ : ctorIdx? ctors k₂ = some idx := by simp [ctorIdx?, h₂]
  have hk : k₁ = k₂ := ctorIdx?_inj hk₁ hk₂
  subst hk
  exact ⟨rfl, (ctorEntry?_eq_of_key h₁ h₂).2⟩

private theorem firstPerKey_find?_aux :
    ∀ (acc xs : List (IxCC.Key.CtorKey × MutExpr Nat)) (k : IxCC.Key.CtorKey),
      (firstPerKey acc xs).find? (·.1 == k) =
        match acc.reverse.find? (·.1 == k) with
        | some p => some p
        | none => xs.find? (·.1 == k)
  | acc, [], k => by
    simp only [firstPerKey]
    cases acc.reverse.find? (·.1 == k) <;> rfl
  | acc, (k', e) :: rest, k => by
    unfold firstPerKey
    by_cases hseen : acc.any (·.1 == k') = true
    · simp only [hseen, ↓reduceIte]
      rw [firstPerKey_find?_aux acc rest k]
      cases hrev : acc.reverse.find? (·.1 == k) with
      | some p => rfl
      | none =>
        have hne : (k' == k) = false := by
          cases hkk : (k' == k) with
          | false => rfl
          | true =>
            have hkEq : k' = k := beq_iff_eq.mp hkk
            subst hkEq
            rw [List.any_eq_true] at hseen
            obtain ⟨q, hq, hqk⟩ := hseen
            have hqrev : q ∈ acc.reverse := List.mem_reverse.mpr hq
            have hnone := List.find?_eq_none.mp hrev q hqrev
            exact absurd hqk hnone
        simp [hne]
    · simp only [hseen, Bool.false_eq_true, ↓reduceIte]
      rw [firstPerKey_find?_aux ((k', e) :: acc) rest k]
      simp only [List.reverse_cons, List.find?_append]
      cases hrev : acc.reverse.find? (·.1 == k) with
      | some p => simp
      | none =>
        cases hkk : (k' == k) <;> simp [hkk]

private theorem firstPerKey_find? (xs : List (IxCC.Key.CtorKey × MutExpr Nat))
    (k : IxCC.Key.CtorKey) :
    (firstPerKey [] xs).find? (·.1 == k) = xs.find? (·.1 == k) := by
  simpa using firstPerKey_find?_aux [] xs k

private theorem bindingsList_replicate_wildcard {F A : Type} [DecidableEq F] :
    ∀ {n : Nat} {vs : List (MutValue F A)},
      vs.length = n →
      MutPattern.bindingsList (List.replicate n MutPattern.wildcard) vs = some []
  | 0, [], _ => by simp [MutPattern.bindingsList]
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], h => by simp at h
  | n + 1, _ :: vs, h => by
    simp only [List.replicate_succ, MutPattern.bindingsList, MutPattern.bindings,
      bind, Option.bind, pure]
    rw [bindingsList_replicate_wildcard (by simpa using h)]
    rfl

private theorem bindingsList_projPats_aux {F A : Type} [DecidableEq F] :
    ∀ (base n i : Nat) (vs : List (MutValue F A)) (hlen : vs.length = n),
      MutPattern.bindingsList
        ((List.range n).map fun j =>
          if base + j = i then (MutPattern.bind "_v" : MutPattern F) else MutPattern.wildcard)
        vs =
        if hcond : base ≤ i ∧ i < base + n then some [("_v", vs[i - base]'(by rw [hlen]; omega))] else some []
  | _, 0, _, [], _ => by simp [MutPattern.bindingsList]
  | _, 0, _, _ :: _, h => by simp at h
  | _, _ + 1, _, [], h => by simp at h
  | base, n + 1, i, v :: vs, h => by
    have hlen : vs.length = n := by simpa using h
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def, Nat.add_zero, MutPattern.bindingsList]
    have hmap : ((List.range n).map fun x =>
        if base + (x + 1) = i then (MutPattern.bind "_v" : MutPattern F) else MutPattern.wildcard) =
        ((List.range n).map fun j =>
          if (base + 1) + j = i then (MutPattern.bind "_v" : MutPattern F) else MutPattern.wildcard) := by
      apply List.map_congr_left
      intro x _
      have hx : base + (x + 1) = base + 1 + x := by omega
      rw [hx]
    rw [hmap]
    have ih := bindingsList_projPats_aux (F := F) (A := A) (base + 1) n i vs hlen
    by_cases hbi : base = i
    · subst hbi
      have hcond : ¬(base + 1 ≤ base ∧ base < base + 1 + n) := by omega
      simp only [↓reduceIte, MutPattern.bindings, ih, hcond, ↓reduceDIte, bind, Option.bind, pure,
        List.append_nil]
      have hlt : base ≤ base ∧ base < base + (n + 1) := by omega
      simp [hlt]
    · simp only [hbi, ↓reduceIte, MutPattern.bindings, ih, bind, Option.bind, pure]
      by_cases hrange : base + 1 ≤ i ∧ i < base + 1 + n
      · have hrange' : base ≤ i ∧ i < base + (n + 1) := by omega
        simp only [hrange, hrange', ↓reduceDIte, List.nil_append, Option.some.injEq,
          List.cons.injEq, Prod.mk.injEq, true_and, and_true]
        have hsub : i - base = (i - (base + 1)) + 1 := by omega
        simp [hsub]
      · have hrange2 : ¬(base < i ∧ i < base + 1 + n) := by omega
        have hrange' : ¬(base ≤ i ∧ i < base + (n + 1)) := by omega
        simp [hrange2, hrange']

private theorem bindingsList_projPats {F A : Type} [DecidableEq F]
    {i : Nat} {vs : List (MutValue F A)} (hi : i < vs.length) :
    MutPattern.bindingsList
      ((List.range vs.length).map fun j =>
        if j = i then (MutPattern.bind "_v" : MutPattern F) else MutPattern.wildcard)
      vs = some [("_v", vs[i])] := by
  have h := bindingsList_projPats_aux (F := F) (A := A) 0 vs.length i vs rfl
  simpa [hi] using h

private theorem selectArm_c0Arms {F : Type} [Field F] [DecidableEq F]
    (sc : PrimSpec.SmallCast F) {cx : Cx}
    (hsmall : cx.F.ctors.length < natLimit)
    {key : IxCC.Key.CtorKey} {idx : Nat} {entry : IxCC.Lam.CtorInfo}
    (hEntry : cx.ctorEntry? key = some (idx, entry)) (hArity : entry.arity = 0)
    (xs : List (IxCC.Key.CtorKey × MutExpr Nat)) (fallback : MutExpr Nat) :
    selectArm (.field (idx : F) : MutSourceValue F)
      ((c0Arms cx xs ++ [(MutPattern.wildcard, fallback)]).map
        fun (arm : MutPattern Nat × MutExpr Nat) =>
          (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
      some ([], (((xs.find? (·.1 == key)).map Prod.snd).getD fallback).map (Nat.cast : Nat → F)) := by
  have hidxLt : idx < natLimit := lt_trans (ctorEntry?_idx_lt hEntry) hsmall
  induction xs with
  | nil => simp [c0Arms, selectArm, MutPattern.map, MutPattern.bindings]
  | cons hd tl ih =>
    rcases hd with ⟨k', body⟩
    unfold c0Arms
    by_cases hk : k' = key
    · subst hk
      simp only [hEntry, hArity, beq_self_eq_true, ↓reduceIte, List.cons_append, List.map_cons,
        selectArm, MutPattern.map, MutPattern.bindings, List.find?_cons, Option.map_some,
        Option.getD_some]
    · have hbf : (k' == key) = false := beq_false_of_ne hk
      simp only [List.find?_cons, hbf]
      cases hce : cx.ctorEntry? k' with
      | none => exact ih
      | some p =>
        rcases p with ⟨idx', entry'⟩
        by_cases ha' : entry'.arity == 0
        · simp only [ha', ↓reduceIte, List.cons_append, List.map_cons, selectArm,
            MutPattern.map, MutPattern.bindings]
          have hidx'Lt : idx' < natLimit := lt_trans (ctorEntry?_idx_lt hce) hsmall
          have hneIdx : idx' ≠ idx := fun he => hk (ctorKey_eq_of_entry_idx (he ▸ hce) hEntry).1
          have hneF : (idx' : F) ≠ (idx : F) := fun he => hneIdx (smallCast_nat_inj sc hidx'Lt hidxLt he)
          simp only [hneF, ↓reduceIte]
          exact ih
        · simp only [ha', Bool.false_eq_true, ↓reduceIte]
          exact ih

private theorem selectArm_bodyArms {F : Type} [Field F] [DecidableEq F]
    {cx : Cx} {key : IxCC.Key.CtorKey} {idx : Nat} {entry : IxCC.Lam.CtorInfo}
    {fieldVals : List (MutSourceValue F)}
    (hEntry : cx.ctorEntry? key = some (idx, entry))
    (hArityPos : entry.arity > 0)
    (hlen : fieldVals.length = entry.arity)
    (xs : List (IxCC.Key.CtorKey × MutExpr Nat)) (fallback : MutExpr Nat) :
    selectArm (.construct objBodyEnumName (bodyCtorName idx) fieldVals)
      ((bodyArms cx xs ++ [(MutPattern.wildcard, fallback)]).map
        fun (arm : MutPattern Nat × MutExpr Nat) =>
          (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
      some ([], (((xs.find? (·.1 == key)).map Prod.snd).getD fallback).map (Nat.cast : Nat → F)) := by
  induction xs with
  | nil => simp [bodyArms, selectArm, MutPattern.map, MutPattern.bindings]
  | cons hd tl ih =>
    rcases hd with ⟨k', body⟩
    unfold bodyArms
    by_cases hk : k' = key
    · subst hk
      have hmapW : (List.replicate entry.arity (MutPattern.wildcard : MutPattern Nat)).map
          (MutPattern.map (Nat.cast : Nat → F)) =
          List.replicate entry.arity MutPattern.wildcard := by
        simp [List.map_replicate, MutPattern.map]
      simp only [hEntry, hArityPos, ↓reduceIte, List.cons_append, List.map_cons,
        selectArm, pBodyCtor, MutPattern.map, hmapW, MutPattern.bindings, and_self,
        bindingsList_replicate_wildcard hlen, List.find?_cons, beq_self_eq_true,
        Option.map_some, Option.getD_some]
    · have hbf : (k' == key) = false := beq_false_of_ne hk
      simp only [List.find?_cons, hbf]
      cases hce : cx.ctorEntry? k' with
      | none => exact ih
      | some p =>
        rcases p with ⟨idx', entry'⟩
        by_cases ha' : entry'.arity > 0
        · simp only [ha', ↓reduceIte, List.cons_append, List.map_cons, selectArm,
            pBodyCtor, MutPattern.map, MutPattern.bindings]
          have hneIdx : idx' ≠ idx := fun he => hk (ctorKey_eq_of_entry_idx (he ▸ hce) hEntry).1
          have hneNm : bodyCtorName idx' ≠ bodyCtorName idx :=
            fun he => hneIdx (bodyCtorName_inj he)
          simp only [hneNm, and_false, ↓reduceIte]
          exact ih
        · simp only [ha', ↓reduceIte]
          exact ih

/-! ### Clock Monotonicity Wrappers (`Fir` and `Own.Plain`) -/

private theorem fir_eval_mono_ok {F : IxCC.Fir.Program} {k₁ k₂ : Nat}
    {ρ : IxCC.Fir.Env} {J : List IxCC.Fir.JEntry} {c : IxCC.Fir.Code} {w : IxCC.Fir.Val}
    (hle : k₁ ≤ k₂) (h : IxCC.Fir.eval F k₁ ρ J c = .ok w) :
    IxCC.Fir.eval F k₂ ρ J c = .ok w := by
  have hag := IxCC.Fir.eval_agrees F k₁ k₂ hle ρ J c
  rw [h] at hag
  exact hag (by simp)

private theorem fir_evalCall_mono_ok {F : IxCC.Fir.Program} {k₁ k₂ : Nat}
    {f : IxCC.Fir.FunId} {ws : List IxCC.Fir.Val} {w : IxCC.Fir.Val}
    (hle : k₁ ≤ k₂) (h : IxCC.Fir.evalCall F k₁ f ws = .ok w) :
    IxCC.Fir.evalCall F k₂ f ws = .ok w := by
  have hag := IxCC.Fir.evalCall_agrees F hle f ws
  rw [h] at hag
  exact hag (by simp)

private theorem own_eval_mono_ok {P : IxCC.Own.Plain.Program} {k₁ k₂ : Nat}
    {ρ : IxCC.Own.Env} {J : List JEntry} {H : IxCC.Own.Heap false}
    {c : Code} {slots : IxCC.Src.NatMap RVal} {r : RVal × IxCC.Own.Heap false}
    (hle : k₁ ≤ k₂) (h : IxCC.Own.Plain.eval P k₁ ρ J H c slots = .ok r) :
    IxCC.Own.Plain.eval P k₂ ρ J H c slots = .ok r := by
  have hag := IxCC.Own.Plain.eval_agrees_slots P k₁ k₂ hle ρ J H c slots
  rw [h] at hag
  exact hag (by simp)

private theorem own_evalCall_mono_ok {P : IxCC.Own.Plain.Program} {k₁ k₂ : Nat}
    {f : IxCC.Fir.FunId} {vs : List RVal} {H : IxCC.Own.Heap false}
    {r : RVal × IxCC.Own.Heap false}
    (hle : k₁ ≤ k₂) (h : IxCC.Own.Plain.evalCall P k₁ f vs H = .ok r) :
    IxCC.Own.Plain.evalCall P k₂ f vs H = .ok r := by
  have hag := IxCC.Own.Plain.evalCall_agrees P hle f vs H
  rw [h] at hag
  exact hag (by simp)

/-! ## 2. Address Stability, Environment Relations, and Join-Point Stack Relation -/

/-- Physical address map `φ'` agrees with `φ` on every location reachable from `external` in `H`. -/
def AddrPreserved (H : IxCC.Own.Heap false) (external : Nat → Nat)
    (φ φ' : Nat → Option Nat) : Prop :=
  ∀ l, ReachableFrom H external (.loc l) → φ' l = φ l

private theorem AddrPreserved.refl (H : IxCC.Own.Heap false) (external : Nat → Nat)
    (φ : Nat → Option Nat) : AddrPreserved H external φ φ :=
  fun _ _ => rfl

private theorem AddrPreserved.trans {H₀ H₁ : IxCC.Own.Heap false} {external : Nat → Nat}
    {φ₀ φ₁ φ₂ : Nat → Option Nat}
    (hreach : ReachablePreserved H₀ H₁ external)
    (h₁ : AddrPreserved H₀ external φ₀ φ₁)
    (h₂ : AddrPreserved H₁ external φ₁ φ₂) :
    AddrPreserved H₀ external φ₀ φ₂ :=
  fun l hr => (h₂ l (hr.transport hreach)).trans (h₁ l hr)

private theorem AddrPreserved.mono_ext {H : IxCC.Own.Heap false} {ext₁ ext₂ : Nat → Nat}
    {φ φ' : Nat → Option Nat}
    (hle : ∀ k, ext₁ k ≤ ext₂ k)
    (h : AddrPreserved H ext₂ φ φ') :
    AddrPreserved H ext₁ φ φ' :=
  fun l hr => h l (hr.mono_ext hle)

private theorem AddrPreserved.of_holdRoots {H : IxCC.Own.Heap false} {ext : Nat → Nat}
    {held : List RVal} {φ φ' : Nat → Option Nat}
    (h : AddrPreserved H (holdRoots ext held) φ φ') :
    AddrPreserved H ext φ φ' :=
  h.mono_ext (fun k => by simp [holdRoots])

private theorem AddrPreserved.of_valRel_preserve {H : IxCC.Own.Heap false}
    {φ φ' : Nat → Option Nat} {ext : Nat → Nat}
    (hpres : ∀ l a, φ l = some a → φ' l = some a)
    (honly : ∀ l, l < H.size → φ l = none → φ' l = none)
    (hreachLive : ∀ l, ReachableFrom H ext (.loc l) → l < H.size ∨ φ' l = φ l) :
    AddrPreserved H ext φ φ' := by
  intro l hr
  cases hφl : φ l with
  | some a => exact hpres l a hφl
  | none =>
    rcases hreachLive l hr with hlt | heq
    · exact honly l hlt hφl
    · rw [← hφl]; exact heq

private theorem AddrPreserved.of_submap {H H' : IxCC.Own.Heap false} {st st' : PhysState}
    {φ φ' : Nat → Option Nat} {fl fl' : List Nat} {ext : Nat → Nat}
    (hsim : SimHeap H st φ fl)
    (hsim' : SimHeap H' st' φ' fl')
    (hsub : ∀ k a, φ' k = some a → φ k = some a)
    (hreach : ReachablePreserved H H' ext) :
    AddrPreserved H ext φ φ' := by
  intro l hr
  cases hφl : φ l with
  | none =>
    cases hφ'l : φ' l with
    | none => rfl
    | some a =>
      have := hsub l a hφ'l
      rw [hφl] at this
      cases this
  | some a =>
    obtain ⟨rc, b, hcl⟩ := hsim.only_live_mapped l a hφl
    obtain ⟨rc', hcl'⟩ := hreach.2 l rc .dyn b hr hcl
    obtain ⟨a', _, hφ'l, _, _, _⟩ := hsim'.live_mapped l rc' b hcl'
    have heq := hsub l a' hφ'l
    rw [hφl] at heq
    cases heq
    exact hφ'l

private theorem ValRel.of_addrPreserved {H : IxCC.Own.Heap false} {ext : Nat → Nat}
    {φ φ' : Nat → Option Nat} {v : RVal} {pv : PhysVal}
    (hv : ValRel φ v pv)
    (haddr : AddrPreserved H ext φ φ')
    (hr : ReachableFrom H ext v) :
    ValRel φ' v pv :=
  hv.of_agree fun l he => haddr l (he ▸ hr)

/-- `H'` never shrinks and never resurrects a dead cell at `< H.size`. -/
def HeapNoResurrect (H H' : IxCC.Own.Heap false) : Prop :=
  H.size ≤ H'.size ∧
  ∀ k rc' b', k < H.size → H'.cell? k = some (.live rc' .dyn b') →
    ∃ rc b, H.cell? k = some (.live rc .dyn b)

private theorem HeapNoResurrect.refl (H : IxCC.Own.Heap false) : HeapNoResurrect H H :=
  ⟨Nat.le_refl _, fun _ rc b _ h => ⟨rc, b, h⟩⟩

private theorem HeapNoResurrect.trans {H₀ H₁ H₂ : IxCC.Own.Heap false}
    (h₁ : HeapNoResurrect H₀ H₁) (h₂ : HeapNoResurrect H₁ H₂) :
    HeapNoResurrect H₀ H₂ :=
  ⟨Nat.le_trans h₁.1 h₂.1, fun k rc₂ b₂ hlt hc₂ =>
    let ⟨rc₁, b₁, hc₁⟩ := h₂.2 k rc₂ b₂ (Nat.lt_of_lt_of_le hlt h₁.1) hc₂
    h₁.2 k rc₁ b₁ hlt hc₁⟩

private theorem HeapNoResurrect.of_alloc (H : IxCC.Own.Heap false) (b : IxCC.Own.Body) :
    HeapNoResurrect H (H.alloc .rc b).2 := by
  refine ⟨by simp [IxCC.Own.Heap.alloc, IxCC.Own.Heap.size], fun k rc' b' hlt hc' => ?_⟩
  have hne : k ≠ H.cells.size := Nat.ne_of_lt hlt
  simp only [IxCC.Own.Heap.alloc, IxCC.Own.Heap.cell?, Array.getElem?_push, hne, ↓reduceIte] at hc'
  exact ⟨rc', b', hc'⟩

private theorem HeapNoResurrect.of_inc {H H' : IxCC.Own.Heap false} {v : RVal} {n : Nat}
    (hinc : IxCC.Own.Rc.inc H v n = some H') : HeapNoResurrect H H' := by
  cases v with
  | lit _ | ctor0 _ | erased =>
    simp only [IxCC.Own.Rc.inc, IxCC.Own.Rc.changeCount, Option.some.injEq] at hinc
    subst hinc; exact .refl H
  | loc l =>
    simp only [IxCC.Own.Rc.inc, IxCC.Own.Rc.changeCount] at hinc
    cases hcl : H.cell? l with
    | none => simp [hcl] at hinc
    | some c =>
      rw [hcl] at hinc
      cases c with
      | dead => simp at hinc
      | live rc m b =>
        cases m with
        | static => simp only [Option.some.injEq] at hinc; subst hinc; exact .refl H
        | dyn =>
          by_cases hrc : rc = 0
          · simp [hrc] at hinc
          · have hrcn : rc + n ≠ 0 := by omega
            simp only [beq_iff_eq, hrc, hrcn, ite_false, bind, Option.bind, Option.some.injEq] at hinc
            subst hinc
            have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hcl).1
            refine ⟨by rw [IxCC.Own.Rc.setCell_size], fun k rc' b' _ hck => ?_⟩
            rw [IxCC.Own.Rc.setCell_cell H l _ hl k] at hck
            by_cases hlk : l = k
            · subst hlk; exact ⟨rc, b, hcl⟩
            · simp only [hlk, ↓reduceIte] at hck; exact ⟨rc', b', hck⟩

private theorem HeapNoResurrect.of_incList {H H' : IxCC.Own.Heap false} {vs : List RVal}
    (hinc : incList H vs = some H') : HeapNoResurrect H H' := by
  induction vs generalizing H with
  | nil => simp only [incList, Option.some.injEq] at hinc; subst hinc; exact .refl H
  | cons v vs ih =>
    simp only [incList, bind, Option.bind] at hinc
    cases h1 : IxCC.Own.Rc.inc H v 1 with
    | none => simp [h1] at hinc
    | some H₁ =>
      rw [h1] at hinc
      exact (HeapNoResurrect.of_inc h1).trans (ih hinc)

private theorem HeapNoResurrect.of_setCell_live {H : IxCC.Own.Heap false}
    {l rc rc₁ : Nat} {b b₁ : IxCC.Own.Body}
    (hcl : H.cell? l = some (.live rc .dyn b)) :
    HeapNoResurrect H (setCell H l (.live rc₁ .dyn b₁)) := by
  have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hcl).1
  refine ⟨by rw [IxCC.Own.Rc.setCell_size], fun k rc' b' _ hck => ?_⟩
  rw [IxCC.Own.Rc.setCell_cell H l _ hl k] at hck
  by_cases hlk : l = k
  · subst hlk; exact ⟨rc, b, hcl⟩
  · simp only [hlk, ↓reduceIte] at hck; exact ⟨rc', b', hck⟩

private theorem HeapNoResurrect.of_setCell_dead {H : IxCC.Own.Heap false}
    {l : Nat} (hl : l < H.size) :
    HeapNoResurrect H (setCell H l .dead) := by
  refine ⟨by rw [IxCC.Own.Rc.setCell_size], fun k rc' b' _ hck => ?_⟩
  rw [IxCC.Own.Rc.setCell_cell H l .dead hl k] at hck
  by_cases hlk : l = k
  · simp [hlk] at hck
  · simp only [hlk, ↓reduceIte] at hck; exact ⟨rc', b', hck⟩

private theorem HeapNoResurrect.of_reuseCell {H H' : IxCC.Own.Heap false} {l : Nat}
    {b' : IxCC.Own.Body} {r : RVal}
    (hr : IxCC.Own.Rc.reuseCell H l b' = some (r, H')) : HeapNoResurrect H H' := by
  cases hcl : H.cell? l with
  | none => simp [IxCC.Own.Rc.reuseCell, hcl] at hr
  | some c =>
    cases c with
    | dead => simp [IxCC.Own.Rc.reuseCell, hcl] at hr
    | live rc m b =>
      cases m with
      | static => simp [IxCC.Own.Rc.reuseCell, hcl] at hr
      | dyn =>
        cases rc with
        | zero => simp [IxCC.Own.Rc.reuseCell, hcl] at hr
        | succ rc =>
          cases rc with
          | succ _ => simp [IxCC.Own.Rc.reuseCell, hcl] at hr
          | zero =>
            obtain ⟨_, rfl⟩ := IxCC.Own.Rc.reuseCell_of_some hcl hr
            have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hcl).1
            exact (HeapNoResurrect.of_setCell_dead hl).trans
              (HeapNoResurrect.of_alloc (setCell H l .dead) b')

private theorem HeapNoResurrect.of_releaseOne {H H' : IxCC.Own.Heap false}
    {v : RVal} {ps ps' : List RVal}
    (hstep : releaseOne H v ps = some (H', ps')) : HeapNoResurrect H H' := by
  cases v with
  | lit _ | ctor0 _ | erased =>
    simp only [releaseOne, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, _⟩ := hstep; exact .refl H
  | loc l =>
    cases hcl : H.cell? l with
    | none => simp [releaseOne, hcl] at hstep
    | some c =>
      cases c with
      | dead => simp [releaseOne, hcl] at hstep
      | live rc m b =>
        cases m with
        | static =>
          simp only [releaseOne, hcl, Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, _⟩ := hstep; exact .refl H
        | dyn =>
          have hl : l < H.size := (Array.getElem?_eq_some_iff.mp hcl).1
          cases rc with
          | zero => simp [releaseOne, hcl] at hstep
          | succ rc =>
            cases rc with
            | zero =>
              simp only [releaseOne, hcl, Option.some.injEq, Prod.mk.injEq] at hstep
              obtain ⟨rfl, _⟩ := hstep; exact .of_setCell_dead hl
            | succ rc =>
              simp only [releaseOne, hcl, Option.some.injEq, Prod.mk.injEq] at hstep
              obtain ⟨rfl, _⟩ := hstep; exact .of_setCell_live hcl

private theorem HeapNoResurrect.of_dropAll (H : IxCC.Own.Heap false) (vs : List RVal)
    {H' : IxCC.Own.Heap false} (h : dropAll H vs = some H') : HeapNoResurrect H H' := by
  match hvs : vs with
  | [] => rw [dropAll_nil] at h; cases h; exact .refl H
  | v :: ps =>
    cases hstep : releaseOne H v ps with
    | none => rw [dropAll_cons_none hstep] at h; cases h
    | some p =>
      rcases p with ⟨H₁, ps₁⟩
      rw [dropAll_cons_step hstep] at h
      exact (HeapNoResurrect.of_releaseOne hstep).trans (HeapNoResurrect.of_dropAll H₁ ps₁ h)
termination_by (IxCC.Own.Rc.mass H, vs.length)
decreasing_by
  have hd := Prod.lex_def.mp (IxCC.Own.Rc.releaseOne_decreases hstep)
  apply Prod.lex_def.mpr
  rcases hd with hd | ⟨he, hd⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨he, by omega⟩

private theorem HeapNoResurrect.of_evalResetMask {ρo : IxCC.Own.Env}
    {H H' : IxCC.Own.Heap false} {x : IxCC.Fir.Var} {ctor : IxCC.Fir.CtorInfo}
    {mask : Nat} {uniq : Bool} {sv : RVal}
    (h : evalResetMask ρo H x ctor mask uniq = .ok (sv, H')) : HeapNoResurrect H H' := by
  unfold evalResetMask at h
  split at h
  · cases h
  · cases hx : ρo.get? x with
    | none => simp [hx] at h
    | some vx =>
      simp only [hx] at h
      cases vx with
      | lit _ | ctor0 _ | erased =>
        simp only [] at h
        split at h
        · cases h
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (IxCC.Sem.Result.ok.inj h); exact .refl H
      | loc l =>
        cases hcl : H.cell? l with
        | none => simp [hcl] at h
        | some c =>
          simp only [hcl] at h
          cases c with
          | dead => cases h
          | live rc m b =>
            by_cases h1 : rc = 1 ∧ m = .dyn
            · obtain ⟨rfl, rfl⟩ := h1
              simp only [] at h
              cases hre : IxCC.Own.Rc.reuseCell H l (resetShell ctor) with
              | none => simp [hre] at h
              | some p =>
                rcases p with ⟨r, H₁⟩
                simp only [hre] at h
                cases hdp : dropAll H₁ (b.fields.zipIdx.filterMap fun p =>
                    if !mask.testBit p.2 then some p.1 else none) with
                | none =>
                  simp only [hdp, Option.map_none, IxCC.Sem.Result.ofOption] at h
                  cases h
                | some H₂ =>
                  simp only [hdp, Option.map_some, IxCC.Sem.Result.ofOption,
                    IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h
                  exact (HeapNoResurrect.of_reuseCell hre).trans
                    (HeapNoResurrect.of_dropAll H₁ _ hdp)
            · have hnot : ¬(rc = 1 ∧ m = .dyn) := h1
              let liveFields := b.fields.zipIdx.filterMap fun p =>
                if mask.testBit p.2 then some p.1 else none
              have hshared : ∀ (H₁ : IxCC.Own.Heap false),
                  incList H liveFields = some H₁ →
                  IxCC.Sem.Result.ofOption ((dropAll H₁ [.loc l]).map (.erased, ·)) = .ok (sv, H') →
                  HeapNoResurrect H H' := by
                intro H₁ hi hrest
                cases hdp : dropAll H₁ [.loc l] with
                | none => simp [hdp, IxCC.Sem.Result.ofOption] at hrest
                | some H₂ =>
                  simp only [hdp, Option.map_some, IxCC.Sem.Result.ofOption,
                    IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at hrest
                  obtain ⟨_, rfl⟩ := hrest
                  exact (HeapNoResurrect.of_incList hi).trans (HeapNoResurrect.of_dropAll H₁ _ hdp)
              cases rc with
              | zero =>
                cases uniq
                · simp only [Bool.false_eq_true, ↓reduceIte] at h
                  cases hi : incList H liveFields with
                  | none => simp [liveFields] at hi; simp [hi] at h
                  | some H₁ => simp only [liveFields] at hi; simp only [hi] at h; exact hshared H₁ hi h
                · cases h
              | succ rc' =>
                cases rc' with
                | zero =>
                  cases m with
                  | dyn => exact absurd ⟨rfl, rfl⟩ hnot
                  | static =>
                    cases uniq
                    · simp only [Bool.false_eq_true, ↓reduceIte] at h
                      cases hi : incList H liveFields with
                      | none => simp [liveFields] at hi; simp [hi] at h
                      | some H₁ => simp only [liveFields] at hi; simp only [hi] at h; exact hshared H₁ hi h
                    · cases h
                | succ _ =>
                  cases uniq
                  · simp only [Bool.false_eq_true, ↓reduceIte] at h
                    cases hi : incList H liveFields with
                    | none => simp [liveFields] at hi; simp [hi] at h
                    | some H₁ => simp only [liveFields] at hi; simp only [hi] at h; exact hshared H₁ hi h
                  · cases h

private theorem HeapNoResurrect.of_evalReuseVal {ρo : IxCC.Own.Env}
    {H H' : IxCC.Own.Heap false} {sv v : RVal} {ctor : IxCC.Fir.CtorInfo}
    {args : List IxCC.Fir.Arg} {uniq : Bool}
    (h : evalReuseVal ρo H sv ctor args uniq = .ok (v, H')) : HeapNoResurrect H H' := by
  unfold evalReuseVal at h
  cases hargs : IxCC.Own.evalArgs ρo args with
  | none => simp [hargs] at h
  | some vs =>
    simp only [hargs] at h
    split at h
    · cases sv with
      | loc l =>
        cases hre : IxCC.Own.Rc.reuseCell H l { ctor, fields := vs } with
        | none => simp [hre, IxCC.Sem.Result.ofOption] at h
        | some p =>
          rcases p with ⟨r, H₁⟩
          simp only [hre, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          exact HeapNoResurrect.of_reuseCell hre
      | erased =>
        cases uniq
        · simp only [Bool.false_eq_true, ↓reduceIte, IxCC.Sem.Result.ok.injEq] at h
          have hH := congrArg Prod.snd h
          subst hH
          exact HeapNoResurrect.of_alloc H { ctor, fields := vs }
        · simp only [↓reduceIte] at h
          cases h
      | lit _ | ctor0 _ => cases h
    · cases h

private theorem HeapNoResurrect.of_evalEnsureUnique {ρo : IxCC.Own.Env}
    {H H' : IxCC.Own.Heap false} {src : IxCC.Fir.Var} {v : RVal}
    (h : evalEnsureUnique ρo H src = .ok (v, H')) : HeapNoResurrect H H' := by
  unfold evalEnsureUnique at h
  cases hs : ρo.get? src with
  | none => simp [hs] at h
  | some vx =>
    simp only [hs] at h
    cases vx with
    | lit _ | ctor0 _ | erased =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (IxCC.Sem.Result.ok.inj h); exact .refl H
    | loc l =>
      cases hcl : H.cell? l with
      | none => simp [hcl] at h
      | some c =>
        simp only [hcl] at h
        cases c with
        | dead => cases h
        | live rc m b =>
          have hclone : evalClone H l b = .ok (v, H') → HeapNoResurrect H H' := by
            intro hc
            simp only [evalClone] at hc
            cases hi : incList H b.fields with
            | none => simp [hi] at hc
            | some H₁ =>
              simp only [hi] at hc
              cases hdp : dropAll (H₁.alloc .rc b).2 [.loc l] with
              | none => simp [hdp, IxCC.Sem.Result.ofOption] at hc
              | some H₂ =>
                simp only [hdp, Option.map_some, IxCC.Sem.Result.ofOption,
                  IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at hc
                obtain ⟨_, rfl⟩ := hc
                exact ((HeapNoResurrect.of_incList hi).trans
                  (HeapNoResurrect.of_alloc H₁ b)).trans
                  (HeapNoResurrect.of_dropAll _ _ hdp)
          cases rc with
          | zero => exact hclone h
          | succ rc' =>
            cases rc' with
            | zero =>
              cases m with
              | dyn => obtain ⟨_, rfl⟩ := Prod.mk.inj (IxCC.Sem.Result.ok.inj h); exact .refl H
              | static => exact hclone h
            | succ _ => exact hclone h

/-- `φ'` never relocates any logical cell `< H.size` to a different physical address. -/
def AddrSubmap (H : IxCC.Own.Heap false) (φ φ' : Nat → Option Nat) : Prop :=
  ∀ k a, k < H.size → φ' k = some a → φ k = some a

private theorem AddrSubmap.refl (H : IxCC.Own.Heap false) (φ : Nat → Option Nat) :
    AddrSubmap H φ φ :=
  fun _ _ _ h => h

private theorem AddrSubmap.trans {H₀ H₁ : IxCC.Own.Heap false} {φ₀ φ₁ φ₂ : Nat → Option Nat}
    (hle : H₀.size ≤ H₁.size) (h₁ : AddrSubmap H₀ φ₀ φ₁) (h₂ : AddrSubmap H₁ φ₁ φ₂) :
    AddrSubmap H₀ φ₀ φ₂ :=
  fun k a hlt h2 => h₁ k a hlt (h₂ k a (Nat.lt_of_lt_of_le hlt hle) h2)

private theorem AddrSubmap.of_valRel_preserve {H H' : IxCC.Own.Heap false}
    {st st' : PhysState} {φ φ' : Nat → Option Nat} {fl fl' : List Nat}
    (hsim : SimHeap H st φ fl) (hsim' : SimHeap H' st' φ' fl')
    (hnr : HeapNoResurrect H H')
    (hpres : ∀ u pu, ValRel φ u pu → ValRel φ' u pu) :
    AddrSubmap H φ φ' := by
  intro k a hlt hφ'k
  obtain ⟨rc', b', hc'⟩ := hsim'.only_live_mapped k a hφ'k
  obtain ⟨rc, b, hc⟩ := hnr.2 k rc' b' hlt hc'
  obtain ⟨a₀, _, hφk, _, _, _⟩ := hsim.live_mapped k rc b hc
  have hφ'k₀ : φ' k = some a₀ := hpres (.loc k) (.ptr a₀) hφk
  rw [hφ'k, Option.some.injEq] at hφ'k₀
  rw [hφ'k₀, hφk]

private theorem AddrSubmap.of_valRel_ne_dead {H H' : IxCC.Own.Heap false}
    {st st' : PhysState} {φ φ' : Nat → Option Nat} {fl fl' : List Nat} {l₀ : Nat}
    (hsim : SimHeap H st φ fl) (hsim' : SimHeap H' st' φ' fl')
    (hnr : HeapNoResurrect H H')
    (hdead : H'.cell? l₀ = some .dead)
    (hpres : ∀ u pu, ValRel φ u pu → u ≠ .loc l₀ → ValRel φ' u pu) :
    AddrSubmap H φ φ' := by
  intro k a hlt hφ'k
  obtain ⟨rc', b', hc'⟩ := hsim'.only_live_mapped k a hφ'k
  have hne : k ≠ l₀ := fun he => by subst he; rw [hdead] at hc'; cases hc'
  obtain ⟨rc, b, hc⟩ := hnr.2 k rc' b' hlt hc'
  obtain ⟨a₀, _, hφk, _, _, _⟩ := hsim.live_mapped k rc b hc
  have hφ'k₀ : φ' k = some a₀ := hpres (.loc k) (.ptr a₀) hφk (fun h => hne (by cases h; rfl))
  rw [hφ'k, Option.some.injEq] at hφ'k₀
  rw [hφ'k₀, hφk]

/-- `Γ`- and `live`-independent variable correspondence between `Own.Plain` (`H`, `ρo`) and
lowered Mutable Aiur locals (`vm`, `locals`, `nextL`). -/
structure EnvRel {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo)
    (H : IxCC.Own.Heap false) (nextL : Nat) (ρo : IxCC.Own.Env)
    (vm : VarMap) (φ : Nat → Option Nat) (locals : MutEnvironment F Nat) : Prop where
  vmBound : ∀ p ∈ vm, ∃ n < nextL, p.2 = localName n
  vmTyped : ∀ p ∈ vm, ∃ mv, locals.find? (·.1 == p.2) = some (p.2, mv) ∧ mv.type = valTy
  locBound : ∀ x nm l, vm.lookup x = some nm → ρo.get? x = some (.loc l) → l < H.size
  varRel : ∀ x nm v, vm.lookup x = some nm → ρo.get? x = some v →
    (∀ l, v = .loc l → ∃ rc b, H.cell? l = some (.live rc .dyn b)) →
    ∃ pv mv, locals.find? (·.1 == nm) = some (nm, mv) ∧
      ValRel φ v pv ∧ EncVal ctors pv mv

/-- Correspondence between active `Own.Plain` reset slots (`Γ.rset`, `slots`) and lowered
Mutable Aiur `OptCell` slot locals (`slotName s`). -/
def SlotEnvRel {F : Type} (Γ : Ctx) (slots : IxCC.Src.NatMap RVal)
    (φ : Nat → Option Nat) (locals : MutEnvironment F Nat) : Prop :=
  ∀ s cls u, Γ.rset.get? s = some (cls, u) →
    ∃ sv opt, slots.get? s = some sv ∧
      SlotRel φ sv opt ∧
      locals.find? (·.1 == slotName s) = some (slotName s, encOptCell opt)

/-- Inductive correspondence between lowered join-point descriptors (`jenv`) and the runtime
`Fir`/`Own.Plain` join-point stacks (`Jf`, `Jo`). -/
inductive JEnvRel {F : Type} [NatCast F] (Fprog : IxCC.Fir.Program) (prog : MutProgram F)
    (fid : IxCC.Fir.FunId) :
    IxCC.Own.Heap false → (Nat → Option Nat) → Nat → MutEnvironment F Nat →
    List JEntryL → List IxCC.Fir.JEntry → List JEntry → Prop where
  | nil {H : IxCC.Own.Heap false} {φ : Nat → Option Nat} {nextL : Nat}
      {locals : MutEnvironment F Nat} :
      JEnvRel Fprog prog fid H φ nextL locals [] [] []
  | cons {H : IxCC.Own.Heap false} {φ : Nat → Option Nat} {nextL : Nat}
      {locals : MutEnvironment F Nat}
      {ji : JEntryL}
      {ef : IxCC.Fir.JEntry} {jf : List IxCC.Fir.JEntry}
      {eo : JEntry} {jo : List JEntry}
      {vm_d : VarMap} {jenv_d : List JEntryL} {nextL_d : Nat}
      {paramNames : List String} {bodyExpr : MutExpr Nat} {st1 st2 : LowerState}
      (hid : ji.id = eo.id)
      (hefId : ef.id = eo.id)
      (hparamLen : ji.paramCount = eo.params.length)
      (hcapEq : ji.capNames = liveNames vm_d jenv_d)
      (hfn : prog.findFunction? ji.fnName = some (({
        name := ji.fnName
        params := (flParamName, mutOptCellTy) :: (ji.capNames ++ paramNames).map (·, valTy)
        result := valTy
        body := bodyExpr
        isMutable := true
        noMemoize := false } : MutFunction Nat).map Nat.cast))
      (hparamNames : paramNames = (List.range eo.params.length).map (fun k => localName (nextL_d + k)))
      (hnext1 : st1.nextLocal = nextL_d + eo.params.length)
      (hbodyCode : codeE ⟨Fprog⟩ fid (bindVm vm_d eo.params paramNames)
        (if eo.isRec then ji :: jenv_d else jenv_d) [] eo.body st1 = .ok (bodyExpr, st2))
      (hlifted : ∀ func ∈ st2.lifted, prog.findFunction? func.name = some (func.map Nat.cast))
      (hnextLe : nextL_d ≤ nextL)
      (hvm_d_bound : ∀ p ∈ vm_d, ∃ n < nextL_d, p.2 = localName n)
      (hjenv_d_bound : ∀ j' ∈ jenv_d, ∀ nm ∈ j'.capNames, ∃ n < nextL_d, nm = localName n)
      (henv_d : EnvRel Fprog.ctors H nextL_d eo.env vm_d φ locals)
      (hcap_typed : ∀ nm ∈ ji.capNames, ∃ mv, locals.find? (·.1 == nm) = some (nm, mv) ∧ mv.type = valTy)
      (htail : JEnvRel Fprog prog fid H φ nextL_d locals jenv_d jf jo) :
      JEnvRel Fprog prog fid H φ nextL locals (ji :: jenv_d) (ef :: jf) (eo :: jo)

private theorem JEnvRel.bound {F : Type} [NatCast F] {Fprog : IxCC.Fir.Program}
    {prog : MutProgram F} {fid : IxCC.Fir.FunId} {H : IxCC.Own.Heap false}
    {φ : Nat → Option Nat} {nextL : Nat} {locals : MutEnvironment F Nat}
    {jenv : List JEntryL} {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    (h : JEnvRel Fprog prog fid H φ nextL locals jenv Jf Jo) :
    ∀ ji ∈ jenv, ∀ nm ∈ ji.capNames, ∃ n < nextL, nm = localName n := by
  induction h with
  | nil => intro _ hm; cases hm
  | @cons nextL _ ji _ _ _ _ vm_d jenv_d nextL_d _ _ _ _
      _ _ _ hcapEq _ _ _ _ _ hnextLe hvm_d_bound hjenv_d_bound _ _ _ ih =>
    intro j' hj' nm hnm
    rcases List.mem_cons.mp hj' with rfl | hjrest
    · rw [hcapEq, mem_liveNames_iff] at hnm
      rcases hnm with hvm | hje
      · rw [List.mem_map] at hvm
        obtain ⟨p, hp, rfl⟩ := hvm
        obtain ⟨n, hn, hEq⟩ := hvm_d_bound p hp
        exact ⟨n, by omega, hEq⟩
      · rw [List.mem_flatMap] at hje
        obtain ⟨j0, hj0, hnm0⟩ := hje
        obtain ⟨n, hn, hEq⟩ := hjenv_d_bound j0 hj0 nm hnm0
        exact ⟨n, by omega, hEq⟩
    · obtain ⟨n, hn, hEq⟩ := ih j' hjrest nm hnm
      exact ⟨n, by omega, hEq⟩

private theorem JEnvRel.cap_typed {F : Type} [NatCast F] {Fprog : IxCC.Fir.Program}
    {prog : MutProgram F} {fid : IxCC.Fir.FunId} {H : IxCC.Own.Heap false}
    {φ : Nat → Option Nat} {nextL : Nat} {locals : MutEnvironment F Nat}
    {jenv : List JEntryL} {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    (h : JEnvRel Fprog prog fid H φ nextL locals jenv Jf Jo) :
    ∀ ji ∈ jenv, ∀ nm ∈ ji.capNames,
      ∃ mv, locals.find? (·.1 == nm) = some (nm, mv) ∧ mv.type = valTy := by
  induction h with
  | nil => intro _ hm; cases hm
  | cons _ _ _ _ _ _ _ _ _ _ _ _ _ hcap_typed _ ih =>
    intro j' hj' nm hnm
    rcases List.mem_cons.mp hj' with rfl | hjrest
    · exact hcap_typed nm hnm
    · exact ih j' hjrest nm hnm

private theorem JEnvRel.bump_nextL {F : Type} [NatCast F] {Fprog : IxCC.Fir.Program}
    {prog : MutProgram F} {fid : IxCC.Fir.FunId} {H : IxCC.Own.Heap false}
    {φ : Nat → Option Nat} {nextL nextL' : Nat} {locals : MutEnvironment F Nat}
    {jenv : List JEntryL} {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    (h : JEnvRel Fprog prog fid H φ nextL locals jenv Jf Jo) (hle : nextL ≤ nextL') :
    JEnvRel Fprog prog fid H φ nextL' locals jenv Jf Jo := by
  cases h with
  | nil => exact .nil
  | cons hid hefId hpl hcapEq hfn hpn hn1 hbc hlft hnextLe hvm_d_bound hjenv_d_bound
      henv_d hcap_typed htail =>
    exact .cons hid hefId hpl hcapEq hfn hpn hn1 hbc hlft (Nat.le_trans hnextLe hle)
      hvm_d_bound hjenv_d_bound henv_d hcap_typed htail

private theorem JEnvRel.lookup {F : Type} [NatCast F] {Fprog : IxCC.Fir.Program}
    {prog : MutProgram F} {fid : IxCC.Fir.FunId} {H : IxCC.Own.Heap false}
    {φ : Nat → Option Nat} {nextL : Nat} {locals : MutEnvironment F Nat}
    {jenv : List JEntryL} {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    (hjenv : JEnvRel Fprog prog fid H φ nextL locals jenv Jf Jo)
    {j : IxCC.Fir.JoinId} {ef : IxCC.Fir.JEntry} {restf : List IxCC.Fir.JEntry}
    (hlf : IxCC.Fir.lookupJ j Jf = some (ef, restf)) :
    ∃ (ji : JEntryL) (eo : JEntry) (resto : List JEntry)
      (vm_d : VarMap) (jenv_d : List JEntryL) (nextL_d : Nat)
      (paramNames : List String) (bodyExpr : MutExpr Nat) (st1 st2 : LowerState),
      jenv.find? (·.id == j) = some ji ∧
      lookupJ j Jo = some (eo, resto) ∧
      ji.id = eo.id ∧
      ef.id = eo.id ∧
      ji.paramCount = eo.params.length ∧
      ji.capNames = liveNames vm_d jenv_d ∧
      prog.findFunction? ji.fnName = some (({
        name := ji.fnName
        params := (flParamName, mutOptCellTy) :: (ji.capNames ++ paramNames).map (·, valTy)
        result := valTy
        body := bodyExpr
        isMutable := true
        noMemoize := false } : MutFunction Nat).map Nat.cast) ∧
      paramNames = (List.range eo.params.length).map (fun k => localName (nextL_d + k)) ∧
      st1.nextLocal = nextL_d + eo.params.length ∧
      codeE ⟨Fprog⟩ fid (bindVm vm_d eo.params paramNames)
        (if eo.isRec then ji :: jenv_d else jenv_d) [] eo.body st1 = .ok (bodyExpr, st2) ∧
      (∀ func ∈ st2.lifted, prog.findFunction? func.name = some (func.map Nat.cast)) ∧
      nextL_d ≤ nextL ∧
      (∀ p ∈ vm_d, ∃ n < nextL_d, p.2 = localName n) ∧
      (∀ j' ∈ jenv_d, ∀ nm ∈ j'.capNames, ∃ n < nextL_d, nm = localName n) ∧
      EnvRel Fprog.ctors H nextL_d eo.env vm_d φ locals ∧
      (∀ nm ∈ ji.capNames, ∃ mv, locals.find? (·.1 == nm) = some (nm, mv) ∧ mv.type = valTy) ∧
      JEnvRel Fprog prog fid H φ nextL_d locals jenv_d restf resto := by
  induction hjenv with
  | nil => simp [IxCC.Fir.lookupJ] at hlf
  | @cons nextL _ ji ef0 jf eo0 jo vm_d jenv_d nextL_d paramNames bodyExpr st1 st2
      hid hefId hpl hcapEq hfn hpn hn1 hbc hlft hnextLe hvm_d_bound hjenv_d_bound
      henv_d hcap_typed htail ih =>
    by_cases he : ef0.id = j
    · have hji : ji.id = j := by rw [hid, ← hefId, he]
      simp only [IxCC.Fir.lookupJ, he, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlf
      obtain ⟨rfl, rfl⟩ := hlf
      have heo0 : eo0.id = j := by rw [← hefId, he]
      exact ⟨ji, eo0, jo, vm_d, jenv_d, nextL_d, paramNames, bodyExpr, st1, st2,
        by simp [hji], by simp [lookupJ, heo0], hid, hefId, hpl, hcapEq, hfn, hpn, hn1, hbc, hlft,
        hnextLe, hvm_d_bound, hjenv_d_bound, henv_d, hcap_typed, htail⟩
    · have heo0 : eo0.id ≠ j := by rw [← hefId]; exact he
      have hji : (ji.id == j) = false := beq_false_of_ne (by rw [hid]; exact heo0)
      simp only [IxCC.Fir.lookupJ, he, ↓reduceIte] at hlf
      obtain ⟨ji', eo', resto', vm_d', jenv_d', nextL_d', pns', be', st1', st2',
        hfind', hlo', hid', hefId', hpl', hcapEq', hfn', hpn', hn1', hbc', hlft', hnextLe',
        hvmB', hjeB', henv', hcapT', htail'⟩ := ih hlf
      exact ⟨ji', eo', resto', vm_d', jenv_d', nextL_d', pns', be', st1', st2',
        by simp [hji, hfind'], by simp [lookupJ, heo0, hlo'], hid', hefId', hpl', hcapEq',
        hfn', hpn', hn1', hbc', hlft', Nat.le_trans hnextLe' hnextLe, hvmB', hjeB',
        henv', hcapT', htail'⟩

/-! ### `EnvRel` and `SlotEnvRel` Maintenance Helpers -/

private theorem reachableFrom_dynCount_pos {H : IxCC.Own.Heap false} {ext : Nat → Nat}
    {roots : List RVal} (hbal : Balance H ext roots) {l : Nat}
    (hr : ReachableFrom H ext (.loc l)) :
    0 < dynCount H l := by
  have hbl := hbal l
  cases hr with
  | imm h => exact absurd rfl (h l)
  | root hext => omega
  | @field p rc m b _ _ hcp hm =>
    have h1 := IxCC.Own.Rc.refsIn_fields_le hcp l
    have h2 := IxCC.Own.Rc.refsIn_pos hm
    omega

private theorem Forall₂_getElem? {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {i : Nat} (hi : i < xs.length) :
    R (xs[i]) (ys[i]'(h.length_eq ▸ hi)) := by
  induction h generalizing i with
  | nil => simp at hi
  | cons hab _ ih =>
    cases i with
    | zero => exact hab
    | succ i => exact ih (by simpa using hi)

private theorem lookup_zip_append_getElem {F : Type}
    {rest : MutEnvironment F Nat} :
    ∀ {ks : List String} {vs : List (MutSourceValue F)},
      ks.Nodup → (hlen : vs.length = ks.length) → ∀ (j : Nat) (hj : j < ks.length),
      (ks.zip vs ++ rest).find? (·.1 == ks[j]) = some (ks[j], vs[j]'(hlen.symm ▸ hj))
  | [], [], _, _, _, hj => by simp at hj
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | k :: ks, v :: vs, hnd, hlen, 0, _ => by simp
  | k :: ks, v :: vs, hnd, hlen, j + 1, hj => by
    rw [List.nodup_cons] at hnd
    have hne : k ≠ ks[j]'(by simpa using hj) := fun he => hnd.1 (he ▸ List.getElem_mem _)
    simp only [List.zip_cons_cons, List.cons_append, List.find?_cons, List.getElem_cons_succ,
      beq_false_of_ne hne]
    exact lookup_zip_append_getElem hnd.2 (by simpa using hlen) j (by simpa using hj)

private theorem OwnedState.avail_dynCount_pos
    {functions : Signatures} {H : IxCC.Own.Heap false} {external : Nat → Nat}
    {live : List IxCC.Fir.Var} {Γ : Ctx} {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env}
    {owned : List RVal} {lex : Joins} {Δ : JCtx}
    {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List IxCC.Lam.CtorInfo} {K : IxCC.Lam.Known} {priv : Nat → Prop}
    {slots : IxCC.Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {strictCtor0 : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (host : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {x : IxCC.Fir.Var} {l : Nat}
    (hax : Γ.avail x = true) (hvx : ρo.get? x = some (.loc l)) :
    ∃ rc b, H.cell? l = some (.live rc .dyn b) := by
  have hpos : 0 < dynCount H l := by
    simp only [Ctx.avail_eq, Bool.or_eq_true, decide_eq_true_eq] at hax
    rcases hax with ((hi | htk) | hbrw) | hpbrw
    · obtain ⟨u, hu, himm⟩ := host.immOk x hi
      have heq : u = .loc l := Option.some.inj (hu.symm.trans hvx)
      exact absurd heq (himm l)
    · obtain ⟨toks, htok, hroots⟩ := host.roots
      have hm : RVal.loc l ∈ owned := hroots.member (htok.mem htk) hvx
      have hp := refsIn_pos hm
      have hbal := host.counts l
      rw [refsIn_append] at hbal; omega
    · obtain ⟨u, hu, hb⟩ := host.borrowed x hbrw
      have heq : u = .loc l := Option.some.inj (hu.symm.trans hvx)
      subst heq
      have hbal := host.counts l
      change 0 < edgeCount H l at hb; omega
    · obtain ⟨u, hu, hr⟩ := host.pbrwOk x hpbrw
      have heq : u = .loc l := Option.some.inj (hu.symm.trans hvx)
      subst heq
      exact reachableFrom_dynCount_pos host.counts hr
  cases hcl : H.cell? l with
  | none => simp [dynCount, hcl] at hpos
  | some c =>
    cases c with
    | dead => simp [dynCount, hcl] at hpos
    | live rc m b =>
      cases m with
      | static => simp [dynCount, hcl] at hpos
      | dyn => exact ⟨rc, b, rfl⟩

private theorem EnvRel.availRel_of_ownedState {F : Type} [NatCast F]
    {functions : Signatures} {H : IxCC.Own.Heap false} {external : Nat → Nat}
    {nextL : Nat} {live : List IxCC.Fir.Var} {Γ : Ctx}
    {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env} {owned : List RVal} {lex : Joins} {Δ : JCtx}
    {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List IxCC.Lam.CtorInfo} {K : IxCC.Lam.Known} {priv : Nat → Prop}
    {slots : IxCC.Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {strictCtor0 : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    {vm : VarMap} {φ : Nat → Option Nat} {locals : MutEnvironment F Nat}
    (host : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    (henv : EnvRel ctors H nextL ρo vm φ locals) :
    ∀ x nm v, vm.lookup x = some nm → Γ.avail x = true → ρo.get? x = some v →
      ∃ pv mv, locals.find? (·.1 == nm) = some (nm, mv) ∧
        ValRel φ v pv ∧ EncVal ctors pv mv := by
  intro x nm v hvm hax hvx
  refine henv.varRel x nm v hvm hvx ?_
  intro l heq
  subst heq
  exact OwnedState.avail_dynCount_pos host hax hvx

private theorem ownedState_rset_live
    {functions : Signatures} {H : IxCC.Own.Heap false} {external : Nat → Nat}
    {live : List IxCC.Fir.Var} {Γ : Ctx}
    {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env} {owned : List RVal} {lex : Joins} {Δ : JCtx}
    {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List IxCC.Lam.CtorInfo} {K : IxCC.Lam.Known} {priv : Nat → Prop}
    {slots : IxCC.Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {strictCtor0 : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    (host : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {s cls : Nat} {u : Bool} {sv : RVal} {l : Nat}
    (hrs : Γ.rset.get? s = some (cls, u)) (hsv : slots.get? s = some sv) (hl : sv = .loc l) :
    ∃ rc b, H.cell? l = some (.live rc .dyn b) := by
  obtain ⟨sv', hsv', hcase⟩ := host.rsetOk s cls u hrs
  have heq : sv' = .loc l := Option.some.inj (hsv'.symm.trans (hl ▸ hsv))
  subst heq
  rcases hcase with ⟨hc, _⟩ | ⟨_, b, he, hcl, _⟩
  · cases hc
  · cases he; exact ⟨1, b, hcl⟩

private theorem rcDecList_mono : ∀ {f₁ f₂ : Nat} {st st' : PhysState} {vs : List PhysVal},
    f₁ ≤ f₂ → st.rcDecList f₁ vs = some st' → st.rcDecList f₂ vs = some st'
  | _, _, _, _, [], _, h => by simpa [PhysState.rcDecList] using h
  | 0, _, _, _, _ :: _, _, h => by simp [PhysState.rcDecList] at h
  | _ + 1, 0, _, _, _ :: _, hle, _ => by omega
  | f₁ + 1, f₂ + 1, st, st', v :: vs, hle, h => by
    have hle' : f₁ ≤ f₂ := Nat.le_of_succ_le_succ hle
    simp only [PhysState.rcDecList] at h ⊢
    cases v with
    | imm _ => exact rcDecList_mono hle' h
    | ptr a =>
      cases hc : st.cells[a]? with
      | none => simp [hc] at h
      | some c =>
        simp only [hc] at h ⊢
        cases c with
        | free _ => cases h
        | live rc b =>
          by_cases h0 : (rc == 0) = true
          · simp [h0] at h
          · simp only [h0] at h ⊢
            by_cases h1 : (rc == 1) = true
            · simp only [h1, ↓reduceIte, bind, Option.bind] at h ⊢
              cases hr1 : st.rcDecList f₁ b.fields with
              | none => simp [hr1] at h
              | some st₁ =>
                simp only [hr1] at h
                rw [rcDecList_mono hle' hr1]
                exact rcDecList_mono hle' h
            · simp only [h1] at h ⊢
              exact rcDecList_mono hle' h

private theorem rcDecList_det {f₁ f₂ : Nat} {st st₁ st₂ : PhysState} {vs : List PhysVal}
    (h1 : st.rcDecList f₁ vs = some st₁) (h2 : st.rcDecList f₂ vs = some st₂) :
    st₁ = st₂ := by
  have h1' := rcDecList_mono (Nat.le_max_left f₁ f₂) h1
  have h2' := rcDecList_mono (Nat.le_max_right f₁ f₂) h2
  exact Option.some.inj (h1'.symm.trans h2')

private theorem EnvRel.bump_nextL {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {H : IxCC.Own.Heap false} {nextL nextL' : Nat} {ρo : IxCC.Own.Env}
    {vm : VarMap} {φ : Nat → Option Nat} {locals : MutEnvironment F Nat}
    (h : EnvRel ctors H nextL ρo vm φ locals) (hle : nextL ≤ nextL') :
    EnvRel ctors H nextL' ρo vm φ locals where
  vmBound := fun p hp =>
    let ⟨n, hn, hEq⟩ := h.vmBound p hp
    ⟨n, Nat.lt_of_lt_of_le hn hle, hEq⟩
  vmTyped := h.vmTyped
  locBound := h.locBound
  varRel := h.varRel

private theorem EnvRel.congr_locals {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {H : IxCC.Own.Heap false} {nextL : Nat} {ρo : IxCC.Own.Env}
    {vm : VarMap} {φ : Nat → Option Nat} {locals locals' : MutEnvironment F Nat}
    (h : EnvRel ctors H nextL ρo vm φ locals)
    (hagree : ∀ n < nextL, locals'.find? (·.1 == localName n) = locals.find? (·.1 == localName n)) :
    EnvRel ctors H nextL ρo vm φ locals' where
  vmBound := h.vmBound
  vmTyped := fun p hp => by
    obtain ⟨n, hn, hEq⟩ := h.vmBound p hp
    obtain ⟨mv, hlu, hty⟩ := h.vmTyped p hp
    exact ⟨mv, by rw [hEq, hagree n hn, ← hEq]; exact hlu, hty⟩
  locBound := h.locBound
  varRel := fun x nm v hvm hv hcl => by
    obtain ⟨pv, mv, hlu, hvr, henc⟩ := h.varRel x nm v hvm hv hcl
    obtain ⟨n, hn, hEq⟩ := h.vmBound (x, nm) (lookup_mem hvm)
    dsimp only at hEq
    exact ⟨pv, mv, by rw [hEq, hagree n hn, ← hEq]; exact hlu, hvr, henc⟩

private theorem EnvRel.congr_locals_of_mem {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {H : IxCC.Own.Heap false} {nextL : Nat} {ρo : IxCC.Own.Env}
    {vm : VarMap} {φ : Nat → Option Nat} {locals locals' : MutEnvironment F Nat}
    (h : EnvRel ctors H nextL ρo vm φ locals)
    (hagree : ∀ p ∈ vm, locals'.find? (·.1 == p.2) = locals.find? (·.1 == p.2)) :
    EnvRel ctors H nextL ρo vm φ locals' where
  vmBound := h.vmBound
  vmTyped := fun p hp => by
    obtain ⟨mv, hlu, hty⟩ := h.vmTyped p hp
    exact ⟨mv, by rw [hagree p hp]; exact hlu, hty⟩
  locBound := h.locBound
  varRel := fun x nm v hvm hv hcl => by
    obtain ⟨pv, mv, hlu, hvr, henc⟩ := h.varRel x nm v hvm hv hcl
    exact ⟨pv, mv, by rw [hagree (x, nm) (lookup_mem hvm)]; exact hlu, hvr, henc⟩

private theorem EnvRel.extend_locals_fresh {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {H : IxCC.Own.Heap false} {nextL : Nat} {ρo : IxCC.Own.Env}
    {vm : VarMap} {φ : Nat → Option Nat} {locals : MutEnvironment F Nat}
    (h : EnvRel ctors H nextL ρo vm φ locals)
    {nmNew : String} {mvNew : MutSourceValue F}
    (hf : ∀ n < nextL, nmNew ≠ localName n) :
    EnvRel ctors H nextL ρo vm φ ((nmNew, mvNew) :: locals) :=
  h.congr_locals fun n hn => by simp [beq_false_of_ne (hf n hn)]

private theorem EnvRel.transport {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {H H' : IxCC.Own.Heap false} {st' : PhysState} {fl' : List Nat}
    {nextL : Nat} {ρo : IxCC.Own.Env}
    {vm : VarMap} {φ φ' : Nat → Option Nat} {locals : MutEnvironment F Nat}
    (h : EnvRel ctors H nextL ρo vm φ locals)
    (hsim' : SimHeap H' st' φ' fl')
    (hnr : HeapNoResurrect H H')
    (hsub : AddrSubmap H φ φ') :
    EnvRel ctors H' nextL ρo vm φ' locals where
  vmBound := h.vmBound
  vmTyped := h.vmTyped
  locBound := fun x nm l hvm hv => Nat.lt_of_lt_of_le (h.locBound x nm l hvm hv) hnr.1
  varRel := fun x nm v hvm hv hcl' => by
    cases v with
    | lit _ | ctor0 _ | erased =>
      obtain ⟨pv, mv, hlu, hvr, henc⟩ := h.varRel x nm _ hvm hv (fun _ hc => by cases hc)
      have hpv : pv = .imm _ := hvr.imm_eq rfl
      subst hpv
      exact ⟨.imm _, mv, hlu, rfl, henc⟩
    | loc l =>
      have hlt : l < H.size := h.locBound x nm l hvm hv
      obtain ⟨rc', b', hcl'l⟩ := hcl' l rfl
      obtain ⟨rc, b, hcll⟩ := hnr.2 l rc' b' hlt hcl'l
      obtain ⟨pv, mv, hlu, hvr, henc⟩ :=
        h.varRel x nm (.loc l) hvm hv (fun _ he => by cases he; exact ⟨rc, b, hcll⟩)
      obtain ⟨a, rfl, hφl⟩ := ValRel.loc_iff.mp hvr
      obtain ⟨a', _, hφ'l, _, _, _⟩ := hsim'.live_mapped l rc' b' hcl'l
      have heq := hsub l a' hlt hφ'l
      rw [hφl] at heq; cases heq
      exact ⟨.ptr a, mv, hlu, hφ'l, henc⟩

private theorem EnvRel.bind_fresh {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {H : IxCC.Own.Heap false} {nextL : Nat} {ρo : IxCC.Own.Env}
    {vm : VarMap} {φ : Nat → Option Nat} {locals : MutEnvironment F Nat}
    (h : EnvRel ctors H nextL ρo vm φ locals)
    {x : IxCC.Fir.Var} {v : RVal} {pv : PhysVal} {mv : MutSourceValue F}
    (hvBound : ∀ l, v = .loc l → l < H.size)
    (hvrel : ValRel φ v pv) (henc : EncVal ctors pv mv) :
    EnvRel ctors H (nextL + 1) (ρo.insert x v)
      ((x, localName nextL) :: vm) φ ((localName nextL, mv) :: locals) := by
  have hneOld : ∀ p ∈ vm, localName nextL ≠ p.2 := fun p hp => by
    obtain ⟨n, hn, hEq⟩ := h.vmBound p hp
    rw [hEq]; exact (localName_ne_of_lt hn).symm
  refine
    { vmBound := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨nextL, Nat.lt_succ_self _, rfl⟩
        · obtain ⟨n, hn, hEq⟩ := h.vmBound p hp'
          exact ⟨n, by omega, hEq⟩
      vmTyped := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨mv, by simp, encVal_type henc⟩
        · obtain ⟨mv', hlu, hty⟩ := h.vmTyped p hp'
          exact ⟨mv', by simp [beq_false_of_ne (hneOld p hp'), hlu], hty⟩
      locBound := fun y nm l hvm hu => by
        by_cases hyx : y = x
        · subst hyx
          rw [IxCC.Src.NatMap.get?_insert_self, Option.some.injEq] at hu
          exact hvBound l hu
        · rw [IxCC.Src.NatMap.get?_insert_ne _ _ hyx] at hu
          simp only [List.lookup, beq_false_of_ne hyx] at hvm
          exact h.locBound y nm l hvm hu
      varRel := fun y nm u hvm hu hcl => by
        by_cases hyx : y = x
        · subst hyx
          simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hvm
          subst hvm
          rw [IxCC.Src.NatMap.get?_insert_self, Option.some.injEq] at hu
          subst hu
          exact ⟨pv, mv, by simp, hvrel, henc⟩
        · rw [IxCC.Src.NatMap.get?_insert_ne _ _ hyx] at hu
          simp only [List.lookup, beq_false_of_ne hyx] at hvm
          obtain ⟨pu, mvu, hlu, hvr, hencU⟩ := h.varRel y nm u hvm hu hcl
          have hneNm := hneOld (y, nm) (lookup_mem hvm)
          exact ⟨pu, mvu, by simp [beq_false_of_ne hneNm, hlu], hvr, hencU⟩ }

private theorem EnvRel.bind_params {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {H : IxCC.Own.Heap false} {st : PhysState} {φ : Nat → Option Nat} {fl : List Nat}
    (hsim : SimHeap H st φ fl)
    {nextL : Nat} {ρo : IxCC.Own.Env} {vm : VarMap} {locals : MutEnvironment F Nat}
    (h : EnvRel ctors H nextL ρo vm φ locals)
    {ps : List IxCC.Fir.Var} {vs : List RVal} {pvs : List PhysVal} {argVals : List (MutSourceValue F)}
    (hlen : vs.length = ps.length)
    (hvrs : List.Forall₂ (ValRel φ) vs pvs)
    (hencs : List.Forall₂ (EncVal ctors) pvs argVals)
    (hargLoc : ∀ k (hk : k < ps.length),
      locals.find? (·.1 == localName (nextL + k)) =
        some (localName (nextL + k), argVals[k]'(hencs.length_eq.symm.trans (hvrs.length_eq.symm.trans hlen) ▸ hk))) :
    EnvRel ctors H (nextL + ps.length) (IxCC.Own.bindAll ρo ps vs)
      (bindVm vm ps ((List.range ps.length).map fun k => localName (nextL + k))) φ locals := by
  induction ps generalizing nextL ρo vm vs pvs argVals with
  | nil =>
    cases hvrs with
    | nil =>
      cases hencs with
      | nil => simpa [IxCC.Own.bindAll, bindVm] using h
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases hvrs with
    | nil => simp at hlen
    | @cons v0 pv0 vs' pvs' hvr0 hvrs' =>
      cases hencs with
      | @cons _ mv0 _ argVals' henc0 hencs' =>
        have hlu0 : locals.find? (·.1 == localName nextL) = some (localName nextL, mv0) := by
          simpa using hargLoc 0 (Nat.zero_lt_succ _)
        have hv0Bound : ∀ l, v0 = .loc l → l < H.size := fun l hl => by
          rw [hl] at hvr0
          obtain ⟨a, _, hφl⟩ := ValRel.loc_iff.mp hvr0
          exact hsim.lt_size hφl
        have hstep : EnvRel ctors H (nextL + 1) (ρo.insert p v0) ((p, localName nextL) :: vm) φ locals :=
          { vmBound := fun q hq => by
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact ⟨nextL, Nat.lt_succ_self _, rfl⟩
              · obtain ⟨n, hn, hEq⟩ := h.vmBound q hq'; exact ⟨n, by omega, hEq⟩
            vmTyped := fun q hq => by
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact ⟨mv0, hlu0, encVal_type henc0⟩
              · exact h.vmTyped q hq'
            locBound := fun y nm l hvm hu => by
              by_cases hyp : y = p
              · subst hyp
                rw [IxCC.Src.NatMap.get?_insert_self, Option.some.injEq] at hu
                exact hv0Bound l hu
              · rw [IxCC.Src.NatMap.get?_insert_ne _ _ hyp] at hu
                simp only [List.lookup, beq_false_of_ne hyp] at hvm
                exact h.locBound y nm l hvm hu
            varRel := fun y nm u hvm hu hcl => by
              by_cases hyp : y = p
              · subst hyp
                simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hvm
                subst hvm
                rw [IxCC.Src.NatMap.get?_insert_self, Option.some.injEq] at hu
                subst hu
                exact ⟨pv0, mv0, hlu0, hvr0, henc0⟩
              · rw [IxCC.Src.NatMap.get?_insert_ne _ _ hyp] at hu
                simp only [List.lookup, beq_false_of_ne hyp] at hvm
                exact h.varRel y nm u hvm hu hcl }
        have hih := ih hstep (by simpa using hlen) hvrs' hencs' fun k hk => by
          have hk' := hargLoc (k + 1) (Nat.succ_lt_succ hk)
          have hadd : nextL + (k + 1) = nextL + 1 + k := by omega
          simpa [hadd] using hk'
        have hrange : (List.range (ps.length + 1)).map (fun k => localName (nextL + k)) =
            localName nextL :: (List.range ps.length).map (fun k => localName (nextL + 1 + k)) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          congr 1
          apply List.map_congr_left
          intro k _
          simp only [Function.comp_def]
          congr 1; omega
        have hlenEq : nextL + 1 + ps.length = nextL + (ps.length + 1) := by omega
        simpa [IxCC.Own.bindAll, bindVm, hrange, hlenEq] using hih

private theorem JEnvRel.transport {F : Type} [NatCast F] {Fprog : IxCC.Fir.Program}
    {prog : MutProgram F} {fid : IxCC.Fir.FunId}
    {H H' : IxCC.Own.Heap false} {st' : PhysState} {fl' : List Nat}
    {φ φ' : Nat → Option Nat} {nextL : Nat} {locals : MutEnvironment F Nat}
    {jenv : List JEntryL} {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    (h : JEnvRel Fprog prog fid H φ nextL locals jenv Jf Jo)
    (hsim' : SimHeap H' st' φ' fl')
    (hnr : HeapNoResurrect H H')
    (hsub : AddrSubmap H φ φ') :
    JEnvRel Fprog prog fid H' φ' nextL locals jenv Jf Jo := by
  induction h with
  | nil => exact .nil
  | cons hid hefId hpl hcapEq hfn hpn hn1 hbc hlft hnextLe hvmB hjeB henv_d hcapT _ ih =>
    exact .cons hid hefId hpl hcapEq hfn hpn hn1 hbc hlft hnextLe hvmB hjeB
      (henv_d.transport hsim' hnr hsub) hcapT ih

private theorem JEnvRel.congr_locals {F : Type} [NatCast F] {Fprog : IxCC.Fir.Program}
    {prog : MutProgram F} {fid : IxCC.Fir.FunId} {H : IxCC.Own.Heap false}
    {φ : Nat → Option Nat} {nextL : Nat} {locals locals' : MutEnvironment F Nat}
    {jenv : List JEntryL} {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    (h : JEnvRel Fprog prog fid H φ nextL locals jenv Jf Jo)
    (hagree : ∀ ji ∈ jenv, ∀ nm ∈ ji.capNames,
      locals'.find? (·.1 == nm) = locals.find? (·.1 == nm)) :
    JEnvRel Fprog prog fid H φ nextL locals' jenv Jf Jo := by
  induction h with
  | nil => exact .nil
  | @cons _ locals0 ji _ _ _ _ vm_d jenv_d _ _ _ _ _
      hid hefId hpl hcapEq hfn hpn hn1 hbc hlft hnextLe hvmB hjeB henv_d hcapT _ ih =>
    have hvmAgree : ∀ p ∈ vm_d, locals'.find? (·.1 == p.2) = locals0.find? (·.1 == p.2) := by
      intro p hp
      apply hagree ji List.mem_cons_self p.2
      rw [hcapEq, mem_liveNames_iff]
      exact Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩)
    refine .cons hid hefId hpl hcapEq hfn hpn hn1 hbc hlft hnextLe hvmB hjeB
      (henv_d.congr_locals_of_mem hvmAgree) ?_
      (ih fun j' hj' nm hnm => hagree j' (List.mem_cons_of_mem _ hj') nm hnm)
    intro nm hnm
    rw [hagree ji List.mem_cons_self nm hnm]
    exact hcapT nm hnm

private theorem JEnvRel.extend_locals_fresh {F : Type} [NatCast F] {Fprog : IxCC.Fir.Program}
    {prog : MutProgram F} {fid : IxCC.Fir.FunId} {H : IxCC.Own.Heap false}
    {φ : Nat → Option Nat} {nextL : Nat} {locals : MutEnvironment F Nat}
    {jenv : List JEntryL} {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    (h : JEnvRel Fprog prog fid H φ nextL locals jenv Jf Jo)
    {nmNew : String} {mvNew : MutSourceValue F}
    (hf : ∀ n < nextL, nmNew ≠ localName n) :
    JEnvRel Fprog prog fid H φ nextL ((nmNew, mvNew) :: locals) jenv Jf Jo := by
  refine h.congr_locals fun ji hji nm hnm => ?_
  obtain ⟨n, hn, rfl⟩ := h.bound ji hji nm hnm
  simp [beq_false_of_ne (hf n hn)]

private theorem SlotEnvRel.of_leaf {F : Type}
    {functions : Signatures} {H : IxCC.Own.Heap false} {external : Nat → Nat}
    {live : List IxCC.Fir.Var} {Γ : Ctx} {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env}
    {owned : List RVal} {lex : Joins} {Δ : JCtx}
    {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {retUniq : Bool}
    {ctors : List IxCC.Lam.CtorInfo} {K : IxCC.Lam.Known} {priv : Nat → Prop}
    {jUniqs : JUniq} {strictCtor0 : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}
    {φ : Nat → Option Nat} {locals : MutEnvironment F Nat}
    (host : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq ctors K priv .leaf [] jUniqs strictCtor0 duns retDun jDuns) :
    SlotEnvRel Γ .leaf φ locals := by
  intro s cls u hrs
  obtain ⟨sv, hsv, _⟩ := host.rsetOk s cls u hrs
  simp [IxCC.Src.NatMap.get?] at hsv

private theorem SlotEnvRel.congr_locals {F : Type} {Γ : Ctx}
    {slots : IxCC.Src.NatMap RVal} {φ : Nat → Option Nat} {locals locals' : MutEnvironment F Nat}
    (h : SlotEnvRel Γ slots φ locals)
    (hagree : ∀ s, locals'.find? (·.1 == slotName s) = locals.find? (·.1 == slotName s)) :
    SlotEnvRel Γ slots φ locals' := by
  intro s cls u hrs
  obtain ⟨sv, opt, hsv, hsr, hlu⟩ := h s cls u hrs
  exact ⟨sv, opt, hsv, hsr, by rw [hagree s]; exact hlu⟩

private theorem SlotEnvRel.extend_locals_nonSlot {F : Type} {Γ : Ctx}
    {slots : IxCC.Src.NatMap RVal} {φ : Nat → Option Nat} {locals : MutEnvironment F Nat}
    (h : SlotEnvRel Γ slots φ locals) {nm : String} {mv : MutSourceValue F}
    (hne : ∀ s, nm ≠ slotName s) :
    SlotEnvRel Γ slots φ ((nm, mv) :: locals) :=
  h.congr_locals fun s => by simp [beq_false_of_ne (hne s)]

private theorem SlotEnvRel.transport_submap {F : Type} {Γ Γ' : Ctx}
    {H H' : IxCC.Own.Heap false} {st st' : PhysState}
    {slots : IxCC.Src.NatMap RVal} {φ φ' : Nat → Option Nat} {fl fl' : List Nat}
    {locals : MutEnvironment F Nat}
    (h : SlotEnvRel Γ slots φ locals)
    (hsim : SimHeap H st φ fl) (hsim' : SimHeap H' st' φ' fl')
    (hsub : AddrSubmap H φ φ')
    (hrsetSub : ∀ s cls u, Γ'.rset.get? s = some (cls, u) → Γ.rset.get? s = some (cls, u))
    (hrsetLive : ∀ s cls u sv, Γ'.rset.get? s = some (cls, u) → slots.get? s = some sv →
      ∀ l, sv = .loc l → ∃ rc b, H'.cell? l = some (.live rc .dyn b)) :
    SlotEnvRel Γ' slots φ' locals := by
  intro s cls u hrs'
  obtain ⟨sv, opt, hsv, hsl, hlu⟩ := h s cls u (hrsetSub s cls u hrs')
  refine ⟨sv, opt, hsv, ?_, hlu⟩
  cases sv with
  | erased => cases opt with | none => trivial | some _ => exact hsl
  | lit _ | ctor0 _ => cases opt <;> simp [SlotRel] at hsl
  | loc l =>
    cases opt with
    | none => simp [SlotRel] at hsl
    | some a =>
      have hφl : φ l = some a := hsl
      have hlt : l < H.size := hsim.lt_size hφl
      obtain ⟨rc', b', hcl'⟩ := hrsetLive s cls u (.loc l) hrs' hsv l rfl
      obtain ⟨a', _, hφ'l, _, _, _⟩ := hsim'.live_mapped l rc' b' hcl'
      have heq := hsub l a' hlt hφ'l
      rw [hφl] at heq; cases heq
      exact hφ'l

private theorem SlotEnvRel.insert_fresh {F : Type} {Γ Γ' : Ctx}
    {H H' : IxCC.Own.Heap false} {st st' : PhysState}
    {slots : IxCC.Src.NatMap RVal} {φ φ' : Nat → Option Nat} {fl fl' : List Nat}
    {locals : MutEnvironment F Nat}
    (h : SlotEnvRel Γ slots φ locals)
    (hsim : SimHeap H st φ fl) (hsim' : SimHeap H' st' φ' fl')
    (hsub : AddrSubmap H φ φ')
    {s cls : Nat} {u : Bool} {svNew : RVal} {optNew : Option Nat}
    (hrset : Γ'.rset = Γ.rset.insert s (cls, u))
    (hslotNew : SlotRel φ' svNew optNew)
    (hrsetLive : ∀ s' cls' u' sv', s' ≠ s → Γ'.rset.get? s' = some (cls', u') →
      slots.get? s' = some sv' → ∀ l, sv' = .loc l → ∃ rc b, H'.cell? l = some (.live rc .dyn b)) :
    SlotEnvRel Γ' (slots.insert s svNew) φ' ((slotName s, encOptCell optNew) :: locals) := by
  intro s' cls' u' hrs'
  have hrs'' := hrs'
  rw [hrset, IxCC.Src.NatMap.get?_insert] at hrs'
  by_cases hss : s' = s
  · subst hss
    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrs'
    exact ⟨svNew, optNew, IxCC.Src.NatMap.get?_insert_self .., hslotNew, by simp⟩
  · simp only [hss, ↓reduceIte] at hrs'
    obtain ⟨sv', opt', hsv', hsl', hlu'⟩ := h s' cls' u' hrs'
    have hneNm : slotName s ≠ slotName s' := fun he => hss (slotName_inj he).symm
    refine ⟨sv', opt', by rw [IxCC.Src.NatMap.get?_insert_ne _ _ hss]; exact hsv', ?_,
      by simp [beq_false_of_ne hneNm, hlu']⟩
    cases sv' with
    | erased => cases opt' with | none => trivial | some _ => exact hsl'
    | lit _ | ctor0 _ => cases opt' <;> simp [SlotRel] at hsl'
    | loc l =>
      cases opt' with
      | none => simp [SlotRel] at hsl'
      | some a =>
        have hφl : φ l = some a := hsl'
        have hlt : l < H.size := hsim.lt_size hφl
        obtain ⟨rc', b', hcl'⟩ := hrsetLive s' cls' u' (.loc l) hss hrs'' hsv' l rfl
        obtain ⟨a', _, hφ'l, _, _, _⟩ := hsim'.live_mapped l rc' b' hcl'
        have heq := hsub l a' hlt hφ'l
        rw [hφl] at heq; cases heq
        exact hφ'l

private theorem SlotEnvRel.erase_slot {F : Type} {Γ Γ' : Ctx}
    {H H' : IxCC.Own.Heap false} {st st' : PhysState}
    {slots : IxCC.Src.NatMap RVal} {φ φ' : Nat → Option Nat} {fl fl' : List Nat}
    {locals : MutEnvironment F Nat}
    (h : SlotEnvRel Γ slots φ locals)
    (hsim : SimHeap H st φ fl) (hsim' : SimHeap H' st' φ' fl')
    (hsub : AddrSubmap H φ φ') {s : Nat}
    (hrset : Γ'.rset = Γ.rset.erase s)
    (hrsetLive : ∀ s' cls' u' sv', s' ≠ s → Γ'.rset.get? s' = some (cls', u') →
      slots.get? s' = some sv' → ∀ l, sv' = .loc l → ∃ rc b, H'.cell? l = some (.live rc .dyn b)) :
    SlotEnvRel Γ' (slots.erase s) φ' locals := by
  intro s' cls' u' hrs'
  have hrs'' := hrs'
  rw [hrset, IxCC.Src.NatMap.get?_erase] at hrs'
  by_cases hss : s' = s
  · simp [hss] at hrs'
  · simp only [hss, ↓reduceIte] at hrs'
    obtain ⟨sv', opt', hsv', hsl', hlu'⟩ := h s' cls' u' hrs'
    refine ⟨sv', opt', by simp [IxCC.Src.NatMap.get?_erase, hss, hsv'], ?_, hlu'⟩
    cases sv' with
    | erased => cases opt' with | none => trivial | some _ => exact hsl'
    | lit _ | ctor0 _ => cases opt' <;> simp [SlotRel] at hsl'
    | loc l =>
      cases opt' with
      | none => simp [SlotRel] at hsl'
      | some a =>
        have hφl : φ l = some a := hsl'
        have hlt : l < H.size := hsim.lt_size hφl
        obtain ⟨rc', b', hcl'⟩ := hrsetLive s' cls' u' (.loc l) hss hrs'' hsv' l rfl
        obtain ⟨a', _, hφ'l, _, _, _⟩ := hsim'.live_mapped l rc' b' hcl'
        have heq := hsub l a' hlt hφ'l
        rw [hφl] at heq; cases heq
        exact hφ'l

/-- Build `EnvRel` at function entry (`bindAll .leaf ps vs`, `bindVm [] ps paramNames`,
`(flParamName, flPtr) :: paramNames.zip argVals`). -/
private theorem envRel_funEntry {F : Type} [NatCast F]
    {ctors : List IxCC.Lam.CtorInfo} {H : IxCC.Own.Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : List Nat}
    {ps : List IxCC.Fir.Var} {vs : List RVal} {pvs : List PhysVal} {argVals : List (MutSourceValue F)}
    (hsim : SimHeap H st φ fl)
    (hlen : vs.length = ps.length)
    (hvrs : List.Forall₂ (ValRel φ) vs pvs)
    (hencs : List.Forall₂ (EncVal ctors) pvs argVals) :
    let paramNames := (List.range ps.length).map localName
    EnvRel ctors H ps.length (IxCC.Own.bindAll .leaf ps vs)
      (bindVm [] ps paramNames) φ ((flParamName, flPtr) :: paramNames.zip argVals) := by
  intro paramNames
  have hpLen : paramNames.length = ps.length := by simp [paramNames]
  have haLen : argVals.length = ps.length := hencs.length_eq.symm.trans (hvrs.length_eq.symm.trans hlen)
  have hpnNodup : paramNames.Nodup := by
    have := range_localName_nodup 0 ps.length
    simpa [paramNames] using this
  have hflNe : ∀ i (hi : i < ps.length), flParamName ≠ paramNames[i]'(hpLen.symm ▸ hi) := by
    intro i hi he
    simp only [paramNames, List.getElem_map, List.getElem_range] at he
    have hch := congrArg (fun s => s.toList.head?) he
    simp [flParamName, localName] at hch
  have hlookup_zip : ∀ i (hi : i < ps.length),
      ((flParamName, flPtr) :: paramNames.zip argVals).find?
        (·.1 == paramNames[i]'(hpLen.symm ▸ hi)) =
        some (paramNames[i]'(hpLen.symm ▸ hi), argVals[i]'(haLen.symm ▸ hi)) := by
    intro i hi
    simp only [List.find?_cons, beq_false_of_ne (hflNe i hi)]
    have h := lookup_zip_append_getElem (rest := []) (ks := paramNames) (vs := argVals)
      hpnNodup (by omega) i (hpLen.symm ▸ hi)
    simpa using h
  have hempty : EnvRel ctors H 0 .leaf [] φ ((flParamName, flPtr) :: paramNames.zip argVals) :=
    { vmBound := fun _ h => by cases h
      vmTyped := fun _ h => by cases h
      locBound := fun _ _ _ h => by simp [List.lookup] at h
      varRel := fun _ _ _ h => by simp [List.lookup] at h }
  have hres := hempty.bind_params hsim hlen hvrs hencs (fun k hk => by
    have h := hlookup_zip k hk
    simpa [paramNames] using h)
  simpa [paramNames] using hres

/-! ### Pure `argE` / `argsE` Evaluation Lemmas -/

section ArgEval

variable {F : Type} [Field F] [DecidableEq F]

private theorem evalExpr_argE_backward
    {prog : MutProgram F} {ctors : List IxCC.Lam.CtorInfo} {Γ : Ctx}
    {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env} {H : IxCC.Own.Heap false}
    {vm : VarMap} {φ : Nat → Option Nat} {locals : MutEnvironment F Nat}
    (hden : ∀ x, Γ.avail x = true → ∃ v w, ρo.get? x = some v ∧ ρf.get? x = some w ∧
      IxCC.Own.Proof.Den H v w)
    (havailRel : ∀ x nm v, vm.lookup x = some nm → Γ.avail x = true → ρo.get? x = some v →
      ∃ pv mv, locals.find? (·.1 == nm) = some (nm, mv) ∧
        ValRel φ v pv ∧ EncVal ctors pv mv)
    {a : IxCC.Fir.Arg} {e : MutExpr Nat} {s s' : MutStore F} {mv : MutSourceValue F}
    (ha : argE vm a = .ok e)
    (hav : ∀ y, a = .var y → Γ.avail y = true)
    (hev : EvalExpr prog locals (e.map Nat.cast) s mv s') :
    s' = s ∧
    ∃ v w pv,
      IxCC.Own.evalArg ρo a = some v ∧
      a.eval ρf = some w ∧
      IxCC.Own.Proof.Den H v w ∧
      ValRel φ v pv ∧
      EncVal ctors pv mv := by
  cases a with
  | var y =>
    simp only [argE] at ha
    cases hlu : vm.lookup y with
    | none => simp [hlu, throw, throwThe, MonadExceptOf.throw] at ha
    | some ny =>
      simp only [hlu, pure, Except.pure, Except.ok.injEq] at ha
      subst ha
      have havy := hav y rfl
      obtain ⟨v, w, hvo, hwf, hd⟩ := hden y havy
      obtain ⟨pv, mv', hloc, hvr, henc⟩ := havailRel y ny v hlu havy hvo
      simp only [varE, MutExpr.map] at hev
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hev hloc
      exact ⟨rfl, v, w, pv, hvo, hwf, hd, hvr, henc⟩
  | lit l =>
    cases l with
    | nat n =>
      simp only [argE] at ha
      split at ha
      · next hn =>
        simp only [pure, Except.pure, Except.ok.injEq] at ha
        subst ha
        simp only [valNE, litE, MutExpr.map, List.map_cons, List.map_nil] at hev
        obtain ⟨v1, hv1, rfl⟩ := evalExpr_construct1_inv hev
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
        exact ⟨rfl, .lit (.nat n), .lit (.nat n), .imm (.lit (.nat n)),
          rfl, rfl, IxCC.Own.Proof.den_lit H _, rfl, .nat hn⟩
      · simp [throw, throwThe, MonadExceptOf.throw] at ha
    | str _ => simp [argE, throw, throwThe, MonadExceptOf.throw] at ha
  | erased =>
    simp only [argE, pure, Except.pure, Except.ok.injEq] at ha
    subst ha
    simp only [valEE, MutExpr.map] at hev
    obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv hev
    exact ⟨rfl, .erased, .erased, .imm .erased, rfl, rfl, IxCC.Own.Proof.den_erased H, rfl, .erased⟩

private theorem evalArgs_argsE_backward
    {prog : MutProgram F} {ctors : List IxCC.Lam.CtorInfo} {Γ : Ctx}
    {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env} {H : IxCC.Own.Heap false}
    {vm : VarMap} {φ : Nat → Option Nat} {locals : MutEnvironment F Nat}
    (hden : ∀ x, Γ.avail x = true → ∃ v w, ρo.get? x = some v ∧ ρf.get? x = some w ∧
      IxCC.Own.Proof.Den H v w)
    (havailRel : ∀ x nm v, vm.lookup x = some nm → Γ.avail x = true → ρo.get? x = some v →
      ∃ pv mv, locals.find? (·.1 == nm) = some (nm, mv) ∧
        ValRel φ v pv ∧ EncVal ctors pv mv)
    {as : List IxCC.Fir.Arg} {es : List (MutExpr Nat)} {s s' : MutStore F}
    {mvs : List (MutSourceValue F)}
    (has : argsE vm as = .ok es)
    (hav : ∀ y, IxCC.Fir.Arg.var y ∈ as → Γ.avail y = true)
    (hev : EvalArgs prog locals (es.map (MutExpr.map Nat.cast)) s mvs s') :
    s' = s ∧
    ∃ vs ws pvs,
      IxCC.Own.evalArgs ρo as = some vs ∧
      IxCC.Fir.evalArgs ρf as = some ws ∧
      IxCC.Sem.Forall2 (IxCC.Own.Proof.Den H) vs ws ∧
      List.Forall₂ (ValRel φ) vs pvs ∧
      List.Forall₂ (EncVal ctors) pvs mvs := by
  induction as generalizing es s mvs with
  | nil =>
    simp only [argsE, List.mapM_nil, pure, Except.pure, Except.ok.injEq] at has
    subst has
    cases hev
    exact ⟨rfl, [], [], [], rfl, rfl, .nil, .nil, .nil⟩
  | cons a rest ih =>
    simp only [argsE, List.mapM_cons] at has
    obtain ⟨ea, hea, hrest⟩ := Aiur.except_bind_ok.mp has
    obtain ⟨es', hes', hdone⟩ := Aiur.except_bind_ok.mp hrest
    obtain rfl := Aiur.except_pure_ok.mp hdone
    cases hev with
    | cons hhd htl =>
      obtain ⟨rfl, v, w, pv, hvo, hwf, hd, hvr, henc⟩ :=
        evalExpr_argE_backward hden havailRel hea
          (fun y hy => hav y (hy ▸ List.mem_cons_self)) hhd
      obtain ⟨rfl, vs, ws, pvs, hvs, hws, hds, hvrs, hencs⟩ :=
        ih hes' (fun y hy => hav y (List.mem_cons_of_mem _ hy)) htl
      exact ⟨rfl, v :: vs, w :: ws, pv :: pvs,
        by simp [IxCC.Own.evalArgs, hvo, hvs],
        by simp [IxCC.Fir.evalArgs, hwf, hws],
        .cons hd hds, .cons hvr hvrs, .cons henc hencs⟩

private theorem evalArgs_varNames_backward
    {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {names : List String} {s s' : MutStore F} {mvs : List (MutSourceValue F)}
    (hev : EvalArgs prog locals ((names.map varE).map (MutExpr.map Nat.cast)) s mvs s') :
    s' = s ∧
    List.Forall₂ (fun nm mv => locals.find? (·.1 == nm) = some (nm, mv)) names mvs := by
  induction names generalizing s mvs with
  | nil => cases hev; exact ⟨rfl, .nil⟩
  | cons nm nms ih =>
    simp only [List.map_cons, varE, MutExpr.map] at hev
    cases hev with
    | cons hhd htl =>
      obtain ⟨hfind, rfl⟩ := evalExpr_var_inv hhd
      obtain ⟨rfl, hrest⟩ := ih htl
      exact ⟨rfl, .cons hfind hrest⟩

private theorem evalArgs_append_inv {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {es₁ es₂ : List (MutExpr F)} {s s' : MutStore F} {vs : List (MutSourceValue F)}
    (h : EvalArgs prog locals (es₁ ++ es₂) s vs s') :
    ∃ vs₁ vs₂ mid,
      vs = vs₁ ++ vs₂ ∧
      EvalArgs prog locals es₁ s vs₁ mid ∧
      EvalArgs prog locals es₂ mid vs₂ s' := by
  induction es₁ generalizing s vs with
  | nil => exact ⟨[], vs, s, rfl, .nil, h⟩
  | cons e es ih =>
    cases h with
    | cons hhd htl =>
      obtain ⟨vs₁, vs₂, mid, rfl, h1, h2⟩ := ih htl
      exact ⟨_ :: vs₁, vs₂, mid, rfl, .cons hhd h1, h2⟩

end ArgEval

/-! ## 3. Per-Construct Backward Helpers (`projE`, `primE`, `resetE`, `reuseE`, `caseE`) -/

section ConstructHelpers

variable {F : Type} [Field F] [DecidableEq F]

/-! ### `AddrPreserved` Bridges for HeapModel Steps -/

private theorem AddrPreserved.of_submap_lt {H H' : IxCC.Own.Heap false} {st st' : PhysState}
    {φ φ' : Nat → Option Nat} {fl fl' : List Nat} {ext : Nat → Nat} {roots : List RVal}
    (hsim : SimHeap H st φ fl)
    (hsim' : SimHeap H' st' φ' fl')
    (hbal : Balance H ext roots)
    (hsub : ∀ k a, k < H.size → φ' k = some a → φ k = some a)
    (hreach : ReachablePreserved H H' ext) :
    AddrPreserved H ext φ φ' := by
  intro l hr
  have hdyn := reachableFrom_dynCount_pos hbal hr
  cases hcl : H.cell? l with
  | none => simp [dynCount, hcl] at hdyn
  | some c =>
    cases c with
    | dead => simp [dynCount, hcl] at hdyn
    | live rc m b =>
      cases m with
      | static => simp [dynCount, hcl] at hdyn
      | dyn =>
        obtain ⟨a, _, hφl, _, _, _⟩ := hsim.live_mapped l rc b hcl
        have hlt : l < H.size := hsim.lt_size hφl
        obtain ⟨rc', hcl'⟩ := hreach.2 l rc .dyn b hr hcl
        obtain ⟨a', _, hφ'l, _, _, _⟩ := hsim'.live_mapped l rc' b hcl'
        have heq := hsub l a' hlt hφ'l
        rw [hφl] at heq
        cases heq
        rw [hφl, hφ'l]

private theorem AddrPreserved.of_valRel_preserve_bal {H : IxCC.Own.Heap false} {st : PhysState}
    {φ φ' : Nat → Option Nat} {fl : List Nat} {ext : Nat → Nat} {roots : List RVal}
    (hsim : SimHeap H st φ fl)
    (hbal : Balance H ext roots)
    (hpres : ∀ u pu, ValRel φ u pu → ValRel φ' u pu) :
    AddrPreserved H ext φ φ' := by
  intro l hr
  have hdyn := reachableFrom_dynCount_pos hbal hr
  cases hcl : H.cell? l with
  | none => simp [dynCount, hcl] at hdyn
  | some c =>
    cases c with
    | dead => simp [dynCount, hcl] at hdyn
    | live rc m b =>
      cases m with
      | static => simp [dynCount, hcl] at hdyn
      | dyn =>
        obtain ⟨a, _, hφl, _, _, _⟩ := hsim.live_mapped l rc b hcl
        have hφ'l : φ' l = some a := hpres (.loc l) (.ptr a) hφl
        rw [hφl, hφ'l]

private theorem AddrPreserved.of_valRel_ne {H : IxCC.Own.Heap false} {st : PhysState}
    {φ φ' : Nat → Option Nat} {fl : List Nat} {ext : Nat → Nat} {roots : List RVal} {l₀ : Nat}
    (hsim : SimHeap H st φ fl)
    (hbal : Balance H ext roots)
    (hext0 : ext l₀ = 0) (hedge0 : edgeCount H l₀ = 0)
    (hpres : ∀ u pu, ValRel φ u pu → u ≠ .loc l₀ → ValRel φ' u pu) :
    AddrPreserved H ext φ φ' := by
  intro l hr
  have hne : l ≠ l₀ := fun he => ReachableFrom.not_of_zero hext0 hedge0 (he ▸ hr)
  have hdyn := reachableFrom_dynCount_pos hbal hr
  cases hcl : H.cell? l with
  | none => simp [dynCount, hcl] at hdyn
  | some c =>
    cases c with
    | dead => simp [dynCount, hcl] at hdyn
    | live rc m b =>
      cases m with
      | static => simp [dynCount, hcl] at hdyn
      | dyn =>
        obtain ⟨a, _, hφl, _, _, _⟩ := hsim.live_mapped l rc b hcl
        have hφ'l : φ' l = some a := hpres (.loc l) (.ptr a) hφl (fun h => hne (by cases h; rfl))
        rw [hφl, hφ'l]

private theorem evalRhs_den_loc_asCtor {H : IxCC.Own.Heap false} {K : IxCC.Lam.Known}
    {l rc : Nat} {b : IxCC.Own.Body} {w : IxCC.Fir.Val}
    (hcl : H.cell? l = some (.live rc .dyn b))
    (hden : IxCC.Own.Proof.Den H (.loc l) w) :
    ∃ ws, w = .ctor b.ctor ws ∧
      (RVal.loc l).asCtor K H = some (b.ctor.key, b.fields) ∧
      w.asCtor K = some (b.ctor.key, ws) ∧
      IxCC.Sem.Forall2 (IxCC.Own.Proof.Den H) b.fields ws := by
  obtain ⟨_, _, b', ws, hcl', rfl, hto⟩ := IxCC.Own.Proof.den_loc hden
  rw [hcl] at hcl'
  simp only [Option.some.injEq, IxCC.Own.Cell.live.injEq] at hcl'
  obtain ⟨_, _, rfl⟩ := hcl'
  refine ⟨ws, rfl, ?_, rfl, IxCC.Own.Plain.Values.dens_of_toFirList (Nat.le_succ _) hto⟩
  simp [IxCC.Own.RVal.asCtor, hcl]

/-! ### 3.1 `projE` Backward Lemma -/

private theorem evalExpr_projE_backward
    {prog : MutProgram F} {cx : Cx}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv cx.F.ctors prog)
    {H : IxCC.Own.Heap false} {st : PhysState} {φ : Nat → Option Nat} {fl : List Nat}
    {locals : MutEnvironment F Nat} {ny : String} {key : IxCC.Key.CtorKey} {i : Nat}
    {vy : RVal} {wy : IxCC.Fir.Val} {pv : PhysVal} {mv mvRes : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F}
    (hsim : SimHeap H st φ fl) (hram : RamRel cx.F.ctors st ram)
    (hloc : locals.find? (·.1 == ny) = some (ny, mv))
    (hvr : ValRel φ vy pv) (henc : EncVal cx.F.ctors pv mv)
    (hden : IxCC.Own.Proof.Den H vy wy)
    (hev : EvalExpr prog locals ((projE cx ny key i).map Nat.cast) (heap, ram) mvRes (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
    ∃ fields fs v w pvRes,
      vy.asCtor cx.F.known H = some (key, fields) ∧
      fields[i]? = some v ∧
      wy.asCtor cx.F.known = some (key, fs) ∧
      fs[i]? = some w ∧
      IxCC.Own.Proof.Den H v w ∧
      ValRel φ v pvRes ∧
      EncVal cx.F.ctors pvRes mvRes := by
  let natArm : List (MutPattern Nat × MutExpr Nat) :=
    if cx.F.known.natSucc == some key && i == 0 then
      [(pValN (.bind "_n"),
        MutExpr.matchValue (varE "_n") [
          (.literal 0, trapValE "proj: Nat.zero has no predecessor"),
          (.wildcard, valNE (.call "p_pred" [varE "_n"]))
        ])] else []
  let tableArm : List (MutPattern Nat × MutExpr Nat) :=
    match cx.ctorEntry? key with
    | some (idx, entry) =>
      if i < entry.arity then
        [(pValP (.bind "_p"),
          MutExpr.matchValue (.read (varE "_p")) [
            (pCellLive .wildcard (.bind "_body"),
              .matchValue (varE "_body") [
                (pBodyCtor idx ((List.range entry.arity).map fun j =>
                  if j = i then MutPattern.bind "_v" else MutPattern.wildcard), varE "_v"),
                (.wildcard, trapValE "proj: constructor mismatch")
              ]),
            (pCellFree .wildcard, trapValE "proj: freed cell")
          ])]
      else []
    | none => []
  have hprojEq : projE cx ny key i =
      if (natArm ++ tableArm).isEmpty then trapValE "proj: missing field"
      else .matchValue (varE ny) ((natArm ++ tableArm) ++ [(.wildcard, trapValE "proj: invalid value")]) := rfl
  rw [hprojEq] at hev
  clear hprojEq
  generalize hnatDef : natArm = na at hev
  generalize htblDef : tableArm = ta at hev
  by_cases hempty : (na ++ ta).isEmpty = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hempty)] at hev
    exact False.elim (trapValE_impossible hev)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hempty)] at hev
    simp only [MutExpr.map, varE] at hev
    cases hev with
    | matchValue hscrut hsel hbr =>
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut hloc
      cases henc with
      | @nat n hn =>
        have hvyEq : vy = .lit (.nat n) := by
          cases vy <;> simp [ValRel] at hvr; exact congrArg RVal.lit hvr.symm
        subst hvyEq
        have hwyEq : wy = .lit (.nat n) := by
          simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
            Option.some.injEq] at hden
          exact hden.symm
        subst hwyEq
        by_cases hsucc : cx.F.known.natSucc == some key && i == 0
        · have hsuccEq : cx.F.known.natSucc = some key ∧ i = 0 := by
            simpa [Bool.and_eq_true] using hsucc
          obtain ⟨hns, rfl⟩ := hsuccEq
          simp only [natArm, hsucc, ↓reduceIte] at hnatDef
          subst hnatDef
          simp only [List.cons_append, List.map_cons, List.map_nil, selectArm, pValN, MutPattern.map,
            MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure,
            and_self, ↓reduceIte, List.nil_append] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          simp only [MutExpr.map, MutPattern.map, varE, valNE, List.map_cons, List.map_nil] at hbr
          cases hbr with
          | matchValue hscrutN hselN hbrN =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutN rfl
            simp only [selectArm, MutPattern.bindings] at hselN
            by_cases hn0 : ((0 : Nat) : F) = (n : F)
            · simp only [hn0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hselN
              obtain ⟨rfl, rfl⟩ := hselN
              exact False.elim (trapValE_impossible hbrN)
            · simp only [hn0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hselN
              obtain ⟨rfl, rfl⟩ := hselN
              have hnPos : 0 < n := by
                rcases Nat.eq_zero_or_pos n with rfl | hp
                · exact absurd rfl hn0
                · exact hp
              obtain ⟨vPred, hcallPred, rfl⟩ := evalExpr_construct1_inv hbrN
              obtain ⟨vN, _, hvN, hfnPred⟩ := evalExpr_call1_inv hcallPred
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvN rfl
              obtain ⟨rfl, rfl, hpredLt, rfl, _⟩ := PrimSpec.p_pred_sound rt.hasPrims sc hn hfnPred
              obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
              have hmSub : m + 1 - 1 = m := by omega
              rw [hmSub] at hpredLt ⊢
              refine ⟨rfl, rfl, [.lit (.nat m)], [.lit (.nat m)], .lit (.nat m), .lit (.nat m),
                .imm (.lit (.nat m)), ?_, rfl, ?_, rfl,
                IxCC.Own.Proof.den_lit H _, rfl, .nat hpredLt⟩
              · simp [IxCC.Own.RVal.asCtor, hns]
              · simp [IxCC.Fir.Val.asCtor, hns]
        · have hnatNil : na = [] := by
            rw [← hnatDef]; simp [natArm, hsucc]
          rw [hnatNil, List.nil_append] at hsel
          have htblSkip : ∀ (l : List (MutPattern Nat × MutExpr Nat)),
              (∀ a ∈ l, ∃ p b, a = (pValP p, b)) →
              selectArm (.construct valEnumName "N" [.field (n : F)] : MutSourceValue F)
                ((l ++ [(MutPattern.wildcard, trapValE "proj: invalid value")]).map
                  fun (arm : MutPattern Nat × MutExpr Nat) =>
                    (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
                some ([], (trapValE "proj: invalid value").map (Nat.cast : Nat → F)) := by
            intro l hl
            induction l with
            | nil => simp [selectArm, MutPattern.map, MutPattern.bindings]
            | cons a tl ih =>
              obtain ⟨p, b, rfl⟩ := hl a List.mem_cons_self
              simp only [List.cons_append, List.map_cons, selectArm, pValP, MutPattern.map,
                MutPattern.bindings]
              exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          have htblP : ∀ a ∈ ta, ∃ p b, a = (pValP p, b) := by
            intro a ha
            rw [← htblDef] at ha
            dsimp only [tableArm] at ha
            cases hce : cx.ctorEntry? key with
            | none => simp [hce] at ha
            | some q =>
              rcases q with ⟨idx, entry⟩
              simp only [hce] at ha
              split at ha
              · simp only [List.mem_singleton] at ha
                exact ⟨_, _, ha⟩
              · simp at ha
          rw [htblSkip ta htblP] at hsel
          simp only [Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          exact False.elim (trapValE_impossible hbr)
      | @ctor0 _ idx _ _ _ _ =>
        have hskip : ∀ (l : List (MutPattern Nat × MutExpr Nat)),
            (∀ a ∈ l, (∃ p b, a = (pValN p, b)) ∨ (∃ p b, a = (pValP p, b))) →
            selectArm (.construct valEnumName "C0" [.field (idx : F)] : MutSourceValue F)
              ((l ++ [(MutPattern.wildcard, trapValE "proj: invalid value")]).map
                fun (arm : MutPattern Nat × MutExpr Nat) =>
                  (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
              some ([], (trapValE "proj: invalid value").map (Nat.cast : Nat → F)) := by
          intro l hl
          induction l with
          | nil => simp [selectArm, MutPattern.map, MutPattern.bindings]
          | cons a tl ih =>
            rcases hl a List.mem_cons_self with ⟨p, b, rfl⟩ | ⟨p, b, rfl⟩
            · simp only [List.cons_append, List.map_cons, selectArm, pValN, MutPattern.map,
                MutPattern.bindings]
              exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
            · simp only [List.cons_append, List.map_cons, selectArm, pValP, MutPattern.map,
                MutPattern.bindings]
              exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        have hall : ∀ a ∈ na ++ ta,
            (∃ p b, a = (pValN p, b)) ∨ (∃ p b, a = (pValP p, b)) := by
          intro a ha
          rcases List.mem_append.mp ha with h1 | h2
          · rw [← hnatDef] at h1
            dsimp only [natArm] at h1
            split at h1
            · simp only [List.mem_singleton] at h1; exact Or.inl ⟨_, _, h1⟩
            · simp at h1
          · rw [← htblDef] at h2
            dsimp only [tableArm] at h2
            cases hce : cx.ctorEntry? key with
            | none => simp [hce] at h2
            | some q =>
              simp only [hce] at h2
              split at h2
              · simp only [List.mem_singleton] at h2; exact Or.inr ⟨_, _, h2⟩
              · simp at h2
        rw [hskip (na ++ ta) hall] at hsel
        simp only [Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact False.elim (trapValE_impossible hbr)
      | erased =>
        have hskip : ∀ (l : List (MutPattern Nat × MutExpr Nat)),
            (∀ a ∈ l, (∃ p b, a = (pValN p, b)) ∨ (∃ p b, a = (pValP p, b))) →
            selectArm (.construct valEnumName "E" [] : MutSourceValue F)
              ((l ++ [(MutPattern.wildcard, trapValE "proj: invalid value")]).map
                fun (arm : MutPattern Nat × MutExpr Nat) =>
                  (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
              some ([], (trapValE "proj: invalid value").map (Nat.cast : Nat → F)) := by
          intro l hl
          induction l with
          | nil => simp [selectArm, MutPattern.map, MutPattern.bindings]
          | cons a tl ih =>
            rcases hl a List.mem_cons_self with ⟨p, b, rfl⟩ | ⟨p, b, rfl⟩
            · simp only [List.cons_append, List.map_cons, selectArm, pValN, MutPattern.map,
                MutPattern.bindings]
              exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
            · simp only [List.cons_append, List.map_cons, selectArm, pValP, MutPattern.map,
                MutPattern.bindings]
              exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        have hall : ∀ a ∈ na ++ ta,
            (∃ p b, a = (pValN p, b)) ∨ (∃ p b, a = (pValP p, b)) := by
          intro a ha
          rcases List.mem_append.mp ha with h1 | h2
          · rw [← hnatDef] at h1
            dsimp only [natArm] at h1
            split at h1
            · simp only [List.mem_singleton] at h1; exact Or.inl ⟨_, _, h1⟩
            · simp at h1
          · rw [← htblDef] at h2
            dsimp only [tableArm] at h2
            cases hce : cx.ctorEntry? key with
            | none => simp [hce] at h2
            | some q =>
              simp only [hce] at h2
              split at h2
              · simp only [List.mem_singleton] at h2; exact Or.inr ⟨_, _, h2⟩
              · simp at h2
        rw [hskip (na ++ ta) hall] at hsel
        simp only [Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact False.elim (trapValE_impossible hbr)
      | ptr a =>
        have hlocL : ∃ l, vy = .loc l ∧ φ l = some a := by
          cases vy with
          | loc l => exact ⟨l, rfl, hvr⟩
          | lit _ | ctor0 _ | erased => simp [ValRel] at hvr
        obtain ⟨l, rfl, hφl⟩ := hlocL
        have hskipNat : ∀ (l₁ l₂ : List (MutPattern Nat × MutExpr Nat)),
            (∀ a' ∈ l₁, ∃ p b, a' = (pValN p, b)) →
            selectArm (.construct valEnumName "P" [cellPtr a] : MutSourceValue F)
              ((l₁ ++ l₂).map fun (arm : MutPattern Nat × MutExpr Nat) =>
                (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
              selectArm (.construct valEnumName "P" [cellPtr a] : MutSourceValue F)
                (l₂.map fun (arm : MutPattern Nat × MutExpr Nat) =>
                  (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) := by
          intro l₁ l₂ hl₁
          induction l₁ with
          | nil => rfl
          | cons a' tl ih =>
            obtain ⟨p, b, rfl⟩ := hl₁ a' List.mem_cons_self
            simp only [List.cons_append, List.map_cons, selectArm, pValN, MutPattern.map,
              MutPattern.bindings]
            exact ih (fun x hx => hl₁ x (List.mem_cons_of_mem _ hx))
        have hnatAll : ∀ a' ∈ na, ∃ p b, a' = (pValN p, b) := by
          intro a' ha'
          rw [← hnatDef] at ha'
          dsimp only [natArm] at ha'
          split at ha'
          · simp only [List.mem_singleton] at ha'; exact ⟨_, _, ha'⟩
          · simp at ha'
        rw [List.append_assoc, hskipNat na _ hnatAll] at hsel
        cases hce : cx.ctorEntry? key with
        | none =>
          simp only [tableArm, hce] at htblDef
          subst htblDef
          simp only [List.nil_append, List.map_cons, List.map_nil, selectArm, MutPattern.map,
            MutPattern.bindings, Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          exact False.elim (trapValE_impossible hbr)
        | some q =>
          rcases q with ⟨idx, entry⟩
          simp only [tableArm, hce] at htblDef
          by_cases hi : i < entry.arity
          · simp only [hi, ↓reduceIte] at htblDef
            subst htblDef
            simp only [List.cons_append, List.map_cons, List.map_nil, selectArm, pValP, MutPattern.map,
              MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure,
              and_self, ↓reduceIte, List.nil_append] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            simp only [MutExpr.map, MutPattern.map, varE, pCellLive, pCellFree, pBodyCtor,
              List.map_cons, List.map_nil] at hbr
            cases hbr with
            | matchValue hreadP hselP hbrP =>
              obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
              obtain ⟨_, _, hpEq, hgetCell, _⟩ := readRam_ok hreadOk
              simp only [cellPtr, MutValue.mutPtr.injEq] at hpEq
              obtain ⟨rfl, rfl⟩ := hpEq
              obtain ⟨pc, hstCell, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell
              cases hpcEnc with
              | free next =>
                simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                  Option.bind, pure, List.append_nil] at hselP
                obtain ⟨rfl, rfl⟩ := hselP
                exact False.elim (trapValE_impossible hbrP)
              | @live rc pb mvBody _ _ hBody =>
                simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                  Option.bind, pure, List.nil_append] at hselP
                obtain ⟨rfl, rfl⟩ := hselP
                cases hbrP with
                | matchValue hscrutB hselB hbrB =>
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB rfl
                  cases hBody with
                  | @mk idx' entry' fieldVals hEntry' hArityPos' hCtorAr' hFieldsLen' hFieldsEnc =>
                    by_cases hidxEq : idx' = idx
                    · subst hidxEq
                      obtain ⟨hkeyEq, hentryEq⟩ := ctorKey_eq_of_entry_idx hEntry' hce
                      subst hentryEq
                      have hfvLen : fieldVals.length = entry'.arity :=
                        hFieldsEnc.length_eq.symm.trans hFieldsLen'
                      have hmapPats :
                          (((List.range entry'.arity).map fun j =>
                              if j = i then MutPattern.bind "_v" else MutPattern.wildcard).map
                            (MutPattern.map (Nat.cast : Nat → F))) =
                          ((List.range fieldVals.length).map fun j =>
                            if j = i then (MutPattern.bind "_v" : MutPattern F) else MutPattern.wildcard) := by
                        rw [hfvLen, List.map_map]
                        apply List.map_congr_left
                        intro j _
                        by_cases hji : j = i <;> simp [hji, MutPattern.map]
                      have hiFv : i < fieldVals.length := hfvLen ▸ hi
                      simp only [selectArm, MutPattern.bindings, hmapPats, and_self,
                        bindingsList_projPats hiFv, ↓reduceIte, Option.some.injEq,
                        Prod.mk.injEq] at hselB
                      obtain ⟨rfl, rfl⟩ := hselB
                      obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hbrB rfl
                      cases hfin
                      obtain ⟨rc₀, b, hcl⟩ := hsim.only_live_mapped l a hφl
                      obtain ⟨pb₀, _, hcell₀, hbodyRel⟩ := hsim.live_at hcl hφl
                      rw [hstCell] at hcell₀
                      simp only [Option.some.injEq, PhysCell.live.injEq] at hcell₀
                      obtain ⟨_, rfl⟩ := hcell₀
                      obtain ⟨ws, _, hlocAsCtor, hwyAsCtor, hforDen⟩ :=
                        evalRhs_den_loc_asCtor (K := cx.F.known) hcl hden
                      have hbKey : b.ctor.key = key := by rw [← hbodyRel.1]; exact hkeyEq
                      have hbLen : b.fields.length = entry'.arity :=
                        hbodyRel.2.length_eq.trans hFieldsLen'
                      have hiB : i < b.fields.length := hbLen ▸ hi
                      have hvrI : ValRel φ (b.fields[i]) (pb.fields[i]'(hFieldsLen'.symm ▸ hi)) :=
                        Forall₂_getElem? hbodyRel.2 hiB
                      have hencI : EncVal cx.F.ctors (pb.fields[i]'(hFieldsLen'.symm ▸ hi))
                          (fieldVals[i]'hiFv) :=
                        Forall₂_getElem? hFieldsEnc (hFieldsLen'.symm ▸ hi)
                      have hgetB : b.fields[i]? = some (b.fields[i]) := List.getElem?_eq_getElem hiB
                      obtain ⟨w, hgetW, hdenW⟩ := hforDen.get hgetB
                      refine ⟨rfl, rfl, b.fields, ws, b.fields[i], w, pb.fields[i]'(hFieldsLen'.symm ▸ hi),
                        hbKey ▸ hlocAsCtor, hgetB, hbKey ▸ hwyAsCtor, hgetW, hdenW, hvrI, hencI⟩
                    · have hneNm : bodyCtorName idx ≠ bodyCtorName idx' :=
                        fun he => hidxEq (bodyCtorName_inj he).symm
                      simp only [selectArm, MutPattern.bindings, hneNm, and_false, ↓reduceIte,
                        Option.some.injEq, Prod.mk.injEq] at hselB
                      obtain ⟨rfl, rfl⟩ := hselB
                      exact False.elim (trapValE_impossible hbrB)
          · simp only [hi, ↓reduceIte] at htblDef
            subst htblDef
            simp only [List.nil_append, List.map_cons, List.map_nil, selectArm, MutPattern.map,
              MutPattern.bindings, Option.some.injEq, Prod.mk.injEq] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            exact False.elim (trapValE_impossible hbr)

/-! ### 3.2 `primE` Backward Lemma -/

private theorem primInfo_not_arr {op : IxCC.Lam.Prim} {fnName : String} {arity : Nat} {isBool : Bool}
    (h : primInfo op = .ok (fnName, arity, isBool)) : op.isArr = false := by
  cases op <;> simp [primInfo, throw, throwThe, MonadExceptOf.throw] at h <;> rfl

private theorem boolIndices_sound {cx : Cx} {trueIdx falseIdx : Nat}
    (h : cx.boolIndices = some (trueIdx, falseIdx)) :
    ∃ kTrue kFalse eTrue eFalse,
      cx.F.known.boolTrue = some kTrue ∧
      cx.F.known.boolFalse = some kFalse ∧
      cx.ctorEntry? kTrue = some (trueIdx, eTrue) ∧
      cx.ctorEntry? kFalse = some (falseIdx, eFalse) ∧
      eTrue.arity = 0 ∧ eFalse.arity = 0 := by
  unfold Cx.boolIndices at h
  cases ht : cx.F.known.boolTrue with
  | none => simp [ht] at h
  | some kTrue =>
    cases hf : cx.F.known.boolFalse with
    | none => simp [ht, hf] at h
    | some kFalse =>
      cases het : cx.ctorEntry? kTrue with
      | none => simp [ht, hf, het] at h
      | some pt =>
        rcases pt with ⟨it, et⟩
        cases hef : cx.ctorEntry? kFalse with
        | none => simp [ht, hf, hef] at h
        | some pf =>
          rcases pf with ⟨if_, ef⟩
          simp only [ht, hf, het, hef, bind, Option.bind] at h
          split at h
          · rename_i har
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [Bool.and_eq_true, beq_iff_eq] at har
            exact ⟨kTrue, kFalse, et, ef, rfl, rfl, het, hef, har.1, har.2⟩
          · cases h

private theorem ctorInfo_ofKey_of_entry {ctors : List IxCC.Lam.CtorInfo}
    {k : IxCC.Key.CtorKey} {idx : Nat} {e : IxCC.Lam.CtorInfo}
    (h : ctorEntry? ctors k = some (idx, e)) (har : e.arity = 0) :
    ∃ info : IxCC.Fir.CtorInfo,
      IxCC.Fir.CtorInfo.ofKey ctors k = some info ∧
      info.key = k ∧ info.arity = 0 ∧ info.fieldless = true := by
  have hfind := find?_of_ctorEntry? h
  let info : IxCC.Fir.CtorInfo :=
    { key := k, tag := e.tag, nobj := e.arity,
      fieldKinds := List.replicate e.arity IxCC.Own.Kind.shared }
  refine ⟨info, ?_, rfl,
    by simp [info, IxCC.Fir.CtorInfo.arity, har],
    by simp [info, IxCC.Fir.CtorInfo.fieldless, IxCC.Fir.CtorInfo.arity, har]⟩
  simp [IxCC.Fir.CtorInfo.ofKey, hfind, info]

private theorem argsE_singleton_ok {vm : VarMap} {a : IxCC.Fir.Arg} {es : List (MutExpr Nat)}
    (h : argsE vm [a] = .ok es) :
    ∃ ea, argE vm a = .ok ea ∧ es = [ea] := by
  simp only [argsE, List.mapM_cons, List.mapM_nil] at h
  obtain ⟨ea, hea, h1⟩ := Aiur.except_bind_ok.mp h
  obtain ⟨_, hnil, h2⟩ := Aiur.except_bind_ok.mp h1
  obtain rfl := Aiur.except_pure_ok.mp hnil
  obtain rfl := Aiur.except_pure_ok.mp h2
  exact ⟨ea, hea, rfl⟩

private theorem argsE_pair_ok {vm : VarMap} {a b : IxCC.Fir.Arg} {es : List (MutExpr Nat)}
    (h : argsE vm [a, b] = .ok es) :
    ∃ ea eb, argE vm a = .ok ea ∧ argE vm b = .ok eb ∧ es = [ea, eb] := by
  simp only [argsE, List.mapM_cons, List.mapM_nil] at h
  obtain ⟨ea, hea, h1⟩ := Aiur.except_bind_ok.mp h
  obtain ⟨es', hes', h2⟩ := Aiur.except_bind_ok.mp h1
  obtain rfl := Aiur.except_pure_ok.mp h2
  obtain ⟨eb, heb, rfl⟩ := argsE_singleton_ok (by simpa [argsE, List.mapM_cons, List.mapM_nil] using hes')
  exact ⟨ea, eb, hea, heb, rfl⟩

private theorem evalExpr_primE_backward
    {prog : MutProgram F} {cx : Cx}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv cx.F.ctors prog)
    {H : IxCC.Own.Heap false} {Γ : Ctx}
    {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env} {vm : VarMap}
    {φ : Nat → Option Nat} {locals : MutEnvironment F Nat}
    {op : IxCC.Lam.Prim} {args : List IxCC.Fir.Arg} {e : MutExpr Nat}
    {mvRes : MutSourceValue F} {heap heap' : MutHeap F} {ram ram' : MutRam F}
    (hden : ∀ x, Γ.avail x = true → ∃ v w, ρo.get? x = some v ∧ ρf.get? x = some w ∧
      IxCC.Own.Proof.Den H v w)
    (henv : ∀ x nm v, vm.lookup x = some nm → Γ.avail x = true → ρo.get? x = some v →
      ∃ pv mv, locals.find? (·.1 == nm) = some (nm, mv) ∧
        ValRel φ v pv ∧ EncVal cx.F.ctors pv mv)
    (hprim : primE cx vm op args = .ok e)
    (hav : ∀ y, IxCC.Fir.Arg.var y ∈ args → Γ.avail y = true)
    (hev : EvalExpr prog locals (e.map Nat.cast) (heap, ram) mvRes (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
    op.isArr = false ∧
    ∃ v w,
      IxCC.Fir.evalRhs cx.F ρf (.prim op args) = .ok w ∧
      IxCC.Own.Plain.evalRhs { ctors := cx.F.ctors, known := cx.F.known } ρo H (.prim op args) = .ok (v, H) ∧
      IxCC.Own.Proof.Den H v w ∧
      ValRel φ v (.imm v) ∧
      EncVal cx.F.ctors (.imm v) mvRes := by
  unfold primE at hprim
  obtain ⟨⟨fnName, arity, isBool⟩, hinfo, hrest1⟩ := Aiur.except_bind_ok.mp hprim
  have hnotArr : op.isArr = false := primInfo_not_arr hinfo
  by_cases hlen : (args.length == arity) = true
  · simp only [hlen, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hrest1
    obtain ⟨argEs, hargsE, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
    have hargsLen : args.length = arity := beq_iff_eq.mp hlen
    cases op with
    | natPred =>
      simp only [primInfo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hinfo
      obtain ⟨rfl, rfl, rfl⟩ := hinfo
      rcases args with _ | ⟨a, _ | _⟩
      · simp at hargsLen
      · obtain ⟨ea, hea, rfl⟩ := argsE_singleton_ok hargsE
        simp only [Except.ok.injEq] at hrest2
        subst hrest2
        simp only [MutExpr.map, MutPattern.map, pValN, valNE, varE, List.map_cons, List.map_nil] at hev
        cases hev with
        | matchValue hva hsel hbr =>
          obtain ⟨hmid, v, w, pv, hvo, hwf, hdv, hvr, henc⟩ :=
            evalExpr_argE_backward hden henv hea (fun y hy => hav y (hy ▸ List.mem_cons_self)) hva
          rw [hmid] at hbr
          cases henc with
          | ctor0 _ _ _ | ptr _ | erased =>
            simp only [selectArm, MutPattern.bindings] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            exact False.elim (trapValE_impossible hbr)
          | @nat n hn =>
            have hvEq : v = .lit (.nat n) := by
              cases v <;> simp [ValRel] at hvr; exact congrArg RVal.lit hvr.symm
            subst hvEq
            have hwEq : w = .lit (.nat n) := by
              simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
                Option.some.injEq] at hdv
              exact hdv.symm
            subst hwEq
            simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
              pure, List.append_nil] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            obtain ⟨vP, hcallP, rfl⟩ := evalExpr_construct1_inv hbr
            obtain ⟨vA, _, hvA, hfnP⟩ := evalExpr_call1_inv hcallP
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvA rfl
            obtain ⟨rfl, rfl, hpredLt, rfl, hsem⟩ := PrimSpec.p_pred_sound rt.hasPrims sc hn hfnP
            refine ⟨rfl, rfl, rfl, .lit (.nat (n - 1)), .lit (.nat (n - 1)), ?_, ?_,
              IxCC.Own.Proof.den_lit H _, rfl, .nat hpredLt⟩
            · simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, hwf, IxCC.Fir.primResult,
                IxCC.Fir.natArgs, hsem]
            · rw [IxCC.Own.Plain.evalRhs_of_not_arr _ _ _ (r := .prim .natPred [a]) rfl]
              simp [IxCC.Own.evalRhs, IxCC.Own.evalArgs, hvo, IxCC.Own.primResult,
                IxCC.Own.natArgs, hsem, IxCC.Sem.Result.map]
      · simp at hargsLen
    | natAdd | natSub | natMul | natDiv | natMod =>
      all_goals
        simp only [primInfo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hinfo
        obtain ⟨rfl, rfl, rfl⟩ := hinfo
        rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
        · simp at hargsLen
        · simp at hargsLen
        · obtain ⟨ea, eb, hea, heb, rfl⟩ := argsE_pair_ok hargsE
          simp only [Except.ok.injEq] at hrest2
          subst hrest2
          simp only [MutExpr.map, MutPattern.map, pValN, valNE, varE, List.map_cons, List.map_nil] at hev
          cases hev with
          | matchValue htup hsel hbr =>
            cases htup with
            | tuple hta =>
              cases hta with
              | cons ha' htb =>
                cases htb with
                | cons hb' hnil' =>
                  cases hnil'
                  obtain ⟨rfl, va, wa, pva, hvao, hwaf, hdva, hvra, henca⟩ :=
                    evalExpr_argE_backward hden henv hea (fun y hy => hav y (hy ▸ List.mem_cons_self)) ha'
                  obtain ⟨rfl, vb, wb, pvb, hvbo, hwbf, hdvb, hvrb, hencb⟩ :=
                    evalExpr_argE_backward hden henv heb
                      (fun y hy => hav y (List.mem_cons_of_mem _ (hy ▸ List.mem_cons_self))) hb'
                  cases henca with
                  | ctor0 _ _ _ | ptr _ | erased =>
                    simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                      Option.bind] at hsel
                    obtain ⟨rfl, rfl⟩ := hsel
                    exact False.elim (trapValE_impossible hbr)
                  | @nat na hna =>
                    cases hencb with
                    | ctor0 _ _ _ | ptr _ | erased =>
                      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                        Option.bind, pure, List.append_nil] at hsel
                      obtain ⟨rfl, rfl⟩ := hsel
                      exact False.elim (trapValE_impossible hbr)
                    | @nat nb hnb =>
                      have hvaEq : va = .lit (.nat na) := by
                        cases va <;> simp [ValRel] at hvra; exact congrArg RVal.lit hvra.symm
                      have hvbEq : vb = .lit (.nat nb) := by
                        cases vb <;> simp [ValRel] at hvrb; exact congrArg RVal.lit hvrb.symm
                      subst hvaEq hvbEq
                      have hwaEq : wa = .lit (.nat na) := by
                        simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
                          Option.some.injEq] at hdva; exact hdva.symm
                      have hwbEq : wb = .lit (.nat nb) := by
                        simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
                          Option.some.injEq] at hdvb; exact hdvb.symm
                      subst hwaEq hwbEq
                      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                        Option.bind, pure, List.append_nil] at hsel
                      obtain ⟨rfl, rfl⟩ := hsel
                      obtain ⟨vRes, hcallOp, rfl⟩ := evalExpr_construct1_inv hbr
                      obtain ⟨vA, vB, _, _, hvA, hvB, hfnOp⟩ := evalExpr_call2_inv hcallOp
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvA rfl
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvB rfl
                      first
                        | obtain ⟨rfl, rfl, hmLt, rfl, hsem⟩ :=
                            PrimSpec.p_add_sound rt.hasPrims sc hna hnb hfnOp
                        | obtain ⟨rfl, rfl, hmLt, rfl, hsem⟩ :=
                            PrimSpec.p_sub_sound rt.hasPrims sc hna hnb hfnOp
                        | obtain ⟨rfl, rfl, hmLt, rfl, hsem⟩ :=
                            PrimSpec.p_mul_sound rt.hasPrims sc hna hnb hfnOp
                        | obtain ⟨rfl, rfl, hmLt, rfl, hsem⟩ :=
                            PrimSpec.p_div_sound rt.hasPrims sc hna hnb hfnOp
                        | obtain ⟨rfl, rfl, hmLt, rfl, hsem⟩ :=
                            PrimSpec.p_mod_sound rt.hasPrims sc hna hnb hfnOp
                      refine ⟨rfl, rfl, rfl, .lit (.nat _), .lit (.nat _), ?_, ?_,
                        IxCC.Own.Proof.den_lit H _, rfl, .nat hmLt⟩
                      · simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, hwaf, hwbf, IxCC.Fir.primResult,
                          IxCC.Fir.natArgs, hsem]
                      · rw [IxCC.Own.Plain.evalRhs_of_not_arr _ _ _ (r := .prim _ [a, b]) rfl]
                        simp [IxCC.Own.evalRhs, IxCC.Own.evalArgs, hvao, hvbo, IxCC.Own.primResult,
                          IxCC.Own.natArgs, hsem, IxCC.Sem.Result.map]
        · simp at hargsLen
    | natBeq | natBle | natBlt =>
      all_goals
        simp only [primInfo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hinfo
        obtain ⟨rfl, rfl, rfl⟩ := hinfo
        rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
        · simp at hargsLen
        · simp at hargsLen
        · obtain ⟨ea, eb, hea, heb, rfl⟩ := argsE_pair_ok hargsE
          cases hbi : cx.boolIndices with
          | none => simp [hbi, throw, throwThe, MonadExceptOf.throw] at hrest2
          | some pidx =>
            rcases pidx with ⟨trueIdx, falseIdx⟩
            simp only [hbi, Except.ok.injEq] at hrest2
            subst hrest2
            obtain ⟨kTrue, kFalse, eTrue, eFalse, hkT, hkF, hceT, hceF, haT, haF⟩ :=
              boolIndices_sound hbi
            simp only [MutExpr.map, MutPattern.map, pValN, valC0E, litE, varE,
              List.map_cons, List.map_nil] at hev
            cases hev with
            | matchValue htup hsel hbr =>
              cases htup with
              | tuple hta =>
                cases hta with
                | cons ha' htb =>
                  cases htb with
                  | cons hb' hnil' =>
                    cases hnil'
                    obtain ⟨rfl, va, wa, pva, hvao, hwaf, hdva, hvra, henca⟩ :=
                      evalExpr_argE_backward hden henv hea
                        (fun y hy => hav y (hy ▸ List.mem_cons_self)) ha'
                    obtain ⟨rfl, vb, wb, pvb, hvbo, hwbf, hdvb, hvrb, hencb⟩ :=
                      evalExpr_argE_backward hden henv heb
                        (fun y hy => hav y (List.mem_cons_of_mem _ (hy ▸ List.mem_cons_self))) hb'
                    cases henca with
                    | ctor0 _ _ _ | ptr _ | erased =>
                      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                        Option.bind] at hsel
                      obtain ⟨rfl, rfl⟩ := hsel
                      exact False.elim (trapValE_impossible hbr)
                    | @nat na hna =>
                      cases hencb with
                      | ctor0 _ _ _ | ptr _ | erased =>
                        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                          Option.bind, pure, List.append_nil] at hsel
                        obtain ⟨rfl, rfl⟩ := hsel
                        exact False.elim (trapValE_impossible hbr)
                      | @nat nb hnb =>
                        have hvaEq : va = .lit (.nat na) := by
                          cases va <;> simp [ValRel] at hvra; exact congrArg RVal.lit hvra.symm
                        have hvbEq : vb = .lit (.nat nb) := by
                          cases vb <;> simp [ValRel] at hvrb; exact congrArg RVal.lit hvrb.symm
                        subst hvaEq hvbEq
                        have hwaEq : wa = .lit (.nat na) := by
                          simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
                            Option.some.injEq] at hdva; exact hdva.symm
                        have hwbEq : wb = .lit (.nat nb) := by
                          simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
                            Option.some.injEq] at hdvb; exact hdvb.symm
                        subst hwaEq hwbEq
                        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                          Option.bind, pure, List.append_nil] at hsel
                        obtain ⟨rfl, rfl⟩ := hsel
                        cases hbr with
                        | matchValue hcallOp hselB hbrB =>
                          obtain ⟨vA, vB, _, _, hvA, hvB, hfnOp⟩ := evalExpr_call2_inv hcallOp
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvA rfl
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvB rfl
                          first
                            | (obtain ⟨rfl, rfl, _, rfl, hsem⟩ :=
                                PrimSpec.p_beq_sound rt.hasPrims sc hna hnb hfnOp
                               generalize hresBool : (na == nb) = resB at hselB hsem)
                            | (obtain ⟨rfl, rfl, _, rfl, hsem⟩ :=
                                PrimSpec.p_ble_sound rt.hasPrims sc hna hnb hfnOp
                               generalize hresBool : decide (na ≤ nb) = resB at hselB hsem)
                            | (obtain ⟨rfl, rfl, _, rfl, hsem⟩ :=
                                PrimSpec.p_blt_sound rt.hasPrims sc hna hnb hfnOp
                               generalize hresBool : decide (na < nb) = resB at hselB hsem)
                          cases resB with
                          | false =>
                            simp only [PrimSpec.boolToNat, Bool.false_eq_true, ↓reduceIte,
                              selectArm, MutPattern.bindings] at hselB
                            obtain ⟨rfl, rfl⟩ := hselB
                            obtain ⟨vIdx, hvIdx, rfl⟩ := evalExpr_construct1_inv hbrB
                            obtain ⟨rfl, hfin⟩ := evalExpr_literal_inv hvIdx
                            cases hfin
                            obtain ⟨infoF, hofF, hkeyF, harF, hflF⟩ := ctorInfo_ofKey_of_entry hceF haF
                            refine ⟨rfl, rfl, rfl, .ctor0 infoF, .ctor infoF [], ?_, ?_,
                              IxCC.Own.Proof.den_ctor0 H _, rfl,
                              .ctor0 (hkeyF ▸ hceF) haF hflF⟩
                            · simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, hwaf, hwbf,
                                IxCC.Fir.primResult, IxCC.Fir.natArgs,
                                hsem, IxCC.Fir.boolVal, hkF, IxCC.Fir.Program.ctorInfo?,
                                hofF, IxCC.Sem.Result.ofOption]
                            · rw [IxCC.Own.Plain.evalRhs_of_not_arr _ _ _ (r := .prim _ [a, b]) rfl]
                              simp [IxCC.Own.evalRhs, IxCC.Own.evalArgs, hvao, hvbo,
                                IxCC.Own.primResult, IxCC.Own.natArgs, hsem,
                                IxCC.Own.ctor0Of, hkF, hofF, hflF, IxCC.Sem.Result.ofOption,
                                IxCC.Sem.Result.map]
                          | true =>
                            have h01 : ((0 : Nat) : F) ≠ ((1 : Nat) : F) := by simp
                            simp only [PrimSpec.boolToNat, selectArm, MutPattern.bindings,
                              h01, ↓reduceIte] at hselB
                            obtain ⟨rfl, rfl⟩ := hselB
                            obtain ⟨vIdx, hvIdx, rfl⟩ := evalExpr_construct1_inv hbrB
                            obtain ⟨rfl, hfin⟩ := evalExpr_literal_inv hvIdx
                            cases hfin
                            obtain ⟨infoT, hofT, hkeyT, harT, hflT⟩ := ctorInfo_ofKey_of_entry hceT haT
                            refine ⟨rfl, rfl, rfl, .ctor0 infoT, .ctor infoT [], ?_, ?_,
                              IxCC.Own.Proof.den_ctor0 H _, rfl,
                              .ctor0 (hkeyT ▸ hceT) haT hflT⟩
                            · simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, hwaf, hwbf,
                                IxCC.Fir.primResult, IxCC.Fir.natArgs,
                                hsem, IxCC.Fir.boolVal, hkT, IxCC.Fir.Program.ctorInfo?,
                                hofT, IxCC.Sem.Result.ofOption]
                            · rw [IxCC.Own.Plain.evalRhs_of_not_arr _ _ _ (r := .prim _ [a, b]) rfl]
                              simp [IxCC.Own.evalRhs, IxCC.Own.evalArgs, hvao, hvbo,
                                IxCC.Own.primResult, IxCC.Own.natArgs, hsem,
                                IxCC.Own.ctor0Of, hkT, hofT, hflT, IxCC.Sem.Result.ofOption,
                                IxCC.Sem.Result.map]
        · simp at hargsLen
    | _ => simp [primInfo, throw, throwThe, MonadExceptOf.throw] at hinfo
  · simp [hlen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest1

/-! ### 3.3 `resetE` Backward Lemma -/

private theorem filterMap_map_deadDecs (xs : List (String × Option IxCC.Fir.Var)) :
    (xs.filterMap fun (fnm, opt) =>
      if opt.isNone then some (MutExpr.call rtRcDecName [varE flParamName, varE fnm]) else none) =
    ((xs.filterMap fun (fnm, opt) => if opt.isNone then some fnm else none).map
      fun nm => MutExpr.call rtRcDecName [varE flParamName, varE nm]) := by
  induction xs with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨fnm, opt⟩
    cases opt with
    | none => simp only [List.filterMap_cons, Option.isNone_none, ↓reduceIte, List.map_cons, ih]
    | some _ => simp only [List.filterMap_cons, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, ih]

private theorem filterMap_map_liveIncs (xs : List (String × Option IxCC.Fir.Var)) :
    (xs.filterMap fun (fnm, opt) =>
      if opt.isSome then some (MutExpr.call rtRcIncName [varE fnm, litE 1]) else none) =
    ((xs.filterMap fun (fnm, opt) => if opt.isSome then some fnm else none).map
      fun nm => MutExpr.call rtRcIncName [varE nm, litE 1]) := by
  induction xs with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨fnm, opt⟩
    cases opt with
    | none => simp only [List.filterMap_cons, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ih]
    | some _ => simp only [List.filterMap_cons, Option.isSome_some, ↓reduceIte, List.map_cons, ih]

omit [DecidableEq F] in
private theorem filterMap_dead_names_forall₂
    {ctors : List IxCC.Lam.CtorInfo} {locals : MutEnvironment F Nat} :
    ∀ (off : Nat) (fields : List (Option IxCC.Fir.Var)) (pvs : List PhysVal) (mask : Nat),
      (∀ j, Nat.testBit mask (off + j) = match fields[j]? with | some (some _) => true | _ => false) →
      (hlen : pvs.length = fields.length) →
      (∀ j (hj : j < fields.length),
        ∃ mv, locals.find? (·.1 == fieldPatName (off + j)) = some (fieldPatName (off + j), mv) ∧
          EncVal ctors (pvs[j]'(hlen.symm ▸ hj)) mv) →
      List.Forall₂
        (fun nm pv => ∃ mv, locals.find? (·.1 == nm) = some (nm, mv) ∧ EncVal ctors pv mv)
        ((((List.range fields.length).map fun j => fieldPatName (off + j)).zip fields).filterMap
          fun (fnm, opt) => if opt.isNone then some fnm else none)
        ((pvs.zipIdx off).filterMap fun (u, j) => if !Nat.testBit mask j then some u else none)
  | _, [], [], _, _, _, _ => .nil
  | _, [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _, _ :: _, [], _, _, hlen, _ => by simp at hlen
  | off, opt :: rest, pv :: pvs, mask, hbit, hlen, hlu => by
    have hlen' : pvs.length = rest.length := by simpa using hlen
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def, Nat.add_zero, List.zip_cons_cons, List.filterMap_cons,
      List.zipIdx_cons]
    have hmap : ((List.range rest.length).map fun x => fieldPatName (off + (x + 1))) =
        ((List.range rest.length).map fun j => fieldPatName (off + 1 + j)) := by
      apply List.map_congr_left; intro x _; congr 1; omega
    rw [hmap]
    have hbit0 := hbit 0
    simp only [Nat.add_zero, List.getElem?_cons_zero] at hbit0
    have hbitRest : ∀ j, Nat.testBit mask (off + 1 + j) =
        match rest[j]? with | some (some _) => true | _ => false := by
      intro j
      have hb := hbit (j + 1)
      have he : off + (j + 1) = off + 1 + j := by omega
      rw [he] at hb
      simpa using hb
    have hluRest : ∀ j (hj : j < rest.length),
        ∃ mv, locals.find? (·.1 == fieldPatName (off + 1 + j)) =
          some (fieldPatName (off + 1 + j), mv) ∧
          EncVal ctors (pvs[j]'(hlen'.symm ▸ hj)) mv := by
      intro j hj
      have h0 := hlu (j + 1) (by simp; omega)
      have he : off + (j + 1) = off + 1 + j := by omega
      rw [he] at h0
      simpa using h0
    have ih := filterMap_dead_names_forall₂ (off + 1) rest pvs mask hbitRest hlen' hluRest
    cases opt with
    | none =>
      simp only [Option.isNone_none, ↓reduceIte, hbit0, Bool.not_false]
      exact .cons (by simpa using hlu 0 (by simp)) ih
    | some _ =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hbit0, Bool.not_true]
      exact ih

omit [DecidableEq F] in
private theorem filterMap_live_names_forall₂
    {ctors : List IxCC.Lam.CtorInfo} {locals : MutEnvironment F Nat} :
    ∀ (off : Nat) (fields : List (Option IxCC.Fir.Var)) (pvs : List PhysVal) (mask : Nat),
      (∀ j, Nat.testBit mask (off + j) = match fields[j]? with | some (some _) => true | _ => false) →
      (hlen : pvs.length = fields.length) →
      (∀ j (hj : j < fields.length),
        ∃ mv, locals.find? (·.1 == fieldPatName (off + j)) = some (fieldPatName (off + j), mv) ∧
          EncVal ctors (pvs[j]'(hlen.symm ▸ hj)) mv) →
      List.Forall₂
        (fun nm pv => ∃ mv, locals.find? (·.1 == nm) = some (nm, mv) ∧ EncVal ctors pv mv)
        ((((List.range fields.length).map fun j => fieldPatName (off + j)).zip fields).filterMap
          fun (fnm, opt) => if opt.isSome then some fnm else none)
        ((pvs.zipIdx off).filterMap fun (u, j) => if Nat.testBit mask j then some u else none)
  | _, [], [], _, _, _, _ => .nil
  | _, [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _, _ :: _, [], _, _, hlen, _ => by simp at hlen
  | off, opt :: rest, pv :: pvs, mask, hbit, hlen, hlu => by
    have hlen' : pvs.length = rest.length := by simpa using hlen
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def, Nat.add_zero, List.zip_cons_cons, List.filterMap_cons,
      List.zipIdx_cons]
    have hmap : ((List.range rest.length).map fun x => fieldPatName (off + (x + 1))) =
        ((List.range rest.length).map fun j => fieldPatName (off + 1 + j)) := by
      apply List.map_congr_left; intro x _; congr 1; omega
    rw [hmap]
    have hbit0 := hbit 0
    simp only [Nat.add_zero, List.getElem?_cons_zero] at hbit0
    have hbitRest : ∀ j, Nat.testBit mask (off + 1 + j) =
        match rest[j]? with | some (some _) => true | _ => false := by
      intro j
      have hb := hbit (j + 1)
      have he : off + (j + 1) = off + 1 + j := by omega
      rw [he] at hb
      simpa using hb
    have hluRest : ∀ j (hj : j < rest.length),
        ∃ mv, locals.find? (·.1 == fieldPatName (off + 1 + j)) =
          some (fieldPatName (off + 1 + j), mv) ∧
          EncVal ctors (pvs[j]'(hlen'.symm ▸ hj)) mv := by
      intro j hj
      have h0 := hlu (j + 1) (by simp; omega)
      have he : off + (j + 1) = off + 1 + j := by omega
      rw [he] at h0
      simpa using h0
    have ih := filterMap_live_names_forall₂ (off + 1) rest pvs mask hbitRest hlen' hluRest
    cases opt with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hbit0]
      exact ih
    | some _ =>
      simp only [Option.isSome_some, ↓reduceIte, hbit0]
      exact .cons (by simpa using hlu 0 (by simp)) ih

omit [Field F] [DecidableEq F] in
private theorem lookup_fieldPat_zip_append
    {rest : MutEnvironment F Nat} {n : Nat} {fvs : List (MutSourceValue F)}
    (hlen : fvs.length = n) {j : Nat} (hj : j < n) :
    ((fieldPatNames n).zip fvs ++ rest).find? (·.1 == fieldPatName j) =
      some (fieldPatName j, fvs[j]'(hlen.symm ▸ hj)) := by
  have h := lookup_zip_append_getElem (rest := rest) (vs := fvs) (fieldPatNames_nodup n)
    (by simp [fieldPatNames, hlen]) j (by simp [fieldPatNames, hj])
  simpa [fieldPatNames] using h

omit [Field F] [DecidableEq F] in
private theorem fieldPat_zip_not_mem_fl {n : Nat} {fvs : List (MutSourceValue F)} :
    ∀ q ∈ (fieldPatNames n).zip fvs, q.1 ≠ flParamName := by
  intro q hq
  have hm := (List.of_mem_zip hq).1
  simp only [fieldPatNames, List.mem_map] at hm
  obtain ⟨j, _, hj⟩ := hm
  rw [← hj]
  exact fieldPatName_ne_fl j

omit [Field F] [DecidableEq F] in
private theorem fieldPat_zip_not_mem_p {n : Nat} {fvs : List (MutSourceValue F)} :
    ∀ q ∈ (fieldPatNames n).zip fvs, q.1 ≠ "_p" := by
  intro q hq
  have hm := (List.of_mem_zip hq).1
  simp only [fieldPatNames, List.mem_map] at hm
  obtain ⟨j, _, hj⟩ := hm
  rw [← hj]
  intro he
  have h := congrArg String.toList he
  simp [fieldPatName] at h

omit [Field F] in
private theorem bindingsList_map_bind_local :
    ∀ {nms : List String} {vs : List (MutSourceValue F)},
      nms.length = vs.length →
      MutPattern.bindingsList (nms.map (MutPattern.bind : String → MutPattern F)) vs =
        some (nms.zip vs)
  | [], [], _ => by simp [MutPattern.bindingsList]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | nm :: nms, v :: vs, h => by
    simp only [List.map_cons, MutPattern.bindingsList, MutPattern.bindings,
      bind, Option.bind, pure]
    rw [bindingsList_map_bind_local (by simpa using h)]
    rfl

/-- Backward lemma for `resetE` matching `evalResetMask` with explicit submap preservation for
`AddrPreserved`, `EnvRel`, and `SlotEnvRel`. -/
private theorem evalExpr_resetE_backward
    {prog : MutProgram F} {cx : Cx}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv cx.F.ctors prog)
    {H H' : IxCC.Own.Heap false} {st : PhysState} {φ : Nat → Option Nat} {fl : List Nat}
    {ext : Nat → Nat} {rest : List RVal}
    {ρo : IxCC.Own.Env} {locals : MutEnvironment F Nat} {nx : String}
    {x : IxCC.Fir.Var} {ctor : IxCC.Fir.CtorInfo} {fields : List (Option IxCC.Fir.Var)}
    {uniq : Bool} {re : MutExpr Nat}
    {vx sv : RVal} {pv : PhysVal} {mv mvSlot : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F}
    (hsim : SimHeap H st φ fl) (hram : RamRel cx.F.ctors st ram)
    (hflLoc : locals.find? (·.1 == flParamName) = some (flParamName, flPtr))
    (hloc : locals.find? (·.1 == nx) = some (nx, mv))
    (hx : ρo.get? x = some vx)
    (hvr : ValRel φ vx pv) (henc : EncVal cx.F.ctors pv mv)
    (hbal : Balance H ext (vx :: rest))
    (hresetE : resetE cx nx ctor fields uniq = .ok re)
    (hevalReset : evalResetMask ρo H x ctor (fieldsMask fields) uniq = .ok (sv, H'))
    (hev : EvalExpr prog locals (re.map Nat.cast) (heap, ram) mvSlot (heap', ram')) :
    heap' = heap ∧
    ∃ opt st' φ' fl',
      mvSlot = encOptCell opt ∧
      SimHeap H' st' φ' fl' ∧
      RamRel cx.F.ctors st' ram' ∧
      SlotRel φ' sv opt ∧
      (∀ k a, k < H.size → φ' k = some a → φ k = some a) := by
  unfold resetE at hresetE
  cases hce : cx.ctorEntry? ctor.key with
  | none => simp [hce, throw, throwThe, MonadExceptOf.throw] at hresetE
  | some q =>
    rcases q with ⟨idx, entry⟩
    simp only [hce] at hresetE
    by_cases hcond : (entry.arity > 0 && ctor.arity == entry.arity && fields.length == entry.arity) = true
    · simp only [hcond, ↓reduceIte, pure, Except.pure] at hresetE
      have hArityPos : entry.arity > 0 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond; exact hcond.1.1
      have hCtorArity : ctor.arity = entry.arity := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond; exact hcond.1.2
      have hFieldsLen : fields.length = entry.arity := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond; exact hcond.2
      have hnotFl : ctor.fieldless = false := by
        simp [IxCC.Fir.CtorInfo.fieldless]; omega
      have hshellEnc : EncBody (F := F) cx.F.ctors (physResetShell ctor)
          (.construct objBodyEnumName (bodyCtorName idx)
            (List.replicate entry.arity (.construct valEnumName "E" []))) := by
        have h := encBody_physResetShell (F := F) hce hArityPos hCtorArity
        simpa [hCtorArity] using h
      have hmapShell :
          ((bodyCtorE idx (List.replicate entry.arity (valEE : MutExpr Nat))).map (Nat.cast : Nat → F)) =
          .construct objBodyEnumName (bodyCtorName idx)
            (List.replicate entry.arity (.construct valEnumName "E" [])) := by
        simp [bodyCtorE, valEE, MutExpr.map, List.map_replicate]
      -- Shared proof for the unique `rc = 1` branch body
      have honUnique : ∀ {l a : Nat} {b : IxCC.Own.Body} {pb : PhysBody}
          {fieldVals : List (MutSourceValue F)} {locBase : MutEnvironment F Nat},
          vx = .loc l →
          φ l = some a →
          H.cell? l = some (.live 1 .dyn b) →
          st.cells[a]? = some (.live 1 pb) →
          BodyRel φ b pb →
          pb.fields.length = entry.arity →
          List.Forall₂ (EncVal cx.F.ctors) pb.fields fieldVals →
          locBase.find? (·.1 == flParamName) = some (flParamName, flPtr) →
          locBase.find? (·.1 == "_p") = some ("_p", cellPtr a) →
          EvalExpr prog ((fieldPatNames entry.arity).zip fieldVals ++ locBase)
            ((seqE (.write (varE "_p") (cellLiveE (litE 1) (bodyCtorE idx (List.replicate entry.arity valEE))))
              (seqExprs (((fieldPatNames entry.arity).zip fields).filterMap fun (fnm, opt) =>
                if opt.isNone then some (.call rtRcDecName [varE flParamName, varE fnm]) else none)
                (optSomeE (varE "_p")))).map Nat.cast)
            (heap, ram) mvSlot (heap', ram') →
          heap' = heap ∧
          ∃ opt st' φ' fl',
            mvSlot = encOptCell opt ∧ SimHeap H' st' φ' fl' ∧ RamRel cx.F.ctors st' ram' ∧
            SlotRel φ' sv opt ∧ (∀ k x, k < H.size → φ' k = some x → φ k = some x) := by
        intro l a b pb fieldVals locBase hvxEq hφl hcl hstCell hbodyRel hpbLen hfvEnc hflBase hpBase hbodyEv
        subst hvxEq
        have hfvLen : fieldVals.length = entry.arity := hfvEnc.length_eq.symm.trans hpbLen
        simp only [seqE, MutExpr.map, MutPattern.map] at hbodyEv
        obtain ⟨_, midW, hwrite, hdeadSeq⟩ := evalExpr_seq_inv hbodyEv
        obtain ⟨pCellW, vCellW, _, _, ram1, hpCellW, hvCellW, hwOk, _, hmidW⟩ :=
          evalExpr_write_inv hwrite
        have hpLu : ((fieldPatNames entry.arity).zip fieldVals ++ locBase).find? (·.1 == "_p") =
            some ("_p", cellPtr a) := by
          rw [find?_append_of_not_mem fieldPat_zip_not_mem_p]; exact hpBase
        have hflLu : ((fieldPatNames entry.arity).zip fieldVals ++ locBase).find? (·.1 == flParamName) =
            some (flParamName, flPtr) := by
          rw [find?_append_of_not_mem fieldPat_zip_not_mem_fl]; exact hflBase
        simp only [varE, MutExpr.map] at hpCellW
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCellW hpLu
        simp only [cellLiveE, litE, MutExpr.map, List.map_cons, List.map_nil] at hvCellW
        obtain ⟨v1, vSh, _, hv1, hvSh, rfl⟩ := evalExpr_construct2_inv hvCellW
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
        rw [hmapShell] at hvSh
        have hshVal : ∀ {m : Nat} {vs : List (MutSourceValue F)} {s₁ s₂ : MutStore F},
            EvalArgs prog ((fieldPatNames entry.arity).zip fieldVals ++ locBase)
              (List.replicate m (.construct valEnumName "E" [])) s₁ vs s₂ →
            s₂ = s₁ ∧ vs = List.replicate m (.construct valEnumName "E" []) := by
          intro m
          induction m with
          | zero => intro vs s₁ s₂ h; cases h; exact ⟨rfl, rfl⟩
          | succ m ih =>
            intro vs s₁ s₂ h
            cases h with
            | cons hhd htl =>
              obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv hhd
              obtain ⟨rfl, rfl⟩ := ih htl
              exact ⟨rfl, rfl⟩
        cases hvSh with
        | construct hshArgs =>
          obtain ⟨rfl, rfl⟩ := hshVal hshArgs
          obtain ⟨_, _, _, hpCellWEq, _, _, _, rfl⟩ := writeRam_ok hwOk
          simp only [cellPtr, MutValue.mutPtr.injEq] at hpCellWEq
          obtain ⟨rfl, rfl⟩ := hpCellWEq
          let st₁ := st.reuseInPlace a (physResetShell ctor)
          have hram₁ : RamRel cx.F.ctors st₁
              (ram.set (a + 1) (.construct cellEnumName "Live"
                [.field ((1 : Nat) : F),
                 .construct objBodyEnumName (bodyCtorName idx)
                   (List.replicate entry.arity (.construct valEnumName "E" []))])) :=
            ramRel_reuseInPlace hram hshellEnc
          rw [hmidW] at hdeadSeq
          rw [filterMap_map_deadDecs] at hdeadSeq
          let pDeadFields := (pb.fields.zipIdx 0).filterMap fun (u, j) =>
            if !Nat.testBit (fieldsMask fields) j then some u else none
          have hdeadFor : List.Forall₂
              (fun nm pv' => ∃ mv', ((fieldPatNames entry.arity).zip fieldVals ++ locBase).find?
                (·.1 == nm) = some (nm, mv') ∧ EncVal cx.F.ctors pv' mv')
              (((fieldPatNames entry.arity).zip fields).filterMap fun (fnm, opt) =>
                if opt.isNone then some fnm else none)
              pDeadFields := by
            have h := filterMap_dead_names_forall₂ (ctors := cx.F.ctors)
              (locals := (fieldPatNames entry.arity).zip fieldVals ++ locBase)
              0 fields pb.fields (fieldsMask fields)
              (fun j => by
                rw [Nat.zero_add, fieldsMask_testBit]
                cases fields[j]? with
                | none => rfl
                | some o => cases o <;> rfl)
              (hpbLen.trans hFieldsLen.symm)
              (fun j hj => by
                have hjE : j < entry.arity := hFieldsLen ▸ hj
                refine ⟨fieldVals[j]'(hfvLen.symm ▸ hjE),
                  by simpa [Nat.zero_add] using lookup_fieldPat_zip_append hfvLen hjE,
                  Forall₂_getElem? hfvEnc (hpbLen.symm ▸ hjE)⟩)
            rw [hFieldsLen] at h
            simpa only [fieldPatNames, Nat.zero_add] using h
          obtain ⟨fuelDec, st₂, ram₂, hdecPhys, hram₂, hoptEv⟩ :=
            rt_rc_dec_list_spec sc rt hdeadSeq hflLu hram₁ hdeadFor
          simp only [optSomeE, varE, MutExpr.map, List.map_cons, List.map_nil] at hoptEv
          obtain ⟨vP', hvP', rfl⟩ := evalExpr_construct1_inv hoptEv
          obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hvP' hpLu
          cases hfin
          -- Match with HeapModel's `simHeap_reuseInPlace` + `simHeap_dropAll`
          let deadFields := (b.fields.zipIdx 0).filterMap fun (u, j) =>
            if !Nat.testBit (fieldsMask fields) j then some u else none
          let liveFields := (b.fields.zipIdx 0).filterMap fun (u, j) =>
            if Nat.testBit (fieldsMask fields) j then some u else none
          let φ₁ := Function.update (Function.update φ l none) H.size (some a)
          obtain ⟨H₁, hreuse, hsim₁, _, _⟩ :=
            simHeap_reuseInPlace hsim hcl hbal hφl (bodyRel_resetShell φ₁ ctor)
          have hmassEq : ∀ k, refsIn k (b.fields ++ rest) =
              refsIn k ((resetShell ctor).fields ++ (b.fields ++ rest)) := by
            intro k
            rw [refsIn_append, refsIn_append, refsIn_imms k (resetShell_fields_imm ctor),
              Nat.zero_add, refsIn_append]
          obtain ⟨H₁', hreuse', hb₁⟩ := reuseCell_balance hcl hbal hmassEq
          rw [hreuse] at hreuse'
          simp only [Option.some.injEq, Prod.mk.injEq] at hreuse'
          obtain ⟨_, rfl⟩ := hreuse'
          have hbDead : Balance H₁ (fun k => ext k + refsIn k (.loc H.size :: (liveFields ++ rest)))
              deadFields := by
            intro k
            have h1 := hb₁ k
            have hpart := refsIn_filterMap_zipIdx_partition k (fun j => Nat.testBit (fieldsMask fields) j)
              b.fields 0
            simp only [refsIn, refsIn_append] at h1 ⊢
            have hpart' : refsIn k liveFields + refsIn k deadFields = refsIn k b.fields := hpart
            omega
          obtain ⟨_, _, _, hrefsFields, _, _, hrefsFresh⟩ := reuse_exclusive hcl hbal
          have hnoL : RVal.loc l ∉ b.fields := refsIn_eq_zero hrefsFields
          have hnoS : RVal.loc H.size ∉ b.fields := refsIn_eq_zero hrefsFresh
          have hforDead : List.Forall₂ (ValRel φ₁) deadFields pDeadFields :=
            ValRel.list_of_agree
              (forall₂_filterMap_zipIdx hbodyRel.2 (fun j => !Nat.testBit (fieldsMask fields) j) 0)
              fun k hk => by
                have hm := mem_of_mem_filterMap_zipIdx (xs := b.fields)
                  (p := fun j => !Nat.testBit (fieldsMask fields) j) (k := 0) hk
                have hks : k ≠ H.size := fun h => hnoS (h ▸ hm)
                have hkl : k ≠ l := fun h => hnoL (h ▸ hm)
                dsimp only [φ₁]
                rw [Function.update_of_ne hks, Function.update_of_ne hkl]
          let fuelMax := max fuelDec (decFuel H₁ deadFields)
          obtain ⟨H₂, st₂', φ₂, fl₂, hdrop, hdecPhys', hsim₂, hb₂ext, _, hsub₂, _, _, _⟩ :=
            simHeap_dropAll H₁ deadFields hsim₁ hbDead hforDead (Nat.le_max_right _ _)
          have hdecEq : st₁.rcDecList fuelMax pDeadFields = some st₂ :=
            rcDecList_fuel_mono hdecPhys (Nat.le_max_left _ _)
          rw [hdecEq, Option.some.injEq] at hdecPhys'
          subst hdecPhys'
          simp only [evalResetMask, hnotFl, Bool.false_eq_true, ↓reduceIte, hx, hcl, hreuse] at hevalReset
          change IxCC.Sem.Result.ofOption ((dropAll H₁ deadFields).map (RVal.loc H.size, ·)) =
            IxCC.Sem.Result.ok (sv, H') at hevalReset
          rw [hdrop] at hevalReset
          simp only [Option.map_some, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq,
            Prod.mk.injEq] at hevalReset
          obtain ⟨rfl, rfl⟩ := hevalReset
          have hslotLive : 0 < dynCount H₂ H.size := by
            have h2 := hb₂ext H.size
            simp only [refsIn, ↓reduceIte] at h2; omega
          have hslotVal : ValRel φ₂ (.loc H.size) (.ptr a) :=
            hsim₂.valRel_of_submap hsub₂ (v := .loc H.size) (pv := .ptr a)
              (by simp only [ValRel, Function.update_self])
              (fun _ he => by cases he; exact hslotLive)
          have hslotRel : SlotRel φ₂ (.loc H.size) (some a) := hslotVal
          refine ⟨rfl, some a, st₂, φ₂, fl₂, rfl, hsim₂, hram₂, hslotRel, ?_⟩
          intro k x hlt hkx
          have h1 : φ₁ k = some x := hsub₂ k x hkx
          have hneS : k ≠ H.size := Nat.ne_of_lt hlt
          rw [show φ₁ k = Function.update (Function.update φ l none) H.size (some a) k from rfl,
            Function.update_of_ne hneS] at h1
          by_cases hkl : k = l
          · subst hkl; rw [Function.update_self] at h1; cases h1
          · rwa [Function.update_of_ne hkl] at h1
      -- Now split on `uniq = true` vs `uniq = false`
      cases uniq with
      | true =>
        simp only [↓reduceIte, Except.ok.injEq] at hresetE
        subst hresetE
        simp only [MutExpr.map, MutPattern.map, varE, pValP, pCellLive, pCellFree, pBodyCtor,
          List.map_cons, List.map_nil] at hev
        cases hev with
        | matchValue hscrut hsel hbr =>
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut hloc
          cases henc with
          | nat _ | ctor0 _ _ _ | erased =>
            simp only [selectArm, MutPattern.bindings] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            exact False.elim (trapOptCellE_impossible hbr)
          | ptr a =>
            have hlocL : ∃ l, vx = .loc l ∧ φ l = some a := by
              cases vx with
              | loc l => exact ⟨l, rfl, hvr⟩
              | lit _ | ctor0 _ | erased => simp [ValRel] at hvr
            obtain ⟨l, rfl, hφl⟩ := hlocL
            simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
              pure, List.append_nil] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            cases hbr with
            | matchValue hreadP hselP hbrP =>
              obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
              obtain ⟨_, _, hpEq, hgetCell, _⟩ := readRam_ok hreadOk
              simp only [cellPtr, MutValue.mutPtr.injEq] at hpEq
              obtain ⟨rfl, rfl⟩ := hpEq
              obtain ⟨pc, hstCell, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell
              cases hpcEnc with
              | free _ =>
                simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                  Option.bind, pure, List.append_nil] at hselP
                obtain ⟨rfl, rfl⟩ := hselP
                exact False.elim (trapOptCellE_impossible hbrP)
              | @live rc pb mvBody _ hRcLt hBody =>
                simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                  Option.bind, pure, List.cons_append, List.nil_append] at hselP
                obtain ⟨rfl, rfl⟩ := hselP
                cases hbrP with
                | matchValue hscrutRc hselRc hbrRc =>
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutRc rfl
                  by_cases h1 : ((1 : Nat) : F) = (rc : F)
                  · have hrc1 : rc = 1 := (smallCast_nat_eq_one sc hRcLt).mp h1
                    subst hrc1
                    simp only [selectArm, MutPattern.bindings, ↓reduceIte, Option.some.injEq,
                      Prod.mk.injEq] at hselRc
                    obtain ⟨rfl, rfl⟩ := hselRc
                    cases hbrRc with
                    | matchValue hscrutB hselB hbrB =>
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB rfl
                      cases hBody with
                      | @mk idx' entry' fieldVals hEntry' _ _ hFieldsLen' hFieldsEnc =>
                        by_cases hidxEq : idx' = idx
                        · subst hidxEq
                          obtain ⟨_, hentryEq⟩ := ctorKey_eq_of_entry_idx hEntry' hce
                          subst hentryEq
                          have hfvLen : fieldVals.length = entry'.arity :=
                            hFieldsEnc.length_eq.symm.trans hFieldsLen'
                          have hbindLen : (fieldPatNames entry'.arity).length = fieldVals.length := by
                            simp [fieldPatNames, hfvLen]
                          have hmapPats : (fieldPats entry'.arity).map (MutPattern.map (Nat.cast : Nat → F)) =
                              (fieldPatNames entry'.arity).map (MutPattern.bind : String → MutPattern F) := by
                            simp [fieldPats, List.map_map, Function.comp_def, MutPattern.map]
                          simp only [selectArm, MutPattern.bindings, hmapPats, and_self,
                            bindingsList_map_bind_local hbindLen, ↓reduceIte] at hselB
                          obtain ⟨rfl, rfl⟩ := hselB
                          obtain ⟨rc₀, b, hcl⟩ := hsim.only_live_mapped l a hφl
                          obtain ⟨pb₀, _, hcell₀, hbodyRel⟩ := hsim.live_at hcl hφl
                          rw [hstCell] at hcell₀
                          simp only [Option.some.injEq, PhysCell.live.injEq] at hcell₀
                          obtain ⟨rfl, rfl⟩ := hcell₀
                          have hflBase : ([("_rc", .field ((1 : Nat) : F)),
                              ("_body", .construct objBodyEnumName (bodyCtorName idx') fieldVals),
                              ("_p", cellPtr a)] ++ locals).find? (·.1 == flParamName) =
                              some (flParamName, flPtr) := by
                            rw [find?_append_of_not_mem (by
                              intro q hq
                              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                              rcases hq with rfl | rfl | rfl <;> exact underscore_ne_fl (by simp))]
                            exact hflLoc
                          exact honUnique rfl hφl hcl hstCell hbodyRel hFieldsLen' hFieldsEnc
                            hflBase rfl hbrB
                        · have hneNm : bodyCtorName idx ≠ bodyCtorName idx' :=
                            fun he => hidxEq (bodyCtorName_inj he).symm
                          simp only [selectArm, MutPattern.bindings, hneNm, and_false, ↓reduceIte,
                            Option.some.injEq, Prod.mk.injEq] at hselB
                          obtain ⟨rfl, rfl⟩ := hselB
                          exact False.elim (trapOptCellE_impossible hbrB)
                  · simp only [selectArm, MutPattern.bindings, h1, ↓reduceIte, Option.some.injEq,
                      Prod.mk.injEq] at hselRc
                    obtain ⟨rfl, rfl⟩ := hselRc
                    exact False.elim (trapOptCellE_impossible hbrRc)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hresetE
        subst hresetE
        simp only [MutExpr.map, MutPattern.map, varE, pValP, pCellLive, pCellFree, pBodyCtor,
          List.map_cons, List.map_nil] at hev
        cases hev with
        | matchValue hscrut hsel hbr =>
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut hloc
          cases henc with
          | nat _ | ctor0 _ _ _ | erased =>
            simp only [selectArm, MutPattern.bindings] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            by_cases hmask0 : fieldsMask fields = 0
            · simp only [hmask0, beq_self_eq_true, ↓reduceIte, optNoneE, MutExpr.map] at hbr
              obtain ⟨rfl, hfin⟩ := evalExpr_construct0_inv hbr
              cases hfin
              have hvxNotLoc : ∀ l, vx ≠ .loc l := by
                intro l he; subst he; simp [ValRel] at hvr
              cases vx with
              | loc l => exact absurd rfl (hvxNotLoc l)
              | lit _ | ctor0 _ | erased =>
                simp only [evalResetMask, hnotFl, Bool.false_eq_true, ↓reduceIte, hx, hmask0] at hevalReset
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (IxCC.Sem.Result.ok.inj hevalReset)
                exact ⟨rfl, none, st, φ, fl, rfl, hsim, hram, trivial, fun _ _ _ h => h⟩
            · have hmf : (fieldsMask fields == 0) = false := beq_false_of_ne hmask0
              simp only [hmf, Bool.false_eq_true, ↓reduceIte] at hbr
              exact False.elim (trapOptCellE_impossible hbr)
          | ptr a =>
            have hlocL : ∃ l, vx = .loc l ∧ φ l = some a := by
              cases vx with
              | loc l => exact ⟨l, rfl, hvr⟩
              | lit _ | ctor0 _ | erased => simp [ValRel] at hvr
            obtain ⟨l, rfl, hφl⟩ := hlocL
            simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
              pure, List.append_nil] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            cases hbr with
            | matchValue hreadP hselP hbrP =>
              obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
              obtain ⟨_, _, hpEq, hgetCell, _⟩ := readRam_ok hreadOk
              simp only [cellPtr, MutValue.mutPtr.injEq] at hpEq
              obtain ⟨rfl, rfl⟩ := hpEq
              obtain ⟨pc, hstCell, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell
              cases hpcEnc with
              | free _ =>
                simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                  Option.bind, pure, List.append_nil] at hselP
                obtain ⟨rfl, rfl⟩ := hselP
                exact False.elim (trapOptCellE_impossible hbrP)
              | @live rc pb mvBody hRcPos hRcLt hBody =>
                simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                  Option.bind, pure, List.cons_append, List.nil_append] at hselP
                obtain ⟨rfl, rfl⟩ := hselP
                cases hbrP with
                | matchValue hscrutB hselB hbrB =>
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB rfl
                  cases hBody with
                  | @mk idx' entry' fieldVals hEntry' _ _ hFieldsLen' hFieldsEnc =>
                    by_cases hidxEq : idx' = idx
                    · subst hidxEq
                      obtain ⟨_, hentryEq⟩ := ctorKey_eq_of_entry_idx hEntry' hce
                      subst hentryEq
                      have hfvLen : fieldVals.length = entry'.arity :=
                        hFieldsEnc.length_eq.symm.trans hFieldsLen'
                      have hbindLen : (fieldPatNames entry'.arity).length = fieldVals.length := by
                        simp [fieldPatNames, hfvLen]
                      have hmapPats : (fieldPats entry'.arity).map (MutPattern.map (Nat.cast : Nat → F)) =
                          (fieldPatNames entry'.arity).map (MutPattern.bind : String → MutPattern F) := by
                        simp [fieldPats, List.map_map, Function.comp_def, MutPattern.map]
                      simp only [selectArm, MutPattern.bindings, hmapPats, and_self,
                        bindingsList_map_bind_local hbindLen, ↓reduceIte] at hselB
                      obtain ⟨rfl, rfl⟩ := hselB
                      obtain ⟨rc₀, b, hcl⟩ := hsim.only_live_mapped l a hφl
                      obtain ⟨pb₀, _, hcell₀, hbodyRel⟩ := hsim.live_at hcl hφl
                      rw [hstCell] at hcell₀
                      simp only [Option.some.injEq, PhysCell.live.injEq] at hcell₀
                      obtain ⟨rfl, rfl⟩ := hcell₀
                      have hrcLu : ((fieldPatNames entry'.arity).zip fieldVals ++
                          [("_rc", .field (rc : F)),
                           ("_body", .construct objBodyEnumName (bodyCtorName idx') fieldVals),
                           ("_p", cellPtr a)] ++ locals).find? (·.1 == "_rc") =
                          some ("_rc", .field (rc : F)) := by
                        rw [List.append_assoc, find?_append_of_not_mem]
                        · rfl
                        · intro q hq
                          have hm := (List.of_mem_zip hq).1
                          simp only [fieldPatNames, List.mem_map] at hm
                          obtain ⟨j, _, hj⟩ := hm; rw [← hj]
                          intro he; have h := congrArg String.toList he; simp [fieldPatName] at h
                      have hflBase : ([("_rc", .field (rc : F)),
                          ("_body", .construct objBodyEnumName (bodyCtorName idx') fieldVals),
                          ("_p", cellPtr a)] ++ locals).find? (·.1 == flParamName) =
                          some (flParamName, flPtr) := by
                        rw [find?_append_of_not_mem (by
                          intro q hq
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                          rcases hq with rfl | rfl | rfl <;> exact underscore_ne_fl (by simp))]
                        exact hflLoc
                      have hpLu : ((fieldPatNames entry'.arity).zip fieldVals ++
                          ([("_rc", .field (rc : F)),
                            ("_body", .construct objBodyEnumName (bodyCtorName idx') fieldVals),
                            ("_p", cellPtr a)] ++ locals)).find? (·.1 == "_p") =
                          some ("_p", cellPtr a) := by
                        rw [find?_append_of_not_mem fieldPat_zip_not_mem_p]; rfl
                      cases hbrB with
                      | matchValue hscrutRc hselRc hbrRc =>
                        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutRc (by simpa [List.append_assoc] using hrcLu)
                        have hne0 : ((0 : Nat) : F) ≠ (rc : F) := by
                          intro h0; have := (smallCast_nat_eq_zero sc hRcLt).mp h0; omega
                        simp only [selectArm, MutPattern.bindings, hne0, ↓reduceIte] at hselRc
                        by_cases h1 : ((1 : Nat) : F) = (rc : F)
                        · have hrc1 : rc = 1 := (smallCast_nat_eq_one sc hRcLt).mp h1
                          subst hrc1
                          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hselRc
                          obtain ⟨rfl, rfl⟩ := hselRc
                          exact honUnique rfl hφl hcl hstCell hbodyRel hFieldsLen' hFieldsEnc
                            hflBase rfl hbrRc
                        · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hselRc
                          obtain ⟨rfl, rfl⟩ := hselRc
                          have hrcGe2 : 2 ≤ rc := by
                            have hne1 : rc ≠ 1 := fun he => h1 (by rw [he])
                            omega
                          have hliveMap := filterMap_map_liveIncs ((fieldPatNames entry'.arity).zip fields)
                          simp only [varE] at hliveMap
                          simp only [List.nil_append, List.cons_append] at hbrRc
                          rw [hliveMap] at hbrRc
                          let pLiveFields := (pb.fields.zipIdx 0).filterMap fun (u, j) =>
                            if Nat.testBit (fieldsMask fields) j then some u else none
                          let liveFields := (b.fields.zipIdx 0).filterMap fun (u, j) =>
                            if Nat.testBit (fieldsMask fields) j then some u else none
                          have hliveFor : List.Forall₂
                              (fun nm pv' => ∃ mv', ((fieldPatNames entry'.arity).zip fieldVals ++
                                ([("_rc", .field (rc : F)),
                                  ("_body", .construct objBodyEnumName (bodyCtorName idx') fieldVals),
                                  ("_p", cellPtr a)] ++ locals)).find? (·.1 == nm) =
                                  some (nm, mv') ∧ EncVal cx.F.ctors pv' mv')
                              (((fieldPatNames entry'.arity).zip fields).filterMap fun (fnm, opt) =>
                                if opt.isSome then some fnm else none)
                              pLiveFields := by
                            have h := filterMap_live_names_forall₂ (ctors := cx.F.ctors)
                              (locals := (fieldPatNames entry'.arity).zip fieldVals ++
                                ([("_rc", .field (rc : F)),
                                  ("_body", .construct objBodyEnumName (bodyCtorName idx') fieldVals),
                                  ("_p", cellPtr a)] ++ locals))
                              0 fields pb.fields (fieldsMask fields)
                              (fun j => by
                                rw [Nat.zero_add, fieldsMask_testBit]
                                cases fields[j]? with
                                | none => rfl
                                | some o => cases o <;> rfl)
                              (hFieldsLen'.trans hFieldsLen.symm)
                              (fun j hj => by
                                have hjE : j < entry'.arity := hFieldsLen ▸ hj
                                refine ⟨fieldVals[j]'(hfvLen.symm ▸ hjE),
                                  by simpa only [Nat.zero_add] using lookup_fieldPat_zip_append hfvLen hjE,
                                  Forall₂_getElem? hFieldsEnc (hFieldsLen'.symm ▸ hjE)⟩)
                            rw [hFieldsLen] at h
                            simpa only [fieldPatNames, Nat.zero_add] using h
                          obtain ⟨st₁, ram₁, hincPhys, hram₁, hcont⟩ :=
                            rt_rc_inc_list_spec sc rt hbrRc hram hliveFor
                          -- Match `st₁` with `incList H liveFields`
                          have hdup : ∀ u ∈ liveFields, CanDup H u := fun u hu =>
                            canDup_field hbal hcl (mem_of_mem_filterMap_zipIdx (xs := b.fields)
                              (p := fun j => Nat.testBit (fieldsMask fields) j) (k := 0) hu)
                          obtain ⟨H₁, hincL, _⟩ := incList_balance hbal hdup
                          have hforLive : List.Forall₂ (ValRel φ) liveFields pLiveFields :=
                            forall₂_filterMap_zipIdx hbodyRel.2 (fun j => Nat.testBit (fieldsMask fields) j) 0
                          obtain ⟨st₁', hincPhys', hsim₁, _, _⟩ := simHeap_incList hsim hforLive hincL
                          rw [hincPhys, Option.some.injEq] at hincPhys'
                          subst hincPhys'
                          obtain ⟨rc₁, hrcLe, hcl₁⟩ := (incList_preserves_cell_body hincL).2.1 l rc b hcl
                          obtain ⟨pb₁, _, hcellA₁, hbody₁⟩ := hsim₁.live_at hcl₁ hφl
                          -- Now invert the re-read and write of `_p` in `hcont`
                          simp only [MutExpr.map, MutPattern.map, litE, subE, cellLiveE,
                            optNoneE, List.map_cons, List.map_nil] at hcont
                          cases hcont with
                          | matchValue hreadP1 hselP1 hbrP1 =>
                            obtain ⟨pCell1, hpCell1, hreadOk1⟩ := evalExpr_read_inv hreadP1
                            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell1 hpLu
                            obtain ⟨_, _, hpEq1, hgetCell1, _⟩ := readRam_ok hreadOk1
                            simp only [cellPtr, MutValue.mutPtr.injEq] at hpEq1
                            obtain ⟨rfl, rfl⟩ := hpEq1
                            obtain ⟨pc₁, hstCell₁, _, hpc₁Enc⟩ := ramRel_get_cell hram₁ hgetCell1
                            rw [hcellA₁, Option.some.injEq] at hstCell₁
                            subst hstCell₁
                            cases hpc₁Enc with
                            | @live _ _ mvBody₁ _ hRc₁Lt hBody₁ =>
                              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                                bind, Option.bind, pure, List.cons_append, List.nil_append] at hselP1
                              obtain ⟨rfl, rfl⟩ := hselP1
                              cases hbrP1 with
                              | matchValue hscrutRc1 hselRc1 hbrRc1 =>
                                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutRc1 rfl
                                have hne10 : ((0 : Nat) : F) ≠ (rc₁ : F) := by
                                  intro h0; have := (smallCast_nat_eq_zero sc hRc₁Lt).mp h0; omega
                                simp only [selectArm, MutPattern.bindings, hne10, ↓reduceIte] at hselRc1
                                by_cases h11 : ((1 : Nat) : F) = (rc₁ : F)
                                · simp only [h11, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hselRc1
                                  obtain ⟨rfl, rfl⟩ := hselRc1
                                  exact False.elim (trapOptCellE_impossible hbrRc1)
                                · simp only [h11, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hselRc1
                                  obtain ⟨rfl, rfl⟩ := hselRc1
                                  simp only [seqE, MutExpr.map, MutPattern.map, List.map_cons,
                                    List.map_nil, List.nil_append, List.cons_append] at hbrRc1
                                  obtain ⟨_, midW1, hwrite1, hoptNone⟩ := evalExpr_seq_inv hbrRc1
                                  obtain ⟨pCell2, vLive2, _, _, ram2, hpCell2, hvLive2, hwOk2, _, hmidW1⟩ :=
                                    evalExpr_write_inv hwrite1
                                  have hpLu2 : (("_rc1", .field (rc₁ : F)) :: ("_body1", mvBody₁) ::
                                      ((fieldPatNames entry'.arity).zip fieldVals ++
                                        ([("_rc", .field (rc : F)),
                                          ("_body", .construct objBodyEnumName (bodyCtorName idx') fieldVals),
                                          ("_p", cellPtr a)] ++ locals))).find? (·.1 == "_p") =
                                      some ("_p", cellPtr a) := by
                                    simp only [List.find?_cons]; exact hpLu
                                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell2 hpLu2
                                  obtain ⟨vSub, vB1, _, hvSub, hvB1, rfl⟩ := evalExpr_construct2_inv hvLive2
                                  obtain ⟨xRc1, x1, _, hxRc1, hx1, hop⟩ := evalExpr_binary_inv hvSub
                                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hxRc1 rfl
                                  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hx1
                                  simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
                                  obtain ⟨hvB1Eq, rfl⟩ := evalExpr_var_eq hvB1 rfl
                                  subst vB1
                                  obtain ⟨_, _, _, hpCell2Eq, _, _, _, rfl⟩ := writeRam_ok hwOk2
                                  simp only [cellPtr, MutValue.mutPtr.injEq] at hpCell2Eq
                                  obtain ⟨rfl, rfl⟩ := hpCell2Eq
                                  have hrc₁Ge2 : 2 ≤ rc₁ := by omega
                                  rw [nat_cast_sub_one (by omega)] at hmidW1
                                  rw [hmidW1] at hoptNone
                                  obtain ⟨rfl, hfin⟩ := evalExpr_construct0_inv hoptNone
                                  cases hfin
                                  let st₂ : PhysState := { st₁ with cells := st₁.cells.set a (.live (rc₁ - 1) pb₁) }
                                  have hram₂ : RamRel cx.F.ctors st₂
                                      (ram₁.set (a + 1)
                                        (.construct cellEnumName "Live"
                                          [.field ((rc₁ - 1 : Nat) : F), mvBody₁])) :=
                                    ramRel_set_cell hram₁ (.live (by omega) (by omega) hBody₁)
                                  have hsim₂ : SimHeap (setCell H₁ l (.live (rc₁ - 1) .dyn b)) st₂ φ fl :=
                                    simHeap_set_rc hsim₁ hcl₁ hφl hcellA₁ hbody₁
                                  obtain ⟨rc₁', hrc₁Eq⟩ : ∃ r, rc₁ = r + 2 := ⟨rc₁ - 2, by omega⟩
                                  have hdropL : dropAll H₁ [.loc l] =
                                      some (setCell H₁ l (.live (rc₁ - 1) .dyn b)) := by
                                    have hstep : releaseOne H₁ (.loc l) [] =
                                        some (setCell H₁ l (.live (rc₁ - 1) .dyn b), []) := by
                                      rw [hrc₁Eq] at hcl₁ ⊢
                                      simp [releaseOne, hcl₁]
                                    rw [dropAll_cons_step hstep, dropAll_nil]
                                  obtain ⟨rc', hrcEq⟩ : ∃ r, rc = r + 2 := ⟨rc - 2, by omega⟩
                                  rw [hrcEq] at hcl
                                  simp only [evalResetMask, hnotFl, Bool.false_eq_true, ↓reduceIte,
                                    hx, hcl] at hevalReset
                                  have hliveEq : (b.fields.zipIdx.filterMap fun x =>
                                      if (fieldsMask fields).testBit x.2 = true then some x.1 else none) =
                                      liveFields := by
                                    apply List.filterMap_congr
                                    intro ⟨u, j⟩ _; rfl
                                  rw [hliveEq, hincL] at hevalReset
                                  dsimp only at hevalReset
                                  rw [hdropL] at hevalReset
                                  simp only [Option.map_some, IxCC.Sem.Result.ofOption,
                                    IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at hevalReset
                                  obtain ⟨rfl, rfl⟩ := hevalReset
                                  exact ⟨rfl, none, st₂, φ, fl, rfl, hsim₂, hram₂, trivial,
                                    fun _ _ _ h => h⟩
                    · have hneNm : bodyCtorName idx ≠ bodyCtorName idx' :=
                        fun he => hidxEq (bodyCtorName_inj he).symm
                      simp only [selectArm, MutPattern.bindings, hneNm, and_false, ↓reduceIte,
                        Option.some.injEq, Prod.mk.injEq] at hselB
                      obtain ⟨rfl, rfl⟩ := hselB
                      exact False.elim (trapOptCellE_impossible hbrB)
    · simp [hcond, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hresetE

/-! ### 3.4 `reuseE` Backward Lemma -/

private theorem evalExpr_reuseE_backward
    {prog : MutProgram F} {cx : Cx}
    (rt : RuntimeEnv cx.F.ctors prog)
    {H : IxCC.Own.Heap false} {st : PhysState} {φ : Nat → Option Nat} {fl : List Nat}
    {ext : Nat → Nat} {Γ : Ctx}
    {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env} {vm : VarMap}
    {locals : MutEnvironment F Nat}
    {s : Nat} {ctor : IxCC.Fir.CtorInfo} {args : List IxCC.Fir.Arg} {uniq : Bool}
    {re : MutExpr Nat} {sv : RVal} {opt : Option Nat} {rest : List RVal}
    {mvRes : MutSourceValue F} {heap heap' : MutHeap F} {ram ram' : MutRam F}
    (hsim : SimHeap H st φ fl) (hram : RamRel cx.F.ctors st ram)
    (hden : ∀ x, Γ.avail x = true → ∃ v w, ρo.get? x = some v ∧ ρf.get? x = some w ∧
      IxCC.Own.Proof.Den H v w)
    (henv : ∀ x nm v, vm.lookup x = some nm → Γ.avail x = true → ρo.get? x = some v →
      ∃ pv mv, locals.find? (·.1 == nm) = some (nm, mv) ∧
        ValRel φ v pv ∧ EncVal cx.F.ctors pv mv)
    (hflLoc : locals.find? (·.1 == flParamName) = some (flParamName, flPtr))
    (hslotLoc : locals.find? (·.1 == slotName s) = some (slotName s, encOptCell opt))
    (hslotRel : SlotRel φ sv opt)
    (huniqSlot : ∀ l, sv = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b))
    (hreuseE : reuseE cx vm s ctor args uniq = .ok re)
    (hav : ∀ y, IxCC.Fir.Arg.var y ∈ args → Γ.avail y = true)
    (hbal : ∀ vs, IxCC.Own.evalArgs ρo args = some vs → Balance H ext (sv :: (vs ++ rest)))
    (hev : EvalExpr prog locals (re.map Nat.cast) (heap, ram) mvRes (heap', ram')) :
    heap' = heap ∧
    ∃ vs ws v H' a st' φ' fl',
      IxCC.Own.evalArgs ρo args = some vs ∧
      IxCC.Fir.evalArgs ρf args = some ws ∧
      IxCC.Fir.evalRhs cx.F ρf (.ctor ctor args) = .ok (.ctor ctor ws) ∧
      evalReuseVal ρo H sv ctor args uniq = .ok (v, H') ∧
      SimHeap H' st' φ' fl' ∧
      RamRel cx.F.ctors st' ram' ∧
      ValRel φ' v (.ptr a) ∧
      EncVal cx.F.ctors (.ptr a) mvRes ∧
      (∀ u pu, ValRel φ u pu → (∀ l, sv = .loc l → u ≠ .loc l) → ValRel φ' u pu) ∧
      (∀ a₀, opt = some a₀ → a = a₀) := by
  unfold reuseE at hreuseE
  cases hce : cx.ctorEntry? ctor.key with
  | none => simp [hce, throw, throwThe, MonadExceptOf.throw] at hreuseE
  | some q =>
    rcases q with ⟨idx, entry⟩
    simp only [hce] at hreuseE
    by_cases hcond : (entry.arity > 0 && ctor.arity == entry.arity && args.length == entry.arity) = true
    · simp only [hcond, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hreuseE
      obtain ⟨aes, has, hdone⟩ := Aiur.except_bind_ok.mp hreuseE
      obtain rfl := Aiur.except_pure_ok.mp hdone
      have hArityPos : entry.arity > 0 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond; exact hcond.1.1
      have hCtorArity : ctor.arity = entry.arity := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond; exact hcond.1.2
      have hArgsLen : args.length = entry.arity := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond; exact hcond.2
      have hnotFl : ctor.fieldless = false := by
        simp [IxCC.Fir.CtorInfo.fieldless]; omega
      simp only [letE, bodyCtorE, MutExpr.map, MutPattern.map] at hev
      obtain ⟨mvBody, midB, hbodyEv, hmatch⟩ := evalExpr_letBind_inv hev
      cases hbodyEv with
      | construct hargsEv =>
        rename_i mvs
        obtain ⟨rfl, vs, ws, pvs, hvs, hws, hds, hvrs, hencs⟩ :=
          evalArgs_argsE_backward hden henv has hav hargsEv
        have hwsLen : ws.length = ctor.arity := (firEvalArgs_length hws).trans (hArgsLen.trans hCtorArity.symm)
        have hvsLen : vs.length = ctor.arity := hds.length.trans hwsLen
        have hfirRhs : IxCC.Fir.evalRhs cx.F ρf (.ctor ctor args) = .ok (.ctor ctor ws) := by
          simp [IxCC.Fir.evalRhs, hws, hwsLen]
        have hpvsLen : pvs.length = entry.arity := hvrs.length_eq.symm.trans (hvsLen.trans hCtorArity)
        have hencBody : EncBody cx.F.ctors { ctor, fields := pvs }
            (.construct objBodyEnumName (bodyCtorName idx) mvs) :=
          .mk hce hArityPos hCtorArity hpvsLen hencs
        have hslotLu : (("_body", .construct objBodyEnumName (bodyCtorName idx) mvs) :: locals).find?
            (·.1 == slotName s) = some (slotName s, encOptCell opt) := by
          have hne : "_body" ≠ slotName s := underscore_ne_slotName rfl s
          simp [beq_false_of_ne hne, hslotLoc]
        have hflLu : (("_body", .construct objBodyEnumName (bodyCtorName idx) mvs) :: locals).find?
            (·.1 == flParamName) = some (flParamName, flPtr) := by
          have hne : "_body" ≠ flParamName := underscore_ne_fl rfl
          simp [beq_false_of_ne hne, hflLoc]
        simp only [MutExpr.map, MutPattern.map, varE, pOptSome, pOptNone, List.map_cons,
          List.map_nil] at hmatch
        cases hmatch with
        | matchValue hscrut hsel hbr =>
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut hslotLu
          cases opt with
          | some a =>
            simp only [encOptCell, selectArm, MutPattern.bindings, MutPattern.bindingsList,
              bind, Option.bind, pure, List.append_nil] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            simp only [seqE, cellLiveE, litE, valPE, MutExpr.map, MutPattern.map,
              List.map_cons, List.map_nil] at hbr
            obtain ⟨_, midW, hwrite, hret⟩ := evalExpr_seq_inv hbr
            obtain ⟨pCell, vLive, _, _, ram1, hpCell, hvLive, hwOk, _, hmidW⟩ :=
              evalExpr_write_inv hwrite
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
            obtain ⟨v1, vB, _, hv1, hvB, rfl⟩ := evalExpr_construct2_inv hvLive
            obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvB rfl
            obtain ⟨_, _, _, hpCellEq, _, _, _, rfl⟩ := writeRam_ok hwOk
            simp only [cellPtr, MutValue.mutPtr.injEq] at hpCellEq
            obtain ⟨rfl, rfl⟩ := hpCellEq
            rw [hmidW] at hret
            obtain ⟨vP, hvP, rfl⟩ := evalExpr_construct1_inv hret
            obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hvP rfl
            cases hfin
            have hram' : RamRel cx.F.ctors (st.reuseInPlace a { ctor, fields := pvs })
                (ram.set (a + 1) (.construct cellEnumName "Live"
                  [.field ((1 : Nat) : F), .construct objBodyEnumName (bodyCtorName idx) _])) :=
              ramRel_reuseInPlace hram hencBody
            have hphys : st.reuseSlot (some a) { ctor, fields := pvs } uniq =
                some (a, st.reuseInPlace a { ctor, fields := pvs }) := rfl
            obtain ⟨v, H', φ', fl', hevReuse, hsim', hvrV, hsurv, _⟩ :=
              simHeap_reuseSlot_backward hsim hslotRel hvs hnotFl hvsLen hvrs (hbal vs hvs)
                huniqSlot hphys
            exact ⟨rfl, vs, ws, v, H', a, st.reuseInPlace a { ctor, fields := pvs }, φ', fl',
              hvs, hws, hfirRhs, hevReuse, hsim', hram', hvrV, .ptr a, hsurv,
              fun _ h => Option.some.inj h⟩
          | none =>
            simp only [encOptCell, selectArm, MutPattern.bindings, MutPattern.bindingsList] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            cases uniq with
            | true =>
              simp only [↓reduceIte] at hbr
              exact False.elim (trapValE_impossible hbr)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, MutExpr.map,
                List.map_cons, List.map_nil] at hbr
              obtain ⟨vFl, vB, _, _, hvFl, hvB, hfnAlloc⟩ := evalExpr_call2_inv hbr
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl hflLu
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvB rfl
              have hallocSpec := rt_alloc_cell_spec rt hfnAlloc hram hencBody
              rcases hallocEq : st.allocCell { ctor, fields := pvs } with ⟨a, st'⟩
              simp only [hallocEq] at hallocSpec
              obtain ⟨rfl, rfl, hram'⟩ := hallocSpec
              have hphys : st.reuseSlot none { ctor, fields := pvs } false = some (a, st') := by
                simp [PhysState.reuseSlot, hallocEq]
              obtain ⟨v, H', φ', fl', hevReuse, hsim', hvrV, hsurv, _⟩ :=
                simHeap_reuseSlot_backward hsim hslotRel hvs hnotFl hvsLen hvrs (hbal vs hvs)
                  huniqSlot hphys
              exact ⟨rfl, vs, ws, v, H', a, st', φ', fl',
                hvs, hws, hfirRhs, hevReuse, hsim', hram', hvrV, .ptr a, hsurv,
                fun _ h => by cases h⟩
    · simp [hcond, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hreuseE

/-! ### 3.5 `caseE` Dispatch & `altsE` Lookup Helpers -/

private theorem evalExprWith_caseE_dispatch
    {prog : MutProgram F}
    {P : String → List (MutSourceValue F) → MutStore F → MutSourceValue F → MutStore F → Prop}
    {cx : Cx} (sc : PrimSpec.SmallCast F)
    {H : IxCC.Own.Heap false} {st : PhysState} {φ : Nat → Option Nat} {fl : List Nat}
    {locals : MutEnvironment F Nat} {nx : String}
    {altExprs : List (IxCC.Key.CtorKey × MutExpr Nat)} {dExpr : Option (MutExpr Nat)}
    {vx : RVal} {wx : IxCC.Fir.Val} {pv : PhysVal} {mv res : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F}
    (hsmall : cx.F.ctors.length < natLimit)
    (hsim : SimHeap H st φ fl) (hram : RamRel cx.F.ctors st ram)
    (hloc : locals.find? (·.1 == nx) = some (nx, mv))
    (hvr : ValRel φ vx pv) (henc : EncVal cx.F.ctors pv mv)
    (hden : IxCC.Own.Proof.Den H vx wx)
    (hev : EvalExprWith prog P locals ((caseE cx nx altExprs dExpr).map Nat.cast)
      (heap, ram) res (heap', ram')) :
    ∃ key fields fs chosenExpr extraLocals,
      vx.asCtor cx.F.known H = some (key, fields) ∧
      wx.asCtor cx.F.known = some (key, fs) ∧
      (match altExprs.find? (·.1 == key) with
       | some (_, be) => chosenExpr = be
       | none => ∃ de, dExpr = some de ∧ chosenExpr = de) ∧
      (∀ nm, (nm = flParamName ∨ (∃ n, nm = localName n) ∨ (∃ s, nm = slotName s)) →
        (extraLocals ++ locals).find? (·.1 == nm) = locals.find? (·.1 == nm)) ∧
      EvalExprWith prog P (extraLocals ++ locals) (chosenExpr.map Nat.cast)
        (heap, ram) res (heap', ram') := by
  have hpick : ∀ (key : IxCC.Key.CtorKey) (extraLocals : MutEnvironment F Nat)
      (hbr : EvalExprWith prog P (extraLocals ++ locals)
        (((((firstPerKey [] altExprs).find? (·.1 == key)).map Prod.snd).getD
          (dExpr.getD (trapValE "case: no matching alternative"))).map Nat.cast)
        (heap, ram) res (heap', ram')),
      ∃ chosenExpr,
        (match altExprs.find? (·.1 == key) with
         | some (_, be) => chosenExpr = be
         | none => ∃ de, dExpr = some de ∧ chosenExpr = de) ∧
        EvalExprWith prog P (extraLocals ++ locals) (chosenExpr.map Nat.cast)
          (heap, ram) res (heap', ram') := by
    intro key extraLocals hbr
    rw [firstPerKey_find?] at hbr
    cases hf : altExprs.find? (·.1 == key) with
    | some p =>
      rcases p with ⟨k', be⟩
      simp only [hf, Option.map_some, Option.getD_some] at hbr
      exact ⟨be, rfl, hbr⟩
    | none =>
      simp only [hf, Option.map_none, Option.getD_none] at hbr
      cases dExpr with
      | none =>
        simp only [Option.getD_none] at hbr
        exact False.elim (trapValE_impossible hbr.toEvalExpr)
      | some de =>
        simp only [Option.getD_some] at hbr
        exact ⟨de, ⟨de, rfl, rfl⟩, hbr⟩
  have hextra_under : ∀ (extra : MutEnvironment F Nat),
      (∀ q ∈ extra, q.1.toList.head? = some '_') →
      ∀ nm, (nm = flParamName ∨ (∃ n, nm = localName n) ∨ (∃ s, nm = slotName s)) →
        (extra ++ locals).find? (·.1 == nm) = locals.find? (·.1 == nm) := by
    intro extra hu nm hnm
    apply find?_append_of_not_mem
    intro q hq
    have hqu := hu q hq
    rcases hnm with rfl | ⟨n, rfl⟩ | ⟨s, rfl⟩
    · exact underscore_ne_fl hqu
    · exact underscore_ne_localName hqu n
    · exact underscore_ne_slotName hqu s
  unfold caseE at hev
  dsimp only at hev
  simp only [MutExpr.map, MutPattern.map, varE, pValN, pValC0, pValP, pValE,
    List.map_cons, List.map_nil] at hev
  cases hev with
  | matchValue hscrut hsel hbr =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut.toEvalExpr hloc
    cases henc with
    | @nat n hn =>
      have hvxEq : vx = .lit (.nat n) := by
        cases vx <;> simp [ValRel] at hvr; exact congrArg RVal.lit hvr.symm
      subst hvxEq
      have hwxEq : wx = .lit (.nat n) := by
        simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
          Option.some.injEq] at hden
        exact hden.symm
      subst hwxEq
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
        pure, List.append_nil] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      cases hbr with
      | matchValue hscrutN hselN hbrN =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutN.toEvalExpr rfl
        simp only [selectArm, MutPattern.bindings] at hselN
        by_cases hn0 : ((0 : Nat) : F) = (n : F)
        · have hnZ : n = 0 := (smallCast_nat_eq_zero sc hn).mp hn0
          subst hnZ
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hselN
          obtain ⟨rfl, rfl⟩ := hselN
          cases hkz : cx.F.known.natZero with
          | none =>
            simp only [hkz] at hbrN
            exact False.elim (trapValE_impossible hbrN.toEvalExpr)
          | some kZero =>
            simp only [hkz] at hbrN
            obtain ⟨chosen, hch, hevCh⟩ := hpick kZero [("_n", .field ((0 : Nat) : F))] hbrN
            exact ⟨kZero, [], [], chosen, [("_n", .field ((0 : Nat) : F))],
              by simp [IxCC.Own.RVal.asCtor, hkz], by simp [IxCC.Fir.Val.asCtor, hkz],
              hch, hextra_under _ (by intro q hq; simp at hq; rw [hq]; simp), hevCh⟩
        · simp only [hn0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hselN
          obtain ⟨rfl, rfl⟩ := hselN
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
            rcases Nat.eq_zero_or_pos n with rfl | hp
            · exact absurd rfl hn0
            · exact ⟨n - 1, by omega⟩
          cases hks : cx.F.known.natSucc with
          | none =>
            simp only [hks] at hbrN
            exact False.elim (trapValE_impossible hbrN.toEvalExpr)
          | some kSucc =>
            simp only [hks] at hbrN
            obtain ⟨chosen, hch, hevCh⟩ := hpick kSucc [("_n", .field ((m + 1 : Nat) : F))] hbrN
            exact ⟨kSucc, [.lit (.nat m)], [.lit (.nat m)], chosen,
              [("_n", .field ((m + 1 : Nat) : F))],
              by simp [IxCC.Own.RVal.asCtor, hks], by simp [IxCC.Fir.Val.asCtor, hks],
              hch, hextra_under _ (by intro q hq; simp at hq; rw [hq]; simp), hevCh⟩
    | @ctor0 c idx entry hce har _ =>
      have hvxEq : vx = .ctor0 c := by
        cases vx <;> simp [ValRel] at hvr; exact congrArg RVal.ctor0 hvr.symm
      subst hvxEq
      have hwxEq : wx = .ctor c [] := by
        simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
          Option.some.injEq] at hden
        exact hden.symm
      subst hwxEq
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
        pure, List.append_nil] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      cases hbr with
      | matchValue hscrutT hselT hbrT =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutT.toEvalExpr rfl
        have hselEq := selectArm_c0Arms sc hsmall (cx := cx) hce har
          (firstPerKey [] altExprs) (dExpr.getD (trapValE "case: no matching alternative"))
        rw [hselEq] at hselT
        simp only [Option.some.injEq, Prod.mk.injEq] at hselT
        obtain ⟨rfl, rfl⟩ := hselT
        obtain ⟨chosen, hch, hevCh⟩ := hpick c.key [("_t", .field (idx : F))] hbrT
        exact ⟨c.key, [], [], chosen, [("_t", .field (idx : F))],
          by simp [IxCC.Own.RVal.asCtor], by simp [IxCC.Fir.Val.asCtor],
          hch, hextra_under _ (by intro q hq; simp at hq; rw [hq]; simp), hevCh⟩
    | ptr a =>
      have hlocL : ∃ l, vx = .loc l ∧ φ l = some a := by
        cases vx with
        | loc l => exact ⟨l, rfl, hvr⟩
        | lit _ | ctor0 _ | erased => simp [ValRel] at hvr
      obtain ⟨l, rfl, hφl⟩ := hlocL
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
        pure, List.append_nil] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      simp only [MutPattern.map, pCellLive, pCellFree, List.map_cons, List.map_nil] at hbr
      cases hbr with
      | matchValue hreadP hselP hbrP =>
        obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP.toEvalExpr
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
        obtain ⟨_, _, hpEq, hgetCell, _⟩ := readRam_ok hreadOk
        simp only [cellPtr, MutValue.mutPtr.injEq] at hpEq
        obtain ⟨rfl, rfl⟩ := hpEq
        obtain ⟨pc, hstCell, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell
        cases hpcEnc with
        | free _ =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.append_nil] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          exact False.elim (trapValE_impossible hbrP.toEvalExpr)
        | @live rc pb mvBody _ _ hBody =>
          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
            pure, List.nil_append] at hselP
          obtain ⟨rfl, rfl⟩ := hselP
          cases hbrP with
          | matchValue hscrutB hselB hbrB =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB.toEvalExpr rfl
            cases hBody with
            | @mk idx entry fieldVals hce hArityPos _ hFieldsLen hFieldsEnc =>
              have hfvLen : fieldVals.length = entry.arity :=
                hFieldsEnc.length_eq.symm.trans hFieldsLen
              have hselEq := selectArm_bodyArms (cx := cx) hce hArityPos hfvLen
                (firstPerKey [] altExprs) (dExpr.getD (trapValE "case: no matching alternative"))
              rw [hselEq] at hselB
              simp only [Option.some.injEq, Prod.mk.injEq] at hselB
              obtain ⟨rfl, rfl⟩ := hselB
              obtain ⟨rc₀, b, hcl⟩ := hsim.only_live_mapped l a hφl
              obtain ⟨pb₀, _, hcell₀, hbodyRel⟩ := hsim.live_at hcl hφl
              rw [hstCell] at hcell₀
              simp only [Option.some.injEq, PhysCell.live.injEq] at hcell₀
              obtain ⟨_, rfl⟩ := hcell₀
              obtain ⟨ws, _, hlocAsCtor, hwyAsCtor, _⟩ :=
                evalRhs_den_loc_asCtor (K := cx.F.known) hcl hden
              have hbKey : pb.ctor.key = b.ctor.key := congrArg IxCC.Fir.CtorInfo.key hbodyRel.1
              rw [hbKey] at hbrB
              obtain ⟨chosen, hch, hevCh⟩ := hpick b.ctor.key
                [("_body", .construct objBodyEnumName (bodyCtorName idx) fieldVals), ("_p", cellPtr a)]
                (by simpa [List.cons_append] using hbrB)
              exact ⟨b.ctor.key, b.fields, ws, chosen,
                [("_body", .construct objBodyEnumName (bodyCtorName idx) fieldVals), ("_p", cellPtr a)],
                hlocAsCtor, hwyAsCtor, hch,
                hextra_under _ (by
                  intro q hq
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                  rcases hq with rfl | rfl <;> simp),
                hevCh⟩
    | erased =>
      simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      exact False.elim (trapValE_impossible hbr.toEvalExpr)

private theorem altsE_find?_some_spec
    {cx : Cx} {fid : IxCC.Fir.FunId} {vm : VarMap} {jenv : List JEntryL}
    {activeSlots : List Nat} {alts : List IxCC.Own.Plain.Alt}
    {altExprs : List (IxCC.Key.CtorKey × MutExpr Nat)}
    {st0 st1 : LowerState} {key k' : IxCC.Key.CtorKey} {be : MutExpr Nat}
    {Δ : JCtx} {Γ : Ctx} {x : IxCC.Fir.Var} {borrows : BorrowSigs} {uniqs : UniqSigs}
    {retUniq : Bool} {jUniqs : JUniq} {allowUniqReset : Bool} {duns : DunSigs}
    {retDun : Bool} {jDuns : JDun} {live : List IxCC.Fir.Var}
    {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    {P : IxCC.Own.Plain.Program} {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env}
    {H : IxCC.Own.Heap false} {d : Option Code} {slots : IxCC.Src.NatMap RVal}
    (hal : altsE cx fid vm jenv activeSlots alts st0 = .ok (altExprs, st1))
    (hfind : altExprs.find? (·.1 == key) = some (k', be))
    (hchk : checkAlts Δ Γ x alts borrows uniqs retUniq cx.F.ctors cx.F.known jUniqs allowUniqReset
      false duns retDun jDuns = .ok ())
    (hscope : scopeAlts (signatures cx.F) live (stackArities Jf) (eraseAlts alts) = true) :
    ∃ (body : Code) (stA stB : LowerState),
      body.size ≤ Code.altsSize alts ∧
      st0.nextLocal ≤ stA.nextLocal ∧
      stB.lifted <+: st1.lifted ∧
      codeE cx fid vm jenv activeSlots body stA = .ok (be, stB) ∧
      checkCode Δ (Γ.setCtor x key) body borrows uniqs retUniq cx.F.ctors cx.F.known jUniqs allowUniqReset
        false duns retDun jDuns = .ok () ∧
      scopeOk (signatures cx.F) live (stackArities Jf) (eraseCode body) = true ∧
      (∀ k', IxCC.Fir.evalAlts cx.F k' ρf Jf key (eraseAlts alts) (eraseOpt d) =
        IxCC.Fir.eval cx.F k' ρf Jf (eraseCode body)) ∧
      (∀ k', IxCC.Own.Plain.evalAlts P k' ρo Jo H key alts d slots =
        IxCC.Own.Plain.eval P k' ρo Jo H body slots) := by
  induction alts generalizing altExprs st0 with
  | nil =>
    simp only [altsE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hal
    obtain ⟨rfl, _⟩ := hal
    simp at hfind
  | cons a rest ih =>
    rcases a with ⟨k0, body⟩
    simp only [altsE, bind, StateT.bind, pure, StateT.pure] at hal
    obtain ⟨⟨be0, stA⟩, hbc0, hrest0⟩ := Aiur.except_bind_ok.mp hal
    obtain ⟨⟨restE, stB⟩, hrestE, hdone⟩ := Aiur.except_bind_ok.mp hrest0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
    obtain ⟨htb, htr⟩ := checkAlts_cons hchk
    have hs : scopeOk (signatures cx.F) live (stackArities Jf) (eraseCode body) = true ∧
        scopeAlts (signatures cx.F) live (stackArities Jf) (eraseAlts rest) = true := by
      simpa only [eraseAlts, scopeAlts, Bool.and_eq_true] using hscope
    have hm0 := codeE_state_mono cx fid body vm jenv activeSlots st0 stA be0 hbc0
    have hmR := altsE_state_mono cx fid rest vm jenv activeSlots stA stB restE hrestE
    by_cases hk : k0 = key
    · subst hk
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hfind
      obtain ⟨_, rfl⟩ := hfind
      refine ⟨body, st0, stA, by simp [Code.altsSize], Nat.le_refl _, hmR.1, hbc0, htb,
        hs.1, ?_, ?_⟩
      · intro k'; simp [eraseAlts, IxCC.Fir.evalAlts_cons]
      · intro k'; simp [IxCC.Own.Plain.evalAlts_cons]
    · have hbf : (k0 == key) = false := beq_false_of_ne hk
      simp only [List.find?_cons, hbf] at hfind
      obtain ⟨b', stA', stB', hsz', hle, hlft, hbc', hchk', hsc', hfir, hown⟩ :=
        ih hrestE hfind htr hs.2
      refine ⟨b', stA', stB', by simp only [Code.altsSize]; omega, Nat.le_trans hm0.2.1 hle,
        hlft, hbc', hchk', hsc', ?_, ?_⟩
      · intro k'
        simp only [eraseAlts, IxCC.Fir.evalAlts_cons, hk, ↓reduceIte]
        exact hfir k'
      · intro k'
        simp only [IxCC.Own.Plain.evalAlts_cons, hk, ↓reduceIte]
        exact hown k'

private theorem altsE_find?_none_spec
    {cx : Cx} {fid : IxCC.Fir.FunId} {vm : VarMap} {jenv : List JEntryL}
    {activeSlots : List Nat} {alts : List IxCC.Own.Plain.Alt}
    {altExprs : List (IxCC.Key.CtorKey × MutExpr Nat)}
    {st0 st1 : LowerState} {key : IxCC.Key.CtorKey}
    {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    {P : IxCC.Own.Plain.Program} {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env}
    {H : IxCC.Own.Heap false} {d : Option Code} {slots : IxCC.Src.NatMap RVal}
    (hal : altsE cx fid vm jenv activeSlots alts st0 = .ok (altExprs, st1))
    (hfind : altExprs.find? (·.1 == key) = none) :
    (∀ k', IxCC.Fir.evalAlts cx.F k' ρf Jf key (eraseAlts alts) (eraseOpt d) =
      match eraseOpt d with | some c => IxCC.Fir.eval cx.F k' ρf Jf c | none => .stuck) ∧
    (∀ k', IxCC.Own.Plain.evalAlts P k' ρo Jo H key alts d slots =
      match d with | some c => IxCC.Own.Plain.eval P k' ρo Jo H c slots | none => .stuck) := by
  induction alts generalizing altExprs st0 with
  | nil =>
    refine ⟨fun k' => ?_, fun k' => ?_⟩
    · cases d <;> simp [eraseAlts, eraseOpt, IxCC.Fir.evalAlts_nil]
    · cases d <;> simp [IxCC.Own.Plain.evalAlts_nil]
  | cons a rest ih =>
    rcases a with ⟨k0, body⟩
    simp only [altsE, bind, StateT.bind, pure, StateT.pure] at hal
    obtain ⟨⟨be0, stA⟩, _, hrest0⟩ := Aiur.except_bind_ok.mp hal
    obtain ⟨⟨restE, stB⟩, hrestE, hdone⟩ := Aiur.except_bind_ok.mp hrest0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
    have hne : k0 ≠ key := by
      intro he; subst he; simp at hfind
    have hbf : (k0 == key) = false := beq_false_of_ne hne
    simp only [List.find?_cons, hbf] at hfind
    obtain ⟨hfir, hown⟩ := ih hrestE hfind
    refine ⟨fun k' => ?_, fun k' => ?_⟩
    · simp only [eraseAlts, IxCC.Fir.evalAlts_cons, hne, ↓reduceIte]
      exact hfir k'
    · simp only [IxCC.Own.Plain.evalAlts_cons, hne, ↓reduceIte]
      exact hown k'

end ConstructHelpers

/-! ## Section 4: `Code` Structural Backward Simulation and Function-Level Soundness -/

section CodeBackward

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 4.1 Clock Monotonicity & Small Helpers -/

private theorem fir_eval_ok_mono {Fprog : IxCC.Fir.Program} {k₁ k₂ : Nat}
    {ρf : IxCC.Fir.Env} {Jf : List IxCC.Fir.JEntry} {c : IxCC.Fir.Code} {w : IxCC.Fir.Val}
    (hle : k₁ ≤ k₂) (h : IxCC.Fir.eval Fprog k₁ ρf Jf c = .ok w) :
    IxCC.Fir.eval Fprog k₂ ρf Jf c = .ok w :=
  (IxCC.Fir.eval_agrees Fprog k₁ k₂ hle ρf Jf c (by rw [h]; intro hc; cases hc)).trans h

private theorem fir_evalCall_ok_mono {Fprog : IxCC.Fir.Program} {k₁ k₂ : Nat}
    {f : IxCC.Fir.FunId} {ws : List IxCC.Fir.Val} {w : IxCC.Fir.Val}
    (hle : k₁ ≤ k₂) (h : IxCC.Fir.evalCall Fprog k₁ f ws = .ok w) :
    IxCC.Fir.evalCall Fprog k₂ f ws = .ok w :=
  (IxCC.Fir.evalCall_agrees Fprog hle f ws (by rw [h]; intro hc; cases hc)).trans h

private theorem own_eval_ok_mono {P : IxCC.Own.Plain.Program} {k₁ k₂ : Nat}
    {ρo : IxCC.Own.Env} {Jo : List JEntry} {H : IxCC.Own.Heap false}
    {c : Code} {slots : IxCC.Src.NatMap RVal} {r : RVal × IxCC.Own.Heap false}
    (hle : k₁ ≤ k₂) (h : IxCC.Own.Plain.eval P k₁ ρo Jo H c slots = .ok r) :
    IxCC.Own.Plain.eval P k₂ ρo Jo H c slots = .ok r :=
  (IxCC.Own.Plain.eval_agrees_slots P k₁ k₂ hle ρo Jo H c slots
    (by rw [h]; intro hc; cases hc)).trans h

private theorem own_evalCall_ok_mono {P : IxCC.Own.Plain.Program} {k₁ k₂ : Nat}
    {f : IxCC.Fir.FunId} {vs : List RVal} {H : IxCC.Own.Heap false}
    {r : RVal × IxCC.Own.Heap false}
    (hle : k₁ ≤ k₂) (h : IxCC.Own.Plain.evalCall P k₁ f vs H = .ok r) :
    IxCC.Own.Plain.evalCall P k₂ f vs H = .ok r :=
  (IxCC.Own.Plain.evalCall_agrees P hle f vs H (by rw [h]; intro hc; cases hc)).trans h

private theorem evalArgsWith_toEvalArgs {prog : MutProgram F}
    {P : String → List (MutSourceValue F) → MutStore F → MutSourceValue F → MutStore F → Prop}
    {locals : MutEnvironment F Nat} :
    ∀ {es : List (MutExpr F)} {s s' : MutStore F} {vs : List (MutSourceValue F)},
      EvalArgsWith prog P locals es s vs s' → EvalArgs prog locals es s vs s'
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons he hrest => .cons he.toEvalExpr (evalArgsWith_toEvalArgs hrest)

private theorem slotName_ne_localName (s n : Nat) : slotName s ≠ localName n := by
  intro h
  have hch := congrArg (fun x => x.toList.head?) h
  simp [slotName, localName] at hch

private theorem liftExcept_ok {α : Type} {e : Except String α} {st st' : LowerState} {a : α}
    (h : liftExcept e st = .ok (a, st')) : e = .ok a ∧ st = st' := by
  cases e with
  | error _ => simp [liftExcept] at h
  | ok v => simp [liftExcept] at h; exact ⟨congrArg Except.ok h.1, h.2⟩

private theorem evalArgsWith_append_inv {prog : MutProgram F}
    {P : String → List (MutSourceValue F) → MutStore F → MutSourceValue F → MutStore F → Prop}
    {locals : MutEnvironment F Nat} {s s' : MutStore F} :
    ∀ {es₁ es₂ : List (MutExpr F)} {vs : List (MutSourceValue F)},
      EvalArgsWith prog P locals (es₁ ++ es₂) s vs s' →
      ∃ vs₁ vs₂ sMid, vs = vs₁ ++ vs₂ ∧ vs₁.length = es₁.length ∧
        EvalArgsWith prog P locals es₁ s vs₁ sMid ∧
        EvalArgsWith prog P locals es₂ sMid vs₂ s'
  | [], _, vs, h => ⟨[], vs, s, rfl, rfl, .nil, h⟩
  | _ :: es₁, es₂, vs, h => by
    cases h with
    | cons he hrest =>
      obtain ⟨vs₁, vs₂, sMid, rfl, hlen, h1, h2⟩ := evalArgsWith_append_inv hrest
      exact ⟨_ :: vs₁, vs₂, sMid, rfl, by simp [hlen], .cons he h1, h2⟩

private theorem evalArgsWith_map_varE {prog : MutProgram F}
    {P : String → List (MutSourceValue F) → MutStore F → MutSourceValue F → MutStore F → Prop}
    {locals : MutEnvironment F Nat} {s s' : MutStore F} :
    ∀ {nms : List String} {vals : List (MutSourceValue F)},
      EvalArgsWith prog P locals ((nms.map varE).map (MutExpr.map Nat.cast)) s vals s' →
      s' = s ∧ vals.length = nms.length ∧
      ∀ (k : Nat) (hk : k < nms.length),
        ∃ hvk : k < vals.length, locals.find? (·.1 == nms[k]) = some (nms[k], vals[k]'hvk)
  | [], vals, h => by
    cases h
    exact ⟨rfl, rfl, fun _ hk => by simp at hk⟩
  | nm :: nms, vals, h => by
    cases h with
    | cons he hrest =>
      simp only [varE, MutExpr.map] at he
      obtain ⟨hlu, rfl⟩ := evalExpr_var_inv he.toEvalExpr
      obtain ⟨rfl, hlen, hget⟩ := evalArgsWith_map_varE hrest
      refine ⟨rfl, by simp [hlen], fun k hk => ?_⟩
      cases k with
      | zero => exact ⟨Nat.zero_lt_succ _, by simpa using hlu⟩
      | succ k =>
        obtain ⟨hvk, hlu'⟩ := hget k (by simpa using hk)
        exact ⟨Nat.succ_lt_succ hvk, by simpa using hlu'⟩

private theorem evalArgs_mem_arg_local {ρo : IxCC.Own.Env} :
    ∀ {args : List IxCC.Fir.Arg} {vs : List RVal}, IxCC.Own.evalArgs ρo args = some vs →
      ∀ v, v ∈ vs → ∃ a, a ∈ args ∧ IxCC.Own.evalArg ρo a = some v
  | [], _, hev, _, hm => by simp [IxCC.Own.evalArgs] at hev; subst hev; cases hm
  | a :: as, vs, hev, v, hm => by
    cases ha : IxCC.Own.evalArg ρo a with
    | none => simp [IxCC.Own.evalArgs, ha] at hev
    | some v0 =>
      cases has : IxCC.Own.evalArgs ρo as with
      | none => simp [IxCC.Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : v0 :: vs' = vs := by simpa [IxCC.Own.evalArgs, ha, has] using hev
        subst this
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨a', hm'', ha'⟩ := evalArgs_mem_arg_local has v hm'
          exact ⟨a', List.mem_cons_of_mem _ hm'', ha'⟩

private theorem evalArgs_mem_split_local {ρo : IxCC.Own.Env} :
    ∀ (bs : List Bool) (args : List IxCC.Fir.Arg) (vs : List RVal),
      IxCC.Own.evalArgs ρo args = some vs →
      ∀ v, v ∈ vs →
        v ∈ selectOwnedVals bs vs ∨
        ∃ a, a ∈ (bs.zip args).filterMap (fun p => if p.1 then some p.2 else none) ∧
          IxCC.Own.evalArg ρo a = some v
  | _, [], _, hev, _, hm => by simp [IxCC.Own.evalArgs] at hev; subst hev; cases hm
  | [], _ :: _, _, _, v, hm => Or.inl (by rw [selectOwnedVals_nil_left]; exact hm)
  | b :: bs, a :: as, vs, hev, v, hm => by
    cases ha : IxCC.Own.evalArg ρo a with
    | none => simp [IxCC.Own.evalArgs, ha] at hev
    | some v0 =>
      cases has : IxCC.Own.evalArgs ρo as with
      | none => simp [IxCC.Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : v0 :: vs' = vs := by simpa [IxCC.Own.evalArgs, ha, has] using hev
        subst this
        cases b with
        | false =>
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact Or.inl List.mem_cons_self
          · rcases evalArgs_mem_split_local bs as vs' has v hm' with h1 | ⟨a', h2, h3⟩
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr ⟨a', by simp [List.zip_cons_cons, h2], h3⟩
        | true =>
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact Or.inr ⟨a, by simp [List.zip_cons_cons], ha⟩
          · rcases evalArgs_mem_split_local bs as vs' has v hm' with h1 | ⟨a', h2, h3⟩
            · exact Or.inl h1
            · exact Or.inr ⟨a', by simp [List.zip_cons_cons, h2], h3⟩

private theorem checkCallBorrowed_zip_local {Γ : Ctx} :
    ∀ {bs : List Bool} {args : List IxCC.Fir.Arg},
      Γ.checkCallBorrowed bs args = .ok () →
      ∀ x, IxCC.Fir.Arg.var x ∈ (bs.zip args).filterMap (fun p => if p.1 then some p.2 else none) →
        Γ.borrowable x = true
  | [], _, _, _, hm => by simp at hm
  | _ :: _, [], _, _, hm => by simp at hm
  | false :: bs, _ :: as, h, x, hm => by
    simp only [Ctx.checkCallBorrowed] at h
    simp only [List.zip_cons_cons, List.filterMap_cons, Bool.false_eq_true, ↓reduceIte] at hm
    exact checkCallBorrowed_zip_local h x hm
  | true :: bs, a :: as, h, x, hm => by
    simp only [List.zip_cons_cons, List.filterMap_cons, ↓reduceIte, List.mem_cons] at hm
    cases a with
    | var y =>
      simp only [Ctx.checkCallBorrowed] at h
      cases hb : Γ.borrowable y with
      | false => simp [hb, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | true =>
        simp only [hb, ↓reduceIte] at h
        rcases hm with hEq | hm'
        · cases hEq; exact hb
        · exact checkCallBorrowed_zip_local h x hm'
    | lit _ | erased =>
      simp only [Ctx.checkCallBorrowed] at h
      rcases hm with hEq | hm'
      · cases hEq
      · exact checkCallBorrowed_zip_local h x hm'

/-! ### 4.2 `Ctx` Structural Helpers (`rset` and `avail`) -/

private theorem take_avail {Γ Γ' : Ctx} {x : IxCC.Fir.Var} (h : Γ.take x = .ok Γ') :
    Γ.avail x = true := by
  rcases Ctx.take_ok h with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
  · simp [Ctx.avail_eq, hi]
  · simp [Ctx.avail_eq, Ctx.tokens_eq, hn]

private theorem take_rset {Γ Γ' : Ctx} {x : IxCC.Fir.Var} (h : Γ.take x = .ok Γ') :
    Γ'.rset = Γ.rset := by
  rcases Ctx.take_ok h with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl

private theorem takeArg_avail {Γ Γ' : Ctx} {a : IxCC.Fir.Arg} (h : Γ.takeArg a = .ok Γ') :
    ∀ y, a = .var y → Γ.avail y = true := by
  intro y hy
  subst hy
  exact take_avail h

private theorem takeArg_rset {Γ Γ' : Ctx} {a : IxCC.Fir.Arg} (h : Γ.takeArg a = .ok Γ') :
    Γ'.rset = Γ.rset := by
  cases a with
  | var _ => exact take_rset h
  | lit _ | erased => simp only [Ctx.takeArg, Except.ok.injEq] at h; subst h; rfl

private theorem takeArgs_avail_rset : ∀ {Γ Γ' : Ctx} {as : List IxCC.Fir.Arg},
    Γ.takeArgs as = .ok Γ' →
    (∀ y, IxCC.Fir.Arg.var y ∈ as → Γ.avail y = true) ∧ Γ'.rset = Γ.rset
  | Γ, Γ', [], h => by
    simp only [Ctx.takeArgs, Except.ok.injEq] at h
    subst h
    exact ⟨(fun _ hm => by cases hm), rfl⟩
  | Γ, Γ', a :: as, h => by
    simp only [Ctx.takeArgs] at h
    obtain ⟨Γ₁, ha, hrest⟩ := Aiur.except_bind_ok.mp h
    obtain ⟨hav, hr⟩ := takeArgs_avail_rset hrest
    have hr1 := takeArg_rset ha
    have hw1 : Ctx.Weaker Γ₁ Γ := by
      cases a with
      | var _ => exact Ctx.take_weaker ha
      | lit _ | erased =>
        simp only [Ctx.takeArg, Except.ok.injEq] at ha
        subst ha; exact Ctx.Weaker.refl _
    refine ⟨fun y hm => ?_, hr.trans hr1⟩
    rcases List.mem_cons.mp hm with hEq | hm'
    · exact takeArg_avail ha y hEq.symm
    · exact hw1.avail (hav y hm')

private theorem promoteResetFields_rset {Γ0 : Ctx} {x : IxCC.Fir.Var} {k : IxCC.Key.CtorKey}
    {xIsDun : Bool} :
    ∀ (fields : List (Option IxCC.Fir.Var)) (idx : Nat) (Γ Γ' : Ctx),
      Ctx.promoteResetFields Γ0 x k xIsDun idx fields Γ = .ok Γ' → Γ'.rset = Γ.rset
  | [], _, _, _, h => by
    simp only [Ctx.promoteResetFields, Except.ok.injEq] at h
    subst h; rfl
  | none :: rest, idx, Γ, Γ', h => promoteResetFields_rset rest (idx + 1) Γ Γ' h
  | some v :: rest, idx, Γ, Γ', h => by
    unfold Ctx.promoteResetFields at h
    by_cases h1 : (v == x) = true
    · simp [h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
      by_cases h2 : (Γ0.projOf.get? v == some (x, k, idx)) = true
      · simp only [h2, ↓reduceIte] at h
        by_cases h3 : Γ0.avail v = true
        · simp only [h3, ↓reduceIte] at h
          have ih := promoteResetFields_rset rest (idx + 1) _ Γ' h
          refine ih.trans ?_
          by_cases hi : Γ.isImm v = true
          · simp [hi]
          · by_cases hd : (xIsDun && Γ.tokens v == 0 && !Γ.isPbrw v) = true
            · simp [hi, hd, Ctx.addUniqOwn]
            · simp [hi, hd, Ctx.addOwn]
        · simp [h3, throw, throwThe, MonadExceptOf.throw] at h
      · simp [h2, throw, throwThe, MonadExceptOf.throw] at h

private theorem reset_extract {Γ Γ' : Ctx} {ctors : List IxCC.Lam.CtorInfo} {s : Nat}
    {x : IxCC.Fir.Var} {ctor : IxCC.Fir.CtorInfo} {fields : List (Option IxCC.Fir.Var)}
    {uniq : Bool} {known : IxCC.Lam.Known}
    (h : Γ.reset ctors s x ctor fields uniq known = .ok Γ') :
    ∃ (cls : Nat) (Γ₁ : Ctx),
      Γ.take x = .ok Γ₁ ∧ Γ.avail x = true ∧
      Γ'.rset = Γ.rset.insert s (cls, uniq) := by
  unfold Ctx.reset at h
  by_cases h1 : (IxCC.Fir.CtorInfo.ofKey ctors ctor.key == some ctor) = true
  · simp only [h1, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h
    by_cases h2 : (known.natZero == some ctor.key || known.natSucc == some ctor.key) = true
    · simp [h2, throw, throwThe, MonadExceptOf.throw] at h
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      cases hcls : Ctx.validReuseCtor ctor with
      | none => simp [hcls, throw, throwThe, MonadExceptOf.throw] at h
      | some cls =>
        simp only [hcls] at h
        by_cases h3 : Γ.rset.contains s = true
        · simp [h3, throw, throwThe, MonadExceptOf.throw] at h
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h4 : (Γ.ctorOf.get? x == some ctor.key) = true
          · simp only [h4, ↓reduceIte] at h
            by_cases h5 : (fields.length == ctor.arity) = true
            · simp only [h5, ↓reduceIte] at h
              by_cases h6 : Γ.isImm x = true
              · simp [h6, throw, throwThe, MonadExceptOf.throw] at h
              · simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
                by_cases h7 : (uniq && !Γ.isUniq x) = true
                · simp [h7, throw, throwThe, MonadExceptOf.throw] at h
                · simp only [h7, Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨Γ₁, ht, hrest⟩ := Aiur.except_bind_ok.mp h
                  obtain ⟨Γ₂, hp, hret⟩ := Aiur.except_bind_ok.mp hrest
                  obtain rfl := Aiur.except_pure_ok.mp hret
                  refine ⟨cls, Γ₁, ht, take_avail ht, ?_⟩
                  show Γ₂.rset.insert s (cls, uniq) = Γ.rset.insert s (cls, uniq)
                  rw [promoteResetFields_rset fields 0 Γ₁ Γ₂ hp, take_rset ht]
            · simp [h5, throw, throwThe, MonadExceptOf.throw] at h
          · simp [h4, throw, throwThe, MonadExceptOf.throw] at h
  · simp [h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem reuse_extract {Γ Γ' : Ctx} {ctors : List IxCC.Lam.CtorInfo} {x : IxCC.Fir.Var}
    {s : Nat} {ctor : IxCC.Fir.CtorInfo} {args : List IxCC.Fir.Arg}
    {uniq : Bool} {known : IxCC.Lam.Known}
    (h : Γ.reuse ctors x s ctor args uniq known = .ok Γ') :
    ∃ (slotCls : Nat) (slotUniq : Bool) (Γ₂ : Ctx),
      Γ.rset.get? s = some (slotCls, slotUniq) ∧
      Γ.takeArgs args = .ok Γ₂ ∧
      (∀ y, IxCC.Fir.Arg.var y ∈ args → Γ.avail y = true) ∧
      Γ'.rset = Γ.rset.erase s := by
  unfold Ctx.reuse at h
  by_cases h0 : Γ.known x = true
  · simp [h0, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h
    by_cases h1 : (IxCC.Fir.CtorInfo.ofKey ctors ctor.key == some ctor) = true
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : (known.natZero == some ctor.key || known.natSucc == some ctor.key) = true
      · simp [h2, throw, throwThe, MonadExceptOf.throw] at h
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        cases hcls : Ctx.validReuseCtor ctor with
        | none => simp [hcls, throw, throwThe, MonadExceptOf.throw] at h
        | some cls =>
          simp only [hcls] at h
          by_cases h3 : (args.length == ctor.arity) = true
          · simp only [h3, ↓reduceIte] at h
            cases hrs : Γ.rset.get? s with
            | none => simp [hrs, throw, throwThe, MonadExceptOf.throw] at h
            | some pair =>
              rcases pair with ⟨slotCls, slotUniq⟩
              simp only [hrs] at h
              by_cases h4 : (slotCls == cls) = true
              · simp only [h4, ↓reduceIte] at h
                by_cases h5 : (uniq && !slotUniq) = true
                · simp [h5, throw, throwThe, MonadExceptOf.throw] at h
                · simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨Γ₂, hta, hret⟩ := Aiur.except_bind_ok.mp h
                  obtain rfl := Aiur.except_pure_ok.mp hret
                  obtain ⟨_, hr1⟩ := takeArgs_avail_rset hta
                  have htaΓ : ∃ Γ₂', Γ.takeArgs args = .ok Γ₂' := by
                    have hgen : ∀ (as : List IxCC.Fir.Arg) (A B A' : Ctx),
                        A.own = B.own → A.imm = B.imm →
                        A.takeArgs as = .ok A' → ∃ B', B.takeArgs as = .ok B' := by
                      intro as
                      induction as with
                      | nil => intro _ B _ _ _ _; exact ⟨B, rfl⟩
                      | cons a as ih =>
                        intro A B A' ho hi hta'
                        simp only [Ctx.takeArgs] at hta' ⊢
                        obtain ⟨A₁, ha', hrest'⟩ := Aiur.except_bind_ok.mp hta'
                        cases a with
                        | lit _ | erased =>
                          simp only [Ctx.takeArg, Except.ok.injEq] at ha' ⊢
                          subst ha'
                          exact ih A B A' ho hi hrest'
                        | var y =>
                          simp only [Ctx.takeArg, Ctx.take] at ha' ⊢
                          by_cases hiy : A.isImm y = true
                          · have hiyB : B.isImm y = true := by simp [Ctx.isImm, ← hi]; exact hiy
                            simp only [hiy, ↓reduceIte, Except.ok.injEq] at ha'
                            subst ha'
                            simp only [hiyB, ↓reduceIte, bind, Except.bind]
                            exact ih A B A' ho hi hrest'
                          · have hni : A.isImm y = false := Bool.eq_false_iff.mpr hiy
                            have hniB : B.isImm y = false := by simp [Ctx.isImm, ← hi]; exact hni
                            simp only [hni, Bool.false_eq_true, ↓reduceIte] at ha'
                            cases hny : A.own.get? y with
                            | none =>
                              simp only [hny] at ha'
                              split at ha' <;> [cases ha'; (split at ha' <;> [cases ha'; (split at ha' <;> cases ha')])]
                            | some m =>
                              cases m with
                              | zero =>
                                simp only [hny] at ha'
                                split at ha' <;> [cases ha'; (split at ha' <;> [cases ha'; (split at ha' <;> cases ha')])]
                              | succ n =>
                                simp only [hny, Except.ok.injEq] at ha'
                                subst ha'
                                have hnyB : B.own.get? y = some (n + 1) := by rw [← ho]; exact hny
                                simp only [hniB, Bool.false_eq_true, ↓reduceIte, hnyB, bind, Except.bind]
                                refine ih _ _ A' ?_ ?_ hrest' <;> simp [ho, hi]
                    exact hgen args { Γ with rset := Γ.rset.erase s } Γ Γ₂ rfl rfl hta
                  obtain ⟨Γ₂', hta'⟩ := htaΓ
                  exact ⟨slotCls, slotUniq, Γ₂', rfl, hta', (takeArgs_avail_rset hta').1, hr1⟩
              · simp [h4, throw, throwThe, MonadExceptOf.throw] at h
          · simp [h3, throw, throwThe, MonadExceptOf.throw] at h
    · simp [h1, throw, throwThe, MonadExceptOf.throw] at h

private theorem dropSlot_extract {Γ Γ' : Ctx} {s : Nat} (h : Γ.dropSlot s = .ok Γ') :
    ∃ cls u, Γ.rset.get? s = some (cls, u) ∧ Γ'.rset = Γ.rset.erase s := by
  unfold Ctx.dropSlot at h
  by_cases hc : Γ.rset.contains s = true
  · simp only [hc, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    subst h
    cases hrs : Γ.rset.get? s with
    | none => simp [IxCC.Src.NatMap.contains, hrs] at hc
    | some pair => rcases pair with ⟨cls, u⟩; exact ⟨cls, u, rfl, rfl⟩
  · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem ensureUnique_extract {Γ Γ' : Ctx} {dst src : IxCC.Fir.Var}
    (h : Γ.ensureUnique dst src = .ok Γ') :
    Γ.avail src = true ∧ Γ'.rset = Γ.rset ∧
    (Γ.isImm src = true ∨ ∃ Γ₁, Γ.take src = .ok Γ₁) := by
  unfold Ctx.ensureUnique at h
  by_cases hk : Γ.known dst = true
  · simp [hk, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hk, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h
    by_cases himm : Γ.isImm src = true
    · simp only [himm, ↓reduceIte, Except.ok.injEq] at h
      subst h
      refine ⟨by simp [Ctx.avail_eq, himm], ?_, Or.inl himm⟩
      cases Γ.isUniq src <;> rfl
    · simp only [himm, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨Γ₁, ht, hret⟩ := Aiur.except_bind_ok.mp h
      obtain rfl := Aiur.except_pure_ok.mp hret
      exact ⟨take_avail ht, by show Γ₁.rset = Γ.rset; exact take_rset ht, Or.inr ⟨Γ₁, ht⟩⟩

private theorem markImm_rset : ∀ (Γ : Ctx) (us : List ArgUse) (as : List IxCC.Fir.Arg),
    (markImm Γ us as).rset = Γ.rset
  | _, [], _ => rfl
  | _, _ :: _, [] => by simp [markImm]
  | Γ, .imm :: us, .var y :: as => by
    simpa [markImm, Ctx.setImmUniq] using markImm_rset (Γ.setImmUniq y) us as
  | Γ, .imm :: us, .lit _ :: as => by simpa [markImm] using markImm_rset Γ us as
  | Γ, .imm :: us, .erased :: as => by simpa [markImm] using markImm_rset Γ us as
  | Γ, .read :: us, _ :: as => by simpa [markImm] using markImm_rset Γ us as
  | Γ, .consume :: us, _ :: as => by simpa [markImm] using markImm_rset Γ us as

private theorem takeConsumed_rset : ∀ (us : List ArgUse) (args : List IxCC.Fir.Arg) (A B : Ctx),
    takeConsumed A us args = .ok B → B.rset = A.rset
  | [], _, A, B, hc => by simp only [takeConsumed, Except.ok.injEq] at hc; subst hc; rfl
  | _ :: _, [], A, B, hc => by simp only [takeConsumed, Except.ok.injEq] at hc; subst hc; rfl
  | .consume :: us, .var y :: as, A, B, hc => by
    simp only [takeConsumed] at hc
    obtain ⟨A₁, ht, hrest⟩ := Aiur.except_bind_ok.mp hc
    exact (takeConsumed_rset us as A₁ B hrest).trans (take_rset ht)
  | .consume :: us, .lit _ :: as, A, B, hc => takeConsumed_rset us as A B hc
  | .consume :: us, .erased :: as, A, B, hc => takeConsumed_rset us as A B hc
  | .imm :: us, _ :: as, A, B, hc => takeConsumed_rset us as A B hc
  | .read :: us, _ :: as, A, B, hc => takeConsumed_rset us as A B hc

private theorem bindStep_rset_eq {Γ Γ' : Ctx} {x : IxCC.Fir.Var} {r : IxCC.Fir.Rhs}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {ctors : List IxCC.Lam.CtorInfo} {duns : DunSigs}
    (h : bindStep Γ x r borrows uniqs ctors false duns = .ok Γ') :
    Γ'.rset = Γ.rset := by
  cases r with
  | arg a =>
    cases a with
    | var y =>
      simp only [bindStep, bindCtx] at h
      by_cases hi : Γ.isImm y = true
      · simp only [hi, ↓reduceIte, Except.ok.injEq] at h
        subst h; cases Γ.isUniq y <;> rfl
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hpb : (Γ.tokens y == 0 && Γ.isPbrw y) = true
        · simp only [hpb, ↓reduceIte, Except.ok.injEq] at h; subst h; rfl
        · simp only [hpb, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨Γ₁, ht, hret⟩ := Aiur.except_bind_ok.mp h
          obtain rfl := Aiur.except_pure_ok.mp hret
          have hr1 := take_rset ht
          cases (Γ.isUniq y && Γ.tokens y == 1) <;> exact hr1
    | lit _ | erased =>
      simp only [bindStep, bindCtx, Except.ok.injEq] at h; subst h; rfl
  | ctor c as =>
    simp only [bindStep, bindCtx] at h
    by_cases h0 : (c.arity == 0) = true
    · simp only [h0, ↓reduceIte, Except.ok.injEq] at h
      subst h; cases ctor0Valid ctors c <;> rfl
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨Γ₁, ht, hret⟩ := Aiur.except_bind_ok.mp h
      obtain rfl := Aiur.except_pure_ok.mp hret
      exact (takeArgs_avail_rset ht).2
  | proj y key i =>
    simp only [bindStep, bindCtx] at h
    obtain ⟨⟨⟩, _, hrest⟩ := Aiur.except_bind_ok.mp h
    obtain rfl := Aiur.except_pure_ok.mp hrest
    by_cases hi : Γ.isImm y = true
    · simp [hi, Ctx.setProj, Ctx.setImmUniq]
    · by_cases hpb : Γ.isPbrw y = true <;> simp [hi, hpb, Ctx.setProj, Ctx.setPbrw, Ctx.setBorrow]
  | prim op as =>
    simp only [bindStep, primStep] at h
    obtain ⟨⟨⟩, _, hrest1⟩ := Aiur.except_bind_ok.mp h
    obtain ⟨Γ₁, hcons, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
    obtain ⟨⟨⟩, _, hret⟩ := Aiur.except_bind_ok.mp hrest2
    have htr := takeConsumed_rset _ _ _ _ hcons
    have hmr := markImm_rset Γ₁ (primSig ctors op as.length false).args as
    have hrel : (if (primSig ctors op as.length false).release = true then
        (markImm Γ₁ (primSig ctors op as.length false).args as).release
      else markImm Γ₁ (primSig ctors op as.length false).args as).rset = Γ.rset := by
      cases (primSig ctors op as.length false).release <;> exact hmr.trans htr
    have hcut : ((if (primSig ctors op as.length false).release = true then
        (markImm Γ₁ (primSig ctors op as.length false).args as).release
      else markImm Γ₁ (primSig ctors op as.length false).args as).cutDunIf
        (primSig ctors op as.length false).shareRead).rset = Γ.rset := by
      cases (primSig ctors op as.length false).shareRead <;> exact hrel
    cases hres : (primSig ctors op as.length false).result with
    | imm => simp only [hres] at hret; obtain rfl := Aiur.except_pure_ok.mp hret; exact hcut
    | fresh b =>
      cases b <;> (simp only [hres] at hret; obtain rfl := Aiur.except_pure_ok.mp hret; exact hcut)
    | borrowed _ => simp only [hres] at hret; obtain rfl := Aiur.except_pure_ok.mp hret; exact hcut
  | call g as =>
    simp only [bindStep, bindCtx] at h
    obtain ⟨Γ₁, ht, hrest⟩ := Aiur.except_bind_ok.mp h
    obtain ⟨⟨⟩, _, hret⟩ := Aiur.except_bind_ok.mp hrest
    obtain rfl := Aiur.except_pure_ok.mp hret
    have hw := (Ctx.clearBorrowedUniq_weaker Γ₁ (borrows.getD g []) as).trans
      (Ctx.takeOwnedUniqueArgs_weaker ht)
    cases (uniqs.getD g ([], false)).2 <;> exact hw.rset

private theorem inc_extract {Γ Γ' : Ctx} {x : IxCC.Fir.Var} {n : Nat} (h : Γ.inc x n = .ok Γ') :
    Γ.avail x = true ∧ Γ'.rset = Γ.rset := by
  obtain ⟨_, hcase⟩ := Ctx.inc_ok h
  rcases hcase with ⟨hi, rfl⟩ | ⟨_, hp | hpb, rfl⟩ | ⟨_, _, _, hb, rfl⟩
  · exact ⟨by simp [Ctx.avail_eq, hi], rfl⟩
  · exact ⟨by simp [Ctx.avail_eq, hp], rfl⟩
  · exact ⟨by simp [Ctx.avail_eq, hpb], rfl⟩
  · exact ⟨by simp [Ctx.avail_eq, hb], rfl⟩

private theorem dec_extract {Γ Γ' : Ctx} {x : IxCC.Fir.Var} (h : Γ.dec x = .ok Γ') :
    Γ.avail x = true ∧ Γ'.rset = Γ.rset := by
  obtain ⟨Γ₁, ht, rfl⟩ := Ctx.dec_ok h
  exact ⟨take_avail ht, by show Γ₁.rset = Γ.rset; exact take_rset ht⟩

/-! ### 4.3 `CodePost` and Unified `FnInv` -/

/-- Backward soundness postcondition for evaluating a lowered `Own.Plain.Code` expression. -/
private def CodePost (P : IxCC.Own.Plain.Program) (allowUniqReset : Bool)
    (H : IxCC.Own.Heap false) (external : Nat → Nat) (priv : Nat → Prop)
    (retUniq retDun : Bool)
    (ρf : IxCC.Fir.Env) (ρo : IxCC.Own.Env)
    (Jf : List IxCC.Fir.JEntry) (Jo : List JEntry)
    (c : Code) (slots : IxCC.Src.NatMap RVal)
    (φ : Nat → Option Nat)
    (heap : MutHeap F) (mvRes : MutSourceValue F) (after : MutStore F) : Prop :=
  after.1 = heap ∧
  ∃ (k : Nat) (w : IxCC.Fir.Val) (v : RVal) (H' : IxCC.Own.Heap false)
    (st' : PhysState) (φ' : Nat → Option Nat) (fl' : List Nat) (pv : PhysVal),
    IxCC.Fir.eval P.source k ρf Jf (eraseCode c) = .ok w ∧
    IxCC.Own.Plain.eval P k ρo Jo H c slots = .ok (v, H') ∧
    IxCC.Own.Proof.Den H' v w ∧
    Balance H' external [v] ∧
    ReachablePreserved H H' external ∧
    PrivPreserved H H' priv ∧
    (∀ l, priv l → v ≠ .loc l) ∧
    (retUniq = true → UniqVal P.source.ctors H' external [v] v allowUniqReset) ∧
    (retDun = true → DeepUniqVal P.source.ctors H' external [v] v allowUniqReset) ∧
    SimHeap H' st' φ' fl' ∧
    ValRel φ' v pv ∧
    EncVal P.source.ctors pv mvRes ∧
    RamRel P.source.ctors st' after.2 ∧
    HeapNoResurrect H H' ∧
    AddrSubmap H φ φ'

/-- Unified function-call invariant for `evalFn_strong_ind`, covering both user functions
`funName g` and lifted join-point functions `ji.fnName`. -/
private def FnInv (P : IxCC.Own.Plain.Program) (prog : MutProgram F)
    (allowUniqReset : Bool) (duns : DunSigs)
    (name : String) (args : List (MutSourceValue F)) (before : MutStore F)
    (result : MutSourceValue F) (after : MutStore F) : Prop :=
  -- (1) User function `funName g`
  (∀ (g : IxCC.Fir.FunId) (fd : IxCC.Fir.Fun)
      (H : IxCC.Own.Heap false) (st : PhysState) (φ : Nat → Option Nat) (fl : List Nat)
      (external : Nat → Nat) (priv : Nat → Prop)
      (vs : List RVal) (ws : List IxCC.Fir.Val) (pvs : List PhysVal)
      (argVals : List (MutSourceValue F)) (heap : MutHeap F) (ram : MutRam F),
    name = funName g →
    args = flPtr :: argVals →
    before = (heap, ram) →
    g < P.source.size →
    P.source.fun? g = some fd →
    vs.length = fd.params.length →
    SimHeap H st φ fl →
    RamRel P.source.ctors st ram →
    IxCC.Sem.Forall2 (IxCC.Own.Proof.Den H) vs ws →
    List.Forall₂ (ValRel φ) vs pvs →
    List.Forall₂ (EncVal P.source.ctors) pvs argVals →
    Balance H external (selectOwnedVals (P.borrows.getD g []) vs) →
    (∀ v, v ∈ selectBorrowedVals (P.borrows.getD g []) vs → ReachableFrom H external v) →
    (∀ v, v ∈ selectUniqueVals (P.borrows.getD g []) (P.uniqs.getD g ([], false)).1 vs →
      UniqVal P.source.ctors H external (selectOwnedVals (P.borrows.getD g []) vs) v allowUniqReset) →
    (∀ v, v ∈ selectUniqueVals (P.borrows.getD g [])
        (zipAnd (P.uniqs.getD g ([], false)).1 (duns.getD g ([], false)).1) vs →
      DunVal P.source.ctors H external (selectOwnedVals (P.borrows.getD g []) vs) v allowUniqReset) →
    IsoClosed H priv →
    (∀ l, priv l → ∀ v, v ∈ vs → v ≠ .loc l) →
    after.1 = heap ∧
    ∃ (k : Nat) (w : IxCC.Fir.Val) (v : RVal) (H' : IxCC.Own.Heap false)
      (st' : PhysState) (φ' : Nat → Option Nat) (fl' : List Nat) (pv : PhysVal),
      IxCC.Fir.evalCall P.source k g ws = .ok w ∧
      IxCC.Own.Plain.evalCall P k g vs H = .ok (v, H') ∧
      IxCC.Own.Proof.Den H' v w ∧
      Balance H' external [v] ∧
      ReachablePreserved H H' external ∧
      PrivPreserved H H' priv ∧
      (∀ l, priv l → v ≠ .loc l) ∧
      ((P.uniqs.getD g ([], false)).2 = true →
        UniqVal P.source.ctors H' external [v] v allowUniqReset) ∧
      ((duns.getD g ([], false)).2 = true →
        DeepUniqVal P.source.ctors H' external [v] v allowUniqReset) ∧
      SimHeap H' st' φ' fl' ∧
      ValRel φ' v pv ∧
      EncVal P.source.ctors pv result ∧
      RamRel P.source.ctors st' after.2 ∧
      HeapNoResurrect H H' ∧
      AddrSubmap H φ φ') ∧
  -- (2) Lifted join-point function `ji.fnName`
  (∀ (fid : IxCC.Fir.FunId) (ji : JEntryL)
      (ef : IxCC.Fir.JEntry) (restf : List IxCC.Fir.JEntry)
      (eo : JEntry) (resto : List JEntry)
      (vm_d : VarMap) (jenv_d : List JEntryL) (nextL_d : Nat)
      (paramNames : List String) (bodyExpr : MutExpr Nat) (st1 st2 : LowerState)
      (H : IxCC.Own.Heap false) (st : PhysState) (φ : Nat → Option Nat) (fl : List Nat)
      (external : Nat → Nat) (priv : Nat → Prop) (retUniq retDun : Bool)
      (live : List IxCC.Fir.Var) (Γb : Ctx) (Δb : JCtx) (jUniqs : JUniq) (jDuns : JDun)
      (owned' : List RVal) (lexb : Joins)
      (capVals argVals : List (MutSourceValue F)) (vs : List RVal) (ws : List IxCC.Fir.Val)
      (heap : MutHeap F) (ram : MutRam F),
    name = ji.fnName →
    args = flPtr :: (capVals ++ argVals) →
    before = (heap, ram) →
    capVals.length = ji.capNames.length →
    argVals.length = paramNames.length →
    prog.findFunction? ji.fnName = some (({
      name := ji.fnName
      params := (flParamName, mutOptCellTy) :: (ji.capNames ++ paramNames).map (·, valTy)
      result := valTy
      body := bodyExpr
      isMutable := true
      noMemoize := false } : MutFunction Nat).map Nat.cast) →
    st1.nextLocal = nextL_d + eo.params.length →
    codeE ⟨P.source⟩ fid (bindVm vm_d eo.params paramNames)
      (if eo.isRec then ji :: jenv_d else jenv_d) [] eo.body st1 = .ok (bodyExpr, st2) →
    (∀ func ∈ st2.lifted, prog.findFunction? func.name = some (func.map Nat.cast)) →
    OwnedState (signatures P.source) H external live Γb
      (IxCC.Fir.bindAll ef.env ef.params ws) (IxCC.Own.bindAll eo.env eo.params vs)
      owned' lexb Δb (ef.after restf) (eo.after resto)
      P.borrows P.uniqs retUniq P.source.ctors P.source.known priv .leaf []
      jUniqs allowUniqReset duns retDun jDuns →
    checkCode Δb Γb eo.body P.borrows P.uniqs retUniq P.source.ctors P.source.known
      jUniqs allowUniqReset false duns retDun jDuns = .ok () →
    eraseCode eo.body = ef.body →
    scopeOk (signatures P.source) live (stackArities (ef.after restf)) ef.body = true →
    SimHeap H st φ fl →
    RamRel P.source.ctors st ram →
    EnvRel P.source.ctors H st1.nextLocal (IxCC.Own.bindAll eo.env eo.params vs)
      (bindVm vm_d eo.params paramNames) φ
      ((flParamName, flPtr) :: (ji.capNames ++ paramNames).zip (capVals ++ argVals)) →
    JEnvRel P.source prog fid H φ st1.nextLocal
      ((flParamName, flPtr) :: (ji.capNames ++ paramNames).zip (capVals ++ argVals))
      (if eo.isRec then ji :: jenv_d else jenv_d) (ef.after restf) (eo.after resto) →
    CodePost P allowUniqReset H external priv retUniq retDun
      (IxCC.Fir.bindAll ef.env ef.params ws) (IxCC.Own.bindAll eo.env eo.params vs)
      (ef.after restf) (eo.after resto) eo.body .leaf φ heap result after)

/-! ### 4.4 Structural Backward Simulation on `Code` (All 13 Constructors) -/

private theorem evalCode_backward_aux
    {P : IxCC.Own.Plain.Program} {prog : MutProgram F}
    {allowUniqReset : Bool} {duns : DunSigs}
    (sc : PrimSpec.SmallCast F)
    (rt : RuntimeEnv P.source.ctors prog)
    (_hdom : contractProgramDomain P.source = true)
    (hpins : BoolPinsOk P.source)
    (fid : IxCC.Fir.FunId) :
    ∀ (fuel : Nat)
      {c : Code}
      {H : IxCC.Own.Heap false} {st : PhysState} {φ : Nat → Option Nat} {fl : List Nat}
      {external : Nat → Nat} {priv : Nat → Prop} {retUniq retDun : Bool}
      {live : List IxCC.Fir.Var} {Γ : Ctx} {Δ : JCtx} {jUniqs : JUniq} {jDuns : JDun}
      {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env} {owned : List RVal}
      {slots : IxCC.Src.NatMap RVal} {slotVals : List RVal}
      {lex : Joins} {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
      {vm : VarMap} {jenv : List JEntryL} {activeSlots : List Nat}
      {st0 st1 : LowerState} {e : MutExpr Nat}
      {locals : MutEnvironment F Nat} {heap : MutHeap F} {ram : MutRam F}
      {mvRes : MutSourceValue F} {after : MutStore F}
      (_hsz : c.size ≤ fuel)
      (_host : OwnedState (signatures P.source) H external live Γ ρf ρo owned lex Δ Jf Jo
        P.borrows P.uniqs retUniq P.source.ctors P.source.known priv slots slotVals
        jUniqs allowUniqReset duns retDun jDuns)
      (_hscope : scopeOk (signatures P.source) live (stackArities Jf) (eraseCode c) = true)
      (_htyped : checkCode Δ Γ c P.borrows P.uniqs retUniq P.source.ctors P.source.known
        jUniqs allowUniqReset false duns retDun jDuns = .ok ())
      (_hcode : codeE ⟨P.source⟩ fid vm jenv activeSlots c st0 = .ok (e, st1))
      (_hlifted : ∀ func ∈ st1.lifted, prog.findFunction? func.name = some (func.map Nat.cast))
      (_hsim : SimHeap H st φ fl)
      (_hram : RamRel P.source.ctors st ram)
      (_hflLoc : locals.find? (·.1 == flParamName) = some (flParamName, flPtr))
      (_henv : EnvRel P.source.ctors H st0.nextLocal ρo vm φ locals)
      (_hslots : SlotEnvRel Γ slots φ locals)
      (_hjenv : JEnvRel P.source prog fid H φ st0.nextLocal locals jenv Jf Jo)
      (_hev : EvalExprWith prog (FnInv P prog allowUniqReset duns) locals
        (e.map Nat.cast) (heap, ram) mvRes after),
      CodePost P allowUniqReset H external priv retUniq retDun ρf ρo Jf Jo c slots φ
        heap mvRes after := by
  intro fuel
  induction fuel with
  | zero =>
    intro c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsz
    cases c <;> simp [Code.size] at hsz
  | succ fuel ih =>
    intro c H st φ fl external priv retUniq retDun live Γ Δ jUniqs jDuns
      ρf ρo owned slots slotVals lex Jf Jo vm jenv activeSlots st0 st1 e
      locals heap ram mvRes after hsz host hscope htyped hcode hlifted
      hsim hram hflLoc henv hslots hjenv hev
    match c with
  | .act (.inc x n) c' =>
    obtain ⟨Γ', hc, htyped'⟩ := checkCode_inc htyped
    obtain ⟨hax, hrsetEq⟩ := inc_extract hc
    obtain ⟨v, H₁, owned₁, rfl, hvx, _, hact, host₁, _, hreach₁, _, hpriv₁⟩ :=
      inc_step_refs host hc
    simp only [codeE] at hcode
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at hcode
    | some nx =>
      simp only [hlu] at hcode
      by_cases hlt : (1 < natLimit) = true
      · simp only [hlt, ↓reduceIte, pure, StateT.pure, Except.pure, bind, StateT.bind,
          Except.bind] at hcode
        obtain ⟨⟨ke, st'⟩, hcode', hdone⟩ := Aiur.except_bind_ok.mp hcode
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
        simp only [seqE, MutExpr.map, MutPattern.map, litE, varE, List.map_cons,
          List.map_nil] at hev
        cases hev with
        | @letValue _ _ _ _ _ _ midStore _ _ _ hcall hpat hcont =>
          rcases midStore with ⟨heap₁, ram₁⟩
          simp only [MutPattern.bindings, Option.some.injEq] at hpat
          subst hpat
          simp only [List.nil_append] at hcont
          cases hcall with
          | call hargs hfn _ =>
            cases hargs with
            | cons hnx hargs1 =>
              cases hargs1 with
              | cons hlit hargs2 =>
                cases hargs2
                obtain ⟨pv, mv, hloc, hvr, henc⟩ := henv.availRel_of_ownedState host x nx v hlu hax hvx
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hnx.toEvalExpr hloc
                cases hlit with
                | literal =>
                  obtain ⟨hheap₁, _, st₁, hrcInc, hram₁⟩ :=
                    rt_rc_inc_spec sc rt hfn hram henc (by unfold natLimit; omega)
                  have hincH : IxCC.Own.Rc.inc H v 1 = some H₁ := by
                    simp only [evalAction, hvx] at hact
                    cases hi : IxCC.Own.Rc.inc H v 1 with
                    | none => simp [hi, IxCC.Sem.Result.ofOption] at hact
                    | some Hx =>
                      simp only [hi, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq] at hact
                      subst hact; rfl
                  obtain ⟨st₁', hrcInc', hsim₁, _, _⟩ := simHeap_inc hsim hvr hincH
                  rw [hrcInc, Option.some.injEq] at hrcInc'
                  subst hrcInc'
                  have hnr₁ : HeapNoResurrect H H₁ := HeapNoResurrect.of_inc hincH
                  have hsub₁ : AddrSubmap H φ φ := AddrSubmap.refl H φ
                  have henv₁ := henv.transport hsim₁ hnr₁ hsub₁
                  have hjenv₁ := hjenv.transport hsim₁ hnr₁ hsub₁
                  have hslots₁ : SlotEnvRel Γ' slots φ locals :=
                    hslots.transport_submap hsim hsim₁ hsub₁
                      (fun s cls u hrs => hrsetEq ▸ hrs)
                      (fun s cls u sv hrs hsv l hl => ownedState_rset_live host₁ hrs hsv hl)
                  subst hheap₁
                  have hpost := ih (by simp only [Code.size] at hsz; omega) host₁ (by simpa [eraseCode] using hscope)
                    htyped' hcode' hlifted hsim₁ hram₁ hflLoc henv₁ hslots₁ hjenv₁ hcont
                  obtain ⟨haHeap, k, w, vr, H', st', φ', fl', pvr,
                    hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
                    hsim', hvr', henc', hram', hnr2, hsub2⟩ := hpost
                  refine ⟨haHeap, k, w, vr, H', st', φ', fl', pvr,
                    hfir, by rw [eval_act, hact, IxCC.Sem.Result.bind_ok]; exact hown,
                    hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
                    hsim', hvr', henc', hram', hnr₁.trans hnr2, hsub₁.trans hnr₁.1 hsub2⟩
      · exact absurd (by decide) hlt
  | .act (.dec x) c' =>
    obtain ⟨Γ', hc, htyped'⟩ := checkCode_dec htyped
    obtain ⟨hax, hrsetEq⟩ := dec_extract hc
    obtain ⟨v, H₁, owned₁, hvx, hsame, hact, host₁, _, hreach₁, hpriv₁⟩ :=
      dec_step_refs host hc
    simp only [codeE] at hcode
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at hcode
    | some nx =>
      simp only [hlu, bind, StateT.bind, pure, StateT.pure] at hcode
      obtain ⟨⟨ke, st'⟩, hcode', hdone⟩ := Aiur.except_bind_ok.mp hcode
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
      simp only [seqE, MutExpr.map, MutPattern.map, varE, List.map_cons, List.map_nil] at hev
      cases hev with
      | @letValue _ _ _ _ _ _ midStore _ _ _ hcall hpat hcont =>
        rcases midStore with ⟨heap₁, ram₁⟩
        simp only [MutPattern.bindings, Option.some.injEq] at hpat
        subst hpat
        simp only [List.nil_append] at hcont
        cases hcall with
        | call hargs hfn _ =>
          cases hargs with
          | cons hfl hargs1 =>
            cases hargs1 with
            | cons hnx hargs2 =>
              cases hargs2
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hfl.toEvalExpr hflLoc
              obtain ⟨pv, mv, hloc, hvr, henc⟩ := henv.availRel_of_ownedState host x nx v hlu hax hvx
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hnx.toEvalExpr hloc
              obtain ⟨hheap₁, _, fuel, st₁, hdecPhys, hram₁⟩ := rt_rc_dec_spec sc rt hfn hram henc
              have hdropH : dropAll H [v] = some H₁ := by
                simp only [evalAction, hvx] at hact
                cases hd : dropAll H [v] with
                | none => simp [hd, IxCC.Sem.Result.ofOption] at hact
                | some Hx =>
                  simp only [hd, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq] at hact
                  subst hact; rfl
              have hbalV : Balance H (holdRoots external (owned₁ ++ slotVals)) [v] := by
                apply IxCC.Own.Rc.balance_hold.mp
                refine SameRefs.balance ?_ host.counts
                intro k
                have := hsame k
                simp only [refsIn_append, refsIn] at this ⊢
                omega
              obtain ⟨H₁', st₁', φ₁, fl₁, hdropH', hdecPhys', hsim₁, _, _, hφSub, _, _, _⟩ :=
                simHeap_dropAll H [v] hsim hbalV (.cons hvr .nil) (Nat.le_refl _)
              rw [hdropH, Option.some.injEq] at hdropH'
              subst hdropH'
              have hstEq : st₁ = st₁' := rcDecList_det hdecPhys hdecPhys'
              subst hstEq
              have hnr₁ : HeapNoResurrect H H₁ := HeapNoResurrect.of_dropAll H [v] hdropH
              have hsub₁ : AddrSubmap H φ φ₁ := fun k a _ hφ' => hφSub k a hφ'
              have henv₁ := henv.transport hsim₁ hnr₁ hsub₁
              have hjenv₁ := hjenv.transport hsim₁ hnr₁ hsub₁
              have hslots₁ : SlotEnvRel Γ' slots φ₁ locals :=
                hslots.transport_submap hsim hsim₁ hsub₁
                  (fun s cls u hrs => hrsetEq ▸ hrs)
                  (fun s cls u sv hrs hsv l hl => ownedState_rset_live host₁ hrs hsv hl)
              subst hheap₁
              have hpost := ih (by simp only [Code.size] at hsz; omega) host₁ (by simpa [eraseCode] using hscope)
                htyped' hcode' hlifted hsim₁ hram₁ hflLoc henv₁ hslots₁ hjenv₁ hcont
              obtain ⟨haHeap, k, w, vr, H', st', φ', fl', pvr,
                hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
                hsim', hvr', henc', hram', hnr2, hsub2⟩ := hpost
              refine ⟨haHeap, k, w, vr, H', st', φ', fl', pvr,
                hfir, by rw [eval_act, hact, IxCC.Sem.Result.bind_ok]; exact hown,
                hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
                hsim', hvr', henc', hram', hnr₁.trans hnr2, hsub₁.trans hnr₁.1 hsub2⟩
  | .reset s x ctor fields uniq c' =>
    obtain ⟨hallow, Γ', hreset, htyped'⟩ := checkCode_reset_full htyped
    obtain ⟨cls, Γ₁, ht, hax, hrsetEq⟩ := reset_extract hreset
    obtain ⟨sv, H₁, owned₁, slotVals₁, hevReset, host₁, hreach₁, hpriv₁⟩ :=
      reset_step host hreset hallow
    obtain ⟨vx, _, owned_rest, hvx, _, _, _, hsameTake, _⟩ := take_sem host.takeInv ht
    have hbalV : Balance H external (vx :: (owned_rest ++ slotVals)) :=
      (SameRefs.append hsameTake (SameRefs.refl slotVals)).balance host.counts
    simp only [codeE] at hcode
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at hcode
    | some nx =>
      simp only [hlu, bind, StateT.bind, pure, StateT.pure] at hcode
      obtain ⟨⟨re, stR⟩, hreL, hrest1⟩ := Aiur.except_bind_ok.mp hcode
      obtain ⟨hre, rfl⟩ := liftExcept_ok hreL
      obtain ⟨⟨ke, st'⟩, hcode', hdone⟩ := Aiur.except_bind_ok.mp hrest1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
      simp only [letE, MutExpr.map, MutPattern.map] at hev
      cases hev with
      | @letValue _ _ _ _ _ _ midStore _ mvSlot _ hreEv hpat hcont =>
        rcases midStore with ⟨heap₁, ram₁⟩
        simp only [MutPattern.bindings, Option.some.injEq] at hpat
        subst hpat
        simp only [List.cons_append, List.nil_append] at hcont
        obtain ⟨pv, mv, hloc, hvr, henc⟩ := henv.availRel_of_ownedState host x nx vx hlu hax hvx
        obtain ⟨hheap₁, opt, st₁, φ₁, fl₁, hmvOpt, hsim₁, hram₁, hslotRel, hφSub⟩ :=
          evalExpr_resetE_backward (cx := ⟨P.source⟩) sc rt hsim hram hflLoc hloc hvx hvr henc
            hbalV hre hevReset hreEv.toEvalExpr
        subst hheap₁; subst hmvOpt
        have hnr₁ : HeapNoResurrect H H₁ := HeapNoResurrect.of_evalResetMask hevReset
        have hsub₁ : AddrSubmap H φ φ₁ := fun k a hlt hφ' => hφSub k a hlt hφ'
        have hneLocal : ∀ n < st0.nextLocal, slotName s ≠ localName n :=
          fun n _ => slotName_ne_localName s n
        have henv₁ := (henv.transport hsim₁ hnr₁ hsub₁).extend_locals_fresh
          (mvNew := encOptCell opt) hneLocal
        have hjenv₁ := (hjenv.transport hsim₁ hnr₁ hsub₁).extend_locals_fresh
          (mvNew := encOptCell opt) hneLocal
        have hslots₁ : SlotEnvRel Γ' (slots.insert s sv) φ₁ ((slotName s, encOptCell opt) :: locals) :=
          hslots.insert_fresh hsim hsim₁ hsub₁ hrsetEq hslotRel
            (fun s' cls' u' sv' hne hrs' hsv' l hl =>
              ownedState_rset_live host₁ hrs'
                (by rw [IxCC.Src.NatMap.get?_insert_ne _ _ hne]; exact hsv') hl)
        have hflLoc₁ : ((slotName s, encOptCell opt) :: locals).find? (·.1 == flParamName) =
            some (flParamName, flPtr) := by
          simp [beq_false_of_ne (slotName_ne_fl s), hflLoc]
        have hpost := ih (by simp only [Code.size] at hsz; omega) host₁ (by simpa [eraseCode] using hscope)
          htyped' hcode' hlifted hsim₁ hram₁ hflLoc₁ henv₁ hslots₁ hjenv₁ hcont
        obtain ⟨haHeap, k, w, vr, H', st', φ', fl', pvr,
          hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
          hsim', hvr', henc', hram', hnr2, hsub2⟩ := hpost
        refine ⟨haHeap, k, w, vr, H', st', φ', fl', pvr,
          hfir, by rw [eval_reset, hevReset, IxCC.Sem.Result.bind_ok]; exact hown,
          hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
          hsim', hvr', henc', hram', hnr₁.trans hnr2, hsub₁.trans hnr₁.1 hsub2⟩
  | .reuse x s ctor args uniq c' =>
    have parts : x ∉ live ∧ rhsIn (signatures P.source) live (.ctor ctor args) = true ∧
        scopeOk (signatures P.source) (live ++ [x]) (stackArities Jf) (eraseCode c') = true := by
      simpa [eraseCode, scopeOk, Bool.and_eq_true, and_assoc] using hscope
    obtain ⟨hx, _, hscope'⟩ := parts
    obtain ⟨Γ', hreuse, htyped'⟩ := checkCode_reuse htyped
    obtain ⟨slotCls, slotUniq, Γ₂, hrs, hta, havArgs, hrsetEq⟩ := reuse_extract hreuse
    simp only [codeE] at hcode
    by_cases hact : activeSlots.contains s = true
    · simp only [hact, ↓reduceIte, pure, StateT.pure, bind, StateT.bind] at hcode
      obtain ⟨⟨re, stR⟩, hreL, hrest1⟩ := Aiur.except_bind_ok.mp hcode
      obtain ⟨hre, rfl⟩ := liftExcept_ok hreL
      obtain ⟨⟨nx, stA⟩, hfresh, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
      obtain ⟨⟨ke, st'⟩, hcode', hdone⟩ := Aiur.except_bind_ok.mp hrest2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
      simp only [freshLocal, Except.ok.injEq, Prod.mk.injEq] at hfresh
      obtain ⟨rfl, rfl⟩ := hfresh
      simp only [letE, MutExpr.map, MutPattern.map] at hev
      cases hev with
      | @letValue _ _ _ _ _ _ midStore _ mvReuse _ hreEv hpat hcont =>
        rcases midStore with ⟨heap₁, ram₁⟩
        simp only [MutPattern.bindings, Option.some.injEq] at hpat
        subst hpat
        simp only [List.cons_append, List.nil_append] at hcont
        obtain ⟨sv, opt, hsv, hslotRel, hslotLoc⟩ := hslots s slotCls slotUniq hrs
        have huniqSlot : ∀ l, sv = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b) := fun l hl => by
          obtain ⟨sv', hsv', hcase⟩ := host.rsetOk s slotCls slotUniq hrs
          have : sv' = .loc l := Option.some.inj (hsv'.symm.trans (hl ▸ hsv))
          subst this
          rcases hcase with ⟨hc, _⟩ | ⟨_, b, he, hcl, _⟩
          · cases hc
          · cases he; exact ⟨b, hcl⟩
        obtain ⟨skeys, hsk, hsroots⟩ := host.slotRoots
        have hsmem : s ∈ skeys := (hsk.mem s).mpr (by simp [IxCC.Src.NatMap.contains, hrs])
        obtain ⟨slotValsRest, _, hsameSlot⟩ := EnvRoots.erase hsv hsroots hsmem
        obtain ⟨vs0, _, owned_rest, hvs0, _, _, _, hsameOwned, _⟩ := takeArgs_sem host.takeInv hta
        have hbalReuse : ∀ vs, IxCC.Own.evalArgs ρo args = some vs →
            Balance H external (sv :: (vs ++ (owned_rest ++ slotValsRest))) := by
          intro vs hvs
          have heq : vs = vs0 := Option.some.inj (hvs.symm.trans hvs0)
          subst heq
          refine SameRefs.balance ?_ host.counts
          intro k
          have h1 := hsameOwned k
          have h2 := hsameSlot k
          simp only [refsIn_append, refsIn] at h1 h2 ⊢
          omega
        obtain ⟨hheap₁, vs, ws, v, H₁, aReuse, st₁, φ₁, fl₁, hvsReuse, hwsReuse, hfirRhs,
            hevReuse, hsim₁, hram₁, hvr₁, henc₁, hvalPres, _⟩ :=
          evalExpr_reuseE_backward (cx := ⟨P.source⟩) rt hsim hram host.den
            (henv.availRel_of_ownedState host) hflLoc hslotLoc hslotRel huniqSlot hre
            havArgs hbalReuse hreEv.toEvalExpr
        subst hheap₁
        obtain ⟨sv', v', H₁', owned₁', slotVals₁', hsv', hevReuse', host₁, hreach₁, hpriv₁⟩ :=
          reuse_step host hx hreuse hfirRhs
        rw [hsv, Option.some.injEq] at hsv'
        subst sv'
        rw [hevReuse, IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at hevReuse'
        obtain ⟨rfl, rfl⟩ := hevReuse'
        have hnr₁ : HeapNoResurrect H H₁ := HeapNoResurrect.of_evalReuseVal hevReuse
        have hsub₁ : AddrSubmap H φ φ₁ := by
          intro k a' hkLt hφ1k
          by_cases hsvk : sv = .loc k
          · subst hsvk
            obtain ⟨b0, hck0⟩ := huniqSlot k rfl
            unfold evalReuseVal at hevReuse
            simp only [hvsReuse] at hevReuse
            split at hevReuse
            · simp only [IxCC.Own.Rc.reuseCell, hck0, IxCC.Sem.Result.ofOption,
                IxCC.Sem.Result.ok.injEq] at hevReuse
              have hH1 : H₁ = ((setCell H k .dead).alloc .rc { ctor, fields := vs }).2 :=
                (congrArg Prod.snd hevReuse).symm
              have hne : k ≠ (setCell H k .dead).cells.size := by
                have hsz : (setCell H k .dead).size = H.size := IxCC.Own.Rc.setCell_size H k .dead
                change k ≠ (setCell H k .dead).size; omega
              have hdead : H₁.cell? k = some .dead := by
                rw [hH1]
                simp only [IxCC.Own.Heap.alloc, IxCC.Own.Heap.cell?, Array.getElem?_push, hne,
                  ↓reduceIte]
                have hsc := IxCC.Own.Rc.setCell_cell H k .dead hkLt k
                simpa [IxCC.Own.Heap.cell?] using hsc
              obtain ⟨_, _, hlive⟩ := hsim₁.only_live_mapped k a' hφ1k
              rw [hdead] at hlive; cases hlive
            · cases hevReuse
          · obtain ⟨_, _, hcl₁⟩ := hsim₁.only_live_mapped k a' hφ1k
            obtain ⟨_, _, hcl⟩ := hnr₁.2 k _ _ hkLt hcl₁
            obtain ⟨a₀, _, hφ0, _, _, _⟩ := hsim.live_mapped k _ _ hcl
            have hpres := hvalPres (.loc k) (.ptr a₀) hφ0 (fun l hl hEq =>
              hsvk (hl.trans (congrArg RVal.loc (RVal.loc.inj hEq).symm)))
            have hEqA : a₀ = a' := Option.some.inj (hpres.symm.trans hφ1k)
            exact hEqA ▸ hφ0
        have hvBound : ∀ l, v = .loc l → l < H₁.size := fun l hl => by
          rw [hl] at hvr₁
          obtain ⟨a, _, hφl⟩ := ValRel.loc_iff.mp hvr₁
          exact hsim₁.lt_size hφl
        have henv₁ := (henv.transport hsim₁ hnr₁ hsub₁).bind_fresh (x := x) hvBound hvr₁ henc₁
        have hjenv₁ := ((hjenv.transport hsim₁ hnr₁ hsub₁).extend_locals_fresh (mvNew := mvReuse)
          (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
        have hslots₁ : SlotEnvRel Γ' (slots.erase s) φ₁ ((localName st0.nextLocal, mvReuse) :: locals) :=
          (hslots.erase_slot hsim hsim₁ hsub₁ hrsetEq
            (fun s' cls' u' sv' hne hrs' hsv' l hl =>
              ownedState_rset_live host₁ hrs'
                (by rw [IxCC.Src.NatMap.get?_erase]; simp [hne, hsv']) hl)).extend_locals_nonSlot
            (fun s' => (slotName_ne_localName s' st0.nextLocal).symm)
        have hflLoc₁ : ((localName st0.nextLocal, mvReuse) :: locals).find? (·.1 == flParamName) =
            some (flParamName, flPtr) := by
          have hne : localName st0.nextLocal ≠ flParamName := by
            intro he
            have hch := congrArg (fun s => s.toList.head?) he
            simp [localName, flParamName] at hch
          simp [beq_false_of_ne hne, hflLoc]
        have hpost := ih (by simp only [Code.size] at hsz; omega) host₁ hscope' htyped'
          hcode' hlifted hsim₁ hram₁ hflLoc₁ henv₁ hslots₁ hjenv₁ hcont
        obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr,
          hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
          hsim', hvr', henc', hram', hnr2, hsub2⟩ := hpost
        refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, ?_, ?_,
          hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
          hsim', hvr', henc', hram', hnr₁.trans hnr2, hsub₁.trans hnr₁.1 hsub2⟩
        · show IxCC.Fir.eval P.source k ρf Jf (.bind x (.ctor ctor args) (eraseCode c')) = .ok wRes
          rw [IxCC.Fir.eval_bindRhs P.source k ρf Jf x (.ctor ctor args) (eraseCode c')
            (fun _ _ h => by cases h), hfirRhs, IxCC.Sem.Result.bind_ok]
          exact hfir
        · rw [eval_reuse, hsv, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok,
            hevReuse, IxCC.Sem.Result.bind_ok]
          exact hown
    · simp only [hact, bind, throw, throwThe, MonadExceptOf.throw] at hcode
      cases hcode
  | .dropSlot s c' =>
    obtain ⟨Γ', hdrop, htyped'⟩ := checkCode_dropSlot htyped
    obtain ⟨cls, u, hrs, hrsetEq⟩ := dropSlot_extract hdrop
    obtain ⟨sv, H₁, slotVals₁, hsv, hevDrop, host₁, hreach₁, hpriv₁⟩ := dropSlot_step host hdrop
    simp only [codeE] at hcode
    by_cases hact : activeSlots.contains s = true
    · simp only [hact, ↓reduceIte, pure, StateT.pure, bind, StateT.bind] at hcode
      obtain ⟨⟨ke, st'⟩, hcode', hdone⟩ := Aiur.except_bind_ok.mp hcode
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
      simp only [seqE, MutExpr.map, MutPattern.map, varE, List.map_cons, List.map_nil] at hev
      cases hev with
      | @letValue _ _ _ _ _ _ midStore _ _ _ hcall hpat hcont =>
        rcases midStore with ⟨heap₁, ram₁⟩
        simp only [MutPattern.bindings, Option.some.injEq] at hpat
        subst hpat
        simp only [List.nil_append] at hcont
        cases hcall with
        | call hargs hfn _ =>
          cases hargs with
          | cons hfl hargs1 =>
            cases hargs1 with
            | cons hsl hargs2 =>
              cases hargs2
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hfl.toEvalExpr hflLoc
              obtain ⟨sv', opt, hsv', hslotRel, hslotLoc⟩ := hslots s cls u hrs
              have : sv' = sv := Option.some.inj (hsv'.symm.trans hsv)
              subst sv'
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hsl.toEvalExpr hslotLoc
              obtain ⟨hheap₁, _, _, hram₁⟩ := rt_drop_slot_spec rt hfn hram
              subst hheap₁
              obtain ⟨skeys, hsk, hsroots⟩ := host.slotRoots
              have hsmem : s ∈ skeys := (hsk.mem s).mpr (by simp [IxCC.Src.NatMap.contains, hrs])
              obtain ⟨slotValsRest, _, hsameSlot⟩ := EnvRoots.erase hsv hsroots hsmem
              have hbalS : Balance H external (sv :: (owned ++ slotValsRest)) := by
                refine SameRefs.balance ?_ host.counts
                intro k
                have h1 := hsameSlot k
                simp only [refsIn_append, refsIn] at h1 ⊢
                omega
              have hshell : ∀ l, sv = .loc l →
                  ∃ b, H.cell? l = some (.live 1 .dyn b) ∧ ∀ v ∈ b.fields, v.isImm = true := by
                intro l hl
                obtain ⟨sv0, hsv0, hcase⟩ := host.rsetOk s cls u hrs
                have : sv0 = .loc l := Option.some.inj (hsv0.symm.trans (hl ▸ hsv))
                subst sv0
                rcases hcase with ⟨hc, _⟩ | ⟨_, b, he, hcl, _, himms⟩
                · cases hc
                · cases he
                  exact ⟨b, hcl, fun v hv => by
                    rw [himms.1, List.mem_replicate] at hv; simp [hv.2, IxCC.Own.RVal.isImm]⟩
              obtain ⟨H₁', φ₁, fl₁, hevDrop', hsim₁, _, _, hφSub⟩ :=
                simHeap_dropSlot hsim hslotRel hbalS hshell
              rw [hevDrop, IxCC.Sem.Result.ok.injEq] at hevDrop'
              subst hevDrop'
              have hdropH : dropAll H [sv] = some H₁ := by
                unfold evalDropVal at hevDrop
                cases hd : dropAll H [sv] with
                | none => simp [hd, IxCC.Sem.Result.ofOption] at hevDrop
                | some Hx =>
                  simp only [hd, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq] at hevDrop
                  subst hevDrop; rfl
              have hnr₁ : HeapNoResurrect H H₁ := HeapNoResurrect.of_dropAll H [sv] hdropH
              have hsub₁ : AddrSubmap H φ φ₁ := fun k a _ hφ' => hφSub k a hφ'
              have henv₁ := henv.transport hsim₁ hnr₁ hsub₁
              have hjenv₁ := hjenv.transport hsim₁ hnr₁ hsub₁
              have hslots₁ : SlotEnvRel Γ' (slots.erase s) φ₁ locals :=
                hslots.erase_slot hsim hsim₁ hsub₁ hrsetEq
                  (fun s' cls' u' sv' hne hrs' hsv' l hl =>
                    ownedState_rset_live host₁ hrs'
                      (by rw [IxCC.Src.NatMap.get?_erase]; simp [hne, hsv']) hl)
              have hpost := ih (by simp only [Code.size] at hsz; omega) host₁ (by simpa [eraseCode] using hscope)
                htyped' hcode' hlifted hsim₁ hram₁ hflLoc henv₁ hslots₁ hjenv₁ hcont
              obtain ⟨haHeap, k, w, vr, H', st', φ', fl', pvr,
                hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
                hsim', hvr', henc', hram', hnr2, hsub2⟩ := hpost
              refine ⟨haHeap, k, w, vr, H', st', φ', fl', pvr,
                hfir,
                by rw [eval_dropSlot, hsv, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok,
                    hevDrop, IxCC.Sem.Result.bind_ok]; exact hown,
                hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
                hsim', hvr', henc', hram', hnr₁.trans hnr2, hsub₁.trans hnr₁.1 hsub2⟩
    · simp only [hact, bind, throw, throwThe, MonadExceptOf.throw] at hcode
      cases hcode
  | .ensureUnique dst src c' =>
    have parts : dst ∉ live ∧ rhsIn (signatures P.source) live (.arg (.var src)) = true ∧
        scopeOk (signatures P.source) (live ++ [dst]) (stackArities Jf) (eraseCode c') = true := by
      simpa [eraseCode, scopeOk, Bool.and_eq_true, and_assoc] using hscope
    obtain ⟨hdst, _, hscope'⟩ := parts
    obtain ⟨hallow, Γ', heu, htyped'⟩ := checkCode_ensureUnique htyped
    obtain ⟨hax, hrsetEq, hbranch⟩ := ensureUnique_extract heu
    obtain ⟨w, v, H₁, owned₁, hfirRhs, hevEU, host₁, hreach₁, hpriv₁⟩ :=
      ensureUnique_step host hdst heu hallow
    simp only [codeE] at hcode
    cases hlu : vm.lookup src with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at hcode
    | some nsrc =>
      simp only [hlu, bind, StateT.bind, pure, StateT.pure] at hcode
      obtain ⟨⟨ndst, stA⟩, hfresh, hrest1⟩ := Aiur.except_bind_ok.mp hcode
      obtain ⟨⟨ke, st'⟩, hcode', hdone⟩ := Aiur.except_bind_ok.mp hrest1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
      simp only [freshLocal, Except.ok.injEq, Prod.mk.injEq] at hfresh
      obtain ⟨rfl, rfl⟩ := hfresh
      simp only [letE, MutExpr.map, MutPattern.map, varE, List.map_cons, List.map_nil] at hev
      cases hev with
      | @letValue _ _ _ _ _ _ midStore _ mvEU _ hcall hpat hcont =>
        rcases midStore with ⟨heap₁, ram₁⟩
        simp only [MutPattern.bindings, Option.some.injEq] at hpat
        subst hpat
        simp only [List.cons_append, List.nil_append] at hcont
        cases hcall with
        | call hargs hfn _ =>
          cases hargs with
          | cons hfl hargs1 =>
            cases hargs1 with
            | cons hns hargs2 =>
              cases hargs2
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hfl.toEvalExpr hflLoc
              obtain ⟨vsrc, _, hvsrc, _, _⟩ := host.den src hax
              obtain ⟨pv, mv, hloc, hvr, henc⟩ :=
                henv.availRel_of_ownedState host src nsrc vsrc hlu hax hvsrc
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hns.toEvalExpr hloc
              obtain ⟨hheap₁, pv₁, st₁, heuPhys, henc₁, hram₁⟩ :=
                rt_ensure_unique_spec sc rt hfn hram henc
              subst hheap₁
              have hbalSrc : ∃ rest, Balance H external (vsrc :: rest) := by
                rcases hbranch with himm | ⟨Γ₁, ht⟩
                · obtain ⟨u, hu, himmV⟩ := host.immOk src himm
                  have : u = vsrc := Option.some.inj (hu.symm.trans hvsrc)
                  subst u
                  exact ⟨owned ++ slotVals, (SameRefs.imm_cons himmV _).symm.balance host.counts⟩
                · obtain ⟨u, _, owned_rest, hu, _, _, _, hsame, _⟩ := take_sem host.takeInv ht
                  have : u = vsrc := Option.some.inj (hu.symm.trans hvsrc)
                  subst u
                  exact ⟨owned_rest ++ slotVals,
                    (SameRefs.append hsame (SameRefs.refl slotVals)).balance host.counts⟩
              obtain ⟨rest, hbalSrc⟩ := hbalSrc
              obtain ⟨v', H₁', pv₁', st₁', φ₁, fl₁, hevEU', heuPhys', hsim₁, hvr₁, _, hvalPres, _, _⟩ :=
                simHeap_ensureUnique hsim hvsrc hvr hbalSrc
              rw [hevEU, IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at hevEU'
              obtain ⟨rfl, rfl⟩ := hevEU'
              rw [heuPhys, Option.some.injEq, Prod.mk.injEq] at heuPhys'
              obtain ⟨rfl, rfl⟩ := heuPhys'
              have hnr₁ : HeapNoResurrect H H₁ := HeapNoResurrect.of_evalEnsureUnique hevEU
              have hsub₁ : AddrSubmap H φ φ₁ :=
                AddrSubmap.of_valRel_preserve hsim hsim₁ hnr₁ hvalPres
              have hvBound : ∀ l, v = .loc l → l < H₁.size := fun l hl => by
                rw [hl] at hvr₁
                obtain ⟨a, _, hφl⟩ := ValRel.loc_iff.mp hvr₁
                exact hsim₁.lt_size hφl
              have henv₁ := (henv.transport hsim₁ hnr₁ hsub₁).bind_fresh (x := dst) hvBound hvr₁ henc₁
              have hjenv₁ := ((hjenv.transport hsim₁ hnr₁ hsub₁).extend_locals_fresh (mvNew := mvEU)
                (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
              have hslots₁ : SlotEnvRel Γ' slots φ₁ ((localName st0.nextLocal, mvEU) :: locals) :=
                (hslots.transport_submap hsim hsim₁ hsub₁
                  (fun s cls u hrs => hrsetEq ▸ hrs)
                  (fun s cls u sv hrs hsv l hl => ownedState_rset_live host₁ hrs hsv hl)).extend_locals_nonSlot
                  (fun s' => (slotName_ne_localName s' st0.nextLocal).symm)
              have hflLoc₁ : ((localName st0.nextLocal, mvEU) :: locals).find? (·.1 == flParamName) =
                  some (flParamName, flPtr) := by
                have hne : localName st0.nextLocal ≠ flParamName := by
                  intro he
                  have hch := congrArg (fun s => s.toList.head?) he
                  simp [localName, flParamName] at hch
                simp [beq_false_of_ne hne, hflLoc]
              have hpost := ih (by simp only [Code.size] at hsz; omega) host₁ hscope' htyped'
                hcode' hlifted hsim₁ hram₁ hflLoc₁ henv₁ hslots₁ hjenv₁ hcont
              obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr,
                hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
                hsim', hvr', henc', hram', hnr2, hsub2⟩ := hpost
              refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, ?_, ?_,
                hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
                hsim', hvr', henc', hram', hnr₁.trans hnr2, hsub₁.trans hnr₁.1 hsub2⟩
              · show IxCC.Fir.eval P.source k ρf Jf (.bind dst (.arg (.var src)) (eraseCode c')) = .ok wRes
                rw [IxCC.Fir.eval_bindRhs P.source k ρf Jf dst (.arg (.var src)) (eraseCode c')
                  (fun _ _ h => by cases h), hfirRhs, IxCC.Sem.Result.bind_ok]
                exact hfir
              · rw [eval_ensureUnique, hevEU, IxCC.Sem.Result.bind_ok]
                exact hown
  | .bind x r c' =>
    have parts : x ∉ live ∧ rhsIn (signatures P.source) live r = true ∧
        scopeOk (signatures P.source) (live ++ [x]) (stackArities Jf) (eraseCode c') = true := by
      simpa [eraseCode, scopeOk, Bool.and_eq_true, and_assoc] using hscope
    obtain ⟨hx, hr, hscope'⟩ := parts
    obtain ⟨Γ', hbs, htyped'⟩ := checkCode_bindStep htyped
    have hrsetEq : Γ'.rset = Γ.rset := bindStep_rset_eq hbs
    simp only [codeE, bind, StateT.bind, pure, StateT.pure] at hcode
    obtain ⟨⟨re, stR⟩, hreL, hrest1⟩ := Aiur.except_bind_ok.mp hcode
    obtain ⟨hre, rfl⟩ := liftExcept_ok hreL
    obtain ⟨⟨nx, stA⟩, hfresh, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
    obtain ⟨⟨ke, st'⟩, hcode', hdone⟩ := Aiur.except_bind_ok.mp hrest2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
    simp only [freshLocal, Except.ok.injEq, Prod.mk.injEq] at hfresh
    obtain ⟨rfl, rfl⟩ := hfresh
    simp only [letE, MutExpr.map, MutPattern.map] at hev
    cases hev with
    | @letValue _ _ _ _ _ _ midStore _ mvBind _ hreEv hpat hcont =>
      simp only [MutPattern.bindings, Option.some.injEq] at hpat
      subst hpat
      simp only [List.cons_append, List.nil_append] at hcont
      have hflNeLoc : localName st0.nextLocal ≠ flParamName := by
        intro he
        have hch := congrArg (fun s => s.toList.head?) he
        simp [localName, flParamName] at hch
      have hflLoc₁ : ((localName st0.nextLocal, mvBind) :: locals).find? (·.1 == flParamName) =
          some (flParamName, flPtr) := by
        simp [beq_false_of_ne hflNeLoc, hflLoc]
      cases r with
      | call g args =>
        have hs : (signatures P.source).lookup g = some args.length ∧
            args.all (argIn live) = true := by
          simpa [rhsIn, Bool.and_eq_true] using hr
        obtain ⟨fd, hgLt, _, _⟩ := signatures_lookup hs.1
        have hbc : bindCtx Γ x (.call g args) P.borrows P.uniqs P.source.ctors duns = .ok Γ' := hbs
        simp only [bindCtx] at hbc
        obtain ⟨Γ₁, ht, hbc'⟩ := Aiur.except_bind_ok.mp hbc
        obtain ⟨⟨⟩, hchk, hΓ⟩ := Aiur.except_bind_ok.mp hbc'
        obtain rfl := Aiur.except_pure_ok.mp hΓ
        let bs := P.borrows.getD g []
        let us := (P.uniqs.getD g ([], false)).1
        let retU := (P.uniqs.getD g ([], false)).2
        obtain ⟨vs, ws, owned₁, hvs, hws, hds, inv₁, hs₁, hw₁, hbrw, huniq, havArgs⟩ :=
          takeOwnedUniqueArgs_call_sem host ht hchk
        have hle₁ : ∀ k, refsIn k owned₁ ≤ refsIn k owned := fun k => by
          have := hs₁ k; rw [refsIn_append] at this; omega
        have hwkClr := Ctx.clearBorrowedUniq_weaker Γ₁ bs args
        have hownClr := Ctx.clearBorrowedUniq_own Γ₁ bs args
        obtain ⟨toks₁, htok₁, hroots₁⟩ := inv₁.roots
        have hrootsClr : ∃ toks, Ctx.Tokens (Γ₁.clearBorrowedUniq bs args) toks ∧
            EnvRoots ρo toks owned₁ :=
          ⟨toks₁, htok₁.same hownClr.1 hownClr.2, hroots₁⟩
        have pre₁ := host.pre.weaker (hwkClr.trans hw₁) hrootsClr hle₁
        have pre₂ := pre₁.release
        have hbal_call : Balance H (holdRoots external (owned₁ ++ slotVals)) (selectOwnedVals bs vs) := by
          apply IxCC.Own.Rc.balance_hold.mp
          refine SameRefs.balance ?_ host.counts
          intro k; simp only [refsIn_append, hs₁ k]; dsimp only [bs]; omega
        have hprivArgs : ∀ l, pre₂.localPriv l → ∀ v, v ∈ vs → v ≠ .loc l := by
          intro l hl v hv hEq; subst hEq
          rcases hl with hp | ⟨s, cls, u, hrs, hsl⟩ | ⟨z, huz, hiz, hvz⟩ | ⟨z, vz, _, hzd, hzi, hvz, hrz⟩
          · obtain ⟨a, hma, ha⟩ := evalArgs_mem_arg_local hvs (.loc l) hv
            cases a with
            | lit _ | erased => simp [IxCC.Own.evalArg] at ha
            | var y => exact host.privNoVar l hp y (havArgs y hma) ha
          · rcases evalArgs_mem_split_local bs args vs hvs (.loc l) hv with hownV | ⟨a, hma, ha⟩
            · obtain ⟨skeys, hsk, hsroots⟩ := host.slotRoots
              have hrs0 : Γ.rset.get? s = some (cls, u) := by
                rw [← (hwkClr.trans hw₁).rset]; exact hrs
              obtain ⟨sv, hsv, hcase⟩ := host.rsetOk s cls u hrs0
              have : sv = .loc l := Option.some.inj (hsv.symm.trans hsl); subst this
              rcases hcase with ⟨hc0, _⟩ | ⟨_, _, hEq', _, _, _, _, _, hrefsL⟩
              · cases hc0
              · cases hEq'
                have hmS : RVal.loc l ∈ slotVals :=
                  hsroots.member ((hsk.mem s).mpr (by simp [IxCC.Src.NatMap.contains, hrs0])) hsv
                have hp1 := refsIn_pos hmS
                have hp2 := refsIn_pos hownV
                rw [refsIn_append, hs₁ l, refsIn_append] at hrefsL; dsimp only [bs] at hp2; omega
            · cases a with
              | lit _ | erased => simp [IxCC.Own.evalArg] at ha
              | var y =>
                have hbrwY := checkCallBorrowed_zip_local hchk y hma
                obtain ⟨skeys, hsk, hsroots⟩ := host.slotRoots
                have hrs0 : Γ.rset.get? s = some (cls, u) := by
                  rw [← (hwkClr.trans hw₁).rset]; exact hrs
                obtain ⟨sv, hsv, hcase⟩ := host.rsetOk s cls u hrs0
                have : sv = .loc l := Option.some.inj (hsv.symm.trans hsl); subst this
                rcases hcase with ⟨hc0, _⟩ | ⟨_, _, hEq', _, _, _, hextL, hedgeL, hrefsL⟩
                · cases hc0
                · cases hEq'
                  have hmS : RVal.loc l ∈ slotVals :=
                    hsroots.member ((hsk.mem s).mpr (by simp [IxCC.Src.NatMap.contains, hrs0])) hsv
                  have hpS := refsIn_pos hmS
                  simp only [Ctx.borrowable_eq, Bool.or_eq_true, decide_eq_true_eq] at hbrwY
                  rcases hbrwY with (hi | hpb) | htk
                  · obtain ⟨u', hu', himm⟩ := host.immOk y (by rw [← hw₁.isImm y]; exact hi)
                    have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
                    exact himm l rfl
                  · obtain ⟨u', hu', hreach⟩ := host.pbrwOk y (by rw [← hw₁.isPbrw y]; exact hpb)
                    have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
                    exact ReachableFrom.not_of_zero hextL hedgeL hreach
                  · have hpO := refsIn_pos (hroots₁.member (htok₁.mem htk) ha)
                    rw [refsIn_append, hs₁ l, refsIn_append] at hrefsL; omega
          · rcases evalArgs_mem_split_local bs args vs hvs (.loc l) hv with hownV | ⟨a, hma, ha⟩
            · obtain ⟨_, v', hv', hvu⟩ := pre₂.uniqOk z huz
              have : v' = .loc l := Option.some.inj (hv'.symm.trans hvz); subst this
              obtain ⟨_, _, _, _, hrefsL⟩ := hvu
              have hrefs0 : refsIn l (owned ++ slotVals) = 1 := by
                obtain ⟨_, v0, hv0, hvu0⟩ := host.uniqOk z ((hwkClr.trans hw₁).isUniq z huz)
                have : v0 = .loc l := Option.some.inj (hv0.symm.trans hvz); subst this
                obtain ⟨_, _, _, _, hr0⟩ := hvu0; exact hr0
              have hp1 := refsIn_pos hownV
              rw [refsIn_append, hs₁ l, refsIn_append] at hrefs0
              rw [refsIn_append] at hrefsL; dsimp only [bs] at hp1; omega
            · cases a with
              | lit _ | erased => simp [IxCC.Own.evalArg] at ha
              | var y =>
                have hneYZ : y ≠ z := fun hEq => by
                  subst hEq
                  exact Ctx.clearBorrowedUniq_avoids Γ₁ bs args huz hiz (.var y) hma rfl
                have hbrwY := checkCallBorrowed_zip_local hchk y hma
                obtain ⟨hmeta, v', hv', hvu⟩ := pre₂.uniqOk z huz
                have : v' = .loc l := Option.some.inj (hv'.symm.trans hvz); subst this
                obtain ⟨_, _, hextL, hedgeL, hrefsL⟩ := hvu
                simp only [Ctx.borrowable_eq, Bool.or_eq_true, decide_eq_true_eq] at hbrwY
                rcases hbrwY with (hi | hpb) | htk
                · obtain ⟨u', hu', himm⟩ := host.immOk y (by rw [← hw₁.isImm y]; exact hi)
                  have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
                  exact himm l rfl
                · obtain ⟨u', hu', hreach⟩ := host.pbrwOk y (by rw [← hw₁.isPbrw y]; exact hpb)
                  have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
                  exact ReachableFrom.not_of_zero hextL hedgeL hreach
                · have hyMem : y ∈ toks₁ := htok₁.mem htk
                  have hzTok : Γ₁.tokens z = 1 := by
                    have h1 := (hmeta hiz).1
                    change (Γ₁.clearBorrowedUniq bs args).tokens z = 1 at h1
                    rw [Ctx.tokens_eq, hownClr.1] at h1; exact h1
                  have hzMem : z ∈ toks₁ := htok₁.mem (by omega)
                  have h2 := envRoots_distinct_ne hroots₁ hneYZ hyMem hzMem ha hvz
                  rw [refsIn_append] at hrefsL; omega
          · have hzd₁ : (Γ₁.clearBorrowedUniq bs args).isDun z = true := hzd
            have hzi₁ : (Γ₁.clearBorrowedUniq bs args).isImm z = false := hzi
            rcases evalArgs_mem_split_local bs args vs hvs (.loc l) hv with hownV | ⟨a, hma, ha⟩
            · exact host.callArg_avoid_dun (hwkClr.trans hw₁) (htok₁.same hownClr.1 hownClr.2)
                hroots₁ (fun k => by have := hs₁ k; rw [refsIn_append] at this; exact this)
                hzd₁ hzi₁ hvz hrz hownV
            · cases a with
              | lit _ | erased => simp [IxCC.Own.evalArg] at ha
              | var y =>
                have hiy := Ctx.clearBorrowedUniq_dun_imm Γ₁ bs args hzd₁ hzi₁ y hma
                obtain ⟨u', hu', himm⟩ := host.immOk y (by rw [← hw₁.isImm y]; exact hiy)
                have : u' = .loc l := Option.some.inj (hu'.symm.trans ha); subst this
                exact himm l rfl
        have hdA : Γ.dunArgs (duns.getD g ([], false)).1 bs args = true :=
          checkCode_bind_dunArgs htyped
        have hdunCall : ∀ v, v ∈ selectUniqueVals bs (zipAnd us (duns.getD g ([], false)).1) vs →
            DunVal P.source.ctors H (holdRoots external (owned₁ ++ slotVals)) (selectOwnedVals bs vs) v
              allowUniqReset := by
          intro v hv
          obtain ⟨hvU, hvD⟩ := selectUniqueVals_zipAnd bs us _ vs v hv
          obtain ⟨a, ha, hevA⟩ := Ctx.dunArgs_vals hdA hvs v hvD
          exact (host.argDun_val ha hevA).hold host.counts hle₁ (huniq v hvU)
        -- Lowering of `.call g args`
        simp only [rhsE] at hre
        cases hfd : P.source.fun? g with
        | none => simp [hfd, throw, throwThe, MonadExceptOf.throw] at hre
        | some fd' =>
          simp only [hfd] at hre
          by_cases hglt' : g < P.source.size
          · simp only [hglt', ↓reduceIte, pure, Except.pure, bind, Except.bind] at hre
            by_cases har : (args.length == fd'.params.length) = true
            · simp only [har, ↓reduceIte] at hre
              obtain ⟨aes, haes, hreEq⟩ := Aiur.except_bind_ok.mp hre
              obtain rfl := Aiur.except_pure_ok.mp hreEq
              simp only [MutExpr.map, varE, List.map_cons] at hreEv
              cases hreEv with
              | call hargsEv hfnCall hfnInv =>
                cases hargsEv with
                | cons hflEv haesEv =>
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hflEv.toEvalExpr hflLoc
                  obtain ⟨rfl, vs', ws', pvs, hvs', hws', _, hvrs, hencs⟩ :=
                    evalArgs_argsE_backward host.den (henv.availRel_of_ownedState host) haes
                      havArgs (evalArgsWith_toEvalArgs haesEv)
                  rw [hvs, Option.some.injEq] at hvs'
                  subst hvs'
                  rw [hws, Option.some.injEq] at hws'
                  subst hws'
                  have hlenVs : vs.length = fd'.params.length :=
                    (hds.length.trans (firEvalArgs_length hws)).trans (beq_iff_eq.mp har)
                  rcases midStore with ⟨heap₁, ram₁⟩
                  obtain ⟨hheap₁, k₁, w₁, v₁, H₁, st₁, φ₁, fl₁, pv₁,
                    hfirCall, hownCall, hd₁, hb₁, hreach₁, hpriv₁, hretNoPriv₁, hretU₁, hretD₁,
                    hsim₁, hvr₁, henc₁, hram₁, hnr₁, hsub₁⟩ :=
                    hfnInv.1 g fd' H st φ fl (holdRoots external (owned₁ ++ slotVals))
                      pre₂.localPriv vs ws pvs _ heap ram rfl rfl rfl hgLt hfd hlenVs hsim hram
                      hds hvrs hencs hbal_call hbrw huniq hdunCall pre₂.localPriv_closed hprivArgs
                  dsimp only at hheap₁ hram₁
                  subst heap₁
                  have pre₃ := pre₂.call (release_borrowed pre₁.epochs) hreach₁ hpriv₁
                  have hbal_after : Balance H₁ external ((v₁ :: owned₁) ++ slotVals) := by
                    have hr' := balance_resume hb₁
                    refine SameRefs.balance ?_ hr'
                    intro k; simp only [List.cons_append, refsIn_append, refsIn]; omega
                  have hv₁Bound : ∀ l, v₁ = .loc l → l < H₁.size := fun l hl => by
                    rw [hl] at hvr₁
                    obtain ⟨a, _, hφl⟩ := ValRel.loc_iff.mp hvr₁
                    exact hsim₁.lt_size hφl
                  have henv₁ := (henv.transport hsim₁ hnr₁ hsub₁).bind_fresh (x := x) hv₁Bound hvr₁ henc₁
                  have hjenv₁ := ((hjenv.transport hsim₁ hnr₁ hsub₁).extend_locals_fresh (mvNew := mvBind)
                    (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
                  have hfinish : ∀ {Γnext : Ctx},
                      Γnext.rset = Γ.rset →
                      OwnedState (signatures P.source) H₁ external (live ++ [x]) Γnext
                        (ρf.insert x w₁) (ρo.insert x v₁) (v₁ :: owned₁) lex Δ Jf Jo
                        P.borrows P.uniqs retUniq P.source.ctors P.source.known priv slots slotVals
                        jUniqs allowUniqReset duns retDun jDuns →
                      checkCode Δ Γnext c' P.borrows P.uniqs retUniq P.source.ctors P.source.known
                        jUniqs allowUniqReset false duns retDun jDuns = .ok () →
                      CodePost P allowUniqReset H external priv retUniq retDun ρf ρo Jf Jo
                        (.bind x (.call g args) c') slots φ heap mvRes after := by
                    intro Γnext hrsetNext host₁ htypedNext
                    have hslots₁ : SlotEnvRel Γnext slots φ₁ ((localName st0.nextLocal, mvBind) :: locals) :=
                      (hslots.transport_submap hsim hsim₁ hsub₁
                        (fun s cls u hrs => hrsetNext ▸ hrs)
                        (fun s cls u sv hrs hsv l hl => ownedState_rset_live host₁ hrs hsv hl)).extend_locals_nonSlot
                        (fun s' => (slotName_ne_localName s' st0.nextLocal).symm)
                    have hpost := ih (by simp only [Code.size] at hsz; omega) host₁ hscope' htypedNext
                      hcode' hlifted hsim₁ hram₁ hflLoc₁ henv₁ hslots₁ hjenv₁ hcont
                    obtain ⟨haHeap, k₂, wRes, vr, H', st', φ', fl', pvr,
                      hfir₂, hown₂, hden₂, hbal₂, hr2, hp2, hnp, hru, hrd,
                      hsim', hvr', henc', hram', hnr2, hsub2⟩ := hpost
                    let k := max k₁ k₂
                    refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, ?_, ?_,
                      hden₂, hbal₂, hreach₁.of_holdRoots.trans hr2,
                      (hpriv₁.mono fun _ h => Or.inl h).trans hp2, hnp, hru, hrd,
                      hsim', hvr', henc', hram', hnr₁.trans hnr2, hsub₁.trans hnr₁.1 hsub2⟩
                    · show IxCC.Fir.eval P.source k ρf Jf (.bind x (.call g args) (eraseCode c')) = .ok wRes
                      rw [IxCC.Fir.eval_bindCall, hws, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok,
                        fir_evalCall_ok_mono (Nat.le_max_left k₁ k₂) hfirCall, IxCC.Sem.Result.bind_ok]
                      exact fir_eval_ok_mono (Nat.le_max_right k₁ k₂) hfir₂
                    · rw [eval_bindCall, hvs, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok,
                        own_evalCall_ok_mono (Nat.le_max_left k₁ k₂) hownCall, IxCC.Sem.Result.bind_ok]
                      exact own_eval_ok_mono (Nat.le_max_right k₁ k₂) hown₂
                  cases hru : (P.uniqs.getD g ([], false)).2 with
                  | true =>
                    simp only [hru, ↓reduceIte] at htyped'
                    have hvU : UniqVal P.source.ctors H₁ external ((v₁ :: owned₁) ++ slotVals) v₁ allowUniqReset := by
                      have hvU0 := hretU₁ hru
                      cases v₁ with
                      | lit _ | erased => trivial
                      | ctor0 c => exact hvU0
                      | loc l =>
                        obtain ⟨b, hc, hextH, hedge, _⟩ := hvU0
                        simp only [holdRoots, refsIn_append] at hextH
                        exact ⟨b, hc, by omega, hedge,
                          by simp only [List.cons_append, refsIn_append, refsIn, ↓reduceIte]; omega⟩
                    have host₁ := (pre₃.bindUniqOwned hx hd₁ hbal_after hvU
                      (fun l hl => hretNoPriv₁ l (pre₂.localPrivK_of_privPreserved pre₃ hpriv₁ hl))).markDun
                      (d := (duns.getD g ([], false)).2 && true) (fun hd =>
                        ⟨by simp [Ctx.isUniq_addUniqOwn], _, IxCC.Src.NatMap.get?_insert_self ..,
                          DunVal.of_balance hbal_after ⟨hvU, fun q hq => by
                            obtain ⟨b, hc, he, hl⟩ := (hretD₁ (by simpa using hd)).2 q hq
                            exact ⟨b, hc, by simp only [holdRoots] at he; omega, hl⟩⟩⟩)
                    exact hfinish (by simp only [hru, ↓reduceIte] at hrsetEq; exact hrsetEq) host₁ htyped'
                  | false =>
                    simp only [hru, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Ctx.markDun_false] at htyped'
                    have host₁ := pre₃.bindOwned hx hd₁ hbal_after
                      (fun l hl => hretNoPriv₁ l (pre₂.localPrivK_of_privPreserved pre₃ hpriv₁ hl))
                    exact hfinish (by simp only [hru, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Ctx.markDun_false] at hrsetEq; exact hrsetEq) host₁ htyped'
            · simp [har, throw, throwThe, MonadExceptOf.throw] at hre
          · simp only [hglt', ↓reduceIte, bind, Except.bind, throw, throwThe,
              MonadExceptOf.throw] at hre
            cases hre
      | arg a =>
        have hnotCall : ∀ f as, IxCC.Fir.Rhs.arg a ≠ .call f as := fun _ _ h => by cases h
        have hbc : bindStep Γ x (.arg a) P.borrows P.uniqs P.source.ctors false .leaf = .ok Γ' :=
          (bindStepN_duns_of_not_call hnotCall).symm.trans hbs
        have havA : ∀ y, a = .var y → Γ.avail y = true := by
          intro y hy; subst hy
          simp only [bindStep, bindCtx] at hbc
          by_cases hi : Γ.isImm y = true
          · simp [Ctx.avail_eq, hi]
          · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hbc
            by_cases hpb : (Γ.tokens y == 0 && Γ.isPbrw y) = true
            · simp only [Bool.and_eq_true] at hpb
              simp [Ctx.avail_eq, hpb.2]
            · simp only [hpb, Bool.false_eq_true, ↓reduceIte] at hbc
              obtain ⟨_, ht, _⟩ := Aiur.except_bind_ok.mp hbc
              exact take_avail ht
        simp only [rhsE] at hre
        obtain ⟨hmidEq, v₁, w₁, pv₁, hvo, hwf, _, hvr₁, henc₁⟩ :=
          evalExpr_argE_backward host.den (henv.availRel_of_ownedState host) hre havA hreEv.toEvalExpr
        subst hmidEq
        have hfirRhs : IxCC.Fir.evalRhs P.source ρf (.arg a) = .ok w₁ := by
          simp [IxCC.Fir.evalRhs, hwf, IxCC.Sem.Result.ofOption]
        obtain ⟨v₁', H₁', owned₁', hevRhs, host₁, hreach₁, hpriv₁⟩ :=
          rhs_step_scalar hpins host hx hnotCall rfl hbc hfirRhs
        have hevEq : v₁' = v₁ ∧ H₁' = H := by
          rw [evalRhs_of_not_arr _ _ _ rfl] at hevRhs
          simp [IxCC.Own.evalRhs, hvo] at hevRhs
          exact ⟨hevRhs.1.symm, hevRhs.2.symm⟩
        obtain ⟨hv1Eq, hH1Eq⟩ := hevEq
        subst v₁'; subst H₁'
        have hvBound : ∀ l, v₁ = .loc l → l < H.size := fun l hl => by
          rw [hl] at hvr₁
          obtain ⟨a, _, hφl⟩ := ValRel.loc_iff.mp hvr₁
          exact hsim.lt_size hφl
        have henv₁ := henv.bind_fresh (x := x) hvBound hvr₁ henc₁
        have hjenv₁ := (hjenv.extend_locals_fresh (mvNew := mvBind)
          (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
        have hslots₁ : SlotEnvRel Γ' slots φ ((localName st0.nextLocal, mvBind) :: locals) :=
          (hslots.transport_submap hsim hsim (.refl H φ)
            (fun s cls u hrs => hrsetEq ▸ hrs)
            (fun s cls u sv hrs hsv l hl => ownedState_rset_live host₁ hrs hsv hl)).extend_locals_nonSlot
            (fun s' => (slotName_ne_localName s' st0.nextLocal).symm)
        have hpost := ih (by simp only [Code.size] at hsz; omega) host₁ hscope' htyped'
          hcode' hlifted hsim hram hflLoc₁ henv₁ hslots₁ hjenv₁ hcont
        obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr,
          hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
          hsim', hvr', henc', hram', hnr2, hsub2⟩ := hpost
        refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, ?_, ?_,
          hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
          hsim', hvr', henc', hram', hnr2, hsub2⟩
        · show IxCC.Fir.eval P.source k ρf Jf (.bind x (.arg a) (eraseCode c')) = .ok wRes
          rw [IxCC.Fir.eval_bindRhs P.source k ρf Jf x (.arg a) (eraseCode c') hnotCall,
            hfirRhs, IxCC.Sem.Result.bind_ok]
          exact hfir
        · rw [eval_bindRhs _ k ρo Jo H x (.arg a) c' hnotCall,
            show P.tables = { ctors := P.source.ctors, known := P.source.known } from rfl,
            hevRhs, IxCC.Sem.Result.bind_ok]
          exact hown
      | ctor ctor args =>
        have hnotCall : ∀ f as, IxCC.Fir.Rhs.ctor ctor args ≠ .call f as := fun _ _ h => by cases h
        have hbc : bindStep Γ x (.ctor ctor args) P.borrows P.uniqs P.source.ctors false .leaf = .ok Γ' :=
          (bindStepN_duns_of_not_call hnotCall).symm.trans hbs
        simp only [rhsE] at hre
        cases hce : (⟨P.source⟩ : Cx).ctorEntry? ctor.key with
        | none => simp [hce, throw, throwThe, MonadExceptOf.throw] at hre
        | some pair =>
          rcases pair with ⟨idx, entry⟩
          simp only [hce] at hre
          by_cases hcond : (args.length == entry.arity && ctor.arity == entry.arity) = true
          · simp only [hcond, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hre
            have hArgsLen : args.length = entry.arity := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hcond).1
            have hCtorArity : ctor.arity = entry.arity := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hcond).2
            cases hfl : ctor.fieldless with
            | true =>
              simp only [hfl, ↓reduceIte, Except.ok.injEq] at hre
              subst hre
              have hAr0 : entry.arity = 0 := by
                have hc0 : ctor.arity = 0 := by simpa [IxCC.Fir.CtorInfo.fieldless] using hfl
                omega
              have hNil : args = [] := List.eq_nil_of_length_eq_zero (hArgsLen.trans hAr0)
              subst hNil
              simp only [valC0E, litE, MutExpr.map, List.map_cons, List.map_nil] at hreEv
              cases hreEv with
              | construct hargsC =>
                cases hargsC with
                | cons hlit hnil =>
                  cases hnil
                  cases hlit with
                  | literal =>
                    have hfirRhs : IxCC.Fir.evalRhs P.source ρf (.ctor ctor []) = .ok (.ctor ctor []) := by
                      simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, hCtorArity, hAr0]
                    obtain ⟨v₁', H₁', owned₁', hevRhs, host₁, hreach₁, hpriv₁⟩ :=
                      rhs_step_scalar hpins host hx hnotCall rfl hbc hfirRhs
                    have hevEq : v₁' = .ctor0 ctor ∧ H₁' = H := by
                      rw [evalRhs_of_not_arr _ _ _ rfl] at hevRhs
                      simp [IxCC.Own.evalRhs, IxCC.Own.evalArgs, hCtorArity, hAr0, hfl] at hevRhs
                      exact ⟨hevRhs.1.symm, hevRhs.2.symm⟩
                    obtain ⟨hv1Eq, hH1Eq⟩ := hevEq
                    subst v₁'; subst H₁'
                    have henc₁ : EncVal P.source.ctors (.imm (.ctor0 ctor))
                        (.construct valEnumName "C0" [.field (idx : F)]) :=
                      .ctor0 hce hAr0 hfl
                    have henv₁ := henv.bind_fresh (x := x) (v := .ctor0 ctor) (pv := .imm (.ctor0 ctor))
                      (fun _ h => by cases h) rfl henc₁
                    have hjenv₁ := (hjenv.extend_locals_fresh (mvNew := .construct valEnumName "C0" [.field (idx : F)])
                      (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
                    have hslots₁ : SlotEnvRel Γ' slots φ ((localName st0.nextLocal,
                        .construct valEnumName "C0" [.field (idx : F)]) :: locals) :=
                      (hslots.transport_submap hsim hsim (.refl H φ)
                        (fun s cls u hrs => hrsetEq ▸ hrs)
                        (fun s cls u sv hrs hsv l hl => ownedState_rset_live host₁ hrs hsv hl)).extend_locals_nonSlot
                        (fun s' => (slotName_ne_localName s' st0.nextLocal).symm)
                    have hpost := ih (by simp only [Code.size] at hsz; omega) host₁ hscope' htyped'
                      hcode' hlifted hsim hram hflLoc₁ henv₁ hslots₁ hjenv₁ hcont
                    obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr,
                      hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
                      hsim', hvr', henc', hram', hnr2, hsub2⟩ := hpost
                    refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, ?_, ?_,
                      hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
                      hsim', hvr', henc', hram', hnr2, hsub2⟩
                    · show IxCC.Fir.eval P.source k ρf Jf (.bind x (.ctor ctor []) (eraseCode c')) = .ok wRes
                      rw [IxCC.Fir.eval_bindRhs P.source k ρf Jf x (.ctor ctor []) (eraseCode c') hnotCall,
                        hfirRhs, IxCC.Sem.Result.bind_ok]
                      exact hfir
                    · rw [eval_bindRhs _ k ρo Jo H x (.ctor ctor []) c' hnotCall,
                        show P.tables = { ctors := P.source.ctors, known := P.source.known } from rfl,
                        hevRhs, IxCC.Sem.Result.bind_ok]
                      exact hown
            | false =>
              simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hre
              obtain ⟨aes, haes, hreEq⟩ := Aiur.except_bind_ok.mp hre
              obtain rfl := Aiur.except_pure_ok.mp hreEq
              have harNe0 : (ctor.arity == 0) = false := by
                simpa [IxCC.Fir.CtorInfo.fieldless] using hfl
              have havArgs : ∀ y, IxCC.Fir.Arg.var y ∈ args → Γ.avail y = true := by
                simp only [bindStep, bindCtx, harNe0, Bool.false_eq_true, ↓reduceIte] at hbc
                obtain ⟨_, hta, _⟩ := Aiur.except_bind_ok.mp hbc
                exact (takeArgs_avail_rset hta).1
              simp only [MutExpr.map, varE, bodyCtorE, List.map_cons, List.map_nil] at hreEv
              cases hreEv with
              | call hargsCall hfnAlloc _ =>
                cases hargsCall with
                | cons hflEv hargsCall1 =>
                  cases hargsCall1 with
                  | cons hbodyEv hargsCall2 =>
                    cases hargsCall2
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hflEv.toEvalExpr hflLoc
                    cases hbodyEv with
                    | @construct _ _ _ _ _ _ mvs haesEv =>
                      obtain ⟨rfl, vs, ws, pvs, hvs, hws, hds, hvrs, hencs⟩ :=
                        evalArgs_argsE_backward host.den (henv.availRel_of_ownedState host) haes
                          havArgs (evalArgsWith_toEvalArgs haesEv)
                      have hwsLen : ws.length = ctor.arity :=
                        (firEvalArgs_length hws).trans (hArgsLen.trans hCtorArity.symm)
                      have hvsLen : vs.length = ctor.arity := hds.length.trans hwsLen
                      have hfirRhs : IxCC.Fir.evalRhs P.source ρf (.ctor ctor args) = .ok (.ctor ctor ws) := by
                        simp [IxCC.Fir.evalRhs, hws, hwsLen]
                      obtain ⟨v₁', H₁', owned₁', hevRhs, host₁, hreach₁, hpriv₁⟩ :=
                        rhs_step_scalar hpins host hx hnotCall rfl hbc hfirRhs
                      have hbodyOwn : IxCC.Own.Body := { ctor, fields := vs }
                      have hevEq : (v₁', H₁') = H.alloc .rc { ctor, fields := vs } := by
                        rw [evalRhs_of_not_arr _ _ _ rfl] at hevRhs
                        simp only [IxCC.Own.evalRhs, hvs, hvsLen, hfl, Bool.false_eq_true,
                          ↓reduceIte, IxCC.Sem.Result.ok.injEq] at hevRhs
                        exact hevRhs.symm
                      have hv₁Eq : v₁' = (H.alloc .rc { ctor, fields := vs }).1 := congrArg Prod.fst hevEq
                      have hH₁Eq : H₁' = (H.alloc .rc { ctor, fields := vs }).2 := congrArg Prod.snd hevEq
                      subst hv₁Eq; subst hH₁Eq
                      have hpvsLen : pvs.length = entry.arity :=
                        hvrs.length_eq.symm.trans (hvsLen.trans hCtorArity)
                      have hbodyRel : BodyRel φ { ctor, fields := vs } ⟨ctor, pvs⟩ :=
                        ⟨rfl, hvrs⟩
                      have hencBody : EncBody P.source.ctors ⟨ctor, pvs⟩
                          (.construct objBodyEnumName (bodyCtorName idx) mvs) :=
                        .mk hce (by
                          have hc0 : ctor.arity ≠ 0 := by simpa [IxCC.Fir.CtorInfo.fieldless] using hfl
                          omega) hCtorArity hpvsLen hencs
                      rcases midStore with ⟨heap₁, ram₁⟩
                      have hspec := rt_alloc_cell_spec rt hfnAlloc hram hencBody
                      have hsimA := simHeap_alloc hsim hbodyRel
                      rcases hal : st.allocCell ⟨ctor, pvs⟩ with ⟨a, st₁⟩
                      rw [hal] at hspec hsimA
                      obtain ⟨hheap₁, hmvBindEq, hram₁⟩ := hspec
                      obtain ⟨fl₁, hsim₁, hvr₁, hvalPres, _, _⟩ := hsimA
                      subst hheap₁
                      have hnr₁ : HeapNoResurrect H (H.alloc .rc { ctor, fields := vs }).2 :=
                        HeapNoResurrect.of_alloc H _
                      have hsub₁ : AddrSubmap H φ (Function.update φ H.size (some a)) :=
                        AddrSubmap.of_valRel_preserve hsim hsim₁ hnr₁ hvalPres
                      have henc₁ : EncVal P.source.ctors (.ptr a) mvBind := by
                        rw [hmvBindEq]; exact .ptr a
                      have hvBound : ∀ l, (H.alloc .rc { ctor, fields := vs }).1 = .loc l →
                          l < (H.alloc .rc { ctor, fields := vs }).2.size := fun l hl => by
                        rw [hl] at hvr₁
                        obtain ⟨a', _, hφl⟩ := ValRel.loc_iff.mp hvr₁
                        exact hsim₁.lt_size hφl
                      have henv₁ := (henv.transport hsim₁ hnr₁ hsub₁).bind_fresh (x := x) hvBound hvr₁ henc₁
                      have hjenv₁ := ((hjenv.transport hsim₁ hnr₁ hsub₁).extend_locals_fresh (mvNew := mvBind)
                        (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
                      have hslots₁ : SlotEnvRel Γ' slots (Function.update φ H.size (some a))
                          ((localName st0.nextLocal, mvBind) :: locals) :=
                        (hslots.transport_submap hsim hsim₁ hsub₁
                          (fun s cls u hrs => hrsetEq ▸ hrs)
                          (fun s cls u sv hrs hsv l hl => ownedState_rset_live host₁ hrs hsv hl)).extend_locals_nonSlot
                          (fun s' => (slotName_ne_localName s' st0.nextLocal).symm)
                      have hpost := ih (by simp only [Code.size] at hsz; omega) host₁ hscope' htyped'
                        hcode' hlifted hsim₁ hram₁ hflLoc₁ henv₁ hslots₁ hjenv₁ hcont
                      obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr,
                        hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
                        hsim', hvr', henc', hram', hnr2, hsub2⟩ := hpost
                      refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, ?_, ?_,
                        hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
                        hsim', hvr', henc', hram', hnr₁.trans hnr2, hsub₁.trans hnr₁.1 hsub2⟩
                      · show IxCC.Fir.eval P.source k ρf Jf (.bind x (.ctor ctor args) (eraseCode c')) = .ok wRes
                        rw [IxCC.Fir.eval_bindRhs P.source k ρf Jf x (.ctor ctor args) (eraseCode c') hnotCall,
                          hfirRhs, IxCC.Sem.Result.bind_ok]
                        exact hfir
                      · rw [eval_bindRhs _ k ρo Jo H x (.ctor ctor args) c' hnotCall,
                          show P.tables = { ctors := P.source.ctors, known := P.source.known } from rfl,
                          hevRhs, IxCC.Sem.Result.bind_ok]
                        exact hown
          · simp [hcond, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hre
      | proj y key i =>
        have hnotCall : ∀ f as, IxCC.Fir.Rhs.proj y key i ≠ .call f as := fun _ _ h => by cases h
        have hbc : bindStep Γ x (.proj y key i) P.borrows P.uniqs P.source.ctors false .leaf = .ok Γ' :=
          (bindStepN_duns_of_not_call hnotCall).symm.trans hbs
        have hay : Γ.avail y = true := by
          simp only [bindStep, bindCtx] at hbc
          obtain ⟨⟨⟩, hneed, _⟩ := Aiur.except_bind_ok.mp hbc
          exact Ctx.need_avail hneed
        simp only [rhsE] at hre
        cases hlu : vm.lookup y with
        | none => simp [hlu, throw, throwThe, MonadExceptOf.throw] at hre
        | some ny =>
          simp only [hlu, pure, Except.pure, Except.ok.injEq] at hre
          subst hre
          obtain ⟨vy, wy, hvy, hwy, hdenY⟩ := host.den y hay
          obtain ⟨pvy, mvy, hlocY, hvrY, hencY⟩ :=
            henv.availRel_of_ownedState host y ny vy hlu hay hvy
          rcases midStore with ⟨heap₁, ram₁⟩
          obtain ⟨hheap₁, hram₁, fields, fs, v₁, w₁, pv₁, hvyC, hfi, hwyC, hfsi, _, hvr₁, henc₁⟩ :=
            evalExpr_projE_backward sc rt hsim hram hlocY hvrY hencY hdenY hreEv.toEvalExpr
          subst hheap₁; subst hram₁
          have hfirRhs : IxCC.Fir.evalRhs P.source ρf (.proj y key i) = .ok w₁ := by
            simp [IxCC.Fir.evalRhs, hwy, hwyC, hfsi, IxCC.Sem.Result.ofOption]
          obtain ⟨v₁', H₁', owned₁', hevRhs, host₁, hreach₁, hpriv₁⟩ :=
            rhs_step_scalar hpins host hx hnotCall rfl hbc hfirRhs
          have hevEq : v₁' = v₁ ∧ H₁' = H := by
            rw [evalRhs_of_not_arr _ _ _ rfl] at hevRhs
            simp only [IxCC.Own.evalRhs, hvy, hvyC, hfi, IxCC.Sem.Result.ofOption,
              IxCC.Sem.Result.map, IxCC.Sem.Result.bind_ok, ↓reduceIte,
              IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at hevRhs
            exact ⟨hevRhs.1.symm, hevRhs.2.symm⟩
          obtain ⟨hv1Eq, hH1Eq⟩ := hevEq
          subst v₁'; subst H₁'
          have hvBound : ∀ l, v₁ = .loc l → l < H.size := fun l hl => by
            rw [hl] at hvr₁
            obtain ⟨a, _, hφl⟩ := ValRel.loc_iff.mp hvr₁
            exact hsim.lt_size hφl
          have henv₁ := henv.bind_fresh (x := x) hvBound hvr₁ henc₁
          have hjenv₁ := (hjenv.extend_locals_fresh (mvNew := mvBind)
            (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
          have hslots₁ : SlotEnvRel Γ' slots φ ((localName st0.nextLocal, mvBind) :: locals) :=
            (hslots.transport_submap hsim hsim (.refl H φ)
              (fun s cls u hrs => hrsetEq ▸ hrs)
              (fun s cls u sv hrs hsv l hl => ownedState_rset_live host₁ hrs hsv hl)).extend_locals_nonSlot
              (fun s' => (slotName_ne_localName s' st0.nextLocal).symm)
          have hpost := ih (by simp only [Code.size] at hsz; omega) host₁ hscope' htyped'
            hcode' hlifted hsim hram hflLoc₁ henv₁ hslots₁ hjenv₁ hcont
          obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr,
            hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
            hsim', hvr', henc', hram', hnr2, hsub2⟩ := hpost
          refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, ?_, ?_,
            hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
            hsim', hvr', henc', hram', hnr2, hsub2⟩
          · show IxCC.Fir.eval P.source k ρf Jf (.bind x (.proj y key i) (eraseCode c')) = .ok wRes
            rw [IxCC.Fir.eval_bindRhs P.source k ρf Jf x (.proj y key i) (eraseCode c') hnotCall,
              hfirRhs, IxCC.Sem.Result.bind_ok]
            exact hfir
          · rw [eval_bindRhs _ k ρo Jo H x (.proj y key i) c' hnotCall,
              show P.tables = { ctors := P.source.ctors, known := P.source.known } from rfl,
              hevRhs, IxCC.Sem.Result.bind_ok]
            exact hown
      | prim op args =>
        have hnotCall : ∀ f as, IxCC.Fir.Rhs.prim op args ≠ .call f as := fun _ _ h => by cases h
        have hbc : bindStep Γ x (.prim op args) P.borrows P.uniqs P.source.ctors false .leaf = .ok Γ' :=
          (bindStepN_duns_of_not_call hnotCall).symm.trans hbs
        simp only [rhsE] at hre
        have hnotArr : op.isArr = false := by
          unfold primE at hre
          obtain ⟨_, hinfo, _⟩ := Aiur.except_bind_ok.mp hre
          exact primInfo_not_arr hinfo
        have havArgs : ∀ y, IxCC.Fir.Arg.var y ∈ args → Γ.avail y = true := by
          have hps := bindStep_prim_scalar hnotArr hbc
          obtain ⟨_, hneed, _, _, _⟩ := primStep_ok hps
          exact fun y hm => Ctx.needArgs_avail hneed y hm
        rcases midStore with ⟨heap₁, ram₁⟩
        obtain ⟨hheap₁, hram₁, _, v₁, w₁, hfirRhs, hevRhs₁, _, hvr₁, henc₁⟩ :=
          evalExpr_primE_backward (cx := ⟨P.source⟩) sc rt host.den (henv.availRel_of_ownedState host)
            hre havArgs hreEv.toEvalExpr
        subst hheap₁; subst hram₁
        obtain ⟨v₁', H₁', owned₁', hevRhs, host₁, hreach₁, hpriv₁⟩ :=
          rhs_step_scalar hpins host hx hnotCall hnotArr hbc hfirRhs
        rw [hevRhs₁, IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at hevRhs
        obtain ⟨rfl, rfl⟩ := hevRhs
        have hvBound : ∀ l, v₁ = .loc l → l < H.size := fun l hl => by
          rw [hl] at hvr₁; simp [ValRel] at hvr₁
        have henv₁ := henv.bind_fresh (x := x) hvBound hvr₁ henc₁
        have hjenv₁ := (hjenv.extend_locals_fresh (mvNew := mvBind)
          (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
        have hslots₁ : SlotEnvRel Γ' slots φ ((localName st0.nextLocal, mvBind) :: locals) :=
          (hslots.transport_submap hsim hsim (.refl H φ)
            (fun s cls u hrs => hrsetEq ▸ hrs)
            (fun s cls u sv hrs hsv l hl => ownedState_rset_live host₁ hrs hsv hl)).extend_locals_nonSlot
            (fun s' => (slotName_ne_localName s' st0.nextLocal).symm)
        have hpost := ih (by simp only [Code.size] at hsz; omega) host₁ hscope' htyped'
          hcode' hlifted hsim hram hflLoc₁ henv₁ hslots₁ hjenv₁ hcont
        obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr,
          hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
          hsim', hvr', henc', hram', hnr2, hsub2⟩ := hpost
        refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, ?_, ?_,
          hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
          hsim', hvr', henc', hram', hnr2, hsub2⟩
        · show IxCC.Fir.eval P.source k ρf Jf (.bind x (.prim op args) (eraseCode c')) = .ok wRes
          rw [IxCC.Fir.eval_bindRhs P.source k ρf Jf x (.prim op args) (eraseCode c') hnotCall,
            hfirRhs, IxCC.Sem.Result.bind_ok]
          exact hfir
        · rw [eval_bindRhs _ k ρo Jo H x (.prim op args) c' hnotCall,
            show P.tables = { ctors := P.source.ctors, known := P.source.known } from rfl,
            hevRhs₁, IxCC.Sem.Result.bind_ok]
          exact hown
  | .jp j ps captured isRec body c' =>
    obtain ⟨hnd, hneed, htb, htk⟩ := checkCode_jp_with htyped
    have parts : (stackArities Jf).lookup j = none ∧ fresh live ps = true ∧
        scopeOk (signatures P.source) (live ++ ps)
          (if isRec then (j, ps.length) :: stackArities Jf else stackArities Jf) (eraseCode body) = true ∧
        scopeOk (signatures P.source) live ((j, ps.length) :: stackArities Jf) (eraseCode c') = true := by
      simpa [eraseCode, scopeOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hscope
    obtain ⟨hnone, hf, hb, hc'⟩ := parts
    have host₁ := host.declare hnd hneed htb hnone hf hb
    simp only [codeE, bind, StateT.bind] at hcode
    obtain ⟨⟨uid, stU⟩, hfreshJp, hrest1⟩ := Aiur.except_bind_ok.mp hcode
    obtain ⟨⟨paramNames, stP⟩, hfreshLoc, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
    obtain ⟨⟨bodyExpr, stB⟩, hcodeB, hrest3⟩ := Aiur.except_bind_ok.mp hrest2
    obtain ⟨⟨⟨⟩, stE⟩, hemit, hcodeK⟩ := Aiur.except_bind_ok.mp hrest3
    simp only [freshJp, Except.ok.injEq, Prod.mk.injEq] at hfreshJp
    obtain ⟨rfl, rfl⟩ := hfreshJp
    obtain ⟨rfl, rfl⟩ := freshLocals_spec ps.length { st0 with nextJp := st0.nextJp + 1 } stP paramNames hfreshLoc
    simp only [emitLifted, Except.ok.injEq, Prod.mk.injEq] at hemit
    obtain ⟨_, rfl⟩ := hemit
    let ji : JEntryL := ⟨j, jpFunName fid st0.nextJp, liveNames vm jenv, ps.length⟩
    let jpFn : MutFunction Nat := {
      name := ji.fnName
      params := (flParamName, mutOptCellTy) :: (ji.capNames ++
        (List.range ps.length).map (fun k => localName (st0.nextLocal + k))).map (·, valTy)
      result := valTy
      body := bodyExpr
      isMutable := true
      noMemoize := false
    }
    have hmonoB := codeE_state_mono ⟨P.source⟩ fid body
      (bindVm vm ps ((List.range ps.length).map fun k => localName (st0.nextLocal + k)))
      (if isRec then ji :: jenv else jenv) [] _ stB bodyExpr hcodeB
    have hmonoK := codeE_state_mono ⟨P.source⟩ fid c' vm (ji :: jenv) activeSlots
      { stB with lifted := stB.lifted ++ [jpFn] } st1 e hcodeK
    have hjpIn : jpFn ∈ st1.lifted :=
      hmonoK.1.subset (List.mem_append_right _ List.mem_cons_self)
    have hstBIn : ∀ func ∈ stB.lifted, prog.findFunction? func.name = some (func.map Nat.cast) :=
      fun func hf' => hlifted func (hmonoK.1.subset (List.mem_append_left _ hf'))
    have hnextLe : st0.nextLocal ≤ stB.nextLocal := Nat.le_trans (Nat.le_add_right _ _) hmonoB.2.1
    have hcapTyped : ∀ nm ∈ ji.capNames,
        ∃ mv, locals.find? (·.1 == nm) = some (nm, mv) ∧ mv.type = valTy := by
      intro nm hnm
      rw [mem_liveNames_iff] at hnm
      rcases hnm with hvm | hje
      · rw [List.mem_map] at hvm
        obtain ⟨p, hp, rfl⟩ := hvm
        exact henv.vmTyped p hp
      · rw [List.mem_flatMap] at hje
        obtain ⟨j0, hj0, hnm0⟩ := hje
        exact hjenv.cap_typed j0 hj0 nm hnm0
    have henv₁ := henv.bump_nextL hnextLe
    have hjenv₁ : JEnvRel P.source prog fid H φ stB.nextLocal locals (ji :: jenv)
        ({ id := j, charged := false, env := ρf, params := ps, body := eraseCode body, isRec } :: Jf)
        ({ id := j, charged := false, env := ρo, params := ps, body, isRec } :: Jo) :=
      .cons rfl rfl rfl rfl (hlifted jpFn hjpIn) rfl rfl hcodeB hstBIn hnextLe
        henv.vmBound hjenv.bound henv hcapTyped hjenv
    have hpost := ih (by simp only [Code.size] at hsz; omega) host₁ (by simpa [stackArities] using hc')
      htk hcodeK hlifted hsim hram hflLoc henv₁ hslots hjenv₁ hev
    obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr,
      hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
      hsim', hvr', henc', hram', hnr2, hsub2⟩ := hpost
    refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, ?_, ?_,
      hden, hbal, hr2, hp2, hnp, hru, hrd, hsim', hvr', henc', hram', hnr2, hsub2⟩
    · show IxCC.Fir.eval P.source k ρf Jf (.jp j ps isRec (eraseCode body) (eraseCode c')) = .ok wRes
      rw [IxCC.Fir.eval_jp]; exact hfir
    · rw [eval_jp]; exact hown
  | .jmp j args =>
    obtain ⟨hdun, captured, Γ₁, Γ₂, hΔ, h1, h2, h3⟩ := checkCode_jmp_full htyped
    have hs : (stackArities Jf).lookup j = some args.length := by
      have : decide ((stackArities Jf).lookup j = some args.length) = true ∧
          args.all (argIn live) = true := by
        simpa only [eraseCode, scopeOk, Bool.and_eq_true] using hscope
      simpa using this.1
    obtain ⟨ef, restf, hl, _⟩ := IxCC.Own.Plain.Fir.lookupJ_of_arity hs
    obtain ⟨vs, ws, eo, resto, hvs, hws, hlen', hlo, hpar, hch, hbodyFn⟩ :=
      jump_body_with host hΔ h1 h2 h3 hdun hl
    obtain ⟨ji, eo', resto', vm_d, jenv_d, nextL_d, paramNames, bodyExpr, st1J, st2J,
      hfindJ, hlo', hidJ, hefId, hparamLen, hcapEq, hfnJ, hpnJ, hn1J, hbcJ, hlftJ,
      hnextLe, hvmB_d, hjeB_d, henv_d, hcapT, htailJ⟩ := hjenv.lookup hl
    rw [hlo, Option.some.injEq, Prod.mk.injEq] at hlo'
    obtain ⟨rfl, rfl⟩ := hlo'
    simp only [codeE, bind, pure] at hcode
    rw [hfindJ] at hcode
    simp only [] at hcode
    by_cases har : (args.length == ji.paramCount) = true
    · simp only [har, ↓reduceIte] at hcode
      obtain ⟨⟨argExprs, stA⟩, haesL, hdone⟩ := Aiur.except_bind_ok.mp hcode
      obtain ⟨haes, rfl⟩ := liftExcept_ok haesL
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
      have hwsLen : ws.length = ef.params.length := by
        have h1' : ws.length = args.length := firEvalArgs_length hws
        have h2' : args.length = eo.params.length := (beq_iff_eq.mp har).trans hparamLen
        omega
      obtain ⟨Δb, Γb, lexd, lexb, owned', hostB, htypedB, heraseB, hscopeB⟩ := hbodyFn hwsLen
      have havArgs : ∀ y, IxCC.Fir.Arg.var y ∈ args → Γ.avail y = true := by
        have h1' : (if (jUniqs.getD j []).isEmpty then Γ.takeArgs args
            else Γ.takeOwnedUniqueArgs [] (jUniqs.getD j []) args) = .ok Γ₁ := h1
        split at h1'
        · exact (takeArgs_avail_rset h1').1
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, hav⟩ := takeOwnedUniqueArgs_jmp_sem host h1
          exact hav
      simp only [MutExpr.map, varE, List.map_cons, List.map_append] at hev
      cases hev with
      | call hargsEv hfnCall hfnInv =>
        cases hargsEv with
        | cons hflEv hrestEv =>
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hflEv.toEvalExpr hflLoc
          obtain ⟨capVals, argVals, midStore, rfl, hcapLen', hcapEv, hargEv⟩ :=
            evalArgsWith_append_inv hrestEv
          obtain ⟨rfl, hcapLen, hcapLookup⟩ := evalArgsWith_map_varE hcapEv
          obtain ⟨rfl, vs', ws', pvs, hvs', hws', _, hvrs, hencs⟩ :=
            evalArgs_argsE_backward host.den (henv.availRel_of_ownedState host) haes
              havArgs (evalArgsWith_toEvalArgs hargEv)
          rw [hvs, Option.some.injEq] at hvs'
          subst hvs'
          rw [hws, Option.some.injEq] at hws'
          subst hws'
          have hpnLen : paramNames.length = eo.params.length := by simp [hpnJ]
          have hvsLen : vs.length = eo.params.length := by rw [hlen', hwsLen, hpar]
          have hargLen : argVals.length = paramNames.length :=
            hencs.length_eq.symm.trans (hvrs.length_eq.symm.trans (hvsLen.trans hpnLen.symm))
          let bodyLocals := (flParamName, flPtr) :: (ji.capNames ++ paramNames).zip (capVals ++ argVals)
          have hcapBound : ∀ nm ∈ ji.capNames, ∃ n < nextL_d, nm = localName n := by
            intro nm hnm
            rw [hcapEq, mem_liveNames_iff] at hnm
            rcases hnm with hvm | hje
            · rw [List.mem_map] at hvm
              obtain ⟨p, hp, rfl⟩ := hvm; exact hvmB_d p hp
            · rw [List.mem_flatMap] at hje
              obtain ⟨j0, hj0, hnm0⟩ := hje; exact hjeB_d j0 hj0 nm hnm0
          have hcapNodup : ji.capNames.Nodup := by rw [hcapEq]; exact nodup_liveNames vm_d jenv_d
          have hpnNodup : paramNames.Nodup := by
            rw [hpnJ]; exact range_localName_nodup nextL_d eo.params.length
          have hdisj : ∀ nm ∈ ji.capNames, nm ∉ paramNames := by
            intro nm hnm hpnM
            obtain ⟨n, hn, rfl⟩ := hcapBound nm hnm
            rw [hpnJ, List.mem_map] at hpnM
            obtain ⟨k, _, hEq⟩ := hpnM
            have := localName_inj hEq
            omega
          have hallNodup : (ji.capNames ++ paramNames).Nodup :=
            List.nodup_append.mpr ⟨hcapNodup, hpnNodup, fun nm hnm b hb he => hdisj nm hnm (he ▸ hb)⟩
          have hneFlCap : ∀ nm ∈ ji.capNames, flParamName ≠ nm := by
            intro nm hnm he
            obtain ⟨n, _, rfl⟩ := hcapBound nm hnm
            have hch := congrArg (fun s => s.toList.head?) he
            simp [flParamName, localName] at hch
          have hneFlPn : ∀ nm ∈ paramNames, flParamName ≠ nm := by
            intro nm hnm he
            rw [hpnJ, List.mem_map] at hnm
            obtain ⟨k, _, rfl⟩ := hnm
            have hch := congrArg (fun s => s.toList.head?) he
            simp [flParamName, localName] at hch
          have hbodyCapAgree : ∀ nm ∈ ji.capNames,
              bodyLocals.find? (·.1 == nm) = locals.find? (·.1 == nm) := by
            intro nm hnm
            obtain ⟨idxC, hidxC, rfl⟩ := List.getElem_of_mem hnm
            obtain ⟨hvk, hlocC⟩ := hcapLookup idxC hidxC
            have hidxAll : idxC < (ji.capNames ++ paramNames).length := by simp; omega
            have hlu := lookup_zip_append_getElem (vs := capVals ++ argVals) (rest := []) hallNodup
              (by rw [List.length_append, List.length_append, hcapLen, hargLen]) idxC hidxAll
            simp only [List.append_nil, List.getElem_append_left hidxC,
              List.getElem_append_left hvk] at hlu
            simp only [bodyLocals, List.find?_cons, beq_false_of_ne (hneFlCap _ hnm)]
            rw [hlu, hlocC]
          have hbodyPnAgree : ∀ (k : Nat) (hk : k < eo.params.length),
              bodyLocals.find? (·.1 == localName (nextL_d + k)) =
                some (localName (nextL_d + k), argVals[k]'(by omega)) := by
            intro k hk
            have hkAll : ji.capNames.length + k < (ji.capNames ++ paramNames).length := by
              simp [hpnLen]; omega
            have hlu := lookup_zip_append_getElem (vs := capVals ++ argVals) (rest := []) hallNodup
              (by rw [List.length_append, List.length_append, hcapLen, hargLen]) (ji.capNames.length + k) hkAll
            have hgetK : (ji.capNames ++ paramNames)[ji.capNames.length + k]'hkAll =
                localName (nextL_d + k) := by
              rw [List.getElem_append_right (Nat.le_add_right _ _)]
              simp [hpnJ]
            have hgetV : (capVals ++ argVals)[ji.capNames.length + k]'(by simp [hcapLen, hargLen, hpnLen]; omega) =
                argVals[k]'(by omega) := by
              rw [List.getElem_append_right (by omega)]
              congr 1; omega
            have hmemPn : localName (nextL_d + k) ∈ paramNames := by
              rw [hpnJ, List.mem_map]
              exact ⟨k, List.mem_range.mpr hk, rfl⟩
            simp only [bodyLocals, List.find?_cons, beq_false_of_ne (hneFlPn _ hmemPn)]
            simp only [List.append_nil, hgetK] at hlu
            rw [hgetV] at hlu
            exact hlu
          have henv_d_body : EnvRel P.source.ctors H nextL_d eo.env vm_d φ bodyLocals :=
            henv_d.congr_locals_of_mem fun p hp =>
              hbodyCapAgree p.2 (by rw [hcapEq, mem_liveNames_iff]; exact Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩))
          have henvB : EnvRel P.source.ctors H st1J.nextLocal
              (IxCC.Own.bindAll eo.env eo.params vs) (bindVm vm_d eo.params paramNames) φ bodyLocals := by
            rw [hn1J, hpnJ]
            exact henv_d_body.bind_params hsim hvsLen hvrs hencs hbodyPnAgree
          have htailBody : JEnvRel P.source prog fid H φ nextL_d bodyLocals jenv_d restf resto :=
            htailJ.congr_locals fun j0 hj0 nm hnm =>
              hbodyCapAgree nm (by rw [hcapEq, mem_liveNames_iff]; exact Or.inr (List.mem_flatMap.mpr ⟨j0, hj0, hnm⟩))
          have hcapTBody : ∀ nm ∈ ji.capNames,
              ∃ mv, bodyLocals.find? (·.1 == nm) = some (nm, mv) ∧ mv.type = valTy := by
            intro nm hnm; rw [hbodyCapAgree nm hnm]; exact hcapT nm hnm
          have hisRecEq : eo.isRec = ef.isRec := by
            have hlenS : ∀ {pbrw ρf' ρo' lv lx jf' jo'},
                OwnedStack (nc := false) P.borrows P.uniqs retUniq P.source.ctors P.source.known Δb
                  jUniqs allowUniqReset duns retDun jDuns pbrw ρf' ρo' lv lx jf' jo' →
                jf'.length = jo'.length := by
              intro _ _ _ _ _ _ _ hs'; induction hs' with
              | nil => rfl
              | cons _ _ _ _ ih => simp [ih]
            have hlenJ : ∀ {n loc je jf' jo'},
                JEnvRel P.source prog fid H φ n loc je jf' jo' → jf'.length = jo'.length := by
              intro _ _ _ _ _ hj'; induction hj' with
              | nil => rfl
              | cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => simp [ih]
            have hlen1 : (ef.after restf).length = (eo.after resto).length := hlenS hostB.stack
            have hlen2 : restf.length = resto.length := hlenJ htailJ
            cases hro : eo.isRec <;> cases hrf : ef.isRec
            · rfl
            · simp [IxCC.Fir.JEntry.after, JEntry.after, hro, hrf, hlen2] at hlen1
            · simp [IxCC.Fir.JEntry.after, JEntry.after, hro, hrf, hlen2] at hlen1
            · rfl
          have hjenvB : JEnvRel P.source prog fid H φ st1J.nextLocal bodyLocals
              (if eo.isRec then ji :: jenv_d else jenv_d) (ef.after restf) (eo.after resto) := by
            rw [hn1J]
            cases hrec : eo.isRec with
            | false =>
              have hrecF : ef.isRec = false := hisRecEq.symm.trans hrec
              simp only [IxCC.Fir.JEntry.after, JEntry.after, hrec, hrecF, Bool.false_eq_true, ↓reduceIte]
              exact htailBody.bump_nextL (Nat.le_add_right _ _)
            | true =>
              have hrecF : ef.isRec = true := hisRecEq.symm.trans hrec
              simp only [IxCC.Fir.JEntry.after, JEntry.after, hrec, hrecF, ↓reduceIte]
              exact .cons hidJ hefId hparamLen hcapEq hfnJ hpnJ hn1J (by simpa [hrec] using hbcJ)
                hlftJ (Nat.le_add_right _ _) hvmB_d hjeB_d henv_d_body hcapTBody htailBody
          have hpost := hfnInv.2 fid ji ef restf eo resto vm_d jenv_d nextL_d paramNames
            bodyExpr st1J st2J H st φ fl external priv retUniq retDun (lexd ++ ef.params) Γb Δb
            jUniqs jDuns owned' lexb capVals argVals vs ws heap ram rfl rfl rfl hcapLen hargLen
            hfnJ hn1J hbcJ hlftJ hostB htypedB heraseB hscopeB hsim hram henvB hjenvB
          obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr,
            hfirB, hownB, hden, hbal, hr2, hp2, hnp, hru, hrd,
            hsim', hvr', henc', hram', hnr2, hsub2⟩ := hpost
          have hlo' : vs.length = eo.params.length := hvsLen
          cases hchF : ef.charged with
          | false =>
            have hchO : eo.charged = false := hch.trans hchF
            refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, ?_, ?_,
              hden, hbal, hr2, hp2, hnp, hru, hrd, hsim', hvr', henc', hram', hnr2, hsub2⟩
            · show IxCC.Fir.eval P.source k ρf Jf (.jmp j args) = .ok wRes
              rw [IxCC.Fir.eval_jmp_of P.source k ρf Jf hl hws]
              simp only [IxCC.Fir.jumpTo, hwsLen, hchF, Bool.false_eq_true, ↓reduceIte]
              rwa [heraseB] at hfirB
            · rw [eval_jmp, hlo, hvs]
              simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, jumpTo, hlo', hchO,
                Bool.false_eq_true, ↓reduceIte]
              exact hownB
          | true =>
            have hchO : eo.charged = true := hch.trans hchF
            refine ⟨haHeap, k + 1, wRes, vr, H', st', φ', fl', pvr, ?_, ?_,
              hden, hbal, hr2, hp2, hnp, hru, hrd, hsim', hvr', henc', hram', hnr2, hsub2⟩
            · show IxCC.Fir.eval P.source (k + 1) ρf Jf (.jmp j args) = .ok wRes
              rw [IxCC.Fir.eval_jmp_of P.source (k + 1) ρf Jf hl hws]
              simp only [IxCC.Fir.jumpTo, hwsLen, hchF, ↓reduceIte]
              rwa [heraseB] at hfirB
            · rw [eval_jmp, hlo, hvs]
              simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, jumpTo, hlo', hchO,
                ↓reduceIte]
              exact hownB
    · simp only [har, throw, throwThe, MonadExceptOf.throw] at hcode
      cases hcode
  | .case x alts d =>
    obtain ⟨hneed, halts, hopt⟩ := checkCode_case htyped
    have parts : x ∈ live ∧
        scopeAlts (signatures P.source) live (stackArities Jf) (eraseAlts alts) = true ∧
        scopeOpt (signatures P.source) live (stackArities Jf) (eraseOpt d) = true := by
      simpa [eraseCode, scopeOk, Bool.and_eq_true, and_assoc] using hscope
    obtain ⟨hxLive, hscopeAlts, hscopeOpt⟩ := parts
    have hax := Ctx.need_avail hneed
    obtain ⟨vx, wx, hvx, hwx, hdenX⟩ := host.den x hax
    simp only [codeE] at hcode
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at hcode
    | some nx =>
      simp only [hlu, bind, StateT.bind, pure, StateT.pure] at hcode
      obtain ⟨⟨altExprs, stA⟩, haltsE, hrest1⟩ := Aiur.except_bind_ok.mp hcode
      obtain ⟨⟨dExpr, stB⟩, hoptE, hdone⟩ := Aiur.except_bind_ok.mp hrest1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
      have hmonoA := altsE_state_mono ⟨P.source⟩ fid alts vm jenv activeSlots st0 stA altExprs haltsE
      have hmonoO := optE_state_mono ⟨P.source⟩ fid d vm jenv activeSlots stA stB dExpr hoptE
      obtain ⟨pvx, mvx, hlocX, hvrX, hencX⟩ :=
        henv.availRel_of_ownedState host x nx vx hlu hax hvx
      rcases after with ⟨heapAfter, ramAfter⟩
      obtain ⟨key, fields, fs, chosen, extraLocals, hvyC, hwyC, hchMatch, hagree', hevCh⟩ :=
        evalExprWith_caseE_dispatch (cx := ⟨P.source⟩) sc rt.ctorsSmall hsim hram hlocX hvrX hencX hdenX hev
      have hflLoc' : (extraLocals ++ locals).find? (·.1 == flParamName) = some (flParamName, flPtr) := by
        rw [hagree' flParamName (Or.inl rfl)]; exact hflLoc
      have henv' : EnvRel P.source.ctors H st0.nextLocal ρo vm φ (extraLocals ++ locals) :=
        henv.congr_locals fun n _ => hagree' (localName n) (Or.inr (Or.inl ⟨n, rfl⟩))
      have hslots' : SlotEnvRel Γ slots φ (extraLocals ++ locals) :=
        hslots.congr_locals fun s => hagree' (slotName s) (Or.inr (Or.inr ⟨s, rfl⟩))
      have hjenv' : JEnvRel P.source prog fid H φ st0.nextLocal (extraLocals ++ locals) jenv Jf Jo :=
        hjenv.congr_locals fun j0 hj0 nm hnm => by
          obtain ⟨n, _, rfl⟩ := hjenv.bound j0 hj0 nm hnm
          exact hagree' (localName n) (Or.inr (Or.inl ⟨n, rfl⟩))
      cases hfind : altExprs.find? (·.1 == key) with
      | some pair =>
        rcases pair with ⟨k', be⟩
        simp only [hfind] at hchMatch
        subst hchMatch
        obtain ⟨body, stBody0, stBody1, hszBody, hleBody, hlftBody, hcodeBody, htypedBody,
            hscopeBody, hfirAlts, hownAlts⟩ :=
          altsE_find?_some_spec (P := P) (Jf := Jf) (Jo := Jo) (ρf := ρf) (ρo := ρo) (H := H)
            (d := d) (slots := slots) haltsE hfind halts hscopeAlts
        have hltSz : body.size < (Code.case x alts d).size := by
          simp only [Code.size]; omega
        have hlft' : ∀ func ∈ stBody1.lifted, prog.findFunction? func.name = some (func.map Nat.cast) :=
          fun func hf' => hlifted func ((hlftBody.trans hmonoO.1).subset hf')
        have hostB := host.setCtor hxLive hvx hvyC
        have hslotsB : SlotEnvRel (Γ.setCtor x key) slots φ (extraLocals ++ locals) := hslots'
        have hpost := ih (by simp only [Code.size] at hsz; omega) hostB hscopeBody htypedBody
          hcodeBody hlft' hsim hram hflLoc' (henv'.bump_nextL hleBody) hslotsB
          (hjenv'.bump_nextL hleBody) hevCh
        obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr,
          hfirB, hownB, hden, hbal, hr2, hp2, hnp, hru, hrd,
          hsim', hvr', henc', hram', hnr2, hsub2⟩ := hpost
        refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, ?_, ?_,
          hden, hbal, hr2, hp2, hnp, hru, hrd, hsim', hvr', henc', hram', hnr2, hsub2⟩
        · show IxCC.Fir.eval P.source k ρf Jf (.case x (eraseAlts alts) (eraseOpt d)) = .ok wRes
          rw [IxCC.Fir.eval_case, hwx, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, hwyC]
          simpa [hfirAlts k] using hfirB
        · rw [eval_case, hvx, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, hvyC]
          simpa [hownAlts k] using hownB
      | none =>
        simp only [hfind] at hchMatch
        obtain ⟨de, hdExprEq, rfl⟩ := hchMatch
        obtain ⟨hfirNone, hownNone⟩ :=
          altsE_find?_none_spec (P := P) (Jf := Jf) (Jo := Jo) (ρf := ρf) (ρo := ρo) (H := H)
            (d := d) (slots := slots) haltsE hfind
        cases d with
        | none =>
          simp only [optE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hoptE
          obtain ⟨rfl, _⟩ := hoptE
          cases hdExprEq
        | some cd =>
          simp only [optE, bind, StateT.bind, pure, StateT.pure] at hoptE
          obtain ⟨⟨cde, stD⟩, hcodeD, hdoneD⟩ := Aiur.except_bind_ok.mp hoptE
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdoneD)
          simp only [Option.some.injEq] at hdExprEq
          subst hdExprEq
          have hltSz : cd.size < (Code.case x alts (some cd)).size := by
            simp only [Code.size, Code.optSize]; omega
          have htypedD : checkCode Δ Γ cd P.borrows P.uniqs retUniq P.source.ctors P.source.known
              jUniqs allowUniqReset false duns retDun jDuns = .ok () := by
            simpa [checkOpt] using hopt
          have hscopeD : scopeOk (signatures P.source) live (stackArities Jf) (eraseCode cd) = true := by
            simpa [eraseOpt, scopeOpt] using hscopeOpt
          have hpost := ih (by simp only [Code.size, Code.optSize] at hsz; omega) host hscopeD htypedD
            hcodeD hlifted hsim hram hflLoc' (henv'.bump_nextL hmonoA.2.1) hslots'
            (hjenv'.bump_nextL hmonoA.2.1) hevCh
          obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr,
            hfirD, hownD, hden, hbal, hr2, hp2, hnp, hru, hrd,
            hsim', hvr', henc', hram', hnr2, hsub2⟩ := hpost
          refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, ?_, ?_,
            hden, hbal, hr2, hp2, hnp, hru, hrd, hsim', hvr', henc', hram', hnr2, hsub2⟩
          · show IxCC.Fir.eval P.source k ρf Jf (.case x (eraseAlts alts) (eraseOpt (some cd))) = .ok wRes
            rw [IxCC.Fir.eval_case, hwx, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, hwyC]
            dsimp only
            rw [hfirNone k]
            exact hfirD
          · rw [eval_case, hvx, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, hvyC]
            dsimp only
            rw [hownNone k]
            exact hownD
  | .ret a =>
    obtain ⟨hretU, Γ', ht, hcl⟩ := checkCode_ret htyped
    have hretD := checkCode_ret_dun htyped
    obtain ⟨v, w, owned₁, hevA, hfa, hd, inv₁, hs, hwk⟩ := takeArg_sem host.takeInv ht
    obtain ⟨toks₁, htok₁, hr₁⟩ := inv₁.roots
    have hnil := closed_nil htok₁ hcl
    subst hnil
    have ho := EnvRoots.nil_inv hr₁
    subst ho
    obtain ⟨skeys, hsk, hsr⟩ := host.slotRoots
    have hsnil := (hsk.same hwk.rset).closed_nil (closed_rset hcl)
    subst hsnil
    have hsv := EnvRoots.nil_inv hsr
    subst hsv
    simp only [codeE, liftExcept] at hcode
    cases ha : argE vm a with
    | error err => simp [ha] at hcode
    | ok ae =>
      simp only [ha, Except.ok.injEq, Prod.mk.injEq] at hcode
      obtain ⟨rfl, _⟩ := hcode
      obtain ⟨hafter, v', w', pv, hevA', hfa', _, hvr, henc⟩ :=
        evalExpr_argE_backward host.den (henv.availRel_of_ownedState host) ha
          (takeArg_avail ht) hev.toEvalExpr
      rw [hevA, Option.some.injEq] at hevA'
      subst hevA'
      rw [hfa, Option.some.injEq] at hfa'
      subst hfa'
      subst hafter
      refine ⟨rfl, 0, w, v, H, st, φ, fl, pv, ?_, ?_, hd,
        hs.balance (by simpa using host.counts),
        ReachablePreserved.refl H external, PrivPreserved.refl, ?_, ?_, ?_,
        hsim, hvr, henc, hram, .refl H, .refl H φ⟩
      · show IxCC.Fir.eval P.source 0 ρf Jf (.ret a) = .ok w
        rw [IxCC.Fir.eval_ret, hfa]; rfl
      · rw [eval_ret, hevA]; rfl
      · intro l hl hEq; subst hEq
        cases a with
        | lit _ | erased => simp [IxCC.Own.evalArg] at hevA
        | var y => exact host.privNoVar l hl y (takeArg_avail ht y rfl) hevA
      · intro hru
        cases a with
        | lit _ | erased => simp [IxCC.Own.evalArg] at hevA; subst hevA; trivial
        | var y =>
          obtain ⟨_, u', hu', hvu⟩ := host.uniqOk y (hretU hru y rfl)
          have : u' = v := Option.some.inj (hu'.symm.trans hevA); subst this
          exact hvu.sameRefs (fun k => by simpa using hs k)
      · intro hrd
        cases a with
        | lit _ | erased =>
          simp only [IxCC.Own.evalArg, Option.some.injEq] at hevA; subst hevA
          exact ⟨trivial, fun _ hr => False.elim (ReachFromVal.imm_false (fun _ h => by cases h) hr)⟩
        | var y =>
          obtain ⟨u', hu', hdu⟩ := host.dunOk y (hretD hrd y rfl)
          have : u' = v := Option.some.inj (hu'.symm.trans hevA); subst this
          exact hdu.1.sameRefs (fun k => by simpa using hs k)
  | .tcall g args =>
    obtain ⟨hretU, Γ', ht, hchk, hcl⟩ := checkCode_tcall htyped
    obtain ⟨hretD, hdA⟩ := checkCode_tcall_dun htyped
    have hs : (signatures P.source).lookup g = some args.length := by
      have : decide ((signatures P.source).lookup g = some args.length) = true ∧
          args.all (argIn live) = true := by
        simpa only [eraseCode, scopeOk, Bool.and_eq_true] using hscope
      simpa using this.1
    obtain ⟨fd, hgLt, _, _⟩ := signatures_lookup hs
    obtain ⟨vs, ws, owned₁, hvs, hws, hds, inv₁, hs₁, hw₁, hbrw, huniq, havArgs⟩ :=
      takeOwnedUniqueArgs_tail_sem host ht hchk hcl
    obtain ⟨toks₁, htok₁, hr₁⟩ := inv₁.roots
    have hnil := closed_nil htok₁ hcl
    subst hnil
    have ho := EnvRoots.nil_inv hr₁
    subst ho
    obtain ⟨skeys, hsk, hsr⟩ := host.slotRoots
    have hsnil := (hsk.same hw₁.rset).closed_nil (closed_rset hcl)
    subst hsnil
    have hsv := EnvRoots.nil_inv hsr
    subst hsv
    have hprivArgs : ∀ l, priv l → ∀ v, v ∈ vs → v ≠ .loc l := by
      intro l hl v hv hEq; subst hEq
      obtain ⟨a, hma, ha⟩ := evalArgs_mem_arg_local hvs (.loc l) hv
      cases a with
      | lit _ | erased => simp [IxCC.Own.evalArg] at ha
      | var y => exact host.privNoVar l hl y (havArgs y hma) ha
    have hdunCall : ∀ v, v ∈ selectUniqueVals (P.borrows.getD g [])
        (zipAnd (P.uniqs.getD g ([], false)).1 (duns.getD g ([], false)).1) vs →
        DunVal P.source.ctors H external (selectOwnedVals (P.borrows.getD g []) vs) v allowUniqReset := by
      intro v hv
      obtain ⟨hvU, hvD⟩ := selectUniqueVals_zipAnd _ _ _ vs v hv
      obtain ⟨a, ha, hevA⟩ := Ctx.dunArgs_vals hdA hvs v hvD
      exact (host.argDun_val ha hevA).of_uniqVal (huniq v hvU)
    simp only [codeE] at hcode
    cases hfd : P.source.fun? g with
    | none => simp [hfd, liftExcept, throw, throwThe, MonadExceptOf.throw] at hcode
    | some fd' =>
      simp only [hfd] at hcode
      by_cases hglt' : g < P.source.size
      · simp only [hglt', ↓reduceIte, pure, bind] at hcode
        by_cases har : (args.length == fd'.params.length) = true
        · simp only [har, ↓reduceIte] at hcode
          obtain ⟨⟨aes, stA⟩, haesL, hdone⟩ := Aiur.except_bind_ok.mp hcode
          obtain ⟨haes, rfl⟩ := liftExcept_ok haesL
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
          simp only [MutExpr.map, varE, List.map_cons] at hev
          cases hev with
          | call hargsEv hfnCall hfnInv =>
            cases hargsEv with
            | cons hflEv haesEv =>
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hflEv.toEvalExpr hflLoc
              obtain ⟨rfl, vs', ws', pvs, hvs', hws', _, hvrs, hencs⟩ :=
                evalArgs_argsE_backward host.den (henv.availRel_of_ownedState host) haes
                  havArgs (evalArgsWith_toEvalArgs haesEv)
              rw [hvs, Option.some.injEq] at hvs'
              subst hvs'
              rw [hws, Option.some.injEq] at hws'
              subst hws'
              have hlenVs : vs.length = fd'.params.length :=
                (hds.length.trans (firEvalArgs_length hws)).trans (beq_iff_eq.mp har)
              have hbalT : Balance H external (selectOwnedVals (P.borrows.getD g []) vs) :=
                (by simpa using hs₁ : SameRefs owned (selectOwnedVals (P.borrows.getD g []) vs)).balance
                  (by simpa using host.counts)
              obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr,
                hfirCall, hownCall, hden, hbal, hr2, hp2, hnp, hru, hrd,
                hsim', hvr', henc', hram', hnr2, hsub2⟩ :=
                hfnInv.1 g fd' H st φ fl external priv vs ws pvs _ heap ram rfl rfl rfl
                  hgLt hfd hlenVs hsim hram hds hvrs hencs hbalT hbrw huniq hdunCall
                  host.privClosed hprivArgs
              refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, ?_, ?_,
                hden, hbal, hr2, hp2, hnp, fun h => hru (hretU h), fun h => hrd (hretD h),
                hsim', hvr', henc', hram', hnr2, hsub2⟩
              · show IxCC.Fir.eval P.source k ρf Jf (.tcall g args) = .ok wRes
                rw [IxCC.Fir.eval_tcall, hws, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok]
                exact hfirCall
              · rw [eval_tcall, hvs, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok]
                exact hownCall
        · simp only [har, throw, throwThe, MonadExceptOf.throw] at hcode
          cases hcode
      · simp only [hglt', ↓reduceIte, bind, StateT.bind, Except.bind, liftExcept, throw, throwThe,
          MonadExceptOf.throw] at hcode
        cases hcode
  | .trap =>
    simp only [codeE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcode
    obtain ⟨rfl, _⟩ := hcode
    exact False.elim (trapValE_impossible hev.toEvalExpr)

private theorem evalCode_backward
    {P : IxCC.Own.Plain.Program} {prog : MutProgram F}
    {allowUniqReset : Bool} {duns : DunSigs}
    (sc : PrimSpec.SmallCast F)
    (rt : RuntimeEnv P.source.ctors prog)
    (hdom : contractProgramDomain P.source = true)
    (hpins : BoolPinsOk P.source)
    (fid : IxCC.Fir.FunId)
    {c : Code}
    {H : IxCC.Own.Heap false} {st : PhysState} {φ : Nat → Option Nat} {fl : List Nat}
    {external : Nat → Nat} {priv : Nat → Prop} {retUniq retDun : Bool}
    {live : List IxCC.Fir.Var} {Γ : Ctx} {Δ : JCtx} {jUniqs : JUniq} {jDuns : JDun}
    {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env} {owned : List RVal}
    {slots : IxCC.Src.NatMap RVal} {slotVals : List RVal}
    {lex : Joins} {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    {vm : VarMap} {jenv : List JEntryL} {activeSlots : List Nat}
    {st0 st1 : LowerState} {e : MutExpr Nat}
    {locals : MutEnvironment F Nat} {heap : MutHeap F} {ram : MutRam F}
    {mvRes : MutSourceValue F} {after : MutStore F}
    (host : OwnedState (signatures P.source) H external live Γ ρf ρo owned lex Δ Jf Jo
      P.borrows P.uniqs retUniq P.source.ctors P.source.known priv slots slotVals
      jUniqs allowUniqReset duns retDun jDuns)
    (hscope : scopeOk (signatures P.source) live (stackArities Jf) (eraseCode c) = true)
    (htyped : checkCode Δ Γ c P.borrows P.uniqs retUniq P.source.ctors P.source.known
      jUniqs allowUniqReset false duns retDun jDuns = .ok ())
    (hcode : codeE ⟨P.source⟩ fid vm jenv activeSlots c st0 = .ok (e, st1))
    (hlifted : ∀ func ∈ st1.lifted, prog.findFunction? func.name = some (func.map Nat.cast))
    (hsim : SimHeap H st φ fl)
    (hram : RamRel P.source.ctors st ram)
    (hflLoc : locals.find? (·.1 == flParamName) = some (flParamName, flPtr))
    (henv : EnvRel P.source.ctors H st0.nextLocal ρo vm φ locals)
    (hslots : SlotEnvRel Γ slots φ locals)
    (hjenv : JEnvRel P.source prog fid H φ st0.nextLocal locals jenv Jf Jo)
    (hev : EvalExprWith prog (FnInv P prog allowUniqReset duns) locals
      (e.map Nat.cast) (heap, ram) mvRes after) :
    CodePost P allowUniqReset H external priv retUniq retDun ρf ρo Jf Jo c slots φ
      heap mvRes after :=
  evalCode_backward_aux sc rt hdom hpins fid c.size (Nat.le_refl _)
    host hscope htyped hcode hlifted hsim hram hflLoc henv hslots hjenv hev

/-! ### 4.5 `lowerOwnPlain` Function Lookup & Main Call-Level Backward Soundness -/

private theorem mapM_ok_of_mem_local {α β ε : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys →
      ∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y
  | [], _, _, _, hx => by cases hx
  | a :: as, ys, h, x, hx => by
    simp only [List.mapM_cons] at h
    obtain ⟨v, hv, rest⟩ := Aiur.except_bind_ok.mp h
    obtain ⟨vs, hvs, hdone⟩ := Aiur.except_bind_ok.mp rest
    obtain rfl := Aiur.except_pure_ok.mp hdone
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨v, List.mem_cons_self, hv⟩
    · obtain ⟨y, hy, hfy⟩ := mapM_ok_of_mem_local hvs x hmem
      exact ⟨y, List.mem_cons_of_mem v hy, hfy⟩

private theorem lowerOwnPlain_fun_spec
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (hlow : lowerOwnPlain P = .ok prog)
    (htc : typecheck (prog.toField F) = .ok ())
    {g : IxCC.Fir.FunId} {fd : IxCC.Fir.Fun}
    (hgLt : g < P.source.size) (hfd : P.source.fun? g = some fd) :
    ∃ (body : Code) (bodyExpr : MutExpr Nat) (stF : LowerState),
      let paramNames := (List.range fd.params.length).map localName
      P.bodies.get? g = some body ∧
      codeE ⟨P.source⟩ g (bindVm [] (fd.params.map Prod.fst) paramNames) [] [] body
        { nextLocal := fd.params.length } = .ok (bodyExpr, stF) ∧
      (prog.toField F).findFunction? (funName g) = some (({
        name := funName g
        params := (flParamName, mutOptCellTy) :: paramNames.map (·, valTy)
        result := valTy
        body := bodyExpr
        isMutable := true
        noMemoize := false } : MutFunction Nat).map Nat.cast) ∧
      (∀ func ∈ stF.lifted, (prog.toField F).findFunction? func.name = some (func.map Nat.cast)) := by
  unfold lowerOwnPlain at hlow
  by_cases h1 : allDistinct (P.source.ctors.map (·.key)) = true
  · simp only [h1, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hlow
    by_cases h2 : P.source.ctors.length < natLimit
    · simp only [h2, ↓reduceIte] at hlow
      obtain ⟨fnGroups, hfnGroups, hrest1⟩ := Aiur.except_bind_ok.mp hlow
      obtain ⟨entries, _, hdone⟩ := Aiur.except_bind_ok.mp hrest1
      obtain rfl := Aiur.except_pure_ok.mp hdone
      have hmemFL : (g, fd) ∈ P.source.funList :=
        List.mem_filterMap.mpr ⟨g, List.mem_range.mpr hgLt, by simp [hfd]⟩
      obtain ⟨grp, hgrpMem, hgrpOk⟩ := mapM_ok_of_mem_local hfnGroups (g, fd) hmemFL
      cases hbody : P.bodies.get? g with
      | none => simp [hbody, throw, throwThe, MonadExceptOf.throw] at hgrpOk
      | some body =>
        simp only [hbody] at hgrpOk
        unfold funE at hgrpOk
        obtain ⟨⟨⟨pns0, bodyExpr0⟩, stF0⟩, hrun, hretG⟩ := Aiur.except_bind_ok.mp hgrpOk
        obtain rfl := Aiur.except_pure_ok.mp hretG
        simp only [bind, pure] at hrun
        obtain ⟨⟨pns, stP⟩, hfl, hrestRun⟩ := Aiur.except_bind_ok.mp hrun
        obtain ⟨⟨bodyExpr, stF⟩, hcodeB, hdoneRun⟩ := Aiur.except_bind_ok.mp hrestRun
        obtain ⟨hpair, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdoneRun)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        obtain ⟨rfl, rfl⟩ := freshLocals_spec fd.params.length {} stP pns hfl
        have hpnEq : (List.range fd.params.length).map (fun k => localName (0 + k)) =
            (List.range fd.params.length).map localName := by
          apply List.map_congr_left; intro k _; simp
        rw [hpnEq] at hcodeB
        let mainFn : MutFunction Nat := {
          name := funName g
          params := (flParamName, mutOptCellTy) ::
            ((List.range fd.params.length).map localName).map (·, valTy)
          result := valTy
          body := bodyExpr
          isMutable := true
          noMemoize := false
        }
        have hmemProg : ∀ func ∈ mainFn :: stF.lifted,
            func ∈ (entries ++ fnGroups.flatten ++ runtimeFunctions P.source.ctors ++ defaultPrimFns) := by
          intro func hf'
          have hmemFlat : func ∈ fnGroups.flatten :=
            List.mem_flatten.mpr ⟨mainFn :: stF.lifted, by simpa [mainFn, hpnEq] using hgrpMem, hf'⟩
          simp [hmemFlat]
        refine ⟨body, bodyExpr, stF, rfl, by simpa using hcodeB, ?_, ?_⟩
        · exact findFunction?_toField_of_mem_typecheck htc (hmemProg mainFn List.mem_cons_self)
        · intro func hf'
          exact findFunction?_toField_of_mem_typecheck htc
            (hmemProg func (List.mem_cons_of_mem _ hf'))
    · simp only [h2, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hlow
      cases hlow
  · simp [h1, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hlow

private theorem lowerOwnPlain_fn_backward
    (sc : PrimSpec.SmallCast F)
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    {allowUniqReset : Bool} {duns : DunSigs}
    (hdom : contractProgramDomain P.source = true)
    (hpins : BoolPinsOk P.source)
    (hbodies : BodiesCheckedJ P.source P.bodies P.borrows P.uniqs allowUniqReset false duns)
    (hlow : lowerOwnPlain P = .ok prog)
    (htc : typecheck (prog.toField F) = .ok ())
    {name : String} {args : List (MutSourceValue F)}
    {before after : MutStore F} {result : MutSourceValue F}
    (hev : EvalFn (prog.toField F) name args before result after) :
    FnInv P (prog.toField F) allowUniqReset duns name args before result after := by
  have rt : RuntimeEnv P.source.ctors (prog.toField F) := RuntimeEnv.of_lowerOwnPlain hlow htc
  refine evalFn_strong_ind (FnInv P (prog.toField F) allowUniqReset duns) ?_ hev
  intro fnName args' locals bodyExpr' before' result' after' hprep hbodyEv
  constructor
  · -- Case (1): User function `funName g`
    intro g fd H st φ fl external priv vs ws pvs argVals heap ram
      hname hargs hbef hgLt hfd hlenVs hsim hram hds hvrs hencs hbal hbrw huniq hdun hprivC hprivArgs
    subst hname; subst hargs; subst hbef
    obtain ⟨body, bodyExpr, stF, hbodyP, hcodeB, hfindG, hlftG⟩ :=
      lowerOwnPlain_fun_spec (F := F) hlow htc hgLt hfd
    obtain ⟨body', jUniqs, jDuns, hbodyP', herase, htyped⟩ := hbodies g fd hgLt hfd
    rw [hbodyP, Option.some.injEq] at hbodyP'
    subst hbodyP'
    obtain ⟨_, hfreshParams, hscopeBody⟩ := contractProgramDomain_function hdom hgLt hfd
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨func', hfind', _, _, rfl, rfl⟩ := fnCase
      rw [hfindG, Option.some.injEq] at hfind'
      subst hfind'
      simp only [MutFunction.map, List.map_cons, List.map_map, Function.comp_def,
        List.zip_cons_cons] at hbodyEv
      have host := ownedState_entryDun_exact (signatures P.source) H external
        (fd.params.map Prod.fst) (P.borrows.getD g []) (P.uniqs.getD g ([], false)).1
        (duns.getD g ([], false)).1 vs ws hds (by simpa using hlenVs) hfreshParams
        hbal hbrw P.borrows P.uniqs (P.uniqs.getD g ([], false)).2 P.source.ctors P.source.known
        priv allowUniqReset huniq hdun hprivC hprivArgs jUniqs duns (duns.getD g ([], false)).2 jDuns
      have henv := envRel_funEntry (ps := fd.params.map Prod.fst) hsim (by simpa using hlenVs) hvrs hencs
      simp only [List.length_map] at henv
      have hpost := evalCode_backward sc rt hdom hpins g host (by rw [herase]; exact hscopeBody)
        htyped hcodeB hlftG hsim hram (by simp) henv (SlotEnvRel.of_leaf host) .nil hbodyEv
      obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr,
        hfirB, hownB, hden, hbal', hr2, hp2, hnp, hru, hrd,
        hsim', hvr', henc', hram', hnr2, hsub2⟩ := hpost
      have hwsLen : ws.length = fd.params.length := hds.length.symm.trans hlenVs
      refine ⟨haHeap, k + 1, wRes, vr, H', st', φ', fl', pvr, ?_, ?_,
        hden, hbal', hr2, hp2, hnp, hru, hrd, hsim', hvr', henc', hram', hnr2, hsub2⟩
      · rw [IxCC.Fir.evalCall_eq, hfd]
        simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, IxCC.Fir.callFun,
          hwsLen, ↓reduceIte]
        rwa [herase] at hfirB
      · rw [evalCall_of (P := P) (k := k + 1) (H := H) hfd hbodyP]
        simp only [callFun, hlenVs, ↓reduceIte]
        exact hownB
    · obtain ⟨_, hfindNone, _, _, _⟩ := mapCase
      rw [hfindG] at hfindNone; cases hfindNone
  · -- Case (2): Lifted join-point function `ji.fnName`
    intro fid ji ef restf eo resto vm_d jenv_d nextL_d paramNames bodyExpr st1 st2
      H st φ fl external priv retUniq retDun live Γb Δb jUniqs jDuns owned' lexb
      capVals argVals vs ws heap ram
      hname hargs hbef hcapLen hargLen hfnJ hn1J hbcJ hlftJ hostB htypedB heraseB hscopeB
      hsim hram henvB hjenvB
    subst hname; subst hargs; subst hbef
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨func', hfind', _, _, rfl, rfl⟩ := fnCase
      rw [hfnJ, Option.some.injEq] at hfind'
      subst hfind'
      simp only [MutFunction.map, List.map_cons, List.map_map, Function.comp_def,
        List.map_id', List.zip_cons_cons] at hbodyEv
      exact evalCode_backward sc rt hdom hpins fid hostB (by rw [heraseB]; exact hscopeB)
        htypedB hbcJ hlftJ hsim hram (by simp) henvB (SlotEnvRel.of_leaf hostB) hjenvB hbodyEv
    · obtain ⟨_, hfindNone, _, _, _⟩ := mapCase
      rw [hfnJ] at hfindNone; cases hfindNone

/-- **Function-level backward soundness of `lowerOwnPlain`:**
Any succeeding `Aiur.Mutable.EvalFn` execution of a lowered function `funName g` from
well-typed, balanced arguments back-simulates BOTH `IxCC.Fir.evalCall` and
`IxCC.Own.Plain.evalCall` (with zero `.stuck` disjunct), preserving `SimHeap`, `RamRel`,
`ValRel`, `EncVal`, and heap balance. -/
theorem lowerOwnPlain_call_backward
    (sc : PrimSpec.SmallCast F)
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    {allowUniqReset : Bool} {duns : DunSigs}
    (hdom : contractProgramDomain P.source = true)
    (hpins : BoolPinsOk P.source)
    (hbodies : BodiesCheckedJ P.source P.bodies P.borrows P.uniqs allowUniqReset false duns)
    (hlow : lowerOwnPlain P = .ok prog)
    (htc : typecheck (prog.toField F) = .ok ())
    {g : IxCC.Fir.FunId} {fd : IxCC.Fir.Fun}
    (hgLt : g < P.source.size) (hfd : P.source.fun? g = some fd)
    {H : IxCC.Own.Heap false} {st : PhysState} {φ : Nat → Option Nat} {fl : List Nat}
    {external : Nat → Nat} {priv : Nat → Prop}
    {vs : List RVal} {ws : List IxCC.Fir.Val} {pvs : List PhysVal}
    {argVals : List (MutSourceValue F)}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {result : MutSourceValue F}
    (hlenVs : vs.length = fd.params.length)
    (hsim : SimHeap H st φ fl)
    (hram : RamRel P.source.ctors st ram)
    (hds : IxCC.Sem.Forall2 (IxCC.Own.Proof.Den H) vs ws)
    (hvrs : List.Forall₂ (ValRel φ) vs pvs)
    (hencs : List.Forall₂ (EncVal P.source.ctors) pvs argVals)
    (hbal : Balance H external (selectOwnedVals (P.borrows.getD g []) vs))
    (hbrw : ∀ v, v ∈ selectBorrowedVals (P.borrows.getD g []) vs → ReachableFrom H external v)
    (huniq : ∀ v, v ∈ selectUniqueVals (P.borrows.getD g []) (P.uniqs.getD g ([], false)).1 vs →
      UniqVal P.source.ctors H external (selectOwnedVals (P.borrows.getD g []) vs) v allowUniqReset)
    (hdun : ∀ v, v ∈ selectUniqueVals (P.borrows.getD g [])
        (zipAnd (P.uniqs.getD g ([], false)).1 (duns.getD g ([], false)).1) vs →
      DunVal P.source.ctors H external (selectOwnedVals (P.borrows.getD g []) vs) v allowUniqReset)
    (hprivC : IsoClosed H priv)
    (hprivArgs : ∀ l, priv l → ∀ v, v ∈ vs → v ≠ .loc l)
    (hev : EvalFn (prog.toField F) (funName g) (flPtr :: argVals) (heap, ram) result (heap', ram')) :
    heap' = heap ∧
    ∃ (k : Nat) (w : IxCC.Fir.Val) (v : RVal) (H' : IxCC.Own.Heap false)
      (st' : PhysState) (φ' : Nat → Option Nat) (fl' : List Nat) (pv : PhysVal),
      IxCC.Fir.evalCall P.source k g ws = .ok w ∧
      IxCC.Own.Plain.evalCall P k g vs H = .ok (v, H') ∧
      IxCC.Own.Proof.Den H' v w ∧
      Balance H' external [v] ∧
      SimHeap H' st' φ' fl' ∧
      ValRel φ' v pv ∧
      EncVal P.source.ctors pv result ∧
      RamRel P.source.ctors st' ram' := by
  have hinv := lowerOwnPlain_fn_backward sc hdom hpins hbodies hlow htc hev
  obtain ⟨hheap, k, w, v, H', st', φ', fl', pv,
      hfir, hown, hden, hbal', _, _, _, _, _, hsim', hvr', henc', hram', _, _⟩ :=
    hinv.1 g fd H st φ fl external priv vs ws pvs argVals heap ram
      rfl rfl rfl hgLt hfd hlenVs hsim hram hds hvrs hencs hbal hbrw huniq hdun hprivC hprivArgs
  exact ⟨hheap, k, w, v, H', st', φ', fl', pv, hfir, hown, hden, hbal', hsim', hvr', henc', hram'⟩

end CodeBackward

/-! ## 5. Entry-Point Backward Soundness, Goldilocks STARK Soundness, and Non-Vacuity -/

/-- Exact scalar decoding relation between a field output `r : F` returned by `entryE` (`main<i>`)
and the `IxCC.Fir.Val` produced by `IxCC.Fir.evalCall`:
- either a 31-bit natural literal `m < natLimit` (`Val::N(m)`), or
- a 0-arity constructor `c` (`Val::C0(idx)`) recorded in `ctors` with `entry.arity = 0`. -/
def ScalarOutputMatch {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo)
    (w : IxCC.Fir.Val) (r : F) : Prop :=
  (∃ m < natLimit, w = .lit (.nat m) ∧ r = (m : F)) ∨
  (∃ c idx entry, w = .ctor c [] ∧ ctorEntry? ctors c.key = some (idx, entry) ∧
    entry.arity = 0 ∧ r = (idx : F))

section EntryAndStark

variable {F : Type} [Field F] [DecidableEq F]

private theorem entryParamName_nodup (n : Nat) :
    ((List.range n).map entryParamName).Nodup := by
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  intro a _ b _ h
  exact entryParamName_inj h

private theorem flParamName_ne_entryParamName (j : Nat) :
    flParamName ≠ entryParamName j := by
  intro h
  have hch := congrArg (fun s => s.toList.head?) h
  simp [flParamName, entryParamName] at hch

private theorem lowerOwnPlain_entry_spec
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (hlow : lowerOwnPlain P = .ok prog)
    (htc : typecheck (prog.toField F) = .ok ())
    {i : Nat} {exp : IxCC.Fir.FunId}
    (hexp : P.source.exports[i]? = some exp) :
    ∃ (fd : IxCC.Fir.Fun) (entryFn : MutFunction Nat),
      P.source.fun? exp = some fd ∧
      entryE P.source i exp = .ok entryFn ∧
      entryFn.name = entryName i ∧
      entryFn.params = (List.range fd.params.length).map (fun j => (entryParamName j, .field)) ∧
      entryFn.body =
        letE flParamName (.alloc optNoneE) (
          .matchValue
            (.call (funName exp)
              (varE flParamName :: (List.range fd.params.length).map fun j =>
                valNE (varE (entryParamName j))))
            [ (pValN (.bind "_r"), varE "_r"),
              (pValC0 (.bind "_r"), varE "_r"),
              (.wildcard, trapFieldE "entry: non-scalar result") ]) ∧
      (prog.toField F).findFunction? (entryName i) = some (entryFn.map Nat.cast) := by
  unfold lowerOwnPlain at hlow
  by_cases h1 : allDistinct (P.source.ctors.map (·.key)) = true
  · simp only [h1, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hlow
    by_cases h2 : P.source.ctors.length < natLimit
    · simp only [h2, ↓reduceIte] at hlow
      obtain ⟨fnGroups, _, hrest1⟩ := Aiur.except_bind_ok.mp hlow
      obtain ⟨entries, hentries, hdone⟩ := Aiur.except_bind_ok.mp hrest1
      obtain rfl := Aiur.except_pure_ok.mp hdone
      have hiLt : i < P.source.exports.length := (List.getElem?_eq_some_iff.mp hexp).1
      have hgetExp : P.source.exports[i]'hiLt = exp := (List.getElem?_eq_some_iff.mp hexp).2
      have hmemZip : (i, exp) ∈ (List.range P.source.exports.length).zip P.source.exports := by
        rw [List.mem_iff_getElem]
        refine ⟨i, by simp [hiLt], ?_⟩
        simp [hgetExp]
      obtain ⟨entryFn, hentryMem, hentryOk⟩ :=
        mapM_ok_of_mem_local hentries (i, exp) hmemZip
      have hentryOk' := hentryOk
      unfold entryE at hentryOk'
      cases hfd : P.source.fun? exp with
      | none => simp [hfd, throw, throwThe, MonadExceptOf.throw] at hentryOk'
      | some fd =>
        simp only [hfd] at hentryOk'
        by_cases hlt : exp < P.source.size
        · simp only [hlt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hentryOk'
          subst hentryOk'
          have hmemProg : {
              name := entryName i
              params := (List.range fd.params.length).map fun j => (entryParamName j, .field)
              result := .field
              isMutable := true
              noMemoize := false
              body :=
                letE flParamName (.alloc optNoneE) <|
                .matchValue
                  (.call (funName exp)
                    (varE flParamName :: (List.range fd.params.length).map fun j =>
                      valNE (varE (entryParamName j))))
                  [ (pValN (.bind "_r"), varE "_r"),
                    (pValC0 (.bind "_r"), varE "_r"),
                    (.wildcard, trapFieldE "entry: non-scalar result") ]
            } ∈ (entries ++ fnGroups.flatten ++ runtimeFunctions P.source.ctors ++ defaultPrimFns) := by
            simp [hentryMem]
          exact ⟨fd, _, rfl, hentryOk, rfl, rfl, rfl,
            findFunction?_toField_of_mem_typecheck htc hmemProg⟩
        · simp only [hlt, ↓reduceIte, bind, Except.bind, throw, throwThe,
            MonadExceptOf.throw] at hentryOk'
          cases hentryOk'
    · simp only [h2, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hlow
      cases hlow
  · simp [h1, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hlow

private theorem evalArgs_entry_valN
    {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {ns : List Nat}
    (hloc : ∀ j (hj : j < ns.length),
      locals.find? (·.1 == entryParamName j) =
        some (entryParamName j, .field ((ns[j]'hj : Nat) : F))) :
    ∀ (k base : Nat) {s s' : MutStore F} {vs : List (MutSourceValue F)},
      base + k ≤ ns.length →
      EvalArgs prog locals
        (((List.range' base k).map fun j => valNE (varE (entryParamName j))).map
          (MutExpr.map Nat.cast))
        s vs s' →
      s' = s ∧
      vs = ((ns.drop base).take k).map fun m =>
        .construct valEnumName "N" [.field (m : F)] := by
  intro k
  induction k with
  | zero =>
    intro base s s' vs _ hev
    cases hev
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro base s s' vs hsub hev
    simp only [List.range'_succ, List.map_cons] at hev
    cases hev with
    | cons hhead htail =>
      simp only [valNE, varE, MutExpr.map, List.map_cons, List.map_nil] at hhead
      obtain ⟨vArg, hvArg, rfl⟩ := evalExpr_construct1_inv hhead
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvArg (hloc base (by omega))
      obtain ⟨rfl, rfl⟩ := ih (base + 1) (by omega) htail
      refine ⟨rfl, ?_⟩
      have hdrop : ns.drop base = ns[base]'(by omega) :: ns.drop (base + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hdrop]
      rfl

private theorem litArgs_valRel (ns : List Nat) :
    List.Forall₂ (ValRel (fun _ => none)) (IxCC.Own.Plain.litArgs ns)
      (ns.map fun n => PhysVal.imm (.lit (.nat n))) := by
  induction ns with
  | nil => exact .nil
  | cons n ns ih => exact .cons rfl ih

omit [DecidableEq F] in
private theorem litArgs_encVal (ctors : List IxCC.Lam.CtorInfo)
    {ns : List Nat} (hns : ∀ n ∈ ns, n < natLimit) :
    List.Forall₂ (EncVal (F := F) ctors)
      (ns.map fun n => PhysVal.imm (.lit (.nat n)))
      (ns.map fun (n : Nat) => .construct valEnumName "N" [.field (n : F)]) := by
  induction ns with
  | nil => exact .nil
  | cons n ns ih =>
    exact .cons (.nat (hns n List.mem_cons_self))
      (ih fun m hm => hns m (List.mem_cons_of_mem n hm))

/-- **Entry-point backward soundness of `compileFirToMutable`:**
Any succeeding `Aiur.Mutable.EvalFn` execution of a compiled entry point `main<i>` on 31-bit
natural inputs `ns` starting from empty heap and RAM `([], [])` leaves `heap = []` and
back-simulates BOTH `IxCC.Fir.evalCall` and `IxCC.Own.Plain.evalCall` (with zero `.stuck`
disjunct), matching the decoded scalar result via `ScalarOutputMatch`. -/
theorem compileFirToMutable_entry_backward
    {F : Type} [Field F] [DecidableEq F]
    (sc : PrimSpec.SmallCast F)
    {fir : IxCC.Fir.Program} {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (hcomp : compileFirToMutable fir = .ok (P, prog))
    (htc : typecheck (prog.toField F) = .ok ())
    {i : Nat} {exp : IxCC.Fir.FunId}
    (hexp : fir.exports[i]? = some exp)
    (hexpLt : exp < fir.size)
    {ns : List Nat}
    (hns : ∀ n ∈ ns, n < natLimit)
    {r : F} {heap : MutHeap F} {ram : MutRam F}
    (heval : EvalFn (prog.toField F) (entryName i)
      (ns.map fun n => .field (n : F)) ([], []) (.field r) (heap, ram)) :
    heap = [] ∧
    ∃ (k : Nat) (w : IxCC.Fir.Val) (rv : IxCC.Own.RVal) (H' : IxCC.Own.Heap false),
      IxCC.Fir.evalCall fir k exp (IxCC.Fir.litArgs ns) = .ok w ∧
      IxCC.Own.Plain.evalCall P k exp (IxCC.Own.Plain.litArgs ns) {} = .ok (rv, H') ∧
      IxCC.Own.Proof.Den H' rv w ∧
      ScalarOutputMatch fir.ctors w r := by
  obtain ⟨hPsrc, hchk, hlow⟩ := compileFirToMutable_parts hcomp
  have hcontract := IxCC.Own.Plain.checkOwnedJ_contract hchk
  obtain ⟨hdom, hboolPins, hbrwV, huniqV, _, hbodies⟩ :=
    IxCC.Own.Plain.checkContractOwnedJ_parts hcontract
  have hpins : BoolPinsOk fir := IxCC.Own.Plain.checkBoolPins_sound hboolPins
  have hexpMem : exp ∈ fir.exports := List.mem_of_getElem? hexp
  have hbrwAll := IxCC.Own.Plain.borrowsValid_export hbrwV hexpMem
  have huniqAll := IxCC.Own.Plain.uniqsValid_export huniqV hexpMem
  let sigs := IxCC.Own.Plain.ownSigs fir P.bodies P.borrows P.uniqs false
  have hdunAll := IxCC.Own.Plain.zipAnd_all_false_left _ (sigs.duns.getD exp ([], false)).1 huniqAll
  obtain ⟨fd, entryFn, hfd, _, _, hparamsEq, hbodyEq, hfindEntry⟩ :=
    lowerOwnPlain_entry_spec (F := F) hlow htc (by rw [hPsrc]; exact hexp)
  rw [hPsrc] at hfd
  have hnsMap : ∀ (xs : List Nat),
      (xs.map fun n => (MutValue.field (n : F) : MutSourceValue F)) =
      xs.map fun (n : Nat) => .field (n : F) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a as ih => simpa using ih
  rw [hnsMap ns] at heval
  cases heval with
  | intro hprep hbodyEv =>
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨func', hfind', hlenArgs, _, rfl, rfl⟩ := fnCase
      rw [hfindEntry, Option.some.injEq] at hfind'
      subst hfind'
      simp only [MutFunction.map, hparamsEq, hbodyEq, List.map_map, Function.comp_def] at hlenArgs hbodyEv
      have hnsLen : ns.length = fd.params.length := by
        have hlen := congrArg List.length hlenArgs
        simpa using hlen.symm
      simp only [letE, optNoneE, MutExpr.map, MutPattern.map, List.map_nil] at hbodyEv
      cases hbodyEv with
      | letValue halloc hpat hmatch =>
        obtain ⟨vOpt, hMid0, rMid0, hvOpt, hmvFl, hsMid0⟩ := evalExpr_alloc_inv halloc
        cases hvOpt with
        | construct hnil =>
          cases hnil
          simp only [MutPattern.bindings, Option.some.injEq] at hpat
          subst hpat
          subst hmvFl
          subst hsMid0
          simp only [MutValue.type, List.length_nil, List.nil_append, List.cons_append] at hmatch
          -- Match `matchValue (.call (funName exp) ...) [...]`
          have hflValEq : (MutValue.mutPtr (MutTy.enum optCellEnumName) 0 : MutSourceValue F) = flPtr := rfl
          have hoptValEq : (MutValue.construct optCellEnumName "None" [] : MutSourceValue F) = encOptCell none := rfl
          rw [hflValEq, hoptValEq] at hmatch
          cases hmatch with
          | @matchValue _ _ _ _ midStore _ _ _ _ _ hcall hsel hbr =>
            rcases midStore with ⟨heapMid, ramMid⟩
            cases hcall with
            | call hargsCall hfnCall =>
              simp only [List.map_cons] at hargsCall
              cases hargsCall with
              | cons hflArg hnumArgs =>
                simp only [varE, MutExpr.map] at hflArg
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hflArg (v := flPtr) (by simp)
                have hrangeEq : List.range fd.params.length = List.range' 0 fd.params.length := by
                  rw [List.range_eq_range']
                rw [hrangeEq] at hnumArgs
                obtain ⟨hsEq, hnumVals⟩ := evalArgs_entry_valN (ns := ns) (fun j hj => by
                  simp only [List.find?_cons, beq_false_of_ne (flParamName_ne_entryParamName j)]
                  rw [← hrangeEq]
                  have hlu := lookup_zip_append_getElem
                    (vs := ns.map fun (n : Nat) => (MutValue.field (n : F) : MutSourceValue F))
                    (rest := [])
                    (entryParamName_nodup fd.params.length)
                    (by simp [hnsLen]) j (by simp [← hnsLen, hj])
                  simpa using hlu) fd.params.length 0 (by omega) hnumArgs
                rw [hsEq, hnumVals] at hfnCall
                have htakeAll : (ns.drop 0).take fd.params.length = ns := by
                  simp [hnsLen]
                rw [htakeAll] at hfnCall
                have hram0 : RamRel P.source.ctors PhysState.empty [encOptCell (F := F) none] :=
                  ramRel_empty P.source.ctors
                have hlenLit : (IxCC.Own.Plain.litArgs ns).length = fd.params.length := by
                  simpa [IxCC.Own.Plain.litArgs] using hnsLen
                have hbal0 : Balance ({} : IxCC.Own.Heap false) (fun _ => 0)
                    (selectOwnedVals (P.borrows.getD exp []) (IxCC.Own.Plain.litArgs ns)) := by
                  simpa [selectOwnedVals_all_false _ _ hbrwAll] using
                    IxCC.Own.Plain.balance_lits_empty ns
                have hbrw0 : ∀ v, v ∈ selectBorrowedVals (P.borrows.getD exp [])
                    (IxCC.Own.Plain.litArgs ns) → ReachableFrom ({} : IxCC.Own.Heap false) (fun _ => 0) v := by
                  intro v hv; simp [selectBorrowedVals_all_false _ _ hbrwAll] at hv
                have huniq0 : ∀ v, v ∈ selectUniqueVals (P.borrows.getD exp [])
                    (P.uniqs.getD exp ([], false)).1 (IxCC.Own.Plain.litArgs ns) →
                    UniqVal P.source.ctors ({} : IxCC.Own.Heap false) (fun _ => 0)
                      (selectOwnedVals (P.borrows.getD exp []) (IxCC.Own.Plain.litArgs ns)) v
                      (!mapHasEnsureUnique P.bodies) := by
                  intro v hv; simp [selectUniqueVals_all_false _ _ _ huniqAll] at hv
                have hdun0 : ∀ v, v ∈ selectUniqueVals (P.borrows.getD exp [])
                    (zipAnd (P.uniqs.getD exp ([], false)).1 (sigs.duns.getD exp ([], false)).1)
                    (IxCC.Own.Plain.litArgs ns) →
                    DunVal P.source.ctors ({} : IxCC.Own.Heap false) (fun _ => 0)
                      (selectOwnedVals (P.borrows.getD exp []) (IxCC.Own.Plain.litArgs ns)) v
                      (!mapHasEnsureUnique P.bodies) := by
                  intro v hv; simp [selectUniqueVals_all_false _ _ _ hdunAll] at hv
                obtain ⟨hheapMid, k, w, rv, H', st', φ', fl', pv,
                    hfirCall, hownCall, hden, _, _, hvr, henc, _⟩ :=
                  lowerOwnPlain_call_backward (F := F) sc
                    (allowUniqReset := !mapHasEnsureUnique P.bodies) (duns := sigs.duns)
                    (by rw [hPsrc]; exact hdom)
                    (by rw [hPsrc]; exact hpins)
                    (by rw [hPsrc]; exact hbodies)
                    hlow htc
                    (by rw [hPsrc]; exact hexpLt)
                    (by rw [hPsrc]; exact hfd)
                    hlenLit SimHeap.empty hram0
                    (IxCC.Own.Plain.dens_lits {} ns)
                    (litArgs_valRel ns)
                    (litArgs_encVal P.source.ctors hns)
                    hbal0 hbrw0 huniq0 hdun0
                    (IsoClosed.empty {})
                    (fun _ h => False.elim h)
                    hfnCall
                rw [hPsrc] at hfirCall henc
                simp only [MutPattern.map, pValN, pValC0, varE, List.map_cons, List.map_nil] at hsel hbr
                cases henc with
                | @nat m hm =>
                  have hrvEq : rv = .lit (.nat m) := by
                    cases rv <;> simp [ValRel] at hvr; exact congrArg RVal.lit hvr.symm
                  subst hrvEq
                  have hwEq : w = .lit (.nat m) := by
                    simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
                      Option.some.injEq] at hden
                    exact hden.symm
                  subst hwEq
                  simp [selectArm, MutPattern.bindings, MutPattern.bindingsList, MutExpr.map] at hsel
                  obtain ⟨rfl, rfl⟩ := hsel
                  obtain ⟨hfr, hstFin⟩ := evalExpr_var_eq hbr rfl
                  have hrEq : r = (m : F) := by
                    cases hfr; rfl
                  have hheapEq : heap = [] := (Prod.mk.inj hstFin).1.trans hheapMid
                  exact ⟨hheapEq, k, .lit (.nat m), .lit (.nat m), H', hfirCall, hownCall, hden,
                    Or.inl ⟨m, hm, rfl, hrEq⟩⟩
                | @ctor0 c idx entry hce har0 _ =>
                  have hrvEq : rv = .ctor0 c := by
                    cases rv <;> simp [ValRel] at hvr; exact congrArg RVal.ctor0 hvr.symm
                  subst hrvEq
                  have hwEq : w = .ctor c [] := by
                    simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
                      Option.some.injEq] at hden
                    exact hden.symm
                  subst hwEq
                  simp [selectArm, MutPattern.bindings, MutPattern.bindingsList, MutExpr.map] at hsel
                  obtain ⟨rfl, rfl⟩ := hsel
                  obtain ⟨hfr, hstFin⟩ := evalExpr_var_eq hbr rfl
                  have hrEq : r = (idx : F) := by
                    cases hfr; rfl
                  have hheapEq : heap = [] := (Prod.mk.inj hstFin).1.trans hheapMid
                  exact ⟨hheapEq, k, .ctor c [], .ctor0 c, H', hfirCall, hownCall, hden,
                    Or.inr ⟨c, idx, entry, rfl, hce, har0, hrEq⟩⟩
                | ptr _ =>
                  simp [selectArm, MutPattern.bindings] at hsel
                  obtain ⟨rfl, rfl⟩ := hsel
                  exact False.elim (trapFieldE_impossible hbr)
                | erased =>
                  simp [selectArm, MutPattern.bindings] at hsel
                  obtain ⟨rfl, rfl⟩ := hsel
                  exact False.elim (trapFieldE_impossible hbr)
    · obtain ⟨_, hfindNone, _, _, _⟩ := mapCase
      rw [hfindEntry] at hfindNone; cases hfindNone

/-- **End-to-end Goldilocks STARK circuit soundness (`compileFirToMutable_stark_sound_goldilocks`):**
Any accepted Mutable Aiur STARK trace over `PrimSpec.GF` (`Aiur.Library.U32.Goldilocks.F`)
with `trace.mutRows.length ≤ 2 ^ 39` and `∀ p ∈ trace.mutRows, 1 + p.1.ramOps.length ≤ 32`
for a compiled entry point `main<i>` implies exact `.ok` evaluation in BOTH `IxCC.Fir.evalCall`
and `IxCC.Own.Plain.evalCall` (with zero `.stuck` disjunct) matching the decoded Goldilocks output
via `ScalarOutputMatch`. -/
theorem compileFirToMutable_stark_sound_goldilocks
    {fir : IxCC.Fir.Program} {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    {system : Aiur.Mutable.Circuit.MutSystem PrimSpec.GF}
    (hcomp : compileFirToMutable fir = .ok (P, prog))
    (hsys : Aiur.Mutable.Circuit.compile (prog.toField PrimSpec.GF) = .ok system)
    {i : Nat} {exp : IxCC.Fir.FunId}
    (hentry : checkEntry (prog.toField PrimSpec.GF) (entryName i) = .ok ())
    (hexp : fir.exports[i]? = some exp)
    (hexpLt : exp < fir.size)
    {ns : List Nat}
    (hns : ∀ n ∈ ns, n < natLimit)
    {wires : List (Aiur.Mutable.MutWireValue PrimSpec.GF)}
    {output : Aiur.Mutable.MutWireValue PrimSpec.GF}
    {tOut r : PrimSpec.GF}
    (trace : Aiur.Mutable.Circuit.AcceptedMutTrace system
      ⟨entryName i, wires, output, some (0, tOut)⟩)
    (hlen : trace.mutRows.length ≤ 2 ^ 39)
    (hramBound : ∀ p ∈ trace.mutRows, 1 + p.1.ramOps.length ≤ 32)
    (hargs : Aiur.Mutable.Circuit.Compiler.DecodesValues
      (prog.toField PrimSpec.GF).enums wires
      (Aiur.Mutable.Circuit.entryValues (ns.map fun n => .field (n : PrimSpec.GF))))
    (hres : output.decode (prog.toField PrimSpec.GF).enums = some (.field r)) :
    ∃ (k : Nat) (w : IxCC.Fir.Val) (rv : IxCC.Own.RVal) (H' : IxCC.Own.Heap false),
      IxCC.Fir.evalCall fir k exp (IxCC.Fir.litArgs ns) = .ok w ∧
      IxCC.Own.Plain.evalCall P k exp (IxCC.Own.Plain.litArgs ns) {} = .ok (rv, H') ∧
      IxCC.Own.Proof.Den H' rv w ∧
      ScalarOutputMatch fir.ctors w r := by
  have htc : typecheck (prog.toField PrimSpec.GF) = .ok () :=
    (Aiur.Mutable.Circuit.compile_stages hsys).1
  obtain ⟨source, heap, ram, _, heval, _, hrep⟩ :=
    Aiur.Mutable.Circuit.mutable_circuit_sound_goldilocks hsys hentry trace hlen hramBound hargs hres
  cases hrep
  exact (compileFirToMutable_entry_backward PrimSpec.goldilocks_smallCast hcomp htc hexp hexpLt hns heval).2

/-- **General Goldilocks STARK circuit soundness (`compileFirToMutable_stark_sound_goldilocks_general`):**
Same end-to-end conclusion as `compileFirToMutable_stark_sound_goldilocks`, replacing the
per-row 32-RAM-op cap with the direct total timestamp budget `trace.totalOwnTicks ≤ 2 ^ 56`
(via `Aiur.Mutable.Circuit.mutable_circuit_sound`), accommodating arbitrarily large user chips. -/
theorem compileFirToMutable_stark_sound_goldilocks_general
    {fir : IxCC.Fir.Program} {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    {system : Aiur.Mutable.Circuit.MutSystem PrimSpec.GF}
    (hcomp : compileFirToMutable fir = .ok (P, prog))
    (hsys : Aiur.Mutable.Circuit.compile (prog.toField PrimSpec.GF) = .ok system)
    {i : Nat} {exp : IxCC.Fir.FunId}
    (hentry : checkEntry (prog.toField PrimSpec.GF) (entryName i) = .ok ())
    (hexp : fir.exports[i]? = some exp)
    (hexpLt : exp < fir.size)
    {ns : List Nat}
    (hns : ∀ n ∈ ns, n < natLimit)
    {wires : List (Aiur.Mutable.MutWireValue PrimSpec.GF)}
    {output : Aiur.Mutable.MutWireValue PrimSpec.GF}
    {tOut r : PrimSpec.GF}
    (trace : Aiur.Mutable.Circuit.AcceptedMutTrace system
      ⟨entryName i, wires, output, some (0, tOut)⟩)
    (hticks : trace.totalOwnTicks ≤ 2 ^ 56)
    (hargs : Aiur.Mutable.Circuit.Compiler.DecodesValues
      (prog.toField PrimSpec.GF).enums wires
      (Aiur.Mutable.Circuit.entryValues (ns.map fun n => .field (n : PrimSpec.GF))))
    (hres : output.decode (prog.toField PrimSpec.GF).enums = some (.field r)) :
    ∃ (k : Nat) (w : IxCC.Fir.Val) (rv : IxCC.Own.RVal) (H' : IxCC.Own.Heap false),
      IxCC.Fir.evalCall fir k exp (IxCC.Fir.litArgs ns) = .ok w ∧
      IxCC.Own.Plain.evalCall P k exp (IxCC.Own.Plain.litArgs ns) {} = .ok (rv, H') ∧
      IxCC.Own.Proof.Den H' rv w ∧
      ScalarOutputMatch fir.ctors w r := by
  have htc : typecheck (prog.toField PrimSpec.GF) = .ok () :=
    (Aiur.Mutable.Circuit.compile_stages hsys).1
  have hSmall : Aiur.Mutable.Circuit.OfflineRam.SmallCast PrimSpec.GF (trace.totalOwnTicks + 2 ^ 48) :=
    Aiur.Mutable.Circuit.OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (by
      have hmod : Aiur.Library.U32.Goldilocks.modulus = 2 ^ 64 - 2 ^ 32 + 1 := rfl
      omega)
  obtain ⟨source, heap, ram, _, heval, _, hrep⟩ :=
    Aiur.Mutable.Circuit.mutable_circuit_sound hsys hentry trace hSmall hargs hres
  cases hrep
  exact (compileFirToMutable_entry_backward PrimSpec.goldilocks_smallCast hcomp htc hexp hexpLt hns heval).2

end EntryAndStark

/-! ## 6. Concrete Goldilocks Non-Vacuity Witness (`compileFirToMutable_entry_backward_nonvacuity`) -/

section NonVacuity

/-- Concrete 1-function `IxCC.Fir.Program`: `f0() = 42`, exported at `0`. -/
def nvConstFir : IxCC.Fir.Program :=
  { funs := IxCC.Src.NatMap.ofList
      [(0, { key := .const 0 []
             params := []
             vars := 0
             joins := 0
             body := .ret (.lit (.nat 42)) })]
    size := 1
    exports := [0]
    ctors := []
    known := {} }

private theorem mem_fst_of_mem_zipIdx_local {α : Type} :
    ∀ (l : List α) (n : Nat) (p : α × Nat), p ∈ l.zipIdx n → p.1 ∈ l
  | [], _, _, h => by cases h
  | x :: xs, n, p, h => by
    simp only [List.zipIdx_cons, List.mem_cons] at h
    rcases h with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (mem_fst_of_mem_zipIdx_local xs (n + 1) p h')

private theorem checkTables_eq_of_primTables {F : Type} [NatCast F] [DecidableEq F]
    {prog : MutProgram F}
    (htbls : prog.tables = (PrimSpec.primProgram.toField F).tables)
    (hmaps : prog.maps = (PrimSpec.primProgram.toField F).maps) :
    checkTables prog = checkTables (PrimSpec.primProgram.toField F) := by
  have hfind : ∀ name, prog.findTable? name = (PrimSpec.primProgram.toField F).findTable? name := by
    intro name; simp [MutProgram.findTable?, htbls]
  have htblEq : ∀ t ∈ (PrimSpec.primProgram.toField F).tables,
      checkTable prog t = checkTable (PrimSpec.primProgram.toField F) t := by
    intro t ht
    simp only [PrimSpec.primProgram, MutProgram.toField, MutProgram.map, PrimSpec.primTables,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
    have hforEq : ∀ (rows : List (MutConstant F × Nat)),
        (∀ p ∈ rows, checkTableRow prog t p = checkTableRow (PrimSpec.primProgram.toField F) t p) →
        (for entry in rows do checkTableRow prog t entry) =
        (for entry in rows do checkTableRow (PrimSpec.primProgram.toField F) t entry) := by
      intro rows hrow
      induction rows with
      | nil => rfl
      | cons p ps ih =>
        simp only [List.forIn_cons]
        rw [hrow p List.mem_cons_self]
        cases checkTableRow (PrimSpec.primProgram.toField F) t p with
        | error e => rfl
        | ok u => exact ih (fun q hq => hrow q (List.mem_cons_of_mem p hq))
    have hrowIn : ∀ (n : Nat) (p : MutConstant F × Nat),
        p ∈ ((PrimSpec.rangeInRows n).map (MutConstant.map (Nat.cast : Nat → F))).zipIdx →
        p.1.wellFormed prog.enums = p.1.wellFormed (PrimSpec.primProgram.toField F).enums := by
      intro n p hp
      rcases p with ⟨row, idx⟩
      have hmem : row ∈ (PrimSpec.rangeInRows n).map (MutConstant.map (Nat.cast : Nat → F)) :=
        mem_fst_of_mem_zipIdx_local _ 0 (row, idx) hp
      simp only [PrimSpec.rangeInRows, List.mem_map, List.mem_range] at hmem
      rcases hmem with ⟨_, ⟨_, _, rfl⟩, rfl⟩
      simp [MutConstant.map, MutValue.wellFormed]
    have hrowOut : ∀ (n : Nat) (p : MutConstant F × Nat),
        p ∈ ((PrimSpec.rangeOutRows n).map (MutConstant.map (Nat.cast : Nat → F))).zipIdx →
        p.1.wellFormed prog.enums = p.1.wellFormed (PrimSpec.primProgram.toField F).enums := by
      intro n p hp
      rcases p with ⟨row, idx⟩
      have hmem : row ∈ (PrimSpec.rangeOutRows n).map (MutConstant.map (Nat.cast : Nat → F)) :=
        mem_fst_of_mem_zipIdx_local _ 0 (row, idx) hp
      simp only [PrimSpec.rangeOutRows, List.mem_map, List.mem_replicate] at hmem
      rcases hmem with ⟨_, ⟨_, rfl⟩, rfl⟩
      simp [MutConstant.map, MutValue.wellFormed]
    have hpf1 : ∀ s, requirePointerFree prog.enums s (.tuple [.field]) =
        requirePointerFree (PrimSpec.primProgram.toField F).enums s (.tuple [.field]) := fun s => by
      simp [requirePointerFree, MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
        MutTy.layoutWith, MutTy.checkNames]
    have hpf0 : ∀ s, requirePointerFree prog.enums s (.tuple []) =
        requirePointerFree (PrimSpec.primProgram.toField F).enums s (.tuple []) := fun s => by
      simp [requirePointerFree, MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
        MutTy.layoutWith, MutTy.checkNames]
    have hcn1 : (MutTy.tuple [.field]).checkNames prog.enums =
        (MutTy.tuple [.field]).checkNames (PrimSpec.primProgram.toField F).enums := by
      simp [MutTy.checkNames]
    have hcn0 : (MutTy.tuple []).checkNames prog.enums =
        (MutTy.tuple []).checkNames (PrimSpec.primProgram.toField F).enums := by
      simp [MutTy.checkNames]
    rcases ht with rfl | rfl | rfl | rfl
    · unfold checkTable
      simp only [PrimSpec.u8RangeInTable, hcn1, hpf1]
      congr 1; funext _; congr 1; funext _
      exact hforEq _ fun p hp => by simp [checkTableRow, hrowIn 256 p hp]
    · unfold checkTable
      simp only [PrimSpec.u8RangeOutTable, hcn0, hpf0]
      congr 1; funext _; congr 1; funext _
      exact hforEq _ fun p hp => by simp [checkTableRow, hrowOut 256 p hp]
    · unfold checkTable
      simp only [PrimSpec.u7RangeInTable, hcn1, hpf1]
      congr 1; funext _; congr 1; funext _
      exact hforEq _ fun p hp => by simp [checkTableRow, hrowIn 128 p hp]
    · unfold checkTable
      simp only [PrimSpec.u7RangeOutTable, hcn0, hpf0]
      congr 1; funext _; congr 1; funext _
      exact hforEq _ fun p hp => by simp [checkTableRow, hrowOut 128 p hp]
  have hmapEq : ∀ m ∈ (PrimSpec.primProgram.toField F).maps,
      checkMap prog m = checkMap (PrimSpec.primProgram.toField F) m := by
    intro m hm
    simp only [PrimSpec.primProgram, MutProgram.toField, MutProgram.map, PrimSpec.primMaps,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;>
      simp [checkMap, PrimSpec.u8RangeMap, PrimSpec.u7RangeMap, hfind, MutTy.checkNames,
        requirePointerFree, MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
        MutTy.layoutWith, findDuplicate]
  have hforT : ∀ (ts : List (MutTable F)),
      (∀ t ∈ ts, checkTable prog t = checkTable (PrimSpec.primProgram.toField F) t) →
      (forIn ts PUnit.unit fun table _ => do checkTable prog table; pure (.yield ())) =
      (forIn ts PUnit.unit fun table _ => do
        checkTable (PrimSpec.primProgram.toField F) table; pure (.yield ())) := by
    intro ts hts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.forIn_cons]
      rw [hts t List.mem_cons_self]
      cases checkTable (PrimSpec.primProgram.toField F) t with
      | error e => rfl
      | ok u => exact ih (fun x hx => hts x (List.mem_cons_of_mem t hx))
  have hforM : ∀ (ms : List MutMapDecl),
      (∀ m ∈ ms, checkMap prog m = checkMap (PrimSpec.primProgram.toField F) m) →
      (for map in ms do checkMap prog map) =
      (for map in ms do checkMap (PrimSpec.primProgram.toField F) map) := by
    intro ms hms
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      simp only [List.forIn_cons]
      rw [hms m List.mem_cons_self]
      cases checkMap (PrimSpec.primProgram.toField F) m with
      | error e => rfl
      | ok u => exact ih (fun x hx => hms x (List.mem_cons_of_mem m hx))
  unfold checkTables
  rw [htbls, hmaps]
  cases findDuplicate ((PrimSpec.primProgram.toField F).tables.map (·.name)) [] with
  | some _ => rfl
  | none =>
    dsimp only
    congr 1
    · exact hforT _ htblEq
    · funext _; exact hforM _ hmapEq

private theorem natDigits_zero : natDigits 0 = ['0'] := by
  unfold natDigits; rfl

private theorem entryName_zero : entryName 0 = "main0" := by
  simp [entryName, natDigits_zero]

private theorem funName_zero : funName 0 = "f0" := by
  simp [funName, natDigits_zero]

private theorem patternTypes_map_eq {α β : Type} (f : α → β) (decls : MutDeclarations)
    (caller : String) :
    (∀ (pat : MutPattern α) (ty : MutTy),
      patternTypes decls caller (pat.map f) ty = patternTypes decls caller pat ty) ∧
    (∀ (pats : List (MutPattern α)) (tys : List MutTy),
      patternTypesList decls caller (pats.map (MutPattern.map f)) tys =
        patternTypesList decls caller pats tys) := by
  suffices h : ∀ (n : Nat),
      (∀ (pat : MutPattern α) (ty : MutTy), sizeOf pat ≤ n →
        patternTypes decls caller (pat.map f) ty = patternTypes decls caller pat ty) ∧
      (∀ (pats : List (MutPattern α)) (tys : List MutTy), sizeOf pats ≤ n →
        patternTypesList decls caller (pats.map (MutPattern.map f)) tys =
          patternTypesList decls caller pats tys) by
    exact ⟨fun p t => (h (sizeOf p)).1 p t (Nat.le_refl _),
      fun ps ts => (h (sizeOf ps)).2 ps ts (Nat.le_refl _)⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun pat _ h => by cases pat <;> simp at h, fun pats _ h => by cases pats <;> simp at h⟩
  | succ n ih =>
    constructor
    · intro pat ty hsz
      cases pat with
      | wildcard | bind _ | literal _ => simp [MutPattern.map, patternTypes]
      | tuple ps =>
        cases ty with
        | tuple ts =>
          simp only [MutPattern.map, patternTypes, List.length_map]
          split
          · rfl
          · exact ih.2 ps ts (by simp at hsz; omega)
        | _ => simp [MutPattern.map, patternTypes]
      | construct nm ctor ps =>
        simp only [MutPattern.map, patternTypes, List.length_map]
        cases requireType caller (.enum nm) ty with
        | error _ => rfl
        | ok _ =>
          simp only [bind, Except.bind]
          cases decls.findConstructor? nm ctor with
          | none => rfl
          | some defn =>
            simp only []
            split
            · rfl
            · exact ih.2 ps defn.fields (by simp at hsz; omega)
    · intro pats tys hsz
      cases pats with
      | nil => cases tys <;> simp [patternTypesList]
      | cons p ps =>
        cases tys with
        | nil => simp [patternTypesList]
        | cons t ts =>
          simp only [List.map_cons, patternTypesList]
          rw [ih.1 p t (by simp at hsz; omega), ih.2 ps ts (by simp at hsz; omega)]

private theorem checkPattern_map_eq {α β : Type} (f : α → β) (decls : MutDeclarations)
    (caller : String) (pat : MutPattern α) (ty : MutTy) :
    checkPattern decls caller (pat.map f) ty = checkPattern decls caller pat ty := by
  simp [checkPattern, (patternTypes_map_eq f decls caller).1]

private theorem findSignature?_map_tables_irrel {α β : Type} (prog : MutProgram α)
    (f : α → β) (name : String) :
    (prog.map f).findSignature? name = ({ prog with tables := [] }).findSignature? name := by
  have hfn : ∀ (fs : List (MutFunction α)),
      ((fs.map (MutFunction.map f)).find? (·.name == name)).map
        (fun func => ({ params := func.params, result := func.result, isMutable := func.isMutable } : MutSignature)) =
      (fs.find? (·.name == name)).map
        (fun func => ({ params := func.params, result := func.result, isMutable := func.isMutable } : MutSignature)) := by
    intro fs
    induction fs with
    | nil => rfl
    | cons func rest ih =>
      simp only [List.map_cons, List.find?_cons, MutFunction.map]
      cases func.name == name with
      | true => rfl
      | false => exact ih
  simp only [MutProgram.findSignature?, MutProgram.findFunction?, MutProgram.findMap?,
    MutProgram.map]
  cases h : prog.functions.find? (·.name == name) with
  | none =>
    have hnone : (prog.functions.map (MutFunction.map f)).find? (·.name == name) = none := by
      have := hfn prog.functions
      rw [h] at this
      cases h' : (prog.functions.map (MutFunction.map f)).find? (·.name == name) with
      | none => rfl
      | some _ => simp [h'] at this
    simp [hnone]
  | some func =>
    have hsome := hfn prog.functions
    rw [h] at hsome
    cases h' : (prog.functions.map (MutFunction.map f)).find? (·.name == name) with
    | none => simp [h'] at hsome
    | some func' =>
      simp only [h', Option.map_some, Option.some.injEq] at hsome ⊢
      exact hsome

private theorem inferType_map_tables_irrel {α β : Type} (prog : MutProgram α) (f : α → β)
    (caller : String) (allowMut : Bool) :
    (∀ (e : MutExpr α) (locals : List (String × MutTy)),
      inferType (prog.map f) caller allowMut locals (e.map f) =
        inferType { prog with tables := [] } caller allowMut locals e) ∧
    (∀ (es : List (MutExpr α)) (locals : List (String × MutTy)),
      inferTypes (prog.map f) caller allowMut locals (es.map (MutExpr.map f)) =
        inferTypes { prog with tables := [] } caller allowMut locals es) ∧
    (∀ (arms : List (MutPattern α × MutExpr α)) (locals : List (String × MutTy))
        (scrut res : MutTy),
      checkArms (prog.map f) caller allowMut locals scrut res
        (arms.map fun (p, e) => (p.map f, e.map f)) =
        checkArms { prog with tables := [] } caller allowMut locals scrut res arms) := by
  have henums : (prog.map f).enums = prog.enums := rfl
  suffices h : ∀ (n : Nat),
      (∀ (e : MutExpr α) (locals : List (String × MutTy)), sizeOf e ≤ n →
        inferType (prog.map f) caller allowMut locals (e.map f) =
          inferType { prog with tables := [] } caller allowMut locals e) ∧
      (∀ (es : List (MutExpr α)) (locals : List (String × MutTy)), sizeOf es ≤ n →
        inferTypes (prog.map f) caller allowMut locals (es.map (MutExpr.map f)) =
          inferTypes { prog with tables := [] } caller allowMut locals es) ∧
      (∀ (arms : List (MutPattern α × MutExpr α)) (locals : List (String × MutTy))
          (scrut res : MutTy), sizeOf arms ≤ n →
        checkArms (prog.map f) caller allowMut locals scrut res
          (arms.map fun (p, e) => (p.map f, e.map f)) =
          checkArms { prog with tables := [] } caller allowMut locals scrut res arms) by
    exact ⟨fun e l => (h (sizeOf e)).1 e l (Nat.le_refl _),
      fun es l => (h (sizeOf es)).2.1 es l (Nat.le_refl _),
      fun as l s r => (h (sizeOf as)).2.2 as l s r (Nat.le_refl _)⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun e _ h => by cases e <;> simp at h,
      fun es _ h => by cases es <;> simp at h,
      fun as _ _ _ h => by cases as <;> simp at h⟩
  | succ n ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro e locals hsz
      cases e with
      | literal _ | var _ => simp [MutExpr.map, inferType]
      | tuple items =>
        simp only [MutExpr.map, inferType]
        rw [ih.2.1 items locals (by simp at hsz; omega)]
      | construct nm ctor args =>
        simp only [MutExpr.map, inferType, henums, List.length_map]
        rw [ih.2.1 args locals (by simp at hsz; omega)]
      | project v idx =>
        simp only [MutExpr.map, inferType]
        rw [ih.1 v locals (by simp at hsz; omega)]
      | letValue pat v body =>
        simp only [MutExpr.map, inferType, henums, checkPattern_map_eq]
        rw [ih.1 v locals (by simp at hsz; omega)]
        cases inferType { prog with tables := [] } caller allowMut locals v with
        | error _ => rfl
        | ok ty =>
          simp only [bind, Except.bind]
          cases checkPattern prog.enums caller pat ty with
          | error _ => rfl
          | ok bs =>
            simp only []
            exact ih.1 body (bs ++ locals) (by simp at hsz; omega)
      | store v | load v | alloc v | read v | neg v =>
        simp only [MutExpr.map, inferType]
        rw [ih.1 v locals (by simp at hsz; omega)]
      | write p v | binary _ p v | assertEq _ p v | ptrEq p v | mutPtrEq p v =>
        simp only [MutExpr.map, inferType, henums]
        rw [ih.1 p locals (by simp at hsz; omega), ih.1 v locals (by simp at hsz; omega)]
      | hint ty key _ =>
        simp only [MutExpr.map, inferType, henums]
        rw [ih.1 key locals (by simp at hsz; omega)]
      | call nm args =>
        simp only [MutExpr.map, inferType, List.length_map, findSignature?_map_tables_irrel]
        rw [ih.2.1 args locals (by simp at hsz; omega)]
      | matchValue scrut arms =>
        simp only [MutExpr.map, inferType, henums]
        rw [ih.1 scrut locals (by simp at hsz; omega)]
        cases inferType { prog with tables := [] } caller allowMut locals scrut with
        | error _ => rfl
        | ok ty =>
          simp only [bind, Except.bind]
          cases arms with
          | nil => rfl
          | cons arm rest =>
            rcases arm with ⟨p, b⟩
            simp only [List.map_cons, checkPattern_map_eq]
            cases checkPattern prog.enums caller p ty with
            | error _ => rfl
            | ok bs =>
              simp only []
              rw [ih.1 b (bs ++ locals) (by simp at hsz; omega)]
              cases inferType { prog with tables := [] } caller allowMut (bs ++ locals) b with
              | error _ => rfl
              | ok res =>
                simp only []
                have hrest := ih.2.2 rest locals ty res (by simp at hsz; omega)
                simp only [hrest]
    · intro es locals hsz
      cases es with
      | nil => simp [inferTypes]
      | cons e rest =>
        simp only [List.map_cons, inferTypes]
        rw [ih.1 e locals (by simp at hsz; omega), ih.2.1 rest locals (by simp at hsz; omega)]
    · intro arms locals scrut res hsz
      cases arms with
      | nil => simp [checkArms]
      | cons arm rest =>
        rcases arm with ⟨p, b⟩
        simp only [List.map_cons, checkArms, henums, checkPattern_map_eq]
        cases checkPattern prog.enums caller p scrut with
        | error _ => rfl
        | ok bs =>
          simp only [bind, Except.bind]
          rw [ih.1 b (bs ++ locals) (by simp at hsz; omega),
            ih.2.2 rest locals scrut res (by simp at hsz; omega)]

private theorem checkFunction_toField_tables_irrel {F : Type} [NatCast F]
    (prog : MutProgram Nat) (func : MutFunction Nat) :
    Aiur.Mutable.checkFunction (prog.toField F) (func.map Nat.cast) =
      Aiur.Mutable.checkFunction { prog with tables := [] } func := by
  unfold Aiur.Mutable.checkFunction
  have henums : (prog.toField F).enums = prog.enums := rfl
  have hinf : inferType (prog.toField F) func.name func.isMutable func.params
      (func.body.map (Nat.cast : Nat → F)) =
      inferType { prog with tables := [] } func.name func.isMutable func.params func.body :=
    (inferType_map_tables_irrel prog (Nat.cast : Nat → F) func.name func.isMutable).1
      func.body func.params
  simp only [MutFunction.map, henums, hinf]

/-- Concrete Goldilocks non-vacuity witness instantiating `compileFirToMutable_entry_backward`
on `nvConstFir` (`f0() = 42`): proves all premises hold simultaneously over `PrimSpec.GF`
(compilation, symbolic typechecking, and big-step `EvalFn` derivation) and derives exact
`IxCC.Fir.evalCall`, `IxCC.Own.Plain.evalCall`, `Den`, and `ScalarOutputMatch` with `r = 42`. -/
theorem compileFirToMutable_entry_backward_nonvacuity :
    ∃ (P : IxCC.Own.Plain.Program) (prog : MutProgram Nat)
      (heap : MutHeap PrimSpec.GF) (ram : MutRam PrimSpec.GF)
      (k : Nat) (w : IxCC.Fir.Val) (rv : IxCC.Own.RVal) (H' : IxCC.Own.Heap false),
      compileFirToMutable nvConstFir = .ok (P, prog) ∧
      typecheck (prog.toField PrimSpec.GF) = .ok () ∧
      EvalFn (prog.toField PrimSpec.GF) (entryName 0)
        [] ([], []) (.field (42 : PrimSpec.GF)) (heap, ram) ∧
      heap = [] ∧
      IxCC.Fir.evalCall nvConstFir k 0 (IxCC.Fir.litArgs []) = .ok w ∧
      IxCC.Own.Plain.evalCall P k 0 (IxCC.Own.Plain.litArgs []) {} = .ok (rv, H') ∧
      IxCC.Own.Proof.Den H' rv w ∧
      ScalarOutputMatch nvConstFir.ctors w (42 : PrimSpec.GF) := by
  let P : IxCC.Own.Plain.Program :=
    { source := nvConstFir
      bodies := IxCC.Src.NatMap.ofList [(0, .ret (.lit (.nat 42)))]
      borrows := IxCC.Src.NatMap.ofList [(0, [])]
      uniqs := IxCC.Src.NatMap.ofList [(0, ([], true))] }
  have hofList0 : ∀ {α : Type} (v : α),
      IxCC.Src.NatMap.ofList [(0, v)] = .node (some v) .leaf .leaf := fun _ => rfl
  have hborrows : IxCC.Own.Plain.Live.inferBorrowsDeep nvConstFir = P.borrows := by
    decide
  have hannot : nvConstFir.funs.map (fun fd => IxCC.Own.Plain.Live.annotate .leaf fd.body) =
      IxCC.Src.NatMap.ofList [(0, (.ret (.lit (.nat 42)), .leaf))] := by
    rfl
  have huniqs :
      let res := IxCC.Own.Plain.Live.inferDeepUniqs nvConstFir P.borrows
        (IxCC.Src.NatMap.ofList [(0, (.ret (.lit (.nat 42)), .leaf))])
      res.1 = P.uniqs ∧ res.2.1 = P.uniqs ∧
      res.2.2.1 = IxCC.Src.NatMap.ofList [(0, .leaf)] ∧
      res.2.2.2 = IxCC.Src.NatMap.ofList [(0, .leaf)] := by
    with_unfolding_all exact ⟨rfl, rfl, rfl, rfl⟩
  have hlive :
      let r := IxCC.Own.Plain.Live.liveMapDeep nvConstFir
      r.1 = P.bodies ∧ r.2.1 = P.borrows ∧ r.2.2.1 = P.uniqs := by
    dsimp only [IxCC.Own.Plain.Live.liveMapDeep]
    rw [hborrows, hannot, huniqs.1, huniqs.2.1, huniqs.2.2.1, huniqs.2.2.2]
    refine ⟨?_, rfl, rfl⟩
    simp only [nvConstFir, P, hofList0, IxCC.Own.Plain.Live.mapWithKeyAux,
      IxCC.Own.Plain.Live.liveBodyDeep, IxCC.Own.Plain.Live.placeFbipDeep,
      IxCC.Src.NatMap.get?, IxCC.Src.NatMap.getD, Option.getD_some,
      IxCC.Own.Plain.Ctx.entryOwned, IxCC.Own.Plain.Live.VSet.ofVars,
      IxCC.Own.Plain.Live.VSet.toSortedVars, IxCC.Own.Plain.Live.placeFbipCore,
      IxCC.Own.Plain.Live.sinkResets, IxCC.Own.Plain.Live.decs,
      List.map_nil, Option.map_some, beq_self_eq_true, ↓reduceIte]
    rfl
  have hchk : IxCC.Own.Plain.checkOwnedAuto nvConstFir P.bodies P.borrows P.uniqs = true := by
    decide
  let mainFn : MutFunction Nat :=
    { name := "main0"
      params := []
      result := .field
      isMutable := true
      noMemoize := false
      body :=
        letE flParamName (.alloc optNoneE) <|
        .matchValue
          (.call "f0" [varE flParamName])
          [ (pValN (.bind "_r"), varE "_r"),
            (pValC0 (.bind "_r"), varE "_r"),
            (.wildcard, trapFieldE "entry: non-scalar result") ] }
  let f0Fn : MutFunction Nat :=
    { name := "f0"
      params := [(flParamName, mutOptCellTy)]
      result := valTy
      isMutable := true
      noMemoize := false
      body := valNE (litE 42) }
  let prog : MutProgram Nat :=
    { functions := [mainFn, f0Fn] ++ runtimeFunctions [] ++ defaultPrimFns
      enums := repEnums []
      tables := defaultPrimTables
      maps := defaultPrimMaps }
  have hlow : lowerOwnPlain P = .ok prog := by
    have h0lt : 0 < natLimit := by unfold natLimit; omega
    have h42lt : 42 < natLimit := by unfold natLimit; omega
    have hfunList : nvConstFir.funList =
        [(0, { key := .const 0 [], params := [], vars := 0, joins := 0,
               body := .ret (.lit (.nat 42)) })] := rfl
    unfold lowerOwnPlain
    dsimp only [P]
    rw [hfunList]
    simp only [allDistinct, nvConstFir, List.map_nil, List.length_nil, h0lt, h42lt, Nat.zero_lt_one,
      ↓reduceIte, IxCC.Fir.Program.fun?, hofList0, IxCC.Src.NatMap.get?, beq_self_eq_true,
      List.mapM_cons, List.mapM_nil, funE, freshLocals, codeE, argE, liftExcept, entryE,
      List.range_succ, List.range_zero, List.nil_append, List.length_cons, List.zip_cons_cons,
      List.zip_nil_right, List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append,
      entryName_zero, funName_zero, bind, Except.bind, StateT.bind, StateT.run,
      pure, Except.pure, StateT.pure, mainFn, f0Fn, prog]
  have hcomp : compileFirToMutable nvConstFir = .ok (P, prog) := by
    unfold compileFirToMutable
    dsimp only
    rw [hlive.1, hlive.2.1, hlive.2.2, hchk]
    simp only [↓reduceIte, bind, Except.bind, pure, Except.pure]
    rw [hlow]
  have htc : typecheck (prog.toField PrimSpec.GF) = .ok () := by
    have htbls : checkTables (prog.toField PrimSpec.GF) = .ok () := by
      rw [checkTables_eq_of_primTables (prog := prog.toField PrimSpec.GF) rfl rfl]
      exact PrimSpec.primTables_check_toField PrimSpec.goldilocks_smallCast
    have hdecls : (checkMutDeclarations (prog.toField PrimSpec.GF).enums).mapError
        MutCheckError.invalidDeclarations = .ok () := by
      simp [prog, MutProgram.toField, MutProgram.map, repEnums_valid, Except.mapError]
    have hdup : findDuplicate ((prog.toField PrimSpec.GF).functions.map (·.name) ++
        (prog.toField PrimSpec.GF).maps.map (·.name)) [] = none := by
      simp only [prog, MutProgram.toField, MutProgram.map, List.map_map, Function.comp_def,
        MutFunction.map]
      decide
    have hfuns : (for func in (prog.toField PrimSpec.GF).functions do
        Aiur.Mutable.checkFunction (prog.toField PrimSpec.GF) func) = .ok () := by
      let P0 : MutProgram Nat := { prog with tables := [] }
      have hforMap : ∀ (fs : List (MutFunction Nat)),
          (for func in fs.map (MutFunction.map (Nat.cast : Nat → PrimSpec.GF)) do
            Aiur.Mutable.checkFunction (prog.toField PrimSpec.GF) func) =
          (for func in fs do Aiur.Mutable.checkFunction P0 func) := by
        intro fs
        induction fs with
        | nil => rfl
        | cons func rest ih =>
          simp only [List.map_cons, List.forIn_cons, checkFunction_toField_tables_irrel]
          cases Aiur.Mutable.checkFunction P0 func with
          | error _ => rfl
          | ok _ => exact ih
      have hforOk : ∀ (fs : List (MutFunction Nat)),
          (∀ func ∈ fs, Aiur.Mutable.checkFunction P0 func = .ok ()) →
          (for func in fs do Aiur.Mutable.checkFunction P0 func) = .ok () := by
        intro fs hfs
        induction fs with
        | nil => rfl
        | cons func rest ih =>
          simp only [List.forIn_cons, hfs func List.mem_cons_self]
          exact ih fun f' hf' => hfs f' (List.mem_cons_of_mem func hf')
      have hsF0 : P0.findSignature? "f0" = some ⟨[(flParamName, mutOptCellTy)], valTy, true⟩ := rfl
      have hsFP : P0.findSignature? "rt_free_push" = some ⟨[(flParamName, mutOptCellTy), ("p", mutCellTy)], .tuple [], true⟩ := rfl
      have hsAC : P0.findSignature? "rt_alloc_cell" = some ⟨[(flParamName, mutOptCellTy), ("body", objBodyTy)], valTy, true⟩ := rfl
      have hsPAdd : P0.findSignature? "p_add" = some ⟨[("a", .field), ("b", .field)], .field, false⟩ := rfl
      have hsR31 : P0.findSignature? "p_range31" = some ⟨[("x", .field)], .tuple [], false⟩ := rfl
      have hsU8 : P0.findSignature? "u8_range" = some ⟨[("x", .field)], .tuple [], false⟩ := rfl
      have hsU7 : P0.findSignature? "u7_range" = some ⟨[("x", .field)], .tuple [], false⟩ := rfl
      have hen : P0.enums = repEnums [] := rfl
      have hpfHint : ∀ decls s, requirePointerFree decls s .field = .ok () := fun _ _ => by
        simp [requirePointerFree, MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
          MutTy.layoutWith, MutLayout.pointerFree, MutTy.checkNames, bind, Except.bind, pure, Except.pure]
      have hpfHint2 : ∀ decls s, requirePointerFree decls s (.tuple [.field, .field]) = .ok () := fun _ _ => by
        simp [requirePointerFree, MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
          MutTy.layoutWith, MutLayout.pointerFree, MutTy.checkNames, bind, Except.bind, pure, Except.pure]
      have hchkHint2 : ∀ decls s, checkHintType decls s (.tuple [.field, .field]) = .ok (.tuple [.field, .field]) := fun _ _ => by
        simp [checkHintType, MutTy.checkNames, hpfHint2, bind, Except.bind, pure, Except.pure, Except.mapError]
      have hchkHint4 : ∀ decls s, checkHintType decls s (.tuple [.field, .field, .field, .field]) =
          .ok (.tuple [.field, .field, .field, .field]) := fun _ _ => by
        have hpf4 : ∀ decls t, requirePointerFree decls t (.tuple [.field, .field, .field, .field]) = .ok () := fun _ _ => by
          simp [requirePointerFree, MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
            MutTy.layoutWith, MutLayout.pointerFree, MutTy.checkNames, bind, Except.bind, pure, Except.pure]
        simp [checkHintType, MutTy.checkNames, hpf4, bind, Except.bind, pure, Except.pure, Except.mapError]
      change (for func in prog.functions.map (MutFunction.map (Nat.cast : Nat → PrimSpec.GF)) do
          Aiur.Mutable.checkFunction (prog.toField PrimSpec.GF) func) = .ok ()
      rw [hforMap]
      apply hforOk
      intro func hfunc
      simp only [prog, runtimeFunctions, defaultPrimFns, PrimSpec.primFunctions,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hfunc
      rcases hfunc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Aiur.Mutable.checkFunction, mainFn, f0Fn,
          fn_free_push, fn_alloc_cell, fn_rc_inc, fn_rc_dec, fn_drop_slot, fn_ensure_unique,
          PrimSpec.range31, PrimSpec.pAdd, PrimSpec.pSub, PrimSpec.pMul, PrimSpec.pPred,
          PrimSpec.pBeq, PrimSpec.pBle, PrimSpec.pBlt, PrimSpec.pDiv, PrimSpec.pMod,
          letE, seqE, varE, litE, unitE, valNE, valEE, valPE, optNoneE, optSomeE,
          cellLiveE, cellFreeE, pValN, pValP, pValC0, pOptNone, pOptSome,
          pCellLive, pCellFree, pBodyShell, trapFieldE, trapValE, trapAssert,
          subE, incBodyFieldsExpr, incBodyArmsAux, decBodyFieldsExpr, decBodyArmsAux,
          hsF0, hsFP, hsAC, hsPAdd, hsR31, hsU8, hsU7, hen,
          hpfHint, hpfHint2, hchkHint2, hchkHint4,
          repEnums, optCellDecl, valDecl, objBodyDecl, cellDecl,
          unitTy, optCellTy, mutOptCellTy, valTy, objBodyTy, cellTy, mutCellTy,
          optCellEnumName, valEnumName, objBodyEnumName, cellEnumName,
          flParamName, rtFreePushName, rtAllocCellName, rtRcIncName, rtRcDecName,
          rtDropSlotName, rtEnsureUniqueName,
          inferType, inferTypes, checkArms, checkPattern, patternTypes, patternTypesList,
          requireType, MutTy.checkNames, MutDeclarations.findConstructor?, MutDeclarations.findEnum?,
          findDuplicate, bind, Except.bind, pure, Except.pure, Except.mapError]
    unfold typecheck
    simp only [hdecls, hdup, htbls, bind, Except.bind, pure, Except.pure]
    simpa [bind, Except.bind, pure, Except.pure] using hfuns
  have hfindMain : (prog.toField PrimSpec.GF).findFunction? "main0" =
      some (mainFn.map Nat.cast) := rfl
  have hfindF0 : (prog.toField PrimSpec.GF).findFunction? "f0" =
      some (f0Fn.map Nat.cast) := rfl
  have hevF0 : EvalFn (prog.toField PrimSpec.GF) "f0"
      [flPtr] ([], [encOptCell none])
      (.construct valEnumName "N" [.field (42 : PrimSpec.GF)])
      ([], [encOptCell none]) := by
    refine EvalFn.intro (locals := [(flParamName, flPtr)])
      (expr := (f0Fn.map (Nat.cast : Nat → PrimSpec.GF)).body) ?_ ?_
    · simp [prepareCall, hfindF0, f0Fn, MutFunction.map, flPtr, mutOptCellTy, MutValue.type]
    · simp only [f0Fn, MutFunction.map, valNE, litE, MutExpr.map, List.map_cons, List.map_nil]
      exact EvalExpr.construct (EvalArgs.cons EvalExpr.literal .nil)
  have heval : EvalFn (prog.toField PrimSpec.GF) (entryName 0)
      [] ([], []) (.field (42 : PrimSpec.GF))
      ([], [encOptCell none]) := by
    rw [entryName_zero]
    refine EvalFn.intro (locals := [])
      (expr := (mainFn.map (Nat.cast : Nat → PrimSpec.GF)).body) ?_ ?_
    · simp [prepareCall, hfindMain, mainFn, MutFunction.map]
    · simp only [mainFn, MutFunction.map, letE, optNoneE, varE, pValN, pValC0,
        MutExpr.map, MutPattern.map, List.map_cons, List.map_nil]
      refine EvalExpr.letValue (middle := ([], [encOptCell none])) (input := flPtr)
        (bindings := [(flParamName, flPtr)]) ?_ ?_ ?_
      · simpa [flPtr, encOptCell, optCellTy, MutValue.type] using
          EvalExpr.alloc (program := prog.toField PrimSpec.GF) (locals := [])
            (midHeap := []) (midRam := [])
            (EvalExpr.construct (F := PrimSpec.GF) (name := optCellEnumName) (ctor := "None")
              EvalArgs.nil)
      · simp [MutPattern.bindings]
      · simp only [List.cons_append, List.nil_append]
        refine EvalExpr.matchValue (middle := ([], [encOptCell none]))
          (input := .construct valEnumName "N" [.field (42 : PrimSpec.GF)])
          (bindings := [("_r", .field (42 : PrimSpec.GF))]) (body := .var "_r") ?_ ?_ ?_
        · refine EvalExpr.call ?_ hevF0
          exact EvalArgs.cons (EvalExpr.var rfl) .nil
        · simp [selectArm, MutPattern.bindings, MutPattern.bindingsList]
        · exact EvalExpr.var rfl
  obtain ⟨hheap, k, w, rv, H', hfir, hown, hden, hmatch⟩ :=
    compileFirToMutable_entry_backward PrimSpec.goldilocks_smallCast hcomp htc
      (i := 0) (exp := 0) rfl (by decide) (ns := []) (fun _ h => by cases h) heval
  exact ⟨P, prog, [], [encOptCell none], k, w, rv, H', hcomp, htc, heval, hheap,
    hfir, hown, hden, hmatch⟩

end NonVacuity

end IxCCAiur.Mutable
