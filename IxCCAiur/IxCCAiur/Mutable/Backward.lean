import IxCCAiur.Mutable.RuntimeSpecs
import IxCC.Own.Plain.Proof.Auto
import IxCC.Own.Plain.Proof.Mono
import IxCC.Own.Plain.Proof.Owned.Array
import IxCC.Own.Plain.Proof.Arrays
import IxCC.Own.Plain.Proof.Bounds
import IxCC.Own.Plain.Proof.ShapeOps
import IxCC.Fir.Proof.Mono
import Aiur.Mutable.Circuit.Soundness
import Aiur.Mutable.Circuit.Optimize

set_option autoImplicit false
set_option backward.do.legacy false

/-! # Certified Backward Soundness of Size-Class Perceus/FBIP `IxCC.Fir → Aiur.Mutable` (`IxCCAiur.Mutable.Backward`)

Proves end-to-end backward soundness of the size-class Perceus/FBIP compiler pipeline
`compileFirToMutable : IxCC.Fir.Program → Except String (IxCC.Own.Plain.Program × MutProgram Nat)`:

1. **Function & Code Simulation (`lowerOwnPlain_call_backward`):**
   Threads `IxCC.Own.Plain.OwnedState`, `IxCC.Own.Rc.HeapOk`, 3-bucket size-class
   `HeapModel.SimHeap` (`FreeLists`), `RuntimeSpecs.RamRel` with monotone `(cellAddr, cellClass)`
   extension (`CellAddrExtends`), canonical constructor metadata (`PhysState.canonicalCtors`),
   variable/slot/join-point environment relations (covering `.dead`, `.inlined`, and `.lifted`
   join points), and address stability (`AddrSubmap`) through `RuntimeSpecs.evalFn_strong_ind`.
   Covers 64-bit `Nat` values (`Val::N(lo, hi)`), all 16 `Nat` primitives (including inlined
   `natBeq`), all Stage-W1 fixed-width word primitives (including fast `p_land32`/`p_lor32`/
   `p_xor32` and inline `UInt32` masking), all 12 dynamic `MutSlice<Val>` `Array` operations,
   3-bucket size-class `ctor`/`proj`/`case` with `ObjBody<sc>::Shell` traps, same-class and
   cross-class Perceus `reset`/`reuse`, `dropSlot`, `ensureUnique`, and dead/inlined/lifted
   join points, proving that every successful Mutable Aiur evaluation of a lowered function
   corresponds to a successful `.ok` evaluation in BOTH `IxCC.Own.Plain.evalCall` and
   `IxCC.Fir.evalCall` (with zero `.stuck` disjunct).
2. **Entry-Point Backward Soundness (`compileFirToMutable_entry_backward`):**
   Lifts function-level soundness through `entryE` (`main<i>` allocating `freeListsInitE`,
   converting inputs via `p_u64_of_field`, and packing outputs via `p_field_of_u64` / `Val::C0`),
   composing with `dcePurePrimFir_evalCall_eq` so the conclusion targets the original
   `IxCC.Fir.Program` with `heap = []` and exact `ScalarOutputMatch`.
3. **End-to-End Goldilocks STARK Soundness (`compileFirToMutable_stark_sound_goldilocks`,
   `compileFirToMutable_stark_sound_goldilocks_general`,
   `compileFirToMutable_opt_stark_sound_goldilocks`,
   `compileFirToMutable_opt_stark_sound_goldilocks_general`):**
   Composes `Aiur.Mutable.Circuit.mutable_circuit_sound_goldilocks`, `mutable_circuit_sound`,
   `optimized_mutable_circuit_sound_goldilocks`, and `optimized_mutable_circuit_sound` with
   `compileFirToMutable_entry_backward`, deriving `IxCC.Fir.evalCall` and
   `IxCC.Own.Plain.evalCall` directly from an accepted trace (original or certified-optimized)
   over Goldilocks.
4. **Non-Vacuity Witness (`compileFirToMutable_entry_backward_nonvacuity`):**
   Concretely instantiates all premises on `nvConstFir` over Goldilocks using
   `Lower.typecheck_toField_of_withoutTables` and `PrimSpec.primTables_check_toField`.
-/

namespace IxCCAiur.Mutable

open Aiur.Mutable
open IxCCAiur.Mutable.HeapModel hiding SizeClass sizeClassOfCtor
open IxCC.Own (RVal)
open IxCC.Own.Rc (Balance ExternalRoot HeapOk BodyOk refsIn refsIn_append refsIn_eq_zero refsIn_pos
  refsIn_fields_le dynCount edgeCount holdRoots reuseCell_balance reuse_exclusive
  canDup_field dropAll releaseOne setCell CanDup)
open IxCC.Own.Plain

/-! ## 1. Structural Lowering, Naming, Monotonicity, and Pattern Lemmas -/

private theorem compileFirToMutable_parts {fir : IxCC.Fir.Program}
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (h : compileFirToMutable fir = .ok (P, prog)) :
    P.source = starkFirOpt fir ∧
    IxCC.Own.Plain.checkOwnedAuto (starkFirOpt fir) P.bodies P.borrows P.uniqs = true ∧
    lowerOwnPlain P = .ok prog :=
  compileFirToMutable_checked h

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

private theorem allocArityLocals_spec :
    ∀ (arities : List Nat) (st st' : LowerState) (res : List (Nat × List String)),
      allocArityLocals arities st = .ok (res, st') →
      st'.lifted = st.lifted ∧
      st.nextLocal ≤ st'.nextLocal ∧
      st'.nextJp = st.nextJp ∧
      ∀ a fNames, (a, fNames) ∈ res →
        fNames.length = a ∧ fNames.Nodup ∧
        ∀ fnm ∈ fNames, ∃ n, st.nextLocal ≤ n ∧ n < st'.nextLocal ∧ fnm = localName n
  | [], st, st', res, h => by
    simp only [allocArityLocals, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, Nat.le_refl _, rfl, fun _ _ hm => by cases hm⟩
  | a :: rest, st, st', res, h => by
    simp only [allocArityLocals, bind, StateT.bind, pure, StateT.pure] at h
    obtain ⟨⟨fNames, st1⟩, hf, hrest⟩ := Aiur.except_bind_ok.mp h
    obtain ⟨⟨tail, st2⟩, ht, hdone⟩ := Aiur.except_bind_ok.mp hrest
    dsimp only at hdone
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
    obtain ⟨hfEq, hst1⟩ := freshLocals_spec a st st1 fNames hf
    obtain ⟨hl2, hn2, hj2, hmem2⟩ := allocArityLocals_spec rest st1 st2 tail ht
    refine ⟨by rw [hl2, hst1], by rw [hst1] at hn2; dsimp only at hn2; omega,
      by rw [hj2, hst1], ?_⟩
    intro a' fNames' hm
    rcases List.mem_cons.mp hm with hEq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      refine ⟨by simp [hfEq], by rw [hfEq]; exact range_localName_nodup st.nextLocal a', ?_⟩
      intro fnm hfnm
      rw [hfEq, List.mem_map] at hfnm
      obtain ⟨k, hk, rfl⟩ := hfnm
      rw [List.mem_range] at hk
      rw [hst1] at hn2; dsimp only at hn2
      exact ⟨st.nextLocal + k, Nat.le_add_right _ _, by omega, rfl⟩
    · obtain ⟨hlen, hnd, hfn⟩ := hmem2 a' fNames' htl
      refine ⟨hlen, hnd, fun fnm hfnm => ?_⟩
      obtain ⟨n, hge, hlt, rfl⟩ := hfn fnm hfnm
      rw [hst1] at hge; dsimp only at hge
      exact ⟨n, by omega, hlt, rfl⟩

mutual

private theorem codeE_state_mono (cx : Cx) (fid : IxCC.Fir.FunId) :
    ∀ (c : Code) (vm : VarMap) (jenv : List JEntryL)
      (activeSlots : List (Nat × SizeClass)) (loaded : LoadedMap)
      (st st' : LowerState) (e : MutExpr Nat),
      codeE cx fid vm jenv activeSlots loaded c st = .ok (e, st') →
      st.lifted <+: st'.lifted ∧ st.nextLocal ≤ st'.nextLocal ∧ st.nextJp ≤ st'.nextJp
  | .act (.inc x n) k, vm, jenv, activeSlots, loaded, st, st', e, h => by
    unfold codeE at h
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some nx =>
      simp only [hlu] at h
      split at h
      · simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
        cases hk : codeE cx fid vm jenv activeSlots loaded k st with
        | error err => simp [hk] at h
        | ok res =>
          simp only [hk, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact codeE_state_mono cx fid k vm jenv activeSlots loaded st res.2 res.1 hk
      · simp [liftExcept, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, Except.bind] at h
  | .act (.dec x) k, vm, jenv, activeSlots, loaded, st, st', e, h => by
    unfold codeE at h
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some nx =>
      simp only [hlu, bind, StateT.bind, Except.bind] at h
      cases hk : codeE cx fid vm jenv activeSlots [] k st with
      | error err => simp [hk] at h
      | ok res =>
        simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact codeE_state_mono cx fid k vm jenv activeSlots [] st res.2 res.1 hk
  | .bind x r k, vm, jenv, activeSlots, loaded, st, st', e, h => by
    cases r with
    | proj z key i =>
      unfold codeE at h
      dsimp only at h
      cases hhit : lookupLoadedField loaded z key i with
      | some fnm =>
        simp only [hhit, freshLocal, bind, StateT.bind, Except.bind] at h
        cases hk : codeE cx fid ((x, localName st.nextLocal) :: vm) jenv activeSlots
            (loaded.filter (·.1 != x)) k { st with nextLocal := st.nextLocal + 1 } with
        | error err => simp [hk] at h
        | ok res =>
          simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hl, hn, hj⟩ := codeE_state_mono cx fid k _ jenv activeSlots _
            { st with nextLocal := st.nextLocal + 1 } res.2 res.1 hk
          dsimp only at hn hj
          exact ⟨hl, by omega, hj⟩
      | none =>
        simp only [hhit] at h
        cases hlu : vm.lookup z with
        | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
        | some nz =>
          simp only [hlu] at h
          cases hce : cx.ctorEntry? key with
          | none =>
            simp only [hce, freshLocal, bind, StateT.bind, Except.bind] at h
            cases hk : codeE cx fid ((x, localName st.nextLocal) :: vm) jenv activeSlots
                (loaded.filter (·.1 != x)) k { st with nextLocal := st.nextLocal + 1 } with
            | error err => simp [hk] at h
            | ok res =>
              simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨hl, hn, hj⟩ := codeE_state_mono cx fid k _ jenv activeSlots _
                { st with nextLocal := st.nextLocal + 1 } res.2 res.1 hk
              dsimp only at hn hj
              exact ⟨hl, by omega, hj⟩
          | some pair =>
            rcases pair with ⟨idx, entry⟩
            simp only [hce] at h
            by_cases hhoist : (x != z && cx.F.known.natSucc != some key &&
                entry.arity > 0 && i < entry.arity && codeProjectsKeyBeforeMut z key k) = true
            · simp only [hhoist, ↓reduceIte, bind, StateT.bind, Except.bind] at h
              cases hf : freshLocals entry.arity st with
              | error err => simp [hf] at h
              | ok fres =>
                rcases fres with ⟨fNames, st1⟩
                simp only [hf, freshLocal] at h
                obtain ⟨_, hst1⟩ := freshLocals_spec entry.arity st st1 fNames hf
                cases hk : codeE cx fid ((x, localName st1.nextLocal) :: vm) jenv activeSlots
                    ((z, key, fNames) :: loaded.filter (·.1 != x)) k
                    { st1 with nextLocal := st1.nextLocal + 1 } with
                | error err => simp [hk] at h
                | ok res =>
                  simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  obtain ⟨hl, hn, hj⟩ := codeE_state_mono cx fid k _ jenv activeSlots _
                    { st1 with nextLocal := st1.nextLocal + 1 } res.2 res.1 hk
                  rw [hst1] at hl hn hj
                  dsimp only at hl hn hj
                  exact ⟨hl, by omega, hj⟩
            · simp only [hhoist, Bool.false_eq_true, ↓reduceIte, freshLocal, bind, StateT.bind,
                Except.bind] at h
              cases hk : codeE cx fid ((x, localName st.nextLocal) :: vm) jenv activeSlots
                  (loaded.filter (·.1 != x)) k { st with nextLocal := st.nextLocal + 1 } with
              | error err => simp [hk] at h
              | ok res =>
                simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨hl, hn, hj⟩ := codeE_state_mono cx fid k _ jenv activeSlots _
                  { st with nextLocal := st.nextLocal + 1 } res.2 res.1 hk
                dsimp only at hn hj
                exact ⟨hl, by omega, hj⟩
    | arg a | ctor c as | prim op as | call g as =>
      have hliftSt : ∀ {α : Type} {ex : Except String α} {s1 s2 : LowerState} {v : α},
          liftExcept ex s1 = .ok (v, s2) → s2 = s1 := by
        intro α ex s1 s2 v hl
        cases ex with
        | error e => simp [liftExcept] at hl
        | ok a => simp only [liftExcept, Except.ok.injEq, Prod.mk.injEq] at hl; exact hl.2.symm
      unfold codeE at h
      simp only [bind, StateT.bind, pure, StateT.pure] at h
      obtain ⟨⟨re, stR⟩, hrL, hrest1⟩ := Aiur.except_bind_ok.mp h
      obtain hstR := hliftSt hrL
      subst stR
      obtain ⟨⟨nx, stA⟩, hfresh, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
      obtain ⟨⟨ke, st''⟩, hk, hdone⟩ := Aiur.except_bind_ok.mp hrest2
      dsimp only at hdone
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
      simp only [freshLocal, Except.ok.injEq, Prod.mk.injEq] at hfresh
      obtain ⟨rfl, rfl⟩ := hfresh
      obtain ⟨hl, hn, hj⟩ := codeE_state_mono cx fid k _ jenv activeSlots _
        { st with nextLocal := st.nextLocal + 1 } st'' ke hk
      dsimp only at hn hj
      exact ⟨hl, by omega, hj⟩
  | .reset s x ctor fields uniq k, vm, jenv, activeSlots, loaded, st, st', e, h => by
    unfold codeE at h
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some nx =>
      simp only [hlu, bind, StateT.bind, Except.bind] at h
      cases hr : resetE cx nx ctor fields uniq with
      | error err => simp [hr, liftExcept] at h
      | ok re =>
        simp only [hr, liftExcept] at h
        cases hk : codeE cx fid vm jenv ((s, sizeClassOfArity ctor.arity) :: activeSlots) [] k st with
        | error err => simp [hk] at h
        | ok res =>
          simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact codeE_state_mono cx fid k vm jenv
            ((s, sizeClassOfArity ctor.arity) :: activeSlots) [] st res.2 res.1 hk
  | .reuse x s ctor args uniq k, vm, jenv, activeSlots, loaded, st, st', e, h => by
    unfold codeE at h
    cases hact : activeSlots.lookup s with
    | none =>
      simp [hact, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some scReset =>
      simp only [hact, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
      cases hr : reuseE cx vm s scReset ctor args uniq with
      | error err => simp [hr, liftExcept] at h
      | ok re =>
        simp only [hr, liftExcept, freshLocal] at h
        cases hk : codeE cx fid ((x, localName st.nextLocal) :: vm) jenv
            (activeSlots.filter (·.1 != s)) [] k { st with nextLocal := st.nextLocal + 1 } with
        | error err => simp [hk] at h
        | ok res =>
          simp only [hk, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hl, hn, hj⟩ := codeE_state_mono cx fid k _ jenv
            (activeSlots.filter (·.1 != s)) [] { st with nextLocal := st.nextLocal + 1 } res.2 res.1 hk
          dsimp only at hn hj
          exact ⟨hl, by omega, hj⟩
  | .dropSlot s k, vm, jenv, activeSlots, loaded, st, st', e, h => by
    unfold codeE at h
    cases hact : (activeSlots.lookup s).isSome with
    | false =>
      simp only [hact, Bool.false_eq_true, ↓reduceIte, liftExcept, throw, throwThe,
        MonadExceptOf.throw, bind, StateT.bind, Except.bind] at h
      cases h
    | true =>
      simp only [hact, ↓reduceIte, bind, StateT.bind, Except.bind, pure, StateT.pure,
        Except.pure] at h
      cases hk : codeE cx fid vm jenv (activeSlots.filter (·.1 != s)) [] k st with
      | error err => simp [hk] at h
      | ok res =>
        simp only [hk, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact codeE_state_mono cx fid k vm jenv (activeSlots.filter (·.1 != s)) [] st res.2 res.1 hk
  | .ensureUnique dst src k, vm, jenv, activeSlots, loaded, st, st', e, h => by
    unfold codeE at h
    cases hlu : vm.lookup src with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some nsrc =>
      simp only [hlu, freshLocal, bind, StateT.bind, Except.bind] at h
      cases hk : codeE cx fid ((dst, localName st.nextLocal) :: vm) jenv activeSlots [] k
          { st with nextLocal := st.nextLocal + 1 } with
      | error err => simp [hk] at h
      | ok res =>
        simp only [hk, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hl, hn, hj⟩ := codeE_state_mono cx fid k _ jenv activeSlots []
          { st with nextLocal := st.nextLocal + 1 } res.2 res.1 hk
        dsimp only at hn hj
        exact ⟨hl, by omega, hj⟩
  | .jp j ps _captured isRec body k, vm, jenv, activeSlots, loaded, st, st', e, h => by
    unfold codeE at h
    dsimp only at h
    set uses := if isRec then 999 else countJmp j k
    by_cases hdead : (!isRec && uses == 0) = true
    · simp only [hdead, ↓reduceIte] at h
      exact codeE_state_mono cx fid k vm (.dead j :: jenv) activeSlots loaded st st' e h
    · simp only [hdead, Bool.false_eq_true, ↓reduceIte] at h
      set capNames := neededCapNames vm jenv ps j isRec body
      by_cases hinl : (!isRec && (uses == 1 || (uses ≤ 2 && !codeHasJp body) ||
          (uses ≤ 4 && isTinyLeafCode 6 body))) = true
      · simp only [hinl, ↓reduceIte, bind, StateT.bind, Except.bind] at h
        cases hp : freshLocals ps.length st with
        | error err => simp [hp] at h
        | ok pres =>
          rcases pres with ⟨paramNames, st1⟩
          simp only [hp] at h
          obtain ⟨_, hst1⟩ := freshLocals_spec ps.length st st1 paramNames hp
          cases hb : codeE cx fid (bindVm (filterVm vm capNames) ps paramNames)
              (filterJenv jenv capNames) [] [] body st1 with
          | error err => simp [hb] at h
          | ok bres =>
            rcases bres with ⟨bodyExpr, st2⟩
            simp only [hb] at h
            obtain ⟨hlb, hnb, hjb⟩ := codeE_state_mono cx fid body _ _ [] [] st1 st2 bodyExpr hb
            set sizeLimit := if uses ≤ 2 && !codeHasJp body then 80 else 64
            by_cases hsmallBody : (uses == 1 || mutExprSize bodyExpr ≤ sizeLimit) = true
            · simp only [hsmallBody, ↓reduceIte] at h
              obtain ⟨hlk, hnk, hjk⟩ := codeE_state_mono cx fid k vm _ activeSlots loaded st2 st' e h
              rw [hst1] at hlb hnb hjb
              simp only at hnb hjb
              exact ⟨hlb.trans hlk, by omega, by omega⟩
            · simp only [hsmallBody, Bool.false_eq_true, ↓reduceIte, freshJp, emitLifted,
                bind, StateT.bind, Except.bind] at h
              let st3 : LowerState := { st2 with
                nextJp := st2.nextJp + 1
                lifted := st2.lifted ++ [{
                  name := jpFunName fid st2.nextJp
                  params := (flParamName, mutFreeListsTy) ::
                    (capNames ++ paramNames).map (·, valTy)
                  result := valTy
                  body := bodyExpr
                  isMutable := true }] }
              obtain ⟨hlk, hnk, hjk⟩ := codeE_state_mono cx fid k vm _ activeSlots loaded st3 st' e h
              have h2 : st2.lifted <+: st3.lifted := List.prefix_append _ _
              rw [hst1] at hlb hnb hjb
              dsimp only [st3] at hnk hjk
              simp only at hnb hjb hnk hjk
              exact ⟨hlb.trans (h2.trans hlk), by omega, by omega⟩
      · simp only [hinl, Bool.false_eq_true, ↓reduceIte, freshJp, emitLifted,
          bind, StateT.bind, Except.bind] at h
        cases hp : freshLocals ps.length { st with nextJp := st.nextJp + 1 } with
        | error err => simp [hp] at h
        | ok pres =>
          rcases pres with ⟨paramNames, st1⟩
          simp only [hp] at h
          obtain ⟨_, hst1⟩ := freshLocals_spec ps.length { st with nextJp := st.nextJp + 1 } st1 paramNames hp
          cases hb : codeE cx fid (bindVm (filterVm vm capNames) ps paramNames)
              (if isRec then .lifted j (jpFunName fid st.nextJp) capNames ps.length ::
                  filterJenv jenv capNames
               else filterJenv jenv capNames) [] [] body st1 with
          | error err => simp [hb] at h
          | ok bres =>
            rcases bres with ⟨bodyExpr, st2⟩
            simp only [hb] at h
            obtain ⟨hlb, hnb, hjb⟩ := codeE_state_mono cx fid body _ _ [] [] st1 st2 bodyExpr hb
            let st3 : LowerState := { st2 with lifted := st2.lifted ++ [{
                name := jpFunName fid st.nextJp
                params := (flParamName, mutFreeListsTy) ::
                  (capNames ++ paramNames).map (·, valTy)
                result := valTy
                body := bodyExpr
                isMutable := true }] }
            obtain ⟨hlk, hnk, hjk⟩ := codeE_state_mono cx fid k vm _ activeSlots loaded st3 st' e h
            have hpref : st.lifted <+: st'.lifted := by
              have h1 : st.lifted = st1.lifted := by rw [hst1]
              have h2 : st2.lifted <+: st3.lifted := List.prefix_append _ _
              rw [h1]
              exact hlb.trans (h2.trans hlk)
            rw [hst1] at hnb hjb
            dsimp only [st3] at hnb hjb hnk hjk
            exact ⟨hpref, by omega, by omega⟩
  | .jmp j as, vm, jenv, activeSlots, loaded, st, st', e, h => by
    unfold codeE at h
    cases hj : jenv.find? (·.id == j) with
    | none => simp [hj, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some ji =>
      simp only [hj] at h
      cases ji with
      | dead _ =>
        simp [liftExcept, throw, throwThe, MonadExceptOf.throw] at h
      | inlined _ _ paramNames bodyExpr =>
        dsimp only at h
        split at h
        · simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
          cases ha : argsE vm as with
          | error err => simp [ha, liftExcept] at h
          | ok argEs =>
            simp only [ha, liftExcept, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨List.prefix_refl _, Nat.le_refl _, Nat.le_refl _⟩
        · simp [liftExcept, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, Except.bind] at h
      | lifted _ fnName capNames paramCount =>
        dsimp only at h
        split at h
        · simp only [bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
          cases ha : argsE vm as with
          | error err => simp [ha, liftExcept] at h
          | ok argEs =>
            simp only [ha, liftExcept, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨List.prefix_refl _, Nat.le_refl _, Nat.le_refl _⟩
        · simp [liftExcept, throw, throwThe, MonadExceptOf.throw, bind, StateT.bind, Except.bind] at h
  | .case x alts d, vm, jenv, activeSlots, loaded, st, st', e, h => by
    unfold codeE at h
    cases hlu : vm.lookup x with
    | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at h
    | some nx =>
      simp only [hlu, bind, StateT.bind, Except.bind] at h
      cases har : allocArityLocals (collectAltArities cx alts) st with
      | error err => simp [har] at h
      | ok arres =>
        rcases arres with ⟨arityNames, st0⟩
        simp only [har] at h
        obtain ⟨hl0, hn0, hj0, _⟩ := allocArityLocals_spec _ st st0 arityNames har
        cases halts : altsE cx fid vm jenv activeSlots loaded x arityNames alts st0 with
        | error err => simp [halts] at h
        | ok ares =>
          rcases ares with ⟨altEs, st1⟩
          simp only [halts] at h
          cases hd : optE cx fid vm jenv activeSlots loaded d st1 with
          | error err => simp [hd] at h
          | ok dres =>
            rcases dres with ⟨dE, st2⟩
            simp only [hd, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hl1, hn1, hj1⟩ := altsE_state_mono cx fid alts vm jenv activeSlots loaded x
              arityNames st0 st1 altEs halts
            obtain ⟨hl2, hn2, hj2⟩ := optE_state_mono cx fid d vm jenv activeSlots loaded st1 st2 dE hd
            exact ⟨by rw [← hl0]; exact hl1.trans hl2,
              Nat.le_trans hn0 (Nat.le_trans hn1 hn2),
              by rw [← hj0]; exact Nat.le_trans hj1 hj2⟩
  | .ret a, vm, jenv, activeSlots, loaded, st, st', e, h => by
    unfold codeE at h
    cases ha : argE vm a with
    | error err => simp [ha, liftExcept] at h
    | ok ae =>
      simp only [ha, liftExcept, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨List.prefix_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | .tcall g as, vm, jenv, activeSlots, loaded, st, st', e, h => by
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
      · simp [liftExcept, throw, throwThe, MonadExceptOf.throw,
          bind, StateT.bind, Except.bind] at h
  | .trap, _, _, _, _, st, st', e, h => by
    simp only [codeE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.prefix_refl _, Nat.le_refl _, Nat.le_refl _⟩

private theorem altsE_state_mono (cx : Cx) (fid : IxCC.Fir.FunId) :
    ∀ (alts : List Alt) (vm : VarMap) (jenv : List JEntryL)
      (activeSlots : List (Nat × SizeClass)) (loaded : LoadedMap)
      (scrutVar : IxCC.Fir.Var) (arityNames : List (Nat × List String))
      (st st' : LowerState) (res : List (IxCC.Key.CtorKey × MutExpr Nat)),
      altsE cx fid vm jenv activeSlots loaded scrutVar arityNames alts st = .ok (res, st') →
      st.lifted <+: st'.lifted ∧ st.nextLocal ≤ st'.nextLocal ∧ st.nextJp ≤ st'.nextJp
  | [], _, _, _, _, _, _, st, st', res, h => by
    simp only [altsE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.prefix_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | .mk k b :: rest, vm, jenv, activeSlots, loaded, scrutVar, arityNames, st, st', res, h => by
    unfold altsE at h
    simp only [bind, StateT.bind, pure, StateT.pure] at h
    obtain ⟨⟨be, st1⟩, hb, hrest⟩ := Aiur.except_bind_ok.mp h
    obtain ⟨⟨re, st2⟩, hr, hdone⟩ := Aiur.except_bind_ok.mp hrest
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
    obtain ⟨hl1, hn1, hj1⟩ := codeE_state_mono cx fid b vm jenv activeSlots _ st st1 be hb
    obtain ⟨hl2, hn2, hj2⟩ := altsE_state_mono cx fid rest vm jenv activeSlots loaded scrutVar
      arityNames st1 st2 re hr
    exact ⟨hl1.trans hl2, Nat.le_trans hn1 hn2, Nat.le_trans hj1 hj2⟩

private theorem optE_state_mono (cx : Cx) (fid : IxCC.Fir.FunId) :
    ∀ (d : Option Code) (vm : VarMap) (jenv : List JEntryL)
      (activeSlots : List (Nat × SizeClass)) (loaded : LoadedMap)
      (st st' : LowerState) (res : Option (MutExpr Nat)),
      optE cx fid vm jenv activeSlots loaded d st = .ok (res, st') →
      st.lifted <+: st'.lifted ∧ st.nextLocal ≤ st'.nextLocal ∧ st.nextJp ≤ st'.nextJp
  | none, _, _, _, _, st, st', res, h => by
    simp only [optE, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.prefix_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | some c, vm, jenv, activeSlots, loaded, st, st', res, h => by
    unfold optE at h
    simp only [bind, StateT.bind, Except.bind] at h
    cases hc : codeE cx fid vm jenv activeSlots loaded c st with
    | error err => simp [hc] at h
    | ok cres =>
      rcases cres with ⟨ce, st1⟩
      simp only [hc, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact codeE_state_mono cx fid c vm jenv activeSlots loaded st st1 ce hc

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

private theorem bindVm_mem :
    ∀ (vm : VarMap) (ps : List IxCC.Fir.Var) (nms : List String) (q : IxCC.Fir.Var × String),
      q ∈ bindVm vm ps nms → q ∈ vm ∨ q.2 ∈ nms
  | _, [], _, _, hq => Or.inl hq
  | _, _ :: _, [], _, hq => Or.inl hq
  | vm, p :: ps, nm :: nms, q, hq => by
    simp only [bindVm] at hq
    rcases bindVm_mem ((p, nm) :: vm) ps nms q hq with h1 | h2
    · rcases List.mem_cons.mp h1 with rfl | hvm
      · exact Or.inr List.mem_cons_self
      · exact Or.inl hvm
    · exact Or.inr (List.mem_cons_of_mem nm h2)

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

private theorem neededCapNames_sub_liveNames {vm : VarMap} {jenv : List JEntryL}
    {ps : List IxCC.Fir.Var} {j : IxCC.Fir.JoinId} {isRec : Bool} {body : Code} {nm : String}
    (h : nm ∈ neededCapNames vm jenv ps j isRec body) :
    nm ∈ liveNames vm jenv :=
  (List.mem_filter.mp h).1

private theorem nodup_neededCapNames (vm : VarMap) (jenv : List JEntryL)
    (ps : List IxCC.Fir.Var) (j : IxCC.Fir.JoinId) (isRec : Bool) (body : Code) :
    (neededCapNames vm jenv ps j isRec body).Nodup :=
  (nodup_liveNames vm jenv).filter _

private theorem filterVm_mem {vm : VarMap} {capNames : List String}
    {p : IxCC.Fir.Var × String} (hp : p ∈ filterVm vm capNames) :
    p ∈ vm ∧ vm.lookup p.1 = some p.2 ∧ p.2 ∈ capNames := by
  simp only [filterVm, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    List.contains_iff_mem] at hp
  exact ⟨hp.1, hp.2.2, hp.2.1⟩

private theorem filterVm_lookup {vm : VarMap} {capNames : List String}
    {x : IxCC.Fir.Var} {nm : String}
    (h : (filterVm vm capNames).lookup x = some nm) :
    vm.lookup x = some nm ∧ nm ∈ capNames :=
  (filterVm_mem (lookup_mem h)).2

private theorem filterJenv_cap_mem {jenv : List JEntryL} {capNames : List String}
    {ji : JEntryL} (hji : ji ∈ filterJenv jenv capNames)
    {nm : String} (hnm : nm ∈ ji.capNames) :
    nm ∈ capNames := by
  simp only [filterJenv, List.mem_map] at hji
  obtain ⟨ji₀, _, rfl⟩ := hji
  split at hnm
  · rename_i hall
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hall nm hnm)
  · simp [JEntryL.capNames] at hnm

private theorem underscore_ne_fl {s : String} (hs : s.toList.head? = some '_') :
    s ≠ flParamName := by
  intro he; subst he; simp [flParamName] at hs

private theorem underscore_ne_localName {s : String} (hs : s.toList.head? = some '_') (n : Nat) :
    s ≠ localName n := by
  intro he; subst he; simp [localName] at hs

private theorem underscore_ne_slotName {s : String} (hs : s.toList.head? = some '_') (k : Nat) :
    s ≠ slotName k := by
  intro he; subst he; simp [slotName] at hs

private theorem underscore_ne_entryParamName {s : String} (hs : s.toList.head? = some '_') (k : Nat) :
    s ≠ entryParamName k := by
  intro he; subst he; simp [entryParamName] at hs

private theorem localName_ne_of_lt {n m : Nat} (h : n < m) : localName n ≠ localName m :=
  fun he => by have := localName_inj he; omega

private theorem localName_ne_entryParamName (n m : Nat) : localName n ≠ entryParamName m := by
  intro he
  have h := congrArg (fun s => s.toList.head?) he
  simp [localName, entryParamName] at h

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
    (hsmall : cx.F.ctors.length < rcLimit)
    {key : IxCC.Key.CtorKey} {idx : Nat} {entry : IxCC.Lam.CtorInfo}
    (hEntry : cx.ctorEntry? key = some (idx, entry)) (hArity : entry.arity = 0)
    (xs : List (IxCC.Key.CtorKey × MutExpr Nat)) (fallback : MutExpr Nat) :
    selectArm (.field (idx : F) : MutSourceValue F)
      ((c0Arms cx xs ++ [(MutPattern.wildcard, fallback)]).map
        fun (arm : MutPattern Nat × MutExpr Nat) =>
          (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
      some ([], (((xs.find? (·.1 == key)).map Prod.snd).getD fallback).map (Nat.cast : Nat → F)) := by
  have hidxLt : idx < rcLimit := lt_trans (ctorEntry?_idx_lt hEntry) hsmall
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
          have hidx'Lt : idx' < rcLimit := lt_trans (ctorEntry?_idx_lt hce) hsmall
          have hneIdx : idx' ≠ idx := fun he => hk (ctorKey_eq_of_entry_idx (he ▸ hce) hEntry).1
          have hneF : (idx' : F) ≠ (idx : F) := fun he => hneIdx (smallCast_rc_inj sc hidx'Lt hidxLt he)
          simp only [hneF, ↓reduceIte]
          exact ih
        · simp only [ha', Bool.false_eq_true, ↓reduceIte]
          exact ih

private theorem selectArm_skip_list {F : Type} [NatCast F] [DecidableEq F]
    (v : MutSourceValue F) (l rest : List (MutPattern Nat × MutExpr Nat))
    (hskip : ∀ p ∈ l, MutPattern.bindings (p.1.map (Nat.cast : Nat → F)) v = none) :
    selectArm v
      ((l ++ rest).map fun (arm : MutPattern Nat × MutExpr Nat) =>
        (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
    selectArm v
      (rest.map fun (arm : MutPattern Nat × MutExpr Nat) =>
        (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.cons_append, List.map_cons, selectArm, hskip hd List.mem_cons_self]
    exact ih (fun p hp => hskip p (List.mem_cons_of_mem hd hp))

private theorem c0Arms_empty_find?_none {cx : Cx}
    {key : IxCC.Key.CtorKey} {idx : Nat} {entry : IxCC.Lam.CtorInfo}
    (hEntry : cx.ctorEntry? key = some (idx, entry)) (hArity : entry.arity = 0) :
    ∀ {xs : List (IxCC.Key.CtorKey × MutExpr Nat)},
      (c0Arms cx xs).isEmpty = true → xs.find? (·.1 == key) = none
  | [], _ => rfl
  | (k', b) :: rest, h => by
    unfold c0Arms at h
    by_cases hk : k' = key
    · subst hk; simp [hEntry, hArity] at h
    · simp only [List.find?_cons, beq_false_of_ne hk]
      cases hce : cx.ctorEntry? k' with
      | none =>
        simp only [hce] at h
        exact c0Arms_empty_find?_none hEntry hArity h
      | some p =>
        simp only [hce] at h
        split at h
        · simp at h
        · exact c0Arms_empty_find?_none hEntry hArity h

private theorem bodyEntriesFor_empty_find?_none {cx : Cx} {sc : SizeClass}
    {key : IxCC.Key.CtorKey} {idx : Nat} {entry : IxCC.Lam.CtorInfo}
    (hEntry : cx.ctorEntry? key = some (idx, entry))
    (hArityPos : entry.arity > 0) (hClass : sizeClassOfArity entry.arity = sc) :
    ∀ {xs : List (IxCC.Key.CtorKey × MutExpr Nat)},
      (bodyEntriesFor cx sc xs).isEmpty = true → xs.find? (·.1 == key) = none
  | [], _ => rfl
  | (k', b) :: rest, h => by
    unfold bodyEntriesFor at h
    by_cases hk : k' = key
    · subst hk; simp [hEntry, hArityPos, hClass] at h
    · simp only [List.find?_cons, beq_false_of_ne hk]
      cases hce : cx.ctorEntry? k' with
      | none =>
        simp only [hce] at h
        exact bodyEntriesFor_empty_find?_none hEntry hArityPos hClass h
      | some p =>
        simp only [hce] at h
        split at h
        · simp at h
        · exact bodyEntriesFor_empty_find?_none hEntry hArityPos hClass h

private theorem bodyArmsFor_empty_find?_none {cx : Cx} {sc : SizeClass}
    {arityNames : List (Nat × List String)} {fallback : MutExpr Nat}
    {key : IxCC.Key.CtorKey} {idx : Nat} {entry : IxCC.Lam.CtorInfo}
    (hEntry : cx.ctorEntry? key = some (idx, entry))
    (hArityPos : entry.arity > 0) (hClass : sizeClassOfArity entry.arity = sc)
    {xs : List (IxCC.Key.CtorKey × MutExpr Nat)}
    (h : (bodyArmsFor cx sc arityNames fallback xs).isEmpty = true) :
    xs.find? (·.1 == key) = none := by
  have hentryNil : bodyEntriesFor cx sc xs = [] := by
    cases hbe : bodyEntriesFor cx sc xs with
    | nil => rfl
    | cons hd tl =>
      have hmem : hd.1 ∈ ((hd :: tl).map Prod.fst).eraseDups :=
        List.mem_eraseDups.mpr (List.mem_map.mpr ⟨hd, List.mem_cons_self, rfl⟩)
      have hnotNil : ((hd :: tl).map Prod.fst).eraseDups ≠ [] := by
        intro hnil; rw [hnil] at hmem; cases hmem
      unfold bodyArmsFor at h
      rw [hbe] at h
      simp only [List.isEmpty_iff, List.map_eq_nil_iff] at h
      exact absurd h hnotNil
  exact bodyEntriesFor_empty_find?_none hEntry hArityPos hClass (by simp [hentryNil])

private theorem bodyEntriesFor_mem_of_find? {cx : Cx} {sc : SizeClass}
    {key : IxCC.Key.CtorKey} {idx : Nat} {entry : IxCC.Lam.CtorInfo}
    (hEntry : cx.ctorEntry? key = some (idx, entry))
    (hArityPos : entry.arity > 0) (hClass : sizeClassOfArity entry.arity = sc) :
    ∀ {xs : List (IxCC.Key.CtorKey × MutExpr Nat)} {k' : IxCC.Key.CtorKey} {b : MutExpr Nat},
      xs.find? (·.1 == key) = some (k', b) →
      (entry.arity, idx, b) ∈ bodyEntriesFor cx sc xs
  | [], _, _, h => by simp at h
  | (k0, b0) :: rest, k', b, h => by
    unfold bodyEntriesFor
    by_cases hk : k0 = key
    · subst hk
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      simp only [hEntry, hArityPos, hClass, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      exact List.mem_cons_self
    · have hbf : (k0 == key) = false := beq_false_of_ne hk
      simp only [List.find?_cons, hbf] at h
      have hih := bodyEntriesFor_mem_of_find? hEntry hArityPos hClass h
      cases hce : cx.ctorEntry? k0 with
      | none => exact hih
      | some p =>
        dsimp only
        split
        · exact List.mem_cons_of_mem _ hih
        · exact hih

private theorem selectArm_cidxGroup {F : Type} [Field F] [DecidableEq F]
    (scF : PrimSpec.SmallCast F) {cx : Cx} (hsmall : cx.F.ctors.length < rcLimit)
    (sc : SizeClass)
    {key : IxCC.Key.CtorKey} {idx : Nat} {entry : IxCC.Lam.CtorInfo}
    (hEntry : cx.ctorEntry? key = some (idx, entry))
    (hArityPos : entry.arity > 0)
    (hClass : sizeClassOfArity entry.arity = sc)
    (xs : List (IxCC.Key.CtorKey × MutExpr Nat)) (fallback : MutExpr Nat) :
    selectArm (.field (idx : F) : MutSourceValue F)
      ((((bodyEntriesFor cx sc xs).filter (fun (e : Nat × Nat × MutExpr Nat) => e.1 == entry.arity)).map
          (fun ((_, idx', body') : Nat × Nat × MutExpr Nat) => (MutPattern.literal idx', body')) ++
        [(MutPattern.wildcard, fallback)]).map
        fun (arm : MutPattern Nat × MutExpr Nat) =>
          (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
      some ([], (((xs.find? (·.1 == key)).map Prod.snd).getD fallback).map (Nat.cast : Nat → F)) := by
  have hidxLt : idx < rcLimit := lt_trans (ctorEntry?_idx_lt hEntry) hsmall
  induction xs with
  | nil => simp [bodyEntriesFor, selectArm, MutPattern.map, MutPattern.bindings]
  | cons hd tl ih =>
    rcases hd with ⟨k', body⟩
    unfold bodyEntriesFor
    by_cases hk : k' = key
    · subst hk
      simp only [hEntry, hArityPos, hClass, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte,
        List.filter_cons, List.map_cons, List.cons_append, selectArm, MutPattern.map,
        MutPattern.bindings, List.find?_cons, Option.map_some, Option.getD_some]
    · have hbf : (k' == key) = false := beq_false_of_ne hk
      simp only [List.find?_cons, hbf]
      cases hce : cx.ctorEntry? k' with
      | none => exact ih
      | some p =>
        rcases p with ⟨idx', entry'⟩
        by_cases hcond : (entry'.arity > 0 && sizeClassOfArity entry'.arity == sc) = true
        · simp only [hcond, ↓reduceIte, List.filter_cons]
          by_cases harEq : (entry'.arity == entry.arity) = true
          · simp only [harEq, ↓reduceIte, List.map_cons, List.cons_append, selectArm,
              MutPattern.map, MutPattern.bindings]
            have hidx'Lt : idx' < rcLimit := lt_trans (ctorEntry?_idx_lt hce) hsmall
            have hneIdx : idx' ≠ idx := fun he => hk (ctorKey_eq_of_entry_idx (he ▸ hce) hEntry).1
            have hneF : (idx' : F) ≠ (idx : F) :=
              fun he => hneIdx (smallCast_rc_inj scF hidx'Lt hidxLt he)
            simp only [hneF, ↓reduceIte]
            exact ih
          · simp only [harEq, Bool.false_eq_true, ↓reduceIte]
            exact ih
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact ih

private theorem bindingsList_map_bind_early {F : Type} [DecidableEq F] :
    ∀ {nms : List String} {vs : List (MutSourceValue F)},
      nms.length = vs.length →
      MutPattern.bindingsList (nms.map (MutPattern.bind : String → MutPattern F)) vs =
        some (nms.zip vs)
  | [], [], _ => by simp [MutPattern.bindingsList]
  | _ :: nms, _ :: vs, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp [MutPattern.bindingsList, MutPattern.bindings, bindingsList_map_bind_early hlen]

private theorem selectArm_bodyArmsFor_ctor_mem {F : Type} [Field F] [DecidableEq F]
    {cx : Cx} (sc : SizeClass)
    (arityNames : List (Nat × List String)) (fallback : MutExpr Nat)
    {idx arity : Nat} {fieldVals : List (MutSourceValue F)}
    (hlen : fieldVals.length = arity)
    (xs : List (IxCC.Key.CtorKey × MutExpr Nat))
    (extraTail : List (MutPattern Nat × MutExpr Nat))
    (hmem : arity ∈ ((bodyEntriesFor cx sc xs).map Prod.fst).eraseDups) :
    let entries := bodyEntriesFor cx sc xs
    let group := entries.filter (fun e => e.1 == arity)
    let cidxArms : List (MutPattern Nat × MutExpr Nat) :=
      group.map (fun (_, idx', body') => (MutPattern.literal idx', body')) ++
        [(MutPattern.wildcard, fallback)]
    let fBinds : MutEnvironment F Nat :=
      match arityNames.lookup arity with
      | some fNames => if fNames.length == arity then fNames.zip fieldVals else []
      | none => []
    selectArm (.construct (objBodyEnumNameOf sc) (arityCtorName arity)
        (.field (idx : F) :: fieldVals))
      ((bodyArmsFor cx sc arityNames fallback xs ++ extraTail ++
          [(pBodyShellOf sc, trapValE "case: reset shell"), (MutPattern.wildcard, fallback)]).map
        fun (arm : MutPattern Nat × MutExpr Nat) =>
          (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
      some (("_cidx", .field (idx : F)) :: fBinds,
        (MutExpr.matchValue (varE "_cidx") cidxArms).map (Nat.cast : Nat → F)) := by
  intro entries group cidxArms fBinds
  unfold bodyArmsFor
  dsimp only
  change selectArm (.construct (objBodyEnumNameOf sc) (arityCtorName arity)
      (.field (idx : F) :: fieldVals))
    ((((entries.map Prod.fst).eraseDups.map fun a =>
        let group' := entries.filter (fun e => e.1 == a)
        let fieldPats : List (MutPattern Nat) :=
          match arityNames.lookup a with
          | some fNames =>
            if fNames.length == a then fNames.map .bind
            else List.replicate a .wildcard
          | none => List.replicate a .wildcard
        let cidxArms' : List (MutPattern Nat × MutExpr Nat) :=
          group'.map (fun (_, idx', body') => (MutPattern.literal idx', body')) ++
            [(MutPattern.wildcard, fallback)]
        (pBodyArity sc a (.bind "_cidx") fieldPats,
          MutExpr.matchValue (varE "_cidx") cidxArms')) ++
      extraTail ++
      [(pBodyShellOf sc, trapValE "case: reset shell"), (MutPattern.wildcard, fallback)]).map
      fun (arm : MutPattern Nat × MutExpr Nat) =>
        (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
    some (("_cidx", .field (idx : F)) :: fBinds,
      (MutExpr.matchValue (varE "_cidx") cidxArms).map (Nat.cast : Nat → F))
  generalize hars : (entries.map Prod.fst).eraseDups = arities at hmem ⊢
  clear hars
  induction arities with
  | nil => cases hmem
  | cons a rest ih =>
    by_cases ha : a = arity
    · subst ha
      simp only [List.map_cons, List.cons_append, selectArm, pBodyArity, MutPattern.map,
        MutPattern.bindings, MutPattern.bindingsList, and_self, ↓reduceIte, bind, Option.bind, pure]
      have hfb : MutPattern.bindingsList
          ((match arityNames.lookup a with
            | some fNames =>
              if fNames.length == a then fNames.map MutPattern.bind
              else List.replicate a MutPattern.wildcard
            | none => List.replicate a MutPattern.wildcard).map
            (MutPattern.map (Nat.cast : Nat → F)))
          fieldVals = some fBinds := by
        dsimp only [fBinds]
        cases hlu : arityNames.lookup a with
        | none =>
          have hmapW : (List.replicate a (MutPattern.wildcard : MutPattern Nat)).map
              (MutPattern.map (Nat.cast : Nat → F)) =
              List.replicate a MutPattern.wildcard := by
            simp [List.map_replicate, MutPattern.map]
          rw [hmapW]
          exact bindingsList_replicate_wildcard hlen
        | some fNames =>
          by_cases hfl : (fNames.length == a) = true
          · simp only [hfl, ↓reduceIte]
            have hflEq : fNames.length = fieldVals.length :=
              (beq_iff_eq.mp hfl).trans hlen.symm
            have hmapB : (fNames.map (MutPattern.bind : String → MutPattern Nat)).map
                (MutPattern.map (Nat.cast : Nat → F)) =
                fNames.map (MutPattern.bind : String → MutPattern F) := by
              simp [List.map_map, Function.comp_def, MutPattern.map]
            rw [hmapB]
            exact bindingsList_map_bind_early hflEq
          · simp only [hfl, Bool.false_eq_true, ↓reduceIte]
            have hmapW : (List.replicate a (MutPattern.wildcard : MutPattern Nat)).map
                (MutPattern.map (Nat.cast : Nat → F)) =
                List.replicate a MutPattern.wildcard := by
              simp [List.map_replicate, MutPattern.map]
            rw [hmapW]
            exact bindingsList_replicate_wildcard hlen
      rw [hfb]
      rfl
    · have hmem' : arity ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact absurd rfl ha
        · exact htl
      have hneNm : arityCtorName a ≠ arityCtorName arity :=
        fun he => ha (arityCtorName_inj he)
      simp only [List.map_cons, List.cons_append, selectArm, pBodyArity, MutPattern.map,
        MutPattern.bindings, hneNm, and_false, ↓reduceIte]
      exact ih hmem'

private theorem selectArm_bodyArmsFor_ctor_not_mem {F : Type} [Field F] [DecidableEq F]
    {cx : Cx} (sc : SizeClass)
    (arityNames : List (Nat × List String)) (fallback : MutExpr Nat)
    {idx arity : Nat} {fieldVals : List (MutSourceValue F)}
    (xs : List (IxCC.Key.CtorKey × MutExpr Nat))
    (extraTail : List (MutPattern Nat × MutExpr Nat))
    (hExtraSkip : ∀ p ∈ extraTail,
      MutPattern.bindings (p.1.map (Nat.cast : Nat → F))
        (.construct (objBodyEnumNameOf sc) (arityCtorName arity)
          (.field (idx : F) :: fieldVals)) = none)
    (hnotMem : arity ∉ ((bodyEntriesFor cx sc xs).map Prod.fst).eraseDups) :
    selectArm (.construct (objBodyEnumNameOf sc) (arityCtorName arity)
        (.field (idx : F) :: fieldVals))
      ((bodyArmsFor cx sc arityNames fallback xs ++ extraTail ++
          [(pBodyShellOf sc, trapValE "case: reset shell"), (MutPattern.wildcard, fallback)]).map
        fun (arm : MutPattern Nat × MutExpr Nat) =>
          (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
      some ([], fallback.map (Nat.cast : Nat → F)) := by
  have hskipBody : ∀ p ∈ bodyArmsFor cx sc arityNames fallback xs,
      MutPattern.bindings (p.1.map (Nat.cast : Nat → F))
        (.construct (objBodyEnumNameOf sc) (arityCtorName arity)
          (.field (idx : F) :: fieldVals)) = none := by
    intro p hp
    unfold bodyArmsFor at hp
    rw [List.mem_map] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    have hne : a ≠ arity := fun he => hnotMem (he ▸ ha)
    have hneNm : arityCtorName a ≠ arityCtorName arity := fun he => hne (arityCtorName_inj he)
    simp [pBodyArity, MutPattern.map, MutPattern.bindings, hneNm]
  rw [List.append_assoc, selectArm_skip_list _ (bodyArmsFor cx sc arityNames fallback xs) _ hskipBody,
    selectArm_skip_list _ extraTail _ hExtraSkip]
  have hneS : "Shell" ≠ arityCtorName arity := (arityCtorName_ne_shell arity).symm
  simp [selectArm, pBodyShellOf, MutPattern.map, MutPattern.bindings, hneS]

private theorem selectArm_bodyArmsFor_arr {F : Type} [Field F] [DecidableEq F]
    {cx : Cx} (arityNames : List (Nat × List String)) {lenV sliceV : MutSourceValue F}
    (xs : List (IxCC.Key.CtorKey × MutExpr Nat))
    (hasArrAlt : Bool) (arrArm fallback : MutExpr Nat) :
    selectArm (.construct objBodySEnumName "Arr" [lenV, sliceV])
      ((bodyArmsFor cx .small arityNames fallback xs ++
        (if hasArrAlt then [(pBodyArr .wildcard .wildcard, arrArm)] else []) ++
        [(pBodyShellOf .small, trapValE "case: reset shell"), (MutPattern.wildcard, fallback)]).map
        fun (arm : MutPattern Nat × MutExpr Nat) =>
          (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
      some ([], (if hasArrAlt then arrArm else fallback).map (Nat.cast : Nat → F)) := by
  have hskipBody : ∀ p ∈ bodyArmsFor cx .small arityNames fallback xs,
      MutPattern.bindings (p.1.map (Nat.cast : Nat → F))
        (.construct objBodySEnumName "Arr" [lenV, sliceV]) = none := by
    intro p hp
    unfold bodyArmsFor at hp
    rw [List.mem_map] at hp
    obtain ⟨a, _, rfl⟩ := hp
    simp [pBodyArity, MutPattern.map, MutPattern.bindings, arityCtorName_ne_arr]
  rw [List.append_assoc, selectArm_skip_list _ (bodyArmsFor cx .small arityNames fallback xs) _ hskipBody]
  cases hasArrAlt with
  | true =>
    simp [selectArm, pBodyArr, MutPattern.map, MutPattern.bindings, MutPattern.bindingsList,
      bind, Option.bind, pure]
  | false =>
    simp [selectArm, pBodyShellOf, MutPattern.map, MutPattern.bindings]

private theorem selectArm_bodyArmsFor_shell {F : Type} [Field F] [DecidableEq F]
    {cx : Cx} (sc : SizeClass) (arityNames : List (Nat × List String))
    (xs : List (IxCC.Key.CtorKey × MutExpr Nat))
    (extraTail : List (MutPattern Nat × MutExpr Nat)) (fallback : MutExpr Nat)
    (hExtraSkip : ∀ p ∈ extraTail,
      MutPattern.bindings (p.1.map (Nat.cast : Nat → F))
        (.construct (objBodyEnumNameOf sc) "Shell" [] : MutSourceValue F) = none) :
    selectArm (.construct (objBodyEnumNameOf sc) "Shell" [] : MutSourceValue F)
      ((bodyArmsFor cx sc arityNames fallback xs ++ extraTail ++
        [(pBodyShellOf sc, trapValE "case: reset shell"), (MutPattern.wildcard, fallback)]).map
        fun (arm : MutPattern Nat × MutExpr Nat) =>
          (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
      some ([], (trapValE "case: reset shell").map (Nat.cast : Nat → F)) := by
  have hskipBody : ∀ p ∈ bodyArmsFor cx sc arityNames fallback xs,
      MutPattern.bindings (p.1.map (Nat.cast : Nat → F))
        (.construct (objBodyEnumNameOf sc) "Shell" [] : MutSourceValue F) = none := by
    intro p hp
    unfold bodyArmsFor at hp
    rw [List.mem_map] at hp
    obtain ⟨a, _, rfl⟩ := hp
    simp [pBodyArity, MutPattern.map, MutPattern.bindings, arityCtorName_ne_shell]
  rw [List.append_assoc, selectArm_skip_list _ (bodyArmsFor cx sc arityNames fallback xs) _ hskipBody,
    selectArm_skip_list _ extraTail _ hExtraSkip]
  simp [selectArm, pBodyShellOf, MutPattern.map, MutPattern.bindings, MutPattern.bindingsList]

/-! ### Clock Monotonicity Wrappers (`Fir` and `Own.Plain`) -/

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
/-! ## 2. Address Stability, Heap/Canonical Invariants, Reverse Array Model, and Environment Relations -/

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

private theorem HeapNoResurrect.of_allocListStep {consC : IxCC.Fir.CtorInfo} :
    ∀ {H H' : IxCC.Own.Heap false} {acc rv : RVal} {xs : List RVal},
      allocListStep consC H acc xs = some (rv, H') → HeapNoResurrect H H'
  | H, H', _, _, [], h => by
    simp only [allocListStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact .refl H
  | H, H', acc, rv, x :: xs, h => by
    simp only [allocListStep, bind, Option.bind] at h
    cases hi : IxCC.Own.Rc.inc H x 1 with
    | none => simp [hi] at h
    | some H₁ =>
      simp only [hi] at h
      exact ((HeapNoResurrect.of_inc hi).trans
        (HeapNoResurrect.of_alloc H₁ { ctor := consC, fields := [x, acc] })).trans
        (HeapNoResurrect.of_allocListStep h)

private theorem HeapNoResurrect.of_evalArr {H H' : IxCC.Own.Heap false}
    {op : IxCC.Src.ArrOp} {vs : List RVal}
    {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)} {rv : RVal}
    (h : evalArr H op vs lc = .ok (rv, H')) : HeapNoResurrect H H' := by
  unfold evalArr at h
  cases he : op.eval (IxCC.Own.pmodel H lc) (vs.map .val) with
  | timeout | resource _ | trap | stuck => rw [he] at h; cases h
  | ok p =>
    rw [he] at h
    cases p with
    | val u =>
      simp only [placeVal_false] at h
      cases hd : dropAll H (consumedVals (arrSig op).args vs) with
      | none => simp [hd, IxCC.Sem.Result.ofOption] at h
      | some H₁ =>
        simp only [hd, Option.map_some, IxCC.Sem.Result.ofOption,
          IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        exact HeapNoResurrect.of_dropAll H _ hd
    | arr ps =>
      cases hpv : pvals ps with
      | none => simp [hpv] at h
      | some us =>
        simp only [hpv, placeArr] at h
        cases us with
        | nil =>
          cases hd : dropAll H (consumedVals (arrSig op).args vs) with
          | none => simp [hd, IxCC.Sem.Result.ofOption] at h
          | some H₁ =>
            simp only [hd, Option.map_some, IxCC.Sem.Result.ofOption,
              IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h
            exact HeapNoResurrect.of_dropAll H _ hd
        | cons u us' =>
          cases hin : inPlace H op vs with
          | some pr =>
            rcases pr with ⟨l, removed⟩
            simp only [hin, placeInPlace] at h
            cases hr : IxCC.Own.Rc.reuseCell H l (arrBody (u :: us')) with
            | none => simp [hr] at h
            | some pr2 =>
              rcases pr2 with ⟨r, H₁⟩
              simp only [hr] at h
              cases hd : dropAll H₁ removed with
              | none => simp [hd, IxCC.Sem.Result.ofOption] at h
              | some H₂ =>
                simp only [hd, Option.map_some, IxCC.Sem.Result.ofOption,
                  IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨_, rfl⟩ := h
                exact (HeapNoResurrect.of_reuseCell hr).trans (HeapNoResurrect.of_dropAll H₁ _ hd)
          | none =>
            simp only [hin, placeCopy] at h
            cases hi : incList H (u :: us') with
            | none => simp [hi] at h
            | some H₁ =>
              simp only [hi] at h
              cases hd : dropAll (H₁.alloc .rc (arrBody (u :: us'))).2
                  (consumedVals (arrSig op).args vs) with
              | none => simp [hd, IxCC.Sem.Result.ofOption] at h
              | some H₂ =>
                simp only [hd, Option.map_some, IxCC.Sem.Result.ofOption,
                  IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨_, rfl⟩ := h
                exact ((HeapNoResurrect.of_incList hi).trans
                  (HeapNoResurrect.of_alloc H₁ _)).trans
                  (HeapNoResurrect.of_dropAll _ _ hd)
    | list ps =>
      cases lc with
      | none => cases h
      | some nc =>
        rcases nc with ⟨nilC, consC⟩
        cases hpv : pvals ps with
        | none => simp [hpv] at h
        | some us =>
          simp only [hpv] at h
          cases hal : allocList nilC consC H us with
          | none => simp [hal] at h
          | some pr =>
            rcases pr with ⟨r, H₁⟩
            simp only [hal] at h
            cases hd : dropAll H₁ (consumedVals (arrSig op).args vs) with
            | none => simp [hd, IxCC.Sem.Result.ofOption] at h
            | some H₂ =>
              simp only [hd, Option.map_some, IxCC.Sem.Result.ofOption,
                IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              exact (HeapNoResurrect.of_allocListStep hal).trans
                (HeapNoResurrect.of_dropAll H₁ _ hd)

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

/-! ### `HeapOk` Preservation Helpers -/

private theorem evalEnsureUnique_shape {ρo : IxCC.Own.Env}
    {H H' : IxCC.Own.Heap false} {src : IxCC.Fir.Var} {v : RVal}
    (hok : HeapOk H) (h : evalEnsureUnique ρo H src = .ok (v, H')) :
    HeapOk H' := by
  unfold evalEnsureUnique at h
  cases hs : ρo.get? src with
  | none => simp [hs] at h
  | some vx =>
    simp only [hs] at h
    cases vx with
    | lit _ | ctor0 _ | erased =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (IxCC.Sem.Result.ok.inj h); exact hok
    | loc l =>
      cases hcl : H.cell? l with
      | none => simp [hcl] at h
      | some c =>
        simp only [hcl] at h
        cases c with
        | dead => cases h
        | live rc m b =>
          have hclone : evalClone H l b = .ok (v, H') → HeapOk H' := by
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
                obtain ⟨hok₁, hsz₁⟩ := incList_shape hok hi
                have hl : l < H.size := IxCC.Own.Proof.cell?_some hcl
                obtain ⟨_, _, hbOk⟩ := hok l rc m b hcl
                have hbOk₁ : BodyOk H₁.size b :=
                  ⟨hbOk.1, hbOk.2.1, fun k hk => by rw [hsz₁]; exact Nat.lt_trans (hbOk.2.2 k hk) hl⟩
                have hok₂ : HeapOk (H₁.alloc .rc b).2 := IxCC.Own.Rc.heapOk_alloc hok₁ hbOk₁
                exact (IxCC.Own.Rc.dropAll_shape _ _ hok₂ hdp).1
          cases rc with
          | zero => exact hclone h
          | succ rc' =>
            cases rc' with
            | zero =>
              cases m with
              | dyn => obtain ⟨_, rfl⟩ := Prod.mk.inj (IxCC.Sem.Result.ok.inj h); exact hok
              | static => exact hclone h
            | succ _ => exact hclone h

private theorem evalReuseVal_shape_of_den {ρo : IxCC.Own.Env}
    {H H' : IxCC.Own.Heap false} {sv v : RVal} {ctor : IxCC.Fir.CtorInfo}
    {args : List IxCC.Fir.Arg} {uniq : Bool}
    {vs : List RVal} {ws : List IxCC.Fir.Val}
    (hok : HeapOk H)
    (hargs : IxCC.Own.evalArgs ρo args = some vs)
    (hds : IxCC.Sem.Forall2 (IxCC.Own.Proof.Den H) vs ws)
    (h : evalReuseVal ρo H sv ctor args uniq = .ok (v, H')) :
    HeapOk H' := by
  unfold evalReuseVal at h
  rw [hargs] at h
  by_cases hcond : (!ctor.fieldless && decide (vs.length = ctor.arity)) = true
  · simp only [hcond, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    obtain ⟨hfl, hlen⟩ := hcond
    have hpos : 0 < ctor.arity := by
      simp only [IxCC.Fir.CtorInfo.fieldless, beq_eq_false_iff_ne] at hfl; omega
    have hbody : BodyOk H.size { ctor, fields := vs } :=
      IxCC.Own.Rc.bodyOk_of_den hlen hpos hds
    cases sv with
    | loc l =>
      cases hr : IxCC.Own.Rc.reuseCell H l { ctor, fields := vs } with
      | none => simp [hr, IxCC.Sem.Result.ofOption] at h
      | some pr =>
        simp only [hr, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq] at h
        obtain ⟨_, rfl⟩ := Prod.mk.inj h
        exact (reuseCell_shape hok hbody hr).1
    | erased =>
      cases uniq with
      | true => simp at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, IxCC.Sem.Result.ok.injEq] at h
        obtain ⟨_, rfl⟩ := Prod.mk.inj h
        exact IxCC.Own.Rc.heapOk_alloc hok hbody
    | lit _ | ctor0 _ => cases h
  · simp [hcond] at h

/-! ### Canonical Constructor Metadata Preservation (`PhysVal.canonicalCtor` / `PhysState.canonicalCtors`) -/

private theorem canonicalCtors_empty (ctors : List IxCC.Lam.CtorInfo) :
    PhysState.canonicalCtors ctors PhysState.empty := by
  intro a rc pb h
  simp [PhysState.empty] at h

private theorem canonicalCtors_rcInc {ctors : List IxCC.Lam.CtorInfo}
    {st st' : PhysState} {pv : PhysVal} {n : Nat}
    (hc : PhysState.canonicalCtors ctors st)
    (h : st.rcInc pv n = some st') :
    PhysState.canonicalCtors ctors st' := by
  cases pv with
  | imm _ => simp only [PhysState.rcInc, Option.some.injEq] at h; subst h; exact hc
  | ptr a =>
    simp only [PhysState.rcInc] at h
    cases hg : st.cells[a]? with
    | none => simp [hg] at h
    | some cell =>
      cases cell with
      | free _ _ => simp [hg] at h
      | live rc pb =>
        simp only [hg] at h
        by_cases h0 : (rc == 0) = true
        · simp [h0] at h
        · simp only [h0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          intro i rc' pb' hi
          by_cases hia : i = a
          · subst hia
            have ha : i < st.cells.length := (List.getElem?_eq_some_iff.mp hg).1
            rw [List.getElem?_set_self ha, Option.some.injEq, PhysCell.live.injEq] at hi
            obtain ⟨_, rfl⟩ := hi
            exact hc i rc pb hg
          · rw [List.getElem?_set_ne (Ne.symm hia)] at hi
            exact hc i rc' pb' hi

private theorem canonicalCtors_rcIncList {ctors : List IxCC.Lam.CtorInfo} :
    ∀ {st st' : PhysState} {pvs : List PhysVal},
      PhysState.canonicalCtors ctors st →
      st.rcIncList pvs = some st' →
      PhysState.canonicalCtors ctors st'
  | st, st', [], hc, h => by simp only [PhysState.rcIncList, Option.some.injEq] at h; subst h; exact hc
  | st, st', pv :: pvs, hc, h => by
    simp only [PhysState.rcIncList, bind, Option.bind] at h
    cases h1 : st.rcInc pv 1 with
    | none => simp [h1] at h
    | some st₁ =>
      rw [h1] at h
      exact canonicalCtors_rcIncList (canonicalCtors_rcInc hc h1) h

private theorem canonicalCtors_freePush {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {a : Nat} {sc : HeapModel.SizeClass}
    (hc : PhysState.canonicalCtors ctors st) :
    PhysState.canonicalCtors ctors (st.freePush a sc) := by
  intro i rc pb hi
  simp only [PhysState.cells_freePush] at hi
  by_cases hia : i = a
  · subst hia
    by_cases ha : i < st.cells.length
    · rw [List.getElem?_set_self ha] at hi; cases hi
    · rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi
  · rw [List.getElem?_set_ne (Ne.symm hia)] at hi
    exact hc i rc pb hi

private theorem canonicalCtors_rcDecList {ctors : List IxCC.Lam.CtorInfo} :
    ∀ {fuel : Nat} {st st' : PhysState} {pvs : List PhysVal},
      PhysState.canonicalCtors ctors st →
      st.rcDecList fuel pvs = some st' →
      PhysState.canonicalCtors ctors st'
  | _, st, st', [], hc, h => by
    simp only [PhysState.rcDecList, Option.some.injEq] at h; subst h; exact hc
  | 0, _, _, _ :: _, _, h => by simp [PhysState.rcDecList] at h
  | fuel + 1, st, st', pv :: pvs, hc, h => by
    simp only [PhysState.rcDecList] at h
    cases pv with
    | imm _ => exact canonicalCtors_rcDecList hc h
    | ptr a =>
      cases hg : st.cells[a]? with
      | none => simp [hg] at h
      | some cell =>
        cases cell with
        | free _ _ => simp [hg] at h
        | live rc pb =>
          simp only [hg] at h
          by_cases h0 : (rc == 0) = true
          · simp [h0] at h
          · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
            by_cases h1 : (rc == 1) = true
            · simp only [h1, ↓reduceIte, bind, Option.bind] at h
              cases hr1 : st.rcDecList fuel pb.fields with
              | none => simp [hr1] at h
              | some st₁ =>
                rw [hr1] at h
                have hc₁ := canonicalCtors_rcDecList hc hr1
                exact canonicalCtors_rcDecList (canonicalCtors_freePush hc₁) h
            · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
              have hc₁ : PhysState.canonicalCtors ctors
                  { st with cells := st.cells.set a (.live (rc - 1) pb) } := by
                intro i rc' pb' hi
                by_cases hia : i = a
                · subst hia
                  have ha : i < st.cells.length := (List.getElem?_eq_some_iff.mp hg).1
                  rw [List.getElem?_set_self ha, Option.some.injEq, PhysCell.live.injEq] at hi
                  obtain ⟨_, rfl⟩ := hi
                  exact hc i rc pb hg
                · rw [List.getElem?_set_ne (Ne.symm hia)] at hi
                  exact hc i rc' pb' hi
              exact canonicalCtors_rcDecList hc₁ h

private theorem canonicalCtors_dropSlot {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {slot : Option Nat}
    (hc : PhysState.canonicalCtors ctors st) :
    PhysState.canonicalCtors ctors (st.dropSlot slot) := by
  cases slot with
  | none => exact hc
  | some a =>
    simp only [PhysState.dropSlot]
    cases st.cells[a]? with
    | none => exact hc
    | some c => exact canonicalCtors_freePush hc

private theorem canonicalCtors_set_live {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {a rc : Nat} {pb : PhysBody}
    (hc : PhysState.canonicalCtors ctors st)
    (hpbCtor : pb.ctor.key ≠ .arr → IxCC.Fir.CtorInfo.ofKey ctors pb.ctor.key = some pb.ctor)
    (hpbFields : ∀ u ∈ pb.fields, PhysVal.canonicalCtor ctors u) :
    PhysState.canonicalCtors ctors { st with cells := st.cells.set a (.live rc pb) } := by
  intro i rc' pb' hi
  by_cases hia : i = a
  · subst hia
    by_cases ha : i < st.cells.length
    · rw [List.getElem?_set_self ha, Option.some.injEq, PhysCell.live.injEq] at hi
      obtain ⟨_, rfl⟩ := hi
      exact ⟨hpbCtor, hpbFields⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi
  · rw [List.getElem?_set_ne (Ne.symm hia)] at hi
    exact hc i rc' pb' hi

private theorem canonicalCtors_reuseInPlace {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {a : Nat} {pb : PhysBody}
    (hc : PhysState.canonicalCtors ctors st)
    (hpbCtor : pb.ctor.key ≠ .arr → IxCC.Fir.CtorInfo.ofKey ctors pb.ctor.key = some pb.ctor)
    (hpbFields : ∀ u ∈ pb.fields, PhysVal.canonicalCtor ctors u) :
    PhysState.canonicalCtors ctors (st.reuseInPlace a pb) :=
  canonicalCtors_set_live hc hpbCtor hpbFields

private theorem canonicalCtors_allocCell {ctors : List IxCC.Lam.CtorInfo}
    {st st' : PhysState} {a : Nat} {pb : PhysBody}
    (hc : PhysState.canonicalCtors ctors st)
    (hpbCtor : pb.ctor.key ≠ .arr → IxCC.Fir.CtorInfo.ofKey ctors pb.ctor.key = some pb.ctor)
    (hpbFields : ∀ u ∈ pb.fields, PhysVal.canonicalCtor ctors u)
    (hal : st.allocCell pb = (a, st')) :
    PhysState.canonicalCtors ctors st' := by
  have happend :
      PhysState.canonicalCtors ctors { st with cells := st.cells ++ [.live 1 pb] } := by
    intro i rc' pb' hi
    by_cases hlt : i < st.cells.length
    · rw [List.getElem?_append_left hlt] at hi
      exact hc i rc' pb' hi
    · rw [List.getElem?_append_right (by omega)] at hi
      have hiEq : i - st.cells.length = 0 := by
        cases hdiff : i - st.cells.length with
        | zero => rfl
        | succ m => rw [hdiff] at hi; simp at hi
      rw [hiEq] at hi
      simp only [List.getElem?_cons_zero, Option.some.injEq, PhysCell.live.injEq] at hi
      obtain ⟨_, rfl⟩ := hi
      exact ⟨hpbCtor, hpbFields⟩
  unfold PhysState.allocCell at hal
  dsimp only at hal
  cases hfl : st.flOf (HeapModel.sizeClassOfBody pb) with
  | none =>
    simp only [hfl, Prod.mk.injEq] at hal
    obtain ⟨_, rfl⟩ := hal
    exact happend
  | some hd =>
    simp only [hfl] at hal
    cases hg : st.cells[hd]? with
    | none =>
      simp only [hg, Prod.mk.injEq] at hal
      obtain ⟨_, rfl⟩ := hal
      exact happend
    | some cell =>
      cases cell with
      | live _ _ =>
        simp only [hg, Prod.mk.injEq] at hal
        obtain ⟨_, rfl⟩ := hal
        exact happend
      | free sc' next =>
        simp only [hg] at hal
        split at hal
        · simp only [Prod.mk.injEq] at hal
          obtain ⟨_, rfl⟩ := hal
          intro i rc' pb' hi
          exact canonicalCtors_set_live hc hpbCtor hpbFields (a := hd) (rc := 1) i rc' pb' hi
        · simp only [Prod.mk.injEq] at hal
          obtain ⟨_, rfl⟩ := hal
          exact happend

private theorem canonicalCtors_ensureUnique {ctors : List IxCC.Lam.CtorInfo}
    {st st' : PhysState} {pv pv' : PhysVal}
    (hc : PhysState.canonicalCtors ctors st)
    (hv : PhysVal.canonicalCtor ctors pv)
    (heu : st.ensureUnique pv = some (pv', st')) :
    PhysVal.canonicalCtor ctors pv' ∧ PhysState.canonicalCtors ctors st' := by
  cases pv with
  | imm _ =>
    simp only [PhysState.ensureUnique, Option.some.injEq, Prod.mk.injEq] at heu
    obtain ⟨rfl, rfl⟩ := heu; exact ⟨hv, hc⟩
  | ptr a =>
    simp only [PhysState.ensureUnique] at heu
    cases hg : st.cells[a]? with
    | none => simp [hg] at heu
    | some cell =>
      cases cell with
      | free _ _ => simp [hg] at heu
      | live rc pb =>
        simp only [hg] at heu
        by_cases h0 : (rc == 0) = true
        · simp [h0] at heu
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at heu
          by_cases h1 : (rc == 1) = true
          · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heu
            obtain ⟨rfl, rfl⟩ := heu; exact ⟨trivial, hc⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at heu
            cases hi : st.rcIncList pb.fields with
            | none => simp [hi] at heu
            | some st₁ =>
              simp only [hi] at heu
              cases hg1 : st₁.cells[a]? with
              | none => simp [hg1] at heu
              | some cell₁ =>
                cases cell₁ with
                | free _ _ => simp [hg1] at heu
                | live rc₁ pb₁ =>
                  simp only [hg1] at heu
                  by_cases hgt : rc₁ > 1
                  · simp only [hgt, ↓reduceIte] at heu
                    set st₂ : PhysState := { st₁ with cells := st₁.cells.set a (.live (rc₁ - 1) pb₁) }
                    rcases hal : st₂.allocCell pb₁ with ⟨aNew, st₃⟩
                    rw [hal] at heu
                    simp only [Option.some.injEq, Prod.mk.injEq] at heu
                    obtain ⟨rfl, rfl⟩ := heu
                    have hc₁ := canonicalCtors_rcIncList hc hi
                    obtain ⟨hpbCtor, hpbFields⟩ := hc₁ a rc₁ pb₁ hg1
                    have hc₂ := canonicalCtors_set_live hc₁ hpbCtor hpbFields (a := a) (rc := rc₁ - 1)
                    exact ⟨trivial, canonicalCtors_allocCell hc₂ hpbCtor hpbFields hal⟩
                  · simp [hgt] at heu

private theorem canonicalCtor_of_asArr {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {pv : PhysVal} {fs : List PhysVal}
    (hc : PhysState.canonicalCtors ctors st)
    (ha : pv.asArr st = some fs) :
    ∀ u ∈ fs, PhysVal.canonicalCtor ctors u := by
  cases pv with
  | imm iv =>
    cases iv with
    | ctor0 c =>
      simp only [PhysVal.asArr] at ha
      split at ha
      · cases ha; intro _ h; cases h
      · cases ha
    | lit _ | erased | loc _ => simp [PhysVal.asArr] at ha
  | ptr a =>
    simp only [PhysVal.asArr] at ha
    cases hg : st.cells[a]? with
    | none => simp [hg] at ha
    | some cell =>
      cases cell with
      | free _ _ => simp [hg] at ha
      | live rc pb =>
        simp only [hg] at ha
        split at ha
        · cases ha; exact (hc a rc pb hg).2
        · cases ha

private theorem canonicalCtor_of_asListAux {ctors : List IxCC.Lam.CtorInfo}
    {nilC consC : IxCC.Fir.CtorInfo} {st : PhysState}
    (hc : PhysState.canonicalCtors ctors st) :
    ∀ (fuel : Nat) {pv : PhysVal} {fs : List PhysVal},
      PhysVal.asListAux nilC consC st fuel pv = some fs →
      ∀ u ∈ fs, PhysVal.canonicalCtor ctors u
  | _, .imm (.ctor0 c), fs, h => by
    simp only [PhysVal.asListAux] at h
    split at h
    · cases h; intro _ hm; cases hm
    · cases h
  | _, .imm (.lit _), _, h => by simp [PhysVal.asListAux] at h
  | _, .imm .erased, _, h => by simp [PhysVal.asListAux] at h
  | _, .imm (.loc _), _, h => by simp [PhysVal.asListAux] at h
  | 0, .ptr _, _, h => by simp [PhysVal.asListAux] at h
  | fuel + 1, .ptr a, fs, h => by
    simp only [PhysVal.asListAux] at h
    cases hg : st.cells[a]? with
    | none => simp [hg] at h
    | some cell =>
      cases cell with
      | free _ _ => simp [hg] at h
      | live rc pb =>
        simp only [hg] at h
        split at h
        · cases h; intro _ hm; cases hm
        · split at h
          · cases hbf : pb.fields with
            | nil => simp [hbf] at h
            | cons hd tl0 =>
              cases tl0 with
              | nil => simp [hbf] at h
              | cons tl rest =>
                cases rest with
                | cons _ _ => simp [hbf] at h
                | nil =>
                  simp only [hbf, Option.map_eq_some_iff] at h
                  obtain ⟨fs', hfs', rfl⟩ := h
                  intro u hu
                  rcases List.mem_cons.mp hu with rfl | hu'
                  · exact (hc a rc pb hg).2 u (by simp [hbf])
                  · exact canonicalCtor_of_asListAux hc fuel hfs' u hu'
          · cases h

private theorem canonicalCtors_allocListStep {ctors : List IxCC.Lam.CtorInfo}
    {consC : IxCC.Fir.CtorInfo}
    (hCons : consC.key ≠ .arr → IxCC.Fir.CtorInfo.ofKey ctors consC.key = some consC) :
    ∀ {st st' : PhysState} {acc pv' : PhysVal} {xs : List PhysVal},
      PhysState.canonicalCtors ctors st →
      PhysVal.canonicalCtor ctors acc →
      (∀ u ∈ xs, PhysVal.canonicalCtor ctors u) →
      st.allocListStep consC acc xs = some (pv', st') →
      PhysVal.canonicalCtor ctors pv' ∧ PhysState.canonicalCtors ctors st'
  | st, st', acc, pv', [], hc, hacc, _, h => by
    simp only [PhysState.allocListStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨hacc, hc⟩
  | st, st', acc, pv', x :: xs, hc, hacc, hxs, h => by
    simp only [PhysState.allocListStep, bind, Option.bind] at h
    cases h1 : st.rcInc x 1 with
    | none => simp [h1] at h
    | some st₁ =>
      simp only [h1] at h
      rcases hal : st₁.allocCell { ctor := consC, fields := [x, acc] } with ⟨a, st₂⟩
      rw [hal] at h
      have hc₁ := canonicalCtors_rcInc hc h1
      have hfields : ∀ u ∈ [x, acc], PhysVal.canonicalCtor ctors u := by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact hxs u List.mem_cons_self
        · exact hacc
      have hc₂ := canonicalCtors_allocCell hc₁ hCons hfields hal
      exact canonicalCtors_allocListStep hCons (acc := .ptr a) hc₂ trivial
        (fun u hu => hxs u (List.mem_cons_of_mem x hu)) h

private theorem physPvals_eq_map : ∀ {ps : List PhysPVal} {us : List PhysVal},
    physPvals ps = some us → ps = us.map .val
  | [], us, h => by simp only [physPvals, Option.some.injEq] at h; subst h; rfl
  | .val v :: ps, us, h => by
    simp only [physPvals, Option.map_eq_some_iff] at h
    obtain ⟨us', h', rfl⟩ := h
    rw [physPvals_eq_map h']; rfl
  | .arr _ :: _, _, h => by simp [physPvals] at h
  | .list _ :: _, _, h => by simp [physPvals] at h

private theorem physModel_asArr_val {st : PhysState}
    {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)} {a : PhysVal} {xs : List PhysPVal}
    (h : (physPModel st lc).asArr (.val a) = some xs) :
    ∃ fs, a.asArr st = some fs ∧ xs = fs.map .val := by
  simp only [physPModel, PhysPVal.asArr, Option.map_eq_some_iff] at h
  obtain ⟨fs, hfs, rfl⟩ := h; exact ⟨fs, hfs, rfl⟩

private theorem physModel_asList_val {st : PhysState}
    {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)} {l : PhysVal} {xs : List PhysPVal}
    (h : (physPModel st lc).asList (.val l) = some xs) :
    ∃ nilC consC fs, lc = some (nilC, consC) ∧ l.asList nilC consC st = some fs ∧
      xs = fs.map .val := by
  cases lc with
  | none => simp [physPModel] at h
  | some p =>
    rcases p with ⟨nilC, consC⟩
    simp only [physPModel, PhysPVal.asList, Option.map_eq_some_iff] at h
    obtain ⟨fs, hfs, rfl⟩ := h; exact ⟨nilC, consC, fs, rfl, hfs, rfl⟩

private theorem canonicalCtor_of_physEval {ctors : List IxCC.Lam.CtorInfo}
    {st : PhysState} {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)}
    {op : IxCC.Src.ArrOp} {pvs : List PhysVal} {p : PhysPVal}
    (hc : PhysState.canonicalCtors ctors st)
    (hpvs : ∀ pv ∈ pvs, PhysVal.canonicalCtor ctors pv)
    (he : op.eval (physPModel st lc) (pvs.map .val) = .ok p) :
    (∀ u, p = .val u → PhysVal.canonicalCtor ctors u) ∧
    (∀ ps us, p = .arr ps → physPvals ps = some us → ∀ u ∈ us, PhysVal.canonicalCtor ctors u) ∧
    (∀ ps us, p = .list ps → physPvals ps = some us → ∀ u ∈ us, PhysVal.canonicalCtor ctors u) := by
  have hfromArr : ∀ {a : PhysVal} {xs : List PhysPVal},
      (physPModel st lc).asArr (.val a) = some xs →
      ∀ x ∈ xs, ∃ u, x = .val u ∧ PhysVal.canonicalCtor ctors u := by
    intro a xs hxs x hx
    obtain ⟨fs, hfs, rfl⟩ := physModel_asArr_val hxs
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact ⟨u, rfl, canonicalCtor_of_asArr hc hfs u hu⟩
  have hfromList : ∀ {l : PhysVal} {xs : List PhysPVal},
      (physPModel st lc).asList (.val l) = some xs →
      ∀ x ∈ xs, ∃ u, x = .val u ∧ PhysVal.canonicalCtor ctors u := by
    intro l xs hxs x hx
    obtain ⟨nilC, consC, fs, _, hfs, rfl⟩ := physModel_asList_val hxs
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact ⟨u, rfl, canonicalCtor_of_asListAux hc (st.cells.length + 1) hfs u hu⟩
  have hofPvals : ∀ {ps : List PhysPVal} {us : List PhysVal},
      (∀ x ∈ ps, ∃ u, x = .val u ∧ PhysVal.canonicalCtor ctors u) →
      physPvals ps = some us → ∀ u ∈ us, PhysVal.canonicalCtor ctors u := by
    intro ps us hall hpp u hu
    have hEq := physPvals_eq_map hpp
    subst hEq
    obtain ⟨u', hEq', hc'⟩ := hall (.val u) (List.mem_map.mpr ⟨u, hu, rfl⟩)
    cases hEq'; exact hc'
  cases op with
  | empty =>
    match pvs, he with
    | [c], he =>
      simp only [List.map, IxCC.Src.ArrOp.eval] at he
      split at he
      · simp only [IxCC.Sem.Result.ok.injEq] at he; subst he
        exact ⟨(fun _ h => by cases h),
          (fun _ _ h hpp => by cases h; simp only [physPvals, Option.some.injEq] at hpp; subst hpp; intro _ hm; cases hm),
          (fun _ _ h => by cases h)⟩
      · cases he
    | [], he | _ :: _ :: _, he => simp [IxCC.Src.ArrOp.eval] at he
  | replicate =>
    match pvs, he with
    | [n, v], he =>
      simp only [List.map, IxCC.Src.ArrOp.eval] at he
      split at he
      · simp only [IxCC.Sem.Result.ok.injEq] at he; subst he
        refine ⟨(fun _ h => by cases h), fun _ us h hpp => ?_, (fun _ _ h => by cases h)⟩
        cases h
        exact hofPvals (fun x hx => by
          rw [List.eq_of_mem_replicate hx]
          exact ⟨v, rfl, hpvs v (by simp)⟩) hpp
      · cases he
    | [], he | [_], he | _ :: _ :: _ :: _, he => simp [IxCC.Src.ArrOp.eval] at he
  | size =>
    match pvs, he with
    | [a], he =>
      simp only [List.map, IxCC.Src.ArrOp.eval] at he
      split at he
      · simp only [IxCC.Sem.Result.ok.injEq] at he; subst he
        exact ⟨(fun u hu => by cases hu; trivial), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      · cases he
    | [], he | _ :: _ :: _, he => simp [IxCC.Src.ArrOp.eval] at he
  | get =>
    match pvs, he with
    | [a, i], he =>
      simp only [List.map, IxCC.Src.ArrOp.eval] at he
      split at he
      · next xs _ hxs _ =>
        split at he
        · next x hx =>
          simp only [IxCC.Sem.Result.ok.injEq] at he; subst he
          obtain ⟨u, rfl, hcu⟩ := hfromArr hxs x (List.mem_of_getElem? hx)
          exact ⟨(fun u' hu' => by cases hu'; exact hcu),
            (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        · cases he
      · cases he
    | [], he | [_], he | _ :: _ :: _ :: _, he => simp [IxCC.Src.ArrOp.eval] at he
  | set =>
    match pvs, he with
    | [a, i, v], he =>
      simp only [List.map, IxCC.Src.ArrOp.eval] at he
      split at he
      · next xs _ hxs _ =>
        split at he
        · simp only [IxCC.Sem.Result.ok.injEq] at he; subst he
          refine ⟨(fun _ h => by cases h), fun _ us h hpp => ?_, (fun _ _ h => by cases h)⟩
          cases h
          exact hofPvals (fun x hx => by
            rcases List.mem_or_eq_of_mem_set hx with hx | rfl
            · exact hfromArr hxs x hx
            · exact ⟨v, rfl, hpvs v (by simp)⟩) hpp
        · cases he
      · cases he
    | [], he | [_], he | [_, _], he | _ :: _ :: _ :: _ :: _, he => simp [IxCC.Src.ArrOp.eval] at he
  | push =>
    match pvs, he with
    | [a, v], he =>
      simp only [List.map, IxCC.Src.ArrOp.eval] at he
      split at he
      · next xs hxs =>
        simp only [IxCC.Sem.Result.ok.injEq] at he; subst he
        refine ⟨(fun _ h => by cases h), fun _ us h hpp => ?_, (fun _ _ h => by cases h)⟩
        cases h
        exact hofPvals (fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact hfromArr hxs x hx
          · simp only [List.mem_singleton] at hx; subst hx
            exact ⟨v, rfl, hpvs v (by simp)⟩) hpp
      · cases he
    | [], he | [_], he | _ :: _ :: _ :: _, he => simp [IxCC.Src.ArrOp.eval] at he
  | pop =>
    match pvs, he with
    | [a], he =>
      simp only [List.map, IxCC.Src.ArrOp.eval] at he
      split at he
      · next xs hxs =>
        simp only [IxCC.Sem.Result.ok.injEq] at he; subst he
        refine ⟨(fun _ h => by cases h), fun _ us h hpp => ?_, (fun _ _ h => by cases h)⟩
        cases h
        exact hofPvals (fun x hx => hfromArr hxs x (List.dropLast_subset _ hx)) hpp
      · cases he
    | [], he | _ :: _ :: _, he => simp [IxCC.Src.ArrOp.eval] at he
  | append =>
    match pvs, he with
    | [a, b], he =>
      simp only [List.map, IxCC.Src.ArrOp.eval] at he
      split at he
      · next xs ys hxs hys =>
        simp only [IxCC.Sem.Result.ok.injEq] at he; subst he
        refine ⟨(fun _ h => by cases h), fun _ us h hpp => ?_, (fun _ _ h => by cases h)⟩
        cases h
        exact hofPvals (fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact hfromArr hxs x hx
          · exact hfromArr hys x hx) hpp
      · cases he
    | [], he | [_], he | _ :: _ :: _ :: _, he => simp [IxCC.Src.ArrOp.eval] at he
  | extract =>
    match pvs, he with
    | [a, s, t], he =>
      simp only [List.map, IxCC.Src.ArrOp.eval] at he
      split at he
      · next xs _ _ hxs _ _ =>
        simp only [IxCC.Sem.Result.ok.injEq] at he; subst he
        refine ⟨(fun _ h => by cases h), fun _ us h hpp => ?_, (fun _ _ h => by cases h)⟩
        cases h
        exact hofPvals (fun x hx =>
          hfromArr hxs x (List.mem_of_mem_drop (List.mem_of_mem_take hx))) hpp
      · cases he
    | [], he | [_], he | [_, _], he | _ :: _ :: _ :: _ :: _, he => simp [IxCC.Src.ArrOp.eval] at he
  | copySlice =>
    match pvs, he with
    | [src, so, dst, d, n], he =>
      simp only [List.map, IxCC.Src.ArrOp.eval] at he
      split at he
      · next xs _ ys _ _ hxs _ hys _ _ =>
        simp only [IxCC.Sem.Result.ok.injEq] at he; subst he
        refine ⟨(fun _ h => by cases h), fun _ us h hpp => ?_, (fun _ _ h => by cases h)⟩
        cases h
        exact hofPvals (fun x hx => by
          simp only [IxCC.Src.ArraySpec.copySliceList, IxCC.Src.ArraySpec.extractList,
            List.mem_append] at hx
          rcases hx with (hx | hx) | hx
          · exact hfromArr hys x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
          · exact hfromArr hxs x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
          · exact hfromArr hys x (List.mem_of_mem_drop (List.mem_of_mem_take hx))) hpp
      · cases he
    | [], he | [_], he | [_, _], he | [_, _, _], he | [_, _, _, _], he
    | _ :: _ :: _ :: _ :: _ :: _ :: _, he => simp [IxCC.Src.ArrOp.eval] at he
  | ofList =>
    match pvs, he with
    | [l], he =>
      simp only [List.map, IxCC.Src.ArrOp.eval] at he
      split at he
      · next xs hxs =>
        simp only [IxCC.Sem.Result.ok.injEq] at he; subst he
        refine ⟨(fun _ h => by cases h), fun _ us h hpp => ?_, (fun _ _ h => by cases h)⟩
        cases h
        exact hofPvals (fun x hx => hfromList hxs x hx) hpp
      · cases he
    | [], he | _ :: _ :: _, he => simp [IxCC.Src.ArrOp.eval] at he
  | toList =>
    match pvs, he with
    | [a], he =>
      simp only [List.map, IxCC.Src.ArrOp.eval] at he
      split at he
      · next xs hxs =>
        simp only [IxCC.Sem.Result.ok.injEq] at he; subst he
        cases lc with
        | none =>
          simp only [physPModel]
          exact ⟨(fun u hu => by cases hu; trivial), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        | some _ =>
          simp only [physPModel]
          refine ⟨(fun _ h => by cases h), (fun _ _ h => by cases h), fun _ us h hpp => ?_⟩
          cases h
          exact hofPvals (fun x hx => hfromArr hxs x hx) hpp
      · cases he
    | [], he | _ :: _ :: _, he => simp [IxCC.Src.ArrOp.eval] at he
  | toLimbs =>
    match pvs, he with
    | [n], he =>
      simp only [List.map, IxCC.Src.ArrOp.eval] at he
      split at he
      · simp only [IxCC.Sem.Result.ok.injEq] at he; subst he
        refine ⟨(fun _ h => by cases h), fun _ us h hpp => ?_, (fun _ _ h => by cases h)⟩
        cases h
        exact hofPvals (fun x hx => by
          obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
          exact ⟨.imm (.lit (.nat m)), rfl, trivial⟩) hpp
      · cases he
    | [], he | _ :: _ :: _, he => simp [IxCC.Src.ArrOp.eval] at he
  | ofLimbs =>
    match pvs, he with
    | [a], he =>
      simp only [List.map, IxCC.Src.ArrOp.eval] at he
      split at he
      · split at he
        · simp only [IxCC.Sem.Result.ok.injEq] at he; subst he
          exact ⟨(fun u hu => by cases hu; trivial), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        · cases he
      · cases he
    | [], he | _ :: _ :: _, he => simp [IxCC.Src.ArrOp.eval] at he

private theorem canonicalCtors_evalArr {ctors : List IxCC.Lam.CtorInfo}
    {st st' : PhysState} {fuel : Nat} {op : IxCC.Src.ArrOp}
    {pvs : List PhysVal} {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)} {pv' : PhysVal}
    (hc : PhysState.canonicalCtors ctors st)
    (hpvs : ∀ pv ∈ pvs, PhysVal.canonicalCtor ctors pv)
    (hlc : ∀ nilC consC, lc = some (nilC, consC) →
      (nilC.key ≠ .arr → IxCC.Fir.CtorInfo.ofKey ctors nilC.key = some nilC) ∧
      (consC.key ≠ .arr → IxCC.Fir.CtorInfo.ofKey ctors consC.key = some consC))
    (hev : st.evalArr fuel op pvs lc = some (pv', st')) :
    PhysVal.canonicalCtor ctors pv' ∧ PhysState.canonicalCtors ctors st' := by
  unfold PhysState.evalArr at hev
  cases he : op.eval (physPModel st lc) (pvs.map .val) with
  | timeout | resource _ | trap | stuck => rw [he] at hev; cases hev
  | ok p =>
    rw [he] at hev
    obtain ⟨hval, harr, hlist⟩ := canonicalCtor_of_physEval hc hpvs he
    cases p with
    | val u =>
      simp only [bind, Option.bind] at hev
      cases hd : st.rcDecList fuel (physConsumedVals (arrSig op).args pvs) with
      | none => simp [hd] at hev
      | some st₁ =>
        simp only [hd, Option.some.injEq, Prod.mk.injEq] at hev
        obtain ⟨rfl, rfl⟩ := hev
        exact ⟨hval u rfl, canonicalCtors_rcDecList hc hd⟩
    | arr ps =>
      cases hpp : physPvals ps with
      | none => simp [hpp] at hev
      | some us =>
        simp only [hpp, PhysState.placeArr] at hev
        have hus : ∀ u ∈ us, PhysVal.canonicalCtor ctors u := harr ps us rfl hpp
        cases us with
        | nil =>
          simp only [PhysState.placeEmpty, bind, Option.bind] at hev
          cases hd : st.rcDecList fuel (physConsumedVals (arrSig op).args pvs) with
          | none => simp [hd] at hev
          | some st₁ =>
            simp only [hd, Option.some.injEq, Prod.mk.injEq] at hev
            obtain ⟨rfl, rfl⟩ := hev
            exact ⟨fun hne => absurd (by simp [IxCC.Fir.arrInfo]) hne,
              canonicalCtors_rcDecList hc hd⟩
        | cons u us' =>
          have hpbCtor : (physArrBody (u :: us')).ctor.key ≠ .arr →
              IxCC.Fir.CtorInfo.ofKey ctors (physArrBody (u :: us')).ctor.key =
                some (physArrBody (u :: us')).ctor :=
            fun hne => absurd (by simp [physArrBody, IxCC.Fir.arrInfo]) hne
          cases hin : st.inPlace op pvs with
          | some pr =>
            rcases pr with ⟨a, removed⟩
            simp only [hin, PhysState.placeInPlace, bind, Option.bind] at hev
            cases hd : (st.reuseInPlace a (physArrBody (u :: us'))).rcDecList fuel removed with
            | none => simp [hd] at hev
            | some st₁ =>
              simp only [hd, Option.some.injEq, Prod.mk.injEq] at hev
              obtain ⟨rfl, rfl⟩ := hev
              exact ⟨trivial, canonicalCtors_rcDecList (canonicalCtors_reuseInPlace hc hpbCtor hus) hd⟩
          | none =>
            simp only [hin, PhysState.placeCopy, bind, Option.bind] at hev
            cases hi : st.rcIncList (u :: us') with
            | none => simp [hi] at hev
            | some st₁ =>
              simp only [hi] at hev
              rcases hal : st₁.allocCell (physArrBody (u :: us')) with ⟨a, st₂⟩
              rw [hal] at hev
              cases hd : st₂.rcDecList fuel (physConsumedVals (arrSig op).args pvs) with
              | none => simp [hd] at hev
              | some st₃ =>
                simp only [hd, Option.some.injEq, Prod.mk.injEq] at hev
                obtain ⟨rfl, rfl⟩ := hev
                have hc₁ := canonicalCtors_rcIncList hc hi
                have hc₂ := canonicalCtors_allocCell hc₁ hpbCtor hus hal
                exact ⟨trivial, canonicalCtors_rcDecList hc₂ hd⟩
    | list ps =>
      cases hlcEq : lc with
      | none => simp [hlcEq] at hev
      | some nc =>
        rcases nc with ⟨nilC, consC⟩
        cases hpp : physPvals ps with
        | none => simp [hlcEq, hpp] at hev
        | some us =>
          simp only [hlcEq, hpp, bind, Option.bind] at hev
          cases hal : st.allocList nilC consC us with
          | none => simp [hal] at hev
          | some pr =>
            rcases pr with ⟨r, st₁⟩
            simp only [hal] at hev
            cases hd : st₁.rcDecList fuel (physConsumedVals (arrSig op).args pvs) with
            | none => simp [hd] at hev
            | some st₂ =>
              simp only [hd, Option.some.injEq, Prod.mk.injEq] at hev
              obtain ⟨rfl, rfl⟩ := hev
              obtain ⟨hNil, hCons⟩ := hlc nilC consC hlcEq
              have hus : ∀ u ∈ us.reverse, PhysVal.canonicalCtor ctors u :=
                fun u hu => hlist ps us rfl hpp u (List.mem_reverse.mp hu)
              obtain ⟨hr, hc₁⟩ := canonicalCtors_allocListStep hCons (acc := .imm (.ctor0 nilC))
                hc hNil hus hal
              exact ⟨hr, canonicalCtors_rcDecList hc₁ hd⟩

/-! ### Reverse `ModelRel` (`Own.pmodel → Fir.modelOf`) to Eliminate `.stuck` in `arr_step` -/

private theorem pdens_of_forall2_rev {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)}
    {H : IxCC.Own.Heap false} :
    ∀ {ps : List IxCC.Own.PVal} {ws : List IxCC.Fir.Val},
      IxCC.Sem.Forall2 (IxCC.Own.Proof.PDen lc H) ps ws → IxCC.Own.Proof.PDens lc H ps ws
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h (pdens_of_forall2_rev hs)

private theorem forall2_of_pdens_rev {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)}
    {H : IxCC.Own.Heap false} :
    ∀ {ps : List IxCC.Own.PVal} {ws : List IxCC.Fir.Val},
      IxCC.Own.Proof.PDens lc H ps ws → IxCC.Sem.Forall2 (IxCC.Own.Proof.PDen lc H) ps ws
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h (forall2_of_pdens_rev hs)

private theorem forall2_val_of_dens_rev {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)}
    {H : IxCC.Own.Heap false} :
    ∀ {vs : List RVal} {ws : List IxCC.Fir.Val},
      IxCC.Sem.Forall2 (IxCC.Own.Proof.Den H) vs ws →
      IxCC.Sem.Forall2 (IxCC.Own.Proof.PDen lc H) (vs.map IxCC.Own.PVal.val) ws
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (.val h) (forall2_val_of_dens_rev hs)

private theorem asListAux_to_fir {H : IxCC.Own.Heap false} {nilC consC : IxCC.Fir.CtorInfo} :
    ∀ (fuel : Nat) {v : RVal} {w : IxCC.Fir.Val} {fs : List RVal},
      IxCC.Own.RVal.asListAux nilC consC H fuel v = some fs →
      IxCC.Own.Proof.Den H v w →
      ∃ ws, IxCC.Fir.Val.asList nilC consC w = some ws ∧ IxCC.Sem.Forall2 (IxCC.Own.Proof.Den H) fs ws
  | _, .ctor0 c, w, fs, hlist, hden => by
    have hw : w = .ctor c [] := by
      simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir, Option.some.injEq] at hden
      exact hden.symm
    subst hw
    simp only [IxCC.Own.RVal.asListAux] at hlist
    split at hlist
    · next hceq =>
      cases hlist
      exact ⟨[], by simp [IxCC.Fir.Val.asList, hceq], .nil⟩
    · cases hlist
  | _, .lit _, _, _, hlist, _ => by simp [IxCC.Own.RVal.asListAux] at hlist
  | _, .erased, _, _, hlist, _ => by simp [IxCC.Own.RVal.asListAux] at hlist
  | 0, .loc _, _, _, hlist, _ => by simp [IxCC.Own.RVal.asListAux] at hlist
  | fuel + 1, .loc l, w, fs, hlist, hden => by
    simp only [IxCC.Own.RVal.asListAux] at hlist
    cases hcl : H.cell? l with
    | none => simp [hcl] at hlist
    | some cell =>
      cases cell with
      | dead => simp [hcl] at hlist
      | live rc m b =>
        obtain ⟨_, _, b', wfs, hcl', rfl, hwfs⟩ := IxCC.Own.Proof.den_loc hden
        rw [hcl] at hcl'
        simp only [Option.some.injEq, IxCC.Own.Cell.live.injEq] at hcl'
        obtain ⟨_, _, rfl⟩ := hcl'
        have hdens := IxCC.Own.Plain.Values.dens_of_toFirList (Nat.le_succ _) hwfs
        simp only [hcl] at hlist
        split at hlist
        · next hcond =>
          cases hlist
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hcond
          obtain ⟨hctorEq, hnil⟩ := hcond
          rw [hnil] at hdens
          cases hdens
          exact ⟨[], by simp [IxCC.Fir.Val.asList, hctorEq], .nil⟩
        · split at hlist
          · next hconsEq =>
            cases hbf : b.fields with
            | nil => simp [hbf] at hlist
            | cons hd tl0 =>
              cases tl0 with
              | nil => simp [hbf] at hlist
              | cons tl rest =>
                cases rest with
                | cons _ _ => simp [hbf] at hlist
                | nil =>
                  simp only [hbf, Option.map_eq_some_iff] at hlist
                  obtain ⟨fs', hfs', rfl⟩ := hlist
                  rw [hbf] at hdens
                  cases hdens with
                  | cons hdenHd hdens1 =>
                    cases hdens1 with
                    | cons hdenTl hdens2 =>
                      cases hdens2
                      obtain ⟨ws', hws', hdens'⟩ := asListAux_to_fir fuel hfs' hdenTl
                      refine ⟨_ :: ws', ?_, .cons hdenHd hdens'⟩
                      simp [IxCC.Fir.Val.asList, hconsEq, hws']
          · cases hlist

private theorem modelRel_pden_backward {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)}
    (H : IxCC.Own.Heap false) :
    IxCC.Sem.ModelRel (IxCC.Own.pmodel H lc) (IxCC.Fir.modelOf lc)
      (fun p w => IxCC.Own.Proof.PDen lc H p w) where
  nat n := .val (IxCC.Own.Proof.den_lit H (.nat n))
  asNat {p w n} h hp := by
    cases h with
    | @val v _ hd =>
      cases v with
      | lit l =>
        cases l with
        | nat m =>
          have hw : w = .lit (.nat m) := by
            simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir, Option.some.injEq] at hd
            exact hd.symm
          subst hw
          simp only [IxCC.Own.pmodel, IxCC.Own.PVal.asNat, Option.some.injEq] at hp
          subst hp; rfl
        | str _ => simp [IxCC.Own.pmodel, IxCC.Own.PVal.asNat] at hp
      | ctor0 _ | erased | loc _ =>
        simp [IxCC.Own.pmodel, IxCC.Own.PVal.asNat] at hp
    | arr _ => simp [IxCC.Own.pmodel, IxCC.Own.PVal.asNat] at hp
    | list _ _ => simp [IxCC.Own.pmodel, IxCC.Own.PVal.asNat] at hp
  arr h := .arr (pdens_of_forall2_rev h)
  asArr {p w xs} h hp := by
    cases h with
    | @val v _ hd =>
      obtain ⟨fs, hfs, rfl⟩ := pmodel_asArr_val hp
      cases v with
      | ctor0 c =>
        have hw : w = .ctor c [] := by
          simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir, Option.some.injEq] at hd
          exact hd.symm
        subst hw
        simp only [IxCC.Own.RVal.asArr] at hfs
        split at hfs
        · next hck =>
          cases hfs
          exact ⟨[], by simp [IxCC.Fir.modelOf, IxCC.Fir.Val.asArr, hck], .nil⟩
        · cases hfs
      | loc l =>
        rw [IxCC.Own.RVal.asArr_loc] at hfs
        cases hcl : H.cell? l with
        | none => simp [hcl] at hfs
        | some cell =>
          cases cell with
          | dead => simp [hcl] at hfs
          | live rc m b =>
            simp only [hcl] at hfs
            split at hfs
            · next hck =>
              cases hfs
              obtain ⟨_, _, b', ws, hcl', rfl, hwfs⟩ := IxCC.Own.Proof.den_loc hd
              rw [hcl] at hcl'
              simp only [Option.some.injEq, IxCC.Own.Cell.live.injEq] at hcl'
              obtain ⟨_, _, rfl⟩ := hcl'
              refine ⟨ws, by simp [IxCC.Fir.modelOf, IxCC.Fir.Val.asArr, hck], ?_⟩
              exact forall2_val_of_dens_rev (IxCC.Own.Plain.Values.dens_of_toFirList (Nat.le_succ _) hwfs)
            · cases hfs
      | lit _ | erased => simp [IxCC.Own.RVal.asArr] at hfs
    | arr hps =>
      simp only [IxCC.Own.pmodel, IxCC.Own.PVal.asArr, Option.some.injEq] at hp
      subst hp
      exact ⟨_, by simp [IxCC.Fir.modelOf, IxCC.Fir.Val.asArr, IxCC.Fir.arrInfo],
        forall2_of_pdens_rev hps⟩
    | list _ _ => simp [IxCC.Own.pmodel, IxCC.Own.PVal.asArr] at hp
  list {ps ws} h := by
    cases lc with
    | none =>
      exact .val (IxCC.Own.Proof.den_erased H)
    | some nc =>
      rcases nc with ⟨nilC, consC⟩
      exact .list rfl (pdens_of_forall2_rev h)
  asList {p w xs} h hp := by
    cases lc with
    | none => simp [IxCC.Own.pmodel] at hp
    | some nc =>
      rcases nc with ⟨nilC, consC⟩
      cases h with
      | @val v _ hd =>
        obtain ⟨nilC', consC', fs, hlc', hfs, rfl⟩ := pmodel_asList_val hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hlc'
        obtain ⟨rfl, rfl⟩ := hlc'
        obtain ⟨ws, hws, hdens⟩ := asListAux_to_fir (H.size + 1) hfs hd
        exact ⟨ws, hws, forall2_val_of_dens_rev hdens⟩
      | arr _ => simp [IxCC.Own.pmodel, IxCC.Own.PVal.asList] at hp
      | @list nilC' consC' ps' ws' hlc' hps =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hlc'
        obtain ⟨rfl, rfl⟩ := hlc'
        simp only [IxCC.Own.pmodel, IxCC.Own.PVal.asList, Option.some.injEq] at hp
        subst hp
        exact ⟨ws', IxCC.Own.Proof.asList_ofList_fir nilC consC ws',
          forall2_of_pdens_rev hps⟩

private theorem fir_evalArr_of_own_evalArr {H H' : IxCC.Own.Heap false}
    {lc : Option (IxCC.Fir.CtorInfo × IxCC.Fir.CtorInfo)}
    {op : IxCC.Src.ArrOp} {vs : List RVal} {ws : List IxCC.Fir.Val} {rv : RVal}
    (hds : IxCC.Sem.Forall2 (IxCC.Own.Proof.Den H) vs ws)
    (heval : evalArr H op vs lc = .ok (rv, H')) :
    ∃ w, op.eval (IxCC.Fir.modelOf lc) ws = .ok w := by
  have hokP : ∃ p, op.eval (IxCC.Own.pmodel H lc) (vs.map .val) = .ok p := by
    unfold evalArr at heval
    cases h : op.eval (IxCC.Own.pmodel H lc) (vs.map .val) with
    | ok p => exact ⟨p, rfl⟩
    | timeout | resource _ | trap | stuck => simp [h] at heval
  obtain ⟨p, hp⟩ := hokP
  have href := IxCC.Src.ArrOp.eval_refines (modelRel_pden_backward (lc := lc) H) op
    (forall2_val_of_dens_rev (lc := lc) hds)
  rw [hp] at href
  rcases IxCC.Src.ArrOp.eval_cases (IxCC.Fir.modelOf lc) op ws with ⟨w, hw⟩ | hw | hw
  · exact ⟨w, hw⟩
  · rw [hw] at href; cases href
  · rw [hw] at href; cases href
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
    {st st' : PhysState} {φ φ' : Nat → Option Nat} {fl fl' : FreeLists}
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

/-- `Γ`- and `live`-independent variable correspondence between `Own.Plain` (`H`, `ρo`) and
lowered Mutable Aiur locals (`vm`, `locals`, `nextL`), tracking `(cellAddr, cellClass)` and
canonical constructors. -/
structure EnvRel {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo)
    (H : IxCC.Own.Heap false) (nextL : Nat) (ρo : IxCC.Own.Env)
    (vm : VarMap) (φ : Nat → Option Nat)
    (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass)
    (locals : MutEnvironment F Nat) : Prop where
  vmBound : ∀ p ∈ vm, ∃ n < nextL, p.2 = localName n
  vmTyped : ∀ p ∈ vm, ∃ mv, locals.find? (·.1 == p.2) = some (p.2, mv) ∧ mv.type = valTy
  locBound : ∀ x nm l, vm.lookup x = some nm → ρo.get? x = some (.loc l) → l < H.size
  varRel : ∀ x nm v, vm.lookup x = some nm → ρo.get? x = some v →
    (∀ l, v = .loc l → ∃ rc b, H.cell? l = some (.live rc .dyn b)) →
    ∃ pv mv, locals.find? (·.1 == nm) = some (nm, mv) ∧
      ValRel φ v pv ∧ EncVal ctors cellAddr cellClass pv mv ∧ PhysVal.canonicalCtor ctors pv

/-- Correspondence between active `Own.Plain` reset slots (`Γ.rset`, `slots`) and lowered
Mutable Aiur `OptCell` slot locals (`slotName s`), tracking `OptAddrLive cellAddr opt`
and size-class encoding `encOptCell cellAddr cellClass opt`. -/
def SlotEnvRel {F : Type} (Γ : Ctx) (slots : IxCC.Src.NatMap RVal)
    (φ : Nat → Option Nat) (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass)
    (locals : MutEnvironment F Nat) : Prop :=
  ∀ s cls u, Γ.rset.get? s = some (cls, u) →
    ∃ sv opt, slots.get? s = some sv ∧
      SlotRel φ sv opt ∧
      OptAddrLive cellAddr opt ∧
      locals.find? (·.1 == slotName s) = some (slotName s, encOptCell cellAddr cellClass opt)

/-- Soundness invariant for unpacked-field `LoadedMap` caching across `case` and hoisted `.proj`:
every entry `(z, key, fNames) ∈ loaded` binds fresh locals `< nextL` holding the encoded canonical
fields of the live heap cell currently referenced by `z` in `ρo`. -/
def LoadedRel {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo)
    (H : IxCC.Own.Heap false) (nextL : Nat) (ρo : IxCC.Own.Env)
    (loaded : LoadedMap) (φ : Nat → Option Nat)
    (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass)
    (locals : MutEnvironment F Nat) : Prop :=
  ∀ z key fNames, (z, key, fNames) ∈ loaded →
    (∀ fnm ∈ fNames, ∃ n < nextL, fnm = localName n) ∧
    ∃ l rc b pvs,
      l < H.size ∧
      ρo.get? z = some (.loc l) ∧
      H.cell? l = some (.live rc .dyn b) ∧
      b.ctor.key = key ∧
      b.fields.length = fNames.length ∧
      List.Forall₂ (ValRel φ) b.fields pvs ∧
      (∀ pv ∈ pvs, PhysVal.canonicalCtor ctors pv) ∧
      ∀ (i : Nat) (hi : i < fNames.length),
        ∃ mv, locals.find? (·.1 == fNames[i]'hi) = some (fNames[i]'hi, mv) ∧
          ∃ (hpv : i < pvs.length), EncVal ctors cellAddr cellClass (pvs[i]'hpv) mv

/-- Termination weight contributed by non-recursive `.inlined` join points currently in `jenv`. -/
private def inlinedJWeight : List JEntryL → List JEntry → Nat
  | .inlined _ _ _ _ :: js, eo :: jo => eo.body.size + inlinedJWeight js jo
  | _ :: js, _ :: jo => inlinedJWeight js jo
  | _, _ => 0

private theorem filterJenv_cons (ji : JEntryL) (rest : List JEntryL) (cap : List String) :
    filterJenv (ji :: rest) cap =
      (if ji.capNames.all (cap.contains ·) then ji else .dead ji.id) :: filterJenv rest cap :=
  rfl

/-- Pointwise restriction order between a join-point body's filtered `jenv_d` and the enclosing
`jenv_tail`: every live entry in `jenv_d` equals the corresponding entry in `jenv_tail`, while
filtered-out entries become `.dead _`. -/
private def JEnvSub : List JEntryL → List JEntryL → Prop
  | [], [] => True
  | .dead _ :: xs, _ :: ys => JEnvSub xs ys
  | .inlined j cs pns be :: xs, y :: ys => .inlined j cs pns be = y ∧ JEnvSub xs ys
  | .lifted j fnName cs pc :: xs, y :: ys => .lifted j fnName cs pc = y ∧ JEnvSub xs ys
  | _, _ => False

private theorem JEnvSub.filterJenv_self (jenv : List JEntryL) (cap : List String) :
    JEnvSub (filterJenv jenv cap) jenv := by
  induction jenv with
  | nil => trivial
  | cons ji rest ih =>
    rw [filterJenv_cons]
    by_cases hcond : ji.capNames.all (cap.contains ·) = true
    · simp only [hcond, ↓reduceIte]
      cases ji <;> simp [JEnvSub, ih]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ih

private theorem JEnvSub.filterJenv_right :
    ∀ {xs ys : List JEntryL} {cap : List String},
      JEnvSub xs ys →
      (∀ x ∈ xs, ∀ nm ∈ x.capNames, nm ∈ cap) →
      JEnvSub xs (filterJenv ys cap)
  | [], [], _, _, _ => trivial
  | [], _ :: _, _, h, _ => False.elim h
  | .dead _ :: _, [], _, h, _ => False.elim h
  | .inlined .. :: _, [], _, h, _ => False.elim h
  | .lifted .. :: _, [], _, h, _ => False.elim h
  | .dead _ :: xs, _ :: ys, cap, h, hcap => by
    rw [filterJenv_cons]
    exact JEnvSub.filterJenv_right h (fun x hx => hcap x (List.mem_cons_of_mem _ hx))
  | .inlined j cs pns be :: xs, y :: ys, cap, h, hcap => by
    obtain ⟨rfl, hrest⟩ := h
    have hall : (JEntryL.inlined j cs pns be).capNames.all (cap.contains ·) = true := by
      rw [List.all_eq_true]
      intro nm hnm
      exact List.contains_iff_mem.mpr (hcap _ List.mem_cons_self nm hnm)
    rw [filterJenv_cons, hall]
    simp only [↓reduceIte, JEnvSub, true_and]
    exact JEnvSub.filterJenv_right hrest (fun x hx => hcap x (List.mem_cons_of_mem _ hx))
  | .lifted j fnName cs pc :: xs, y :: ys, cap, h, hcap => by
    obtain ⟨rfl, hrest⟩ := h
    have hall : (JEntryL.lifted j fnName cs pc).capNames.all (cap.contains ·) = true := by
      rw [List.all_eq_true]
      intro nm hnm
      exact List.contains_iff_mem.mpr (hcap _ List.mem_cons_self nm hnm)
    rw [filterJenv_cons, hall]
    simp only [↓reduceIte, JEnvSub, true_and]
    exact JEnvSub.filterJenv_right hrest (fun x hx => hcap x (List.mem_cons_of_mem _ hx))

private theorem inlinedJWeight_le_of_JEnvSub {xs ys : List JEntryL} {jo : List JEntry}
    (h : JEnvSub xs ys) : inlinedJWeight xs jo ≤ inlinedJWeight ys jo := by
  induction jo generalizing xs ys with
  | nil =>
    have h0 : ∀ l, inlinedJWeight l [] = 0 := fun l => by
      cases l with
      | nil => rfl
      | cons x _ => cases x <;> rfl
    rw [h0, h0]
  | cons eo jo ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => exact Nat.le_refl _
      | cons _ _ => exact False.elim h
    | cons x xs =>
      cases ys with
      | nil => cases x <;> exact False.elim h
      | cons y ys =>
        cases x with
        | dead _ =>
          have hih := @ih xs ys h
          cases y <;> simp only [inlinedJWeight] <;> omega
        | inlined _ _ _ _ =>
          obtain ⟨rfl, hrest⟩ := h
          have hih := ih hrest
          simp only [inlinedJWeight]; omega
        | lifted _ _ _ _ =>
          obtain ⟨rfl, hrest⟩ := h
          have hih := ih hrest
          simp only [inlinedJWeight]; omega

/-- No local currently mapped by `vm` collides with the freshly allocated parameter names of any
enclosing `.inlined` join point in `jenv` (ensuring `bindLets` at `.jmp` never shadows an
argument variable while evaluating subsequent jump arguments). -/
private def VmAvoidsInlined (vm : VarMap) (jenv : List JEntryL) : Prop :=
  ∀ ji ∈ jenv, match ji with
    | .inlined _ _ pns _ => ∀ p ∈ vm, p.2 ∉ pns
    | _ => True

/-- Inductive correspondence between lowered join-point descriptors (`jenv`: `.dead`, `.inlined`,
and `.lifted`) and the runtime `Fir`/`Own.Plain` join-point stacks (`Jf`, `Jo`). Each active
entry records both its own filtered body environments (`vm_d`, `jenv_d`, closed under `capNames`)
and the enclosing stack tail `jenv_tail`. -/
inductive JEnvRel {F : Type} [NatCast F] (Fprog : IxCC.Fir.Program) (prog : MutProgram F)
    (fid : IxCC.Fir.FunId) :
    IxCC.Own.Heap false → (Nat → Option Nat) → (Nat → Nat) → (Nat → SizeClass) →
    Nat → MutEnvironment F Nat →
    List JEntryL → List IxCC.Fir.JEntry → List JEntry → Prop where
  | nil {H : IxCC.Own.Heap false} {φ : Nat → Option Nat}
      {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
      {nextL : Nat} {locals : MutEnvironment F Nat} :
      JEnvRel Fprog prog fid H φ cellAddr cellClass nextL locals [] [] []
  | consDead {H : IxCC.Own.Heap false} {φ : Nat → Option Nat}
      {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
      {nextL : Nat} {locals : MutEnvironment F Nat}
      {j : IxCC.Fir.JoinId} {jenv_tail : List JEntryL}
      {ef : IxCC.Fir.JEntry} {jf : List IxCC.Fir.JEntry}
      {eo : JEntry} {jo : List JEntry}
      (hid : j = eo.id)
      (hefId : ef.id = eo.id)
      (htail : JEnvRel Fprog prog fid H φ cellAddr cellClass nextL locals jenv_tail jf jo) :
      JEnvRel Fprog prog fid H φ cellAddr cellClass nextL locals
        (.dead j :: jenv_tail) (ef :: jf) (eo :: jo)
  | consInlined {H : IxCC.Own.Heap false} {φ : Nat → Option Nat}
      {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
      {nextL : Nat} {locals : MutEnvironment F Nat}
      {j : IxCC.Fir.JoinId} {capNames paramNames : List String} {bodyExpr : MutExpr Nat}
      {ef : IxCC.Fir.JEntry} {jf : List IxCC.Fir.JEntry}
      {eo : JEntry} {jo : List JEntry}
      {vm_d : VarMap} {jenv_d jenv_tail : List JEntryL} {nextL_d : Nat}
      {st1 st2 : LowerState}
      (hid : j = eo.id)
      (hefId : ef.id = eo.id)
      (hnotRecO : eo.isRec = false)
      (hnotRecF : ef.isRec = false)
      (hcapNodup : capNames.Nodup)
      (hcapBound : ∀ nm ∈ capNames, ∃ n < nextL_d, nm = localName n)
      (hvm_d_cap : ∀ p ∈ vm_d, p.2 ∈ capNames)
      (hjenv_d_cap : ∀ j' ∈ jenv_d, ∀ nm ∈ j'.capNames, nm ∈ capNames)
      (hparamNames : paramNames = (List.range eo.params.length).map (fun k => localName (nextL_d + k)))
      (hnext1 : st1.nextLocal = nextL_d + eo.params.length)
      (hbodyCode : codeE ⟨Fprog⟩ fid (bindVm vm_d eo.params paramNames) jenv_d [] [] eo.body st1 =
        .ok (bodyExpr, st2))
      (hlifted : ∀ func ∈ st2.lifted, prog.findFunction? func.name = some (func.map Nat.cast))
      (hnextEnd : nextL_d + eo.params.length ≤ nextL)
      (hvm_d_bound : ∀ p ∈ vm_d, ∃ n < nextL_d, p.2 = localName n)
      (hvm_d_avoids : VmAvoidsInlined vm_d jenv_d)
      (hjenv_d_bound : ∀ j' ∈ jenv_d, ∀ nm ∈ j'.capNames, ∃ n < nextL_d, nm = localName n)
      (henv_d : EnvRel Fprog.ctors H nextL_d eo.env vm_d φ cellAddr cellClass locals)
      (hcap_typed : ∀ nm ∈ capNames, ∃ mv, locals.find? (·.1 == nm) = some (nm, mv) ∧ mv.type = valTy)
      (hjenv_d : JEnvRel Fprog prog fid H φ cellAddr cellClass nextL_d locals jenv_d jf jo)
      (hsub_jenv : JEnvSub jenv_d jenv_tail)
      (htail : JEnvRel Fprog prog fid H φ cellAddr cellClass nextL locals jenv_tail jf jo) :
      JEnvRel Fprog prog fid H φ cellAddr cellClass nextL locals
        (.inlined j capNames paramNames bodyExpr :: jenv_tail) (ef :: jf) (eo :: jo)
  | consLifted {H : IxCC.Own.Heap false} {φ : Nat → Option Nat}
      {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
      {nextL : Nat} {locals : MutEnvironment F Nat}
      {j : IxCC.Fir.JoinId} {fnName : String} {capNames : List String} {paramCount : Nat}
      {ef : IxCC.Fir.JEntry} {jf : List IxCC.Fir.JEntry}
      {eo : JEntry} {jo : List JEntry}
      {vm_d : VarMap} {jenv_d jenv_tail : List JEntryL} {nextL_d : Nat}
      {paramNames : List String} {bodyExpr : MutExpr Nat} {st1 st2 : LowerState}
      (hid : j = eo.id)
      (hefId : ef.id = eo.id)
      (hparamLen : paramCount = eo.params.length)
      (hcapNodup : capNames.Nodup)
      (hcapBound : ∀ nm ∈ capNames, ∃ n < nextL_d, nm = localName n)
      (hvm_d_cap : ∀ p ∈ vm_d, p.2 ∈ capNames)
      (hjenv_d_cap : ∀ j' ∈ jenv_d, ∀ nm ∈ j'.capNames, nm ∈ capNames)
      (hfn : prog.findFunction? fnName = some (({
        name := fnName
        params := (flParamName, mutFreeListsTy) :: (capNames ++ paramNames).map (·, valTy)
        result := valTy
        body := bodyExpr
        isMutable := true } : MutFunction Nat).map Nat.cast))
      (hparamNames : paramNames = (List.range eo.params.length).map (fun k => localName (nextL_d + k)))
      (hnext1 : st1.nextLocal = nextL_d + eo.params.length)
      (hbodyCode : codeE ⟨Fprog⟩ fid (bindVm vm_d eo.params paramNames)
        (if eo.isRec then .lifted j fnName capNames paramCount :: jenv_d else jenv_d) [] [] eo.body st1 =
        .ok (bodyExpr, st2))
      (hlifted : ∀ func ∈ st2.lifted, prog.findFunction? func.name = some (func.map Nat.cast))
      (hnextLe : nextL_d ≤ nextL)
      (hvm_d_bound : ∀ p ∈ vm_d, ∃ n < nextL_d, p.2 = localName n)
      (hvm_d_avoids : VmAvoidsInlined vm_d jenv_d)
      (hjenv_d_bound : ∀ j' ∈ jenv_d, ∀ nm ∈ j'.capNames, ∃ n < nextL_d, nm = localName n)
      (henv_d : EnvRel Fprog.ctors H nextL_d eo.env vm_d φ cellAddr cellClass locals)
      (hcap_typed : ∀ nm ∈ capNames, ∃ mv, locals.find? (·.1 == nm) = some (nm, mv) ∧ mv.type = valTy)
      (hjenv_d : JEnvRel Fprog prog fid H φ cellAddr cellClass nextL_d locals jenv_d jf jo)
      (htail : JEnvRel Fprog prog fid H φ cellAddr cellClass nextL locals jenv_tail jf jo) :
      JEnvRel Fprog prog fid H φ cellAddr cellClass nextL locals
        (.lifted j fnName capNames paramCount :: jenv_tail) (ef :: jf) (eo :: jo)

private theorem JEnvRel.bound {F : Type} [NatCast F] {Fprog : IxCC.Fir.Program}
    {prog : MutProgram F} {fid : IxCC.Fir.FunId} {H : IxCC.Own.Heap false}
    {φ : Nat → Option Nat} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {nextL : Nat} {locals : MutEnvironment F Nat}
    {jenv : List JEntryL} {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    (h : JEnvRel Fprog prog fid H φ cellAddr cellClass nextL locals jenv Jf Jo) :
    ∀ ji ∈ jenv, ∀ nm ∈ ji.capNames, ∃ n < nextL, nm = localName n := by
  induction h with
  | nil => intro _ hm; cases hm
  | consDead _ _ _ ih =>
    intro j' hj' nm hnm
    rcases List.mem_cons.mp hj' with rfl | hjrest
    · simp [JEntryL.capNames] at hnm
    · exact ih j' hjrest nm hnm
  | @consInlined nextL _ _ capNames _ _ _ _ _ _ _ _ _ nextL_d _ _
      _ _ _ _ _ hcapB _ _ _ _ _ _ hnextEnd _ _ _ _ _ _ _ _ _ ih_tail =>
    intro j' hj' nm hnm
    rcases List.mem_cons.mp hj' with rfl | hjrest
    · obtain ⟨n, hn, hEq⟩ := hcapB nm hnm
      exact ⟨n, by omega, hEq⟩
    · exact ih_tail j' hjrest nm hnm
  | @consLifted nextL _ _ _ capNames _ _ _ _ _ _ _ _ nextL_d _ _ _ _
      _ _ _ _ hcapB _ _ _ _ _ _ _ hnextLe _ _ _ _ _ _ _ _ ih_tail =>
    intro j' hj' nm hnm
    rcases List.mem_cons.mp hj' with rfl | hjrest
    · obtain ⟨n, hn, hEq⟩ := hcapB nm hnm
      exact ⟨n, by omega, hEq⟩
    · exact ih_tail j' hjrest nm hnm

private theorem JEnvRel.inlined_bound {F : Type} [NatCast F] {Fprog : IxCC.Fir.Program}
    {prog : MutProgram F} {fid : IxCC.Fir.FunId} {H : IxCC.Own.Heap false}
    {φ : Nat → Option Nat} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {nextL : Nat} {locals : MutEnvironment F Nat}
    {jenv : List JEntryL} {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    (h : JEnvRel Fprog prog fid H φ cellAddr cellClass nextL locals jenv Jf Jo) :
    ∀ ji ∈ jenv, match ji with
      | .inlined _ _ pns _ => ∀ nm ∈ pns, ∃ n < nextL, nm = localName n
      | _ => True := by
  induction h with
  | nil => intro _ hm; cases hm
  | consDead _ _ _ ih =>
    intro j' hj'
    rcases List.mem_cons.mp hj' with rfl | hjrest
    · trivial
    · exact ih j' hjrest
  | @consInlined nextL _ _ _ paramNames _ _ _ eo _ _ _ _ nextL_d _ _
      _ _ _ _ _ _ _ _ hpn _ _ _ hnextEnd _ _ _ _ _ _ _ _ _ ih_tail =>
    intro j' hj'
    rcases List.mem_cons.mp hj' with rfl | hjrest
    · intro nm hnm
      rw [hpn, List.mem_map] at hnm
      obtain ⟨k, hk, rfl⟩ := hnm
      rw [List.mem_range] at hk
      exact ⟨nextL_d + k, by omega, rfl⟩
    · exact ih_tail j' hjrest
  | @consLifted nextL _ _ _ _ _ _ _ _ _ _ _ _ nextL_d _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih_tail =>
    intro j' hj'
    rcases List.mem_cons.mp hj' with rfl | hjrest
    · trivial
    · exact ih_tail j' hjrest

private theorem JEnvRel.cap_typed {F : Type} [NatCast F] {Fprog : IxCC.Fir.Program}
    {prog : MutProgram F} {fid : IxCC.Fir.FunId} {H : IxCC.Own.Heap false}
    {φ : Nat → Option Nat} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {nextL : Nat} {locals : MutEnvironment F Nat}
    {jenv : List JEntryL} {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    (h : JEnvRel Fprog prog fid H φ cellAddr cellClass nextL locals jenv Jf Jo) :
    ∀ ji ∈ jenv, ∀ nm ∈ ji.capNames,
      ∃ mv, locals.find? (·.1 == nm) = some (nm, mv) ∧ mv.type = valTy := by
  induction h with
  | nil => intro _ hm; cases hm
  | consDead _ _ _ ih =>
    intro j' hj' nm hnm
    rcases List.mem_cons.mp hj' with rfl | hjrest
    · simp [JEntryL.capNames] at hnm
    · exact ih j' hjrest nm hnm
  | consInlined _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcap_typed _ _ _ _ ih_tail =>
    intro j' hj' nm hnm
    rcases List.mem_cons.mp hj' with rfl | hjrest
    · exact hcap_typed nm hnm
    · exact ih_tail j' hjrest nm hnm
  | consLifted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcap_typed _ _ _ ih_tail =>
    intro j' hj' nm hnm
    rcases List.mem_cons.mp hj' with rfl | hjrest
    · exact hcap_typed nm hnm
    · exact ih_tail j' hjrest nm hnm

private theorem JEnvRel.bump_nextL {F : Type} [NatCast F] {Fprog : IxCC.Fir.Program}
    {prog : MutProgram F} {fid : IxCC.Fir.FunId} {H : IxCC.Own.Heap false}
    {φ : Nat → Option Nat} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {nextL nextL' : Nat}
    {locals : MutEnvironment F Nat} {jenv : List JEntryL}
    {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    (h : JEnvRel Fprog prog fid H φ cellAddr cellClass nextL locals jenv Jf Jo)
    (hle : nextL ≤ nextL') :
    JEnvRel Fprog prog fid H φ cellAddr cellClass nextL' locals jenv Jf Jo := by
  induction h with
  | nil => exact .nil
  | consDead hid hefId _ ih => exact .consDead hid hefId (ih hle)
  | consInlined hid hefId hnrO hnrF hcapNd hcapB hvmCap hjeCap hpn hn1 hbc hlft hnextEnd
      hvmB hvmA hjeB henv_d hcapT hjenv_d hsub _ _ ih_tail =>
    exact .consInlined hid hefId hnrO hnrF hcapNd hcapB hvmCap hjeCap hpn hn1 hbc hlft
      (Nat.le_trans hnextEnd hle) hvmB hvmA hjeB henv_d hcapT hjenv_d hsub (ih_tail hle)
  | consLifted hid hefId hpl hcapNd hcapB hvmCap hjeCap hfn hpn hn1 hbc hlft hnextLe
      hvmB hvmA hjeB henv_d hcapT hjenv_d _ _ ih_tail =>
    exact .consLifted hid hefId hpl hcapNd hcapB hvmCap hjeCap hfn hpn hn1 hbc hlft
      (Nat.le_trans hnextLe hle) hvmB hvmA hjeB henv_d hcapT hjenv_d (ih_tail hle)

private theorem JEnvRel.length_eq {F : Type} [NatCast F] {Fprog : IxCC.Fir.Program}
    {prog : MutProgram F} {fid : IxCC.Fir.FunId} {H : IxCC.Own.Heap false}
    {φ : Nat → Option Nat} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {nextL : Nat} {locals : MutEnvironment F Nat}
    {jenv : List JEntryL} {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    (h : JEnvRel Fprog prog fid H φ cellAddr cellClass nextL locals jenv Jf Jo) :
    Jf.length = Jo.length := by
  induction h with
  | nil => rfl
  | consDead _ _ _ ih => simp [ih]
  | consInlined _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih_tail => simp [ih_tail]
  | consLifted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih_tail => simp [ih_tail]

private theorem JEnvRel.lookup {F : Type} [NatCast F] {Fprog : IxCC.Fir.Program}
    {prog : MutProgram F} {fid : IxCC.Fir.FunId} {H : IxCC.Own.Heap false}
    {φ : Nat → Option Nat} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {nextL : Nat} {locals : MutEnvironment F Nat} {jenv : List JEntryL}
    {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    (hjenv : JEnvRel Fprog prog fid H φ cellAddr cellClass nextL locals jenv Jf Jo)
    {j : IxCC.Fir.JoinId} {ef : IxCC.Fir.JEntry} {restf : List IxCC.Fir.JEntry}
    (hlf : IxCC.Fir.lookupJ j Jf = some (ef, restf)) :
    (jenv.find? (·.id == j) = some (.dead j)) ∨
    (∃ (capNames paramNames : List String) (bodyExpr : MutExpr Nat)
        (eo : JEntry) (resto : List JEntry)
        (vm_d : VarMap) (jenv_d : List JEntryL) (nextL_d : Nat) (st1 st2 : LowerState),
      jenv.find? (·.id == j) = some (.inlined j capNames paramNames bodyExpr) ∧
      lookupJ j Jo = some (eo, resto) ∧
      ef.id = eo.id ∧
      eo.isRec = false ∧
      ef.isRec = false ∧
      paramNames = (List.range eo.params.length).map (fun k => localName (nextL_d + k)) ∧
      st1.nextLocal = nextL_d + eo.params.length ∧
      codeE ⟨Fprog⟩ fid (bindVm vm_d eo.params paramNames) jenv_d [] [] eo.body st1 =
        .ok (bodyExpr, st2) ∧
      (∀ func ∈ st2.lifted, prog.findFunction? func.name = some (func.map Nat.cast)) ∧
      nextL_d + eo.params.length ≤ nextL ∧
      (∀ p ∈ vm_d, ∃ n < nextL_d, p.2 = localName n) ∧
      VmAvoidsInlined vm_d jenv_d ∧
      (∀ j' ∈ jenv_d, ∀ nm ∈ j'.capNames, ∃ n < nextL_d, nm = localName n) ∧
      EnvRel Fprog.ctors H nextL_d eo.env vm_d φ cellAddr cellClass locals ∧
      JEnvRel Fprog prog fid H φ cellAddr cellClass nextL_d locals jenv_d restf resto ∧
      eo.body.size + inlinedJWeight jenv_d resto ≤ inlinedJWeight jenv Jo) ∨
    (∃ (fnName : String) (capNames : List String) (paramCount : Nat)
        (eo : JEntry) (resto : List JEntry)
        (vm_d : VarMap) (jenv_d : List JEntryL) (nextL_d : Nat)
        (paramNames : List String) (bodyExpr : MutExpr Nat) (st1 st2 : LowerState),
      jenv.find? (·.id == j) = some (.lifted j fnName capNames paramCount) ∧
      lookupJ j Jo = some (eo, resto) ∧
      j = eo.id ∧
      ef.id = eo.id ∧
      paramCount = eo.params.length ∧
      capNames.Nodup ∧
      (∀ nm ∈ capNames, ∃ n < nextL_d, nm = localName n) ∧
      (∀ p ∈ vm_d, p.2 ∈ capNames) ∧
      (∀ j' ∈ jenv_d, ∀ nm ∈ j'.capNames, nm ∈ capNames) ∧
      prog.findFunction? fnName = some (({
        name := fnName
        params := (flParamName, mutFreeListsTy) :: (capNames ++ paramNames).map (·, valTy)
        result := valTy
        body := bodyExpr
        isMutable := true } : MutFunction Nat).map Nat.cast) ∧
      paramNames = (List.range eo.params.length).map (fun k => localName (nextL_d + k)) ∧
      st1.nextLocal = nextL_d + eo.params.length ∧
      codeE ⟨Fprog⟩ fid (bindVm vm_d eo.params paramNames)
        (if eo.isRec then .lifted j fnName capNames paramCount :: jenv_d else jenv_d) [] [] eo.body st1 =
        .ok (bodyExpr, st2) ∧
      (∀ func ∈ st2.lifted, prog.findFunction? func.name = some (func.map Nat.cast)) ∧
      nextL_d ≤ nextL ∧
      (∀ p ∈ vm_d, ∃ n < nextL_d, p.2 = localName n) ∧
      VmAvoidsInlined vm_d jenv_d ∧
      (∀ j' ∈ jenv_d, ∀ nm ∈ j'.capNames, ∃ n < nextL_d, nm = localName n) ∧
      EnvRel Fprog.ctors H nextL_d eo.env vm_d φ cellAddr cellClass locals ∧
      (∀ nm ∈ capNames, ∃ mv, locals.find? (·.1 == nm) = some (nm, mv) ∧ mv.type = valTy) ∧
      JEnvRel Fprog prog fid H φ cellAddr cellClass nextL_d locals jenv_d restf resto) := by
  induction hjenv with
  | nil => simp [IxCC.Fir.lookupJ] at hlf
  | @consDead nextL _ j0 jenv_tail ef0 jf eo0 jo hid hefId _ ih =>
    by_cases he : ef0.id = j
    · have hj0 : j0 = j := by rw [hid, ← hefId, he]
      subst hj0
      exact Or.inl (by simp [JEntryL.id])
    · have heo0 : eo0.id ≠ j := by rw [← hefId]; exact he
      have hj0 : (j0 == j) = false := beq_false_of_ne (by rw [hid]; exact heo0)
      simp only [IxCC.Fir.lookupJ, he, ↓reduceIte] at hlf
      rcases ih hlf with hdead | hinl | hlift
      · exact Or.inl (by simp only [List.find?_cons, JEntryL.id, hj0]; exact hdead)
      · obtain ⟨cns, pns, be, eo', resto', vm_d', jenv_d', nextL_d', st1', st2',
          hfind', hlo', hefId', hnrO', hnrF', hpn', hn1', hbc', hlft',
          hnextEnd', hvmB', hvmA', hjeB', henv', htail', hw'⟩ := hinl
        exact Or.inr (Or.inl ⟨cns, pns, be, eo', resto', vm_d', jenv_d', nextL_d', st1', st2',
          by simp only [List.find?_cons, JEntryL.id, hj0]; exact hfind',
          by simp [lookupJ, heo0, hlo'],
          hefId', hnrO', hnrF', hpn', hn1', hbc', hlft',
          hnextEnd', hvmB', hvmA', hjeB', henv', htail', by simpa [inlinedJWeight] using hw'⟩)
      · obtain ⟨fn', cns', pc', eo', resto', vm_d', jenv_d', nextL_d', pns', be', st1', st2',
          hfind', hlo', hid', hefId', hpl', hcapNd', hcapB', hvmCap', hjeCap', hfn', hpn', hn1',
          hbc', hlft', hnextLe', hvmB', hvmA', hjeB', henv', hcapT', htail'⟩ := hlift
        exact Or.inr (Or.inr ⟨fn', cns', pc', eo', resto', vm_d', jenv_d', nextL_d', pns', be',
          st1', st2', by simp only [List.find?_cons, JEntryL.id, hj0]; exact hfind',
          by simp [lookupJ, heo0, hlo'],
          hid', hefId', hpl', hcapNd', hcapB', hvmCap', hjeCap', hfn', hpn', hn1', hbc', hlft',
          hnextLe', hvmB', hvmA', hjeB', henv', hcapT', htail'⟩)
  | @consInlined nextL _ j0 capNames paramNames bodyExpr ef0 jf eo0 jo vm_d jenv_d jenv_tail
      nextL_d st1 st2 hid hefId hnrO hnrF _ _ _ _ hpn hn1 hbc hlft hnextEnd
      hvmB hvmA hjeB henv_d _ hjenv_d hsub _ _ ih_tail =>
    by_cases he : ef0.id = j
    · have hj0 : j0 = j := by rw [hid, ← hefId, he]
      simp only [IxCC.Fir.lookupJ, he, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlf
      obtain ⟨rfl, rfl⟩ := hlf
      have heo0 : eo0.id = j := by rw [← hefId, he]
      subst hj0
      have hwLe := inlinedJWeight_le_of_JEnvSub (jo := jo) hsub
      exact Or.inr (Or.inl ⟨capNames, paramNames, bodyExpr, eo0, jo, vm_d, jenv_d, nextL_d,
        st1, st2, by simp [JEntryL.id], by simp [lookupJ, heo0], hefId, hnrO, hnrF,
        hpn, hn1, hbc, hlft, hnextEnd, hvmB, hvmA, hjeB, henv_d, hjenv_d,
        by simp only [inlinedJWeight]; omega⟩)
    · have heo0 : eo0.id ≠ j := by rw [← hefId]; exact he
      have hj0 : (j0 == j) = false := beq_false_of_ne (by rw [hid]; exact heo0)
      simp only [IxCC.Fir.lookupJ, he, ↓reduceIte] at hlf
      rcases ih_tail hlf with hdead | hinl | hlift
      · exact Or.inl (by simp only [List.find?_cons, JEntryL.id, hj0]; exact hdead)
      · obtain ⟨cns, pns, be, eo', resto', vm_d', jenv_d', nextL_d', st1', st2',
          hfind', hlo', hefId', hnrO', hnrF', hpn', hn1', hbc', hlft',
          hnextEnd', hvmB', hvmA', hjeB', henv', htail', hw'⟩ := hinl
        exact Or.inr (Or.inl ⟨cns, pns, be, eo', resto', vm_d', jenv_d', nextL_d', st1', st2',
          by simp only [List.find?_cons, JEntryL.id, hj0]; exact hfind',
          by simp [lookupJ, heo0, hlo'],
          hefId', hnrO', hnrF', hpn', hn1', hbc', hlft',
          hnextEnd', hvmB', hvmA', hjeB', henv', htail', by simp only [inlinedJWeight]; omega⟩)
      · obtain ⟨fn', cns', pc', eo', resto', vm_d', jenv_d', nextL_d', pns', be', st1', st2',
          hfind', hlo', hid', hefId', hpl', hcapNd', hcapB', hvmCap', hjeCap', hfn', hpn', hn1',
          hbc', hlft', hnextLe', hvmB', hvmA', hjeB', henv', hcapT', htail'⟩ := hlift
        exact Or.inr (Or.inr ⟨fn', cns', pc', eo', resto', vm_d', jenv_d', nextL_d', pns', be',
          st1', st2', by simp only [List.find?_cons, JEntryL.id, hj0]; exact hfind',
          by simp [lookupJ, heo0, hlo'],
          hid', hefId', hpl', hcapNd', hcapB', hvmCap', hjeCap', hfn', hpn', hn1', hbc', hlft',
          hnextLe', hvmB', hvmA', hjeB', henv', hcapT', htail'⟩)
  | @consLifted nextL _ j0 fnName capNames paramCount ef0 jf eo0 jo vm_d jenv_d jenv_tail nextL_d
      paramNames bodyExpr st1 st2
      hid hefId hpl hcapNd hcapB hvmCap hjeCap hfn hpn hn1 hbc hlft hnextLe
      hvmB hvmA hjeB henv_d hcapT hjenv_d _ _ ih_tail =>
    by_cases he : ef0.id = j
    · have hj0 : j0 = j := by rw [hid, ← hefId, he]
      simp only [IxCC.Fir.lookupJ, he, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlf
      obtain ⟨rfl, rfl⟩ := hlf
      have heo0 : eo0.id = j := by rw [← hefId, he]
      subst hj0
      exact Or.inr (Or.inr ⟨fnName, capNames, paramCount, eo0, jo, vm_d, jenv_d, nextL_d,
        paramNames, bodyExpr, st1, st2, by simp [JEntryL.id], by simp [lookupJ, heo0],
        hid, hefId, hpl, hcapNd, hcapB, hvmCap, hjeCap, hfn, hpn, hn1, hbc, hlft, hnextLe,
        hvmB, hvmA, hjeB, henv_d, hcapT, hjenv_d⟩)
    · have heo0 : eo0.id ≠ j := by rw [← hefId]; exact he
      have hj0 : (j0 == j) = false := beq_false_of_ne (by rw [hid]; exact heo0)
      simp only [IxCC.Fir.lookupJ, he, ↓reduceIte] at hlf
      rcases ih_tail hlf with hdead | hinl | hlift
      · exact Or.inl (by simp only [List.find?_cons, JEntryL.id, hj0]; exact hdead)
      · obtain ⟨cns, pns, be, eo', resto', vm_d', jenv_d', nextL_d', st1', st2',
          hfind', hlo', hefId', hnrO', hnrF', hpn', hn1', hbc', hlft',
          hnextEnd', hvmB', hvmA', hjeB', henv', htail', hw'⟩ := hinl
        exact Or.inr (Or.inl ⟨cns, pns, be, eo', resto', vm_d', jenv_d', nextL_d', st1', st2',
          by simp only [List.find?_cons, JEntryL.id, hj0]; exact hfind',
          by simp [lookupJ, heo0, hlo'],
          hefId', hnrO', hnrF', hpn', hn1', hbc', hlft',
          hnextEnd', hvmB', hvmA', hjeB', henv', htail', by simpa [inlinedJWeight] using hw'⟩)
      · obtain ⟨fn', cns', pc', eo', resto', vm_d', jenv_d', nextL_d', pns', be', st1', st2',
          hfind', hlo', hid', hefId', hpl', hcapNd', hcapB', hvmCap', hjeCap', hfn', hpn', hn1',
          hbc', hlft', hnextLe', hvmB', hvmA', hjeB', henv', hcapT', htail'⟩ := hlift
        exact Or.inr (Or.inr ⟨fn', cns', pc', eo', resto', vm_d', jenv_d', nextL_d', pns', be',
          st1', st2', by simp only [List.find?_cons, JEntryL.id, hj0]; exact hfind',
          by simp [lookupJ, heo0, hlo'],
          hid', hefId', hpl', hcapNd', hcapB', hvmCap', hjeCap', hfn', hpn', hn1', hbc', hlft',
          hnextLe', hvmB', hvmA', hjeB', henv', hcapT', htail'⟩)

/-! ### `EnvRel`, `SlotEnvRel`, `VmAvoidsInlined`, and `JEnvRel` Maintenance Helpers -/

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

private theorem lookup_zip_reverse_append_getElem {F : Type}
    {rest : MutEnvironment F Nat} :
    ∀ {ks : List String} {vs : List (MutSourceValue F)},
      ks.Nodup → (hlen : vs.length = ks.length) → ∀ (j : Nat) (hj : j < ks.length),
      ((ks.zip vs).reverse ++ rest).find? (·.1 == ks[j]) = some (ks[j], vs[j]'(hlen.symm ▸ hj))
  | [], [], _, _, _, hj => by simp at hj
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | k :: ks, v :: vs, hnd, hlen, j, hj => by
    rw [List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    cases j with
    | zero =>
      have hnotMem : ∀ q ∈ (ks.zip vs).reverse, q.1 ≠ k := by
        intro q hq he
        have hm := (List.of_mem_zip (List.mem_reverse.mp hq)).1
        exact hnd.1 (he ▸ hm)
      simp only [List.getElem_cons_zero]
      rw [find?_append_of_not_mem hnotMem]
      simp
    | succ j =>
      have hj' : j < ks.length := by simpa using hj
      have hlen' : vs.length = ks.length := by simpa using hlen
      simpa using lookup_zip_reverse_append_getElem (rest := (k, v) :: rest) hnd.2 hlen' j hj'

private theorem VmAvoidsInlined.cons_fresh {vm : VarMap} {jenv : List JEntryL}
    {nextL : Nat} {x : IxCC.Fir.Var}
    (hav : VmAvoidsInlined vm jenv)
    (hinlB : ∀ ji ∈ jenv, match ji with
      | .inlined _ _ pns _ => ∀ nm ∈ pns, ∃ n < nextL, nm = localName n
      | _ => True) :
    VmAvoidsInlined ((x, localName nextL) :: vm) jenv := by
  intro ji hji
  have h1 := hav ji hji
  have h2 := hinlB ji hji
  cases ji with
  | dead _ | lifted _ _ _ _ => trivial
  | inlined _ _ pns _ =>
    intro p hp hmem
    rcases List.mem_cons.mp hp with rfl | hp'
    · obtain ⟨n, hn, hEq⟩ := h2 (localName nextL) hmem
      have := localName_inj hEq
      omega
    · exact h1 p hp' hmem

private theorem VmAvoidsInlined.bindVm_fresh {vm : VarMap} {jenv : List JEntryL}
    {nextL : Nat} {ps : List IxCC.Fir.Var} {nms : List String}
    (hav : VmAvoidsInlined vm jenv)
    (hinlB : ∀ ji ∈ jenv, match ji with
      | .inlined _ _ pns _ => ∀ nm ∈ pns, ∃ n < nextL, nm = localName n
      | _ => True)
    (hnms : ∀ nm ∈ nms, ∃ n ≥ nextL, nm = localName n) :
    VmAvoidsInlined (bindVm vm ps nms) jenv := by
  intro ji hji
  have h1 := hav ji hji
  have h2 := hinlB ji hji
  cases ji with
  | dead _ | lifted _ _ _ _ => trivial
  | inlined _ _ pns _ =>
    intro p hp hmem
    rcases bindVm_mem vm ps nms p hp with hvm | hnm
    · exact h1 p hvm hmem
    · obtain ⟨m, hm, hEq1⟩ := hnms p.2 hnm
      obtain ⟨n, hn, hEq2⟩ := h2 p.2 hmem
      have := localName_inj (hEq1.symm.trans hEq2)
      omega

private theorem VmAvoidsInlined.filter {vm : VarMap} {jenv : List JEntryL}
    {capNames : List String}
    (h : VmAvoidsInlined vm jenv) :
    VmAvoidsInlined (filterVm vm capNames) (filterJenv jenv capNames) := by
  intro ji hji
  simp only [filterJenv, List.mem_map] at hji
  obtain ⟨ji₀, hji₀, rfl⟩ := hji
  by_cases hcond : ji₀.capNames.all (capNames.contains ·) = true
  · simp only [hcond, ↓reduceIte]
    have h0 := h ji₀ hji₀
    cases ji₀ with
    | dead _ | lifted _ _ _ _ => trivial
    | inlined _ _ pns _ =>
      intro p hp
      exact h0 p (filterVm_mem hp).1
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]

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
    {vm : VarMap} {φ : Nat → Option Nat}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {locals : MutEnvironment F Nat}
    (host : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    (henv : EnvRel ctors H nextL ρo vm φ cellAddr cellClass locals) :
    ∀ x nm v, vm.lookup x = some nm → Γ.avail x = true → ρo.get? x = some v →
      ∃ pv mv, locals.find? (·.1 == nm) = some (nm, mv) ∧
        ValRel φ v pv ∧ EncVal ctors cellAddr cellClass pv mv ∧ PhysVal.canonicalCtor ctors pv := by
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
        | free _ _ => cases h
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
    {vm : VarMap} {φ : Nat → Option Nat}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {locals : MutEnvironment F Nat}
    (h : EnvRel ctors H nextL ρo vm φ cellAddr cellClass locals) (hle : nextL ≤ nextL') :
    EnvRel ctors H nextL' ρo vm φ cellAddr cellClass locals where
  vmBound := fun p hp =>
    let ⟨n, hn, hEq⟩ := h.vmBound p hp
    ⟨n, Nat.lt_of_lt_of_le hn hle, hEq⟩
  vmTyped := h.vmTyped
  locBound := h.locBound
  varRel := h.varRel

private theorem EnvRel.of_filterVm {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {H : IxCC.Own.Heap false} {nextL : Nat} {ρo : IxCC.Own.Env}
    {vm : VarMap} {φ : Nat → Option Nat}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {locals : MutEnvironment F Nat}
    (h : EnvRel ctors H nextL ρo vm φ cellAddr cellClass locals)
    (capNames : List String) :
    EnvRel ctors H nextL ρo (filterVm vm capNames) φ cellAddr cellClass locals where
  vmBound := fun p hp => h.vmBound p (filterVm_mem hp).1
  vmTyped := fun p hp => h.vmTyped p (filterVm_mem hp).1
  locBound := fun x nm l hlu hv => h.locBound x nm l (filterVm_lookup hlu).1 hv
  varRel := fun x nm v hlu hv hcl => h.varRel x nm v (filterVm_lookup hlu).1 hv hcl

private theorem EnvRel.congr_locals {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {H : IxCC.Own.Heap false} {nextL : Nat} {ρo : IxCC.Own.Env}
    {vm : VarMap} {φ : Nat → Option Nat}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {locals locals' : MutEnvironment F Nat}
    (h : EnvRel ctors H nextL ρo vm φ cellAddr cellClass locals)
    (hagree : ∀ n < nextL, locals'.find? (·.1 == localName n) = locals.find? (·.1 == localName n)) :
    EnvRel ctors H nextL ρo vm φ cellAddr cellClass locals' where
  vmBound := h.vmBound
  vmTyped := fun p hp => by
    obtain ⟨n, hn, hEq⟩ := h.vmBound p hp
    obtain ⟨mv, hlu, hty⟩ := h.vmTyped p hp
    exact ⟨mv, by rw [hEq, hagree n hn, ← hEq]; exact hlu, hty⟩
  locBound := h.locBound
  varRel := fun x nm v hvm hv hcl => by
    obtain ⟨pv, mv, hlu, hvr, henc, hcan⟩ := h.varRel x nm v hvm hv hcl
    obtain ⟨n, hn, hEq⟩ := h.vmBound (x, nm) (lookup_mem hvm)
    dsimp only at hEq
    exact ⟨pv, mv, by rw [hEq, hagree n hn, ← hEq]; exact hlu, hvr, henc, hcan⟩

private theorem EnvRel.congr_locals_of_mem {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {H : IxCC.Own.Heap false} {nextL : Nat} {ρo : IxCC.Own.Env}
    {vm : VarMap} {φ : Nat → Option Nat}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {locals locals' : MutEnvironment F Nat}
    (h : EnvRel ctors H nextL ρo vm φ cellAddr cellClass locals)
    (hagree : ∀ p ∈ vm, locals'.find? (·.1 == p.2) = locals.find? (·.1 == p.2)) :
    EnvRel ctors H nextL ρo vm φ cellAddr cellClass locals' where
  vmBound := h.vmBound
  vmTyped := fun p hp => by
    obtain ⟨mv, hlu, hty⟩ := h.vmTyped p hp
    exact ⟨mv, by rw [hagree p hp]; exact hlu, hty⟩
  locBound := h.locBound
  varRel := fun x nm v hvm hv hcl => by
    obtain ⟨pv, mv, hlu, hvr, henc, hcan⟩ := h.varRel x nm v hvm hv hcl
    exact ⟨pv, mv, by rw [hagree (x, nm) (lookup_mem hvm)]; exact hlu, hvr, henc, hcan⟩

private theorem EnvRel.extend_locals_fresh {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {H : IxCC.Own.Heap false} {nextL : Nat} {ρo : IxCC.Own.Env}
    {vm : VarMap} {φ : Nat → Option Nat}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {locals : MutEnvironment F Nat}
    (h : EnvRel ctors H nextL ρo vm φ cellAddr cellClass locals)
    {nmNew : String} {mvNew : MutSourceValue F}
    (hf : ∀ n < nextL, nmNew ≠ localName n) :
    EnvRel ctors H nextL ρo vm φ cellAddr cellClass ((nmNew, mvNew) :: locals) :=
  h.congr_locals fun n hn => by simp [beq_false_of_ne (hf n hn)]

private theorem EnvRel.transport {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {H H' : IxCC.Own.Heap false} {st' : PhysState} {fl' : FreeLists}
    {nextL : Nat} {ρo : IxCC.Own.Env}
    {vm : VarMap} {φ φ' : Nat → Option Nat}
    {cellAddr cellAddr' : Nat → Nat} {cellClass cellClass' : Nat → SizeClass}
    {locals : MutEnvironment F Nat}
    (h : EnvRel ctors H nextL ρo vm φ cellAddr cellClass locals)
    (hsim' : SimHeap H' st' φ' fl')
    (hnr : HeapNoResurrect H H')
    (hsub : AddrSubmap H φ φ')
    (hext : CellAddrExtends cellAddr cellClass cellAddr' cellClass') :
    EnvRel ctors H' nextL ρo vm φ' cellAddr' cellClass' locals where
  vmBound := h.vmBound
  vmTyped := h.vmTyped
  locBound := fun x nm l hvm hv => Nat.lt_of_lt_of_le (h.locBound x nm l hvm hv) hnr.1
  varRel := fun x nm v hvm hv hcl' => by
    cases v with
    | lit _ | ctor0 _ | erased =>
      obtain ⟨pv, mv, hlu, hvr, henc, hcan⟩ := h.varRel x nm _ hvm hv (fun _ hc => by cases hc)
      have hpv : pv = .imm _ := hvr.imm_eq rfl
      subst hpv
      exact ⟨.imm _, mv, hlu, rfl, henc.mono hext, hcan⟩
    | loc l =>
      have hlt : l < H.size := h.locBound x nm l hvm hv
      obtain ⟨rc', b', hcl'l⟩ := hcl' l rfl
      obtain ⟨rc, b, hcll⟩ := hnr.2 l rc' b' hlt hcl'l
      obtain ⟨pv, mv, hlu, hvr, henc, hcan⟩ :=
        h.varRel x nm (.loc l) hvm hv (fun _ he => by cases he; exact ⟨rc, b, hcll⟩)
      obtain ⟨a, rfl, hφl⟩ := ValRel.loc_iff.mp hvr
      obtain ⟨a', _, hφ'l, _, _, _⟩ := hsim'.live_mapped l rc' b' hcl'l
      have heq := hsub l a' hlt hφ'l
      rw [hφl] at heq; cases heq
      exact ⟨.ptr a, mv, hlu, hφ'l, henc.mono hext, hcan⟩

private theorem EnvRel.bind_fresh {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {H : IxCC.Own.Heap false} {nextL : Nat} {ρo : IxCC.Own.Env}
    {vm : VarMap} {φ : Nat → Option Nat}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {locals : MutEnvironment F Nat}
    (h : EnvRel ctors H nextL ρo vm φ cellAddr cellClass locals)
    {x : IxCC.Fir.Var} {v : RVal} {pv : PhysVal} {mv : MutSourceValue F}
    (hvBound : ∀ l, v = .loc l → l < H.size)
    (hvrel : ValRel φ v pv) (henc : EncVal ctors cellAddr cellClass pv mv)
    (hcan : PhysVal.canonicalCtor ctors pv) :
    EnvRel ctors H (nextL + 1) (ρo.insert x v)
      ((x, localName nextL) :: vm) φ cellAddr cellClass ((localName nextL, mv) :: locals) := by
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
          exact ⟨pv, mv, by simp, hvrel, henc, hcan⟩
        · rw [IxCC.Src.NatMap.get?_insert_ne _ _ hyx] at hu
          simp only [List.lookup, beq_false_of_ne hyx] at hvm
          obtain ⟨pu, mvu, hlu, hvr, hencU, hcanU⟩ := h.varRel y nm u hvm hu hcl
          have hneNm := hneOld (y, nm) (lookup_mem hvm)
          exact ⟨pu, mvu, by simp [beq_false_of_ne hneNm, hlu], hvr, hencU, hcanU⟩ }

private theorem EnvRel.bind_params {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {H : IxCC.Own.Heap false} {st : PhysState} {φ : Nat → Option Nat} {fl : FreeLists}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    (hsim : SimHeap H st φ fl)
    {nextL : Nat} {ρo : IxCC.Own.Env} {vm : VarMap} {locals : MutEnvironment F Nat}
    (h : EnvRel ctors H nextL ρo vm φ cellAddr cellClass locals)
    {ps : List IxCC.Fir.Var} {vs : List RVal} {pvs : List PhysVal} {argVals : List (MutSourceValue F)}
    (hlen : vs.length = ps.length)
    (hvrs : List.Forall₂ (ValRel φ) vs pvs)
    (hencs : List.Forall₂ (EncVal ctors cellAddr cellClass) pvs argVals)
    (hcans : ∀ pv ∈ pvs, PhysVal.canonicalCtor ctors pv)
    (hargLoc : ∀ k (hk : k < ps.length),
      locals.find? (·.1 == localName (nextL + k)) =
        some (localName (nextL + k), argVals[k]'(hencs.length_eq.symm.trans (hvrs.length_eq.symm.trans hlen) ▸ hk))) :
    EnvRel ctors H (nextL + ps.length) (IxCC.Own.bindAll ρo ps vs)
      (bindVm vm ps ((List.range ps.length).map fun k => localName (nextL + k)))
      φ cellAddr cellClass locals := by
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
        have hcan0 : PhysVal.canonicalCtor ctors pv0 := hcans pv0 List.mem_cons_self
        have hstep : EnvRel ctors H (nextL + 1) (ρo.insert p v0) ((p, localName nextL) :: vm)
            φ cellAddr cellClass locals :=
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
                exact ⟨pv0, mv0, hlu0, hvr0, henc0, hcan0⟩
              · rw [IxCC.Src.NatMap.get?_insert_ne _ _ hyp] at hu
                simp only [List.lookup, beq_false_of_ne hyp] at hvm
                exact h.varRel y nm u hvm hu hcl }
        have hih := ih hstep (by simpa using hlen) hvrs' hencs'
          (fun pv hpv => hcans pv (List.mem_cons_of_mem pv0 hpv)) fun k hk => by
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
    {H H' : IxCC.Own.Heap false} {st' : PhysState} {fl' : FreeLists}
    {φ φ' : Nat → Option Nat}
    {cellAddr cellAddr' : Nat → Nat} {cellClass cellClass' : Nat → SizeClass}
    {nextL : Nat} {locals : MutEnvironment F Nat}
    {jenv : List JEntryL} {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    (h : JEnvRel Fprog prog fid H φ cellAddr cellClass nextL locals jenv Jf Jo)
    (hsim' : SimHeap H' st' φ' fl')
    (hnr : HeapNoResurrect H H')
    (hsub : AddrSubmap H φ φ')
    (hext : CellAddrExtends cellAddr cellClass cellAddr' cellClass') :
    JEnvRel Fprog prog fid H' φ' cellAddr' cellClass' nextL locals jenv Jf Jo := by
  induction h with
  | nil => exact .nil
  | consDead hid hefId _ ih => exact .consDead hid hefId ih
  | consInlined hid hefId hnrO hnrF hcapNd hcapB hvmCap hjeCap hpn hn1 hbc hlft hnextEnd
      hvmB hvmA hjeB henv_d hcapT _ hsubJ _ ih_body ih_tail =>
    exact .consInlined hid hefId hnrO hnrF hcapNd hcapB hvmCap hjeCap hpn hn1 hbc hlft hnextEnd
      hvmB hvmA hjeB (henv_d.transport hsim' hnr hsub hext) hcapT ih_body hsubJ ih_tail
  | consLifted hid hefId hpl hcapNd hcapB hvmCap hjeCap hfn hpn hn1 hbc hlft hnextLe
      hvmB hvmA hjeB henv_d hcapT _ _ ih_body ih_tail =>
    exact .consLifted hid hefId hpl hcapNd hcapB hvmCap hjeCap hfn hpn hn1 hbc hlft hnextLe
      hvmB hvmA hjeB (henv_d.transport hsim' hnr hsub hext) hcapT ih_body ih_tail

private theorem JEnvRel.congr_locals {F : Type} [NatCast F] {Fprog : IxCC.Fir.Program}
    {prog : MutProgram F} {fid : IxCC.Fir.FunId} {H : IxCC.Own.Heap false}
    {φ : Nat → Option Nat} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {nextL : Nat} {locals locals' : MutEnvironment F Nat}
    {jenv : List JEntryL} {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    (h : JEnvRel Fprog prog fid H φ cellAddr cellClass nextL locals jenv Jf Jo)
    (hagree : ∀ ji ∈ jenv, ∀ nm ∈ ji.capNames,
      locals'.find? (·.1 == nm) = locals.find? (·.1 == nm)) :
    JEnvRel Fprog prog fid H φ cellAddr cellClass nextL locals' jenv Jf Jo := by
  induction h with
  | nil => exact .nil
  | consDead hid hefId _ ih =>
    exact .consDead hid hefId
      (ih fun j' hj' nm hnm => hagree j' (List.mem_cons_of_mem _ hj') nm hnm)
  | @consInlined _ locals0 j0 capNames pns be _ _ _ _ vm_d jenv_d _ _ _ _
      hid hefId hnrO hnrF hcapNd hcapB hvmCap hjeCap hpn hn1 hbc hlft hnextEnd
      hvmB hvmA hjeB henv_d hcapT _ hsubJ _ ih_body ih_tail =>
    have hvmAgree : ∀ p ∈ vm_d, locals'.find? (·.1 == p.2) = locals0.find? (·.1 == p.2) :=
      fun p hp => hagree (.inlined j0 capNames pns be) List.mem_cons_self p.2 (hvmCap p hp)
    have hbodyAgree : ∀ j' ∈ jenv_d, ∀ nm ∈ j'.capNames,
        locals'.find? (·.1 == nm) = locals0.find? (·.1 == nm) :=
      fun j' hj' nm hnm =>
        hagree (.inlined j0 capNames pns be) List.mem_cons_self nm (hjeCap j' hj' nm hnm)
    refine .consInlined hid hefId hnrO hnrF hcapNd hcapB hvmCap hjeCap hpn hn1 hbc hlft hnextEnd
      hvmB hvmA hjeB (henv_d.congr_locals_of_mem hvmAgree) ?_ (ih_body hbodyAgree) hsubJ
      (ih_tail fun j' hj' nm hnm => hagree j' (List.mem_cons_of_mem _ hj') nm hnm)
    intro nm hnm
    rw [hagree (.inlined j0 capNames pns be) List.mem_cons_self nm hnm]
    exact hcapT nm hnm
  | @consLifted _ locals0 j0 fnName capNames pc _ _ _ _ vm_d jenv_d _ _ _ _ _ _
      hid hefId hpl hcapNd hcapB hvmCap hjeCap hfn hpn hn1 hbc hlft hnextLe
      hvmB hvmA hjeB henv_d hcapT _ _ ih_body ih_tail =>
    have hvmAgree : ∀ p ∈ vm_d, locals'.find? (·.1 == p.2) = locals0.find? (·.1 == p.2) :=
      fun p hp => hagree (.lifted j0 fnName capNames pc) List.mem_cons_self p.2 (hvmCap p hp)
    have hbodyAgree : ∀ j' ∈ jenv_d, ∀ nm ∈ j'.capNames,
        locals'.find? (·.1 == nm) = locals0.find? (·.1 == nm) :=
      fun j' hj' nm hnm =>
        hagree (.lifted j0 fnName capNames pc) List.mem_cons_self nm (hjeCap j' hj' nm hnm)
    refine .consLifted hid hefId hpl hcapNd hcapB hvmCap hjeCap hfn hpn hn1 hbc hlft hnextLe
      hvmB hvmA hjeB (henv_d.congr_locals_of_mem hvmAgree) ?_ (ih_body hbodyAgree)
      (ih_tail fun j' hj' nm hnm => hagree j' (List.mem_cons_of_mem _ hj') nm hnm)
    intro nm hnm
    rw [hagree (.lifted j0 fnName capNames pc) List.mem_cons_self nm hnm]
    exact hcapT nm hnm

private theorem JEnvRel.of_filterJenv {F : Type} [NatCast F] {Fprog : IxCC.Fir.Program}
    {prog : MutProgram F} {fid : IxCC.Fir.FunId} {H : IxCC.Own.Heap false}
    {φ : Nat → Option Nat} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {nextL : Nat} {locals : MutEnvironment F Nat}
    {jenv : List JEntryL} {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    (h : JEnvRel Fprog prog fid H φ cellAddr cellClass nextL locals jenv Jf Jo)
    (cap : List String) :
    JEnvRel Fprog prog fid H φ cellAddr cellClass nextL locals (filterJenv jenv cap) Jf Jo := by
  induction h with
  | nil => exact .nil
  | consDead hid hefId _ ih =>
    rw [filterJenv_cons]
    simp only [JEntryL.capNames, List.all_nil, ↓reduceIte]
    exact .consDead hid hefId ih
  | @consInlined _ _ j0 capNames pns be _ _ _ _ _ jenv_d _ _ _ _
      hid hefId hnrO hnrF hcapNd hcapB hvmCap hjeCap hpn hn1 hbc hlft hnextEnd
      hvmB hvmA hjeB henv_d hcapT hjenv_d hsub _ _ ih_tail =>
    rw [filterJenv_cons]
    by_cases hall : capNames.all (cap.contains ·) = true
    · simp only [JEntryL.capNames, hall, ↓reduceIte]
      have hsub' : JEnvSub jenv_d (filterJenv _ cap) :=
        hsub.filterJenv_right fun j' hj' nm hnm =>
          List.contains_iff_mem.mp (List.all_eq_true.mp hall nm (hjeCap j' hj' nm hnm))
      exact .consInlined hid hefId hnrO hnrF hcapNd hcapB hvmCap hjeCap hpn hn1 hbc hlft
        hnextEnd hvmB hvmA hjeB henv_d hcapT hjenv_d hsub' ih_tail
    · simp only [JEntryL.capNames, JEntryL.id, hall, Bool.false_eq_true, ↓reduceIte]
      exact .consDead hid hefId ih_tail
  | @consLifted _ _ j0 fnName capNames pc _ _ _ _ _ _ _ _ _ _ _ _
      hid hefId hpl hcapNd hcapB hvmCap hjeCap hfn hpn hn1 hbc hlft hnextLe
      hvmB hvmA hjeB henv_d hcapT hjenv_d _ _ ih_tail =>
    rw [filterJenv_cons]
    by_cases hall : capNames.all (cap.contains ·) = true
    · simp only [JEntryL.capNames, hall, ↓reduceIte]
      exact .consLifted hid hefId hpl hcapNd hcapB hvmCap hjeCap hfn hpn hn1 hbc hlft
        hnextLe hvmB hvmA hjeB henv_d hcapT hjenv_d ih_tail
    · simp only [JEntryL.capNames, JEntryL.id, hall, Bool.false_eq_true, ↓reduceIte]
      exact .consDead hid hefId ih_tail

private theorem JEnvRel.extend_locals_fresh {F : Type} [NatCast F] {Fprog : IxCC.Fir.Program}
    {prog : MutProgram F} {fid : IxCC.Fir.FunId} {H : IxCC.Own.Heap false}
    {φ : Nat → Option Nat} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {nextL : Nat} {locals : MutEnvironment F Nat}
    {jenv : List JEntryL} {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    (h : JEnvRel Fprog prog fid H φ cellAddr cellClass nextL locals jenv Jf Jo)
    {nmNew : String} {mvNew : MutSourceValue F}
    (hf : ∀ n < nextL, nmNew ≠ localName n) :
    JEnvRel Fprog prog fid H φ cellAddr cellClass nextL ((nmNew, mvNew) :: locals) jenv Jf Jo := by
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
    {φ : Nat → Option Nat} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {locals : MutEnvironment F Nat}
    (host : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq ctors K priv .leaf [] jUniqs strictCtor0 duns retDun jDuns) :
    SlotEnvRel Γ .leaf φ cellAddr cellClass locals := by
  intro s cls u hrs
  obtain ⟨sv, hsv, _⟩ := host.rsetOk s cls u hrs
  simp [IxCC.Src.NatMap.get?] at hsv

private theorem SlotEnvRel.congr_locals {F : Type} {Γ : Ctx}
    {slots : IxCC.Src.NatMap RVal} {φ : Nat → Option Nat}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {locals locals' : MutEnvironment F Nat}
    (h : SlotEnvRel Γ slots φ cellAddr cellClass locals)
    (hagree : ∀ s, locals'.find? (·.1 == slotName s) = locals.find? (·.1 == slotName s)) :
    SlotEnvRel Γ slots φ cellAddr cellClass locals' := by
  intro s cls u hrs
  obtain ⟨sv, opt, hsv, hsr, hlive, hlu⟩ := h s cls u hrs
  exact ⟨sv, opt, hsv, hsr, hlive, by rw [hagree s]; exact hlu⟩

private theorem SlotEnvRel.extend_locals_nonSlot {F : Type} {Γ : Ctx}
    {slots : IxCC.Src.NatMap RVal} {φ : Nat → Option Nat}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {locals : MutEnvironment F Nat}
    (h : SlotEnvRel Γ slots φ cellAddr cellClass locals) {nm : String} {mv : MutSourceValue F}
    (hne : ∀ s, nm ≠ slotName s) :
    SlotEnvRel Γ slots φ cellAddr cellClass ((nm, mv) :: locals) :=
  h.congr_locals fun s => by simp [beq_false_of_ne (hne s)]

private theorem SlotEnvRel.transport_submap {F : Type} {Γ Γ' : Ctx}
    {H H' : IxCC.Own.Heap false} {st st' : PhysState}
    {slots : IxCC.Src.NatMap RVal} {φ φ' : Nat → Option Nat} {fl fl' : FreeLists}
    {cellAddr cellAddr' : Nat → Nat} {cellClass cellClass' : Nat → SizeClass}
    {locals : MutEnvironment F Nat}
    (h : SlotEnvRel Γ slots φ cellAddr cellClass locals)
    (hsim : SimHeap H st φ fl) (hsim' : SimHeap H' st' φ' fl')
    (hsub : AddrSubmap H φ φ')
    (hext : CellAddrExtends cellAddr cellClass cellAddr' cellClass')
    (hrsetSub : ∀ s cls u, Γ'.rset.get? s = some (cls, u) → Γ.rset.get? s = some (cls, u))
    (hrsetLive : ∀ s cls u sv, Γ'.rset.get? s = some (cls, u) → slots.get? s = some sv →
      ∀ l, sv = .loc l → ∃ rc b, H'.cell? l = some (.live rc .dyn b)) :
    SlotEnvRel Γ' slots φ' cellAddr' cellClass' locals := by
  intro s cls u hrs'
  obtain ⟨sv, opt, hsv, hsl, hlive, hlu⟩ := h s cls u (hrsetSub s cls u hrs')
  refine ⟨sv, opt, hsv, ?_, hlive.mono hext, by rw [encOptCell_eq_of_extends hext hlive]; exact hlu⟩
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
    {slots : IxCC.Src.NatMap RVal} {φ φ' : Nat → Option Nat} {fl fl' : FreeLists}
    {cellAddr cellAddr' : Nat → Nat} {cellClass cellClass' : Nat → SizeClass}
    {locals : MutEnvironment F Nat}
    (h : SlotEnvRel Γ slots φ cellAddr cellClass locals)
    (hsim : SimHeap H st φ fl) (hsim' : SimHeap H' st' φ' fl')
    (hsub : AddrSubmap H φ φ')
    (hext : CellAddrExtends cellAddr cellClass cellAddr' cellClass')
    {s cls : Nat} {u : Bool} {svNew : RVal} {optNew : Option Nat}
    (hrset : Γ'.rset = Γ.rset.insert s (cls, u))
    (hslotNew : SlotRel φ' svNew optNew)
    (hoptNewLive : OptAddrLive cellAddr' optNew)
    (hrsetLive : ∀ s' cls' u' sv', s' ≠ s → Γ'.rset.get? s' = some (cls', u') →
      slots.get? s' = some sv' → ∀ l, sv' = .loc l → ∃ rc b, H'.cell? l = some (.live rc .dyn b)) :
    SlotEnvRel Γ' (slots.insert s svNew) φ' cellAddr' cellClass'
      ((slotName s, encOptCell cellAddr' cellClass' optNew) :: locals) := by
  intro s' cls' u' hrs'
  have hrs'' := hrs'
  rw [hrset, IxCC.Src.NatMap.get?_insert] at hrs'
  by_cases hss : s' = s
  · subst hss
    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrs'
    exact ⟨svNew, optNew, IxCC.Src.NatMap.get?_insert_self .., hslotNew, hoptNewLive, by simp⟩
  · simp only [hss, ↓reduceIte] at hrs'
    obtain ⟨sv', opt', hsv', hsl', hlive', hlu'⟩ := h s' cls' u' hrs'
    have hneNm : slotName s ≠ slotName s' := fun he => hss (slotName_inj he).symm
    refine ⟨sv', opt', by rw [IxCC.Src.NatMap.get?_insert_ne _ _ hss]; exact hsv', ?_,
      hlive'.mono hext, by rw [encOptCell_eq_of_extends hext hlive']; simp [beq_false_of_ne hneNm, hlu']⟩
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
    {slots : IxCC.Src.NatMap RVal} {φ φ' : Nat → Option Nat} {fl fl' : FreeLists}
    {cellAddr cellAddr' : Nat → Nat} {cellClass cellClass' : Nat → SizeClass}
    {locals : MutEnvironment F Nat}
    (h : SlotEnvRel Γ slots φ cellAddr cellClass locals)
    (hsim : SimHeap H st φ fl) (hsim' : SimHeap H' st' φ' fl')
    (hsub : AddrSubmap H φ φ')
    (hext : CellAddrExtends cellAddr cellClass cellAddr' cellClass') {s : Nat}
    (hrset : Γ'.rset = Γ.rset.erase s)
    (hrsetLive : ∀ s' cls' u' sv', s' ≠ s → Γ'.rset.get? s' = some (cls', u') →
      slots.get? s' = some sv' → ∀ l, sv' = .loc l → ∃ rc b, H'.cell? l = some (.live rc .dyn b)) :
    SlotEnvRel Γ' (slots.erase s) φ' cellAddr' cellClass' locals := by
  intro s' cls' u' hrs'
  have hrs'' := hrs'
  rw [hrset, IxCC.Src.NatMap.get?_erase] at hrs'
  by_cases hss : s' = s
  · simp [hss] at hrs'
  · simp only [hss, ↓reduceIte] at hrs'
    obtain ⟨sv', opt', hsv', hsl', hlive', hlu'⟩ := h s' cls' u' hrs'
    refine ⟨sv', opt', by simp [IxCC.Src.NatMap.get?_erase, hss, hsv'], ?_,
      hlive'.mono hext, by rw [encOptCell_eq_of_extends hext hlive']; exact hlu'⟩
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

private theorem inc_preserves_live_body {H H₁ : IxCC.Own.Heap false} {v : RVal} {n : Nat}
    (hinc : IxCC.Own.Rc.inc H v n = some H₁) :
    H₁.size = H.size ∧
    ∀ l rc b, H.cell? l = some (.live rc .dyn b) → ∃ rc', H₁.cell? l = some (.live rc' .dyn b) := by
  cases v with
  | lit _ | ctor0 _ | erased =>
    simp only [IxCC.Own.Rc.inc, IxCC.Own.Rc.changeCount, Option.some.injEq] at hinc
    subst hinc
    exact ⟨rfl, fun _ rc _ hcl => ⟨rc, hcl⟩⟩
  | loc k =>
    simp only [IxCC.Own.Rc.inc, IxCC.Own.Rc.changeCount] at hinc
    cases hck : H.cell? k with
    | none => simp [hck] at hinc
    | some c =>
      simp only [hck] at hinc
      cases c with
      | dead => simp at hinc
      | live rc0 m0 b0 =>
        cases m0 with
        | static =>
          simp only [Option.some.injEq] at hinc
          subst hinc
          exact ⟨rfl, fun _ rc _ hcl => ⟨rc, hcl⟩⟩
        | dyn =>
          by_cases h0 : (rc0 == 0) = true
          · simp [h0] at hinc
          · by_cases h1 : (rc0 + n == 0) = true
            · simp [h0, h1, bind, Option.bind] at hinc
            · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, bind, Option.bind,
                Option.some.injEq] at hinc
              subst hinc
              have hsz : (setCell H k (.live (rc0 + n) .dyn b0)).size = H.size :=
                IxCC.Own.Rc.setCell_size H k _
              refine ⟨hsz, fun l rc b hcl => ?_⟩
              have hkLt : k < H.size := by
                unfold IxCC.Own.Heap.cell? at hck
                exact (Array.getElem?_eq_some_iff.mp hck).1
              have hsc := IxCC.Own.Rc.setCell_cell H k (.live (rc0 + n) .dyn b0) hkLt l
              by_cases hlk : l = k
              · subst hlk
                rw [hck, Option.some.injEq, IxCC.Own.Cell.live.injEq] at hcl
                obtain ⟨_, _, rfl⟩ := hcl
                exact ⟨rc0 + n, by simpa [IxCC.Own.Heap.cell?] using hsc⟩
              · have hnekl : k ≠ l := Ne.symm hlk
                exact ⟨rc, by simp [IxCC.Own.Heap.cell?, hnekl] at hsc; exact hsc.trans hcl⟩

private theorem LoadedRel.nil {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {H : IxCC.Own.Heap false} {nextL : Nat} {ρo : IxCC.Own.Env}
    {φ : Nat → Option Nat} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {locals : MutEnvironment F Nat} :
    LoadedRel ctors H nextL ρo [] φ cellAddr cellClass locals :=
  fun _ _ _ h => by cases h

private theorem LoadedRel.bump_nextL {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {H : IxCC.Own.Heap false} {nextL nextL' : Nat} {ρo : IxCC.Own.Env}
    {loaded : LoadedMap} {φ : Nat → Option Nat}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {locals : MutEnvironment F Nat}
    (h : LoadedRel ctors H nextL ρo loaded φ cellAddr cellClass locals) (hle : nextL ≤ nextL') :
    LoadedRel ctors H nextL' ρo loaded φ cellAddr cellClass locals := by
  intro z key fNames hm
  obtain ⟨hbnd, rest⟩ := h z key fNames hm
  exact ⟨fun fnm hfnm => let ⟨n, hn, heq⟩ := hbnd fnm hfnm; ⟨n, Nat.lt_of_lt_of_le hn hle, heq⟩, rest⟩

private theorem LoadedRel.congr_locals {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {H : IxCC.Own.Heap false} {nextL : Nat} {ρo : IxCC.Own.Env}
    {loaded : LoadedMap} {φ : Nat → Option Nat}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {locals locals' : MutEnvironment F Nat}
    (h : LoadedRel ctors H nextL ρo loaded φ cellAddr cellClass locals)
    (hagree : ∀ n < nextL, locals'.find? (·.1 == localName n) = locals.find? (·.1 == localName n)) :
    LoadedRel ctors H nextL ρo loaded φ cellAddr cellClass locals' := by
  intro z key fNames hm
  obtain ⟨hbnd, l, rc, b, pvs, hlt, hget, hcl, hkey, hlen, hvrs, hcans, hfields⟩ := h z key fNames hm
  refine ⟨hbnd, l, rc, b, pvs, hlt, hget, hcl, hkey, hlen, hvrs, hcans, fun i hi => ?_⟩
  obtain ⟨mv, hlu, hpv, henc⟩ := hfields i hi
  obtain ⟨n, hn, hEq⟩ := hbnd (fNames[i]'hi) (List.getElem_mem hi)
  exact ⟨mv, by rw [hEq, hagree n hn, ← hEq]; exact hlu, hpv, henc⟩

private theorem LoadedRel.extend_locals_fresh {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {H : IxCC.Own.Heap false} {nextL : Nat} {ρo : IxCC.Own.Env}
    {loaded : LoadedMap} {φ : Nat → Option Nat}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {locals : MutEnvironment F Nat}
    (h : LoadedRel ctors H nextL ρo loaded φ cellAddr cellClass locals)
    {nmNew : String} {mvNew : MutSourceValue F}
    (hf : ∀ n < nextL, nmNew ≠ localName n) :
    LoadedRel ctors H nextL ρo loaded φ cellAddr cellClass ((nmNew, mvNew) :: locals) :=
  h.congr_locals fun n hn => by simp [beq_false_of_ne (hf n hn)]

private theorem LoadedRel.filter_ne {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {H : IxCC.Own.Heap false} {nextL : Nat} {ρo : IxCC.Own.Env}
    {loaded : LoadedMap} {φ : Nat → Option Nat}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {locals : MutEnvironment F Nat}
    (h : LoadedRel ctors H nextL ρo loaded φ cellAddr cellClass locals)
    (x : IxCC.Fir.Var) (v : RVal) :
    LoadedRel ctors H nextL (ρo.insert x v) (loaded.filter (·.1 != x)) φ cellAddr cellClass locals := by
  intro z key fNames hm
  rw [List.mem_filter] at hm
  have hzx : z ≠ x := by simpa using hm.2
  obtain ⟨hbnd, l, rc, b, pvs, hlt, hget, hcl, hkey, hlen, hvrs, hcans, hfields⟩ := h z key fNames hm.1
  exact ⟨hbnd, l, rc, b, pvs, hlt, by rw [IxCC.Src.NatMap.get?_insert_ne _ _ hzx]; exact hget,
    hcl, hkey, hlen, hvrs, hcans, hfields⟩

private theorem LoadedRel.of_inc {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {H H₁ : IxCC.Own.Heap false} {nextL : Nat} {ρo : IxCC.Own.Env}
    {loaded : LoadedMap} {φ : Nat → Option Nat}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {locals : MutEnvironment F Nat}
    {v : RVal} {n : Nat}
    (h : LoadedRel ctors H nextL ρo loaded φ cellAddr cellClass locals)
    (hinc : IxCC.Own.Rc.inc H v n = some H₁) :
    LoadedRel ctors H₁ nextL ρo loaded φ cellAddr cellClass locals := by
  obtain ⟨hsz, hpres⟩ := inc_preserves_live_body hinc
  intro z key fNames hm
  obtain ⟨hbnd, l, rc, b, pvs, hlt, hget, hcl, hkey, hlen, hvrs, hcans, hfields⟩ := h z key fNames hm
  obtain ⟨rc', hcl'⟩ := hpres l rc b hcl
  exact ⟨hbnd, l, rc', b, pvs, hsz.symm ▸ hlt, hget, hcl', hkey, hlen, hvrs, hcans, hfields⟩

private theorem LoadedRel.of_alloc {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {H : IxCC.Own.Heap false} {bNew : IxCC.Own.Body} {nextL : Nat} {ρo : IxCC.Own.Env}
    {loaded : LoadedMap} {φ φ₁ : Nat → Option Nat}
    {cellAddr cellAddr₁ : Nat → Nat} {cellClass cellClass₁ : Nat → SizeClass}
    {locals : MutEnvironment F Nat}
    (h : LoadedRel ctors H nextL ρo loaded φ cellAddr cellClass locals)
    (hvalPres : ∀ u pu, ValRel φ u pu → ValRel φ₁ u pu)
    (hext : CellAddrExtends cellAddr cellClass cellAddr₁ cellClass₁) :
    LoadedRel ctors (H.alloc .rc bNew).2 nextL ρo loaded φ₁ cellAddr₁ cellClass₁ locals := by
  intro z key fNames hm
  obtain ⟨hbnd, l, rc, b, pvs, hlt, hget, hcl, hkey, hlen, hvrs, hcans, hfields⟩ := h z key fNames hm
  have hlt1 : l < (H.alloc .rc bNew).2.size := by
    simp only [IxCC.Own.Heap.alloc, IxCC.Own.Heap.size, Array.size_push]
    change l < H.size + 1; omega
  have hcl1 : (H.alloc .rc bNew).2.cell? l = some (.live rc .dyn b) := by
    have hneSz : l ≠ (H.cells).size := Nat.ne_of_lt hlt
    simp only [IxCC.Own.Heap.alloc, IxCC.Own.Heap.cell?, Array.getElem?_push, hneSz, ↓reduceIte]
    exact hcl
  refine ⟨hbnd, l, rc, b, pvs, hlt1, hget, hcl1, hkey, hlen, hvrs.imp hvalPres, hcans, fun i hi => ?_⟩
  obtain ⟨mv, hlu, hpv, henc⟩ := hfields i hi
  exact ⟨mv, hlu, hpv, henc.mono hext⟩

private theorem LoadedRel.cons {F : Type} [NatCast F] {ctors : List IxCC.Lam.CtorInfo}
    {H : IxCC.Own.Heap false} {nextL : Nat} {ρo : IxCC.Own.Env}
    {loaded : LoadedMap} {φ : Nat → Option Nat}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {locals : MutEnvironment F Nat}
    {z : IxCC.Fir.Var} {key : IxCC.Key.CtorKey} {fNames : List String}
    {l rc : Nat} {b : IxCC.Own.Body} {pvs : List PhysVal}
    (htail : LoadedRel ctors H nextL ρo loaded φ cellAddr cellClass locals)
    (hbnd : ∀ fnm ∈ fNames, ∃ n < nextL, fnm = localName n)
    (hlt : l < H.size) (hget : ρo.get? z = some (.loc l))
    (hcl : H.cell? l = some (.live rc .dyn b)) (hkey : b.ctor.key = key)
    (hlen : b.fields.length = fNames.length)
    (hvrs : List.Forall₂ (ValRel φ) b.fields pvs)
    (hcans : ∀ pv ∈ pvs, PhysVal.canonicalCtor ctors pv)
    (hfields : ∀ (i : Nat) (hi : i < fNames.length),
      ∃ mv, locals.find? (·.1 == fNames[i]'hi) = some (fNames[i]'hi, mv) ∧
        ∃ (hpv : i < pvs.length), EncVal ctors cellAddr cellClass (pvs[i]'hpv) mv) :
    LoadedRel ctors H nextL ρo ((z, key, fNames) :: loaded) φ cellAddr cellClass locals := by
  intro z' key' fNames' hm
  rcases List.mem_cons.mp hm with hEq | hrest
  · cases hEq
    exact ⟨hbnd, l, rc, b, pvs, hlt, hget, hcl, hkey, hlen, hvrs, hcans, hfields⟩
  · exact htail z' key' fNames' hrest

/-- Build `EnvRel` at function entry (`bindAll .leaf ps vs`, `bindVm [] ps paramNames`,
`(flParamName, flPtr) :: paramNames.zip argVals`). -/
private theorem envRel_funEntry {F : Type} [NatCast F]
    {ctors : List IxCC.Lam.CtorInfo} {H : IxCC.Own.Heap false} {st : PhysState}
    {φ : Nat → Option Nat} {fl : FreeLists}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {ps : List IxCC.Fir.Var} {vs : List RVal} {pvs : List PhysVal} {argVals : List (MutSourceValue F)}
    (hsim : SimHeap H st φ fl)
    (hlen : vs.length = ps.length)
    (hvrs : List.Forall₂ (ValRel φ) vs pvs)
    (hencs : List.Forall₂ (EncVal ctors cellAddr cellClass) pvs argVals)
    (hcans : ∀ pv ∈ pvs, PhysVal.canonicalCtor ctors pv) :
    let paramNames := (List.range ps.length).map localName
    EnvRel ctors H ps.length (IxCC.Own.bindAll .leaf ps vs)
      (bindVm [] ps paramNames) φ cellAddr cellClass
      ((flParamName, flPtr) :: paramNames.zip argVals) := by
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
  have hempty : EnvRel ctors H 0 .leaf [] φ cellAddr cellClass
      ((flParamName, flPtr) :: paramNames.zip argVals) :=
    { vmBound := fun _ h => by cases h
      vmTyped := fun _ h => by cases h
      locBound := fun _ _ _ h => by simp [List.lookup] at h
      varRel := fun _ _ _ h => by simp [List.lookup] at h }
  have hres := hempty.bind_params hsim hlen hvrs hencs hcans (fun k hk => by
    have h := hlookup_zip k hk
    simpa [paramNames] using h)
  simpa [paramNames] using hres

/-! ### Pure `argE` / `argsE` / `bindLets` Evaluation Lemmas -/

section ArgEval

variable {F : Type} [Field F] [DecidableEq F]

private theorem evalExpr_argE_backward
    {prog : MutProgram F} {ctors : List IxCC.Lam.CtorInfo} {Γ : Ctx}
    {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env} {H : IxCC.Own.Heap false}
    {vm : VarMap} {φ : Nat → Option Nat}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {locals : MutEnvironment F Nat}
    (hden : ∀ x, Γ.avail x = true → ∃ v w, ρo.get? x = some v ∧ ρf.get? x = some w ∧
      IxCC.Own.Proof.Den H v w)
    (havailRel : ∀ x nm v, vm.lookup x = some nm → Γ.avail x = true → ρo.get? x = some v →
      ∃ pv mv, locals.find? (·.1 == nm) = some (nm, mv) ∧
        ValRel φ v pv ∧ EncVal ctors cellAddr cellClass pv mv ∧ PhysVal.canonicalCtor ctors pv)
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
      EncVal ctors cellAddr cellClass pv mv ∧
      PhysVal.canonicalCtor ctors pv := by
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
      obtain ⟨pv, mv', hloc, hvr, henc, hcan⟩ := havailRel y ny v hlu havy hvo
      simp only [varE, MutExpr.map] at hev
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hev hloc
      exact ⟨rfl, v, w, pv, hvo, hwf, hd, hvr, henc, hcan⟩
  | lit l =>
    cases l with
    | nat n =>
      simp only [argE] at ha
      split at ha
      · next hn =>
        simp only [pure, Except.pure, Except.ok.injEq] at ha
        subst ha
        simp only [litU64E, valNE, litE, limbLimit, MutExpr.map, List.map_cons, List.map_nil] at hev
        obtain ⟨vLo, vHi, _, hvLo, hvHi, rfl⟩ := evalExpr_construct2_inv hev
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hvLo
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hvHi
        exact ⟨rfl, .lit (.nat n), .lit (.nat n), .imm (.lit (.nat n)),
          rfl, rfl, IxCC.Own.Proof.den_lit H _, rfl, EncVal.nat_of_lt hn, trivial⟩
      · simp [throw, throwThe, MonadExceptOf.throw] at ha
    | str _ => simp [argE, throw, throwThe, MonadExceptOf.throw] at ha
  | erased =>
    simp only [argE, pure, Except.pure, Except.ok.injEq] at ha
    subst ha
    simp only [valEE, MutExpr.map] at hev
    obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv hev
    exact ⟨rfl, .erased, .erased, .imm .erased, rfl, rfl, IxCC.Own.Proof.den_erased H, rfl,
      .erased, trivial⟩

private theorem evalArgs_argsE_backward
    {prog : MutProgram F} {ctors : List IxCC.Lam.CtorInfo} {Γ : Ctx}
    {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env} {H : IxCC.Own.Heap false}
    {vm : VarMap} {φ : Nat → Option Nat}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {locals : MutEnvironment F Nat}
    (hden : ∀ x, Γ.avail x = true → ∃ v w, ρo.get? x = some v ∧ ρf.get? x = some w ∧
      IxCC.Own.Proof.Den H v w)
    (havailRel : ∀ x nm v, vm.lookup x = some nm → Γ.avail x = true → ρo.get? x = some v →
      ∃ pv mv, locals.find? (·.1 == nm) = some (nm, mv) ∧
        ValRel φ v pv ∧ EncVal ctors cellAddr cellClass pv mv ∧ PhysVal.canonicalCtor ctors pv)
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
      List.Forall₂ (EncVal ctors cellAddr cellClass) pvs mvs ∧
      (∀ pv ∈ pvs, PhysVal.canonicalCtor ctors pv) := by
  induction as generalizing es s mvs with
  | nil =>
    simp only [argsE, List.mapM_nil, pure, Except.pure, Except.ok.injEq] at has
    subst has
    cases hev
    exact ⟨rfl, [], [], [], rfl, rfl, .nil, .nil, .nil, fun _ h => by cases h⟩
  | cons a rest ih =>
    simp only [argsE, List.mapM_cons] at has
    obtain ⟨ea, hea, hrest⟩ := Aiur.except_bind_ok.mp has
    obtain ⟨es', hes', hdone⟩ := Aiur.except_bind_ok.mp hrest
    obtain rfl := Aiur.except_pure_ok.mp hdone
    cases hev with
    | cons hhd htl =>
      obtain ⟨rfl, v, w, pv, hvo, hwf, hd, hvr, henc, hcan⟩ :=
        evalExpr_argE_backward hden havailRel hea
          (fun y hy => hav y (hy ▸ List.mem_cons_self)) hhd
      obtain ⟨rfl, vs, ws, pvs, hvs, hws, hds, hvrs, hencs, hcans⟩ :=
        ih hes' (fun y hy => hav y (List.mem_cons_of_mem _ hy)) htl
      refine ⟨rfl, v :: vs, w :: ws, pv :: pvs,
        by simp [IxCC.Own.evalArgs, hvo, hvs],
        by simp [IxCC.Fir.evalArgs, hwf, hws],
        .cons hd hds, .cons hvr hvrs, .cons henc hencs, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hcan
      · exact hcans u hu'

private theorem evalExprWith_bindLets_backward
    {prog : MutProgram F}
    {P : String → List (MutSourceValue F) → MutStore F → MutSourceValue F → MutStore F → Prop}
    {ctors : List IxCC.Lam.CtorInfo} {Γ : Ctx}
    {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env} {H : IxCC.Own.Heap false}
    {vm : VarMap} {φ : Nat → Option Nat}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    (hden : ∀ x, Γ.avail x = true → ∃ v w, ρo.get? x = some v ∧ ρf.get? x = some w ∧
      IxCC.Own.Proof.Den H v w)
    {pns : List String} {as : List IxCC.Fir.Arg} {es : List (MutExpr Nat)}
    {bodyExpr : MutExpr Nat} {s after : MutStore F} {mvRes : MutSourceValue F}
    {locals : MutEnvironment F Nat}
    (havailRel : ∀ x nm v, vm.lookup x = some nm → Γ.avail x = true → ρo.get? x = some v →
      ∃ pv mv, locals.find? (·.1 == nm) = some (nm, mv) ∧
        ValRel φ v pv ∧ EncVal ctors cellAddr cellClass pv mv ∧ PhysVal.canonicalCtor ctors pv)
    (hlen : as.length = pns.length)
    (has : argsE vm as = .ok es)
    (hav : ∀ y, IxCC.Fir.Arg.var y ∈ as → Γ.avail y = true)
    (hdisj : ∀ p ∈ vm, p.2 ∉ pns)
    (hev : EvalExprWith prog P locals ((bindLets pns es bodyExpr).map Nat.cast) s mvRes after) :
    ∃ vs ws pvs argVals,
      IxCC.Own.evalArgs ρo as = some vs ∧
      IxCC.Fir.evalArgs ρf as = some ws ∧
      IxCC.Sem.Forall2 (IxCC.Own.Proof.Den H) vs ws ∧
      List.Forall₂ (ValRel φ) vs pvs ∧
      List.Forall₂ (EncVal ctors cellAddr cellClass) pvs argVals ∧
      (∀ pv ∈ pvs, PhysVal.canonicalCtor ctors pv) ∧
      EvalExprWith prog P ((pns.zip argVals).reverse ++ locals) (bodyExpr.map Nat.cast)
        s mvRes after := by
  induction pns generalizing as es locals with
  | nil =>
    cases as with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [argsE, List.mapM_nil, pure, Except.pure, Except.ok.injEq] at has
      subst has
      exact ⟨[], [], [], [], rfl, rfl, .nil, .nil, .nil, (fun _ h => by cases h),
        by simpa [bindLets] using hev⟩
  | cons pn pns ih =>
    cases as with
    | nil => simp at hlen
    | cons a rest =>
      simp only [argsE, List.mapM_cons] at has
      obtain ⟨ea, hea, hrest1⟩ := Aiur.except_bind_ok.mp has
      obtain ⟨es', hes', hdone⟩ := Aiur.except_bind_ok.mp hrest1
      obtain rfl := Aiur.except_pure_ok.mp hdone
      simp only [bindLets, letE, MutExpr.map, MutPattern.map] at hev
      cases hev with
      | @letValue _ _ _ _ _ _ _ _ mv _ hargEv hpat hcont =>
        simp only [MutPattern.bindings, Option.some.injEq] at hpat
        subst hpat
        simp only [List.cons_append, List.nil_append] at hcont
        obtain ⟨hsMid, v, w, pv, hvo, hwf, hd, hvr, henc, hcan⟩ :=
          evalExpr_argE_backward hden havailRel hea
            (fun y hy => hav y (hy ▸ List.mem_cons_self)) hargEv.toEvalExpr
        subst hsMid
        have havailRel' : ∀ x nm u, vm.lookup x = some nm → Γ.avail x = true → ρo.get? x = some u →
            ∃ pu mvu, ((pn, mv) :: locals).find? (·.1 == nm) = some (nm, mvu) ∧
              ValRel φ u pu ∧ EncVal ctors cellAddr cellClass pu mvu ∧ PhysVal.canonicalCtor ctors pu := by
          intro x nm u hlu hax hu
          obtain ⟨pu, mvu, hloc, hvrU, hencU, hcanU⟩ := havailRel x nm u hlu hax hu
          have hne : pn ≠ nm := fun he => hdisj (x, nm) (lookup_mem hlu) (he ▸ List.mem_cons_self)
          exact ⟨pu, mvu, by simp [beq_false_of_ne hne, hloc], hvrU, hencU, hcanU⟩
        obtain ⟨vs, ws, pvs, argVals, hvs, hws, hds, hvrs, hencs, hcans, hbodyEv⟩ :=
          ih havailRel' (by simpa using hlen) hes'
            (fun y hy => hav y (List.mem_cons_of_mem _ hy))
            (fun p hp hm => hdisj p hp (List.mem_cons_of_mem pn hm)) hcont
        refine ⟨v :: vs, w :: ws, pv :: pvs, mv :: argVals,
          by simp [IxCC.Own.evalArgs, hvo, hvs],
          by simp [IxCC.Fir.evalArgs, hwf, hws],
          .cons hd hds, .cons hvr hvrs, .cons henc hencs, ?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hcan
          · exact hcans u hu'
        · simpa [List.zip_cons_cons, List.reverse_cons, List.append_assoc] using hbodyEv

end ArgEval

/-! ## 3. Per-Construct Backward Helpers (`projE`, `wordPrimE`, `primE`, `resetE`, `reuseE`, `caseE`) -/

section ConstructHelpers

variable {F : Type} [Field F] [DecidableEq F]

@[simp] private theorem valPtrCtorOf_ne_N_symm_aux (sc : SizeClass) : "N" ≠ valPtrCtorOf sc :=
  (valPtrCtorOf_ne_N sc).symm

private theorem ctorEntry?_of_find? {ctors : List IxCC.Lam.CtorInfo} {k : IxCC.Key.CtorKey}
    {e : IxCC.Lam.CtorInfo} (hnd : (ctors.map (·.key)).Nodup)
    (hfind : ctors.find? (·.key == k) = some e) :
    ∃ idx, ctorEntry? ctors k = some (idx, e) := by
  have hmem : e ∈ ctors := List.mem_of_find?_eq_some hfind
  have hkey : e.key = k := beq_iff_eq.mp (by simpa using List.find?_some hfind)
  obtain ⟨idx, hi, hget⟩ := List.mem_iff_getElem.mp hmem
  have hgetOpt : ctors[idx]? = some e := by rw [List.getElem?_eq_getElem hi, hget]
  exact ⟨idx, hkey ▸ ctorEntry?_complete hnd hgetOpt⟩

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

private theorem selectArm_tuple_zero_ne {F : Type} [NatCast F] [DecidableEq F]
    {lo hi : F} {e0 e1 : MutExpr F} {bs : List (String × MutSourceValue F)} {body : MutExpr F}
    (hne : ¬(((0 : Nat) : F) = lo ∧ ((0 : Nat) : F) = hi))
    (hsel : selectArm (.tuple [.field lo, .field hi] : MutSourceValue F)
      [(.tuple [.literal ((0 : Nat) : F), .literal ((0 : Nat) : F)], e0), (.wildcard, e1)] =
      some (bs, body)) :
    bs = [] ∧ body = e1 := by
  simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
    pure, List.append_nil] at hsel
  by_cases hlo : ((0 : Nat) : F) = lo
  · have hhi : ((0 : Nat) : F) ≠ hi := fun hhi => hne ⟨hlo, hhi⟩
    have h1 : (if ((0 : Nat) : F) = lo then some ([] : List (String × MutSourceValue F)) else none) = some [] :=
      ite_eq_left_of_eq_true _ _ (eq_true hlo)
    have h2 : (if ((0 : Nat) : F) = hi then some ([] : List (String × MutSourceValue F)) else none) = none :=
      ite_eq_right_of_eq_false _ _ (eq_false hhi)
    simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at hsel
    exact ⟨hsel.1.symm, hsel.2.symm⟩
  · have h1 : (if ((0 : Nat) : F) = lo then some ([] : List (String × MutSourceValue F)) else none) = none :=
      ite_eq_right_of_eq_false _ _ (eq_false hlo)
    simp only [h1, Option.some.injEq, Prod.mk.injEq] at hsel
    exact ⟨hsel.1.symm, hsel.2.symm⟩

/-! ### 3.1 `projE` Backward Lemma -/

private theorem evalExpr_projE_backward
    {prog : MutProgram F} {cx : Cx} {listInfo : Option (Nat × Nat)}
    (scCast : PrimSpec.SmallCast F) (rt : RuntimeEnv cx.F.ctors listInfo prog)
    {H : IxCC.Own.Heap false} {st : PhysState} {φ : Nat → Option Nat} {fl : FreeLists}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {locals : MutEnvironment F Nat} {ny : String} {key : IxCC.Key.CtorKey} {i : Nat}
    {vy : RVal} {wy : IxCC.Fir.Val} {pv : PhysVal} {mv mvRes : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F}
    (hsim : SimHeap H st φ fl) (hram : RamRel cx.F.ctors st cellAddr cellClass ram)
    (hcanonS : PhysState.canonicalCtors cx.F.ctors st)
    (hloc : locals.find? (·.1 == ny) = some (ny, mv))
    (hvr : ValRel φ vy pv) (henc : EncVal cx.F.ctors cellAddr cellClass pv mv)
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
      EncVal cx.F.ctors cellAddr cellClass pvRes mvRes ∧
      PhysVal.canonicalCtor cx.F.ctors pvRes := by
  let natArm : List (MutPattern Nat × MutExpr Nat) :=
    if cx.F.known.natSucc == some key && i == 0 then
      [(pValN (.bind "_lo") (.bind "_hi"),
        .matchValue (.tuple [varE "_lo", varE "_hi"]) [
          (.tuple [.literal 0, .literal 0], trapValE "proj: Nat.zero has no predecessor"),
          (.wildcard,
            .letValue (.tuple [.bind "_plo", .bind "_phi"])
              (.call "p_pred" [varE "_lo", varE "_hi"])
              (valNE (varE "_plo") (varE "_phi")))
        ])] else []
  let tableArm : List (MutPattern Nat × MutExpr Nat) :=
    match cx.ctorEntry? key with
    | some (idx, entry) =>
      if i < entry.arity then
        let sc := sizeClassOfArity entry.arity
        let pats := (List.range entry.arity).map fun j =>
          if j = i then MutPattern.bind "_v" else MutPattern.wildcard
        [(pValPtrOf sc (.bind "_p"),
          MutExpr.matchValue (.read (varE "_p")) [
            (pCellLiveOf sc .wildcard (.bind "_body"),
              .matchValue (varE "_body") [
                (pBodyArity sc entry.arity (.literal idx) pats, varE "_v"),
                (.wildcard, trapValE "proj: constructor mismatch")
              ]),
            (pCellFreeOf sc .wildcard, trapValE "proj: freed cell")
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
  have hnatAll : ∀ a' ∈ na, ∃ p1 p2 b, a' = (pValN p1 p2, b) := by
    intro a' ha'
    rw [← hnatDef] at ha'
    dsimp only [natArm] at ha'
    split at ha'
    · simp only [List.mem_singleton] at ha'; exact ⟨_, _, _, ha'⟩
    · simp at ha'
  have htblAll : ∀ a' ∈ ta, ∃ sc' p b, a' = (pValPtrOf sc' p, b) := by
    intro a' ha'
    rw [← htblDef] at ha'
    dsimp only [tableArm] at ha'
    cases hce : cx.ctorEntry? key with
    | none => simp [hce] at ha'
    | some q =>
      simp only [hce] at ha'
      split at ha'
      · simp only [List.mem_singleton] at ha'; exact ⟨_, _, _, ha'⟩
      · simp at ha'
  have hskipNonNP : ∀ (v : MutSourceValue F) (l : List (MutPattern Nat × MutExpr Nat)),
      (∀ p1 p2, MutPattern.bindings ((pValN p1 p2).map (Nat.cast : Nat → F)) v = none) →
      (∀ sc' p, MutPattern.bindings ((pValPtrOf sc' p).map (Nat.cast : Nat → F)) v = none) →
      (∀ a' ∈ l, (∃ p1 p2 b, a' = (pValN p1 p2, b)) ∨ (∃ sc' p b, a' = (pValPtrOf sc' p, b))) →
      selectArm v
        ((l ++ [(MutPattern.wildcard, trapValE "proj: invalid value")]).map
          fun (arm : MutPattern Nat × MutExpr Nat) =>
            (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
        some ([], (trapValE "proj: invalid value").map (Nat.cast : Nat → F)) := by
    intro v l hN hP hl
    induction l with
    | nil => simp [selectArm, MutPattern.map, MutPattern.bindings]
    | cons a tl ih =>
      rcases hl a List.mem_cons_self with ⟨p1, p2, b, rfl⟩ | ⟨sc', p, b, rfl⟩
      · simp only [List.cons_append, List.map_cons, selectArm, hN]
        exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      · simp only [List.cons_append, List.map_cons, selectArm, hP]
        exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
  have hallNP : ∀ a' ∈ na ++ ta,
      (∃ p1 p2 b, a' = (pValN p1 p2, b)) ∨ (∃ sc' p b, a' = (pValPtrOf sc' p, b)) := by
    intro a' ha'
    rcases List.mem_append.mp ha' with h1 | h2
    · exact Or.inl (hnatAll a' h1)
    · exact Or.inr (htblAll a' h2)
  by_cases hempty : (na ++ ta).isEmpty = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hempty)] at hev
    exact False.elim (trapValE_impossible hev)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hempty)] at hev
    simp only [MutExpr.map, varE] at hev
    cases hev with
    | matchValue hscrut hsel hbr =>
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut hloc
      cases henc with
      | @nat n lo hi hU64 =>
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
            and_self, ↓reduceIte, List.cons_append, List.nil_append] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          simp only [MutExpr.map, MutPattern.map, varE, valNE, List.map_cons, List.map_nil] at hbr
          cases hbr with
          | matchValue hscrutT hselT hbrT =>
            obtain ⟨vLo, vHi, _, hvLo, hvHi, rfl⟩ := evalExpr_tuple2_inv hscrutT
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLo rfl
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvHi rfl
            by_cases h0 : ((0 : Nat) : F) = lo ∧ ((0 : Nat) : F) = hi
            · simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
                pure, List.append_nil] at hselT
              rw [← h0.1, ← h0.2] at hselT
              simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hselT
              obtain ⟨rfl, rfl⟩ := hselT
              exact False.elim (trapValE_impossible hbrT)
            · have hnot0 : n ≠ 0 := by
                intro hn0
                subst hn0
                have heq := (hU64.lo_hi_eq_iff scCast PrimSpec.U64Val.zero).mpr rfl
                exact h0 ⟨heq.1.symm, heq.2.symm⟩
              obtain ⟨rfl, rfl⟩ := selectArm_tuple_zero_ne h0 hselT
              obtain ⟨vsP, bsP, midP, hcallPred, hpatP, hvalN⟩ := evalExpr_letTuple_inv hbrT
              rcases midP with ⟨hm, rm⟩
              obtain ⟨v1, v2, _, _, hv1, hv2, hfnPred⟩ := evalExpr_call2_inv hcallPred
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
              obtain ⟨rfl, rfl, _, ⟨plo, phi, hresP, hU64Pred⟩, _⟩ :=
                PrimSpec.p_pred_sound rt.hasPrims scCast hU64 hfnPred
              simp only [MutValue.tuple.injEq] at hresP; subst hresP
              simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind,
                pure, List.cons_append, List.nil_append, Option.some.injEq] at hpatP
              subst hpatP
              obtain ⟨wLo, wHi, _, hwLo, hwHi, rfl⟩ := evalExpr_construct2_inv hvalN
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hwLo rfl
              obtain ⟨rfl, hst⟩ := evalExpr_var_eq hwHi rfl
              cases hst
              obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
              have hmSub : m + 1 - 1 = m := by omega
              rw [hmSub] at hU64Pred
              refine ⟨rfl, rfl, [.lit (.nat m)], [.lit (.nat m)], .lit (.nat m), .lit (.nat m),
                .imm (.lit (.nat m)), ?_, rfl, ?_, rfl,
                IxCC.Own.Proof.den_lit H _, rfl, .nat hU64Pred, trivial⟩
              · simp [IxCC.Own.RVal.asCtor, hns]
              · simp [IxCC.Fir.Val.asCtor, hns]
        · have hnatNil : na = [] := by rw [← hnatDef]; simp [natArm, hsucc]
          rw [hnatNil, List.nil_append] at hsel
          have htblSkip : ∀ (l : List (MutPattern Nat × MutExpr Nat)),
              (∀ a' ∈ l, ∃ sc' p b, a' = (pValPtrOf sc' p, b)) →
              selectArm (.construct valEnumName "N" [.field lo, .field hi] : MutSourceValue F)
                ((l ++ [(MutPattern.wildcard, trapValE "proj: invalid value")]).map
                  fun (arm : MutPattern Nat × MutExpr Nat) =>
                    (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
                some ([], (trapValE "proj: invalid value").map (Nat.cast : Nat → F)) := by
            intro l hl
            induction l with
            | nil => simp [selectArm, MutPattern.map, MutPattern.bindings]
            | cons a tl ih =>
              obtain ⟨sc', p, b, rfl⟩ := hl a List.mem_cons_self
              simp only [List.cons_append, List.map_cons, selectArm, pValPtrOf, MutPattern.map,
                MutPattern.bindings, valPtrCtorOf_ne_N sc', and_false, ↓reduceIte]
              exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          rw [htblSkip ta htblAll] at hsel
          simp only [Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          exact False.elim (trapValE_impossible hbr)
      | ctor0 _ _ _ _ =>
        rw [hskipNonNP _ (na ++ ta)
          (fun _ _ => by simp [pValN, MutPattern.map, MutPattern.bindings])
          (fun sc' _ => by simp [pValPtrOf, MutPattern.map, MutPattern.bindings, valPtrCtorOf_ne_C0 sc'])
          hallNP] at hsel
        simp only [Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact False.elim (trapValE_impossible hbr)
      | arr0 =>
        rw [hskipNonNP _ (na ++ ta)
          (fun _ _ => by simp [pValN, MutPattern.map, MutPattern.bindings])
          (fun sc' _ => by simp [pValPtrOf, MutPattern.map, MutPattern.bindings, valPtrCtorOf_ne_Arr0 sc'])
          hallNP] at hsel
        simp only [Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact False.elim (trapValE_impossible hbr)
      | erased =>
        rw [hskipNonNP _ (na ++ ta)
          (fun _ _ => by simp [pValN, MutPattern.map, MutPattern.bindings])
          (fun sc' _ => by simp [pValPtrOf, MutPattern.map, MutPattern.bindings, valPtrCtorOf_ne_E sc'])
          hallNP] at hsel
        simp only [Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact False.elim (trapValE_impossible hbr)
      | @ptr a hLive =>
        have hlocL : ∃ l, vy = .loc l ∧ φ l = some a := by
          cases vy with
          | loc l => exact ⟨l, rfl, hvr⟩
          | lit _ | ctor0 _ | erased => simp [ValRel] at hvr
        obtain ⟨l, rfl, hφl⟩ := hlocL
        have hskipNat : ∀ (l₁ l₂ : List (MutPattern Nat × MutExpr Nat)),
            (∀ a' ∈ l₁, ∃ p1 p2 b, a' = (pValN p1 p2, b)) →
            selectArm (.construct valEnumName (valPtrCtorOf (cellClass a))
                [cellPtrOf (cellClass a) cellAddr a] : MutSourceValue F)
              ((l₁ ++ l₂).map fun (arm : MutPattern Nat × MutExpr Nat) =>
                (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
              selectArm (.construct valEnumName (valPtrCtorOf (cellClass a))
                  [cellPtrOf (cellClass a) cellAddr a] : MutSourceValue F)
                (l₂.map fun (arm : MutPattern Nat × MutExpr Nat) =>
                  (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) := by
          intro l₁ l₂ hl₁
          induction l₁ with
          | nil => rfl
          | cons a' tl ih =>
            obtain ⟨p1, p2, b, rfl⟩ := hl₁ a' List.mem_cons_self
            simp only [List.cons_append, List.map_cons, selectArm, pValN, MutPattern.map,
              MutPattern.bindings, valPtrCtorOf_ne_N_symm_aux, and_false, ↓reduceIte]
            exact ih (fun x hx => hl₁ x (List.mem_cons_of_mem _ hx))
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
            by_cases hclsEq : sizeClassOfArity entry.arity = cellClass a
            · rw [hclsEq] at hsel
              simp only [List.cons_append, List.map_cons, List.map_nil, selectArm, pValPtrOf,
                MutPattern.map, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
                pure, and_self, ↓reduceIte, List.nil_append] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              simp only [MutExpr.map, MutPattern.map, varE, pCellLiveOf, pCellFreeOf, pBodyArity,
                List.map_cons, List.map_nil] at hbr
              cases hbr with
              | matchValue hreadP hselP hbrP =>
                obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
                obtain ⟨_, _, hpEq, hgetCell, htyCell⟩ := readRam_ok hreadOk
                simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq
                obtain ⟨rfl, rfl⟩ := hpEq
                obtain ⟨pc, hstCell, _, _, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell htyCell
                cases hpcEnc with
                | free _ =>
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
                    generalize hscA : cellClass a = scA at hBody hselB
                    cases hBody with
                    | shell _ _ _ =>
                      simp only [selectArm, MutPattern.bindings,
                        arityCtorName_ne_shell entry.arity, and_false, ↓reduceIte,
                        Option.some.injEq, Prod.mk.injEq] at hselB
                      obtain ⟨rfl, rfl⟩ := hselB
                      exact False.elim (trapValE_impossible hbrB)
                    | arr _ _ _ _ _ _ _ _ _ =>
                      simp only [selectArm, MutPattern.bindings,
                        arityCtorName_ne_arr entry.arity, and_false, ↓reduceIte,
                        Option.some.injEq, Prod.mk.injEq] at hselB
                      obtain ⟨rfl, rfl⟩ := hselB
                      exact False.elim (trapValE_impossible hbrB)
                    | @ctor _ idx' entry' fieldVals _ _ hEntry' _ _ _ hFieldsLen' hFieldsEnc =>
                      by_cases harEq : entry'.arity = entry.arity
                      · by_cases hidxF : ((idx : Nat) : F) = (idx' : F)
                        · have hidxLt : idx < cx.F.ctors.length :=
                            (List.getElem?_eq_some_iff.mp (ctorEntry?_sound hce).1).1
                          have hidx'Lt : idx' < cx.F.ctors.length :=
                            (List.getElem?_eq_some_iff.mp (ctorEntry?_sound hEntry').1).1
                          have hidxEq : idx = idx' :=
                            smallCast_rc_inj scCast
                              (Nat.lt_trans hidxLt rt.ctorsSmall)
                              (Nat.lt_trans hidx'Lt rt.ctorsSmall) hidxF
                          subst hidxEq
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
                          simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                            hmapPats, and_self, bind, Option.bind, pure, ↓reduceIte,
                            bindingsList_projPats hiFv, List.nil_append,
                            Option.some.injEq, Prod.mk.injEq] at hselB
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
                          have hencI : EncVal cx.F.ctors cellAddr cellClass
                              (pb.fields[i]'(hFieldsLen'.symm ▸ hi)) (fieldVals[i]'hiFv) :=
                            Forall₂_getElem? hFieldsEnc (hFieldsLen'.symm ▸ hi)
                          have hcanI : PhysVal.canonicalCtor cx.F.ctors
                              (pb.fields[i]'(hFieldsLen'.symm ▸ hi)) :=
                            (hcanonS a rc pb hstCell).2 _ (List.getElem_mem _)
                          have hgetB : b.fields[i]? = some (b.fields[i]) :=
                            List.getElem?_eq_getElem hiB
                          obtain ⟨w, hgetW, hdenW⟩ := hforDen.get hgetB
                          refine ⟨rfl, rfl, b.fields, ws, b.fields[i], w,
                            pb.fields[i]'(hFieldsLen'.symm ▸ hi),
                            hbKey ▸ hlocAsCtor, hgetB, hbKey ▸ hwyAsCtor, hgetW,
                            hdenW, hvrI, hencI, hcanI⟩
                        · simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                            harEq, hidxF, and_self, bind, Option.bind, ↓reduceIte,
                            Option.some.injEq, Prod.mk.injEq] at hselB
                          obtain ⟨rfl, rfl⟩ := hselB
                          exact False.elim (trapValE_impossible hbrB)
                      · have hneNm : arityCtorName entry.arity ≠ arityCtorName entry'.arity :=
                          fun he => harEq (arityCtorName_inj he).symm
                        simp only [selectArm, MutPattern.bindings, hneNm, and_false, ↓reduceIte,
                          Option.some.injEq, Prod.mk.injEq] at hselB
                        obtain ⟨rfl, rfl⟩ := hselB
                        exact False.elim (trapValE_impossible hbrB)
            · have hneCtor : valPtrCtorOf (sizeClassOfArity entry.arity) ≠ valPtrCtorOf (cellClass a) :=
                fun he => hclsEq (valPtrCtorOf_inj he)
              simp [selectArm, pValPtrOf, MutPattern.map, MutPattern.bindings, hneCtor] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              exact False.elim (trapValE_impossible hbr)
          · simp only [hi, ↓reduceIte] at htblDef
            subst htblDef
            simp only [List.nil_append, List.map_cons, List.map_nil, selectArm, MutPattern.map,
              MutPattern.bindings, Option.some.injEq, Prod.mk.injEq] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            exact False.elim (trapValE_impossible hbr)

/-! ### 3.2 `wordPrimE` & Scalar `primE` Backward Lemmas -/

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

private theorem word_size_dvd_64 (w : IxCC.Src.Width) : w.size ∣ 2 ^ 64 := by
  cases w
  · exact ⟨2 ^ 56, by decide⟩
  · exact ⟨2 ^ 48, by decide⟩
  · exact ⟨2 ^ 32, by decide⟩
  · exact ⟨1, by decide⟩

private theorem word_mod_64_mod_width (w : IxCC.Src.Width) (x : Nat) :
    (x % 2 ^ 64) % w.size = x % w.size :=
  Nat.mod_mod_of_dvd x (word_size_dvd_64 w)

private theorem word_sub_wrap_mod (w : IxCC.Src.Width) {a b : Nat} (hb : b < w.size) :
    ((2 ^ 64 - b + a) % 2 ^ 64) % w.size = (w.size - b + a) % w.size := by
  rw [word_mod_64_mod_width]
  cases w <;> simp only [IxCC.Src.Width.size, IxCC.Src.Width.bits] at hb ⊢ <;> omega

private theorem evalExpr_checkWidthE_backward
    {prog : MutProgram F} (hp : PrimSpec.HasPrims prog) (sc : PrimSpec.SmallCast F)
    {locals : MutEnvironment F Nat} {w : IxCC.Src.Width} {loVar hiVar : String}
    {lo hi : F} {a : Nat} {cont : MutExpr Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {mvRes : MutSourceValue F}
    (ha : PrimSpec.U64Val lo hi a)
    (hlo : locals.find? (·.1 == loVar) = some (loVar, .field lo))
    (hhi : locals.find? (·.1 == hiVar) = some (hiVar, .field hi))
    (hev : EvalExpr prog locals ((checkWidthE w loVar hiVar cont).map Nat.cast)
      (heap, ram) mvRes (heap', ram')) :
    a < w.size ∧
    EvalExpr prog locals (cont.map Nat.cast) (heap, ram) mvRes (heap', ram') := by
  cases w with
  | w64 => exact ⟨ha.lt, hev⟩
  | w8 =>
    simp only [checkWidthE, seqE, varE, MutExpr.map, MutPattern.map, List.map_cons,
      List.map_nil] at hev
    obtain ⟨_, mid, hcall, hcont⟩ := evalExpr_seq_inv hev
    rcases mid with ⟨hm, rm⟩
    obtain ⟨v1, v2, _, _, hv1, hv2, hfn⟩ := evalExpr_call2_inv hcall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 hlo
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 hhi
    obtain ⟨rfl, rfl, _, hlt⟩ := PrimSpec.p_check_w8_sound hp sc ha hfn
    exact ⟨hlt, hcont⟩
  | w16 =>
    simp only [checkWidthE, seqE, varE, MutExpr.map, MutPattern.map, List.map_cons,
      List.map_nil] at hev
    obtain ⟨_, mid, hcall, hcont⟩ := evalExpr_seq_inv hev
    rcases mid with ⟨hm, rm⟩
    obtain ⟨v1, v2, _, _, hv1, hv2, hfn⟩ := evalExpr_call2_inv hcall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 hlo
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 hhi
    obtain ⟨rfl, rfl, _, hlt⟩ := PrimSpec.p_check_w16_sound hp sc ha hfn
    exact ⟨hlt, hcont⟩
  | w32 =>
    simp only [checkWidthE, seqE, varE, MutExpr.map, MutPattern.map, List.map_cons,
      List.map_nil] at hev
    obtain ⟨_, mid, hcall, hcont⟩ := evalExpr_seq_inv hev
    rcases mid with ⟨hm, rm⟩
    obtain ⟨v1, v2, _, _, hv1, hv2, hfn⟩ := evalExpr_call2_inv hcall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 hlo
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 hhi
    obtain ⟨rfl, rfl, _, hlt⟩ := PrimSpec.p_check_w32_sound hp sc ha hfn
    exact ⟨hlt, hcont⟩

private theorem evalExpr_maskWidthE_backward
    {prog : MutProgram F} {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    (hp : PrimSpec.HasPrims prog) (sc : PrimSpec.SmallCast F)
    {locals : MutEnvironment F Nat} {w : IxCC.Src.Width} {loVar hiVar : String}
    {lo hi : F} {a : Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {mvRes : MutSourceValue F}
    (ha : PrimSpec.U64Val lo hi a)
    (hlo : locals.find? (·.1 == loVar) = some (loVar, .field lo))
    (hhi : locals.find? (·.1 == hiVar) = some (hiVar, .field hi))
    (hev : EvalExpr prog locals ((maskWidthE w (varE loVar) (varE hiVar)).map Nat.cast)
      (heap, ram) mvRes (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
    EncVal ctors cellAddr cellClass (.imm (.lit (.nat (a % w.size)))) mvRes := by
  cases w with
  | w64 =>
    simp only [maskWidthE, valNE, varE, MutExpr.map, List.map_cons, List.map_nil] at hev
    obtain ⟨v1, v2, _, hv1, hv2, rfl⟩ := evalExpr_construct2_inv hev
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 hlo
    obtain ⟨rfl, hst⟩ := evalExpr_var_eq hv2 hhi
    cases hst
    have hmod : a % (IxCC.Src.Width.w64).size = a := Nat.mod_eq_of_lt ha.lt
    rw [hmod]
    exact ⟨rfl, rfl, .nat ha⟩
  | w8 =>
    simp only [maskWidthE, valNE, varE, MutExpr.map, MutPattern.map, List.map_cons,
      List.map_nil] at hev
    obtain ⟨vsM, bsM, midM, hcall, hpat, hval⟩ := evalExpr_letTuple_inv hev
    rcases midM with ⟨hm, rm⟩
    obtain ⟨v1, v2, _, _, hv1, hv2, hfn⟩ := evalExpr_call2_inv hcall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 hlo
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 hhi
    obtain ⟨rfl, rfl, rlo, rhi, hres, hU⟩ := PrimSpec.p_mask8_sound hp sc ha hfn
    simp only [MutValue.tuple.injEq] at hres; subst hres
    simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind,
      pure, List.cons_append, List.nil_append, Option.some.injEq] at hpat
    subst hpat
    obtain ⟨w1, w2, _, hw1, hw2, rfl⟩ := evalExpr_construct2_inv hval
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hw1 rfl
    obtain ⟨rfl, hst⟩ := evalExpr_var_eq hw2 rfl
    cases hst
    exact ⟨rfl, rfl, .nat hU⟩
  | w16 =>
    simp only [maskWidthE, valNE, varE, MutExpr.map, MutPattern.map, List.map_cons,
      List.map_nil] at hev
    obtain ⟨vsM, bsM, midM, hcall, hpat, hval⟩ := evalExpr_letTuple_inv hev
    rcases midM with ⟨hm, rm⟩
    obtain ⟨v1, v2, _, _, hv1, hv2, hfn⟩ := evalExpr_call2_inv hcall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 hlo
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 hhi
    obtain ⟨rfl, rfl, rlo, rhi, hres, hU⟩ := PrimSpec.p_mask16_sound hp sc ha hfn
    simp only [MutValue.tuple.injEq] at hres; subst hres
    simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind,
      pure, List.cons_append, List.nil_append, Option.some.injEq] at hpat
    subst hpat
    obtain ⟨w1, w2, _, hw1, hw2, rfl⟩ := evalExpr_construct2_inv hval
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hw1 rfl
    obtain ⟨rfl, hst⟩ := evalExpr_var_eq hw2 rfl
    cases hst
    exact ⟨rfl, rfl, .nat hU⟩
  | w32 =>
    simp only [maskWidthE, valNE, varE, litE, MutExpr.map, List.map_cons, List.map_nil] at hev
    obtain ⟨v1, v2, _, hv1, hv2, rfl⟩ := evalExpr_construct2_inv hev
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 hlo
    obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hv2
    cases hst
    have hU : PrimSpec.U64Val lo ((0 : Nat) : F) (a % (IxCC.Src.Width.w32).size) := by
      rw [ha.2.1]
      exact PrimSpec.U64Val.of_lt_limb (Nat.mod_lt a (by decide : 0 < 2 ^ 32))
    exact ⟨rfl, rfl, .nat hU⟩

private theorem evalExpr_wordBinBody_backward
    {prog : MutProgram F} {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    (hp : PrimSpec.HasPrims prog) (sc : PrimSpec.SmallCast F)
    {locals : MutEnvironment F Nat} {w : IxCC.Src.Width} {op : IxCC.Src.WordOp}
    {alo ahi blo bhi : F} {a b : Nat} {body : MutExpr Nat}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {mvRes : MutSourceValue F}
    (ha : PrimSpec.U64Val alo ahi a) (hb : PrimSpec.U64Val blo bhi b)
    (haLt : a < w.size) (hbLt : b < w.size)
    (hloA : locals.find? (·.1 == "_alo") = some ("_alo", .field alo))
    (hhiA : locals.find? (·.1 == "_ahi") = some ("_ahi", .field ahi))
    (hloB : locals.find? (·.1 == "_blo") = some ("_blo", .field blo))
    (hhiB : locals.find? (·.1 == "_bhi") = some ("_bhi", .field bhi))
    (hwb : wordBinBody w op = .ok body)
    (hev : EvalExpr prog locals (body.map Nat.cast) (heap, ram) mvRes (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
    op.arity = 2 ∧ op.isDecision = false ∧
    EncVal ctors cellAddr cellClass (.imm (.lit (.nat (op.eval w a b).val))) mvRes := by
  cases op with
  | add | sub | mul =>
    all_goals
      simp only [wordBinBody, pure, Except.pure, Except.ok.injEq] at hwb
      subst hwb
      simp only [MutExpr.map, MutPattern.map, varE, List.map_cons, List.map_nil] at hev
      obtain ⟨vsR, bsR, midR, hcall, hpat, hmask⟩ := evalExpr_letTuple_inv hev
      rcases midR with ⟨hm, rm⟩
      obtain ⟨v1, v2, v3, v4, _, _, _, _, hv1, hv2, hv3, hv4, hfn⟩ := evalExpr_call4_inv hcall
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 hloA
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 hhiA
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 hloB
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv4 hhiB
      first
        | (obtain ⟨rfl, rfl, rlo, rhi, hres, hU⟩ := PrimSpec.p_u64_add_wrap_sound hp sc ha hb hfn)
        | (obtain ⟨rfl, rfl, rlo, rhi, hres, hU⟩ := PrimSpec.p_u64_sub_wrap_sound hp sc ha hb hfn)
        | (obtain ⟨rfl, rfl, rlo, rhi, hres, hU⟩ := PrimSpec.p_u64_mul_wrap_sound hp sc ha hb hfn)
      simp only [MutValue.tuple.injEq] at hres; subst hres
      simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind,
        pure, List.cons_append, List.nil_append, Option.some.injEq] at hpat
      subst hpat
      obtain ⟨rfl, rfl, henc⟩ := evalExpr_maskWidthE_backward (ctors := ctors)
        (cellAddr := cellAddr) (cellClass := cellClass) hp sc hU rfl rfl hmask
      refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      first
        | (rw [word_mod_64_mod_width] at henc; exact henc)
        | (rw [word_sub_wrap_mod w hbLt] at henc; exact henc)
  | div | mod =>
    all_goals
      simp only [wordBinBody, pure, Except.pure, Except.ok.injEq] at hwb
      subst hwb
      simp only [MutExpr.map, MutPattern.map, varE, valNE, List.map_cons, List.map_nil] at hev
      obtain ⟨vsR, bsR, midR, hcall, hpat, hval⟩ := evalExpr_letTuple_inv hev
      rcases midR with ⟨hm, rm⟩
      obtain ⟨v1, v2, v3, v4, _, _, _, _, hv1, hv2, hv3, hv4, hfn⟩ := evalExpr_call4_inv hcall
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 hloA
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 hhiA
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 hloB
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv4 hhiB
      first
        | (obtain ⟨rfl, rfl, _, ⟨rlo, rhi, hres, hU⟩, _⟩ := PrimSpec.p_div_sound hp sc ha hb hfn)
        | (obtain ⟨rfl, rfl, _, ⟨rlo, rhi, hres, hU⟩, _⟩ := PrimSpec.p_mod_sound hp sc ha hb hfn)
      simp only [MutValue.tuple.injEq] at hres; subst hres
      simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind,
        pure, List.cons_append, List.nil_append, Option.some.injEq] at hpat
      subst hpat
      obtain ⟨w1, w2, _, hw1, hw2, rfl⟩ := evalExpr_construct2_inv hval
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hw1 rfl
      obtain ⟨rfl, hst⟩ := evalExpr_var_eq hw2 rfl
      cases hst
      exact ⟨rfl, rfl, rfl, rfl, .nat hU⟩
  | land | lor | xor =>
    all_goals
      by_cases hw64 : w = .w64
      · subst hw64
        simp only [wordBinBody, beq_self_eq_true, ↓reduceIte, pure, Except.pure,
          Except.ok.injEq] at hwb
        subst hwb
        simp only [MutExpr.map, MutPattern.map, varE, valNE, List.map_cons, List.map_nil] at hev
        obtain ⟨vsR, bsR, midR, hcall, hpat, hval⟩ := evalExpr_letTuple_inv hev
        rcases midR with ⟨hm, rm⟩
        obtain ⟨v1, v2, v3, v4, _, _, _, _, hv1, hv2, hv3, hv4, hfn⟩ := evalExpr_call4_inv hcall
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 hloA
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 hhiA
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 hloB
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv4 hhiB
        first
          | (obtain ⟨rfl, rfl, _, ⟨rlo, rhi, hres, hU⟩, _⟩ := PrimSpec.p_land_sound hp sc ha hb hfn)
          | (obtain ⟨rfl, rfl, _, ⟨rlo, rhi, hres, hU⟩, _⟩ := PrimSpec.p_lor_sound hp sc ha hb hfn)
          | (obtain ⟨rfl, rfl, _, ⟨rlo, rhi, hres, hU⟩, _⟩ := PrimSpec.p_xor_sound hp sc ha hb hfn)
        simp only [MutValue.tuple.injEq] at hres; subst hres
        simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind,
          pure, List.cons_append, List.nil_append, Option.some.injEq] at hpat
        subst hpat
        obtain ⟨w1, w2, _, hw1, hw2, rfl⟩ := evalExpr_construct2_inv hval
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hw1 rfl
        obtain ⟨rfl, hst⟩ := evalExpr_var_eq hw2 rfl
        cases hst
        exact ⟨rfl, rfl, rfl, rfl, .nat hU⟩
      · have hwNe : (w == .w64) = false := beq_false_of_ne hw64
        have hwLe : w.size ≤ limbLimit := by
          cases w <;> simp [IxCC.Src.Width.size, IxCC.Src.Width.bits, limbLimit] at hw64 ⊢
        have haLimb : a < limbLimit := Nat.lt_of_lt_of_le haLt hwLe
        have hbLimb : b < limbLimit := Nat.lt_of_lt_of_le hbLt hwLe
        have haloEq : alo = (a : F) := by rw [ha.2.1, Nat.mod_eq_of_lt (show a < 2 ^ 32 from haLimb)]
        have hbloEq : blo = (b : F) := by rw [hb.2.1, Nat.mod_eq_of_lt (show b < 2 ^ 32 from hbLimb)]
        simp only [wordBinBody, hwNe, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          Except.ok.injEq] at hwb
        subst hwb
        simp only [letE, MutExpr.map, MutPattern.map, varE, valNE, litE,
          List.map_cons, List.map_nil] at hev
        obtain ⟨vR, midR, hcall, hval⟩ := evalExpr_letBind_inv hev
        rcases midR with ⟨hm, rm⟩
        obtain ⟨v1, v2, _, _, hv1, hv2, hfn⟩ := evalExpr_call2_inv hcall
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 hloA
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 hloB
        rw [haloEq, hbloEq] at hfn
        first
          | (obtain ⟨rfl, rfl, hltR, rfl⟩ := PrimSpec.p_land32_sound hp sc haLimb hbLimb hfn)
          | (obtain ⟨rfl, rfl, hltR, rfl⟩ := PrimSpec.p_lor32_sound hp sc haLimb hbLimb hfn)
          | (obtain ⟨rfl, rfl, hltR, rfl⟩ := PrimSpec.p_xor32_sound hp sc haLimb hbLimb hfn)
        obtain ⟨w1, w2, _, hw1, hw2, rfl⟩ := evalExpr_construct2_inv hval
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hw1 rfl
        obtain ⟨rfl, hst⟩ := evalExpr_literal_inv hw2
        cases hst
        exact ⟨rfl, rfl, rfl, rfl, .nat (PrimSpec.U64Val.of_lt_limb hltR)⟩
  | shiftLeft =>
    simp only [wordBinBody, pure, Except.pure, Except.ok.injEq] at hwb
    subst hwb
    simp only [MutExpr.map, MutPattern.map, varE, litE, List.map_cons, List.map_nil] at hev
    obtain ⟨vsR, bsR, midR, hcall, hpat, hmask⟩ := evalExpr_letTuple_inv hev
    rcases midR with ⟨hm, rm⟩
    obtain ⟨v1, v2, v3, v4, v5, _, _, _, _, _, hv1, hv2, hv3, hv4, hv5, hfn⟩ := evalExpr_call5_inv hcall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 hloA
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 hhiA
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 hloB
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv4 hhiB
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv5
    obtain ⟨rfl, rfl, rlo, rhi, hres, hU⟩ := PrimSpec.p_u64_shl_wrap_sound hp sc w ha hb hfn
    simp only [MutValue.tuple.injEq] at hres; subst hres
    simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind,
      pure, List.cons_append, List.nil_append, Option.some.injEq] at hpat
    subst hpat
    obtain ⟨rfl, rfl, henc⟩ := evalExpr_maskWidthE_backward (ctors := ctors)
      (cellAddr := cellAddr) (cellClass := cellClass) hp sc hU rfl rfl hmask
    rw [word_mod_64_mod_width] at henc
    exact ⟨rfl, rfl, rfl, rfl, henc⟩
  | shiftRight =>
    simp only [wordBinBody, pure, Except.pure, Except.ok.injEq] at hwb
    subst hwb
    simp only [MutExpr.map, MutPattern.map, varE, litE, valNE, List.map_cons, List.map_nil] at hev
    obtain ⟨vsR, bsR, midR, hcall, hpat, hval⟩ := evalExpr_letTuple_inv hev
    rcases midR with ⟨hm, rm⟩
    obtain ⟨v1, v2, v3, v4, v5, _, _, _, _, _, hv1, hv2, hv3, hv4, hv5, hfn⟩ := evalExpr_call5_inv hcall
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 hloA
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 hhiA
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 hloB
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv4 hhiB
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv5
    obtain ⟨rfl, rfl, rlo, rhi, hres, hU⟩ := PrimSpec.p_u64_shr_wrap_sound hp sc w ha hb hfn
    simp only [MutValue.tuple.injEq] at hres; subst hres
    simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind,
      pure, List.cons_append, List.nil_append, Option.some.injEq] at hpat
    subst hpat
    obtain ⟨w1, w2, _, hw1, hw2, rfl⟩ := evalExpr_construct2_inv hval
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hw1 rfl
    obtain ⟨rfl, hst⟩ := evalExpr_var_eq hw2 rfl
    cases hst
    exact ⟨rfl, rfl, rfl, rfl, .nat hU⟩
  | complement | neg | decEq | decLt | decLe | ofNat | toNat | convert _
  | clz64 | mulWideLo | mulWideHi | divWideQ | divWideR
  | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
    simp [wordBinBody, throw, throwThe, MonadExceptOf.throw] at hwb

private theorem evalExpr_wordPrimE_backward
    {prog : MutProgram F} {cx : Cx} {listInfo : Option (Nat × Nat)}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv cx.F.ctors listInfo prog)
    {H : IxCC.Own.Heap false} {Γ : Ctx}
    {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env} {vm : VarMap}
    {φ : Nat → Option Nat} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {locals : MutEnvironment F Nat}
    {w : IxCC.Src.Width} {wop : IxCC.Src.WordOp} {args : List IxCC.Fir.Arg} {e : MutExpr Nat}
    {mvRes : MutSourceValue F} {heap heap' : MutHeap F} {ram ram' : MutRam F}
    (hden : ∀ x, Γ.avail x = true → ∃ v w, ρo.get? x = some v ∧ ρf.get? x = some w ∧
      IxCC.Own.Proof.Den H v w)
    (henv : ∀ x nm v, vm.lookup x = some nm → Γ.avail x = true → ρo.get? x = some v →
      ∃ pv mv, locals.find? (·.1 == nm) = some (nm, mv) ∧
        ValRel φ v pv ∧ EncVal cx.F.ctors cellAddr cellClass pv mv ∧ PhysVal.canonicalCtor cx.F.ctors pv)
    (hwp : wordPrimE vm w wop args = .ok e)
    (hav : ∀ y, IxCC.Fir.Arg.var y ∈ args → Γ.avail y = true)
    (hev : EvalExpr prog locals (e.map Nat.cast) (heap, ram) mvRes (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
    ∃ v wv,
      IxCC.Fir.evalRhs cx.F ρf (.prim (.word w wop) args) = .ok wv ∧
      IxCC.Own.Plain.evalRhs { ctors := cx.F.ctors, known := cx.F.known } ρo H
        (.prim (.word w wop) args) = .ok (v, H) ∧
      IxCC.Own.Proof.Den H v wv ∧
      ValRel φ v (.imm v) ∧
      EncVal cx.F.ctors cellAddr cellClass (.imm v) mvRes ∧
      PhysVal.canonicalCtor cx.F.ctors (.imm v) := by
  unfold wordPrimE at hwp
  by_cases hbad : (wop.isDecision || wop.isLimb) = true
  · simp [hbad, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hwp
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hwp
    by_cases hlen : (args.length == wop.arity) = true
    · simp only [hlen, ↓reduceIte] at hwp
      have hargsLen : args.length = wop.arity := beq_iff_eq.mp hlen
      obtain ⟨argEs, hargsE, hrest⟩ := Aiur.except_bind_ok.mp hwp
      cases wop with
      | decEq | decLt | decLe | clz64 | mulWideLo | mulWideHi | divWideQ | divWideR
      | addCarryLo | addCarryOut | subBorrowLo | subBorrowOut =>
        simp [IxCC.Src.WordOp.isDecision, IxCC.Src.WordOp.isLimb] at hbad
      | ofNat =>
        rcases args with _ | ⟨a, _ | _⟩
        · simp [IxCC.Src.WordOp.arity] at hargsLen
        · obtain ⟨ea, hea, rfl⟩ := argsE_singleton_ok hargsE
          simp only [Except.ok.injEq] at hrest; subst hrest
          simp only [MutExpr.map, MutPattern.map, pValN, List.map_cons, List.map_nil] at hev
          cases hev with
          | matchValue hva hsel hbr =>
            obtain ⟨hmid, va, wa, pva, hvao, hwaf, hdva, hvra, henca, _⟩ :=
              evalExpr_argE_backward hden henv hea (fun y hy => hav y (hy ▸ List.mem_cons_self)) hva
            rw [hmid] at hbr
            cases henca with
            | ctor0 _ _ _ _ | arr0 | ptr _ | erased =>
              simp [selectArm, MutPattern.bindings] at hsel
              obtain ⟨rfl, rfl⟩ := hsel; exact False.elim (trapValE_impossible hbr)
            | @nat na alo ahi hUa =>
              have hvaEq : va = .lit (.nat na) := by
                cases va <;> simp [ValRel] at hvra; exact congrArg RVal.lit hvra.symm
              subst hvaEq
              have hwaEq : wa = .lit (.nat na) := by
                simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
                  Option.some.injEq] at hdva; exact hdva.symm
              subst hwaEq
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
                pure, List.cons_append, List.nil_append] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨rfl, rfl, hencRes⟩ := evalExpr_maskWidthE_backward (ctors := cx.F.ctors)
                (cellAddr := cellAddr) (cellClass := cellClass) rt.hasPrims sc hUa rfl rfl hbr
              have hsem : IxCC.Lam.Prim.sem (.word w .ofNat) [na] = some (.nat (na % w.size)) := by
                simp [IxCC.Lam.Prim.sem, IxCC.Lam.wordSem, IxCC.Src.WordOp.arity,
                  IxCC.Src.WordOp.isDecision, IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val]
              refine ⟨rfl, rfl, .lit (.nat (na % w.size)), .lit (.nat (na % w.size)), ?_, ?_,
                IxCC.Own.Proof.den_lit H _, rfl, hencRes, trivial⟩
              · simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, hwaf, IxCC.Fir.primResult,
                  IxCC.Fir.natArgs, hsem]
              · rw [IxCC.Own.Plain.evalRhs_of_not_arr _ _ _ (r := .prim (.word w .ofNat) [a]) rfl]
                simp [IxCC.Own.evalRhs, IxCC.Own.evalArgs, hvao, IxCC.Own.primResult,
                  IxCC.Own.natArgs, hsem, IxCC.Sem.Result.map]
        · simp [IxCC.Src.WordOp.arity] at hargsLen
      | toNat =>
        rcases args with _ | ⟨a, _ | _⟩
        · simp [IxCC.Src.WordOp.arity] at hargsLen
        · obtain ⟨ea, hea, rfl⟩ := argsE_singleton_ok hargsE
          simp only [Except.ok.injEq] at hrest; subst hrest
          simp only [MutExpr.map, MutPattern.map, pValN, List.map_cons, List.map_nil] at hev
          cases hev with
          | matchValue hva hsel hbr =>
            obtain ⟨hmid, va, wa, pva, hvao, hwaf, hdva, hvra, henca, _⟩ :=
              evalExpr_argE_backward hden henv hea (fun y hy => hav y (hy ▸ List.mem_cons_self)) hva
            rw [hmid] at hbr
            cases henca with
            | ctor0 _ _ _ _ | arr0 | ptr _ | erased =>
              simp [selectArm, MutPattern.bindings] at hsel
              obtain ⟨rfl, rfl⟩ := hsel; exact False.elim (trapValE_impossible hbr)
            | @nat na alo ahi hUa =>
              have hvaEq : va = .lit (.nat na) := by
                cases va <;> simp [ValRel] at hvra; exact congrArg RVal.lit hvra.symm
              subst hvaEq
              have hwaEq : wa = .lit (.nat na) := by
                simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
                  Option.some.injEq] at hdva; exact hdva.symm
              subst hwaEq
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
                pure, List.cons_append, List.nil_append] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨haLt, hcont⟩ := evalExpr_checkWidthE_backward rt.hasPrims sc hUa rfl rfl hbr
              simp only [valNE, varE, MutExpr.map, List.map_cons, List.map_nil] at hcont
              obtain ⟨w1, w2, _, hw1, hw2, rfl⟩ := evalExpr_construct2_inv hcont
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hw1 rfl
              obtain ⟨rfl, hst⟩ := evalExpr_var_eq hw2 rfl
              cases hst
              have hsem : IxCC.Lam.Prim.sem (.word w .toNat) [na] = some (.nat na) := by
                simp [IxCC.Lam.Prim.sem, IxCC.Lam.wordSem, IxCC.Src.WordOp.arity,
                  IxCC.Src.WordOp.isDecision, IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, haLt]
              refine ⟨rfl, rfl, .lit (.nat na), .lit (.nat na), ?_, ?_,
                IxCC.Own.Proof.den_lit H _, rfl, .nat hUa, trivial⟩
              · simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, hwaf, IxCC.Fir.primResult,
                  IxCC.Fir.natArgs, hsem]
              · rw [IxCC.Own.Plain.evalRhs_of_not_arr _ _ _ (r := .prim (.word w .toNat) [a]) rfl]
                simp [IxCC.Own.evalRhs, IxCC.Own.evalArgs, hvao, IxCC.Own.primResult,
                  IxCC.Own.natArgs, hsem, IxCC.Sem.Result.map]
        · simp [IxCC.Src.WordOp.arity] at hargsLen
      | convert w' =>
        rcases args with _ | ⟨a, _ | _⟩
        · simp [IxCC.Src.WordOp.arity] at hargsLen
        · obtain ⟨ea, hea, rfl⟩ := argsE_singleton_ok hargsE
          simp only [Except.ok.injEq] at hrest; subst hrest
          simp only [MutExpr.map, MutPattern.map, pValN, List.map_cons, List.map_nil] at hev
          cases hev with
          | matchValue hva hsel hbr =>
            obtain ⟨hmid, va, wa, pva, hvao, hwaf, hdva, hvra, henca, _⟩ :=
              evalExpr_argE_backward hden henv hea (fun y hy => hav y (hy ▸ List.mem_cons_self)) hva
            rw [hmid] at hbr
            cases henca with
            | ctor0 _ _ _ _ | arr0 | ptr _ | erased =>
              simp [selectArm, MutPattern.bindings] at hsel
              obtain ⟨rfl, rfl⟩ := hsel; exact False.elim (trapValE_impossible hbr)
            | @nat na alo ahi hUa =>
              have hvaEq : va = .lit (.nat na) := by
                cases va <;> simp [ValRel] at hvra; exact congrArg RVal.lit hvra.symm
              subst hvaEq
              have hwaEq : wa = .lit (.nat na) := by
                simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
                  Option.some.injEq] at hdva; exact hdva.symm
              subst hwaEq
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
                pure, List.cons_append, List.nil_append] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨haLt, hcont⟩ := evalExpr_checkWidthE_backward rt.hasPrims sc hUa rfl rfl hbr
              by_cases hle : w.bits ≤ w'.bits
              · simp only [hle, ↓reduceIte, valNE, varE, MutExpr.map, List.map_cons, List.map_nil] at hcont
                obtain ⟨w1, w2, _, hw1, hw2, rfl⟩ := evalExpr_construct2_inv hcont
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hw1 rfl
                obtain ⟨rfl, hst⟩ := evalExpr_var_eq hw2 rfl
                cases hst
                have hsem : IxCC.Lam.Prim.sem (.word w (.convert w')) [na] = some (.nat na) := by
                  simp [IxCC.Lam.Prim.sem, IxCC.Lam.wordSem, IxCC.Src.WordOp.arity,
                    IxCC.Src.WordOp.isDecision, IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val,
                    haLt, hle]
                refine ⟨rfl, rfl, .lit (.nat na), .lit (.nat na), ?_, ?_,
                  IxCC.Own.Proof.den_lit H _, rfl, .nat hUa, trivial⟩
                · simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, hwaf, IxCC.Fir.primResult,
                    IxCC.Fir.natArgs, hsem]
                · rw [IxCC.Own.Plain.evalRhs_of_not_arr _ _ _ (r := .prim (.word w (.convert w')) [a]) rfl]
                  simp [IxCC.Own.evalRhs, IxCC.Own.evalArgs, hvao, IxCC.Own.primResult,
                    IxCC.Own.natArgs, hsem, IxCC.Sem.Result.map]
              · simp only [hle, ↓reduceIte] at hcont
                obtain ⟨rfl, rfl, hencRes⟩ := evalExpr_maskWidthE_backward (ctors := cx.F.ctors)
                  (cellAddr := cellAddr) (cellClass := cellClass) rt.hasPrims sc hUa rfl rfl hcont
                have hsem : IxCC.Lam.Prim.sem (.word w (.convert w')) [na] = some (.nat (na % w'.size)) := by
                  simp [IxCC.Lam.Prim.sem, IxCC.Lam.wordSem, IxCC.Src.WordOp.arity,
                    IxCC.Src.WordOp.isDecision, IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val,
                    haLt, hle]
                refine ⟨rfl, rfl, .lit (.nat (na % w'.size)), .lit (.nat (na % w'.size)), ?_, ?_,
                  IxCC.Own.Proof.den_lit H _, rfl, hencRes, trivial⟩
                · simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, hwaf, IxCC.Fir.primResult,
                    IxCC.Fir.natArgs, hsem]
                · rw [IxCC.Own.Plain.evalRhs_of_not_arr _ _ _ (r := .prim (.word w (.convert w')) [a]) rfl]
                  simp [IxCC.Own.evalRhs, IxCC.Own.evalArgs, hvao, IxCC.Own.primResult,
                    IxCC.Own.natArgs, hsem, IxCC.Sem.Result.map]
        · simp [IxCC.Src.WordOp.arity] at hargsLen
      | complement =>
        rcases args with _ | ⟨a, _ | _⟩
        · simp [IxCC.Src.WordOp.arity] at hargsLen
        · obtain ⟨ea, hea, rfl⟩ := argsE_singleton_ok hargsE
          simp only [Except.ok.injEq] at hrest; subst hrest
          simp only [MutExpr.map, MutPattern.map, pValN, List.map_cons, List.map_nil] at hev
          cases hev with
          | matchValue hva hsel hbr =>
            obtain ⟨hmid, va, wa, pva, hvao, hwaf, hdva, hvra, henca, _⟩ :=
              evalExpr_argE_backward hden henv hea (fun y hy => hav y (hy ▸ List.mem_cons_self)) hva
            rw [hmid] at hbr
            cases henca with
            | ctor0 _ _ _ _ | arr0 | ptr _ | erased =>
              simp [selectArm, MutPattern.bindings] at hsel
              obtain ⟨rfl, rfl⟩ := hsel; exact False.elim (trapValE_impossible hbr)
            | @nat na alo ahi hUa =>
              have hvaEq : va = .lit (.nat na) := by
                cases va <;> simp [ValRel] at hvra; exact congrArg RVal.lit hvra.symm
              subst hvaEq
              have hwaEq : wa = .lit (.nat na) := by
                simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
                  Option.some.injEq] at hdva; exact hdva.symm
              subst hwaEq
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
                pure, List.cons_append, List.nil_append] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨haLt, hcont⟩ := evalExpr_checkWidthE_backward rt.hasPrims sc hUa rfl rfl hbr
              simp only [MutExpr.map, MutPattern.map, varE, litE, valNE, List.map_cons,
                List.map_nil] at hcont
              obtain ⟨vsR, bsR, midR, hcall, hpat, hval⟩ := evalExpr_letTuple_inv hcont
              rcases midR with ⟨hm, rm⟩
              obtain ⟨v1, v2, v3, v4, _, _, _, _, hv1, hv2, hv3, hv4, hfn⟩ := evalExpr_call4_inv hcall
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv3
              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv4
              have hmaskLt : w.size - 1 < natLimit := by
                cases w <;> simp [IxCC.Src.Width.size, IxCC.Src.Width.bits, natLimit]
              have hUmask : PrimSpec.U64Val (((w.size - 1) % limbLimit : Nat) : F)
                  (((w.size - 1) / limbLimit : Nat) : F) (w.size - 1) :=
                PrimSpec.U64Val.of_lt_natLimit hmaskLt
              obtain ⟨rfl, rfl, _, ⟨rlo, rhi, hres, hUr⟩, _⟩ :=
                PrimSpec.p_xor_sound rt.hasPrims sc hUa hUmask hfn
              simp only [MutValue.tuple.injEq] at hres; subst hres
              simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind,
                pure, List.cons_append, List.nil_append, Option.some.injEq] at hpat
              subst hpat
              obtain ⟨w1, w2, _, hw1, hw2, rfl⟩ := evalExpr_construct2_inv hval
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hw1 rfl
              obtain ⟨rfl, hst⟩ := evalExpr_var_eq hw2 rfl
              cases hst
              rw [Nat.xor_comm] at hUr
              have hsem : IxCC.Lam.Prim.sem (.word w .complement) [na] =
                  some (.nat ((w.size - 1) ^^^ na)) := by
                simp [IxCC.Lam.Prim.sem, IxCC.Lam.wordSem, IxCC.Src.WordOp.arity,
                  IxCC.Src.WordOp.isDecision, IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, haLt]
              refine ⟨rfl, rfl, .lit (.nat ((w.size - 1) ^^^ na)), .lit (.nat ((w.size - 1) ^^^ na)),
                ?_, ?_, IxCC.Own.Proof.den_lit H _, rfl, .nat hUr, trivial⟩
              · simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, hwaf, IxCC.Fir.primResult,
                  IxCC.Fir.natArgs, hsem]
              · rw [IxCC.Own.Plain.evalRhs_of_not_arr _ _ _ (r := .prim (.word w .complement) [a]) rfl]
                simp [IxCC.Own.evalRhs, IxCC.Own.evalArgs, hvao, IxCC.Own.primResult,
                  IxCC.Own.natArgs, hsem, IxCC.Sem.Result.map]
        · simp [IxCC.Src.WordOp.arity] at hargsLen
      | neg =>
        rcases args with _ | ⟨a, _ | _⟩
        · simp [IxCC.Src.WordOp.arity] at hargsLen
        · obtain ⟨ea, hea, rfl⟩ := argsE_singleton_ok hargsE
          simp only [Except.ok.injEq] at hrest; subst hrest
          simp only [MutExpr.map, MutPattern.map, pValN, List.map_cons, List.map_nil] at hev
          cases hev with
          | matchValue hva hsel hbr =>
            obtain ⟨hmid, va, wa, pva, hvao, hwaf, hdva, hvra, henca, _⟩ :=
              evalExpr_argE_backward hden henv hea (fun y hy => hav y (hy ▸ List.mem_cons_self)) hva
            rw [hmid] at hbr
            cases henca with
            | ctor0 _ _ _ _ | arr0 | ptr _ | erased =>
              simp [selectArm, MutPattern.bindings] at hsel
              obtain ⟨rfl, rfl⟩ := hsel; exact False.elim (trapValE_impossible hbr)
            | @nat na alo ahi hUa =>
              have hvaEq : va = .lit (.nat na) := by
                cases va <;> simp [ValRel] at hvra; exact congrArg RVal.lit hvra.symm
              subst hvaEq
              have hwaEq : wa = .lit (.nat na) := by
                simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
                  Option.some.injEq] at hdva; exact hdva.symm
              subst hwaEq
              simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
                pure, List.cons_append, List.nil_append] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              obtain ⟨haLt, hcont⟩ := evalExpr_checkWidthE_backward rt.hasPrims sc hUa rfl rfl hbr
              simp only [MutExpr.map, MutPattern.map, varE, litE, List.map_cons, List.map_nil] at hcont
              obtain ⟨vsR, bsR, midR, hcall, hpat, hmask⟩ := evalExpr_letTuple_inv hcont
              rcases midR with ⟨hm, rm⟩
              obtain ⟨v1, v2, v3, v4, _, _, _, _, hv1, hv2, hv3, hv4, hfn⟩ := evalExpr_call4_inv hcall
              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
              obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv2
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv4 rfl
              obtain ⟨rfl, rfl, rlo, rhi, hres, hUr⟩ :=
                PrimSpec.p_u64_sub_wrap_sound rt.hasPrims sc PrimSpec.U64Val.zero hUa hfn
              simp only [MutValue.tuple.injEq] at hres; subst hres
              simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind,
                pure, List.cons_append, List.nil_append, Option.some.injEq] at hpat
              subst hpat
              obtain ⟨rfl, rfl, hencRes⟩ := evalExpr_maskWidthE_backward (ctors := cx.F.ctors)
                (cellAddr := cellAddr) (cellClass := cellClass) rt.hasPrims sc hUr rfl rfl hmask
              have hnegEq : ((2 ^ 64 - na + 0) % 2 ^ 64) % w.size = (w.size - na) % w.size := by
                simpa using word_sub_wrap_mod w (a := 0) haLt
              rw [hnegEq] at hencRes
              have hsem : IxCC.Lam.Prim.sem (.word w .neg) [na] =
                  some (.nat ((w.size - na) % w.size)) := by
                simp [IxCC.Lam.Prim.sem, IxCC.Lam.wordSem, IxCC.Src.WordOp.arity,
                  IxCC.Src.WordOp.isDecision, IxCC.Src.WordOp.eval, IxCC.Src.WordResult.val, haLt]
              refine ⟨rfl, rfl, .lit (.nat ((w.size - na) % w.size)), .lit (.nat ((w.size - na) % w.size)),
                ?_, ?_, IxCC.Own.Proof.den_lit H _, rfl, hencRes, trivial⟩
              · simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, hwaf, IxCC.Fir.primResult,
                  IxCC.Fir.natArgs, hsem]
              · rw [IxCC.Own.Plain.evalRhs_of_not_arr _ _ _ (r := .prim (.word w .neg) [a]) rfl]
                simp [IxCC.Own.evalRhs, IxCC.Own.evalArgs, hvao, IxCC.Own.primResult,
                  IxCC.Own.natArgs, hsem, IxCC.Sem.Result.map]
        · simp [IxCC.Src.WordOp.arity] at hargsLen
      | add | sub | mul | div | mod | land | lor | xor | shiftLeft | shiftRight =>
        all_goals
          rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
          · simp [IxCC.Src.WordOp.arity] at hargsLen
          · simp [IxCC.Src.WordOp.arity] at hargsLen
          · obtain ⟨ea, eb, hea, heb, rfl⟩ := argsE_pair_ok hargsE
            simp only [] at hrest
            generalize hwb : wordBinBody w _ = wbRes at hrest
            rcases wbRes with _ | body
            · cases hrest
            simp only [Except.ok.injEq] at hrest
            subst hrest
            simp only [MutExpr.map, MutPattern.map, pValN, List.map_cons, List.map_nil] at hev
            cases hev with
            | matchValue htup hsel hbr =>
              obtain ⟨vA, vB, _, ha', hb', rfl⟩ := evalExpr_tuple2_inv htup
              obtain ⟨rfl, va, wa, pva, hvao, hwaf, hdva, hvra, henca, _⟩ :=
                evalExpr_argE_backward hden henv hea (fun y hy => hav y (hy ▸ List.mem_cons_self)) ha'
              obtain ⟨rfl, vb, wb, pvb, hvbo, hwbf, hdvb, hvrb, hencb, _⟩ :=
                evalExpr_argE_backward hden henv heb
                  (fun y hy => hav y (List.mem_cons_of_mem _ (hy ▸ List.mem_cons_self))) hb'
              cases henca with
              | ctor0 _ _ _ _ | arr0 | ptr _ | erased =>
                simp [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hsel
                obtain ⟨rfl, rfl⟩ := hsel; exact False.elim (trapValE_impossible hbr)
              | @nat na alo ahi hUa =>
                cases hencb with
                | ctor0 _ _ _ _ | arr0 | ptr _ | erased =>
                  simp [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hsel
                  obtain ⟨rfl, rfl⟩ := hsel; exact False.elim (trapValE_impossible hbr)
                | @nat nb blo bhi hUb =>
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
                    Option.bind, pure, List.cons_append, List.nil_append] at hsel
                  obtain ⟨rfl, rfl⟩ := hsel
                  obtain ⟨haLt, hbr1⟩ := evalExpr_checkWidthE_backward rt.hasPrims sc hUa rfl rfl hbr
                  obtain ⟨hbLt, hbr2⟩ := evalExpr_checkWidthE_backward rt.hasPrims sc hUb rfl rfl hbr1
                  obtain ⟨rfl, rfl, har2, hndec, hencRes⟩ :=
                    evalExpr_wordBinBody_backward (ctors := cx.F.ctors)
                      (cellAddr := cellAddr) (cellClass := cellClass)
                      rt.hasPrims sc hUa hUb haLt hbLt rfl rfl rfl rfl hwb hbr2
                  refine ⟨rfl, rfl, .lit (.nat _), .lit (.nat _), ?_, ?_,
                    IxCC.Own.Proof.den_lit H _, rfl, hencRes, trivial⟩
                  · simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, hwaf, hwbf, IxCC.Fir.primResult,
                      IxCC.Fir.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.wordSem, har2, hndec, haLt, hbLt]
                  · rw [IxCC.Own.Plain.evalRhs_of_not_arr _ _ _ (r := .prim (.word w _) [a, b]) rfl]
                    simp [IxCC.Own.evalRhs, IxCC.Own.evalArgs, hvao, hvbo, IxCC.Own.primResult,
                      IxCC.Own.natArgs, IxCC.Lam.Prim.sem, IxCC.Lam.wordSem, har2, hndec, haLt, hbLt,
                      IxCC.Sem.Result.map]
          · simp [IxCC.Src.WordOp.arity] at hargsLen
    · simp [hlen, throw, throwThe, MonadExceptOf.throw] at hwp

private theorem evalExpr_scalarPrimE_backward
    {prog : MutProgram F} {cx : Cx} {listInfo : Option (Nat × Nat)}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv cx.F.ctors listInfo prog)
    (hnoArr : ∀ e ∈ cx.F.ctors, e.key ≠ .arr)
    {H : IxCC.Own.Heap false} {Γ : Ctx}
    {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env} {vm : VarMap}
    {φ : Nat → Option Nat} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {locals : MutEnvironment F Nat}
    {op : IxCC.Lam.Prim} {args : List IxCC.Fir.Arg} {e : MutExpr Nat}
    {mvRes : MutSourceValue F} {heap heap' : MutHeap F} {ram ram' : MutRam F}
    (hnotArr : op.isArr = false)
    (hden : ∀ x, Γ.avail x = true → ∃ v w, ρo.get? x = some v ∧ ρf.get? x = some w ∧
      IxCC.Own.Proof.Den H v w)
    (henv : ∀ x nm v, vm.lookup x = some nm → Γ.avail x = true → ρo.get? x = some v →
      ∃ pv mv, locals.find? (·.1 == nm) = some (nm, mv) ∧
        ValRel φ v pv ∧ EncVal cx.F.ctors cellAddr cellClass pv mv ∧ PhysVal.canonicalCtor cx.F.ctors pv)
    (hprim : primE cx vm op args = .ok e)
    (hav : ∀ y, IxCC.Fir.Arg.var y ∈ args → Γ.avail y = true)
    (hev : EvalExpr prog locals (e.map Nat.cast) (heap, ram) mvRes (heap', ram')) :
    heap' = heap ∧ ram' = ram ∧
    ∃ v w,
      IxCC.Fir.evalRhs cx.F ρf (.prim op args) = .ok w ∧
      IxCC.Own.Plain.evalRhs { ctors := cx.F.ctors, known := cx.F.known } ρo H (.prim op args) = .ok (v, H) ∧
      IxCC.Own.Proof.Den H v w ∧
      ValRel φ v (.imm v) ∧
      EncVal cx.F.ctors cellAddr cellClass (.imm v) mvRes ∧
      PhysVal.canonicalCtor cx.F.ctors (.imm v) := by
  cases op with
  | arr _ => cases hnotArr
  | word w wop =>
    exact evalExpr_wordPrimE_backward sc rt hden henv hprim hav hev
  | natPred =>
    unfold primE at hprim
    simp only [primInfo, pure, Except.pure, bind, Except.bind] at hprim
    by_cases hlen : (args.length == 1) = true
    · simp only [hlen, ↓reduceIte] at hprim
      have hargsLen : args.length = 1 := beq_iff_eq.mp hlen
      obtain ⟨argEs, hargsE, hrest⟩ := Aiur.except_bind_ok.mp hprim
      rcases args with _ | ⟨a, _ | _⟩
      · simp at hargsLen
      · obtain ⟨ea, hea, rfl⟩ := argsE_singleton_ok hargsE
        simp only [Except.ok.injEq] at hrest; subst hrest
        simp only [MutExpr.map, MutPattern.map, pValN, valNE, varE, List.map_cons, List.map_nil] at hev
        cases hev with
        | matchValue hva hsel hbr =>
          obtain ⟨hmid, v, w, pv, hvo, hwf, hdv, hvr, henc, _⟩ :=
            evalExpr_argE_backward hden henv hea (fun y hy => hav y (hy ▸ List.mem_cons_self)) hva
          rw [hmid] at hbr
          cases henc with
          | ctor0 _ _ _ _ | arr0 | ptr _ | erased =>
            simp [selectArm, MutPattern.bindings] at hsel
            obtain ⟨rfl, rfl⟩ := hsel; exact False.elim (trapValE_impossible hbr)
          | @nat n lo hi hUn =>
            have hvEq : v = .lit (.nat n) := by
              cases v <;> simp [ValRel] at hvr; exact congrArg RVal.lit hvr.symm
            subst hvEq
            have hwEq : w = .lit (.nat n) := by
              simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
                Option.some.injEq] at hdv; exact hdv.symm
            subst hwEq
            simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
              pure, List.cons_append, List.nil_append] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            obtain ⟨vsP, bsP, midP, hcallP, hpatP, hvalP⟩ := evalExpr_letTuple_inv hbr
            rcases midP with ⟨hm, rm⟩
            obtain ⟨v1, v2, _, _, hv1, hv2, hfnP⟩ := evalExpr_call2_inv hcallP
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
            obtain ⟨rfl, rfl, _, ⟨rlo, rhi, hres, hUr⟩, hsem⟩ :=
              PrimSpec.p_pred_sound rt.hasPrims sc hUn hfnP
            simp only [MutValue.tuple.injEq] at hres; subst hres
            simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind,
              pure, List.cons_append, List.nil_append, Option.some.injEq] at hpatP
            subst hpatP
            obtain ⟨w1, w2, _, hw1, hw2, rfl⟩ := evalExpr_construct2_inv hvalP
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hw1 rfl
            obtain ⟨rfl, hst⟩ := evalExpr_var_eq hw2 rfl
            cases hst
            refine ⟨rfl, rfl, .lit (.nat (n - 1)), .lit (.nat (n - 1)), ?_, ?_,
              IxCC.Own.Proof.den_lit H _, rfl, .nat hUr, trivial⟩
            · simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, hwf, IxCC.Fir.primResult,
                IxCC.Fir.natArgs, hsem]
            · rw [IxCC.Own.Plain.evalRhs_of_not_arr _ _ _ (r := .prim .natPred [a]) rfl]
              simp [IxCC.Own.evalRhs, IxCC.Own.evalArgs, hvo, IxCC.Own.primResult,
                IxCC.Own.natArgs, hsem, IxCC.Sem.Result.map]
      · simp at hargsLen
    · simp [hlen, throw, throwThe, MonadExceptOf.throw] at hprim
  | natAdd | natSub | natMul | natDiv | natMod | natLand | natLor | natXor
  | natShl | natShr | natPow | natGcd =>
    all_goals
      unfold primE at hprim
      simp only [primInfo, pure, Except.pure, bind, Except.bind] at hprim
      by_cases hlen : (args.length == 2) = true
      · simp only [hlen, ↓reduceIte] at hprim
        have hargsLen : args.length = 2 := beq_iff_eq.mp hlen
        obtain ⟨argEs, hargsE, hrest⟩ := Aiur.except_bind_ok.mp hprim
        rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
        · simp at hargsLen
        · simp at hargsLen
        · obtain ⟨ea, eb, hea, heb, rfl⟩ := argsE_pair_ok hargsE
          simp only [Except.ok.injEq] at hrest; subst hrest
          simp only [MutExpr.map, MutPattern.map, pValN, valNE, varE, List.map_cons, List.map_nil] at hev
          cases hev with
          | matchValue htup hsel hbr =>
            obtain ⟨vA, vB, _, ha', hb', rfl⟩ := evalExpr_tuple2_inv htup
            obtain ⟨rfl, va, wa, pva, hvao, hwaf, hdva, hvra, henca, _⟩ :=
              evalExpr_argE_backward hden henv hea (fun y hy => hav y (hy ▸ List.mem_cons_self)) ha'
            obtain ⟨rfl, vb, wb, pvb, hvbo, hwbf, hdvb, hvrb, hencb, _⟩ :=
              evalExpr_argE_backward hden henv heb
                (fun y hy => hav y (List.mem_cons_of_mem _ (hy ▸ List.mem_cons_self))) hb'
            cases henca with
            | ctor0 _ _ _ _ | arr0 | ptr _ | erased =>
              simp [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hsel
              obtain ⟨rfl, rfl⟩ := hsel; exact False.elim (trapValE_impossible hbr)
            | @nat na alo ahi hUa =>
              cases hencb with
              | ctor0 _ _ _ _ | arr0 | ptr _ | erased =>
                simp [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hsel
                obtain ⟨rfl, rfl⟩ := hsel; exact False.elim (trapValE_impossible hbr)
              | @nat nb blo bhi hUb =>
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
                  Option.bind, pure, List.cons_append, List.nil_append] at hsel
                obtain ⟨rfl, rfl⟩ := hsel
                obtain ⟨vsR, bsR, midR, hcallOp, hpatR, hvalR⟩ := evalExpr_letTuple_inv hbr
                rcases midR with ⟨hm, rm⟩
                obtain ⟨v1, v2, v3, v4, _, _, _, _, hv1, hv2, hv3, hv4, hfnOp⟩ := evalExpr_call4_inv hcallOp
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv4 rfl
                first
                  | (obtain ⟨rfl, rfl, _, ⟨rlo, rhi, hres, hUr⟩, hsem⟩ :=
                      PrimSpec.p_add_sound rt.hasPrims sc hUa hUb hfnOp)
                  | (obtain ⟨rfl, rfl, _, ⟨rlo, rhi, hres, hUr⟩, hsem⟩ :=
                      PrimSpec.p_sub_sound rt.hasPrims sc hUa hUb hfnOp)
                  | (obtain ⟨rfl, rfl, _, ⟨rlo, rhi, hres, hUr⟩, hsem⟩ :=
                      PrimSpec.p_mul_sound rt.hasPrims sc hUa hUb hfnOp)
                  | (obtain ⟨rfl, rfl, _, ⟨rlo, rhi, hres, hUr⟩, hsem⟩ :=
                      PrimSpec.p_div_sound rt.hasPrims sc hUa hUb hfnOp)
                  | (obtain ⟨rfl, rfl, _, ⟨rlo, rhi, hres, hUr⟩, hsem⟩ :=
                      PrimSpec.p_mod_sound rt.hasPrims sc hUa hUb hfnOp)
                  | (obtain ⟨rfl, rfl, _, ⟨rlo, rhi, hres, hUr⟩, hsem⟩ :=
                      PrimSpec.p_land_sound rt.hasPrims sc hUa hUb hfnOp)
                  | (obtain ⟨rfl, rfl, _, ⟨rlo, rhi, hres, hUr⟩, hsem⟩ :=
                      PrimSpec.p_lor_sound rt.hasPrims sc hUa hUb hfnOp)
                  | (obtain ⟨rfl, rfl, _, ⟨rlo, rhi, hres, hUr⟩, hsem⟩ :=
                      PrimSpec.p_xor_sound rt.hasPrims sc hUa hUb hfnOp)
                  | (obtain ⟨rfl, rfl, _, ⟨rlo, rhi, hres, hUr⟩, hsem⟩ :=
                      PrimSpec.p_shl_sound rt.hasPrims sc hUa hUb hfnOp)
                  | (obtain ⟨rfl, rfl, _, ⟨rlo, rhi, hres, hUr⟩, hsem⟩ :=
                      PrimSpec.p_shr_sound rt.hasPrims sc hUa hUb hfnOp)
                  | (obtain ⟨rfl, rfl, _, ⟨rlo, rhi, hres, hUr⟩, hsem⟩ :=
                      p_pow_sound sc rt hUa hUb hfnOp)
                  | (obtain ⟨rfl, rfl, _, ⟨rlo, rhi, hres, hUr⟩, hsem⟩ :=
                      p_gcd_sound sc rt hUa hUb hfnOp)
                simp only [MutValue.tuple.injEq] at hres; subst hres
                simp only [MutPattern.bindingsList, MutPattern.bindings, bind, Option.bind,
                  pure, List.cons_append, List.nil_append, Option.some.injEq] at hpatR
                subst hpatR
                obtain ⟨w1, w2, _, hw1, hw2, rfl⟩ := evalExpr_construct2_inv hvalR
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hw1 rfl
                obtain ⟨rfl, hst⟩ := evalExpr_var_eq hw2 rfl
                cases hst
                refine ⟨rfl, rfl, .lit (.nat _), .lit (.nat _), ?_, ?_,
                  IxCC.Own.Proof.den_lit H _, rfl, .nat hUr, trivial⟩
                · simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, hwaf, hwbf, IxCC.Fir.primResult,
                    IxCC.Fir.natArgs, hsem]
                · rw [IxCC.Own.Plain.evalRhs_of_not_arr _ _ _ (r := .prim _ [a, b]) rfl]
                  simp [IxCC.Own.evalRhs, IxCC.Own.evalArgs, hvao, hvbo, IxCC.Own.primResult,
                    IxCC.Own.natArgs, hsem, IxCC.Sem.Result.map]
        · simp at hargsLen
      · simp [hlen, throw, throwThe, MonadExceptOf.throw] at hprim
  | natBeq =>
    unfold primE at hprim
    by_cases hlen : (args.length == 2) = true
    · simp only [hlen, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hprim
      have hargsLen : args.length = 2 := beq_iff_eq.mp hlen
      cases hbi : cx.boolIndices with
      | none => simp [hbi, throw, throwThe, MonadExceptOf.throw] at hprim
      | some pidx =>
        rcases pidx with ⟨trueIdx, falseIdx⟩
        simp only [hbi] at hprim
        obtain ⟨argEs, hargsE, hrest⟩ := Aiur.except_bind_ok.mp hprim
        rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
        · simp at hargsLen
        · simp at hargsLen
        · obtain ⟨ea, eb, hea, heb, rfl⟩ := argsE_pair_ok hargsE
          simp only [Except.ok.injEq] at hrest; subst hrest
          obtain ⟨kTrue, kFalse, eTrue, eFalse, hkT, hkF, hceT, hceF, haT, haF⟩ :=
            boolIndices_sound hbi
          have hNeArrT : kTrue ≠ .arr := by
            obtain ⟨hg, hk⟩ := ctorEntry?_sound hceT
            rw [← hk]; exact hnoArr eTrue (List.mem_of_getElem? hg)
          have hNeArrF : kFalse ≠ .arr := by
            obtain ⟨hg, hk⟩ := ctorEntry?_sound hceF
            rw [← hk]; exact hnoArr eFalse (List.mem_of_getElem? hg)
          simp only [MutExpr.map, MutPattern.map, pValN, valC0E, litE, varE, subE,
            List.map_cons, List.map_nil] at hev
          cases hev with
          | matchValue htup hsel hbr =>
            obtain ⟨vA, vB, _, ha', hb', rfl⟩ := evalExpr_tuple2_inv htup
            obtain ⟨rfl, va, wa, pva, hvao, hwaf, hdva, hvra, henca, _⟩ :=
              evalExpr_argE_backward hden henv hea
                (fun y hy => hav y (hy ▸ List.mem_cons_self)) ha'
            obtain ⟨rfl, vb, wb, pvb, hvbo, hwbf, hdvb, hvrb, hencb, _⟩ :=
              evalExpr_argE_backward hden henv heb
                (fun y hy => hav y (List.mem_cons_of_mem _ (hy ▸ List.mem_cons_self))) hb'
            cases henca with
            | ctor0 _ _ _ _ | arr0 | ptr _ | erased =>
              simp [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hsel
              obtain ⟨rfl, rfl⟩ := hsel; exact False.elim (trapValE_impossible hbr)
            | @nat na alo ahi hUa =>
              cases hencb with
              | ctor0 _ _ _ _ | arr0 | ptr _ | erased =>
                simp [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hsel
                obtain ⟨rfl, rfl⟩ := hsel; exact False.elim (trapValE_impossible hbr)
              | @nat nb blo bhi hUb =>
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
                  Option.bind, pure, List.cons_append, List.nil_append] at hsel
                obtain ⟨rfl, rfl⟩ := hsel
                cases hbr with
                | matchValue hdiff hselB hbrB =>
                  obtain ⟨vD1, vD2, _, hsub1, hsub2, rfl⟩ := evalExpr_tuple2_inv hdiff
                  obtain ⟨x1, y1, _, hx1, hy1, hop1⟩ := evalExpr_binary_inv hsub1
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx1 rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy1 rfl
                  simp only [evalBinOp, Except.ok.injEq] at hop1; subst hop1
                  obtain ⟨x2, y2, _, hx2, hy2, hop2⟩ := evalExpr_binary_inv hsub2
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx2 rfl
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hy2 rfl
                  simp only [evalBinOp, Except.ok.injEq] at hop2; subst hop2
                  by_cases h0 : ((0 : Nat) : F) = alo - blo ∧ ((0 : Nat) : F) = ahi - bhi
                  · have hloEq : alo = blo := sub_eq_zero.mp (by simpa using h0.1.symm)
                    have hhiEq : ahi = bhi := sub_eq_zero.mp (by simpa using h0.2.symm)
                    have hnab : na = nb := (hUa.lo_hi_eq_iff sc hUb).mp ⟨hloEq, hhiEq⟩
                    have hsem : IxCC.Lam.Prim.sem .natBeq [na, nb] = some (.bool true) := by
                      simp [IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp,
                        IxCC.Src.PrimOp.eval2, hnab]
                    simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind,
                      Option.bind, pure, List.append_nil] at hselB
                    rw [← h0.1, ← h0.2] at hselB
                    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hselB
                    obtain ⟨rfl, rfl⟩ := hselB
                    obtain ⟨vIdx, hvIdx, rfl⟩ := evalExpr_construct1_inv hbrB
                    obtain ⟨rfl, hfin⟩ := evalExpr_literal_inv hvIdx
                    cases hfin
                    obtain ⟨infoT, hofT, hkeyT, harT, hflT⟩ := ctorInfo_ofKey_of_entry hceT haT
                    refine ⟨rfl, rfl, .ctor0 infoT, .ctor infoT [], ?_, ?_,
                      IxCC.Own.Proof.den_ctor0 H _, rfl,
                      .ctor0 (hkeyT ▸ hNeArrT) (hkeyT ▸ hceT) haT hflT,
                      fun _ => hkeyT ▸ hofT⟩
                    · simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, hwaf, hwbf,
                        IxCC.Fir.primResult, IxCC.Fir.natArgs,
                        hsem, IxCC.Fir.boolVal, hkT, IxCC.Fir.Program.ctorInfo?,
                        hofT, IxCC.Sem.Result.ofOption]
                    · rw [IxCC.Own.Plain.evalRhs_of_not_arr _ _ _ (r := .prim .natBeq [a, b]) rfl]
                      simp [IxCC.Own.evalRhs, IxCC.Own.evalArgs, hvao, hvbo,
                        IxCC.Own.primResult, IxCC.Own.natArgs, hsem,
                        IxCC.Own.ctor0Of, hkT, hofT, hflT, IxCC.Sem.Result.ofOption,
                        IxCC.Sem.Result.map]
                  · have hne : na ≠ nb := fun he => by
                      obtain ⟨h1, h2⟩ := (hUa.lo_hi_eq_iff sc hUb).mpr he
                      exact h0 ⟨by simp [h1], by simp [h2]⟩
                    have hsem : IxCC.Lam.Prim.sem .natBeq [na, nb] = some (.bool false) := by
                      simp [IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp,
                        IxCC.Src.PrimOp.eval2, beq_false_of_ne hne]
                    obtain ⟨rfl, rfl⟩ := selectArm_tuple_zero_ne h0 hselB
                    obtain ⟨vIdx, hvIdx, rfl⟩ := evalExpr_construct1_inv hbrB
                    obtain ⟨rfl, hfin⟩ := evalExpr_literal_inv hvIdx
                    cases hfin
                    obtain ⟨infoF, hofF, hkeyF, harF, hflF⟩ := ctorInfo_ofKey_of_entry hceF haF
                    refine ⟨rfl, rfl, .ctor0 infoF, .ctor infoF [], ?_, ?_,
                      IxCC.Own.Proof.den_ctor0 H _, rfl,
                      .ctor0 (hkeyF ▸ hNeArrF) (hkeyF ▸ hceF) haF hflF,
                      fun _ => hkeyF ▸ hofF⟩
                    · simp [IxCC.Fir.evalRhs, IxCC.Fir.evalArgs, hwaf, hwbf,
                        IxCC.Fir.primResult, IxCC.Fir.natArgs,
                        hsem, IxCC.Fir.boolVal, hkF, IxCC.Fir.Program.ctorInfo?,
                        hofF, IxCC.Sem.Result.ofOption]
                    · rw [IxCC.Own.Plain.evalRhs_of_not_arr _ _ _ (r := .prim .natBeq [a, b]) rfl]
                      simp [IxCC.Own.evalRhs, IxCC.Own.evalArgs, hvao, hvbo,
                        IxCC.Own.primResult, IxCC.Own.natArgs, hsem,
                        IxCC.Own.ctor0Of, hkF, hofF, hflF, IxCC.Sem.Result.ofOption,
                        IxCC.Sem.Result.map]
        · simp at hargsLen
    · simp [hlen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hprim
  | natBle | natBlt =>
    all_goals
      unfold primE at hprim
      simp only [primInfo, pure, Except.pure, bind, Except.bind] at hprim
      by_cases hlen : (args.length == 2) = true
      · simp only [hlen, ↓reduceIte] at hprim
        have hargsLen : args.length = 2 := beq_iff_eq.mp hlen
        obtain ⟨argEs, hargsE, hrest⟩ := Aiur.except_bind_ok.mp hprim
        rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
        · simp at hargsLen
        · simp at hargsLen
        · obtain ⟨ea, eb, hea, heb, rfl⟩ := argsE_pair_ok hargsE
          cases hbi : cx.boolIndices with
          | none => simp [hbi, throw, throwThe, MonadExceptOf.throw] at hrest
          | some pidx =>
            rcases pidx with ⟨trueIdx, falseIdx⟩
            simp only [hbi, Except.ok.injEq] at hrest
            subst hrest
            obtain ⟨kTrue, kFalse, eTrue, eFalse, hkT, hkF, hceT, hceF, haT, haF⟩ :=
              boolIndices_sound hbi
            have hNeArrT : kTrue ≠ .arr := by
              obtain ⟨hg, hk⟩ := ctorEntry?_sound hceT
              rw [← hk]; exact hnoArr eTrue (List.mem_of_getElem? hg)
            have hNeArrF : kFalse ≠ .arr := by
              obtain ⟨hg, hk⟩ := ctorEntry?_sound hceF
              rw [← hk]; exact hnoArr eFalse (List.mem_of_getElem? hg)
            simp only [MutExpr.map, MutPattern.map, pValN, valC0E, litE, varE,
              List.map_cons, List.map_nil] at hev
            cases hev with
            | matchValue htup hsel hbr =>
              obtain ⟨vA, vB, _, ha', hb', rfl⟩ := evalExpr_tuple2_inv htup
              obtain ⟨rfl, va, wa, pva, hvao, hwaf, hdva, hvra, henca, _⟩ :=
                evalExpr_argE_backward hden henv hea
                  (fun y hy => hav y (hy ▸ List.mem_cons_self)) ha'
              obtain ⟨rfl, vb, wb, pvb, hvbo, hwbf, hdvb, hvrb, hencb, _⟩ :=
                evalExpr_argE_backward hden henv heb
                  (fun y hy => hav y (List.mem_cons_of_mem _ (hy ▸ List.mem_cons_self))) hb'
              cases henca with
              | ctor0 _ _ _ _ | arr0 | ptr _ | erased =>
                simp [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hsel
                obtain ⟨rfl, rfl⟩ := hsel; exact False.elim (trapValE_impossible hbr)
              | @nat na alo ahi hUa =>
                cases hencb with
                | ctor0 _ _ _ _ | arr0 | ptr _ | erased =>
                  simp [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hsel
                  obtain ⟨rfl, rfl⟩ := hsel; exact False.elim (trapValE_impossible hbr)
                | @nat nb blo bhi hUb =>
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
                    Option.bind, pure, List.cons_append, List.nil_append] at hsel
                  obtain ⟨rfl, rfl⟩ := hsel
                  cases hbr with
                  | matchValue hcallOp hselB hbrB =>
                    obtain ⟨v1, v2, v3, v4, _, _, _, _, hv1, hv2, hv3, hv4, hfnOp⟩ :=
                      evalExpr_call4_inv hcallOp
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv1 rfl
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv2 rfl
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv3 rfl
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv4 rfl
                    first
                      | (obtain ⟨rfl, rfl, rfl, hsem⟩ :=
                          PrimSpec.p_ble_sound rt.hasPrims sc hUa hUb hfnOp
                         generalize hresBool : decide (na ≤ nb) = resB at hselB hsem)
                      | (obtain ⟨rfl, rfl, rfl, hsem⟩ :=
                          PrimSpec.p_blt_sound rt.hasPrims sc hUa hUb hfnOp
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
                      refine ⟨rfl, rfl, .ctor0 infoF, .ctor infoF [], ?_, ?_,
                        IxCC.Own.Proof.den_ctor0 H _, rfl,
                        .ctor0 (hkeyF ▸ hNeArrF) (hkeyF ▸ hceF) haF hflF,
                        fun _ => hkeyF ▸ hofF⟩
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
                      refine ⟨rfl, rfl, .ctor0 infoT, .ctor infoT [], ?_, ?_,
                        IxCC.Own.Proof.den_ctor0 H _, rfl,
                        .ctor0 (hkeyT ▸ hNeArrT) (hkeyT ▸ hceT) haT hflT,
                        fun _ => hkeyT ▸ hofT⟩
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
      · simp [hlen, throw, throwThe, MonadExceptOf.throw] at hprim

/-! ### 3.3 Dynamic Array Primitive (`primE` on `.arr aop`) Backward Lemma -/

private theorem evalExpr_arrPrimE_backward
    {prog : MutProgram F} {cx : Cx}
    (sc : PrimSpec.SmallCast F) (rt : RuntimeEnv cx.F.ctors cx.listIndices prog)
    {H : IxCC.Own.Heap false} {st : PhysState} {φ : Nat → Option Nat} {fl : FreeLists}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ext : Nat → Nat} {Γ : Ctx}
    {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env} {vm : VarMap} {locals : MutEnvironment F Nat}
    {aop : IxCC.Src.ArrOp} {args : List IxCC.Fir.Arg} {e : MutExpr Nat}
    {mvRes : MutSourceValue F} {heap heap' : MutHeap F} {ram ram' : MutRam F}
    (hsim : SimHeap H st φ fl)
    (hok : HeapOk H)
    (hram : RamRel cx.F.ctors st cellAddr cellClass ram)
    (hcanonS : PhysState.canonicalCtors cx.F.ctors st)
    (hden : ∀ x, Γ.avail x = true → ∃ v w, ρo.get? x = some v ∧ ρf.get? x = some w ∧
      IxCC.Own.Proof.Den H v w)
    (henv : ∀ x nm v, vm.lookup x = some nm → Γ.avail x = true → ρo.get? x = some v →
      ∃ pv mv, locals.find? (·.1 == nm) = some (nm, mv) ∧
        ValRel φ v pv ∧ EncVal cx.F.ctors cellAddr cellClass pv mv ∧ PhysVal.canonicalCtor cx.F.ctors pv)
    (hflLoc : locals.find? (·.1 == flParamName) = some (flParamName, flPtr))
    (hprim : primE cx vm (.arr aop) args = .ok e)
    (hav : ∀ y, IxCC.Fir.Arg.var y ∈ args → Γ.avail y = true)
    (hbalCons : ∀ vs, IxCC.Own.evalArgs ρo args = some vs →
      Balance H ext (consumedVals (arrSig aop).args vs))
    (hev : EvalExpr prog locals (e.map Nat.cast) (heap, ram) mvRes (heap', ram')) :
    heap' = heap ∧
    ∃ vs ws v H' pv' st' φ' fl' cellAddr' cellClass',
      IxCC.Own.evalArgs ρo args = some vs ∧
      IxCC.Fir.evalArgs ρf args = some ws ∧
      IxCC.Sem.Forall2 (IxCC.Own.Proof.Den H) vs ws ∧
      evalArr H aop vs (IxCC.Fir.listCtors cx.F.ctors cx.F.known) = .ok (v, H') ∧
      SimHeap H' st' φ' fl' ∧
      CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
      RamRel cx.F.ctors st' cellAddr' cellClass' ram' ∧
      ValRel φ' v pv' ∧
      EncVal cx.F.ctors cellAddr' cellClass' pv' mvRes ∧
      PhysVal.canonicalCtor cx.F.ctors pv' ∧
      PhysState.canonicalCtors cx.F.ctors st' ∧
      (∀ k a, k < H.size → φ' k = some a → φ k = some a) := by
  let lc := IxCC.Fir.listCtors cx.F.ctors cx.F.known
  have hlcCanon : ∀ nilC consC, lc = some (nilC, consC) →
      (nilC.key ≠ .arr → IxCC.Fir.CtorInfo.ofKey cx.F.ctors nilC.key = some nilC) ∧
      (consC.key ≠ .arr → IxCC.Fir.CtorInfo.ofKey cx.F.ctors consC.key = some consC) := by
    intro nilC consC hlc
    obtain ⟨_, _, _, hpins⟩ := ListPins.of_listCtors rt.ctorsNodup hlc
    exact ⟨fun _ => hpins.hNilOfKey, fun _ => hpins.hConsOfKey⟩
  have hofPhys : ∀ {vs : List RVal} {ws : List IxCC.Fir.Val} {pvs : List PhysVal}
      {fuel : Nat} {pv' : PhysVal} {st' : PhysState}
      {cellAddr' : Nat → Nat} {cellClass' : Nat → SizeClass},
      IxCC.Own.evalArgs ρo args = some vs →
      IxCC.Fir.evalArgs ρf args = some ws →
      IxCC.Sem.Forall2 (IxCC.Own.Proof.Den H) vs ws →
      List.Forall₂ (ValRel φ) vs pvs →
      (∀ pv ∈ pvs, PhysVal.canonicalCtor cx.F.ctors pv) →
      st.evalArr fuel aop pvs lc = some (pv', st') →
      CellAddrExtends cellAddr cellClass cellAddr' cellClass' →
      EncVal cx.F.ctors cellAddr' cellClass' pv' mvRes →
      RamRel cx.F.ctors st' cellAddr' cellClass' ram' →
      ∃ vs' ws' v H' pv'' st'' φ' fl' cellAddr'' cellClass'',
        IxCC.Own.evalArgs ρo args = some vs' ∧
        IxCC.Fir.evalArgs ρf args = some ws' ∧
        IxCC.Sem.Forall2 (IxCC.Own.Proof.Den H) vs' ws' ∧
        evalArr H aop vs' lc = .ok (v, H') ∧
        SimHeap H' st'' φ' fl' ∧
        CellAddrExtends cellAddr cellClass cellAddr'' cellClass'' ∧
        RamRel cx.F.ctors st'' cellAddr'' cellClass'' ram' ∧
        ValRel φ' v pv'' ∧
        EncVal cx.F.ctors cellAddr'' cellClass'' pv'' mvRes ∧
        PhysVal.canonicalCtor cx.F.ctors pv'' ∧
        PhysState.canonicalCtors cx.F.ctors st'' ∧
        (∀ k a, k < H.size → φ' k = some a → φ k = some a) := by
    intro vs ws pvs fuel pv' st' cellAddr' cellClass' hvs hws hds hvrs hcans hphys hext henc hram'
    obtain ⟨rv, H', φ', fl', hevArr, hsim', hvr', _, _, hsub, _, _⟩ :=
      simHeap_evalArr_backward hsim hok hvrs (hbalCons vs hvs) hphys
    obtain ⟨hcanV', hcanS'⟩ := canonicalCtors_evalArr hcanonS hcans hlcCanon hphys
    exact ⟨vs, ws, rv, H', pv', st', φ', fl', cellAddr', cellClass',
      hvs, hws, hds, hevArr, hsim', hext, hram', hvr', henc, hcanV', hcanS', hsub⟩
  simp only [primE] at hprim
  obtain ⟨⟨fnName, arity, needsFl⟩, hinfo, hrest1⟩ := Aiur.except_bind_ok.mp hprim
  by_cases hlen : (args.length == arity) = true
  · simp only [hlen, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hrest1
    have hargsLen : args.length = arity := beq_iff_eq.mp hlen
    obtain ⟨argEs, hargsE, hdone⟩ := Aiur.except_bind_ok.mp hrest1
    obtain rfl := Aiur.except_pure_ok.mp hdone
    cases aop with
    | toLimbs | ofLimbs =>
      simp [arrPrimInfo, throw, throwThe, MonadExceptOf.throw] at hinfo
    | empty =>
      simp only [arrPrimInfo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hinfo
      obtain ⟨rfl, rfl, rfl⟩ := hinfo
      simp only [Bool.false_eq_true, ↓reduceIte, MutExpr.map] at hev
      obtain ⟨mvs, _, hargsEv, hfn⟩ := evalExpr_call_inv hev
      obtain ⟨rfl, vs, ws, pvs, hvs, hws, hds, hvrs, hencs, hcans⟩ :=
        evalArgs_argsE_backward hden henv hargsE hav hargsEv
      rcases pvs with _ | ⟨pvCap, _ | _⟩
      · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
      · cases hencs with
        | cons hencCap hnil =>
          cases hnil
          obtain ⟨rfl, rfl, hphysAll, hencRes⟩ := rt_arr_empty_spec rt hfn hencCap
          exact ⟨rfl, hofPhys hvs hws hds hvrs hcans (hphysAll lc) (.refl _ _) hencRes hram⟩
      · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
    | size =>
      simp only [arrPrimInfo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hinfo
      obtain ⟨rfl, rfl, rfl⟩ := hinfo
      simp only [Bool.false_eq_true, ↓reduceIte, MutExpr.map] at hev
      obtain ⟨mvs, _, hargsEv, hfn⟩ := evalExpr_call_inv hev
      obtain ⟨rfl, vs, ws, pvs, hvs, hws, hds, hvrs, hencs, hcans⟩ :=
        evalArgs_argsE_backward hden henv hargsE hav hargsEv
      rcases pvs with _ | ⟨pvA, _ | _⟩
      · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
      · cases hencs with
        | cons hencA hnil =>
          cases hnil
          obtain ⟨rfl, rfl, pv', hphysAll, hencRes⟩ := rt_arr_size_spec rt hfn hram hencA
          exact ⟨rfl, hofPhys hvs hws hds hvrs hcans (hphysAll lc) (.refl _ _) hencRes hram⟩
      · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
    | get =>
      simp only [arrPrimInfo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hinfo
      obtain ⟨rfl, rfl, rfl⟩ := hinfo
      simp only [Bool.false_eq_true, ↓reduceIte, MutExpr.map] at hev
      obtain ⟨mvs, _, hargsEv, hfn⟩ := evalExpr_call_inv hev
      obtain ⟨rfl, vs, ws, pvs, hvs, hws, hds, hvrs, hencs, hcans⟩ :=
        evalArgs_argsE_backward hden henv hargsE hav hargsEv
      rcases pvs with _ | ⟨pvA, _ | ⟨pvI, _ | _⟩⟩
      · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
      · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
      · cases hencs with
        | cons hencA h1 =>
          cases h1 with
          | cons hencI hnil =>
            cases hnil
            obtain ⟨rfl, rfl, pv', hphysAll, hencRes⟩ := rt_arr_get_spec sc rt hfn hram hencA hencI
            exact ⟨rfl, hofPhys hvs hws hds hvrs hcans (hphysAll lc) (.refl _ _) hencRes hram⟩
      · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
    | replicate =>
      simp only [arrPrimInfo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hinfo
      obtain ⟨rfl, rfl, rfl⟩ := hinfo
      simp only [↓reduceIte, MutExpr.map, List.map_cons, varE] at hev
      obtain ⟨mvs, _, hargsAll, hfn⟩ := evalExpr_call_inv hev
      cases hargsAll with
      | cons hflEv hargsEv =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hflEv hflLoc
        obtain ⟨rfl, vs, ws, pvs, hvs, hws, hds, hvrs, hencs, hcans⟩ :=
          evalArgs_argsE_backward hden henv hargsE hav hargsEv
        rcases pvs with _ | ⟨pvN, _ | ⟨pvV, _ | _⟩⟩
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
        · cases hencs with
          | cons hencN h1 =>
            cases h1 with
            | cons hencV hnil =>
              cases hnil
              obtain ⟨rfl, n, pv', st', cellAddr', cellClass', rfl, _, hext, hencRes, hram', hcases⟩ :=
                rt_arr_replicate_spec sc rt hfn hram hencN hencV
              refine ⟨rfl, ?_⟩
              rcases hcases with ⟨_, fuel, hphysAll⟩ | ⟨rfl, a, rfl, hal⟩ | ⟨hn2, st₁, a, hinc, rfl, hal⟩
              · exact hofPhys hvs hws hds hvrs hcans (hphysAll lc) hext hencRes hram'
              · cases hvrs with
                | cons hvrN hvr1 =>
                  cases hvr1 with
                  | cons hvrV hnilV =>
                    cases hnilV
                    rename_i vN vV
                    have hvNEq : vN = .lit (.nat 1) := by
                      cases vN <;> simp [ValRel] at hvrN; exact congrArg RVal.lit hvrN.symm
                    subst hvNEq
                    have hbV : Balance H ext [vV] := by
                      simpa [consumedVals, arrSig] using hbalCons [.lit (.nat 1), vV] hvs
                    obtain ⟨H', φ', fl', hpl, hsim', hvr', _, _, hsub, _, _⟩ :=
                      simHeap_replicate_one_opt_backward hsim hbV hvrV hal
                    have hevArr : evalArr H .replicate [.lit (.nat 1), vV] lc = .ok (.loc H.size, H') := by
                      simpa [evalArr, IxCC.Src.ArrOp.eval, IxCC.Own.pmodel, IxCC.Own.PVal.asNat,
                        IxCC.Own.RVal.natIn, pvals, placeArr, inPlace] using hpl
                    have hcanS' : PhysState.canonicalCtors cx.F.ctors st' :=
                      canonicalCtors_allocCell hcanonS
                        (fun hne => absurd (by simp [physArrBody, IxCC.Fir.arrInfo]) hne)
                        (fun u hu => by
                          simp only [physArrBody, List.mem_singleton] at hu; subst hu
                          exact hcans u (by simp)) hal
                    exact ⟨[.lit (.nat 1), vV], ws, .loc H.size, H', .ptr a, st', φ', fl',
                      cellAddr', cellClass',
                      hvs, hws, hds, hevArr, hsim', hext, hram', hvr', hencRes, trivial, hcanS', hsub⟩
              · cases hvrs with
                | cons hvrN hvr1 =>
                  cases hvr1 with
                  | cons hvrV hnilV =>
                    cases hnilV
                    rename_i vN vV
                    have hvNEq : vN = .lit (.nat n) := by
                      cases vN <;> simp [ValRel] at hvrN; exact congrArg RVal.lit hvrN.symm
                    subst hvNEq
                    have hbV : Balance H ext [vV] := by
                      simpa [consumedVals, arrSig] using hbalCons [.lit (.nat n), vV] hvs
                    obtain ⟨H', φ', fl', hpl, hsim', hvr', _, _, hsub, _, _⟩ :=
                      simHeap_replicate_opt_backward hsim hbV hvrV (by omega) hinc hal
                    have hrepCons : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
                    obtain ⟨m, rfl⟩ := hrepCons
                    have hevArr : evalArr H .replicate [.lit (.nat (m + 1)), vV] lc = .ok (.loc H.size, H') := by
                      have hrepMap : List.replicate (m + 1) (IxCC.Own.PVal.val vV) =
                          (List.replicate (m + 1) vV).map .val := by
                        simp [List.map_replicate]
                      simp only [evalArr, List.map, IxCC.Src.ArrOp.eval, IxCC.Own.pmodel,
                        IxCC.Own.PVal.asNat, hrepMap, pvals_map]
                      rw [List.replicate_succ]
                      simp only [placeArr, inPlace]
                      rw [← List.replicate_succ]
                      exact hpl
                    have hc₁ := canonicalCtors_rcInc hcanonS hinc
                    have hcanS' : PhysState.canonicalCtors cx.F.ctors st' :=
                      canonicalCtors_allocCell hc₁
                        (fun hne => absurd (by simp [physArrBody, IxCC.Fir.arrInfo]) hne)
                        (fun u hu => by
                          simp only [physArrBody] at hu
                          rw [List.eq_of_mem_replicate hu]
                          exact hcans pvV (by simp)) hal
                    exact ⟨[.lit (.nat (m + 1)), vV], ws, .loc H.size, H', .ptr a, st', φ', fl',
                      cellAddr', cellClass',
                      hvs, hws, hds, hevArr, hsim', hext, hram', hvr', hencRes, trivial, hcanS', hsub⟩
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
    | set =>
      simp only [arrPrimInfo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hinfo
      obtain ⟨rfl, rfl, rfl⟩ := hinfo
      simp only [↓reduceIte, MutExpr.map, List.map_cons, varE] at hev
      obtain ⟨mvs, _, hargsAll, hfn⟩ := evalExpr_call_inv hev
      cases hargsAll with
      | cons hflEv hargsEv =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hflEv hflLoc
        obtain ⟨rfl, vs, ws, pvs, hvs, hws, hds, hvrs, hencs, hcans⟩ :=
          evalArgs_argsE_backward hden henv hargsE hav hargsEv
        rcases pvs with _ | ⟨pvA, _ | ⟨pvI, _ | ⟨pvV, _ | _⟩⟩⟩
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
        · cases hencs with
          | cons hencA h1 =>
            cases h1 with
            | cons hencI h2 =>
              cases h2 with
              | cons hencV hnil =>
                cases hnil
                obtain ⟨rfl, pv', st', cellAddr', cellClass', hext, hencRes, hram', hcases⟩ :=
                  rt_arr_set_spec sc rt hfn hram hencA hencI hencV
                refine ⟨rfl, ?_⟩
                rcases hcases with ⟨fuel, hphysAll⟩ |
                  ⟨a, rc, idx, aNew, fuel, pb, st₁, st₂, rfl, rfl, hcellA, hArrKey, hidxLt,
                    hincL, hdecL, hal, rfl⟩
                · exact hofPhys hvs hws hds hvrs hcans (hphysAll lc) hext hencRes hram'
                · cases hvrs with
                  | cons hvrA hvr1 =>
                    cases hvr1 with
                    | cons hvrI hvr2 =>
                      cases hvr2 with
                      | cons hvrV hnilV =>
                        cases hnilV
                        rename_i vA vI vV
                        have hlocL : ∃ l, vA = .loc l ∧ φ l = some a := by
                          cases vA with | loc l => exact ⟨l, rfl, hvrA⟩ | _ => simp [ValRel] at hvrA
                        obtain ⟨l, rfl, hφl⟩ := hlocL
                        have hvIEq : vI = .lit (.nat idx) := by
                          cases vI <;> simp [ValRel] at hvrI; exact congrArg RVal.lit hvrI.symm
                        subst hvIEq
                        obtain ⟨rc₀, b, hcl⟩ := hsim.only_live_mapped l a hφl
                        obtain ⟨pb₀, _, hcell₀, hbodyRel⟩ := hsim.live_at hcl hφl
                        rw [hcellA] at hcell₀
                        simp only [Option.some.injEq, PhysCell.live.injEq] at hcell₀
                        obtain ⟨rfl, rfl⟩ := hcell₀
                        have hbKey : b.ctor.key = .arr := by
                          rw [← congrArg IxCC.Fir.CtorInfo.key hbodyRel.1]; exact hArrKey
                        have hidxB : idx < b.fields.length := by rw [hbodyRel.2.length_eq]; exact hidxLt
                        have hbSet : Balance H ext [.loc l, vV] := by
                          simpa [consumedVals, arrSig] using hbalCons [.loc l, .lit (.nat idx), vV] hvs
                        obtain ⟨H', φ', fl', hpl, hsim', hvr', _, _, hsub, _, _⟩ :=
                          simHeap_set_cow_decFirst_backward hsim hcl hφl hcellA hidxB hbSet hvrV
                            hincL hdecL hal
                        have hsetNonEmpty : ∃ u us', b.fields.set idx vV = u :: us' := by
                          cases hbf : b.fields.set idx vV with
                          | nil =>
                            have hlen0 := congrArg List.length hbf
                            simp only [List.length_set, List.length_nil] at hlen0; omega
                          | cons u us' => exact ⟨u, us', rfl⟩
                        obtain ⟨u0, us0, hsetCons⟩ := hsetNonEmpty
                        have hevArr : evalArr H .set [.loc l, .lit (.nat idx), vV] lc = .ok (.loc H.size, H') := by
                          have hmapSet : (b.fields.map IxCC.Own.PVal.val).set idx (.val vV) =
                              (b.fields.set idx vV).map .val := (List.map_set ..).symm
                          have hidxMap : idx < (b.fields.map IxCC.Own.PVal.val).length := by simp [hidxB]
                          simp only [evalArr, List.map, IxCC.Src.ArrOp.eval, IxCC.Own.pmodel,
                            IxCC.Own.PVal.asArr, IxCC.Own.RVal.asArr_loc, hcl, hbKey,
                            IxCC.Own.natCellAt, and_self, ↓reduceIte, Option.map_some,
                            IxCC.Own.PVal.asNat, hidxMap, hmapSet, pvals_map]
                          rw [hsetCons]
                          simp only [placeArr, inPlace, uniqueBody, hcl]
                          rw [← hsetCons]
                          exact hpl
                        have hc₁ := canonicalCtors_rcIncList hcanonS hincL
                        have hc₂ := canonicalCtors_rcDecList hc₁ hdecL
                        have hcanS' : PhysState.canonicalCtors cx.F.ctors st' :=
                          canonicalCtors_allocCell hc₂
                            (fun hne => absurd (by simp [physArrBody, IxCC.Fir.arrInfo]) hne)
                            (fun u hu => by
                              simp only [physArrBody] at hu
                              rcases List.mem_or_eq_of_mem_set hu with hm | rfl
                              · exact (hcanonS a (rc + 2) pb hcellA).2 u hm
                              · exact hcans u (by simp)) hal
                        exact ⟨[.loc l, .lit (.nat idx), vV], ws, .loc H.size, H', .ptr aNew, st',
                          φ', fl', cellAddr', cellClass', hvs, hws, hds, hevArr, hsim', hext,
                          hram', hvr', hencRes, trivial, hcanS', hsub⟩
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
    | push =>
      simp only [arrPrimInfo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hinfo
      obtain ⟨rfl, rfl, rfl⟩ := hinfo
      simp only [↓reduceIte, MutExpr.map, List.map_cons, varE] at hev
      obtain ⟨mvs, _, hargsAll, hfn⟩ := evalExpr_call_inv hev
      cases hargsAll with
      | cons hflEv hargsEv =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hflEv hflLoc
        obtain ⟨rfl, vs, ws, pvs, hvs, hws, hds, hvrs, hencs, hcans⟩ :=
          evalArgs_argsE_backward hden henv hargsE hav hargsEv
        rcases pvs with _ | ⟨pvA, _ | ⟨pvV, _ | _⟩⟩
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
        · cases hencs with
          | cons hencA h1 =>
            cases h1 with
            | cons hencV hnil =>
              cases hnil
              obtain ⟨rfl, pv', st', cellAddr', cellClass', hext, hencRes, hram', hcases⟩ :=
                rt_arr_push_spec sc rt hfn hram hencA hencV
              refine ⟨rfl, ?_⟩
              rcases hcases with ⟨a, rfl, rfl, hal⟩ | ⟨fuel, hphysAll⟩ |
                ⟨a, rc, aNew, fuel, pb, st₁, st₂, rfl, hcellA, hArrKey, hincL, hdecL, hal, rfl⟩
              · cases hvrs with
                | cons hvrA hvr1 =>
                  cases hvr1 with
                  | cons hvrV hnilV =>
                    cases hnilV
                    rename_i vA vV
                    have hvAEq : vA = .ctor0 (IxCC.Fir.arrInfo 0) := by
                      cases vA <;> simp [ValRel] at hvrA; exact congrArg RVal.ctor0 hvrA.symm
                    subst hvAEq
                    have hbP : Balance H ext [.ctor0 (IxCC.Fir.arrInfo 0), vV] := by
                      simpa [consumedVals, arrSig] using hbalCons [.ctor0 (IxCC.Fir.arrInfo 0), vV] hvs
                    obtain ⟨H', φ', fl', hpl, hsim', hvr', _, _, hsub, _, _⟩ :=
                      simHeap_push_empty_opt_backward hsim hbP hvrV hal
                    have hevArr : evalArr H .push [.ctor0 (IxCC.Fir.arrInfo 0), vV] lc =
                        .ok (.loc H.size, H') := by
                      simpa [evalArr, IxCC.Src.ArrOp.eval, IxCC.Own.pmodel, IxCC.Own.PVal.asArr,
                        IxCC.Own.RVal.asArr, IxCC.Fir.arrInfo, pvals, placeArr, inPlace] using hpl
                    have hcanS' : PhysState.canonicalCtors cx.F.ctors st' :=
                      canonicalCtors_allocCell hcanonS
                        (fun hne => absurd (by simp [physArrBody, IxCC.Fir.arrInfo]) hne)
                        (fun u hu => by
                          simp only [physArrBody, List.mem_singleton] at hu; subst hu
                          exact hcans u (by simp)) hal
                    exact ⟨[.ctor0 (IxCC.Fir.arrInfo 0), vV], ws, .loc H.size, H', .ptr a, st',
                      φ', fl', cellAddr', cellClass', hvs, hws, hds, hevArr, hsim', hext,
                      hram', hvr', hencRes, trivial, hcanS', hsub⟩
              · exact hofPhys hvs hws hds hvrs hcans (hphysAll lc) hext hencRes hram'
              · cases hvrs with
                | cons hvrA hvr1 =>
                  cases hvr1 with
                  | cons hvrV hnilV =>
                    cases hnilV
                    rename_i vA vV
                    have hlocL : ∃ l, vA = .loc l ∧ φ l = some a := by
                      cases vA with | loc l => exact ⟨l, rfl, hvrA⟩ | _ => simp [ValRel] at hvrA
                    obtain ⟨l, rfl, hφl⟩ := hlocL
                    obtain ⟨rc₀, b, hcl⟩ := hsim.only_live_mapped l a hφl
                    obtain ⟨pb₀, _, hcell₀, hbodyRel⟩ := hsim.live_at hcl hφl
                    rw [hcellA] at hcell₀
                    simp only [Option.some.injEq, PhysCell.live.injEq] at hcell₀
                    obtain ⟨rfl, rfl⟩ := hcell₀
                    have hbKey : b.ctor.key = .arr := by
                      rw [← congrArg IxCC.Fir.CtorInfo.key hbodyRel.1]; exact hArrKey
                    have hbP : Balance H ext [.loc l, vV] := by
                      simpa [consumedVals, arrSig] using hbalCons [.loc l, vV] hvs
                    obtain ⟨H', φ', fl', hpl, hsim', hvr', _, _, hsub, _, _⟩ :=
                      simHeap_push_cow_decFirst_backward hsim hcl hφl hcellA hbP hvrV hincL hdecL hal
                    have hpushNonEmpty : ∃ u us', b.fields ++ [vV] = u :: us' := by
                      cases hbf : b.fields ++ [vV] with
                      | nil => simp at hbf
                      | cons u us' => exact ⟨u, us', rfl⟩
                    obtain ⟨u0, us0, hpushCons⟩ := hpushNonEmpty
                    have hevArr : evalArr H .push [.loc l, vV] lc = .ok (.loc H.size, H') := by
                      have hmapApp : b.fields.map IxCC.Own.PVal.val ++ [.val vV] =
                          (b.fields ++ [vV]).map .val := by simp
                      simp only [evalArr, List.map, IxCC.Src.ArrOp.eval, IxCC.Own.pmodel,
                        IxCC.Own.PVal.asArr, IxCC.Own.RVal.asArr_loc, hcl, hbKey,
                        IxCC.Own.natCellAt, and_self, ↓reduceIte, Option.map_some, hmapApp, pvals_map]
                      rw [hpushCons]
                      simp only [placeArr, inPlace, uniqueBody, hcl]
                      rw [← hpushCons]
                      exact hpl
                    have hc₁ := canonicalCtors_rcIncList hcanonS hincL
                    have hc₂ := canonicalCtors_rcDecList hc₁ hdecL
                    have hcanS' : PhysState.canonicalCtors cx.F.ctors st' :=
                      canonicalCtors_allocCell hc₂
                        (fun hne => absurd (by simp [physArrBody, IxCC.Fir.arrInfo]) hne)
                        (fun u hu => by
                          simp only [physArrBody, List.mem_append, List.mem_singleton] at hu
                          rcases hu with hm | rfl
                          · exact (hcanonS a (rc + 2) pb hcellA).2 u hm
                          · exact hcans u (by simp)) hal
                    exact ⟨[.loc l, vV], ws, .loc H.size, H', .ptr aNew, st', φ', fl',
                      cellAddr', cellClass', hvs, hws, hds, hevArr, hsim', hext, hram',
                      hvr', hencRes, trivial, hcanS', hsub⟩
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
    | pop =>
      simp only [arrPrimInfo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hinfo
      obtain ⟨rfl, rfl, rfl⟩ := hinfo
      simp only [↓reduceIte, MutExpr.map, List.map_cons, varE] at hev
      obtain ⟨mvs, _, hargsAll, hfn⟩ := evalExpr_call_inv hev
      cases hargsAll with
      | cons hflEv hargsEv =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hflEv hflLoc
        obtain ⟨rfl, vs, ws, pvs, hvs, hws, hds, hvrs, hencs, hcans⟩ :=
          evalArgs_argsE_backward hden henv hargsE hav hargsEv
        rcases pvs with _ | ⟨pvA, _ | _⟩
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
        · cases hencs with
          | cons hencA hnil =>
            cases hnil
            obtain ⟨rfl, pv', st', cellAddr', cellClass', hext, hencRes, hram', hcases⟩ :=
              rt_arr_pop_spec sc rt hfn hram hencA
            refine ⟨rfl, ?_⟩
            rcases hcases with ⟨fuel, hphysAll⟩ |
              ⟨a, rc, aNew, fuel, pb, st₁, st₂, rfl, hcellA, hArrKey, hlen2, hincL, hdecL, hal, rfl⟩
            · exact hofPhys hvs hws hds hvrs hcans (hphysAll lc) hext hencRes hram'
            · cases hvrs with
              | cons hvrA hnilV =>
                cases hnilV
                rename_i vA
                have hlocL : ∃ l, vA = .loc l ∧ φ l = some a := by
                  cases vA with | loc l => exact ⟨l, rfl, hvrA⟩ | _ => simp [ValRel] at hvrA
                obtain ⟨l, rfl, hφl⟩ := hlocL
                obtain ⟨rc₀, b, hcl⟩ := hsim.only_live_mapped l a hφl
                obtain ⟨pb₀, _, hcell₀, hbodyRel⟩ := hsim.live_at hcl hφl
                rw [hcellA] at hcell₀
                simp only [Option.some.injEq, PhysCell.live.injEq] at hcell₀
                obtain ⟨rfl, rfl⟩ := hcell₀
                have hbKey : b.ctor.key = .arr := by
                  rw [← congrArg IxCC.Fir.CtorInfo.key hbodyRel.1]; exact hArrKey
                have hblen2 : 2 ≤ b.fields.length := by rw [hbodyRel.2.length_eq]; exact hlen2
                have hbPop : Balance H ext [.loc l] := by
                  simpa [consumedVals, arrSig] using hbalCons [.loc l] hvs
                obtain ⟨H', φ', fl', hpl, hsim', hvr', _, _, hsub, _, _⟩ :=
                  simHeap_pop_cow_decFirst_backward hsim hcl hφl hcellA hbPop hincL hdecL hal
                have hdlNonEmpty : ∃ u us', b.fields.dropLast = u :: us' := by
                  cases hdl : b.fields.dropLast with
                  | nil =>
                    have hlen0 := congrArg List.length hdl
                    simp only [List.length_dropLast, List.length_nil] at hlen0; omega
                  | cons u us' => exact ⟨u, us', rfl⟩
                obtain ⟨u0, us0, hdlCons⟩ := hdlNonEmpty
                have hevArr : evalArr H .pop [.loc l] lc = .ok (.loc H.size, H') := by
                  have hmapDL : (b.fields.map IxCC.Own.PVal.val).dropLast =
                      b.fields.dropLast.map .val := (List.map_dropLast ..).symm
                  simp only [evalArr, List.map, IxCC.Src.ArrOp.eval, IxCC.Own.pmodel,
                    IxCC.Own.PVal.asArr, IxCC.Own.RVal.asArr_loc, hcl, hbKey,
                    IxCC.Own.natCellAt, and_self, ↓reduceIte, Option.map_some, hmapDL, pvals_map]
                  rw [hdlCons]
                  simp only [placeArr, inPlace, uniqueBody, hcl]
                  rw [← hdlCons]
                  exact hpl
                have hc₁ := canonicalCtors_rcIncList hcanonS hincL
                have hc₂ := canonicalCtors_rcDecList hc₁ hdecL
                have hcanS' : PhysState.canonicalCtors cx.F.ctors st' :=
                  canonicalCtors_allocCell hc₂
                    (fun hne => absurd (by simp [physArrBody, IxCC.Fir.arrInfo]) hne)
                    (fun u hu => by
                      simp only [physArrBody] at hu
                      exact (hcanonS a (rc + 2) pb hcellA).2 u (List.dropLast_subset _ hu)) hal
                exact ⟨[.loc l], ws, .loc H.size, H', .ptr aNew, st', φ', fl',
                  cellAddr', cellClass', hvs, hws, hds, hevArr, hsim', hext, hram',
                  hvr', hencRes, trivial, hcanS', hsub⟩
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
    | append =>
      simp only [arrPrimInfo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hinfo
      obtain ⟨rfl, rfl, rfl⟩ := hinfo
      simp only [↓reduceIte, MutExpr.map, List.map_cons, varE] at hev
      obtain ⟨mvs, _, hargsAll, hfn⟩ := evalExpr_call_inv hev
      cases hargsAll with
      | cons hflEv hargsEv =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hflEv hflLoc
        obtain ⟨rfl, vs, ws, pvs, hvs, hws, hds, hvrs, hencs, hcans⟩ :=
          evalArgs_argsE_backward hden henv hargsE hav hargsEv
        rcases pvs with _ | ⟨pvA, _ | ⟨pvB, _ | _⟩⟩
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
        · cases hencs with
          | cons hencA h1 =>
            cases h1 with
            | cons hencB hnil =>
              cases hnil
              obtain ⟨rfl, fuel, pv', st', cellAddr', cellClass', hphysAll, hext, hencRes, hram'⟩ :=
                rt_arr_append_spec sc rt hfn hram hencA hencB
              exact ⟨rfl, hofPhys hvs hws hds hvrs hcans (hphysAll lc) hext hencRes hram'⟩
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
    | extract =>
      simp only [arrPrimInfo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hinfo
      obtain ⟨rfl, rfl, rfl⟩ := hinfo
      simp only [↓reduceIte, MutExpr.map, List.map_cons, varE] at hev
      obtain ⟨mvs, _, hargsAll, hfn⟩ := evalExpr_call_inv hev
      cases hargsAll with
      | cons hflEv hargsEv =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hflEv hflLoc
        obtain ⟨rfl, vs, ws, pvs, hvs, hws, hds, hvrs, hencs, hcans⟩ :=
          evalArgs_argsE_backward hden henv hargsE hav hargsEv
        rcases pvs with _ | ⟨pvA, _ | ⟨pvS, _ | ⟨pvT, _ | _⟩⟩⟩
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
        · cases hencs with
          | cons hencA h1 =>
            cases h1 with
            | cons hencS h2 =>
              cases h2 with
              | cons hencT hnil =>
                cases hnil
                obtain ⟨rfl, pv', st', cellAddr', cellClass', hphysAll, hext, hencRes, hram'⟩ :=
                  rt_arr_extract_spec sc rt hfn hram hencA hencS hencT
                exact ⟨rfl, hofPhys hvs hws hds hvrs hcans (hphysAll lc) hext hencRes hram'⟩
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
    | copySlice =>
      simp only [arrPrimInfo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hinfo
      obtain ⟨rfl, rfl, rfl⟩ := hinfo
      simp only [↓reduceIte, MutExpr.map, List.map_cons, varE] at hev
      obtain ⟨mvs, _, hargsAll, hfn⟩ := evalExpr_call_inv hev
      cases hargsAll with
      | cons hflEv hargsEv =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hflEv hflLoc
        obtain ⟨rfl, vs, ws, pvs, hvs, hws, hds, hvrs, hencs, hcans⟩ :=
          evalArgs_argsE_backward hden henv hargsE hav hargsEv
        rcases pvs with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | _⟩⟩⟩⟩⟩
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
        · cases hencs with
          | cons he1 h1 =>
            cases h1 with
            | cons he2 h2 =>
              cases h2 with
              | cons he3 h3 =>
                cases h3 with
                | cons he4 h4 =>
                  cases h4 with
                  | cons he5 hnil =>
                    cases hnil
                    obtain ⟨rfl, fuel, pv', st', cellAddr', cellClass', hphysAll, hext, hencRes, hram'⟩ :=
                      rt_arr_copy_slice_spec sc rt hfn hram he1 he2 he3 he4 he5
                    exact ⟨rfl, hofPhys hvs hws hds hvrs hcans (hphysAll lc) hext hencRes hram'⟩
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
    | ofList =>
      simp only [arrPrimInfo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hinfo
      obtain ⟨rfl, rfl, rfl⟩ := hinfo
      simp only [↓reduceIte, MutExpr.map, List.map_cons, varE] at hev
      obtain ⟨mvs, _, hargsAll, hfn⟩ := evalExpr_call_inv hev
      cases hargsAll with
      | cons hflEv hargsEv =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hflEv hflLoc
        obtain ⟨rfl, vs, ws, pvs, hvs, hws, hds, hvrs, hencs, hcans⟩ :=
          evalArgs_argsE_backward hden henv hargsE hav hargsEv
        rcases pvs with _ | ⟨pvXs, _ | _⟩
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
        · cases hencs with
          | cons hencXs hnil =>
            cases hnil
            obtain ⟨nilIdx, consIdx, hli⟩ := rt_arr_of_list_listInfo_some rt hfn
            obtain ⟨nilC, consC, hlcEq, hpins⟩ := ListPins.of_listIndices rt.ctorsNodup hli
            have rt' : RuntimeEnv cx.F.ctors (some (nilIdx, consIdx)) prog := hli ▸ rt
            obtain ⟨rfl, pv', st', cellAddr', cellClass', hphys, hext, hencRes, hram'⟩ :=
              rt_arr_of_list_spec sc rt' hpins hfn hram hencXs (hcans pvXs List.mem_cons_self) hcanonS
            have hphysLc : st.evalArr 0 .ofList [pvXs] lc = some (pv', st') := by
              change st.evalArr 0 .ofList [pvXs] (IxCC.Fir.listCtors cx.F.ctors cx.F.known) = _
              rw [hlcEq]; exact hphys
            exact ⟨rfl, hofPhys hvs hws hds hvrs hcans hphysLc hext hencRes hram'⟩
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
    | toList =>
      simp only [arrPrimInfo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hinfo
      obtain ⟨rfl, rfl, rfl⟩ := hinfo
      simp only [↓reduceIte, MutExpr.map, List.map_cons, varE] at hev
      obtain ⟨mvs, _, hargsAll, hfn⟩ := evalExpr_call_inv hev
      cases hargsAll with
      | cons hflEv hargsEv =>
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hflEv hflLoc
        obtain ⟨rfl, vs, ws, pvs, hvs, hws, hds, hvrs, hencs, hcans⟩ :=
          evalArgs_argsE_backward hden henv hargsE hav hargsEv
        rcases pvs with _ | ⟨pvA, _ | _⟩
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
        · cases hencs with
          | cons hencA hnil =>
            cases hnil
            obtain ⟨nilIdx, consIdx, hli⟩ := rt_arr_to_list_listInfo_some rt hfn
            obtain ⟨nilC, consC, hlcEq, hpins⟩ := ListPins.of_listIndices rt.ctorsNodup hli
            have rt' : RuntimeEnv cx.F.ctors (some (nilIdx, consIdx)) prog := hli ▸ rt
            obtain ⟨rfl, pv', st', cellAddr', cellClass', hphys, hext, hencRes, hram'⟩ :=
              rt_arr_to_list_spec sc rt' hpins hfn hram hencA
            have hphysLc : st.evalArr 0 .toList [pvA] lc = some (pv', st') := by
              change st.evalArr 0 .toList [pvA] (IxCC.Fir.listCtors cx.F.ctors cx.F.known) = _
              rw [hlcEq]; exact hphys
            exact ⟨rfl, hofPhys hvs hws hds hvrs hcans hphysLc hext hencRes hram'⟩
        · have := hvrs.length_eq.symm.trans (hds.length.trans (firEvalArgs_length hws)); simp [hargsLen] at this
  · simp [hlen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest1

/-! ### 3.4 `resetE` Backward Lemma -/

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
    {ctors : List IxCC.Lam.CtorInfo} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {locals : MutEnvironment F Nat} :
    ∀ (off : Nat) (fields : List (Option IxCC.Fir.Var)) (pvs : List PhysVal) (mask : Nat),
      (∀ j, Nat.testBit mask (off + j) = match fields[j]? with | some (some _) => true | _ => false) →
      (hlen : pvs.length = fields.length) →
      (∀ j (hj : j < fields.length),
        ∃ mv, locals.find? (·.1 == fieldPatName (off + j)) = some (fieldPatName (off + j), mv) ∧
          EncVal ctors cellAddr cellClass (pvs[j]'(hlen.symm ▸ hj)) mv) →
      List.Forall₂
        (fun nm pv => ∃ mv, locals.find? (·.1 == nm) = some (nm, mv) ∧
          EncVal ctors cellAddr cellClass pv mv)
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
          EncVal ctors cellAddr cellClass (pvs[j]'(hlen'.symm ▸ hj)) mv := by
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
    {ctors : List IxCC.Lam.CtorInfo} {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {locals : MutEnvironment F Nat} :
    ∀ (off : Nat) (fields : List (Option IxCC.Fir.Var)) (pvs : List PhysVal) (mask : Nat),
      (∀ j, Nat.testBit mask (off + j) = match fields[j]? with | some (some _) => true | _ => false) →
      (hlen : pvs.length = fields.length) →
      (∀ j (hj : j < fields.length),
        ∃ mv, locals.find? (·.1 == fieldPatName (off + j)) = some (fieldPatName (off + j), mv) ∧
          EncVal ctors cellAddr cellClass (pvs[j]'(hlen.symm ▸ hj)) mv) →
      List.Forall₂
        (fun nm pv => ∃ mv, locals.find? (·.1 == nm) = some (nm, mv) ∧
          EncVal ctors cellAddr cellClass pv mv)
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
          EncVal ctors cellAddr cellClass (pvs[j]'(hlen'.symm ▸ hj)) mv := by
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
`EnvRel`, `SlotEnvRel`, `OptAddrLive`, and `PhysState.canonicalCtors`. -/
private theorem evalExpr_resetE_backward
    {prog : MutProgram F} {cx : Cx} {listInfo : Option (Nat × Nat)}
    (scCast : PrimSpec.SmallCast F) (rt : RuntimeEnv cx.F.ctors listInfo prog)
    (hnoArr : ∀ e ∈ cx.F.ctors, e.key ≠ .arr)
    {H H' : IxCC.Own.Heap false} {st : PhysState} {φ : Nat → Option Nat} {fl : FreeLists}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ext : Nat → Nat} {rest : List RVal}
    {ρo : IxCC.Own.Env} {locals : MutEnvironment F Nat} {nx : String}
    {x : IxCC.Fir.Var} {ctor : IxCC.Fir.CtorInfo} {fields : List (Option IxCC.Fir.Var)}
    {uniq : Bool} {re : MutExpr Nat}
    {vx sv : RVal} {pv : PhysVal} {mv mvSlot : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F}
    (hsim : SimHeap H st φ fl) (hram : RamRel cx.F.ctors st cellAddr cellClass ram)
    (hcanonS : PhysState.canonicalCtors cx.F.ctors st)
    (hflLoc : locals.find? (·.1 == flParamName) = some (flParamName, flPtr))
    (hloc : locals.find? (·.1 == nx) = some (nx, mv))
    (hx : ρo.get? x = some vx)
    (hctorKey : ∀ l rc b, vx = .loc l → H.cell? l = some (.live rc .dyn b) → b.ctor.key = ctor.key)
    (hvr : ValRel φ vx pv) (henc : EncVal cx.F.ctors cellAddr cellClass pv mv)
    (hbal : Balance H ext (vx :: rest))
    (hresetE : resetE cx nx ctor fields uniq = .ok re)
    (hevalReset : evalResetMask ρo H x ctor (fieldsMask fields) uniq = .ok (sv, H'))
    (hev : EvalExpr prog locals (re.map Nat.cast) (heap, ram) mvSlot (heap', ram')) :
    heap' = heap ∧
    ∃ opt st' φ' fl',
      mvSlot = encOptCell cellAddr cellClass opt ∧
      OptAddrLive cellAddr opt ∧
      SimHeap H' st' φ' fl' ∧
      RamRel cx.F.ctors st' cellAddr cellClass ram' ∧
      PhysState.canonicalCtors cx.F.ctors st' ∧
      SlotRel φ' sv opt ∧
      (∀ k a, k < H.size → φ' k = some a → φ k = some a) := by
  unfold resetE at hresetE
  cases hce : cx.ctorEntry? ctor.key with
  | none => simp [hce, throw, throwThe, MonadExceptOf.throw] at hresetE
  | some q =>
    rcases q with ⟨idx, entry⟩
    simp only [hce] at hresetE
    by_cases hcond : (entry.arity > 0 && ctor.arity == entry.arity && fields.length == entry.arity &&
        IxCC.Fir.CtorInfo.ofKey cx.F.ctors ctor.key == some ctor) = true
    · simp only [hcond, ↓reduceIte, pure, Except.pure] at hresetE
      have hArityPos : entry.arity > 0 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond; exact hcond.1.1.1
      have hCtorArity : ctor.arity = entry.arity := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond; exact hcond.1.1.2
      have hFieldsLen : fields.length = entry.arity := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond; exact hcond.1.2
      have hOfKey : IxCC.Fir.CtorInfo.ofKey cx.F.ctors ctor.key = some ctor := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond; exact hcond.2
      have hNeArr : ctor.key ≠ .arr := by
        obtain ⟨hg, hk⟩ := ctorEntry?_sound hce
        rw [← hk]; exact hnoArr entry (List.mem_of_getElem? hg)
      have hnotFl : ctor.fieldless = false := by
        simp [IxCC.Fir.CtorInfo.fieldless]; omega
      let scC := sizeClassOfArity entry.arity
      have hCtorClass : sizeClassOfCtor ctor = scC := by
        rw [sizeClassOfCtor_of_ne_arr hNeArr, hCtorArity]
      have hshellFresh : BodyFreshForRam (F := F) cx.F.ctors st cellAddr cellClass ram scC
          (physResetShell ctor) (.construct (objBodyEnumNameOf scC) "Shell" []) :=
        BodyFreshForRam.of_shell hNeArr hCtorClass (fun _ hu => List.eq_of_mem_replicate hu)
      have hptrClass : ∀ {l a : Nat}, vx = .loc l → φ l = some a → cellClass a = scC := by
        intro l a hvxEq hφl
        obtain ⟨rc₀, b, hcl⟩ := hsim.only_live_mapped l a hφl
        obtain ⟨pb₀, _, hcell₀, hbodyRel⟩ := hsim.live_at hcl hφl
        have hbKey : b.ctor.key = ctor.key := hctorKey l rc₀ b hvxEq hcl
        have hpbKey : pb₀.ctor.key = ctor.key := by rw [hbodyRel.1]; exact hbKey
        have hpbCtor : pb₀.ctor = ctor := by
          have h1 := (hcanonS a rc₀ pb₀ hcell₀).1 (hpbKey.symm ▸ hNeArr)
          rw [hpbKey, hOfKey, Option.some.injEq] at h1
          exact h1.symm
        obtain ⟨_, _, _, hszC, _⟩ := ramRel_get_cell_of_st hram hcell₀
        have hszBody : (PhysCell.live rc₀ pb₀).sizeClass = toHeapClass scC := by
          change HeapModel.sizeClassOfCtor pb₀.ctor = toHeapClass scC
          rw [hpbCtor, ← toHeapClass_sizeClassOfCtor, hCtorClass]
        exact toHeapClass_inj (hszC.symm.trans hszBody)
      -- Shared proof for the unique `rc = 1` branch body
      have honUnique : ∀ {l a : Nat} {b : IxCC.Own.Body} {pb : PhysBody}
          {fieldVals : List (MutSourceValue F)} {locBase : MutEnvironment F Nat},
          vx = .loc l →
          φ l = some a →
          0 < cellAddr a →
          a < st.cells.length →
          cellClass a = scC →
          H.cell? l = some (.live 1 .dyn b) →
          st.cells[a]? = some (.live 1 pb) →
          BodyRel φ b pb →
          pb.fields.length = entry.arity →
          List.Forall₂ (EncVal cx.F.ctors cellAddr cellClass) pb.fields fieldVals →
          locBase.find? (·.1 == flParamName) = some (flParamName, flPtr) →
          locBase.find? (·.1 == "_p") = some ("_p", cellPtrOf scC cellAddr a) →
          EvalExpr prog ((fieldPatNames entry.arity).zip fieldVals ++ locBase)
            ((seqE (.write (varE "_p") (cellLiveOfE scC (litE 1) (bodyShellOfE scC)))
              (seqExprs (((fieldPatNames entry.arity).zip fields).filterMap fun (fnm, opt) =>
                if opt.isNone then some (.call rtRcDecName [varE flParamName, varE fnm]) else none)
                (optSomeSlotOfE scC (varE "_p")))).map Nat.cast)
            (heap, ram) mvSlot (heap', ram') →
          heap' = heap ∧
          ∃ opt st' φ' fl',
            mvSlot = encOptCell cellAddr cellClass opt ∧ OptAddrLive cellAddr opt ∧
            SimHeap H' st' φ' fl' ∧ RamRel cx.F.ctors st' cellAddr cellClass ram' ∧
            PhysState.canonicalCtors cx.F.ctors st' ∧
            SlotRel φ' sv opt ∧ (∀ k x, k < H.size → φ' k = some x → φ k = some x) := by
        intro l a b pb fieldVals locBase hvxEq hφl hLiveA haLt hclsA hcl hstCell hbodyRel
          hpbLen hfvEnc hflBase hpBase hbodyEv
        subst hvxEq
        have hfvLen : fieldVals.length = entry.arity := hfvEnc.length_eq.symm.trans hpbLen
        simp only [seqE, MutExpr.map, MutPattern.map] at hbodyEv
        obtain ⟨_, midW, hwrite, hdeadSeq⟩ := evalExpr_seq_inv hbodyEv
        obtain ⟨pCellW, vCellW, _, _, ram1, hpCellW, hvCellW, hwOk, _, hmidW⟩ :=
          evalExpr_write_inv hwrite
        have hpLu : ((fieldPatNames entry.arity).zip fieldVals ++ locBase).find? (·.1 == "_p") =
            some ("_p", cellPtrOf scC cellAddr a) := by
          rw [find?_append_of_not_mem fieldPat_zip_not_mem_p]; exact hpBase
        have hflLu : ((fieldPatNames entry.arity).zip fieldVals ++ locBase).find? (·.1 == flParamName) =
            some (flParamName, flPtr) := by
          rw [find?_append_of_not_mem fieldPat_zip_not_mem_fl]; exact hflBase
        simp only [varE, MutExpr.map] at hpCellW
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCellW hpLu
        simp only [cellLiveOfE, bodyShellOfE, litE, MutExpr.map, List.map_cons, List.map_nil] at hvCellW
        obtain ⟨v1, vSh, _, hv1, hvSh, rfl⟩ := evalExpr_construct2_inv hvCellW
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
        obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv hvSh
        obtain ⟨_, _, _, hpCellWEq, _, _, _, rfl⟩ := writeRam_ok hwOk
        simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpCellWEq
        obtain ⟨rfl, rfl⟩ := hpCellWEq
        let st₁ := st.reuseInPlace a (physResetShell ctor)
        have hram₁ : RamRel cx.F.ctors st₁ cellAddr cellClass
            (ram.set (cellAddr a) (.construct (cellEnumNameOf scC) "Live"
              [.field ((1 : Nat) : F), .construct (objBodyEnumNameOf scC) "Shell" []])) :=
          ramRel_reuseInPlace hram haLt hclsA hshellFresh
        have hcanon₁ : PhysState.canonicalCtors cx.F.ctors st₁ :=
          canonicalCtors_reuseInPlace hcanonS (fun _ => hOfKey) (fun u hu => by
            simp only [physResetShell, List.mem_replicate] at hu
            rw [hu.2]; trivial)
        rw [hmidW] at hdeadSeq
        rw [filterMap_map_deadDecs] at hdeadSeq
        let pDeadFields := (pb.fields.zipIdx 0).filterMap fun (u, j) =>
          if !Nat.testBit (fieldsMask fields) j then some u else none
        have hdeadFor : List.Forall₂
            (fun nm pv' => ∃ mv', ((fieldPatNames entry.arity).zip fieldVals ++ locBase).find?
              (·.1 == nm) = some (nm, mv') ∧ EncVal cx.F.ctors cellAddr cellClass pv' mv')
            (((fieldPatNames entry.arity).zip fields).filterMap fun (fnm, opt) =>
              if opt.isNone then some fnm else none)
            pDeadFields := by
          have h := filterMap_dead_names_forall₂ (ctors := cx.F.ctors)
            (cellAddr := cellAddr) (cellClass := cellClass)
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
        obtain ⟨fuelDec, st₂, ram₂, hdecPhys, _, hram₂, hoptEv⟩ :=
          rt_rc_dec_list_spec scCast rt hdeadSeq hflLu hram₁ hdeadFor
        have hcanon₂ : PhysState.canonicalCtors cx.F.ctors st₂ :=
          canonicalCtors_rcDecList hcanon₁ hdecPhys
        simp only [optSomeSlotOfE, varE, MutExpr.map, List.map_cons, List.map_nil] at hoptEv
        obtain ⟨vP', hvP', rfl⟩ := evalExpr_construct1_inv hoptEv
        obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hvP' hpLu
        cases hfin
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
        refine ⟨rfl, some a, st₂, φ₂, fl₂, by simp [encOptCell, hclsA],
          fun _ h => by cases h; exact hLiveA,
          hsim₂, hram₂, hcanon₂, hslotRel, ?_⟩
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
        simp only [MutExpr.map, MutPattern.map, varE, pValPtrOf, pCellLiveOf, pCellFreeOf, pBodyArity,
          List.map_cons, List.map_nil] at hev
        cases hev with
        | matchValue hscrut hsel hbr =>
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut hloc
          cases henc with
          | nat _ =>
            simp only [selectArm, MutPattern.bindings, valPtrCtorOf_ne_N, and_false, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq] at hsel
            obtain ⟨rfl, rfl⟩ := hsel; exact False.elim (trapOptCellE_impossible hbr)
          | ctor0 _ _ _ _ =>
            simp only [selectArm, MutPattern.bindings, valPtrCtorOf_ne_C0, and_false, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq] at hsel
            obtain ⟨rfl, rfl⟩ := hsel; exact False.elim (trapOptCellE_impossible hbr)
          | arr0 =>
            simp only [selectArm, MutPattern.bindings, valPtrCtorOf_ne_Arr0, and_false, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq] at hsel
            obtain ⟨rfl, rfl⟩ := hsel; exact False.elim (trapOptCellE_impossible hbr)
          | erased =>
            simp only [selectArm, MutPattern.bindings, valPtrCtorOf_ne_E, and_false, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq] at hsel
            obtain ⟨rfl, rfl⟩ := hsel; exact False.elim (trapOptCellE_impossible hbr)
          | @ptr a hLiveA =>
            have hlocL : ∃ l, vx = .loc l ∧ φ l = some a := by
              cases vx with
              | loc l => exact ⟨l, rfl, hvr⟩
              | lit _ | ctor0 _ | erased => simp [ValRel] at hvr
            obtain ⟨l, rfl, hφl⟩ := hlocL
            have hclsA : cellClass a = scC := hptrClass rfl hφl
            rw [hclsA] at hsel
            dsimp only [scC] at hsel
            simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
              pure, and_self, ↓reduceIte, List.append_nil, Option.some.injEq, Prod.mk.injEq] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            cases hbr with
            | matchValue hreadP hselP hbrP =>
              obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
              obtain ⟨_, _, hpEq, hgetCell, htyCell⟩ := readRam_ok hreadOk
              simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq
              obtain ⟨rfl, rfl⟩ := hpEq
              obtain ⟨pc, hstCell, haLt, _, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell htyCell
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
                  · have hrc1 : rc = 1 := (smallCast_rc_eq_one scCast hRcLt).mp h1
                    subst hrc1
                    simp only [selectArm, MutPattern.bindings, ↓reduceIte, Option.some.injEq,
                      Prod.mk.injEq] at hselRc
                    obtain ⟨rfl, rfl⟩ := hselRc
                    cases hbrRc with
                    | matchValue hscrutB hselB hbrB =>
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB rfl
                      generalize hscB : sizeClassOfArity entry.arity = scB at hBody hselB
                      cases hBody with
                      | shell _ _ _ =>
                        simp only [selectArm, MutPattern.bindings,
                          arityCtorName_ne_shell entry.arity, and_false, ↓reduceIte,
                          Option.some.injEq, Prod.mk.injEq] at hselB
                        obtain ⟨rfl, rfl⟩ := hselB
                        exact False.elim (trapOptCellE_impossible hbrB)
                      | arr _ _ _ _ _ _ _ _ _ =>
                        simp only [selectArm, MutPattern.bindings,
                          arityCtorName_ne_arr entry.arity, and_false, ↓reduceIte,
                          Option.some.injEq, Prod.mk.injEq] at hselB
                        obtain ⟨rfl, rfl⟩ := hselB
                        exact False.elim (trapOptCellE_impossible hbrB)
                      | @ctor _ idx' entry' fieldVals _ _ hEntry' _ _ _ hFieldsLen' hFieldsEnc =>
                        by_cases harEq : entry'.arity = entry.arity
                        · by_cases hidxF : ((idx : Nat) : F) = (idx' : F)
                          · have hidxLt : idx < cx.F.ctors.length :=
                              (List.getElem?_eq_some_iff.mp (ctorEntry?_sound hce).1).1
                            have hidx'Lt : idx' < cx.F.ctors.length :=
                              (List.getElem?_eq_some_iff.mp (ctorEntry?_sound hEntry').1).1
                            have hidxEq : idx = idx' :=
                              smallCast_rc_inj scCast
                                (Nat.lt_trans hidxLt rt.ctorsSmall)
                                (Nat.lt_trans hidx'Lt rt.ctorsSmall) hidxF
                            subst hidxEq
                            obtain ⟨_, hentryEq⟩ := ctorKey_eq_of_entry_idx hEntry' hce
                            subst hentryEq
                            have hfvLen : fieldVals.length = entry'.arity :=
                              hFieldsEnc.length_eq.symm.trans hFieldsLen'
                            have hbindLen : (fieldPatNames entry'.arity).length = fieldVals.length := by
                              simp [fieldPatNames, hfvLen]
                            have hmapPats : (fieldPats entry'.arity).map (MutPattern.map (Nat.cast : Nat → F)) =
                                (fieldPatNames entry'.arity).map (MutPattern.bind : String → MutPattern F) := by
                              simp [fieldPats, List.map_map, Function.comp_def, MutPattern.map]
                            simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                              hmapPats, and_self, bind, Option.bind, pure, ↓reduceIte,
                              bindingsList_map_bind_local hbindLen, List.nil_append,
                              Option.some.injEq, Prod.mk.injEq] at hselB
                            obtain ⟨rfl, rfl⟩ := hselB
                            obtain ⟨rc₀, b, hcl⟩ := hsim.only_live_mapped l a hφl
                            obtain ⟨pb₀, _, hcell₀, hbodyRel⟩ := hsim.live_at hcl hφl
                            rw [hstCell] at hcell₀
                            simp only [Option.some.injEq, PhysCell.live.injEq] at hcell₀
                            obtain ⟨rfl, rfl⟩ := hcell₀
                            have hflBase : ([("_rc", .field ((1 : Nat) : F)),
                                ("_body", .construct (objBodyEnumNameOf scC) (arityCtorName entry'.arity)
                                  (.field (idx : F) :: fieldVals)),
                                ("_p", cellPtrOf scC cellAddr a)] ++ locals).find? (·.1 == flParamName) =
                                some (flParamName, flPtr) := by
                              rw [find?_append_of_not_mem (by
                                intro q hq
                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                                rcases hq with rfl | rfl | rfl <;> exact underscore_ne_fl (by simp))]
                              exact hflLoc
                            rw [← hscB] at hbrB
                            exact honUnique rfl hφl hLiveA haLt hclsA hcl hstCell hbodyRel
                              hFieldsLen' hFieldsEnc hflBase rfl hbrB
                          · simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                              harEq, hidxF, and_self, bind, Option.bind, ↓reduceIte,
                              Option.some.injEq, Prod.mk.injEq] at hselB
                            obtain ⟨rfl, rfl⟩ := hselB
                            exact False.elim (trapOptCellE_impossible hbrB)
                        · have hneNm : arityCtorName entry.arity ≠ arityCtorName entry'.arity :=
                            fun he => harEq (arityCtorName_inj he).symm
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
        simp only [MutExpr.map, MutPattern.map, varE, pValPtrOf, pCellLiveOf, pCellFreeOf, pBodyArity,
          List.map_cons, List.map_nil] at hev
        cases hev with
        | matchValue hscrut hsel hbr =>
          obtain ⟨hscrutEq, rfl⟩ := evalExpr_var_eq hscrut hloc
          rw [hscrutEq] at hsel
          have hnonPtr : ∀ (hSkip : MutPattern.bindings
              (MutPattern.construct valEnumName (valPtrCtorOf (sizeClassOfArity entry.arity))
                [MutPattern.bind "_p"]) mv = none)
              (hnotLoc : ∀ l, vx ≠ .loc l),
              heap' = heap ∧
              ∃ opt st' φ' fl',
                mvSlot = encOptCell cellAddr cellClass opt ∧
                OptAddrLive cellAddr opt ∧
                SimHeap H' st' φ' fl' ∧
                RamRel cx.F.ctors st' cellAddr cellClass ram' ∧
                PhysState.canonicalCtors cx.F.ctors st' ∧
                SlotRel φ' sv opt ∧
                (∀ k a, k < H.size → φ' k = some a → φ k = some a) := by
            intro hSkip hnotLoc
            simp only [selectArm, hSkip, MutPattern.bindings, Option.some.injEq,
              Prod.mk.injEq] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            by_cases hmask0 : fieldsMask fields = 0
            · simp only [hmask0, beq_self_eq_true, ↓reduceIte, optNoneE, MutExpr.map] at hbr
              obtain ⟨rfl, hfin⟩ := evalExpr_construct0_inv hbr
              cases hfin
              cases vx with
              | loc l => exact absurd rfl (hnotLoc l)
              | lit _ | ctor0 _ | erased =>
                simp only [evalResetMask, hnotFl, Bool.false_eq_true, ↓reduceIte, hx, hmask0] at hevalReset
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (IxCC.Sem.Result.ok.inj hevalReset)
                exact ⟨rfl, none, st, φ, fl, rfl, (fun _ h => by cases h), hsim, hram, hcanonS,
                  trivial, fun _ _ _ h => h⟩
            · have hmf : (fieldsMask fields == 0) = false := beq_false_of_ne hmask0
              simp only [hmf, Bool.false_eq_true, ↓reduceIte] at hbr
              exact False.elim (trapOptCellE_impossible hbr)
          cases henc with
          | nat _ =>
            exact hnonPtr (by simp [MutPattern.bindings, valPtrCtorOf_ne_N])
              (fun l he => by subst he; simp [ValRel] at hvr)
          | ctor0 _ _ _ _ =>
            exact hnonPtr (by simp [MutPattern.bindings, valPtrCtorOf_ne_C0])
              (fun l he => by subst he; simp [ValRel] at hvr)
          | arr0 =>
            exact hnonPtr (by simp [MutPattern.bindings, valPtrCtorOf_ne_Arr0])
              (fun l he => by subst he; simp [ValRel] at hvr)
          | erased =>
            exact hnonPtr (by simp [MutPattern.bindings, valPtrCtorOf_ne_E])
              (fun l he => by subst he; simp [ValRel] at hvr)
          | @ptr a hLiveA =>
            have hlocL : ∃ l, vx = .loc l ∧ φ l = some a := by
              cases vx with
              | loc l => exact ⟨l, rfl, hvr⟩
              | lit _ | ctor0 _ | erased => simp [ValRel] at hvr
            obtain ⟨l, rfl, hφl⟩ := hlocL
            have hclsA : cellClass a = scC := hptrClass rfl hφl
            rw [hclsA] at hsel
            dsimp only [scC] at hsel
            simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
              pure, and_self, ↓reduceIte, List.append_nil, Option.some.injEq, Prod.mk.injEq] at hsel
            obtain ⟨rfl, rfl⟩ := hsel
            cases hbr with
            | matchValue hreadP hselP hbrP =>
              obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
              obtain ⟨_, _, hpEq, hgetCell, htyCell⟩ := readRam_ok hreadOk
              simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq
              obtain ⟨rfl, rfl⟩ := hpEq
              obtain ⟨pc, hstCell, haLt, _, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell htyCell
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
                  generalize hscB : sizeClassOfArity entry.arity = scB at hBody hselB
                  cases hBody with
                  | shell _ _ _ =>
                    simp only [selectArm, MutPattern.bindings,
                      arityCtorName_ne_shell entry.arity, and_false, ↓reduceIte,
                      Option.some.injEq, Prod.mk.injEq] at hselB
                    obtain ⟨rfl, rfl⟩ := hselB
                    exact False.elim (trapOptCellE_impossible hbrB)
                  | arr _ _ _ _ _ _ _ _ _ =>
                    simp only [selectArm, MutPattern.bindings,
                      arityCtorName_ne_arr entry.arity, and_false, ↓reduceIte,
                      Option.some.injEq, Prod.mk.injEq] at hselB
                    obtain ⟨rfl, rfl⟩ := hselB
                    exact False.elim (trapOptCellE_impossible hbrB)
                  | @ctor _ idx' entry' fieldVals _ _ hEntry' _ _ _ hFieldsLen' hFieldsEnc =>
                    by_cases harEq : entry'.arity = entry.arity
                    · by_cases hidxF : ((idx : Nat) : F) = (idx' : F)
                      · have hidxLt : idx < cx.F.ctors.length :=
                          (List.getElem?_eq_some_iff.mp (ctorEntry?_sound hce).1).1
                        have hidx'Lt : idx' < cx.F.ctors.length :=
                          (List.getElem?_eq_some_iff.mp (ctorEntry?_sound hEntry').1).1
                        have hidxEq : idx = idx' :=
                          smallCast_rc_inj scCast
                            (Nat.lt_trans hidxLt rt.ctorsSmall)
                            (Nat.lt_trans hidx'Lt rt.ctorsSmall) hidxF
                        subst hidxEq
                        obtain ⟨_, hentryEq⟩ := ctorKey_eq_of_entry_idx hEntry' hce
                        subst hentryEq
                        have hfvLen : fieldVals.length = entry'.arity :=
                          hFieldsEnc.length_eq.symm.trans hFieldsLen'
                        have hbindLen : (fieldPatNames entry'.arity).length = fieldVals.length := by
                          simp [fieldPatNames, hfvLen]
                        have hmapPats : (fieldPats entry'.arity).map (MutPattern.map (Nat.cast : Nat → F)) =
                            (fieldPatNames entry'.arity).map (MutPattern.bind : String → MutPattern F) := by
                          simp [fieldPats, List.map_map, Function.comp_def, MutPattern.map]
                        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                          hmapPats, and_self, bind, Option.bind, pure, ↓reduceIte,
                          bindingsList_map_bind_local hbindLen, List.nil_append,
                          Option.some.injEq, Prod.mk.injEq] at hselB
                        obtain ⟨rfl, rfl⟩ := hselB
                        rw [← hscB] at hbrB
                        obtain ⟨rc₀, b, hcl⟩ := hsim.only_live_mapped l a hφl
                        obtain ⟨pb₀, _, hcell₀, hbodyRel⟩ := hsim.live_at hcl hφl
                        rw [hstCell] at hcell₀
                        simp only [Option.some.injEq, PhysCell.live.injEq] at hcell₀
                        obtain ⟨rfl, rfl⟩ := hcell₀
                        have hrcLu : ((fieldPatNames entry'.arity).zip fieldVals ++
                            [("_rc", .field (rc : F)),
                             ("_body", .construct (objBodyEnumNameOf scC) (arityCtorName entry'.arity)
                               (.field (idx : F) :: fieldVals)),
                             ("_p", cellPtrOf scC cellAddr a)] ++ locals).find? (·.1 == "_rc") =
                            some ("_rc", .field (rc : F)) := by
                          rw [List.append_assoc, find?_append_of_not_mem]
                          · rfl
                          · intro q hq
                            have hm := (List.of_mem_zip hq).1
                            simp only [fieldPatNames, List.mem_map] at hm
                            obtain ⟨j, _, hj⟩ := hm; rw [← hj]
                            intro he; have h := congrArg String.toList he; simp [fieldPatName] at h
                        have hflBase : ([("_rc", .field (rc : F)),
                            ("_body", .construct (objBodyEnumNameOf scC) (arityCtorName entry'.arity)
                              (.field (idx : F) :: fieldVals)),
                            ("_p", cellPtrOf scC cellAddr a)] ++ locals).find? (·.1 == flParamName) =
                            some (flParamName, flPtr) := by
                          rw [find?_append_of_not_mem (by
                            intro q hq
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                            rcases hq with rfl | rfl | rfl <;> exact underscore_ne_fl (by simp))]
                          exact hflLoc
                        have hpLu : ((fieldPatNames entry'.arity).zip fieldVals ++
                            ([("_rc", .field (rc : F)),
                              ("_body", .construct (objBodyEnumNameOf scC) (arityCtorName entry'.arity)
                                (.field (idx : F) :: fieldVals)),
                              ("_p", cellPtrOf scC cellAddr a)] ++ locals)).find? (·.1 == "_p") =
                            some ("_p", cellPtrOf scC cellAddr a) := by
                          rw [find?_append_of_not_mem fieldPat_zip_not_mem_p]; rfl
                        cases hbrB with
                        | matchValue hscrutRc hselRc hbrRc =>
                          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutRc (by simpa [List.append_assoc] using hrcLu)
                          have hne0 : ((0 : Nat) : F) ≠ (rc : F) := by
                            intro h0; have := (smallCast_rc_eq_zero scCast hRcLt).mp h0; omega
                          simp only [selectArm, MutPattern.bindings, hne0, ↓reduceIte] at hselRc
                          by_cases h1 : ((1 : Nat) : F) = (rc : F)
                          · have hrc1 : rc = 1 := (smallCast_rc_eq_one scCast hRcLt).mp h1
                            subst hrc1
                            simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hselRc
                            obtain ⟨rfl, rfl⟩ := hselRc
                            exact honUnique rfl hφl hLiveA haLt hclsA hcl hstCell hbodyRel
                              hFieldsLen' hFieldsEnc hflBase rfl hbrRc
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
                                    ("_body", .construct (objBodyEnumNameOf scC) (arityCtorName entry'.arity)
                                      (.field (idx : F) :: fieldVals)),
                                    ("_p", cellPtrOf scC cellAddr a)] ++ locals)).find? (·.1 == nm) =
                                    some (nm, mv') ∧ EncVal cx.F.ctors cellAddr cellClass pv' mv')
                                (((fieldPatNames entry'.arity).zip fields).filterMap fun (fnm, opt) =>
                                  if opt.isSome then some fnm else none)
                                pLiveFields := by
                              have h := filterMap_live_names_forall₂ (ctors := cx.F.ctors)
                                (cellAddr := cellAddr) (cellClass := cellClass)
                                (locals := (fieldPatNames entry'.arity).zip fieldVals ++
                                  ([("_rc", .field (rc : F)),
                                    ("_body", .construct (objBodyEnumNameOf scC) (arityCtorName entry'.arity)
                                      (.field (idx : F) :: fieldVals)),
                                    ("_p", cellPtrOf scC cellAddr a)] ++ locals))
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
                            obtain ⟨st₁, ram₁, hincPhys, _, hram₁, hcont⟩ :=
                              rt_rc_inc_list_spec scCast rt hbrRc hram hliveFor
                            have hcanon₁ : PhysState.canonicalCtors cx.F.ctors st₁ :=
                              canonicalCtors_rcIncList hcanonS hincPhys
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
                            simp only [MutExpr.map, MutPattern.map, litE, subE, cellLiveOfE,
                              optNoneE, List.map_cons, List.map_nil] at hcont
                            cases hcont with
                            | matchValue hreadP1 hselP1 hbrP1 =>
                              obtain ⟨pCell1, hpCell1, hreadOk1⟩ := evalExpr_read_inv hreadP1
                              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell1 hpLu
                              obtain ⟨_, _, hpEq1, hgetCell1, htyCell1⟩ := readRam_ok hreadOk1
                              simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq1
                              obtain ⟨rfl, rfl⟩ := hpEq1
                              obtain ⟨pc₁, hstCell₁, haLt₁, _, _, hpc₁Enc⟩ :=
                                ramRel_get_cell hram₁ hgetCell1 htyCell1
                              rw [hcellA₁, Option.some.injEq] at hstCell₁
                              subst hstCell₁
                              cases hpc₁Enc with
                              | @live _ _ mvBody₁ _ hRc₁Lt hBody₁ =>
                                dsimp only [scC] at hselP1
                                simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                                  bind, Option.bind, pure, List.cons_append, List.nil_append] at hselP1
                                obtain ⟨rfl, rfl⟩ := hselP1
                                cases hbrP1 with
                                | matchValue hscrutRc1 hselRc1 hbrRc1 =>
                                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutRc1 rfl
                                  have hne10 : ((0 : Nat) : F) ≠ (rc₁ : F) := by
                                    intro h0; have := (smallCast_rc_eq_zero scCast hRc₁Lt).mp h0; omega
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
                                            ("_body", .construct (objBodyEnumNameOf scC) (arityCtorName entry'.arity)
                                              (.field (idx : F) :: fieldVals)),
                                            ("_p", cellPtrOf scC cellAddr a)] ++ locals))).find? (·.1 == "_p") =
                                        some ("_p", cellPtrOf scC cellAddr a) := by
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
                                    simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpCell2Eq
                                    obtain ⟨rfl, rfl⟩ := hpCell2Eq
                                    have hrc₁Ge2 : 2 ≤ rc₁ := by omega
                                    rw [nat_cast_sub_one (by omega)] at hmidW1
                                    rw [hmidW1] at hoptNone
                                    obtain ⟨rfl, hfin⟩ := evalExpr_construct0_inv hoptNone
                                    cases hfin
                                    let st₂ : PhysState := { st₁ with cells := st₁.cells.set a (.live (rc₁ - 1) pb₁) }
                                    have hram₂ : RamRel cx.F.ctors st₂ cellAddr cellClass
                                        (ram₁.set (cellAddr a)
                                          (.construct (cellEnumNameOf scC) "Live"
                                            [.field ((rc₁ - 1 : Nat) : F), mvBody₁])) :=
                                      ramRel_set_cell_same_body hram₁ haLt₁ hclsA hgetCell1
                                        (by omega) (by omega) hBody₁
                                    have hcanon₂ : PhysState.canonicalCtors cx.F.ctors st₂ :=
                                      canonicalCtors_set_live hcanon₁
                                        (hcanon₁ a rc₁ pb₁ hcellA₁).1 (hcanon₁ a rc₁ pb₁ hcellA₁).2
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
                                    exact ⟨rfl, none, st₂, φ, fl, rfl, (fun _ h => by cases h),
                                      hsim₂, hram₂, hcanon₂, trivial, fun _ _ _ h => h⟩
                      · simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                          harEq, hidxF, and_self, bind, Option.bind, ↓reduceIte,
                          Option.some.injEq, Prod.mk.injEq] at hselB
                        obtain ⟨rfl, rfl⟩ := hselB
                        exact False.elim (trapOptCellE_impossible hbrB)
                    · have hneNm : arityCtorName entry.arity ≠ arityCtorName entry'.arity :=
                        fun he => harEq (arityCtorName_inj he).symm
                      simp only [selectArm, MutPattern.bindings, hneNm, and_false, ↓reduceIte,
                        Option.some.injEq, Prod.mk.injEq] at hselB
                      obtain ⟨rfl, rfl⟩ := hselB
                      exact False.elim (trapOptCellE_impossible hbrB)
    · simp [hcond, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hresetE

/-! ### 3.5 `reuseE` Backward Lemma (Same-Class In-Place + Cross-Class Free-Push/Alloc) -/

private theorem selectArm_reuseSlotArms_some_eq {F : Type} [NatCast F] [DecidableEq F]
    (sc scReset : SizeClass) (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass) (a : Nat)
    (noneArm : MutExpr Nat) (hca : cellClass a = scReset) :
    selectArm (encOptCell (F := F) cellAddr cellClass (some a))
      ([reuseSlotClassArm sc scReset, (pOptNone, noneArm),
        (.wildcard, trapValE "reuse: unexpected slot class")].map
        fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
    some ([("_p", cellPtrOf (cellClass a) cellAddr a)],
      (reuseSlotClassArm sc (cellClass a)).2.map (Nat.cast : Nat → F)) := by
  subst hca
  cases hca0 : cellClass a <;> cases sc <;>
    simp [encOptCell, hca0, reuseSlotClassArm, pOptSomeSlotOf, pOptNone, optSomeCtorOf,
      selectArm, MutPattern.map, MutPattern.bindings, MutPattern.bindingsList]

private theorem selectArm_reuseSlotArms_some_ne {F : Type} [NatCast F] [DecidableEq F]
    (sc scReset : SizeClass) (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass) (a : Nat)
    (noneArm : MutExpr Nat) (hne : cellClass a ≠ scReset) :
    selectArm (encOptCell (F := F) cellAddr cellClass (some a))
      ([reuseSlotClassArm sc scReset, (pOptNone, noneArm),
        (.wildcard, trapValE "reuse: unexpected slot class")].map
        fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
    some ([], (trapValE "reuse: unexpected slot class").map (Nat.cast : Nat → F)) := by
  cases hca : cellClass a <;> cases scReset <;> cases sc <;>
    simp [hca] at hne <;>
    simp [encOptCell, hca, reuseSlotClassArm, pOptSomeSlotOf, pOptNone, optSomeCtorOf,
      selectArm, MutPattern.map, MutPattern.bindings]

private theorem selectArm_reuseSlotArms_none {F : Type} [NatCast F] [DecidableEq F]
    (sc scReset : SizeClass) (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass)
    (noneArm : MutExpr Nat) :
    selectArm (encOptCell (F := F) cellAddr cellClass none)
      ([reuseSlotClassArm sc scReset, (pOptNone, noneArm),
        (.wildcard, trapValE "reuse: unexpected slot class")].map
        fun arm => (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
    some ([], noneArm.map (Nat.cast : Nat → F)) := by
  cases scReset <;> cases sc <;>
    simp [encOptCell, reuseSlotClassArm, pOptSomeSlotOf, pOptNone, optSomeCtorOf,
      selectArm, MutPattern.map, MutPattern.bindings, MutPattern.bindingsList]

private theorem evalExpr_reuseE_backward
    {prog : MutProgram F} {cx : Cx} {listInfo : Option (Nat × Nat)}
    (rt : RuntimeEnv cx.F.ctors listInfo prog)
    (hnoArr : ∀ e ∈ cx.F.ctors, e.key ≠ .arr)
    {H : IxCC.Own.Heap false} {st : PhysState} {φ : Nat → Option Nat} {fl : FreeLists}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass} {ext : Nat → Nat} {Γ : Ctx}
    {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env} {vm : VarMap}
    {locals : MutEnvironment F Nat}
    {s : Nat} {scReset : SizeClass} {ctor : IxCC.Fir.CtorInfo} {args : List IxCC.Fir.Arg}
    {uniq : Bool}
    {re : MutExpr Nat} {sv : RVal} {opt : Option Nat} {rest : List RVal}
    {mvRes : MutSourceValue F} {heap heap' : MutHeap F} {ram ram' : MutRam F}
    (hsim : SimHeap H st φ fl) (hram : RamRel cx.F.ctors st cellAddr cellClass ram)
    (hcanonS : PhysState.canonicalCtors cx.F.ctors st)
    (hden : ∀ x, Γ.avail x = true → ∃ v w, ρo.get? x = some v ∧ ρf.get? x = some w ∧
      IxCC.Own.Proof.Den H v w)
    (henv : ∀ x nm v, vm.lookup x = some nm → Γ.avail x = true → ρo.get? x = some v →
      ∃ pv mv, locals.find? (·.1 == nm) = some (nm, mv) ∧
        ValRel φ v pv ∧ EncVal cx.F.ctors cellAddr cellClass pv mv ∧ PhysVal.canonicalCtor cx.F.ctors pv)
    (hflLoc : locals.find? (·.1 == flParamName) = some (flParamName, flPtr))
    (hslotLoc : locals.find? (·.1 == slotName s) = some (slotName s, encOptCell cellAddr cellClass opt))
    (hslotRel : SlotRel φ sv opt)
    (hoptLive : OptAddrLive cellAddr opt)
    (huniqSlot : ∀ l, sv = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b))
    (hreuseE : reuseE cx vm s scReset ctor args uniq = .ok re)
    (hav : ∀ y, IxCC.Fir.Arg.var y ∈ args → Γ.avail y = true)
    (hbal : ∀ vs, IxCC.Own.evalArgs ρo args = some vs → Balance H ext (sv :: (vs ++ rest)))
    (hev : EvalExpr prog locals (re.map Nat.cast) (heap, ram) mvRes (heap', ram')) :
    heap' = heap ∧
    ∃ vs ws v H' a st' φ' fl' cellAddr' cellClass',
      IxCC.Own.evalArgs ρo args = some vs ∧
      IxCC.Fir.evalArgs ρf args = some ws ∧
      IxCC.Sem.Forall2 (IxCC.Own.Proof.Den H) vs ws ∧
      IxCC.Fir.evalRhs cx.F ρf (.ctor ctor args) = .ok (.ctor ctor ws) ∧
      evalReuseVal ρo H sv ctor args uniq = .ok (v, H') ∧
      SimHeap H' st' φ' fl' ∧
      CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
      RamRel cx.F.ctors st' cellAddr' cellClass' ram' ∧
      PhysState.canonicalCtors cx.F.ctors st' ∧
      ValRel φ' v (.ptr a) ∧
      EncVal cx.F.ctors cellAddr' cellClass' (.ptr a) mvRes ∧
      (∀ u pu, ValRel φ u pu → (∀ l, sv = .loc l → u ≠ .loc l) → ValRel φ' u pu) := by
  unfold reuseE at hreuseE
  cases hce : cx.ctorEntry? ctor.key with
  | none => simp [hce, throw, throwThe, MonadExceptOf.throw] at hreuseE
  | some q =>
    rcases q with ⟨idx, entry⟩
    simp only [hce] at hreuseE
    by_cases hcond : (entry.arity > 0 && ctor.arity == entry.arity && args.length == entry.arity &&
        IxCC.Fir.CtorInfo.ofKey cx.F.ctors ctor.key == some ctor) = true
    · simp only [hcond, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hreuseE
      obtain ⟨aes, has, hdone⟩ := Aiur.except_bind_ok.mp hreuseE
      obtain rfl := Aiur.except_pure_ok.mp hdone
      have hArityPos : entry.arity > 0 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond; exact hcond.1.1.1
      have hCtorArity : ctor.arity = entry.arity := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond; exact hcond.1.1.2
      have hArgsLen : args.length = entry.arity := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond; exact hcond.1.2
      have hOfKey : IxCC.Fir.CtorInfo.ofKey cx.F.ctors ctor.key = some ctor := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond; exact hcond.2
      have hNeArr : ctor.key ≠ .arr := by
        obtain ⟨hg, hk⟩ := ctorEntry?_sound hce
        rw [← hk]; exact hnoArr entry (List.mem_of_getElem? hg)
      have hnotFl : ctor.fieldless = false := by
        simp [IxCC.Fir.CtorInfo.fieldless]; omega
      let scC := sizeClassOfArity entry.arity
      simp only [letE, bodyArityE, litE, MutExpr.map, MutPattern.map] at hev
      obtain ⟨mvBody, midB, hbodyEv, hmatch⟩ := evalExpr_letBind_inv hev
      simp only [List.map_cons] at hbodyEv
      cases hbodyEv with
      | construct hargsAll =>
        cases hargsAll with
        | cons hlitIdx hargsEv =>
          simp only [MutExpr.map] at hlitIdx
          obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hlitIdx
          rename_i mvs
          obtain ⟨rfl, vs, ws, pvs, hvs, hws, hds, hvrs, hencs, hcans⟩ :=
            evalArgs_argsE_backward hden henv has hav hargsEv
          have hwsLen : ws.length = ctor.arity :=
            (firEvalArgs_length hws).trans (hArgsLen.trans hCtorArity.symm)
          have hvsLen : vs.length = ctor.arity := hds.length.trans hwsLen
          have hfirRhs : IxCC.Fir.evalRhs cx.F ρf (.ctor ctor args) = .ok (.ctor ctor ws) := by
            simp [IxCC.Fir.evalRhs, hws, hwsLen]
          have hpvsLen : pvs.length = entry.arity :=
            hvrs.length_eq.symm.trans (hvsLen.trans hCtorArity)
          have hBodyClass : HeapModel.sizeClassOfBody { ctor, fields := pvs } = toHeapClass scC := by
            change HeapModel.sizeClassOfCtor ctor = toHeapClass (sizeClassOfArity entry.arity)
            rw [← hCtorArity]
            exact (toHeapClass_sizeClassOfArity hNeArr).symm
          have hfreshBody : ∀ (stX : PhysState) (ramX : MutRam F),
              BodyFreshForRam cx.F.ctors stX cellAddr cellClass ramX scC { ctor, fields := pvs }
                (.construct (objBodyEnumNameOf scC) (arityCtorName entry.arity)
                  (.field (idx : F) :: mvs)) :=
            fun _ _ => BodyFreshForRam.of_ctor hNeArr hce hArityPos hCtorArity rfl hpvsLen hencs
          have hslotLu : (("_body", .construct (objBodyEnumNameOf scC) (arityCtorName entry.arity)
              (.field (idx : F) :: mvs)) :: locals).find? (·.1 == slotName s) =
              some (slotName s, encOptCell cellAddr cellClass opt) := by
            have hne : "_body" ≠ slotName s := underscore_ne_slotName rfl s
            simp [beq_false_of_ne hne, hslotLoc]
          have hflLu : (("_body", .construct (objBodyEnumNameOf scC) (arityCtorName entry.arity)
              (.field (idx : F) :: mvs)) :: locals).find? (·.1 == flParamName) =
              some (flParamName, flPtr) := by
            have hne : "_body" ≠ flParamName := underscore_ne_fl rfl
            simp [beq_false_of_ne hne, hflLoc]
          simp only [MutExpr.map, varE] at hmatch
          cases hmatch with
          | matchValue hscrut hsel hbr =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut hslotLu
            cases opt with
            | some a =>
              have hLiveA : 0 < cellAddr a := hoptLive a rfl
              have haLt : a < st.cells.length := ramRel_addr_lt_of_pos hram hLiveA
              have hstCellEx : ∃ pc, st.cells[a]? = some pc :=
                ⟨st.cells[a]'haLt, List.getElem?_eq_getElem haLt⟩
              obtain ⟨pc, hstCell⟩ := hstCellEx
              obtain ⟨_, _, _, hpcClass, _⟩ := ramRel_get_cell_of_st hram hstCell
              by_cases hcaReset : cellClass a = scReset
              · have hselEq := selectArm_reuseSlotArms_some_eq (F := F) scC scReset cellAddr
                  cellClass a
                  (if uniq then trapValE "reuse: empty static unique slot"
                   else valPtrOfE scC (.call (rtAllocCellNameOf scC) [varE flParamName, varE "_body"]))
                  hcaReset
                dsimp only [scC, varE] at hselEq
                rw [hselEq] at hsel
                simp only [Option.some.injEq, Prod.mk.injEq] at hsel
                obtain ⟨rfl, rfl⟩ := hsel
                by_cases hclsEq : cellClass a = scC
                · -- Same-class in-place reuse
                  dsimp only [scC] at hbr hclsEq
                  simp only [reuseSlotClassArm, hclsEq, beq_self_eq_true, ↓reduceIte,
                    seqE, cellLiveOfE, litE, valPtrOfE, varE, MutExpr.map, MutPattern.map,
                    List.map_cons, List.map_nil] at hbr
                  obtain ⟨_, midW, hwrite, hret⟩ := evalExpr_seq_inv hbr
                  obtain ⟨pCell, vLive, _, _, ram1, hpCell, hvLive, hwOk, _, hmidW⟩ :=
                    evalExpr_write_inv hwrite
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
                  obtain ⟨v1, vB, _, hv1, hvB, rfl⟩ := evalExpr_construct2_inv hvLive
                  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hv1
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvB rfl
                  obtain ⟨_, _, _, hpCellEq, _, _, _, rfl⟩ := writeRam_ok hwOk
                  simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpCellEq
                  obtain ⟨rfl, rfl⟩ := hpCellEq
                  rw [hmidW] at hret
                  obtain ⟨vP, hvP, rfl⟩ := evalExpr_construct1_inv hret
                  obtain ⟨rfl, hfin⟩ := evalExpr_var_eq hvP rfl
                  cases hfin
                  have hram' : RamRel cx.F.ctors (st.reuseInPlace a { ctor, fields := pvs }) cellAddr cellClass
                      (ram.set (cellAddr a) (.construct (cellEnumNameOf scC) "Live"
                        [.field ((1 : Nat) : F),
                         .construct (objBodyEnumNameOf scC) (arityCtorName entry.arity)
                           (.field (idx : F) :: mvs)])) :=
                    ramRel_reuseInPlace hram haLt hclsEq (hfreshBody st ram)
                  have hcanon' : PhysState.canonicalCtors cx.F.ctors (st.reuseInPlace a { ctor, fields := pvs }) :=
                    canonicalCtors_reuseInPlace hcanonS (fun _ => hOfKey) hcans
                  have hphys : st.reuseSlot (some a) { ctor, fields := pvs } uniq =
                      some (a, st.reuseInPlace a { ctor, fields := pvs }) := by
                    simp [PhysState.reuseSlot, hstCell, hpcClass, hclsEq, hBodyClass, scC]
                  obtain ⟨v, H', φ', fl', hevReuse, hsim', hvrV, hsurv, _⟩ :=
                    simHeap_reuseSlot_backward hsim hslotRel hvs hnotFl hvsLen hvrs (hbal vs hvs)
                      huniqSlot hphys
                  refine ⟨rfl, vs, ws, v, H', a, st.reuseInPlace a { ctor, fields := pvs }, φ', fl',
                    cellAddr, cellClass, hvs, hws, hds, hfirRhs, hevReuse, hsim', .refl _ _, hram',
                    hcanon', hvrV, ?_, hsurv⟩
                  simpa [hclsEq] using EncVal.ptr (ctors := cx.F.ctors) (cellAddr := cellAddr)
                    (cellClass := cellClass) hLiveA
                · -- Cross-class reuse: `rt_free_push_<other>` then `rt_alloc_cell_<scC>`
                  have hclsNeB : (cellClass a == scC) = false := beq_false_of_ne hclsEq
                  dsimp only [scC] at hbr hclsNeB
                  simp only [reuseSlotClassArm, hclsNeB, Bool.false_eq_true, ↓reduceIte,
                    seqE, valPtrOfE, varE, MutExpr.map, MutPattern.map,
                    List.map_cons, List.map_nil] at hbr
                  obtain ⟨_, midP, hpushEv, hallocWrap⟩ := evalExpr_seq_inv hbr
                  rcases midP with ⟨heap1, ram1⟩
                  obtain ⟨vFl1, vP1, _, _, hvFl1, hvP1, hfnPush⟩ := evalExpr_call2_inv hpushEv
                  have hflLuP : (("_p", cellPtrOf (cellClass a) cellAddr a) ::
                      ("_body", .construct (objBodyEnumNameOf scC) (arityCtorName entry.arity)
                        (.field (idx : F) :: mvs)) :: locals).find? (·.1 == flParamName) =
                      some (flParamName, flPtr) := by
                    have hne : "_p" ≠ flParamName := underscore_ne_fl rfl
                    simp [beq_false_of_ne hne, hflLu]
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl1 hflLuP
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvP1 rfl
                  obtain ⟨rfl, _, _, _, _, hram₁⟩ :=
                    rt_free_push_of_spec rt (cellClass a) hfnPush hram
                  let st₁ := st.freePush a (toHeapClass (cellClass a))
                  have hcanon₁ : PhysState.canonicalCtors cx.F.ctors st₁ :=
                    canonicalCtors_freePush hcanonS
                  obtain ⟨vPtr, hvCall, rfl⟩ := evalExpr_construct1_inv hallocWrap
                  obtain ⟨vFl2, vB2, _, _, hvFl2, hvB2, hfnAlloc⟩ := evalExpr_call2_inv hvCall
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl2 hflLuP
                  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvB2 rfl
                  have hallocSpec := rt_alloc_cell_of_spec rt scC hfnAlloc hram₁ (hfreshBody st₁ ram1)
                  rcases hallocEq : st₁.allocCell { ctor, fields := pvs } with ⟨aNew, st'⟩
                  have hallocEq' : (st.freePush a (toHeapClass (cellClass a))).allocCell
                      { ctor, fields := pvs } = (aNew, st') := hallocEq
                  simp only [hallocEq'] at hallocSpec
                  obtain ⟨rfl, cellAddr', cellClass', hext, _, _, _, hencRes, _, _, hram'⟩ := hallocSpec
                  have hcanon' : PhysState.canonicalCtors cx.F.ctors st' :=
                    canonicalCtors_allocCell hcanon₁ (fun _ => hOfKey) hcans hallocEq
                  have hheapNe : toHeapClass (cellClass a) ≠ toHeapClass scC :=
                    fun h => hclsEq (toHeapClass_inj h)
                  have hphys : st.reuseSlot (some a) { ctor, fields := pvs } uniq = some (aNew, st') := by
                    simp [PhysState.reuseSlot, hstCell, hpcClass, hBodyClass,
                      beq_false_of_ne hheapNe, st₁, hallocEq]
                  obtain ⟨v, H', φ', fl', hevReuse, hsim', hvrV, hsurv, _⟩ :=
                    simHeap_reuseSlot_backward hsim hslotRel hvs hnotFl hvsLen hvrs (hbal vs hvs)
                      huniqSlot hphys
                  exact ⟨rfl, vs, ws, v, H', aNew, st', φ', fl', cellAddr', cellClass',
                    hvs, hws, hds, hfirRhs, hevReuse, hsim', hext, hram', hcanon', hvrV,
                    hencRes, hsurv⟩
              · have hselEq := selectArm_reuseSlotArms_some_ne (F := F) scC scReset cellAddr
                  cellClass a
                  (if uniq then trapValE "reuse: empty static unique slot"
                   else valPtrOfE scC (.call (rtAllocCellNameOf scC) [varE flParamName, varE "_body"]))
                  hcaReset
                dsimp only [scC, varE] at hselEq
                rw [hselEq] at hsel
                simp only [Option.some.injEq, Prod.mk.injEq] at hsel
                obtain ⟨rfl, rfl⟩ := hsel
                exact False.elim (trapValE_impossible hbr)
            | none =>
              have hselEq := selectArm_reuseSlotArms_none (F := F) scC scReset cellAddr cellClass
                (if uniq then trapValE "reuse: empty static unique slot"
                 else valPtrOfE scC (.call (rtAllocCellNameOf scC) [varE flParamName, varE "_body"]))
              dsimp only [scC, varE] at hselEq
              rw [hselEq] at hsel
              simp only [Option.some.injEq, Prod.mk.injEq] at hsel
              obtain ⟨rfl, rfl⟩ := hsel
              cases uniq with
              | true =>
                simp only [↓reduceIte] at hbr
                exact False.elim (trapValE_impossible hbr)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, valPtrOfE, MutExpr.map,
                  List.map_cons, List.map_nil] at hbr
                obtain ⟨vPtr, hvCall, rfl⟩ := evalExpr_construct1_inv hbr
                obtain ⟨vFl, vB, _, _, hvFl, hvB, hfnAlloc⟩ := evalExpr_call2_inv hvCall
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvFl hflLu
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvB rfl
                have hallocSpec := rt_alloc_cell_of_spec rt scC hfnAlloc hram (hfreshBody st ram)
                rcases hallocEq : st.allocCell { ctor, fields := pvs } with ⟨a, st'⟩
                simp only [hallocEq] at hallocSpec
                obtain ⟨rfl, cellAddr', cellClass', hext, _, _, _, hencRes, _, _, hram'⟩ := hallocSpec
                have hcanon' : PhysState.canonicalCtors cx.F.ctors st' :=
                  canonicalCtors_allocCell hcanonS (fun _ => hOfKey) hcans hallocEq
                have hphys : st.reuseSlot none { ctor, fields := pvs } false = some (a, st') := by
                  simp [PhysState.reuseSlot, hallocEq]
                obtain ⟨v, H', φ', fl', hevReuse, hsim', hvrV, hsurv, _⟩ :=
                  simHeap_reuseSlot_backward hsim hslotRel hvs hnotFl hvsLen hvrs (hbal vs hvs)
                    huniqSlot hphys
                exact ⟨rfl, vs, ws, v, H', a, st', φ', fl', cellAddr', cellClass',
                  hvs, hws, hds, hfirRhs, hevReuse, hsim', hext, hram', hcanon', hvrV,
                  hencRes, hsurv⟩
    · simp [hcond, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hreuseE

/-! ### 3.6 `caseE` Dispatch & `altsE` Lookup Helpers -/

private theorem evalExprWith_caseE_dispatch
    {prog : MutProgram F}
    {P : String → List (MutSourceValue F) → MutStore F → MutSourceValue F → MutStore F → Prop}
    {cx : Cx} (scCast : PrimSpec.SmallCast F)
    {H : IxCC.Own.Heap false} {st : PhysState} {φ : Nat → Option Nat} {fl : FreeLists}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {locals : MutEnvironment F Nat} {nx : String}
    {arityNames : List (Nat × List String)} {baseLocal : Nat}
    {altExprs : List (IxCC.Key.CtorKey × MutExpr Nat)} {dExpr : Option (MutExpr Nat)}
    {vx : RVal} {wx : IxCC.Fir.Val} {pv : PhysVal} {mv res : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F}
    (hsmall : cx.F.ctors.length < rcLimit)
    (hnd : (cx.F.ctors.map (·.key)).Nodup)
    (hnoArr : ∀ e ∈ cx.F.ctors, e.key ≠ .arr)
    (harityBase : ∀ a fNames, (a, fNames) ∈ arityNames →
      fNames.length = a ∧ fNames.Nodup ∧
      ∀ fnm ∈ fNames, ∃ n, baseLocal ≤ n ∧ fnm = localName n)
    (hok : HeapOk H)
    (hsim : SimHeap H st φ fl) (hram : RamRel cx.F.ctors st cellAddr cellClass ram)
    (hcanonS : PhysState.canonicalCtors cx.F.ctors st)
    (hloc : locals.find? (·.1 == nx) = some (nx, mv))
    (hvr : ValRel φ vx pv) (henc : EncVal cx.F.ctors cellAddr cellClass pv mv)
    (hden : IxCC.Own.Proof.Den H vx wx)
    (hev : EvalExprWith prog P locals ((caseE cx nx arityNames altExprs dExpr).map Nat.cast)
      (heap, ram) res (heap', ram')) :
    ∃ key fields fs chosenExpr extraLocals,
      vx.asCtor cx.F.known H = some (key, fields) ∧
      wx.asCtor cx.F.known = some (key, fs) ∧
      (match altExprs.find? (·.1 == key) with
       | some (_, be) => chosenExpr = be
       | none => ∃ de, dExpr = some de ∧ chosenExpr = de) ∧
      (∀ nm, (nm = flParamName ∨ (∃ n < baseLocal, nm = localName n) ∨ (∃ s, nm = slotName s)) →
        (extraLocals ++ locals).find? (·.1 == nm) = locals.find? (·.1 == nm)) ∧
      (∀ idx entry fNames,
        cx.F.known.natSucc ≠ some key →
        cx.F.known.natZero ≠ some key →
        cx.ctorEntry? key = some (idx, entry) →
        entry.arity > 0 →
        altExprs.find? (·.1 == key) ≠ none →
        arityNames.lookup entry.arity = some fNames →
        ∃ l rc b pvs,
          l < H.size ∧
          vx = .loc l ∧
          H.cell? l = some (.live rc .dyn b) ∧
          b.ctor.key = key ∧
          b.fields.length = fNames.length ∧
          List.Forall₂ (ValRel φ) b.fields pvs ∧
          (∀ pv' ∈ pvs, PhysVal.canonicalCtor cx.F.ctors pv') ∧
          ∀ (i : Nat) (hi : i < fNames.length),
            ∃ mv', (extraLocals ++ locals).find? (·.1 == fNames[i]'hi) = some (fNames[i]'hi, mv') ∧
              ∃ (hpv : i < pvs.length), EncVal cx.F.ctors cellAddr cellClass (pvs[i]'hpv) mv') ∧
      EvalExprWith prog P (extraLocals ++ locals) (chosenExpr.map Nat.cast)
        (heap, ram) res (heap', ram') := by
  let firsts := firstPerKey [] altExprs
  let fallback := dExpr.getD (trapValE "case: no matching alternative")
  have hpick : ∀ (key : IxCC.Key.CtorKey) (extraLocals : MutEnvironment F Nat)
      (hbr : EvalExprWith prog P (extraLocals ++ locals)
        ((((firsts.find? (·.1 == key)).map Prod.snd).getD fallback).map Nat.cast)
        (heap, ram) res (heap', ram')),
      ∃ chosenExpr,
        (match altExprs.find? (·.1 == key) with
         | some (_, be) => chosenExpr = be
         | none => ∃ de, dExpr = some de ∧ chosenExpr = de) ∧
        EvalExprWith prog P (extraLocals ++ locals) (chosenExpr.map Nat.cast)
          (heap, ram) res (heap', ram') := by
    intro key extraLocals hbr
    dsimp only [firsts, fallback] at hbr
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
  have hpickFallback : ∀ (key : IxCC.Key.CtorKey) (extraLocals : MutEnvironment F Nat),
      firsts.find? (·.1 == key) = none →
      EvalExprWith prog P (extraLocals ++ locals) (fallback.map Nat.cast)
        (heap, ram) res (heap', ram') →
      ∃ chosenExpr,
        (match altExprs.find? (·.1 == key) with
         | some (_, be) => chosenExpr = be
         | none => ∃ de, dExpr = some de ∧ chosenExpr = de) ∧
        EvalExprWith prog P (extraLocals ++ locals) (chosenExpr.map Nat.cast)
          (heap, ram) res (heap', ram') := by
    intro key extraLocals hnone hbr
    apply hpick key extraLocals
    simpa [hnone] using hbr
  have hextra_under : ∀ (extra : MutEnvironment F Nat),
      (∀ q ∈ extra, q.1.toList.head? = some '_') →
      ∀ nm, (nm = flParamName ∨ (∃ n < baseLocal, nm = localName n) ∨ (∃ s, nm = slotName s)) →
        (extra ++ locals).find? (·.1 == nm) = locals.find? (·.1 == nm) := by
    intro extra hu nm hnm
    apply find?_append_of_not_mem
    intro q hq
    have hqu := hu q hq
    rcases hnm with rfl | ⟨n, _, rfl⟩ | ⟨s, rfl⟩
    · exact underscore_ne_fl hqu
    · exact underscore_ne_localName hqu n
    · exact underscore_ne_slotName hqu s
  have hfindNone_of_anyFalse : ∀ (k : IxCC.Key.CtorKey),
      firsts.any (·.1 == k) = false → firsts.find? (·.1 == k) = none := by
    intro k hany
    rw [List.find?_eq_none]
    intro p hp hbeq
    have htrue : firsts.any (·.1 == k) = true := List.any_eq_true.mpr ⟨p, hp, hbeq⟩
    rw [hany] at htrue; cases htrue
  have hnoArrEntry : ∀ idx entry, cx.ctorEntry? .arr = some (idx, entry) → False := by
    intro idx entry hce
    obtain ⟨hget, hkey⟩ := ctorEntry?_sound hce
    exact hnoArr entry (List.mem_of_getElem? hget) hkey
  unfold caseE at hev
  dsimp only at hev
  simp only [MutExpr.map, varE] at hev
  cases hev with
  | matchValue hscrut hsel hbr =>
    obtain ⟨hscrutEq, rfl⟩ := evalExpr_var_eq hscrut.toEvalExpr hloc
    rw [hscrutEq] at hsel
    let pickNat : Option IxCC.Key.CtorKey → MutExpr Nat
      | some k => ((firsts.find? (·.1 == k)).map Prod.snd).getD fallback
      | none => trapValE "case: unpinned Nat literal"
    let hasArrAlt : Bool := firsts.any (·.1 == .arr)
    let arrArm : MutExpr Nat := ((firsts.find? (·.1 == .arr)).map Prod.snd).getD fallback
    let needNatArm : Bool :=
      match cx.F.known.natZero, cx.F.known.natSucc with
      | some kz, some ks => firsts.any (·.1 == kz) || firsts.any (·.1 == ks)
      | _, _ => true
    let natArms : List (MutPattern Nat × MutExpr Nat) :=
      if needNatArm then
        [(pValN (.bind "_lo") (.bind "_hi"),
          .matchValue (.tuple [varE "_lo", varE "_hi"]) [
            (.tuple [.literal 0, .literal 0], pickNat cx.F.known.natZero),
            (.wildcard, pickNat cx.F.known.natSucc)
          ])]
      else []
    let c0s := c0Arms cx firsts
    let c0ArmList : List (MutPattern Nat × MutExpr Nat) :=
      if c0s.isEmpty then []
      else [(pValC0 (.bind "_t"), .matchValue (varE "_t") (c0s ++ [(.wildcard, fallback)]))]
    let arr0ArmList : List (MutPattern Nat × MutExpr Nat) :=
      if hasArrAlt then [(pValArr0, arrArm)] else []
    let sArms := bodyArmsFor cx .small arityNames fallback firsts
    let psArmList : List (MutPattern Nat × MutExpr Nat) :=
      if sArms.isEmpty && !hasArrAlt then []
      else
        let arrTail : List (MutPattern Nat × MutExpr Nat) :=
          if hasArrAlt then [(pBodyArr .wildcard .wildcard, arrArm)] else []
        [(pValPS (.bind "_p"),
          .matchValue (.read (varE "_p")) [
            (pCellLiveOf .small .wildcard (.bind "_body"),
              .matchValue (varE "_body")
                (sArms ++ arrTail ++
                  [(pBodyShellOf .small, trapValE "case: reset shell"),
                   (.wildcard, fallback)])),
            (pCellFreeOf .small .wildcard, trapValE "case: freed cell")
          ])]
    let mArms := bodyArmsFor cx .medium arityNames fallback firsts
    let pmArmList : List (MutPattern Nat × MutExpr Nat) :=
      if mArms.isEmpty then []
      else
        [(pValPM (.bind "_p"),
          .matchValue (.read (varE "_p")) [
            (pCellLiveOf .medium .wildcard (.bind "_body"),
              .matchValue (varE "_body")
                (mArms ++
                  [(pBodyShellOf .medium, trapValE "case: reset shell"),
                   (.wildcard, fallback)])),
            (pCellFreeOf .medium .wildcard, trapValE "case: freed cell")
          ])]
    let lArms := bodyArmsFor cx .large arityNames fallback firsts
    let plArmList : List (MutPattern Nat × MutExpr Nat) :=
      if lArms.isEmpty then []
      else
        [(pValPL (.bind "_p"),
          .matchValue (.read (varE "_p")) [
            (pCellLiveOf .large .wildcard (.bind "_body"),
              .matchValue (varE "_body")
                (lArms ++
                  [(pBodyShellOf .large, trapValE "case: reset shell"),
                   (.wildcard, fallback)])),
            (pCellFreeOf .large .wildcard, trapValE "case: freed cell")
          ])]
    change selectArm mv
      (((pValE, trapValE "case: erased value") ::
        natArms ++ c0ArmList ++ arr0ArmList ++ psArmList ++ pmArmList ++ plArmList ++
        [(MutPattern.wildcard, fallback)]).map
          fun (arm : MutPattern Nat × MutExpr Nat) =>
            (arm.1.map (Nat.cast : Nat → F), arm.2.map (Nat.cast : Nat → F))) =
      some (_, _) at hsel
    have hnatSkip : ∀ (v : MutSourceValue F),
        (∀ p1 p2, MutPattern.bindings ((pValN p1 p2).map (Nat.cast : Nat → F)) v = none) →
        ∀ arm ∈ natArms, MutPattern.bindings (arm.1.map (Nat.cast : Nat → F)) v = none := by
      intro v hN arm harm
      dsimp only [natArms] at harm; split at harm
      · simp only [List.mem_singleton] at harm; subst harm; exact hN _ _
      · simp at harm
    have hc0Skip : ∀ (v : MutSourceValue F),
        (∀ p, MutPattern.bindings ((pValC0 p).map (Nat.cast : Nat → F)) v = none) →
        ∀ arm ∈ c0ArmList, MutPattern.bindings (arm.1.map (Nat.cast : Nat → F)) v = none := by
      intro v hC arm harm
      dsimp only [c0ArmList] at harm; split at harm
      · simp at harm
      · simp only [List.mem_singleton] at harm; subst harm; exact hC _
    have harr0Skip : ∀ (v : MutSourceValue F),
        MutPattern.bindings (pValArr0.map (Nat.cast : Nat → F)) v = none →
        ∀ arm ∈ arr0ArmList, MutPattern.bindings (arm.1.map (Nat.cast : Nat → F)) v = none := by
      intro v hA arm harm
      dsimp only [arr0ArmList] at harm; split at harm
      · simp only [List.mem_singleton] at harm; subst harm; exact hA
      · simp at harm
    have hpsSkip : ∀ (v : MutSourceValue F),
        (∀ p, MutPattern.bindings ((pValPS p).map (Nat.cast : Nat → F)) v = none) →
        ∀ arm ∈ psArmList, MutPattern.bindings (arm.1.map (Nat.cast : Nat → F)) v = none := by
      intro v hP arm harm
      dsimp only [psArmList] at harm; split at harm
      · simp at harm
      · simp only [List.mem_singleton] at harm; subst harm; exact hP _
    have hpmSkip : ∀ (v : MutSourceValue F),
        (∀ p, MutPattern.bindings ((pValPM p).map (Nat.cast : Nat → F)) v = none) →
        ∀ arm ∈ pmArmList, MutPattern.bindings (arm.1.map (Nat.cast : Nat → F)) v = none := by
      intro v hP arm harm
      dsimp only [pmArmList] at harm; split at harm
      · simp at harm
      · simp only [List.mem_singleton] at harm; subst harm; exact hP _
    have hplSkip : ∀ (v : MutSourceValue F),
        (∀ p, MutPattern.bindings ((pValPL p).map (Nat.cast : Nat → F)) v = none) →
        ∀ arm ∈ plArmList, MutPattern.bindings (arm.1.map (Nat.cast : Nat → F)) v = none := by
      intro v hP arm harm
      dsimp only [plArmList] at harm; split at harm
      · simp at harm
      · simp only [List.mem_singleton] at harm; subst harm; exact hP _
    have hEneN : "E" ≠ "N" := by decide
    have hEneC0 : "E" ≠ "C0" := by decide
    have hEneArr0 : "E" ≠ "Arr0" := by decide
    cases henc with
    | erased =>
      simp only [List.cons_append, List.map_cons, List.map_nil, selectArm, pValE, MutPattern.map,
        MutPattern.bindings, MutPattern.bindingsList, and_self, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      exact False.elim (trapValE_impossible hbr.toEvalExpr)
    | @nat n lo hi hU64 =>
      have hvxEq : vx = .lit (.nat n) := by
        cases vx <;> simp [ValRel] at hvr; exact congrArg RVal.lit hvr.symm
      subst hvxEq
      have hwxEq : wx = .lit (.nat n) := by
        simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
          Option.some.injEq] at hden
        exact hden.symm
      subst hwxEq
      simp only [List.cons_append, List.map_cons, selectArm, pValE, MutPattern.map,
        MutPattern.bindings, hEneN, and_false, ↓reduceIte, List.append_assoc] at hsel
      cases hneed : needNatArm with
      | true =>
        simp only [natArms, hneed, ↓reduceIte, List.cons_append, List.nil_append, List.map_cons,
          List.map_nil, selectArm, pValN, MutPattern.map, MutPattern.bindings,
          MutPattern.bindingsList, bind, Option.bind, pure, and_self,
          Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        simp only [MutExpr.map, MutPattern.map, varE, List.map_cons, List.map_nil] at hbr
        cases hbr with
        | matchValue hscrutN hselN hbrN =>
          obtain ⟨vLo, vHi, _, hvLo, hvHi, rfl⟩ := evalExpr_tuple2_inv hscrutN.toEvalExpr
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLo rfl
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvHi rfl
          by_cases h0 : ((0 : Nat) : F) = lo ∧ ((0 : Nat) : F) = hi
          · have hnZ : n = 0 :=
              (hU64.lo_hi_eq_iff scCast PrimSpec.U64Val.zero).mp ⟨h0.1.symm, h0.2.symm⟩
            subst hnZ
            simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind,
              pure, List.append_nil] at hselN
            rw [← h0.1, ← h0.2] at hselN
            simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hselN
            obtain ⟨rfl, rfl⟩ := hselN
            cases hkz : cx.F.known.natZero with
            | none =>
              simp only [pickNat, hkz] at hbrN
              exact False.elim (trapValE_impossible hbrN.toEvalExpr)
            | some kZero =>
              simp only [pickNat, hkz] at hbrN
              obtain ⟨chosen, hch, hevCh⟩ := hpick kZero
                [("_lo", .field lo), ("_hi", .field hi)]
                (by simpa [List.cons_append] using hbrN)
              exact ⟨kZero, [], [], chosen, [("_lo", .field lo), ("_hi", .field hi)],
                by simp [IxCC.Own.RVal.asCtor, hkz], by simp [IxCC.Fir.Val.asCtor, hkz],
                hch, hextra_under _ (by intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp),
                fun _ _ _ _ hnz => absurd rfl hnz, hevCh⟩
          · have hnot0 : n ≠ 0 := by
              intro hnZ; subst hnZ
              have heq := (hU64.lo_hi_eq_iff scCast PrimSpec.U64Val.zero).mpr rfl
              exact h0 ⟨heq.1.symm, heq.2.symm⟩
            obtain ⟨rfl, rfl⟩ := selectArm_tuple_zero_ne h0 hselN
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            cases hks : cx.F.known.natSucc with
            | none =>
              simp only [pickNat, hks] at hbrN
              exact False.elim (trapValE_impossible hbrN.toEvalExpr)
            | some kSucc =>
              simp only [pickNat, hks] at hbrN
              obtain ⟨chosen, hch, hevCh⟩ := hpick kSucc
                [("_lo", .field lo), ("_hi", .field hi)]
                (by simpa [List.cons_append] using hbrN)
              exact ⟨kSucc, [.lit (.nat m)], [.lit (.nat m)], chosen,
                [("_lo", .field lo), ("_hi", .field hi)],
                by simp [IxCC.Own.RVal.asCtor, hks], by simp [IxCC.Fir.Val.asCtor, hks],
                hch, hextra_under _ (by intro q hq; simp at hq; rcases hq with rfl | rfl <;> simp),
                fun _ _ _ hns => absurd rfl hns, hevCh⟩
      | false =>
        have hnatInfo : ∃ kz ks, cx.F.known.natZero = some kz ∧ cx.F.known.natSucc = some ks ∧
            firsts.any (·.1 == kz) = false ∧ firsts.any (·.1 == ks) = false := by
          dsimp only [needNatArm] at hneed
          cases hkz : cx.F.known.natZero with
          | none => simp [hkz] at hneed
          | some kz =>
            cases hks : cx.F.known.natSucc with
            | none => simp [hkz, hks] at hneed
            | some ks =>
              simp only [hkz, hks, Bool.or_eq_false_iff] at hneed
              exact ⟨kz, ks, rfl, rfl, hneed.1, hneed.2⟩
        obtain ⟨kz, ks, hkz, hks, hanz, hans⟩ := hnatInfo
        simp only [natArms, hneed, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hsel
        rw [selectArm_skip_list _ _ _ (hc0Skip _ (fun _ => by simp [pValC0, MutPattern.map, MutPattern.bindings]))] at hsel
        rw [selectArm_skip_list _ _ _ (harr0Skip _ (by simp [pValArr0, MutPattern.map, MutPattern.bindings]))] at hsel
        rw [selectArm_skip_list _ _ _ (hpsSkip _ (fun _ => by simp [pValPS, pValPtrOf, valPtrCtorOf, MutPattern.map, MutPattern.bindings]))] at hsel
        rw [selectArm_skip_list _ _ _ (hpmSkip _ (fun _ => by simp [pValPM, pValPtrOf, valPtrCtorOf, MutPattern.map, MutPattern.bindings]))] at hsel
        rw [selectArm_skip_list _ _ _ (hplSkip _ (fun _ => by simp [pValPL, pValPtrOf, valPtrCtorOf, MutPattern.map, MutPattern.bindings]))] at hsel
        simp only [List.map_cons, List.map_nil, selectArm, MutPattern.map, MutPattern.bindings,
          Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        cases n with
        | zero =>
          obtain ⟨chosen, hch, hevCh⟩ := hpickFallback kz [] (hfindNone_of_anyFalse kz hanz) hbr
          exact ⟨kz, [], [], chosen, [], by simp [IxCC.Own.RVal.asCtor, hkz],
            by simp [IxCC.Fir.Val.asCtor, hkz], hch, fun _ _ => rfl,
            fun _ _ _ _ hnz => absurd hkz hnz, hevCh⟩
        | succ m =>
          obtain ⟨chosen, hch, hevCh⟩ := hpickFallback ks [] (hfindNone_of_anyFalse ks hans) hbr
          exact ⟨ks, [.lit (.nat m)], [.lit (.nat m)], chosen, [],
            by simp [IxCC.Own.RVal.asCtor, hks], by simp [IxCC.Fir.Val.asCtor, hks],
            hch, fun _ _ => rfl, fun _ _ _ hns => absurd hks hns, hevCh⟩
    | @ctor0 c idx entry _ hce har _ =>
      have hvxEq : vx = .ctor0 c := by
        cases vx <;> simp [ValRel] at hvr; exact congrArg RVal.ctor0 hvr.symm
      subst hvxEq
      have hwxEq : wx = .ctor c [] := by
        simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
          Option.some.injEq] at hden
        exact hden.symm
      subst hwxEq
      simp only [List.cons_append, List.map_cons, selectArm, pValE, MutPattern.map,
        MutPattern.bindings, hEneC0, and_false, ↓reduceIte, List.append_assoc] at hsel
      rw [selectArm_skip_list _ _ _ (hnatSkip _ (fun _ _ => by simp [pValN, MutPattern.map, MutPattern.bindings]))] at hsel
      cases hc0E : c0s.isEmpty with
      | false =>
        simp only [c0ArmList, hc0E, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append, selectArm, pValC0, MutPattern.map, MutPattern.bindings,
          MutPattern.bindingsList, bind, Option.bind, pure] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        simp only [MutExpr.map, varE] at hbr
        cases hbr with
        | matchValue hscrutT hselT hbrT =>
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutT.toEvalExpr rfl
          have hselEq := selectArm_c0Arms scCast hsmall (cx := cx) hce har firsts fallback
          rw [hselEq] at hselT
          simp only [Option.some.injEq, Prod.mk.injEq] at hselT
          obtain ⟨rfl, rfl⟩ := hselT
          obtain ⟨chosen, hch, hevCh⟩ := hpick c.key [("_t", .field (idx : F))] hbrT
          exact ⟨c.key, [], [], chosen, [("_t", .field (idx : F))],
            by simp [IxCC.Own.RVal.asCtor], by simp [IxCC.Fir.Val.asCtor],
            hch, hextra_under _ (by intro q hq; simp at hq; rw [hq]; simp),
            fun _ entry' _ _ _ hce' hpos => by
              have hEq := (ctorEntry?_eq_of_key hce hce').2
              rw [← hEq, har] at hpos; omega,
            hevCh⟩
      | true =>
        simp only [c0ArmList, hc0E, ↓reduceIte, List.nil_append] at hsel
        rw [selectArm_skip_list _ _ _ (harr0Skip _ (by simp [pValArr0, MutPattern.map, MutPattern.bindings]))] at hsel
        rw [selectArm_skip_list _ _ _ (hpsSkip _ (fun _ => by simp [pValPS, pValPtrOf, valPtrCtorOf, MutPattern.map, MutPattern.bindings]))] at hsel
        rw [selectArm_skip_list _ _ _ (hpmSkip _ (fun _ => by simp [pValPM, pValPtrOf, valPtrCtorOf, MutPattern.map, MutPattern.bindings]))] at hsel
        rw [selectArm_skip_list _ _ _ (hplSkip _ (fun _ => by simp [pValPL, pValPtrOf, valPtrCtorOf, MutPattern.map, MutPattern.bindings]))] at hsel
        simp only [List.map_cons, List.map_nil, selectArm, MutPattern.map, MutPattern.bindings,
          Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        have hnone : firsts.find? (·.1 == c.key) = none :=
          c0Arms_empty_find?_none (cx := cx) hce har hc0E
        obtain ⟨chosen, hch, hevCh⟩ := hpickFallback c.key [] hnone hbr
        exact ⟨c.key, [], [], chosen, [], by simp [IxCC.Own.RVal.asCtor],
          by simp [IxCC.Fir.Val.asCtor], hch, fun _ _ => rfl,
          fun _ entry' _ _ _ hce' hpos => by
            have hEq := (ctorEntry?_eq_of_key hce hce').2
            rw [← hEq, har] at hpos; omega,
          hevCh⟩
    | arr0 =>
      have hvxEq : vx = .ctor0 (IxCC.Fir.arrInfo 0) := by
        cases vx <;> simp [ValRel] at hvr; exact congrArg RVal.ctor0 hvr.symm
      subst hvxEq
      have hwxEq : wx = .ctor (IxCC.Fir.arrInfo 0) [] := by
        simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
          Option.some.injEq] at hden
        exact hden.symm
      subst hwxEq
      simp only [List.cons_append, List.map_cons, selectArm, pValE, MutPattern.map,
        MutPattern.bindings, hEneArr0, and_false, ↓reduceIte, List.append_assoc] at hsel
      rw [selectArm_skip_list _ _ _ (hnatSkip _ (fun _ _ => by simp [pValN, MutPattern.map, MutPattern.bindings]))] at hsel
      rw [selectArm_skip_list _ _ _ (hc0Skip _ (fun _ => by simp [pValC0, MutPattern.map, MutPattern.bindings]))] at hsel
      cases harrA : hasArrAlt with
      | true =>
        simp only [arr0ArmList, harrA, ↓reduceIte, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append, selectArm, pValArr0, MutPattern.map,
          MutPattern.bindings, MutPattern.bindingsList] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        obtain ⟨chosen, hch, hevCh⟩ := hpick .arr [] hbr
        exact ⟨.arr, [], [], chosen, [],
          by simp [IxCC.Own.RVal.asCtor, IxCC.Fir.arrInfo],
          by simp [IxCC.Fir.Val.asCtor, IxCC.Fir.arrInfo],
          hch, fun _ _ => rfl, fun idx entry _ _ _ hce => False.elim (hnoArrEntry idx entry hce),
          hevCh⟩
      | false =>
        simp only [arr0ArmList, harrA, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hsel
        rw [selectArm_skip_list _ _ _ (hpsSkip _ (fun _ => by simp [pValPS, pValPtrOf, valPtrCtorOf, MutPattern.map, MutPattern.bindings]))] at hsel
        rw [selectArm_skip_list _ _ _ (hpmSkip _ (fun _ => by simp [pValPM, pValPtrOf, valPtrCtorOf, MutPattern.map, MutPattern.bindings]))] at hsel
        rw [selectArm_skip_list _ _ _ (hplSkip _ (fun _ => by simp [pValPL, pValPtrOf, valPtrCtorOf, MutPattern.map, MutPattern.bindings]))] at hsel
        simp only [List.map_cons, List.map_nil, selectArm, MutPattern.map, MutPattern.bindings,
          Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        obtain ⟨chosen, hch, hevCh⟩ := hpickFallback .arr [] (hfindNone_of_anyFalse .arr harrA) hbr
        exact ⟨.arr, [], [], chosen, [],
          by simp [IxCC.Own.RVal.asCtor, IxCC.Fir.arrInfo],
          by simp [IxCC.Fir.Val.asCtor, IxCC.Fir.arrInfo],
          hch, fun _ _ => rfl, fun idx entry _ _ _ hce => False.elim (hnoArrEntry idx entry hce),
          hevCh⟩
    | @ptr a hLiveA =>
      have hlocL : ∃ l, vx = .loc l ∧ φ l = some a := by
        cases vx with
        | loc l => exact ⟨l, rfl, hvr⟩
        | lit _ | ctor0 _ | erased => simp [ValRel] at hvr
      obtain ⟨l, rfl, hφl⟩ := hlocL
      obtain ⟨rc₀, b, hcl⟩ := hsim.only_live_mapped l a hφl
      obtain ⟨pb₀, _, hcell₀, hbodyRel⟩ := hsim.live_at hcl hφl
      obtain ⟨ws, _, hlocAsCtor, hwyAsCtor, _⟩ :=
        evalRhs_den_loc_asCtor (K := cx.F.known) hcl hden
      have hbKey : pb₀.ctor.key = b.ctor.key := congrArg IxCC.Fir.CtorInfo.key hbodyRel.1
      have hArityPosB : 0 < b.ctor.arity := (hok l rc₀ .dyn b hcl).2.2.2.1
      -- Helper: if `bodyArmsFor cx (cellClass a) arityNames fallback firsts = []` and `b.ctor.key ≠ .arr`,
      -- then `firsts.find? (·.1 == b.ctor.key) = none`
      have hnonArrEmptyNone : ∀ (scA : SizeClass), cellClass a = scA →
          bodyArmsFor cx scA arityNames fallback firsts = [] → b.ctor.key ≠ .arr →
          firsts.find? (·.1 == b.ctor.key) = none := by
        intro scA hca hempty hneArr
        have hpbNeArr : pb₀.ctor.key ≠ .arr := hbKey.symm ▸ hneArr
        have hofKey := (hcanonS a rc₀ pb₀ hcell₀).1 hpbNeArr
        unfold IxCC.Fir.CtorInfo.ofKey at hofKey
        cases hf : cx.F.ctors.find? (·.key == pb₀.ctor.key) with
        | none => simp [hf] at hofKey
        | some entry =>
          simp only [hf, Option.map_some, Option.some.injEq] at hofKey
          obtain ⟨idx, hce⟩ := ctorEntry?_of_find? hnd hf
          have hpbAr : pb₀.ctor.arity = entry.arity := by
            rw [← hofKey]; simp [IxCC.Fir.CtorInfo.arity]
          have harEq : entry.arity = b.ctor.arity := by
            rw [← hpbAr, hbodyRel.1]
          have hposE : entry.arity > 0 := harEq ▸ hArityPosB
          obtain ⟨_, _, _, hszC, _⟩ := ramRel_get_cell_of_st hram hcell₀
          have hclsE : sizeClassOfArity entry.arity = scA := by
            have h1 : HeapModel.sizeClassOfCtor pb₀.ctor = toHeapClass scA := by
              rw [← hca]; exact hszC
            have h2 := toHeapClass_sizeClassOfArity hpbNeArr
            rw [h1] at h2
            have h3 := toHeapClass_inj h2.symm
            rw [← hpbAr]; exact h3.symm
          rw [hbKey] at hce
          exact bodyArmsFor_empty_find?_none (cx := cx) hce hposE hclsE (List.isEmpty_iff.mpr hempty)
      simp only [List.cons_append, List.map_cons, selectArm, pValE, MutPattern.map,
        MutPattern.bindings, (valPtrCtorOf_ne_E (cellClass a)).symm, and_false, ↓reduceIte,
        List.append_assoc] at hsel
      rw [selectArm_skip_list _ _ _ (hnatSkip _ (fun _ _ => by
        simp [pValN, MutPattern.map, MutPattern.bindings, (valPtrCtorOf_ne_N (cellClass a)).symm]))] at hsel
      rw [selectArm_skip_list _ _ _ (hc0Skip _ (fun _ => by
        simp [pValC0, MutPattern.map, MutPattern.bindings, (valPtrCtorOf_ne_C0 (cellClass a)).symm]))] at hsel
      rw [selectArm_skip_list _ _ _ (harr0Skip _ (by
        simp [pValArr0, MutPattern.map, MutPattern.bindings, (valPtrCtorOf_ne_Arr0 (cellClass a)).symm]))] at hsel
      -- Shared proof when a size-class pointer arm `pValPtrOf scA` matches
      have honPtrArm : ∀ (scA : SizeClass) (arrTail : List (MutPattern Nat × MutExpr Nat)),
          cellClass a = scA →
          (arrTail = [] ∨ (scA = .small ∧ hasArrAlt = true ∧ arrTail = [(pBodyArr .wildcard .wildcard, arrArm)])) →
          (scA = .small → arrTail = [] → hasArrAlt = false) →
          EvalExprWith prog P (("_p", cellPtrOf scA cellAddr a) :: locals)
            ((MutExpr.matchValue (.read (varE "_p")) [
              (pCellLiveOf scA .wildcard (.bind "_body"),
                .matchValue (varE "_body")
                  (bodyArmsFor cx scA arityNames fallback firsts ++ arrTail ++
                    [(pBodyShellOf scA, trapValE "case: reset shell"),
                     (.wildcard, fallback)])),
              (pCellFreeOf scA .wildcard, trapValE "case: freed cell")
            ]).map Nat.cast) (heap, ram) res (heap', ram') →
          ∃ key fields fs chosenExpr extraLocals,
            (RVal.loc l).asCtor cx.F.known H = some (key, fields) ∧
            wx.asCtor cx.F.known = some (key, fs) ∧
            (match altExprs.find? (·.1 == key) with
             | some (_, be) => chosenExpr = be
             | none => ∃ de, dExpr = some de ∧ chosenExpr = de) ∧
            (∀ nm, (nm = flParamName ∨ (∃ n < baseLocal, nm = localName n) ∨ (∃ s, nm = slotName s)) →
              (extraLocals ++ locals).find? (·.1 == nm) = locals.find? (·.1 == nm)) ∧
            (∀ idx entry fNames,
              cx.F.known.natSucc ≠ some key →
              cx.F.known.natZero ≠ some key →
              cx.ctorEntry? key = some (idx, entry) →
              entry.arity > 0 →
              altExprs.find? (·.1 == key) ≠ none →
              arityNames.lookup entry.arity = some fNames →
              ∃ l' rc' b' pvs,
                l' < H.size ∧
                RVal.loc l = .loc l' ∧
                H.cell? l' = some (.live rc' .dyn b') ∧
                b'.ctor.key = key ∧
                b'.fields.length = fNames.length ∧
                List.Forall₂ (ValRel φ) b'.fields pvs ∧
                (∀ pv' ∈ pvs, PhysVal.canonicalCtor cx.F.ctors pv') ∧
                ∀ (i : Nat) (hi : i < fNames.length),
                  ∃ mv', (extraLocals ++ locals).find? (·.1 == fNames[i]'hi) = some (fNames[i]'hi, mv') ∧
                    ∃ (hpv : i < pvs.length), EncVal cx.F.ctors cellAddr cellClass (pvs[i]'hpv) mv') ∧
            EvalExprWith prog P (extraLocals ++ locals) (chosenExpr.map Nat.cast)
              (heap, ram) res (heap', ram') := by
        intro scA arrTail hca harrTailSpec hsmallNoArr hbrP0
        simp only [MutExpr.map, MutPattern.map, varE, pCellLiveOf, pCellFreeOf,
          List.map_cons, List.map_nil] at hbrP0
        cases hbrP0 with
        | matchValue hreadP hselP hbrP =>
          obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP.toEvalExpr
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
          obtain ⟨_, _, hpEq, hgetCell, htyCell⟩ := readRam_ok hreadOk
          simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq
          obtain ⟨rfl, rfl⟩ := hpEq
          obtain ⟨pc, hstCell, _, _, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell htyCell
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
            rw [hcell₀, Option.some.injEq, PhysCell.live.injEq] at hstCell
            obtain ⟨_, rfl⟩ := hstCell
            cases hbrP with
            | matchValue hscrutB hselB hbrB =>
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB.toEvalExpr rfl
              cases hBody with
              | shell _ _ _ =>
                have hselEq := selectArm_bodyArmsFor_shell (F := F) (cx := cx) scA arityNames
                  firsts arrTail fallback
                  (by rcases harrTailSpec with rfl | ⟨_, _, rfl⟩
                      · intro arm h; cases h
                      · intro arm h
                        simp only [List.mem_singleton] at h; subst h
                        simp [pBodyArr, MutPattern.map, MutPattern.bindings])
                rw [hselEq] at hselB
                simp only [Option.some.injEq, Prod.mk.injEq] at hselB
                obtain ⟨rfl, rfl⟩ := hselB
                exact False.elim (trapValE_impossible hbrB.toEvalExpr)
              | @ctor _ idx entry fieldVals _ _ hce hArityPos _ hClass hFieldsLen hFieldsEnc =>
                have hfvLen : fieldVals.length = entry.arity :=
                  hFieldsEnc.length_eq.symm.trans hFieldsLen
                let mvB : MutSourceValue F :=
                  .construct (objBodyEnumNameOf scA) (arityCtorName entry.arity)
                    (.field (idx : F) :: fieldVals)
                by_cases hmemAr : entry.arity ∈ ((bodyEntriesFor cx scA firsts).map Prod.fst).eraseDups
                · have hselEq := selectArm_bodyArmsFor_ctor_mem (F := F) (cx := cx) scA arityNames
                    fallback (idx := idx) hfvLen firsts arrTail hmemAr
                  dsimp only at hselEq
                  rw [hselEq] at hselB
                  simp only [Option.some.injEq, Prod.mk.injEq] at hselB
                  obtain ⟨rfl, rfl⟩ := hselB
                  simp only [MutExpr.map, varE] at hbrB
                  cases hbrB with
                  | matchValue hscrutC hselC hbrC =>
                    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutC.toEvalExpr rfl
                    have hselCEq := selectArm_cidxGroup scCast hsmall (cx := cx) scA
                      hce hArityPos hClass firsts fallback
                    rw [hselCEq] at hselC
                    simp only [Option.some.injEq, Prod.mk.injEq] at hselC
                    obtain ⟨rfl, rfl⟩ := hselC
                    rw [hbKey] at hbrC
                    let fBinds : MutEnvironment F Nat :=
                      match arityNames.lookup entry.arity with
                      | some fNames => if fNames.length == entry.arity then fNames.zip fieldVals else []
                      | none => []
                    let extra : MutEnvironment F Nat :=
                      ("_cidx", .field (idx : F)) :: fBinds ++ [("_body", mvB), ("_p", cellPtrOf scA cellAddr a)]
                    have hbrC' : EvalExprWith prog P (extra ++ locals)
                        ((((firsts.find? (·.1 == b.ctor.key)).map Prod.snd).getD fallback).map Nat.cast)
                        (heap, ram) res (heap', ram') := by
                      simpa only [extra, fBinds, mvB, List.nil_append, List.cons_append, List.append_assoc] using hbrC
                    obtain ⟨chosen, hch, hevCh⟩ := hpick b.ctor.key extra hbrC'
                    have hagreeE : ∀ nm,
                        (nm = flParamName ∨ (∃ n < baseLocal, nm = localName n) ∨ (∃ s, nm = slotName s)) →
                        (extra ++ locals).find? (·.1 == nm) = locals.find? (·.1 == nm) := by
                      intro nm hnm
                      apply find?_append_of_not_mem
                      intro q hq
                      simp only [extra, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hq
                      rcases hq with (rfl | hfb) | rfl | rfl
                      · rcases hnm with rfl | ⟨n, _, rfl⟩ | ⟨s, rfl⟩
                        · exact underscore_ne_fl (by simp)
                        · exact underscore_ne_localName (by simp) n
                        · exact underscore_ne_slotName (by simp) s
                      · dsimp only [fBinds] at hfb
                        cases hlu : arityNames.lookup entry.arity with
                        | none => simp [hlu] at hfb
                        | some fNames =>
                          simp only [hlu] at hfb
                          split at hfb
                          · have hqMem : q.1 ∈ fNames := (List.of_mem_zip hfb).1
                            obtain ⟨_, _, hfn⟩ := harityBase entry.arity fNames (lookup_mem hlu)
                            obtain ⟨m, hmGe, hqEq⟩ := hfn q.1 hqMem
                            rcases hnm with rfl | ⟨n, hnLt, rfl⟩ | ⟨s, rfl⟩
                            · rw [hqEq]
                              intro he
                              have hch := congrArg (fun s => s.toList.head?) he
                              simp [localName, flParamName] at hch
                            · rw [hqEq]; exact (localName_ne_of_lt (Nat.lt_of_lt_of_le hnLt hmGe)).symm
                            · rw [hqEq]
                              intro he
                              have hch := congrArg (fun s => s.toList.head?) he
                              simp [localName, slotName] at hch
                          · simp at hfb
                      · rcases hnm with rfl | ⟨n, _, rfl⟩ | ⟨s, rfl⟩
                        · exact underscore_ne_fl (by simp)
                        · exact underscore_ne_localName (by simp) n
                        · exact underscore_ne_slotName (by simp) s
                      · rcases hnm with rfl | ⟨n, _, rfl⟩ | ⟨s, rfl⟩
                        · exact underscore_ne_fl (by simp)
                        · exact underscore_ne_localName (by simp) n
                        · exact underscore_ne_slotName (by simp) s
                    refine ⟨b.ctor.key, b.fields, ws, chosen, extra,
                      hlocAsCtor, hwyAsCtor, hch, hagreeE, ?_, hevCh⟩
                    intro idx' entry' fNames _ _ hce' _ _ hluAr
                    rw [← hbKey] at hce'
                    obtain ⟨_, hEntryEq⟩ := ctorEntry?_eq_of_key hce hce'
                    subst hEntryEq
                    obtain ⟨hfLen, hfNodup, hfBnd⟩ := harityBase entry.arity fNames (lookup_mem hluAr)
                    have hfbEq : fBinds = fNames.zip fieldVals := by
                      simp [fBinds, hluAr, hfLen]
                    refine ⟨l, rc₀, b, pb₀.fields, hsim.lt_size hφl, rfl, hcl, rfl,
                      by rw [hbodyRel.2.length_eq, hFieldsLen, hfLen],
                      hbodyRel.2, (hcanonS a rc₀ pb₀ hcell₀).2, ?_⟩
                    intro i hi
                    have hiF : i < fieldVals.length := by omega
                    have hiP : i < pb₀.fields.length := by omega
                    obtain ⟨m, _, hfnEq⟩ := hfBnd (fNames[i]'hi) (List.getElem_mem hi)
                    have hneCidx : "_cidx" ≠ fNames[i]'hi := by
                      rw [hfnEq]; exact underscore_ne_localName rfl m
                    have hluI : (extra ++ locals).find? (·.1 == fNames[i]'hi) =
                        some (fNames[i]'hi, fieldVals[i]'hiF) := by
                      simp only [extra, hfbEq, List.cons_append, List.append_assoc, List.find?_cons,
                        beq_false_of_ne hneCidx]
                      exact lookup_zip_append_getElem hfNodup (hfvLen.trans hfLen.symm) i hi
                    exact ⟨fieldVals[i]'hiF, hluI, hiP, Forall₂_getElem? hFieldsEnc hiP⟩
                · have hselEq := selectArm_bodyArmsFor_ctor_not_mem (F := F) (cx := cx) scA
                    arityNames fallback (idx := idx) (fieldVals := fieldVals) firsts arrTail
                    (by rcases harrTailSpec with rfl | ⟨_, _, rfl⟩
                        · intro arm h; cases h
                        · intro arm h
                          simp only [List.mem_singleton] at h; subst h
                          simp [pBodyArr, MutPattern.map, MutPattern.bindings,
                            (arityCtorName_ne_arr entry.arity).symm])
                    hmemAr
                  rw [hselEq] at hselB
                  simp only [Option.some.injEq, Prod.mk.injEq] at hselB
                  obtain ⟨rfl, rfl⟩ := hselB
                  have hfirstNone : firsts.find? (·.1 == b.ctor.key) = none := by
                    cases hf : firsts.find? (·.1 == b.ctor.key) with
                    | none => rfl
                    | some p =>
                      exfalso; apply hmemAr
                      rw [← hbKey] at hf
                      have hmemE := bodyEntriesFor_mem_of_find? hce hArityPos hClass hf
                      exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_, hmemE, rfl⟩)
                  have haltNone : altExprs.find? (·.1 == b.ctor.key) = none := by
                    simpa [firsts, firstPerKey_find?] using hfirstNone
                  obtain ⟨chosen, hch, hevCh⟩ := hpickFallback b.ctor.key
                    [("_body", mvB), ("_p", cellPtrOf scA cellAddr a)] hfirstNone
                    (by simpa [List.cons_append] using hbrB)
                  exact ⟨b.ctor.key, b.fields, ws, chosen,
                    [("_body", mvB), ("_p", cellPtrOf scA cellAddr a)],
                    hlocAsCtor, hwyAsCtor, hch,
                    hextra_under _ (by
                      intro q hq
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                      rcases hq with rfl | rfl <;> simp),
                    fun _ _ _ _ _ _ _ hne => absurd haltNone hne,
                    hevCh⟩
              | @arr _ len base cap hCtor _ _ _ _ _ _ _ _ =>
                have hbKeyArr : b.ctor.key = .arr := by rw [← hbKey, hCtor]; rfl
                rcases harrTailSpec with rfl | ⟨_, _, rfl⟩
                · have hnoArrAlt := hsmallNoArr rfl rfl
                  have hselEq := selectArm_bodyArmsFor_arr (cx := cx) arityNames
                    (lenV := .field (len : F)) (sliceV := .mutSlice valTy base cap)
                    firsts false arrArm fallback
                  simp only [Bool.false_eq_true, ↓reduceIte] at hselEq
                  rw [hselEq] at hselB
                  simp only [Option.some.injEq, Prod.mk.injEq] at hselB
                  obtain ⟨rfl, rfl⟩ := hselB
                  obtain ⟨chosen, hch, hevCh⟩ := hpickFallback .arr
                    [("_body", .construct objBodySEnumName "Arr"
                      [.field (len : F), .mutSlice valTy base cap]),
                     ("_p", cellPtrOf .small cellAddr a)]
                    (hfindNone_of_anyFalse .arr hnoArrAlt)
                    (by simpa [List.cons_append] using hbrB)
                  exact ⟨.arr, b.fields, ws, chosen,
                    [("_body", .construct objBodySEnumName "Arr"
                      [.field (len : F), .mutSlice valTy base cap]),
                     ("_p", cellPtrOf .small cellAddr a)],
                    hbKeyArr ▸ hlocAsCtor, hbKeyArr ▸ hwyAsCtor, hch,
                    hextra_under _ (by
                      intro q hq
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                      rcases hq with rfl | rfl <;> simp),
                    fun idx entry _ _ _ hce => False.elim (hnoArrEntry idx entry hce),
                    hevCh⟩
                · have hselEq := selectArm_bodyArmsFor_arr (cx := cx) arityNames
                    (lenV := .field (len : F)) (sliceV := .mutSlice valTy base cap)
                    firsts true arrArm fallback
                  simp only [↓reduceIte] at hselEq
                  rw [hselEq] at hselB
                  simp only [Option.some.injEq, Prod.mk.injEq] at hselB
                  obtain ⟨rfl, rfl⟩ := hselB
                  obtain ⟨chosen, hch, hevCh⟩ := hpick .arr
                    [("_body", .construct objBodySEnumName "Arr"
                      [.field (len : F), .mutSlice valTy base cap]),
                     ("_p", cellPtrOf .small cellAddr a)]
                    (by simpa [List.cons_append] using hbrB)
                  exact ⟨.arr, b.fields, ws, chosen,
                    [("_body", .construct objBodySEnumName "Arr"
                      [.field (len : F), .mutSlice valTy base cap]),
                     ("_p", cellPtrOf .small cellAddr a)],
                    hbKeyArr ▸ hlocAsCtor, hbKeyArr ▸ hwyAsCtor, hch,
                    hextra_under _ (by
                      intro q hq
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                      rcases hq with rfl | rfl <;> simp),
                    fun idx entry _ _ _ hce => False.elim (hnoArrEntry idx entry hce),
                    hevCh⟩
      cases hca : cellClass a with
      | small =>
        rw [hca] at hsel
        cases hpsE : (sArms.isEmpty && !hasArrAlt) with
        | false =>
          simp only [psArmList, hpsE, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
            List.cons_append, List.nil_append, selectArm, pValPS, pValPtrOf, valPtrCtorOf,
            MutPattern.map, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure,
            and_self, Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          by_cases haA : hasArrAlt = true
          · exact honPtrArm .small [(pBodyArr .wildcard .wildcard, arrArm)] hca
              (Or.inr ⟨rfl, haA, rfl⟩) (fun _ h => by cases h) (by simpa [haA] using hbr)
          · have haF : hasArrAlt = false := Bool.eq_false_iff.mpr haA
            exact honPtrArm .small [] hca (Or.inl rfl) (fun _ _ => haF) (by simpa [haF] using hbr)
        | true =>
          have hparts : sArms.isEmpty = true ∧ hasArrAlt = false := by
            simpa [Bool.and_eq_true] using hpsE
          simp only [psArmList, hpsE, ↓reduceIte, List.nil_append] at hsel
          rw [selectArm_skip_list _ _ _ (hpmSkip _ (fun _ => by simp [pValPM, pValPtrOf, valPtrCtorOf, MutPattern.map, MutPattern.bindings]))] at hsel
          rw [selectArm_skip_list _ _ _ (hplSkip _ (fun _ => by simp [pValPL, pValPtrOf, valPtrCtorOf, MutPattern.map, MutPattern.bindings]))] at hsel
          simp only [List.map_cons, List.map_nil, selectArm, MutPattern.map, MutPattern.bindings,
            Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          have hnone : firsts.find? (·.1 == b.ctor.key) = none := by
            by_cases hbar : b.ctor.key = .arr
            · rw [hbar]; exact hfindNone_of_anyFalse .arr hparts.2
            · exact hnonArrEmptyNone .small hca (List.isEmpty_iff.mp hparts.1) hbar
          have haltNone : altExprs.find? (·.1 == b.ctor.key) = none := by
            simpa [firsts, firstPerKey_find?] using hnone
          obtain ⟨chosen, hch, hevCh⟩ := hpickFallback b.ctor.key [] hnone hbr
          exact ⟨b.ctor.key, b.fields, ws, chosen, [], hlocAsCtor, hwyAsCtor, hch, fun _ _ => rfl,
            fun _ _ _ _ _ _ _ hne => absurd haltNone hne, hevCh⟩
      | medium =>
        rw [hca] at hsel
        rw [selectArm_skip_list _ _ _ (hpsSkip _ (fun _ => by simp [pValPS, pValPtrOf, valPtrCtorOf, MutPattern.map, MutPattern.bindings]))] at hsel
        cases hpmE : mArms.isEmpty with
        | false =>
          simp only [pmArmList, hpmE, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
            List.cons_append, List.nil_append, selectArm, pValPM, pValPtrOf, valPtrCtorOf,
            MutPattern.map, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure,
            and_self, Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          exact honPtrArm .medium [] hca (Or.inl rfl) (fun h _ => by cases h) (by simpa using hbr)
        | true =>
          simp only [pmArmList, hpmE, ↓reduceIte, List.nil_append] at hsel
          rw [selectArm_skip_list _ _ _ (hplSkip _ (fun _ => by simp [pValPL, pValPtrOf, valPtrCtorOf, MutPattern.map, MutPattern.bindings]))] at hsel
          simp only [List.map_cons, List.map_nil, selectArm, MutPattern.map, MutPattern.bindings,
            Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          have hneArr : b.ctor.key ≠ .arr := by
            intro har
            obtain ⟨_, _, _, hszC, _⟩ := ramRel_get_cell_of_st hram hcell₀
            have hpbArr : pb₀.ctor.key = .arr := hbKey.trans har
            have hszS : (PhysCell.live rc₀ pb₀).sizeClass = toHeapClass .small := by
              change HeapModel.sizeClassOfCtor pb₀.ctor = .small
              simp [HeapModel.sizeClassOfCtor, hpbArr]
            rw [hca] at hszC
            have := toHeapClass_inj (hszC.symm.trans hszS)
            cases this
          have hnone := hnonArrEmptyNone .medium hca (List.isEmpty_iff.mp hpmE) hneArr
          have haltNone : altExprs.find? (·.1 == b.ctor.key) = none := by
            simpa [firsts, firstPerKey_find?] using hnone
          obtain ⟨chosen, hch, hevCh⟩ := hpickFallback b.ctor.key [] hnone hbr
          exact ⟨b.ctor.key, b.fields, ws, chosen, [], hlocAsCtor, hwyAsCtor, hch, fun _ _ => rfl,
            fun _ _ _ _ _ _ _ hne => absurd haltNone hne, hevCh⟩
      | large =>
        rw [hca] at hsel
        rw [selectArm_skip_list _ _ _ (hpsSkip _ (fun _ => by simp [pValPS, pValPtrOf, valPtrCtorOf, MutPattern.map, MutPattern.bindings]))] at hsel
        rw [selectArm_skip_list _ _ _ (hpmSkip _ (fun _ => by simp [pValPM, pValPtrOf, valPtrCtorOf, MutPattern.map, MutPattern.bindings]))] at hsel
        cases hplE : lArms.isEmpty with
        | false =>
          simp only [plArmList, hplE, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
            List.cons_append, List.nil_append, selectArm, pValPL, pValPtrOf, valPtrCtorOf,
            MutPattern.map, MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure,
            and_self, Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          exact honPtrArm .large [] hca (Or.inl rfl) (fun h _ => by cases h) (by simpa using hbr)
        | true =>
          simp only [plArmList, hplE, ↓reduceIte, List.map_nil, List.nil_append,
            List.map_cons, selectArm, MutPattern.map, MutPattern.bindings,
            Option.some.injEq, Prod.mk.injEq] at hsel
          obtain ⟨rfl, rfl⟩ := hsel
          have hneArr : b.ctor.key ≠ .arr := by
            intro har
            obtain ⟨_, _, _, hszC, _⟩ := ramRel_get_cell_of_st hram hcell₀
            have hpbArr : pb₀.ctor.key = .arr := hbKey.trans har
            have hszS : (PhysCell.live rc₀ pb₀).sizeClass = toHeapClass .small := by
              change HeapModel.sizeClassOfCtor pb₀.ctor = .small
              simp [HeapModel.sizeClassOfCtor, hpbArr]
            rw [hca] at hszC
            have := toHeapClass_inj (hszC.symm.trans hszS)
            cases this
          have hnone := hnonArrEmptyNone .large hca (List.isEmpty_iff.mp hplE) hneArr
          have haltNone : altExprs.find? (·.1 == b.ctor.key) = none := by
            simpa [firsts, firstPerKey_find?] using hnone
          obtain ⟨chosen, hch, hevCh⟩ := hpickFallback b.ctor.key [] hnone hbr
          exact ⟨b.ctor.key, b.fields, ws, chosen, [], hlocAsCtor, hwyAsCtor, hch, fun _ _ => rfl,
            fun _ _ _ _ _ _ _ hne => absurd haltNone hne, hevCh⟩

private theorem altsE_find?_some_spec
    {cx : Cx} {fid : IxCC.Fir.FunId} {vm : VarMap} {jenv : List JEntryL}
    {activeSlots : List (Nat × SizeClass)} {loaded : LoadedMap}
    {scrutVar : IxCC.Fir.Var} {arityNames : List (Nat × List String)}
    {alts : List IxCC.Own.Plain.Alt}
    {altExprs : List (IxCC.Key.CtorKey × MutExpr Nat)}
    {st0 st1 : LowerState} {key k' : IxCC.Key.CtorKey} {be : MutExpr Nat}
    {Δ : JCtx} {Γ : Ctx} {x : IxCC.Fir.Var} {borrows : BorrowSigs} {uniqs : UniqSigs}
    {retUniq : Bool} {jUniqs : JUniq} {allowUniqReset : Bool} {duns : DunSigs}
    {retDun : Bool} {jDuns : JDun} {live : List IxCC.Fir.Var}
    {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    {P : IxCC.Own.Plain.Program} {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env}
    {H : IxCC.Own.Heap false} {d : Option Code} {slots : IxCC.Src.NatMap RVal}
    (hal : altsE cx fid vm jenv activeSlots loaded scrutVar arityNames alts st0 = .ok (altExprs, st1))
    (hfind : altExprs.find? (·.1 == key) = some (k', be))
    (hchk : checkAlts Δ Γ x alts borrows uniqs retUniq cx.F.ctors cx.F.known jUniqs allowUniqReset
      false duns retDun jDuns = .ok ())
    (hscope : scopeAlts (signatures cx.F) live (stackArities Jf) (eraseAlts alts) = true) :
    let loadedArm : LoadedMap :=
      if cx.F.known.natSucc == some key || cx.F.known.natZero == some key then loaded
      else match cx.ctorEntry? key with
        | some (_, entry) =>
          if entry.arity > 0 then
            match arityNames.lookup entry.arity with
            | some fNames => (scrutVar, key, fNames) :: loaded
            | none => loaded
          else loaded
        | none => loaded
    ∃ (body : Code) (stA stB : LowerState),
      body.size ≤ Code.altsSize alts ∧
      st0.nextLocal ≤ stA.nextLocal ∧
      stB.lifted <+: st1.lifted ∧
      codeE cx fid vm jenv activeSlots loadedArm body stA = .ok (be, stB) ∧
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
    have hm0 := codeE_state_mono cx fid body vm jenv activeSlots _ st0 stA be0 hbc0
    have hmR := altsE_state_mono cx fid rest vm jenv activeSlots loaded scrutVar arityNames
      stA stB restE hrestE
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
    {activeSlots : List (Nat × SizeClass)} {loaded : LoadedMap}
    {scrutVar : IxCC.Fir.Var} {arityNames : List (Nat × List String)}
    {alts : List IxCC.Own.Plain.Alt}
    {altExprs : List (IxCC.Key.CtorKey × MutExpr Nat)}
    {st0 st1 : LowerState} {key : IxCC.Key.CtorKey}
    {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    {P : IxCC.Own.Plain.Program} {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env}
    {H : IxCC.Own.Heap false} {d : Option Code} {slots : IxCC.Src.NatMap RVal}
    (hal : altsE cx fid vm jenv activeSlots loaded scrutVar arityNames alts st0 = .ok (altExprs, st1))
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

/-! ### 3.7 Hoisted `.proj` Unpack Dispatch Helper -/

private theorem evalExprWith_projHoist_step
    {prog : MutProgram F}
    {P : String → List (MutSourceValue F) → MutStore F → MutSourceValue F → MutStore F → Prop}
    {cx : Cx} (scCast : PrimSpec.SmallCast F)
    {H : IxCC.Own.Heap false} {st : PhysState} {φ : Nat → Option Nat} {fl : FreeLists}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {locals : MutEnvironment F Nat} {nz : String} {key : IxCC.Key.CtorKey}
    {idx : Nat} {entry : IxCC.Lam.CtorInfo} {i : Nat}
    {fNames : List String} {nx : String} {ke : MutExpr Nat}
    {vz : RVal} {wz : IxCC.Fir.Val} {pv : PhysVal} {mv res : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F}
    (hsmall : cx.F.ctors.length < rcLimit)
    (hce : cx.ctorEntry? key = some (idx, entry))
    (hi : i < entry.arity)
    (hfLen : fNames.length = entry.arity)
    (hfNodup : fNames.Nodup)
    (hsim : SimHeap H st φ fl) (hram : RamRel cx.F.ctors st cellAddr cellClass ram)
    (hcanonS : PhysState.canonicalCtors cx.F.ctors st)
    (hloc : locals.find? (·.1 == nz) = some (nz, mv))
    (hvr : ValRel φ vz pv) (henc : EncVal cx.F.ctors cellAddr cellClass pv mv)
    (hden : IxCC.Own.Proof.Den H vz wz)
    (hev : EvalExprWith prog P locals
      ((MutExpr.matchValue (varE nz) [
        (pValPtrOf (sizeClassOfArity entry.arity) (.bind "_p"),
          .matchValue (.read (varE "_p")) [
            (pCellLiveOf (sizeClassOfArity entry.arity) .wildcard (.bind "_body"),
              .matchValue (varE "_body") [
                (pBodyArity (sizeClassOfArity entry.arity) entry.arity (.literal idx) (fNames.map .bind),
                  letE nx (varE (fNames[i]?.getD "_v")) ke),
                (.wildcard, trapValE "proj: constructor mismatch")
              ]),
            (pCellFreeOf (sizeClassOfArity entry.arity) .wildcard, trapValE "proj: freed cell")
          ]),
        (.wildcard, trapValE "proj: invalid value")
      ]).map Nat.cast) (heap, ram) res (heap', ram')) :
    ∃ l rc b pvs ws fieldVals extraLocals,
      l < H.size ∧
      vz = .loc l ∧
      H.cell? l = some (.live rc .dyn b) ∧
      b.ctor.key = key ∧
      vz.asCtor cx.F.known H = some (key, b.fields) ∧
      wz.asCtor cx.F.known = some (key, ws) ∧
      IxCC.Sem.Forall2 (IxCC.Own.Proof.Den H) b.fields ws ∧
      b.fields.length = fNames.length ∧
      List.Forall₂ (ValRel φ) b.fields pvs ∧
      (∀ pv' ∈ pvs, PhysVal.canonicalCtor cx.F.ctors pv') ∧
      List.Forall₂ (EncVal cx.F.ctors cellAddr cellClass) pvs fieldVals ∧
      (∃ (hiF : i < fieldVals.length),
        (∀ j (hj : j < fNames.length),
          ∃ (hjF : j < fieldVals.length),
            (extraLocals ++ locals).find? (·.1 == fNames[j]'hj) =
              some (fNames[j]'hj, fieldVals[j]'hjF)) ∧
        (∀ nm, nm ∉ fNames → nm.toList.head? ≠ some '_' →
          (extraLocals ++ locals).find? (·.1 == nm) = locals.find? (·.1 == nm)) ∧
        EvalExprWith prog P ((nx, fieldVals[i]'hiF) :: (extraLocals ++ locals))
          (ke.map Nat.cast) (heap, ram) res (heap', ram')) := by
  let sc := sizeClassOfArity entry.arity
  simp only [MutExpr.map, MutPattern.map, varE, pValPtrOf, List.map_cons, List.map_nil] at hev
  cases hev with
  | matchValue hscrut hsel hbr =>
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrut.toEvalExpr hloc
    cases henc with
    | nat _ =>
      simp only [selectArm, MutPattern.bindings, valPtrCtorOf_ne_N, and_false, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      exact False.elim (trapValE_impossible hbr.toEvalExpr)
    | ctor0 _ _ _ _ =>
      simp only [selectArm, MutPattern.bindings, valPtrCtorOf_ne_C0, and_false, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      exact False.elim (trapValE_impossible hbr.toEvalExpr)
    | arr0 =>
      simp only [selectArm, MutPattern.bindings, valPtrCtorOf_ne_Arr0, and_false, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      exact False.elim (trapValE_impossible hbr.toEvalExpr)
    | erased =>
      simp only [selectArm, MutPattern.bindings, valPtrCtorOf_ne_E, and_false, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      exact False.elim (trapValE_impossible hbr.toEvalExpr)
    | @ptr a hLiveA =>
      by_cases hclsEq : cellClass a = sc
      · dsimp only [sc] at hclsEq hsel
        rw [hclsEq] at hsel
        simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList, and_self, ↓reduceIte,
          bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        have hlocL : ∃ l, vz = .loc l ∧ φ l = some a := by
          cases vz with
          | loc l => exact ⟨l, rfl, hvr⟩
          | lit _ | ctor0 _ | erased => simp [ValRel] at hvr
        obtain ⟨l, rfl, hφl⟩ := hlocL
        obtain ⟨rc₀, b, hcl⟩ := hsim.only_live_mapped l a hφl
        obtain ⟨pb₀, _, hcell₀, hbodyRel⟩ := hsim.live_at hcl hφl
        obtain ⟨ws, _, hlocAsCtor, hwyAsCtor, hds⟩ :=
          evalRhs_den_loc_asCtor (K := cx.F.known) hcl hden
        have hbKey : pb₀.ctor.key = b.ctor.key := congrArg IxCC.Fir.CtorInfo.key hbodyRel.1
        simp only [MutPattern.map, pCellLiveOf, pCellFreeOf,
          List.map_cons, List.map_nil] at hbr
        cases hbr with
        | matchValue hreadP hselP hbrP =>
          obtain ⟨pCell, hpCell, hreadOk⟩ := evalExpr_read_inv hreadP.toEvalExpr
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hpCell rfl
          obtain ⟨_, _, hpEq, hgetCell, htyCell⟩ := readRam_ok hreadOk
          simp only [cellPtrOf, MutValue.mutPtr.injEq] at hpEq
          obtain ⟨rfl, rfl⟩ := hpEq
          obtain ⟨pc, hstCell, _, _, _, hpcEnc⟩ := ramRel_get_cell hram hgetCell htyCell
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
            rw [hcell₀, Option.some.injEq, PhysCell.live.injEq] at hstCell
            obtain ⟨_, rfl⟩ := hstCell
            simp only [MutPattern.map, pBodyArity, List.map_cons] at hbrP
            cases hbrP with
            | matchValue hscrutB hselB hbrB =>
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hscrutB.toEvalExpr rfl
              generalize hscA : sizeClassOfArity entry.arity = scA at hBody hselB
              cases hBody with
              | shell _ _ _ =>
                simp only [selectArm, MutPattern.bindings, arityCtorName_ne_shell, and_false,
                  ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hselB
                obtain ⟨rfl, rfl⟩ := hselB
                exact False.elim (trapValE_impossible hbrB.toEvalExpr)
              | arr _ _ _ _ _ _ _ _ _ =>
                simp only [selectArm, MutPattern.bindings, arityCtorName_ne_arr, and_false,
                  ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hselB
                obtain ⟨rfl, rfl⟩ := hselB
                exact False.elim (trapValE_impossible hbrB.toEvalExpr)
              | @ctor _ idx' entry' fieldVals _ _ hce' hArPos' _ hCls' hFieldsLen' hFieldsEnc' =>
                subst hscA
                by_cases harEq : entry.arity = entry'.arity
                · by_cases hidxF : (idx : F) = (idx' : F)
                  · have hidxLt : idx < rcLimit := lt_trans (ctorEntry?_idx_lt hce) hsmall
                    have hidx'Lt : idx' < rcLimit := lt_trans (ctorEntry?_idx_lt hce') hsmall
                    have hidxEq : idx = idx' := smallCast_rc_inj scCast hidxLt hidx'Lt hidxF
                    subst hidxEq
                    obtain ⟨hkeyEq, hEntryEq⟩ := ctorKey_eq_of_entry_idx hce hce'
                    subst hEntryEq
                    have hKeyB : b.ctor.key = key := hbKey.symm.trans hkeyEq.symm
                    have hfvLen : fieldVals.length = entry.arity :=
                      hFieldsEnc'.length_eq.symm.trans hFieldsLen'
                    have hmapB : (fNames.map (MutPattern.bind : String → MutPattern Nat)).map
                        (MutPattern.map (Nat.cast : Nat → F)) =
                        fNames.map (MutPattern.bind : String → MutPattern F) := by
                      simp [List.map_map, Function.comp_def, MutPattern.map]
                    have hbl := bindingsList_map_bind_local (F := F) (hfLen.trans hfvLen.symm)
                    simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                      and_self, ↓reduceIte, bind, Option.bind, pure, hmapB, hbl,
                      List.nil_append, Option.some.injEq, Prod.mk.injEq] at hselB
                    obtain ⟨rfl, rfl⟩ := hselB
                    simp only [letE, MutExpr.map, MutPattern.map] at hbrB
                    cases hbrB with
                    | letValue hvF hpatX hkeEv =>
                      simp only [MutPattern.bindings, Option.some.injEq] at hpatX
                      subst hpatX
                      have hiFn : i < fNames.length := hfLen.symm ▸ hi
                      have hiFv : i < fieldVals.length := hfvLen.symm ▸ hi
                      have hgetOpt : fNames[i]?.getD "_v" = fNames[i]'hiFn := by
                        simp [List.getElem?_eq_getElem hiFn]
                      rw [hgetOpt] at hvF
                      let extra : MutEnvironment F Nat :=
                        fNames.zip fieldVals ++
                          [("_body", .construct (objBodyEnumNameOf sc) (arityCtorName entry.arity)
                              (.field (idx : F) :: fieldVals)),
                           ("_p", cellPtrOf sc cellAddr a)]
                      have hluJ : ∀ j (hj : j < fNames.length),
                          ∃ (hjF : j < fieldVals.length),
                            (extra ++ locals).find? (·.1 == fNames[j]'hj) =
                              some (fNames[j]'hj, fieldVals[j]'hjF) := by
                        intro j hj
                        refine ⟨by omega, ?_⟩
                        simp only [extra, List.append_assoc]
                        exact lookup_zip_append_getElem hfNodup (hfvLen.trans hfLen.symm) j hj
                      have hluI := (hluJ i hiFn).2
                      have hluI' : (fNames.zip fieldVals ++
                          ("_body", .construct (objBodyEnumNameOf sc) (arityCtorName entry.arity)
                              (.field (idx : F) :: fieldVals)) ::
                          ("_p", cellPtrOf sc cellAddr a) :: locals).find? (·.1 == fNames[i]'hiFn) =
                          some (fNames[i]'hiFn, fieldVals[i]'hiFv) := by
                        simpa only [extra, List.append_assoc, List.cons_append, List.nil_append] using hluI
                      obtain ⟨rfl, hstMid⟩ := evalExpr_var_eq hvF.toEvalExpr hluI'
                      subst hstMid
                      refine ⟨l, rc₀, b, pb₀.fields, ws, fieldVals, extra,
                        hsim.lt_size hφl, rfl, hcl, hKeyB, hKeyB ▸ hlocAsCtor, hKeyB ▸ hwyAsCtor,
                        hds, by rw [hbodyRel.2.length_eq, hFieldsLen', hfLen],
                        hbodyRel.2, (hcanonS a rc₀ pb₀ hcell₀).2, hFieldsEnc',
                        hiFv, hluJ, ?_, ?_⟩
                      · intro nm hnotMem hnotUnder
                        apply find?_append_of_not_mem
                        intro q hq heq
                        simp only [extra, List.mem_append, List.mem_cons, List.not_mem_nil,
                          or_false] at hq
                        rcases hq with hzip | rfl | rfl
                        · exact hnotMem (heq ▸ (List.of_mem_zip hzip).1)
                        · exact hnotUnder (by rw [← heq]; simp)
                        · exact hnotUnder (by rw [← heq]; simp)
                      · simpa only [extra, List.cons_append, List.append_assoc, List.nil_append] using hkeEv
                  · simp only [selectArm, MutPattern.bindings, MutPattern.bindingsList,
                      harEq, hidxF, and_self, bind, Option.bind, ↓reduceIte,
                      Option.some.injEq, Prod.mk.injEq] at hselB
                    obtain ⟨rfl, rfl⟩ := hselB
                    exact False.elim (trapValE_impossible hbrB.toEvalExpr)
                · have hneNm : arityCtorName entry.arity ≠ arityCtorName entry'.arity :=
                    fun he => harEq (arityCtorName_inj he)
                  simp only [selectArm, MutPattern.bindings, hneNm, and_false, ↓reduceIte,
                    Option.some.injEq, Prod.mk.injEq] at hselB
                  obtain ⟨rfl, rfl⟩ := hselB
                  exact False.elim (trapValE_impossible hbrB.toEvalExpr)
      · dsimp only [sc] at hclsEq hsel
        have hneCtor : valPtrCtorOf (sizeClassOfArity entry.arity) ≠ valPtrCtorOf (cellClass a) :=
          fun he => hclsEq (valPtrCtorOf_inj he).symm
        simp only [selectArm, MutPattern.bindings, hneCtor, and_false, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact False.elim (trapValE_impossible hbr.toEvalExpr)

private def bindLoaded (x : IxCC.Fir.Var) (loaded : LoadedMap) : IxCC.Fir.Rhs → LoadedMap
  | .call _ _ | .prim (.arr _) _ => []
  | _ => loaded.filter (·.1 != x)

end ConstructHelpers
/-! ## 4. `Code` Structural Backward Simulation and Function-Level Soundness -/

section CodeBackward

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 4.1 EvalArgs / Naming / Arg-Membership Helpers -/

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

private theorem evalArgs_of_avail {H : IxCC.Own.Heap false} {Γ : Ctx}
    {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env}
    (hden : ∀ x, Γ.avail x = true → ∃ v w, ρo.get? x = some v ∧ ρf.get? x = some w ∧
      IxCC.Own.Proof.Den H v w) :
    ∀ {args : List IxCC.Fir.Arg},
      (∀ y, IxCC.Fir.Arg.var y ∈ args → Γ.avail y = true) →
      ∃ vs, IxCC.Own.evalArgs ρo args = some vs
  | [], _ => ⟨[], rfl⟩
  | a :: as, hav => by
    obtain ⟨vs, hvs⟩ := evalArgs_of_avail hden (fun y hy => hav y (List.mem_cons_of_mem _ hy))
    cases a with
    | var x =>
      obtain ⟨v, _, hvo, _, _⟩ := hden x (hav x List.mem_cons_self)
      exact ⟨v :: vs, by simp [IxCC.Own.evalArgs, IxCC.Own.evalArg, hvo, hvs]⟩
    | lit l =>
      exact ⟨.lit l :: vs, by simp [IxCC.Own.evalArgs, IxCC.Own.evalArg, hvs]⟩
    | erased =>
      exact ⟨.erased :: vs, by simp [IxCC.Own.evalArgs, IxCC.Own.evalArg, hvs]⟩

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
      Γ.ctorOf.get? x = some ctor.key ∧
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
                  refine ⟨cls, Γ₁, ht, take_avail ht, beq_iff_eq.mp h4, ?_⟩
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

private theorem primSig_arr_args (ctors : List IxCC.Lam.CtorInfo) (aop : IxCC.Src.ArrOp)
    (arity : Nat) :
    (primSig ctors (.arr aop) arity false).args = (arrSig aop).args := by
  cases aop <;> simp [primSig, PrimSig.uniqueIf, arrSig]


/-! ### 4.3 `CodePost` and Unified `FnInv` -/

/-- Backward soundness postcondition for evaluating a lowered `Own.Plain.Code` expression. -/
private def CodePost (P : IxCC.Own.Plain.Program) (allowUniqReset : Bool)
    (H : IxCC.Own.Heap false) (external : Nat → Nat) (priv : Nat → Prop)
    (retUniq retDun : Bool)
    (ρf : IxCC.Fir.Env) (ρo : IxCC.Own.Env)
    (Jf : List IxCC.Fir.JEntry) (Jo : List JEntry)
    (c : Code) (slots : IxCC.Src.NatMap RVal)
    (φ : Nat → Option Nat) (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass)
    (heap : MutHeap F) (mvRes : MutSourceValue F) (after : MutStore F) : Prop :=
  after.1 = heap ∧
  ∃ (k : Nat) (w : IxCC.Fir.Val) (v : RVal) (H' : IxCC.Own.Heap false)
    (st' : PhysState) (φ' : Nat → Option Nat) (fl' : FreeLists) (pv : PhysVal)
    (cellAddr' : Nat → Nat) (cellClass' : Nat → SizeClass),
    IxCC.Fir.eval P.source k ρf Jf (eraseCode c) = .ok w ∧
    IxCC.Own.Plain.eval P k ρo Jo H c slots = .ok (v, H') ∧
    IxCC.Own.Proof.Den H' v w ∧
    Balance H' external [v] ∧
    ReachablePreserved H H' external ∧
    PrivPreserved H H' priv ∧
    (∀ l, priv l → v ≠ .loc l) ∧
    (retUniq = true → UniqVal P.source.ctors H' external [v] v allowUniqReset) ∧
    (retDun = true → DeepUniqVal P.source.ctors H' external [v] v allowUniqReset) ∧
    HeapOk H' ∧
    SimHeap H' st' φ' fl' ∧
    CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
    ValRel φ' v pv ∧
    EncVal P.source.ctors cellAddr' cellClass' pv mvRes ∧
    PhysVal.canonicalCtor P.source.ctors pv ∧
    PhysState.canonicalCtors P.source.ctors st' ∧
    RamRel P.source.ctors st' cellAddr' cellClass' after.2 ∧
    HeapNoResurrect H H' ∧
    AddrSubmap H φ φ'

/-- Unified function-call invariant for `evalFn_strong_ind`, covering both user functions
`funName g` and lifted join-point functions `fnName`. -/
private def FnInv (P : IxCC.Own.Plain.Program) (prog : MutProgram F)
    (allowUniqReset : Bool) (duns : DunSigs)
    (name : String) (args : List (MutSourceValue F)) (before : MutStore F)
    (result : MutSourceValue F) (after : MutStore F) : Prop :=
  -- (1) User function `funName g`
  (∀ (g : IxCC.Fir.FunId) (fd : IxCC.Fir.Fun)
      (H : IxCC.Own.Heap false) (st : PhysState) (φ : Nat → Option Nat) (fl : FreeLists)
      (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass)
      (external : Nat → Nat) (priv : Nat → Prop)
      (vs : List RVal) (ws : List IxCC.Fir.Val) (pvs : List PhysVal)
      (argVals : List (MutSourceValue F)) (heap : MutHeap F) (ram : MutRam F),
    name = funName g →
    args = flPtr :: argVals →
    before = (heap, ram) →
    g < P.source.size →
    P.source.fun? g = some fd →
    vs.length = fd.params.length →
    HeapOk H →
    SimHeap H st φ fl →
    RamRel P.source.ctors st cellAddr cellClass ram →
    PhysState.canonicalCtors P.source.ctors st →
    IxCC.Sem.Forall2 (IxCC.Own.Proof.Den H) vs ws →
    List.Forall₂ (ValRel φ) vs pvs →
    List.Forall₂ (EncVal P.source.ctors cellAddr cellClass) pvs argVals →
    (∀ pv ∈ pvs, PhysVal.canonicalCtor P.source.ctors pv) →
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
      (st' : PhysState) (φ' : Nat → Option Nat) (fl' : FreeLists) (pv : PhysVal)
      (cellAddr' : Nat → Nat) (cellClass' : Nat → SizeClass),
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
      HeapOk H' ∧
      SimHeap H' st' φ' fl' ∧
      CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
      ValRel φ' v pv ∧
      EncVal P.source.ctors cellAddr' cellClass' pv result ∧
      PhysVal.canonicalCtor P.source.ctors pv ∧
      PhysState.canonicalCtors P.source.ctors st' ∧
      RamRel P.source.ctors st' cellAddr' cellClass' after.2 ∧
      HeapNoResurrect H H' ∧
      AddrSubmap H φ φ') ∧
  -- (2) Lifted join-point function `fnName`
  (∀ (fid : IxCC.Fir.FunId) (j : IxCC.Fir.JoinId) (fnName : String)
      (capNames : List String) (paramCount : Nat)
      (ef : IxCC.Fir.JEntry) (restf : List IxCC.Fir.JEntry)
      (eo : JEntry) (resto : List JEntry)
      (vm_d : VarMap) (jenv_d : List JEntryL) (nextL_d : Nat)
      (paramNames : List String) (bodyExpr : MutExpr Nat) (st1 st2 : LowerState)
      (H : IxCC.Own.Heap false) (st : PhysState) (φ : Nat → Option Nat) (fl : FreeLists)
      (cellAddr : Nat → Nat) (cellClass : Nat → SizeClass)
      (external : Nat → Nat) (priv : Nat → Prop) (retUniq retDun : Bool)
      (live : List IxCC.Fir.Var) (Γb : Ctx) (Δb : JCtx) (jUniqs : JUniq) (jDuns : JDun)
      (owned' : List RVal) (lexb : Joins)
      (capVals argVals : List (MutSourceValue F)) (vs : List RVal) (ws : List IxCC.Fir.Val)
      (heap : MutHeap F) (ram : MutRam F),
    name = fnName →
    args = flPtr :: (capVals ++ argVals) →
    before = (heap, ram) →
    capVals.length = capNames.length →
    argVals.length = paramNames.length →
    prog.findFunction? fnName = some (({
      name := fnName
      params := (flParamName, mutFreeListsTy) :: (capNames ++ paramNames).map (·, valTy)
      result := valTy
      body := bodyExpr
      isMutable := true } : MutFunction Nat).map Nat.cast) →
    st1.nextLocal = nextL_d + eo.params.length →
    codeE ⟨P.source⟩ fid (bindVm vm_d eo.params paramNames)
      (if eo.isRec then .lifted j fnName capNames paramCount :: jenv_d else jenv_d) [] [] eo.body st1 =
      .ok (bodyExpr, st2) →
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
    HeapOk H →
    SimHeap H st φ fl →
    RamRel P.source.ctors st cellAddr cellClass ram →
    PhysState.canonicalCtors P.source.ctors st →
    EnvRel P.source.ctors H st1.nextLocal (IxCC.Own.bindAll eo.env eo.params vs)
      (bindVm vm_d eo.params paramNames) φ cellAddr cellClass
      ((flParamName, flPtr) :: (capNames ++ paramNames).zip (capVals ++ argVals)) →
    VmAvoidsInlined (bindVm vm_d eo.params paramNames)
      (if eo.isRec then .lifted j fnName capNames paramCount :: jenv_d else jenv_d) →
    JEnvRel P.source prog fid H φ cellAddr cellClass st1.nextLocal
      ((flParamName, flPtr) :: (capNames ++ paramNames).zip (capVals ++ argVals))
      (if eo.isRec then .lifted j fnName capNames paramCount :: jenv_d else jenv_d)
      (ef.after restf) (eo.after resto) →
    CodePost P allowUniqReset H external priv retUniq retDun
      (IxCC.Fir.bindAll ef.env ef.params ws) (IxCC.Own.bindAll eo.env eo.params vs)
      (ef.after restf) (eo.after resto) eo.body .leaf φ cellAddr cellClass heap result after)

/-! ### 4.4 Structural Backward Simulation on `Code` (All 13 Constructors, Including Inlined JPs) -/

private theorem evalCode_backward_aux
    {P : IxCC.Own.Plain.Program} {prog : MutProgram F}
    {allowUniqReset : Bool} {duns : DunSigs}
    (sc : PrimSpec.SmallCast F)
    (rt : RuntimeEnv P.source.ctors (Cx.listIndices ⟨P.source⟩) prog)
    (hnoArr : ∀ e ∈ P.source.ctors, e.key ≠ .arr)
    (_hdom : contractProgramDomain P.source = true)
    (hpins : BoolPinsOk P.source)
    (fid : IxCC.Fir.FunId) :
    ∀ (fuel : Nat)
      {c : Code}
      {H : IxCC.Own.Heap false} {st : PhysState} {φ : Nat → Option Nat} {fl : FreeLists}
      {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
      {external : Nat → Nat} {priv : Nat → Prop} {retUniq retDun : Bool}
      {live : List IxCC.Fir.Var} {Γ : Ctx} {Δ : JCtx} {jUniqs : JUniq} {jDuns : JDun}
      {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env} {owned : List RVal}
      {slots : IxCC.Src.NatMap RVal} {slotVals : List RVal}
      {lex : Joins} {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
      {vm : VarMap} {jenv : List JEntryL} {activeSlots : List (Nat × SizeClass)} {loaded : LoadedMap}
      {st0 st1 : LowerState} {e : MutExpr Nat}
      {locals : MutEnvironment F Nat} {heap : MutHeap F} {ram : MutRam F}
      {mvRes : MutSourceValue F} {after : MutStore F}
      (_hsz : c.size + inlinedJWeight jenv Jo ≤ fuel)
      (_host : OwnedState (signatures P.source) H external live Γ ρf ρo owned lex Δ Jf Jo
        P.borrows P.uniqs retUniq P.source.ctors P.source.known priv slots slotVals
        jUniqs allowUniqReset duns retDun jDuns)
      (_hscope : scopeOk (signatures P.source) live (stackArities Jf) (eraseCode c) = true)
      (_htyped : checkCode Δ Γ c P.borrows P.uniqs retUniq P.source.ctors P.source.known
        jUniqs allowUniqReset false duns retDun jDuns = .ok ())
      (_hcode : codeE ⟨P.source⟩ fid vm jenv activeSlots loaded c st0 = .ok (e, st1))
      (_hlifted : ∀ func ∈ st1.lifted, prog.findFunction? func.name = some (func.map Nat.cast))
      (_hok : HeapOk H)
      (_hsim : SimHeap H st φ fl)
      (_hram : RamRel P.source.ctors st cellAddr cellClass ram)
      (_hcanonS : PhysState.canonicalCtors P.source.ctors st)
      (_hflLoc : locals.find? (·.1 == flParamName) = some (flParamName, flPtr))
      (_henv : EnvRel P.source.ctors H st0.nextLocal ρo vm φ cellAddr cellClass locals)
      (_hvmAvoids : VmAvoidsInlined vm jenv)
      (_hslots : SlotEnvRel Γ slots φ cellAddr cellClass locals)
      (_hjenv : JEnvRel P.source prog fid H φ cellAddr cellClass st0.nextLocal locals jenv Jf Jo)
      (_hloaded : LoadedRel P.source.ctors H st0.nextLocal ρo loaded φ cellAddr cellClass locals)
      (_hev : EvalExprWith prog (FnInv P prog allowUniqReset duns) locals
        (e.map Nat.cast) (heap, ram) mvRes after),
      CodePost P allowUniqReset H external priv retUniq retDun ρf ρo Jf Jo c slots
        φ cellAddr cellClass heap mvRes after := by
  intro fuel
  induction fuel with
  | zero =>
    intro c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsz
    cases c <;> simp only [Code.size] at hsz <;> omega
  | succ fuel ih =>
    intro c H st φ fl cellAddr cellClass external priv retUniq retDun live Γ Δ jUniqs jDuns
      ρf ρo owned slots slotVals lex Jf Jo vm jenv activeSlots loaded st0 st1 e
      locals heap ram mvRes after hsz host hscope htyped hcode hlifted
      hok hsim hram hcanonS hflLoc henv hvmAvoids hslots hjenv hloaded hev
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
      by_cases hlt : (1 < rcLimit) = true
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
                obtain ⟨pv, mv, hloc, hvr, henc, _⟩ :=
                  henv.availRel_of_ownedState host x nx v hlu hax hvx
                obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hnx.toEvalExpr hloc
                cases hlit with
                | literal =>
                  obtain ⟨hheap₁, _, st₁, hrcInc, _, hram₁⟩ :=
                    rt_rc_inc_spec sc rt hfn hram henc (by unfold rcLimit; omega)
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
                  have hok₁ : HeapOk H₁ := (action_shape hok hact).1
                  have hcanonS₁ := canonicalCtors_rcInc hcanonS hrcInc
                  have hnr₁ : HeapNoResurrect H H₁ := HeapNoResurrect.of_inc hincH
                  have hsub₁ : AddrSubmap H φ φ := AddrSubmap.refl H φ
                  have henv₁ := henv.transport hsim₁ hnr₁ hsub₁ (.refl _ _)
                  have hjenv₁ := hjenv.transport hsim₁ hnr₁ hsub₁ (.refl _ _)
                  have hslots₁ : SlotEnvRel Γ' slots φ cellAddr cellClass locals :=
                    hslots.transport_submap hsim hsim₁ hsub₁ (.refl _ _)
                      (fun s cls u hrs => hrsetEq ▸ hrs)
                      (fun s cls u sv hrs hsv l hl => ownedState_rset_live host₁ hrs hsv hl)
                  have hloaded₁ := hloaded.of_inc hincH
                  subst hheap₁
                  have hpost := ih (by simp only [Code.size] at hsz; omega) host₁
                    (by simpa [eraseCode] using hscope) htyped' hcode' hlifted
                    hok₁ hsim₁ hram₁ hcanonS₁ hflLoc henv₁ hvmAvoids hslots₁ hjenv₁ hloaded₁ hcont
                  obtain ⟨haHeap, k, w, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
                    hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
                    hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩ := hpost
                  refine ⟨haHeap, k, w, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
                    hfir, by rw [eval_act, hact, IxCC.Sem.Result.bind_ok]; exact hown,
                    hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
                    hok', hsim', hext', hvr', henc', hcan', hcanonS', hram',
                    hnr₁.trans hnr2, hsub₁.trans hnr₁.1 hsub2⟩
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
              obtain ⟨pv, mv, hloc, hvr, henc, _⟩ :=
                henv.availRel_of_ownedState host x nx v hlu hax hvx
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hnx.toEvalExpr hloc
              obtain ⟨hheap₁, _, fuelD, st₁, hdecPhys, _, hram₁⟩ := rt_rc_dec_spec sc rt hfn hram henc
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
              have hok₁ : HeapOk H₁ := (action_shape hok hact).1
              have hcanonS₁ := canonicalCtors_rcDecList hcanonS hdecPhys
              have hnr₁ : HeapNoResurrect H H₁ := HeapNoResurrect.of_dropAll H [v] hdropH
              have hsub₁ : AddrSubmap H φ φ₁ := fun k a _ hφ' => hφSub k a hφ'
              have henv₁ := henv.transport hsim₁ hnr₁ hsub₁ (.refl _ _)
              have hjenv₁ := hjenv.transport hsim₁ hnr₁ hsub₁ (.refl _ _)
              have hslots₁ : SlotEnvRel Γ' slots φ₁ cellAddr cellClass locals :=
                hslots.transport_submap hsim hsim₁ hsub₁ (.refl _ _)
                  (fun s cls u hrs => hrsetEq ▸ hrs)
                  (fun s cls u sv hrs hsv l hl => ownedState_rset_live host₁ hrs hsv hl)
              subst hheap₁
              have hpost := ih (by simp only [Code.size] at hsz; omega) host₁
                (by simpa [eraseCode] using hscope) htyped' hcode' hlifted
                hok₁ hsim₁ hram₁ hcanonS₁ hflLoc henv₁ hvmAvoids hslots₁ hjenv₁ LoadedRel.nil hcont
              obtain ⟨haHeap, k, w, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
                hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
                hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩ := hpost
              refine ⟨haHeap, k, w, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
                hfir, by rw [eval_act, hact, IxCC.Sem.Result.bind_ok]; exact hown,
                hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
                hok', hsim', hext', hvr', henc', hcan', hcanonS', hram',
                hnr₁.trans hnr2, hsub₁.trans hnr₁.1 hsub2⟩
  | .reset s x ctor fields uniq c' =>
    obtain ⟨hallow, Γ', hreset, htyped'⟩ := checkCode_reset_full htyped
    obtain ⟨cls, Γ₁, ht, hax, hctorOf, hrsetEq⟩ := reset_extract hreset
    obtain ⟨sv, H₁, owned₁, slotVals₁, hevReset, host₁, hreach₁, hpriv₁⟩ :=
      reset_step host hreset hallow
    obtain ⟨vx, _, owned_rest, hvx, _, _, _, hsameTake, _⟩ := take_sem host.takeInv ht
    have hctorKey : ∀ l rc b, vx = .loc l → H.cell? l = some (.live rc .dyn b) →
        b.ctor.key = ctor.key := by
      intro l rc b hvxEq hcl
      obtain ⟨vx', _, hvx', hac⟩ := host.ctorOfOk x ctor.key hax hctorOf
      have : vx' = .loc l := Option.some.inj (hvx'.symm.trans (hvxEq ▸ hvx))
      subst this
      simp only [IxCC.Own.RVal.asCtor, hcl, Option.some.injEq, Prod.mk.injEq] at hac
      exact hac.1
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
        obtain ⟨pv, mv, hloc, hvr, henc, _⟩ :=
          henv.availRel_of_ownedState host x nx vx hlu hax hvx
        obtain ⟨hheap₁, opt, st₁, φ₁, fl₁, hmvOpt, hoptLive, hsim₁, hram₁, hcanonS₁, hslotRel, hφSub⟩ :=
          evalExpr_resetE_backward (cx := ⟨P.source⟩) sc rt hnoArr hsim hram hcanonS hflLoc hloc
            hvx hctorKey hvr henc hbalV hre hevReset hreEv.toEvalExpr
        subst hheap₁; subst hmvOpt
        have hok₁ : HeapOk H₁ := (resetMask_shape hok hevReset).1
        have hnr₁ : HeapNoResurrect H H₁ := HeapNoResurrect.of_evalResetMask hevReset
        have hsub₁ : AddrSubmap H φ φ₁ := fun k a hlt hφ' => hφSub k a hlt hφ'
        have hneLocal : ∀ n < st0.nextLocal, slotName s ≠ localName n :=
          fun n _ => slotName_ne_localName s n
        have henv₁ := (henv.transport hsim₁ hnr₁ hsub₁ (.refl _ _)).extend_locals_fresh
          (mvNew := encOptCell cellAddr cellClass opt) hneLocal
        have hjenv₁ := (hjenv.transport hsim₁ hnr₁ hsub₁ (.refl _ _)).extend_locals_fresh
          (mvNew := encOptCell cellAddr cellClass opt) hneLocal
        have hslots₁ : SlotEnvRel Γ' (slots.insert s sv) φ₁ cellAddr cellClass
            ((slotName s, encOptCell cellAddr cellClass opt) :: locals) :=
          hslots.insert_fresh hsim hsim₁ hsub₁ (.refl _ _) hrsetEq hslotRel hoptLive
            (fun s' cls' u' sv' hne hrs' hsv' l hl =>
              ownedState_rset_live host₁ hrs'
                (by rw [IxCC.Src.NatMap.get?_insert_ne _ _ hne]; exact hsv') hl)
        have hflLoc₁ : ((slotName s, encOptCell cellAddr cellClass opt) :: locals).find? (·.1 == flParamName) =
            some (flParamName, flPtr) := by
          simp [beq_false_of_ne (slotName_ne_fl s), hflLoc]
        have hpost := ih (by simp only [Code.size] at hsz; omega) host₁
          (by simpa [eraseCode] using hscope) htyped' hcode' hlifted
          hok₁ hsim₁ hram₁ hcanonS₁ hflLoc₁ henv₁ hvmAvoids hslots₁ hjenv₁ LoadedRel.nil hcont
        obtain ⟨haHeap, k, w, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
          hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
          hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩ := hpost
        refine ⟨haHeap, k, w, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
          hfir, by rw [eval_reset, hevReset, IxCC.Sem.Result.bind_ok]; exact hown,
          hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
          hok', hsim', hext', hvr', henc', hcan', hcanonS', hram',
          hnr₁.trans hnr2, hsub₁.trans hnr₁.1 hsub2⟩
  | .reuse x s ctor args uniq c' =>
    have parts : x ∉ live ∧ rhsIn (signatures P.source) live (.ctor ctor args) = true ∧
        scopeOk (signatures P.source) (live ++ [x]) (stackArities Jf) (eraseCode c') = true := by
      simpa [eraseCode, scopeOk, Bool.and_eq_true, and_assoc] using hscope
    obtain ⟨hx, _, hscope'⟩ := parts
    obtain ⟨Γ', hreuse, htyped'⟩ := checkCode_reuse htyped
    obtain ⟨slotCls, slotUniq, Γ₂, hrs, hta, havArgs, hrsetEq⟩ := reuse_extract hreuse
    simp only [codeE] at hcode
    cases hact : activeSlots.lookup s with
    | none => simp [hact, liftExcept, throw, throwThe, MonadExceptOf.throw] at hcode
    | some scReset =>
      simp only [hact, pure, StateT.pure, bind, StateT.bind] at hcode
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
        obtain ⟨sv, opt, hsv, hslotRel, hoptLive, hslotLoc⟩ := hslots s slotCls slotUniq hrs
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
        obtain ⟨hheap₁, vs, ws, v, H₁, aReuse, st₁, φ₁, fl₁, cellAddr₁, cellClass₁,
            hvsReuse, hwsReuse, hdsReuse, hfirRhs, hevReuse, hsim₁, hext₁, hram₁, hcanonS₁,
            hvr₁, henc₁, hvalPres⟩ :=
          evalExpr_reuseE_backward (cx := ⟨P.source⟩) rt hnoArr hsim hram hcanonS host.den
            (henv.availRel_of_ownedState host) hflLoc hslotLoc hslotRel hoptLive huniqSlot hre
            havArgs hbalReuse hreEv.toEvalExpr
        subst hheap₁
        obtain ⟨sv', v', H₁', owned₁', slotVals₁', hsv', hevReuse', host₁, hreach₁, hpriv₁⟩ :=
          reuse_step host hx hreuse hfirRhs
        rw [hsv, Option.some.injEq] at hsv'
        subst sv'
        rw [hevReuse, IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at hevReuse'
        obtain ⟨rfl, rfl⟩ := hevReuse'
        have hok₁ : HeapOk H₁ := evalReuseVal_shape_of_den hok hvsReuse hdsReuse hevReuse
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
                have hsz' : (setCell H k .dead).size = H.size := IxCC.Own.Rc.setCell_size H k .dead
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
        have henv₁ := (henv.transport hsim₁ hnr₁ hsub₁ hext₁).bind_fresh (x := x) hvBound hvr₁
          henc₁ trivial
        have hvmAvoids₁ : VmAvoidsInlined ((x, localName st0.nextLocal) :: vm) jenv :=
          hvmAvoids.cons_fresh hjenv.inlined_bound
        have hjenv₁ := ((hjenv.transport hsim₁ hnr₁ hsub₁ hext₁).extend_locals_fresh (mvNew := mvReuse)
          (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
        have hslots₁ : SlotEnvRel Γ' (slots.erase s) φ₁ cellAddr₁ cellClass₁
            ((localName st0.nextLocal, mvReuse) :: locals) :=
          (hslots.erase_slot hsim hsim₁ hsub₁ hext₁ hrsetEq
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
          hcode' hlifted hok₁ hsim₁ hram₁ hcanonS₁ hflLoc₁ henv₁ hvmAvoids₁ hslots₁ hjenv₁
          LoadedRel.nil hcont
        obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
          hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
          hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩ := hpost
        refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass', ?_, ?_,
          hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
          hok', hsim', hext₁.trans hext', hvr', henc', hcan', hcanonS', hram',
          hnr₁.trans hnr2, hsub₁.trans hnr₁.1 hsub2⟩
        · show IxCC.Fir.eval P.source k ρf Jf (.bind x (.ctor ctor args) (eraseCode c')) = .ok wRes
          rw [IxCC.Fir.eval_bindRhs P.source k ρf Jf x (.ctor ctor args) (eraseCode c')
            (fun _ _ h => by cases h), hfirRhs, IxCC.Sem.Result.bind_ok]
          exact hfir
        · rw [eval_reuse, hsv, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok,
            hevReuse, IxCC.Sem.Result.bind_ok]
          exact hown
  | .dropSlot s c' =>
    obtain ⟨Γ', hdrop, htyped'⟩ := checkCode_dropSlot htyped
    obtain ⟨cls, u, hrs, hrsetEq⟩ := dropSlot_extract hdrop
    obtain ⟨sv, H₁, slotVals₁, hsv, hevDrop, host₁, hreach₁, hpriv₁⟩ := dropSlot_step host hdrop
    simp only [codeE] at hcode
    by_cases hact : (activeSlots.lookup s).isSome = true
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
              obtain ⟨sv', opt, hsv', hslotRel, _, hslotLoc⟩ := hslots s cls u hrs
              have : sv' = sv := Option.some.inj (hsv'.symm.trans hsv)
              subst sv'
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hsl.toEvalExpr hslotLoc
              obtain ⟨hheap₁, _, _, _, hram₁⟩ := rt_drop_slot_spec rt hfn hram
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
              have hok₁ : HeapOk H₁ := (dropVal_shape hok hevDrop).1
              have hcanonS₁ := canonicalCtors_dropSlot hcanonS (slot := opt)
              have hnr₁ : HeapNoResurrect H H₁ := HeapNoResurrect.of_dropAll H [sv] hdropH
              have hsub₁ : AddrSubmap H φ φ₁ := fun k a _ hφ' => hφSub k a hφ'
              have henv₁ := henv.transport hsim₁ hnr₁ hsub₁ (.refl _ _)
              have hjenv₁ := hjenv.transport hsim₁ hnr₁ hsub₁ (.refl _ _)
              have hslots₁ : SlotEnvRel Γ' (slots.erase s) φ₁ cellAddr cellClass locals :=
                hslots.erase_slot hsim hsim₁ hsub₁ (.refl _ _) hrsetEq
                  (fun s' cls' u' sv' hne hrs' hsv' l hl =>
                    ownedState_rset_live host₁ hrs'
                      (by rw [IxCC.Src.NatMap.get?_erase]; simp [hne, hsv']) hl)
              have hpost := ih (by simp only [Code.size] at hsz; omega) host₁
                (by simpa [eraseCode] using hscope) htyped' hcode' hlifted
                hok₁ hsim₁ hram₁ hcanonS₁ hflLoc henv₁ hvmAvoids hslots₁ hjenv₁ LoadedRel.nil hcont
              obtain ⟨haHeap, k, w, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
                hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
                hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩ := hpost
              refine ⟨haHeap, k, w, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
                hfir,
                by rw [eval_dropSlot, hsv, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok,
                    hevDrop, IxCC.Sem.Result.bind_ok]; exact hown,
                hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
                hok', hsim', hext', hvr', henc', hcan', hcanonS', hram',
                hnr₁.trans hnr2, hsub₁.trans hnr₁.1 hsub2⟩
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
              obtain ⟨pv, mv, hloc, hvr, henc, hcanSrc⟩ :=
                henv.availRel_of_ownedState host src nsrc vsrc hlu hax hvsrc
              obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hns.toEvalExpr hloc
              obtain ⟨hheap₁, pv₁, st₁, cellAddr₁, cellClass₁, heuPhys, hext₁, henc₁, hram₁⟩ :=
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
              have hok₁ : HeapOk H₁ := evalEnsureUnique_shape hok hevEU
              obtain ⟨hcanPv₁, hcanonS₁⟩ := canonicalCtors_ensureUnique hcanonS hcanSrc heuPhys
              have hnr₁ : HeapNoResurrect H H₁ := HeapNoResurrect.of_evalEnsureUnique hevEU
              have hsub₁ : AddrSubmap H φ φ₁ :=
                AddrSubmap.of_valRel_preserve hsim hsim₁ hnr₁ hvalPres
              have hvBound : ∀ l, v = .loc l → l < H₁.size := fun l hl => by
                rw [hl] at hvr₁
                obtain ⟨a, _, hφl⟩ := ValRel.loc_iff.mp hvr₁
                exact hsim₁.lt_size hφl
              have henv₁ := (henv.transport hsim₁ hnr₁ hsub₁ hext₁).bind_fresh (x := dst)
                hvBound hvr₁ henc₁ hcanPv₁
              have hvmAvoids₁ : VmAvoidsInlined ((dst, localName st0.nextLocal) :: vm) jenv :=
                hvmAvoids.cons_fresh hjenv.inlined_bound
              have hjenv₁ := ((hjenv.transport hsim₁ hnr₁ hsub₁ hext₁).extend_locals_fresh
                (mvNew := mvEU) (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
              have hslots₁ : SlotEnvRel Γ' slots φ₁ cellAddr₁ cellClass₁
                  ((localName st0.nextLocal, mvEU) :: locals) :=
                (hslots.transport_submap hsim hsim₁ hsub₁ hext₁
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
                hcode' hlifted hok₁ hsim₁ hram₁ hcanonS₁ hflLoc₁ henv₁ hvmAvoids₁ hslots₁ hjenv₁
                LoadedRel.nil hcont
              obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
                hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
                hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩ := hpost
              refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass', ?_, ?_,
                hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
                hok', hsim', hext₁.trans hext', hvr', henc', hcan', hcanonS', hram',
                hnr₁.trans hnr2, hsub₁.trans hnr₁.1 hsub2⟩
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
    have hflNeLoc : ∀ n, localName n ≠ flParamName := fun n he => by
      have hch := congrArg (fun s => s.toList.head?) he
      simp [localName, flParamName] at hch
    by_cases hIsProj : ∃ y key i, r = .proj y key i
    · obtain ⟨y, key, i, rfl⟩ := hIsProj
      have hnotCall : ∀ f as, IxCC.Fir.Rhs.proj y key i ≠ .call f as := fun _ _ h => by cases h
      have hbc : bindStep Γ x (.proj y key i) P.borrows P.uniqs P.source.ctors false .leaf = .ok Γ' :=
        (bindStepN_duns_of_not_call hnotCall).symm.trans hbs
      have hay : Γ.avail y = true := by
        simp only [bindStep, bindCtx] at hbc
        obtain ⟨⟨⟩, hneed, _⟩ := Aiur.except_bind_ok.mp hbc
        exact Ctx.need_avail hneed
      obtain ⟨vy, wy, hvy, hwy, hdenY⟩ := host.den y hay
      have hvmAvoids₁ : VmAvoidsInlined ((x, localName st0.nextLocal) :: vm) jenv :=
        hvmAvoids.cons_fresh hjenv.inlined_bound
      have hprojFallback : ∀ (ny : String),
          vm.lookup y = some ny →
          (do
            let nx ← freshLocal
            let ke ← codeE ⟨P.source⟩ fid ((x, nx) :: vm) jenv activeSlots
              (loaded.filter (·.1 != x)) c'
            return letE nx (projE ⟨P.source⟩ ny key i) ke) st0 = .ok (e, st1) →
          CodePost P allowUniqReset H external priv retUniq retDun ρf ρo Jf Jo
            (.bind x (.proj y key i) c') slots φ cellAddr cellClass heap mvRes after := by
        intro ny hlu hfb
        simp only [bind, StateT.bind, pure, StateT.pure] at hfb
        obtain ⟨⟨nx, stA⟩, hfresh, hrest1⟩ := Aiur.except_bind_ok.mp hfb
        obtain ⟨⟨ke, st'⟩, hcode', hdone⟩ := Aiur.except_bind_ok.mp hrest1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
        simp only [freshLocal, Except.ok.injEq, Prod.mk.injEq] at hfresh
        obtain ⟨rfl, rfl⟩ := hfresh
        simp only [letE, MutExpr.map, MutPattern.map] at hev
        cases hev with
        | @letValue _ _ _ _ _ _ midStore _ mvBind _ hreEv hpat hcont =>
          simp only [MutPattern.bindings, Option.some.injEq] at hpat
          subst hpat
          simp only [List.cons_append, List.nil_append] at hcont
          have hflLoc₁ : ((localName st0.nextLocal, mvBind) :: locals).find? (·.1 == flParamName) =
              some (flParamName, flPtr) := by
            simp [beq_false_of_ne (hflNeLoc st0.nextLocal), hflLoc]
          obtain ⟨pvy, mvy, hlocY, hvrY, hencY, _⟩ :=
            henv.availRel_of_ownedState host y ny vy hlu hay hvy
          rcases midStore with ⟨heap₁, ram₁⟩
          obtain ⟨hheap₁, hram₁, fields, fs, v₁, w₁, pv₁, hvyC, hfi, hwyC, hfsi, _, hvr₁, henc₁, hcan₁⟩ :=
            evalExpr_projE_backward sc rt hsim hram hcanonS hlocY hvrY hencY hdenY hreEv.toEvalExpr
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
          have henv₁ := henv.bind_fresh (x := x) hvBound hvr₁ henc₁ hcan₁
          have hjenv₁ := (hjenv.extend_locals_fresh (mvNew := mvBind)
            (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
          have hslots₁ : SlotEnvRel Γ' slots φ cellAddr cellClass
              ((localName st0.nextLocal, mvBind) :: locals) :=
            (hslots.transport_submap hsim hsim (.refl H φ) (.refl _ _)
              (fun s cls u hrs => hrsetEq ▸ hrs)
              (fun s cls u sv hrs hsv l hl => ownedState_rset_live host₁ hrs hsv hl)).extend_locals_nonSlot
              (fun s' => (slotName_ne_localName s' st0.nextLocal).symm)
          have hloaded₁ := ((hloaded.filter_ne x v₁).extend_locals_fresh (mvNew := mvBind)
            (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
          have hpost := ih (by simp only [Code.size] at hsz; omega) host₁ hscope' htyped'
            hcode' hlifted hok hsim hram hcanonS hflLoc₁ henv₁ hvmAvoids₁ hslots₁ hjenv₁ hloaded₁ hcont
          obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
            hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
            hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩ := hpost
          refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass', ?_, ?_,
            hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
            hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩
          · show IxCC.Fir.eval P.source k ρf Jf (.bind x (.proj y key i) (eraseCode c')) = .ok wRes
            rw [IxCC.Fir.eval_bindRhs P.source k ρf Jf x (.proj y key i) (eraseCode c') hnotCall,
              hfirRhs, IxCC.Sem.Result.bind_ok]
            exact hfir
          · rw [eval_bindRhs _ k ρo Jo H x (.proj y key i) c' hnotCall,
              show P.tables = { ctors := P.source.ctors, known := P.source.known } from rfl,
              hevRhs, IxCC.Sem.Result.bind_ok]
            exact hown
      simp only [codeE] at hcode
      cases hlook : lookupLoadedField loaded y key i with
      | some fnm =>
        -- Cache hit: read field directly from already-bound local `fnm`
        simp only [hlook, bind, StateT.bind, pure, StateT.pure] at hcode
        obtain ⟨⟨nx, stA⟩, hfresh, hrest1⟩ := Aiur.except_bind_ok.mp hcode
        obtain ⟨⟨ke, st'⟩, hcode', hdone⟩ := Aiur.except_bind_ok.mp hrest1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
        simp only [freshLocal, Except.ok.injEq, Prod.mk.injEq] at hfresh
        obtain ⟨rfl, rfl⟩ := hfresh
        unfold lookupLoadedField at hlook
        cases hfindL : loaded.find? (fun e => e.1 == y && e.2.1 == key) with
        | none => simp [hfindL] at hlook
        | some entryL =>
          rcases entryL with ⟨z', k', fNames⟩
          simp only [hfindL] at hlook
          have hpredL := List.find?_some hfindL
          simp only [Bool.and_eq_true, beq_iff_eq] at hpredL
          obtain ⟨hz', hk'⟩ := hpredL
          subst z'; subst k'
          have hmemL : (y, key, fNames) ∈ loaded := List.mem_of_find?_eq_some hfindL
          obtain ⟨hiF, hfnmEq⟩ := List.getElem?_eq_some_iff.mp hlook
          obtain ⟨_, l, rc, b, pvs, hltH, hgetY, hcl, hbKey, hbLen, hvrs, hcans, hfields⟩ :=
            hloaded y key fNames hmemL
          have hvyLoc : vy = .loc l := Option.some.inj (hvy.symm.trans hgetY)
          subst hvyLoc
          obtain ⟨mv, hlocFnm, hpv, hencI⟩ := hfields i hiF
          rw [hfnmEq] at hlocFnm
          simp only [letE, varE, MutExpr.map, MutPattern.map] at hev
          cases hev with
          | @letValue _ _ _ _ _ _ midStore _ mvBind _ hvEv hpat hcont =>
            simp only [MutPattern.bindings, Option.some.injEq] at hpat
            subst hpat
            simp only [List.cons_append, List.nil_append] at hcont
            obtain ⟨hmvEq, hmidEq⟩ := evalExpr_var_eq hvEv.toEvalExpr hlocFnm
            subst mvBind; subst hmidEq
            have hflLoc₁ : ((localName st0.nextLocal, mv) :: locals).find? (·.1 == flParamName) =
                some (flParamName, flPtr) := by
              simp [beq_false_of_ne (hflNeLoc st0.nextLocal), hflLoc]
            obtain ⟨ws, _, hlocAsCtor, hwyAsCtor, hforDen⟩ :=
              evalRhs_den_loc_asCtor (K := P.source.known) hcl hdenY
            have hiB : i < b.fields.length := hbLen.symm ▸ hiF
            let v₁ := b.fields[i]'hiB
            have hgetB : b.fields[i]? = some v₁ := List.getElem?_eq_getElem hiB
            obtain ⟨w₁, hgetW, _⟩ := hforDen.get hgetB
            have hvr₁ : ValRel φ v₁ (pvs[i]'hpv) := Forall₂_getElem? hvrs hiB
            have hcan₁ : PhysVal.canonicalCtor P.source.ctors (pvs[i]'hpv) :=
              hcans _ (List.getElem_mem hpv)
            have hfirRhs : IxCC.Fir.evalRhs P.source ρf (.proj y key i) = .ok w₁ := by
              simp [IxCC.Fir.evalRhs, hwy, hbKey ▸ hwyAsCtor, hgetW, IxCC.Sem.Result.ofOption]
            obtain ⟨v₁', H₁', owned₁', hevRhs, host₁, hreach₁, hpriv₁⟩ :=
              rhs_step_scalar hpins host hx hnotCall rfl hbc hfirRhs
            have hevEq : v₁' = v₁ ∧ H₁' = H := by
              rw [evalRhs_of_not_arr _ _ _ rfl] at hevRhs
              simp only [IxCC.Own.evalRhs, hvy, hbKey ▸ hlocAsCtor, hgetB, IxCC.Sem.Result.ofOption,
                IxCC.Sem.Result.map, IxCC.Sem.Result.bind_ok, ↓reduceIte,
                IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at hevRhs
              exact ⟨hevRhs.1.symm, hevRhs.2.symm⟩
            obtain ⟨hv1Eq, hH1Eq⟩ := hevEq
            subst v₁'; subst H₁'
            have hvBound : ∀ l', v₁ = .loc l' → l' < H.size := fun l' hl' => by
              rw [hl'] at hvr₁
              obtain ⟨a, _, hφl⟩ := ValRel.loc_iff.mp hvr₁
              exact hsim.lt_size hφl
            have henv₁ := henv.bind_fresh (x := x) hvBound hvr₁ hencI hcan₁
            have hjenv₁ := (hjenv.extend_locals_fresh (mvNew := mv)
              (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
            have hslots₁ : SlotEnvRel Γ' slots φ cellAddr cellClass
                ((localName st0.nextLocal, mv) :: locals) :=
              (hslots.transport_submap hsim hsim (.refl H φ) (.refl _ _)
                (fun s cls u hrs => hrsetEq ▸ hrs)
                (fun s cls u sv hrs hsv l' hl' => ownedState_rset_live host₁ hrs hsv hl')).extend_locals_nonSlot
                (fun s' => (slotName_ne_localName s' st0.nextLocal).symm)
            have hloaded₁ := ((hloaded.filter_ne x v₁).extend_locals_fresh (mvNew := mv)
              (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
            have hpost := ih (by simp only [Code.size] at hsz; omega) host₁ hscope' htyped'
              hcode' hlifted hok hsim hram hcanonS hflLoc₁ henv₁ hvmAvoids₁ hslots₁ hjenv₁ hloaded₁ hcont
            obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
              hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
              hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩ := hpost
            refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass', ?_, ?_,
              hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
              hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩
            · show IxCC.Fir.eval P.source k ρf Jf (.bind x (.proj y key i) (eraseCode c')) = .ok wRes
              rw [IxCC.Fir.eval_bindRhs P.source k ρf Jf x (.proj y key i) (eraseCode c') hnotCall,
                hfirRhs, IxCC.Sem.Result.bind_ok]
              exact hfir
            · rw [eval_bindRhs _ k ρo Jo H x (.proj y key i) c' hnotCall,
                show P.tables = { ctors := P.source.ctors, known := P.source.known } from rfl,
                hevRhs, IxCC.Sem.Result.bind_ok]
              exact hown
      | none =>
        simp only [hlook] at hcode
        cases hlu : vm.lookup y with
        | none => simp [hlu, liftExcept, throw, throwThe, MonadExceptOf.throw] at hcode
        | some ny =>
          simp only [hlu] at hcode
          cases hce : (⟨P.source⟩ : Cx).ctorEntry? key with
          | none =>
            simp only [hce] at hcode
            exact hprojFallback ny hlu hcode
          | some pair =>
            rcases pair with ⟨idx, entry⟩
            simp only [hce] at hcode
            by_cases hhoist : (x != y && P.source.known.natSucc != some key &&
                entry.arity > 0 && i < entry.arity && codeProjectsKeyBeforeMut y key c') = true
            · -- Hoisted unpack: single `.read`, bind all fields into `loaded'`, evaluate `ke`
              simp only [hhoist, ↓reduceIte, bind, StateT.bind, pure, StateT.pure] at hcode
              obtain ⟨⟨fNames, stF⟩, hfreshF, hrest1⟩ := Aiur.except_bind_ok.mp hcode
              obtain ⟨⟨nx, stA⟩, hfreshX, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
              obtain ⟨⟨ke, st'⟩, hcode', hdone⟩ := Aiur.except_bind_ok.mp hrest2
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
              obtain ⟨hfNamesEq, hstFEq⟩ := freshLocals_spec entry.arity st0 stF fNames hfreshF
              subst hstFEq
              simp only [freshLocal, Except.ok.injEq, Prod.mk.injEq] at hfreshX
              obtain ⟨rfl, rfl⟩ := hfreshX
              have hxy : x ≠ y := by
                simp only [Bool.and_eq_true, bne_iff_ne] at hhoist
                exact hhoist.1.1.1.1
              have hiAr : i < entry.arity := by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hhoist
                exact hhoist.1.2
              have hfLen : fNames.length = entry.arity := by simp [hfNamesEq]
              have hfNodup : fNames.Nodup := by
                rw [hfNamesEq]; exact range_localName_nodup st0.nextLocal entry.arity
              obtain ⟨pvy, mvy, hlocY, hvrY, hencY, _⟩ :=
                henv.availRel_of_ownedState host y ny vy hlu hay hvy
              rcases after with ⟨heapAfter, ramAfter⟩
              obtain ⟨l, rc, b, pvs, ws, fieldVals, extraLocals, hltH, hvyLoc, hcl, hbKey,
                hvyC, hwyC, hds, hbLen, hvrs, hcans, hfieldsEnc, hiFv, hluJ, hagreeExtra, hkeEv⟩ :=
                evalExprWith_projHoist_step (cx := ⟨P.source⟩) sc rt.ctorsSmall hce hiAr hfLen
                  hfNodup hsim hram hcanonS hlocY hvrY hencY hdenY hev
              have hiFn : i < fNames.length := hfLen.symm ▸ hiAr
              have hiB : i < b.fields.length := hbLen.symm ▸ hiFn
              have hiP : i < pvs.length := hvrs.length_eq ▸ hiB
              let v₁ := b.fields[i]'hiB
              let pv₁ := pvs[i]'hiP
              let mv₁ := fieldVals[i]'hiFv
              have hgetB : b.fields[i]? = some v₁ := List.getElem?_eq_getElem hiB
              obtain ⟨w₁, hgetW, _⟩ := hds.get hgetB
              have hvr₁ : ValRel φ v₁ pv₁ := Forall₂_getElem? hvrs hiB
              have henc₁ : EncVal P.source.ctors cellAddr cellClass pv₁ mv₁ :=
                Forall₂_getElem? hfieldsEnc hiP
              have hcan₁ : PhysVal.canonicalCtor P.source.ctors pv₁ :=
                hcans _ (List.getElem_mem hiP)
              have hfirRhs : IxCC.Fir.evalRhs P.source ρf (.proj y key i) = .ok w₁ := by
                simp [IxCC.Fir.evalRhs, hwy, hwyC, hgetW, IxCC.Sem.Result.ofOption]
              obtain ⟨v₁', H₁', owned₁', hevRhs, host₁, hreach₁, hpriv₁⟩ :=
                rhs_step_scalar hpins host hx hnotCall rfl hbc hfirRhs
              have hevEq : v₁' = v₁ ∧ H₁' = H := by
                rw [evalRhs_of_not_arr _ _ _ rfl] at hevRhs
                simp only [IxCC.Own.evalRhs, hvy, hvyC, hgetB, IxCC.Sem.Result.ofOption,
                  IxCC.Sem.Result.map, IxCC.Sem.Result.bind_ok, ↓reduceIte,
                  IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at hevRhs
                exact ⟨hevRhs.1.symm, hevRhs.2.symm⟩
              obtain ⟨hv1Eq, hH1Eq⟩ := hevEq
              subst v₁'; subst H₁'
              have hvBound : ∀ l', v₁ = .loc l' → l' < H.size := fun l' hl' => by
                rw [hl'] at hvr₁
                obtain ⟨a, _, hφl⟩ := ValRel.loc_iff.mp hvr₁
                exact hsim.lt_size hφl
              have hfNotLt : ∀ n < st0.nextLocal, localName n ∉ fNames := by
                intro n hn hmem
                rw [hfNamesEq, List.mem_map] at hmem
                obtain ⟨k, _, hEq⟩ := hmem
                have := localName_inj hEq
                omega
              have hagreeLt : ∀ n < st0.nextLocal,
                  (extraLocals ++ locals).find? (·.1 == localName n) =
                    locals.find? (·.1 == localName n) :=
                fun n hn => hagreeExtra (localName n) (hfNotLt n hn)
                  (by intro h; simp [localName] at h)
              have hagreeLt₁ : ∀ n < st0.nextLocal,
                  ((localName (st0.nextLocal + entry.arity), mv₁) :: (extraLocals ++ locals)).find?
                    (·.1 == localName n) = locals.find? (·.1 == localName n) := by
                intro n hn
                simp only [List.find?_cons,
                  beq_false_of_ne (localName_ne_of_lt (n := n) (m := st0.nextLocal + entry.arity) (by omega)).symm]
                exact hagreeLt n hn
              have hflNotF : flParamName ∉ fNames := by
                intro hmem
                rw [hfNamesEq, List.mem_map] at hmem
                obtain ⟨k, _, hEq⟩ := hmem
                exact hflNeLoc (st0.nextLocal + k) hEq
              have hflLoc₁ : ((localName (st0.nextLocal + entry.arity), mv₁) ::
                  (extraLocals ++ locals)).find? (·.1 == flParamName) =
                  some (flParamName, flPtr) := by
                simp only [List.find?_cons,
                  beq_false_of_ne (hflNeLoc (st0.nextLocal + entry.arity))]
                rw [hagreeExtra flParamName hflNotF (by intro h; simp [flParamName] at h)]
                exact hflLoc
              have henv₁ := ((henv.congr_locals hagreeLt).bump_nextL
                (Nat.le_add_right st0.nextLocal entry.arity)).bind_fresh (x := x)
                hvBound hvr₁ henc₁ hcan₁
              have hvmAvoidsH : VmAvoidsInlined
                  ((x, localName (st0.nextLocal + entry.arity)) :: vm) jenv :=
                hvmAvoids.cons_fresh
                  (hjenv.bump_nextL (Nat.le_add_right st0.nextLocal entry.arity)).inlined_bound
              have hjenv₁ := (hjenv.congr_locals fun j0 hj0 nm hnm => by
                obtain ⟨n, hn, rfl⟩ := hjenv.bound j0 hj0 nm hnm
                exact hagreeLt₁ n hn).bump_nextL (nextL' := st0.nextLocal + entry.arity + 1) (by omega)
              have hslots₁ : SlotEnvRel Γ' slots φ cellAddr cellClass
                  ((localName (st0.nextLocal + entry.arity), mv₁) :: (extraLocals ++ locals)) :=
                (hslots.transport_submap hsim hsim (.refl H φ) (.refl _ _)
                  (fun s cls u hrs => hrsetEq ▸ hrs)
                  (fun s cls u sv hrs hsv l' hl' => ownedState_rset_live host₁ hrs hsv hl')).congr_locals
                  (fun s => by
                    simp only [List.find?_cons,
                      beq_false_of_ne (slotName_ne_localName s (st0.nextLocal + entry.arity)).symm]
                    refine hagreeExtra (slotName s) ?_ (by intro h; simp [slotName] at h)
                    intro hmem
                    rw [hfNamesEq, List.mem_map] at hmem
                    obtain ⟨k, _, hEq⟩ := hmem
                    exact slotName_ne_localName s (st0.nextLocal + k) hEq.symm)
              have hloadedTail := ((hloaded.filter_ne x v₁).congr_locals hagreeLt₁).bump_nextL
                (nextL' := st0.nextLocal + entry.arity + 1) (by omega)
              have hloaded₁ : LoadedRel P.source.ctors H (st0.nextLocal + entry.arity + 1)
                  (ρo.insert x v₁) ((y, key, fNames) :: loaded.filter (·.1 != x))
                  φ cellAddr cellClass
                  ((localName (st0.nextLocal + entry.arity), mv₁) :: (extraLocals ++ locals)) := by
                refine LoadedRel.cons hloadedTail ?_ hltH
                  (by rw [IxCC.Src.NatMap.get?_insert_ne _ _ hxy.symm, hvy, hvyLoc])
                  hcl hbKey hbLen hvrs hcans ?_
                · intro fnm hfnm
                  rw [hfNamesEq, List.mem_map] at hfnm
                  obtain ⟨k, hk, rfl⟩ := hfnm
                  rw [List.mem_range] at hk
                  exact ⟨st0.nextLocal + k, by omega, rfl⟩
                · intro j hj
                  have hjAr : j < entry.arity := hfLen ▸ hj
                  have hfGet : fNames[j]'hj = localName (st0.nextLocal + j) := by
                    simp only [hfNamesEq, List.getElem_map, List.getElem_range]
                  have hneNx : localName (st0.nextLocal + entry.arity) ≠ fNames[j]'hj := by
                    rw [hfGet]
                    exact (localName_ne_of_lt (n := st0.nextLocal + j)
                      (m := st0.nextLocal + entry.arity) (by omega)).symm
                  obtain ⟨hjF, hluF⟩ := hluJ j hj
                  have hjP : j < pvs.length := by rw [← hvrs.length_eq, hbLen]; exact hj
                  refine ⟨fieldVals[j]'hjF, ?_, hjP, Forall₂_getElem? hfieldsEnc hjP⟩
                  simp only [List.find?_cons, beq_false_of_ne hneNx]
                  exact hluF
              have hpost := ih (by simp only [Code.size] at hsz; omega) host₁ hscope' htyped'
                hcode' hlifted hok hsim hram hcanonS hflLoc₁ henv₁ hvmAvoidsH hslots₁ hjenv₁
                hloaded₁ hkeEv
              obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
                hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
                hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩ := hpost
              refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass', ?_, ?_,
                hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
                hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩
              · show IxCC.Fir.eval P.source k ρf Jf (.bind x (.proj y key i) (eraseCode c')) = .ok wRes
                rw [IxCC.Fir.eval_bindRhs P.source k ρf Jf x (.proj y key i) (eraseCode c') hnotCall,
                  hfirRhs, IxCC.Sem.Result.bind_ok]
                exact hfir
              · rw [eval_bindRhs _ k ρo Jo H x (.proj y key i) c' hnotCall,
                  show P.tables = { ctors := P.source.ctors, known := P.source.known } from rfl,
                  hevRhs, IxCC.Sem.Result.bind_ok]
                exact hown
            · simp only [hhoist, Bool.false_eq_true, ↓reduceIte] at hcode
              exact hprojFallback ny hlu hcode
    have hnotProj : ∀ y key i, r ≠ .proj y key i := fun y key i h => hIsProj ⟨y, key, i, h⟩
    have hcodeNP : (do
        let re ← liftExcept (rhsE ⟨P.source⟩ vm r)
        let nx ← freshLocal
        let ke ← codeE ⟨P.source⟩ fid ((x, nx) :: vm) jenv activeSlots (bindLoaded x loaded r) c'
        return letE nx re ke) st0 = .ok (e, st1) := by
      cases r with
      | proj y key i => exact absurd rfl (hnotProj y key i)
      | call _ _ | arg _ | ctor _ _ => exact hcode
      | prim op _ => cases op <;> exact hcode
    simp only [bind, StateT.bind, pure, StateT.pure] at hcodeNP
    obtain ⟨⟨re, stR⟩, hreL, hrest1⟩ := Aiur.except_bind_ok.mp hcodeNP
    obtain ⟨hre, rfl⟩ := liftExcept_ok hreL
    obtain ⟨⟨nx, stA⟩, hfresh, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
    obtain ⟨⟨ke, st'⟩, hcode', hdone⟩ := Aiur.except_bind_ok.mp hrest2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
    simp only [freshLocal, Except.ok.injEq, Prod.mk.injEq] at hfresh
    obtain ⟨rfl, rfl⟩ := hfresh
    have hvmAvoids₁ : VmAvoidsInlined ((x, localName st0.nextLocal) :: vm) jenv :=
      hvmAvoids.cons_fresh hjenv.inlined_bound
    simp only [letE, MutExpr.map, MutPattern.map] at hev
    cases hev with
    | @letValue _ _ _ _ _ _ midStore _ mvBind _ hreEv hpat hcont =>
      simp only [MutPattern.bindings, Option.some.injEq] at hpat
      subst hpat
      simp only [List.cons_append, List.nil_append] at hcont
      have hflLoc₁ : ((localName st0.nextLocal, mvBind) :: locals).find? (·.1 == flParamName) =
          some (flParamName, flPtr) := by
        simp [beq_false_of_ne (hflNeLoc st0.nextLocal), hflLoc]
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
                  obtain ⟨rfl, vs', ws', pvs, hvs', hws', _, hvrs, hencs, hcans⟩ :=
                    evalArgs_argsE_backward host.den (henv.availRel_of_ownedState host) haes
                      havArgs (evalArgsWith_toEvalArgs haesEv)
                  rw [hvs, Option.some.injEq] at hvs'
                  subst hvs'
                  rw [hws, Option.some.injEq] at hws'
                  subst hws'
                  have hlenVs : vs.length = fd'.params.length :=
                    (hds.length.trans (firEvalArgs_length hws)).trans (beq_iff_eq.mp har)
                  rcases midStore with ⟨heap₁, ram₁⟩
                  obtain ⟨hheap₁, k₁, w₁, v₁, H₁, st₁, φ₁, fl₁, pv₁, cellAddr₁, cellClass₁,
                    hfirCall, hownCall, hd₁, hb₁, hreach₁, hpriv₁, hretNoPriv₁, hretU₁, hretD₁,
                    hok₁, hsim₁, hext₁, hvr₁, henc₁, hcan₁, hcanonS₁, hram₁, hnr₁, hsub₁⟩ :=
                    hfnInv.1 g fd' H st φ fl cellAddr cellClass
                      (holdRoots external (owned₁ ++ slotVals))
                      pre₂.localPriv vs ws pvs _ heap ram rfl rfl rfl hgLt hfd hlenVs
                      hok hsim hram hcanonS hds hvrs hencs hcans hbal_call hbrw huniq hdunCall
                      pre₂.localPriv_closed hprivArgs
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
                  have henv₁ := (henv.transport hsim₁ hnr₁ hsub₁ hext₁).bind_fresh (x := x)
                    hv₁Bound hvr₁ henc₁ hcan₁
                  have hjenv₁ := ((hjenv.transport hsim₁ hnr₁ hsub₁ hext₁).extend_locals_fresh
                    (mvNew := mvBind) (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
                  have hfinish : ∀ {Γnext : Ctx},
                      Γnext.rset = Γ.rset →
                      OwnedState (signatures P.source) H₁ external (live ++ [x]) Γnext
                        (ρf.insert x w₁) (ρo.insert x v₁) (v₁ :: owned₁) lex Δ Jf Jo
                        P.borrows P.uniqs retUniq P.source.ctors P.source.known priv slots slotVals
                        jUniqs allowUniqReset duns retDun jDuns →
                      checkCode Δ Γnext c' P.borrows P.uniqs retUniq P.source.ctors P.source.known
                        jUniqs allowUniqReset false duns retDun jDuns = .ok () →
                      CodePost P allowUniqReset H external priv retUniq retDun ρf ρo Jf Jo
                        (.bind x (.call g args) c') slots φ cellAddr cellClass heap mvRes after := by
                    intro Γnext hrsetNext host₁ htypedNext
                    have hslots₁ : SlotEnvRel Γnext slots φ₁ cellAddr₁ cellClass₁
                        ((localName st0.nextLocal, mvBind) :: locals) :=
                      (hslots.transport_submap hsim hsim₁ hsub₁ hext₁
                        (fun s cls u hrs => hrsetNext ▸ hrs)
                        (fun s cls u sv hrs hsv l hl => ownedState_rset_live host₁ hrs hsv hl)).extend_locals_nonSlot
                        (fun s' => (slotName_ne_localName s' st0.nextLocal).symm)
                    have hpost := ih (by simp only [Code.size] at hsz; omega) host₁ hscope' htypedNext
                      hcode' hlifted hok₁ hsim₁ hram₁ hcanonS₁ hflLoc₁ henv₁ hvmAvoids₁ hslots₁ hjenv₁
                      LoadedRel.nil hcont
                    obtain ⟨haHeap, k₂, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
                      hfir₂, hown₂, hden₂, hbal₂, hr2, hp2, hnp, hru, hrd,
                      hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩ := hpost
                    let k := max k₁ k₂
                    refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass', ?_, ?_,
                      hden₂, hbal₂, hreach₁.of_holdRoots.trans hr2,
                      (hpriv₁.mono fun _ h => Or.inl h).trans hp2, hnp, hru, hrd,
                      hok', hsim', hext₁.trans hext', hvr', henc', hcan', hcanonS', hram',
                      hnr₁.trans hnr2, hsub₁.trans hnr₁.1 hsub2⟩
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
        obtain ⟨hmidEq, v₁, w₁, pv₁, hvo, hwf, _, hvr₁, henc₁, hcan₁⟩ :=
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
        have henv₁ := henv.bind_fresh (x := x) hvBound hvr₁ henc₁ hcan₁
        have hjenv₁ := (hjenv.extend_locals_fresh (mvNew := mvBind)
          (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
        have hslots₁ : SlotEnvRel Γ' slots φ cellAddr cellClass
            ((localName st0.nextLocal, mvBind) :: locals) :=
          (hslots.transport_submap hsim hsim (.refl H φ) (.refl _ _)
            (fun s cls u hrs => hrsetEq ▸ hrs)
            (fun s cls u sv hrs hsv l hl => ownedState_rset_live host₁ hrs hsv hl)).extend_locals_nonSlot
            (fun s' => (slotName_ne_localName s' st0.nextLocal).symm)
        have hloaded₁ := ((hloaded.filter_ne x v₁).extend_locals_fresh (mvNew := mvBind)
          (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
        have hpost := ih (by simp only [Code.size] at hsz; omega) host₁ hscope' htyped'
          hcode' hlifted hok hsim hram hcanonS hflLoc₁ henv₁ hvmAvoids₁ hslots₁ hjenv₁ hloaded₁ hcont
        obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
          hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
          hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩ := hpost
        refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass', ?_, ?_,
          hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
          hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩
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
          by_cases hcond : (args.length == entry.arity && ctor.arity == entry.arity &&
              IxCC.Fir.CtorInfo.ofKey P.source.ctors ctor.key == some ctor) = true
          · simp only [hcond, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hre
            have hcond12 := (Bool.and_eq_true _ _).mp hcond
            have hcond1 := (Bool.and_eq_true _ _).mp hcond12.1
            have hArgsLen : args.length = entry.arity := beq_iff_eq.mp hcond1.1
            have hCtorArity : ctor.arity = entry.arity := beq_iff_eq.mp hcond1.2
            have hOfKey : IxCC.Fir.CtorInfo.ofKey P.source.ctors ctor.key = some ctor :=
              beq_iff_eq.mp hcond12.2
            have hNeArr : ctor.key ≠ .arr := by
              obtain ⟨hgetE, hkeyE⟩ := ctorEntry?_sound hce
              rw [← hkeyE]
              exact hnoArr entry (List.mem_of_getElem? hgetE)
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
                    have henc₁ : EncVal P.source.ctors cellAddr cellClass (.imm (.ctor0 ctor))
                        (.construct valEnumName "C0" [.field (idx : F)]) :=
                      .ctor0 hNeArr hce hAr0 hfl
                    have hcan₁ : PhysVal.canonicalCtor P.source.ctors (.imm (.ctor0 ctor)) :=
                      fun _ => hOfKey
                    have henv₁ := henv.bind_fresh (x := x) (v := .ctor0 ctor) (pv := .imm (.ctor0 ctor))
                      (fun _ h => by cases h) rfl henc₁ hcan₁
                    have hjenv₁ := (hjenv.extend_locals_fresh (mvNew := .construct valEnumName "C0" [.field (idx : F)])
                      (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
                    have hslots₁ : SlotEnvRel Γ' slots φ cellAddr cellClass ((localName st0.nextLocal,
                        .construct valEnumName "C0" [.field (idx : F)]) :: locals) :=
                      (hslots.transport_submap hsim hsim (.refl H φ) (.refl _ _)
                        (fun s cls u hrs => hrsetEq ▸ hrs)
                        (fun s cls u sv hrs hsv l hl => ownedState_rset_live host₁ hrs hsv hl)).extend_locals_nonSlot
                        (fun s' => (slotName_ne_localName s' st0.nextLocal).symm)
                    have hloaded₁ := ((hloaded.filter_ne x (.ctor0 ctor)).extend_locals_fresh
                      (mvNew := .construct valEnumName "C0" [.field (idx : F)])
                      (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
                    have hpost := ih (by simp only [Code.size] at hsz; omega) host₁ hscope' htyped'
                      hcode' hlifted hok hsim hram hcanonS hflLoc₁ henv₁ hvmAvoids₁ hslots₁ hjenv₁
                      hloaded₁ hcont
                    obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
                      hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
                      hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩ := hpost
                    refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass', ?_, ?_,
                      hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
                      hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩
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
              have hArityPos : entry.arity > 0 := by
                have : ctor.arity ≠ 0 := by simpa [beq_iff_eq] using harNe0
                omega
              have havArgs : ∀ y, IxCC.Fir.Arg.var y ∈ args → Γ.avail y = true := by
                simp only [bindStep, bindCtx, harNe0, Bool.false_eq_true, ↓reduceIte] at hbc
                obtain ⟨_, hta, _⟩ := Aiur.except_bind_ok.mp hbc
                exact (takeArgs_avail_rset hta).1
              let scC := sizeClassOfArity entry.arity
              simp only [valPtrOfE, MutExpr.map, varE, bodyArityE, litE,
                List.map_cons, List.map_nil] at hreEv
              cases hreEv with
              | construct hargsPtr =>
                cases hargsPtr with
                | cons hcallAlloc hnilPtr =>
                  cases hnilPtr
                  cases hcallAlloc with
                  | call hargsCall hfnAlloc _ =>
                    cases hargsCall with
                    | cons hflEv hargsCall1 =>
                      cases hargsCall1 with
                      | cons hbodyEv hargsCall2 =>
                        cases hargsCall2
                        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hflEv.toEvalExpr hflLoc
                        cases hbodyEv with
                        | construct hargsBody =>
                          cases hargsBody with
                          | cons hlitIdx hargsEv =>
                            obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv hlitIdx.toEvalExpr
                            obtain ⟨rfl, vs, ws, pvs, hvs, hws, hds, hvrs, hencs, hcans⟩ :=
                              evalArgs_argsE_backward host.den (henv.availRel_of_ownedState host) haes
                                havArgs (evalArgsWith_toEvalArgs hargsEv)
                            have hwsLen : ws.length = ctor.arity :=
                              (firEvalArgs_length hws).trans (hArgsLen.trans hCtorArity.symm)
                            have hvsLen : vs.length = ctor.arity := hds.length.trans hwsLen
                            have hpvsLen : pvs.length = entry.arity :=
                              hvrs.length_eq.symm.trans (hvsLen.trans hCtorArity)
                            have hfirRhs : IxCC.Fir.evalRhs P.source ρf (.ctor ctor args) =
                                .ok (.ctor ctor ws) := by
                              simp [IxCC.Fir.evalRhs, hws, hwsLen]
                            have hce' : ctorEntry? P.source.ctors ctor.key = some (idx, entry) := hce
                            have hfreshBody := BodyFreshForRam.of_ctor (st := st) (ram := ram)
                              (pb := { ctor, fields := pvs }) hNeArr hce' hArityPos hCtorArity rfl hpvsLen hencs
                            rcases midStore with ⟨heap₁, ram₁⟩
                            have hallocSpec := rt_alloc_cell_of_spec rt scC hfnAlloc hram hfreshBody
                            rcases hallocEq : st.allocCell { ctor, fields := pvs } with ⟨a, st₁⟩
                            simp only [hallocEq] at hallocSpec
                            obtain ⟨hheap₁, cellAddr₁, cellClass₁, hext₁, _, _, rfl, henc₁, _, _, hram₁⟩ :=
                              hallocSpec
                            subst hheap₁
                            obtain ⟨v₁', H₁', owned₁', hevRhs, host₁, hreach₁, hpriv₁⟩ :=
                              rhs_step_scalar hpins host hx hnotCall rfl hbc hfirRhs
                            have hevAllocEq : v₁' = (H.alloc .rc { ctor, fields := vs }).1 ∧
                                H₁' = (H.alloc .rc { ctor, fields := vs }).2 := by
                              rw [evalRhs_of_not_arr _ _ _ rfl] at hevRhs
                              simp only [IxCC.Own.evalRhs, hvs, hvsLen, hfl, Bool.false_eq_true,
                                ↓reduceIte, IxCC.Sem.Result.ok.injEq] at hevRhs
                              exact ⟨(congrArg Prod.fst hevRhs).symm, (congrArg Prod.snd hevRhs).symm⟩
                            obtain ⟨hv1Eq, hH1Eq⟩ := hevAllocEq
                            subst v₁'; subst H₁'
                            have hsimAlloc := simHeap_alloc hsim (b := { ctor, fields := vs })
                              (pb := { ctor, fields := pvs }) ⟨rfl, hvrs⟩
                            simp only [hallocEq] at hsimAlloc
                            obtain ⟨fl₁, hsim₁, hvr₁, hvalPres, _, _⟩ := hsimAlloc
                            have hok₁ : HeapOk (H.alloc .rc { ctor, fields := vs }).2 := by
                              have hvsBound : ∀ k, RVal.loc k ∈ vs → k < H.size := by
                                intro k hk
                                obtain ⟨idxK, hidxK, hgetK⟩ := List.mem_iff_getElem.mp hk
                                have hu : ValRel φ (.loc k) (pvs[idxK]'(hvrs.length_eq ▸ hidxK)) :=
                                  hgetK ▸ Forall₂_getElem? hvrs hidxK
                                obtain ⟨aK, _, hφK⟩ := ValRel.loc_iff.mp hu
                                exact hsim.lt_size hφK
                              exact IxCC.Own.Rc.heapOk_alloc hok ⟨hvsLen, hCtorArity ▸ hArityPos, hvsBound⟩
                            have hcanonS₁ : PhysState.canonicalCtors P.source.ctors st₁ :=
                              canonicalCtors_allocCell hcanonS (fun _ => hOfKey) hcans hallocEq
                            have hnr₁ : HeapNoResurrect H (H.alloc .rc { ctor, fields := vs }).2 :=
                              HeapNoResurrect.of_alloc H { ctor, fields := vs }
                            have hsub₁ : AddrSubmap H φ (Function.update φ H.size (some a)) :=
                              AddrSubmap.of_valRel_preserve hsim hsim₁ hnr₁ hvalPres
                            have hvBound : ∀ l, (H.alloc .rc { ctor, fields := vs }).1 = .loc l →
                                l < (H.alloc .rc { ctor, fields := vs }).2.size := fun l hl => by
                              rw [hl] at hvr₁
                              obtain ⟨a', _, hφl⟩ := ValRel.loc_iff.mp hvr₁
                              exact hsim₁.lt_size hφl
                            have henv₁ := (henv.transport hsim₁ hnr₁ hsub₁ hext₁).bind_fresh (x := x)
                              hvBound hvr₁ henc₁ trivial
                            have hjenv₁ := ((hjenv.transport hsim₁ hnr₁ hsub₁ hext₁).extend_locals_fresh
                              (mvNew := .construct valEnumName (valPtrCtorOf scC) [cellPtrOf scC cellAddr₁ a])
                              (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
                            have hslots₁ : SlotEnvRel Γ' slots (Function.update φ H.size (some a))
                                cellAddr₁ cellClass₁
                                ((localName st0.nextLocal,
                                  .construct valEnumName (valPtrCtorOf scC) [cellPtrOf scC cellAddr₁ a]) :: locals) :=
                              (hslots.transport_submap hsim hsim₁ hsub₁ hext₁
                                (fun s cls u hrs => hrsetEq ▸ hrs)
                                (fun s cls u sv hrs hsv l hl => ownedState_rset_live host₁ hrs hsv hl)).extend_locals_nonSlot
                                (fun s' => (slotName_ne_localName s' st0.nextLocal).symm)
                            have hloaded₁ := (((hloaded.of_alloc (bNew := { ctor, fields := vs })
                              hvalPres hext₁).filter_ne x
                              (H.alloc .rc { ctor, fields := vs }).1).extend_locals_fresh
                              (mvNew := .construct valEnumName (valPtrCtorOf scC) [cellPtrOf scC cellAddr₁ a])
                              (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
                            have hpost := ih (by simp only [Code.size] at hsz; omega) host₁ hscope' htyped'
                              hcode' hlifted hok₁ hsim₁ hram₁ hcanonS₁ hflLoc₁ henv₁ hvmAvoids₁ hslots₁
                              hjenv₁ hloaded₁ hcont
                            obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
                              hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
                              hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩ := hpost
                            refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass', ?_, ?_,
                              hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
                              hok', hsim', hext₁.trans hext', hvr', henc', hcan', hcanonS', hram',
                              hnr₁.trans hnr2, hsub₁.trans hnr₁.1 hsub2⟩
                            · show IxCC.Fir.eval P.source k ρf Jf (.bind x (.ctor ctor args) (eraseCode c')) = .ok wRes
                              rw [IxCC.Fir.eval_bindRhs P.source k ρf Jf x (.ctor ctor args) (eraseCode c') hnotCall,
                                hfirRhs, IxCC.Sem.Result.bind_ok]
                              exact hfir
                            · rw [eval_bindRhs _ k ρo Jo H x (.ctor ctor args) c' hnotCall,
                                show P.tables = { ctors := P.source.ctors, known := P.source.known } from rfl,
                                hevRhs, IxCC.Sem.Result.bind_ok]
                              exact hown
          · simp [hcond, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hre
      | proj y key i => exact absurd rfl (hnotProj y key i)
      | prim op args =>
        have hnotCall : ∀ f as, IxCC.Fir.Rhs.prim op args ≠ .call f as := fun _ _ h => by cases h
        have hbc : bindStep Γ x (.prim op args) P.borrows P.uniqs P.source.ctors false .leaf = .ok Γ' :=
          (bindStepN_duns_of_not_call hnotCall).symm.trans hbs
        simp only [rhsE] at hre
        have hsplit : (∃ aop, op = .arr aop) ∨ op.isArr = false := by
          cases op <;> simp [IxCC.Lam.Prim.isArr]
        rcases hsplit with ⟨aop, rfl⟩ | hnotArr
        · -- Array primitive `.prim (.arr aop) args`
          have hps : primStep Γ (primSig P.source.ctors (.arr aop) args.length false) x args = .ok Γ' := hbc
          obtain ⟨Γ₁, hneed, htake, _, _⟩ := primStep_ok hps
          have havArgs : ∀ y, IxCC.Fir.Arg.var y ∈ args → Γ.avail y = true :=
            fun y hm => Ctx.needArgs_avail hneed y hm
          have hsigArgs : (primSig P.source.ctors (.arr aop) args.length false).args = (arrSig aop).args :=
            primSig_arr_args P.source.ctors aop args.length
          rw [hsigArgs] at htake
          obtain ⟨vs0, hvs0⟩ := evalArgs_of_avail host.den havArgs
          obtain ⟨owned₁, _, hsameCons, _⟩ := takeConsumed_vals host.takeInv hvs0 htake
          have hbalCons : ∀ vs, IxCC.Own.evalArgs ρo args = some vs →
              Balance H (holdRoots external (owned₁ ++ slotVals))
                (consumedVals (arrSig aop).args vs) := by
            intro vs hvs
            have heq : vs = vs0 := Option.some.inj (hvs.symm.trans hvs0)
            subst heq
            apply IxCC.Own.Rc.balance_hold.mp
            refine SameRefs.balance ?_ host.counts
            intro k
            have h1 := hsameCons k
            simp only [refsIn_append] at h1 ⊢
            omega
          rcases midStore with ⟨heap₁, ram₁⟩
          obtain ⟨hheap₁, vs, ws, v₁, H₁, pv₁, st₁, φ₁, fl₁, cellAddr₁, cellClass₁,
              hvs, hws, hds, hevalArr, hsim₁, hext₁, hram₁, hvr₁, henc₁, hcan₁, hcanonS₁, hφSub⟩ :=
            evalExpr_arrPrimE_backward (cx := ⟨P.source⟩) sc rt hsim hok hram hcanonS
              host.den (henv.availRel_of_ownedState host) hflLoc hre havArgs hbalCons hreEv.toEvalExpr
          subst hheap₁
          obtain ⟨w₁, hfirArr⟩ := fir_evalArr_of_own_evalArr hds hevalArr
          have hfirRhs : IxCC.Fir.evalRhs P.source ρf (.prim (.arr aop) args) = .ok w₁ := by
            simp only [IxCC.Fir.evalRhs, hws, IxCC.Fir.primResult, IxCC.Fir.arrResult]
            cases IxCC.Fir.natArgs ws <;> exact hfirArr
          have hownRhs : IxCC.Own.Plain.evalRhs { ctors := P.source.ctors, known := P.source.known }
              ρo H (.prim (.arr aop) args) = .ok (v₁, H₁) := by
            simp [IxCC.Own.Plain.evalRhs, hvs, hevalArr]
          have hstep := IxCC.Own.Plain.arr_step host hx hps
          rcases hstep with hstuck | ⟨htrap, _⟩ | ⟨w', v', H', owned', hfir', hown', host₁, hreach₁, hpriv₁⟩
          · rw [hfirRhs] at hstuck; cases hstuck
          · rw [hfirRhs] at htrap; cases htrap
          · rw [hfirRhs, IxCC.Sem.Result.ok.injEq] at hfir'
            subst hfir'
            rw [hownRhs, IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at hown'
            obtain ⟨rfl, rfl⟩ := hown'
            have hok₁ : HeapOk H₁ :=
              (evalArr_shape (fun _ _ hlc => (IxCC.Fir.listCtors_spec hlc).2.1)
                hok (dens_bounded hds) hevalArr).1
            have hnr₁ : HeapNoResurrect H H₁ := HeapNoResurrect.of_evalArr hevalArr
            have hsub₁ : AddrSubmap H φ φ₁ := fun k a hlt hφ' => hφSub k a hlt hφ'
            have hvBound : ∀ l, v₁ = .loc l → l < H₁.size := fun l hl => by
              rw [hl] at hvr₁
              obtain ⟨a, _, hφl⟩ := ValRel.loc_iff.mp hvr₁
              exact hsim₁.lt_size hφl
            have henv₁ := (henv.transport hsim₁ hnr₁ hsub₁ hext₁).bind_fresh (x := x)
              hvBound hvr₁ henc₁ hcan₁
            have hjenv₁ := ((hjenv.transport hsim₁ hnr₁ hsub₁ hext₁).extend_locals_fresh
              (mvNew := mvBind) (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
            have hslots₁ : SlotEnvRel Γ' slots φ₁ cellAddr₁ cellClass₁
                ((localName st0.nextLocal, mvBind) :: locals) :=
              (hslots.transport_submap hsim hsim₁ hsub₁ hext₁
                (fun s cls u hrs => hrsetEq ▸ hrs)
                (fun s cls u sv hrs hsv l hl => ownedState_rset_live host₁ hrs hsv hl)).extend_locals_nonSlot
                (fun s' => (slotName_ne_localName s' st0.nextLocal).symm)
            have hpost := ih (by simp only [Code.size] at hsz; omega) host₁ hscope' htyped'
              hcode' hlifted hok₁ hsim₁ hram₁ hcanonS₁ hflLoc₁ henv₁ hvmAvoids₁ hslots₁ hjenv₁
              LoadedRel.nil hcont
            obtain ⟨haHeap, k, wRes, vr, H'', st', φ', fl', pvr, cellAddr', cellClass',
              hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
              hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩ := hpost
            refine ⟨haHeap, k, wRes, vr, H'', st', φ', fl', pvr, cellAddr', cellClass', ?_, ?_,
              hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
              hok', hsim', hext₁.trans hext', hvr', henc', hcan', hcanonS', hram',
              hnr₁.trans hnr2, hsub₁.trans hnr₁.1 hsub2⟩
            · show IxCC.Fir.eval P.source k ρf Jf (.bind x (.prim (.arr aop) args) (eraseCode c')) = .ok wRes
              rw [IxCC.Fir.eval_bindRhs P.source k ρf Jf x (.prim (.arr aop) args) (eraseCode c') hnotCall,
                hfirRhs, IxCC.Sem.Result.bind_ok]
              exact hfir
            · rw [eval_bindRhs _ k ρo Jo H x (.prim (.arr aop) args) c' hnotCall,
                show P.tables = { ctors := P.source.ctors, known := P.source.known } from rfl,
                hownRhs, IxCC.Sem.Result.bind_ok]
              exact hown
        · -- Scalar (`Nat` or Stage-W1 `Word`) primitive
          have havArgs : ∀ y, IxCC.Fir.Arg.var y ∈ args → Γ.avail y = true := by
            have hps := bindStep_prim_scalar hnotArr hbc
            obtain ⟨_, hneed, _, _, _⟩ := primStep_ok hps
            exact fun y hm => Ctx.needArgs_avail hneed y hm
          rcases midStore with ⟨heap₁, ram₁⟩
          obtain ⟨hheap₁, hram₁, v₁, w₁, hfirRhs, hevRhs₁, _, hvr₁, henc₁, hcan₁⟩ :=
            evalExpr_scalarPrimE_backward (cx := ⟨P.source⟩) sc rt hnoArr hnotArr
              host.den (henv.availRel_of_ownedState host) hre havArgs hreEv.toEvalExpr
          subst hheap₁; subst hram₁
          obtain ⟨v₁', H₁', owned₁', hevRhs, host₁, hreach₁, hpriv₁⟩ :=
            rhs_step_scalar hpins host hx hnotCall hnotArr hbc hfirRhs
          rw [hevRhs₁, IxCC.Sem.Result.ok.injEq, Prod.mk.injEq] at hevRhs
          obtain ⟨rfl, rfl⟩ := hevRhs
          have hvBound : ∀ l, v₁ = .loc l → l < H.size := fun l hl => by
            rw [hl] at hvr₁; simp [ValRel] at hvr₁
          have henv₁ := henv.bind_fresh (x := x) hvBound hvr₁ henc₁ hcan₁
          have hjenv₁ := (hjenv.extend_locals_fresh (mvNew := mvBind)
            (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
          have hslots₁ : SlotEnvRel Γ' slots φ cellAddr cellClass
              ((localName st0.nextLocal, mvBind) :: locals) :=
            (hslots.transport_submap hsim hsim (.refl H φ) (.refl _ _)
              (fun s cls u hrs => hrsetEq ▸ hrs)
              (fun s cls u sv hrs hsv l hl => ownedState_rset_live host₁ hrs hsv hl)).extend_locals_nonSlot
              (fun s' => (slotName_ne_localName s' st0.nextLocal).symm)
          have hldEq : bindLoaded x loaded (.prim op args) = loaded.filter (·.1 != x) := by
            cases op <;> simp [IxCC.Lam.Prim.isArr, bindLoaded] at hnotArr ⊢
          rw [hldEq] at hcode'
          have hloaded₁ := ((hloaded.filter_ne x v₁).extend_locals_fresh (mvNew := mvBind)
            (fun n hn => (localName_ne_of_lt hn).symm)).bump_nextL (Nat.le_succ _)
          have hpost := ih (by simp only [Code.size] at hsz; omega) host₁ hscope' htyped'
            hcode' hlifted hok hsim hram hcanonS hflLoc₁ henv₁ hvmAvoids₁ hslots₁ hjenv₁ hloaded₁ hcont
          obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
            hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
            hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩ := hpost
          refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass', ?_, ?_,
            hden, hbal, hreach₁.trans hr2, hpriv₁.trans hp2, hnp, hru, hrd,
            hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩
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
    have hliveTyped : ∀ nm ∈ liveNames vm jenv,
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
    have hliveBound : ∀ nm ∈ liveNames vm jenv, ∃ n < st0.nextLocal, nm = localName n := by
      intro nm hnm
      rw [mem_liveNames_iff] at hnm
      rcases hnm with hvm | hje
      · rw [List.mem_map] at hvm
        obtain ⟨p, hp, rfl⟩ := hvm
        exact henv.vmBound p hp
      · rw [List.mem_flatMap] at hje
        obtain ⟨j0, hj0, hnm0⟩ := hje
        exact hjenv.bound j0 hj0 nm hnm0
    have hwrap : ∀ {stK : LowerState} {jenv' : List JEntryL},
        c'.size + inlinedJWeight jenv' ({ id := j, charged := false, env := ρo, params := ps, body, isRec } :: Jo) ≤ fuel →
        st0.nextLocal ≤ stK.nextLocal →
        codeE ⟨P.source⟩ fid vm jenv' activeSlots loaded c' stK = .ok (e, st1) →
        VmAvoidsInlined vm jenv' →
        JEnvRel P.source prog fid H φ cellAddr cellClass stK.nextLocal locals jenv'
          ({ id := j, charged := false, env := ρf, params := ps, body := eraseCode body, isRec } :: Jf)
          ({ id := j, charged := false, env := ρo, params := ps, body, isRec } :: Jo) →
        CodePost P allowUniqReset H external priv retUniq retDun ρf ρo Jf Jo
          (.jp j ps captured isRec body c') slots φ cellAddr cellClass heap mvRes after := by
      intro stK jenv' hsz' hleK hcodeK hvmA' hjenv'
      have hpost := ih hsz' host₁ (by simpa [stackArities] using hc')
        htk hcodeK hlifted hok hsim hram hcanonS hflLoc (henv.bump_nextL hleK) hvmA' hslots
        hjenv' (hloaded.bump_nextL hleK) hev
      obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
        hfir, hown, hden, hbal, hr2, hp2, hnp, hru, hrd,
        hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩ := hpost
      refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass', ?_, ?_,
        hden, hbal, hr2, hp2, hnp, hru, hrd,
        hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩
      · show IxCC.Fir.eval P.source k ρf Jf (.jp j ps isRec (eraseCode body) (eraseCode c')) = .ok wRes
        rw [IxCC.Fir.eval_jp]; exact hfir
      · rw [eval_jp]; exact hown
    unfold codeE at hcode
    dsimp only at hcode
    by_cases hdead : (!isRec && (if isRec then 999 else countJmp j c') == 0) = true
    · -- Branch A: dead non-recursive JP
      simp only [hdead, ↓reduceIte] at hcode
      have hvmA₁ : VmAvoidsInlined vm (.dead j :: jenv) := fun ji hji => by
        rcases List.mem_cons.mp hji with rfl | hji'
        · trivial
        · exact hvmAvoids ji hji'
      exact hwrap (by simp only [Code.size, inlinedJWeight] at hsz ⊢; omega) (Nat.le_refl _)
        hcode hvmA₁ (.consDead rfl rfl hjenv)
    · simp only [hdead, Bool.false_eq_true, ↓reduceIte] at hcode
      set capNames := neededCapNames vm jenv ps j isRec body
      have hcapNodup : capNames.Nodup := nodup_neededCapNames vm jenv ps j isRec body
      have hcapBound : ∀ nm ∈ capNames, ∃ n < st0.nextLocal, nm = localName n :=
        fun nm hnm => hliveBound nm (neededCapNames_sub_liveNames hnm)
      have hcapTyped : ∀ nm ∈ capNames,
          ∃ mv, locals.find? (·.1 == nm) = some (nm, mv) ∧ mv.type = valTy :=
        fun nm hnm => hliveTyped nm (neededCapNames_sub_liveNames hnm)
      have hvmCap : ∀ p ∈ filterVm vm capNames, p.2 ∈ capNames :=
        fun p hp => (filterVm_mem hp).2.2
      have hjeCap : ∀ j' ∈ filterJenv jenv capNames, ∀ nm ∈ j'.capNames, nm ∈ capNames :=
        fun _ hj' _ hnm => filterJenv_cap_mem hj' hnm
      have henvF : EnvRel P.source.ctors H st0.nextLocal ρo (filterVm vm capNames)
          φ cellAddr cellClass locals := henv.of_filterVm capNames
      have hjenvF : JEnvRel P.source prog fid H φ cellAddr cellClass st0.nextLocal locals
          (filterJenv jenv capNames) Jf Jo := hjenv.of_filterJenv capNames
      have hvmAF : VmAvoidsInlined (filterVm vm capNames) (filterJenv jenv capNames) :=
        hvmAvoids.filter
      by_cases hinlCand : (!isRec && ((if isRec then 999 else countJmp j c') == 1 ||
          ((if isRec then 999 else countJmp j c') ≤ 2 && !codeHasJp body) ||
          (if isRec then 999 else countJmp j c') ≤ 4 && isTinyLeafCode 6 body)) = true
      · -- Branch B: non-recursive candidate for inlining (may still lift if `mutExprSize > sizeLimit`)
        have hnotRec : isRec = false := by
          have h1 := (Bool.and_eq_true _ _).mp hinlCand
          simpa using h1.1
        simp only [hinlCand, ↓reduceIte, bind, StateT.bind] at hcode
        obtain ⟨⟨paramNames, stP⟩, hfreshLoc, hrest1⟩ := Aiur.except_bind_ok.mp hcode
        obtain ⟨⟨bodyExpr, stB⟩, hcodeB, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
        obtain ⟨rfl, rfl⟩ := freshLocals_spec ps.length st0 stP paramNames hfreshLoc
        have hmonoB := codeE_state_mono ⟨P.source⟩ fid body
          (bindVm (filterVm vm capNames) ps
            ((List.range ps.length).map fun k => localName (st0.nextLocal + k)))
          (filterJenv jenv capNames) [] [] _ stB bodyExpr hcodeB
        by_cases hdoInl : ((if isRec then 999 else countJmp j c') == 1 ||
            mutExprSize bodyExpr ≤
              (if (if isRec then 999 else countJmp j c') ≤ 2 && !codeHasJp body then 80 else 64)) = true
        · -- Subbranch B1: inlined JP
          simp only [hdoInl, ↓reduceIte] at hrest2
          have hmonoK := codeE_state_mono ⟨P.source⟩ fid c' vm
            (.inlined j capNames
              ((List.range ps.length).map fun k => localName (st0.nextLocal + k)) bodyExpr :: jenv)
            activeSlots loaded stB st1 e hrest2
          have hstBIn : ∀ func ∈ stB.lifted, prog.findFunction? func.name = some (func.map Nat.cast) :=
            fun func hf' => hlifted func (hmonoK.1.subset hf')
          have hnextLe : st0.nextLocal ≤ stB.nextLocal := Nat.le_trans (Nat.le_add_right _ _) hmonoB.2.1
          have hvmA₁ : VmAvoidsInlined vm (.inlined j capNames
              ((List.range ps.length).map fun k => localName (st0.nextLocal + k)) bodyExpr :: jenv) := by
            intro ji hji
            rcases List.mem_cons.mp hji with rfl | hji'
            · intro p hp hmem
              obtain ⟨n, hn, hEq⟩ := henv.vmBound p hp
              rw [List.mem_map] at hmem
              obtain ⟨k, _, hEqK⟩ := hmem
              have := localName_inj (hEq.symm.trans hEqK.symm)
              omega
            · exact hvmAvoids ji hji'
          have hjenv₁ : JEnvRel P.source prog fid H φ cellAddr cellClass stB.nextLocal locals
              (.inlined j capNames
                ((List.range ps.length).map fun k => localName (st0.nextLocal + k)) bodyExpr :: jenv)
              ({ id := j, charged := false, env := ρf, params := ps, body := eraseCode body, isRec } :: Jf)
              ({ id := j, charged := false, env := ρo, params := ps, body, isRec } :: Jo) :=
            .consInlined rfl rfl hnotRec hnotRec hcapNodup hcapBound hvmCap hjeCap rfl rfl hcodeB
              hstBIn hmonoB.2.1 henvF.vmBound hvmAF hjenvF.bound henvF hcapTyped hjenvF
              (JEnvSub.filterJenv_self jenv capNames) (hjenv.bump_nextL hnextLe)
          exact hwrap (by simp only [Code.size, inlinedJWeight] at hsz ⊢; omega) hnextLe
            hrest2 hvmA₁ hjenv₁
        · -- Subbranch B2: lifted because `mutExprSize > 64`
          simp only [hdoInl, Bool.false_eq_true, ↓reduceIte, bind, StateT.bind] at hrest2
          obtain ⟨⟨uid, stU⟩, hfreshJp, hrest3⟩ := Aiur.except_bind_ok.mp hrest2
          obtain ⟨⟨⟨⟩, stE⟩, hemit, hcodeK⟩ := Aiur.except_bind_ok.mp hrest3
          simp only [freshJp, Except.ok.injEq, Prod.mk.injEq] at hfreshJp
          obtain ⟨rfl, rfl⟩ := hfreshJp
          simp only [emitLifted, Except.ok.injEq, Prod.mk.injEq] at hemit
          obtain ⟨_, rfl⟩ := hemit
          dsimp only at hcodeK
          let jpName := jpFunName fid stB.nextJp
          let ji : JEntryL := .lifted j jpName capNames ps.length
          let jpFn : MutFunction Nat := {
            name := jpName
            params := (flParamName, mutFreeListsTy) :: (capNames ++
              (List.range ps.length).map (fun k => localName (st0.nextLocal + k))).map (·, valTy)
            result := valTy
            body := bodyExpr
            isMutable := true
          }
          have hmonoK := codeE_state_mono ⟨P.source⟩ fid c' vm (ji :: jenv) activeSlots loaded
            { stB with nextJp := stB.nextJp + 1, lifted := stB.lifted ++ [jpFn] } st1 e hcodeK
          have hjpIn : jpFn ∈ st1.lifted :=
            hmonoK.1.subset (List.mem_append_right _ List.mem_cons_self)
          have hstBIn : ∀ func ∈ stB.lifted, prog.findFunction? func.name = some (func.map Nat.cast) :=
            fun func hf' => hlifted func (hmonoK.1.subset (List.mem_append_left _ hf'))
          have hnextLe : st0.nextLocal ≤ stB.nextLocal := Nat.le_trans (Nat.le_add_right _ _) hmonoB.2.1
          have hvmA₁ : VmAvoidsInlined vm (ji :: jenv) := fun ji' hji' => by
            rcases List.mem_cons.mp hji' with rfl | hji''
            · trivial
            · exact hvmAvoids ji' hji''
          have hjenv₁ : JEnvRel P.source prog fid H φ cellAddr cellClass stB.nextLocal locals (ji :: jenv)
              ({ id := j, charged := false, env := ρf, params := ps, body := eraseCode body, isRec } :: Jf)
              ({ id := j, charged := false, env := ρo, params := ps, body, isRec } :: Jo) :=
            .consLifted rfl rfl rfl hcapNodup hcapBound hvmCap hjeCap (hlifted jpFn hjpIn) rfl rfl
              (by simpa [hnotRec] using hcodeB) hstBIn hnextLe henvF.vmBound hvmAF hjenvF.bound
              henvF hcapTyped hjenvF (hjenv.bump_nextL hnextLe)
          exact hwrap (stK := { stB with nextJp := stB.nextJp + 1, lifted := stB.lifted ++ [jpFn] })
            (jenv' := ji :: jenv)
            (by dsimp only [ji]; simp only [Code.size, inlinedJWeight] at hsz ⊢; omega) hnextLe
            hcodeK hvmA₁ hjenv₁
      · -- Branch C: recursive or multi-use lifted JP
        simp only [hinlCand, Bool.false_eq_true, ↓reduceIte, bind, StateT.bind] at hcode
        obtain ⟨⟨uid, stU⟩, hfreshJp, hrest1⟩ := Aiur.except_bind_ok.mp hcode
        obtain ⟨⟨paramNames, stP⟩, hfreshLoc, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
        obtain ⟨⟨bodyExpr, stB⟩, hcodeB, hrest3⟩ := Aiur.except_bind_ok.mp hrest2
        obtain ⟨⟨⟨⟩, stE⟩, hemit, hcodeK⟩ := Aiur.except_bind_ok.mp hrest3
        simp only [freshJp, Except.ok.injEq, Prod.mk.injEq] at hfreshJp
        obtain ⟨rfl, rfl⟩ := hfreshJp
        obtain ⟨rfl, rfl⟩ := freshLocals_spec ps.length { st0 with nextJp := st0.nextJp + 1 } stP
          paramNames hfreshLoc
        simp only [emitLifted, Except.ok.injEq, Prod.mk.injEq] at hemit
        obtain ⟨_, rfl⟩ := hemit
        dsimp only at hcodeB hcodeK
        let ji : JEntryL := .lifted j (jpFunName fid st0.nextJp) capNames ps.length
        let jpFn : MutFunction Nat := {
          name := jpFunName fid st0.nextJp
          params := (flParamName, mutFreeListsTy) :: (capNames ++
            (List.range ps.length).map (fun k => localName (st0.nextLocal + k))).map (·, valTy)
          result := valTy
          body := bodyExpr
          isMutable := true
        }
        have hmonoB := codeE_state_mono ⟨P.source⟩ fid body
          (bindVm (filterVm vm capNames) ps
            ((List.range ps.length).map fun k => localName (st0.nextLocal + k)))
          (if isRec then ji :: filterJenv jenv capNames else filterJenv jenv capNames) [] [] _ stB bodyExpr hcodeB
        have hmonoK := codeE_state_mono ⟨P.source⟩ fid c' vm (ji :: jenv) activeSlots loaded
          { stB with lifted := stB.lifted ++ [jpFn] } st1 e hcodeK
        have hjpIn : jpFn ∈ st1.lifted :=
          hmonoK.1.subset (List.mem_append_right _ List.mem_cons_self)
        have hstBIn : ∀ func ∈ stB.lifted, prog.findFunction? func.name = some (func.map Nat.cast) :=
          fun func hf' => hlifted func (hmonoK.1.subset (List.mem_append_left _ hf'))
        have hnextLe : st0.nextLocal ≤ stB.nextLocal := Nat.le_trans (Nat.le_add_right _ _) hmonoB.2.1
        have hvmA₁ : VmAvoidsInlined vm (ji :: jenv) := fun ji' hji' => by
          rcases List.mem_cons.mp hji' with rfl | hji''
          · trivial
          · exact hvmAvoids ji' hji''
        have hjenv₁ : JEnvRel P.source prog fid H φ cellAddr cellClass stB.nextLocal locals (ji :: jenv)
            ({ id := j, charged := false, env := ρf, params := ps, body := eraseCode body, isRec } :: Jf)
            ({ id := j, charged := false, env := ρo, params := ps, body, isRec } :: Jo) :=
          .consLifted rfl rfl rfl hcapNodup hcapBound hvmCap hjeCap (hlifted jpFn hjpIn) rfl rfl
            hcodeB hstBIn hnextLe henvF.vmBound hvmAF hjenvF.bound henvF hcapTyped hjenvF
            (hjenv.bump_nextL hnextLe)
        exact hwrap (stK := { stB with lifted := stB.lifted ++ [jpFn] })
          (jenv' := ji :: jenv)
          (by dsimp only [ji]; simp only [Code.size, inlinedJWeight] at hsz ⊢; omega) hnextLe
          hcodeK hvmA₁ hjenv₁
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
    have havArgs : ∀ y, IxCC.Fir.Arg.var y ∈ args → Γ.avail y = true := by
      have h1' : (if (jUniqs.getD j []).isEmpty then Γ.takeArgs args
          else Γ.takeOwnedUniqueArgs [] (jUniqs.getD j []) args) = .ok Γ₁ := h1
      split at h1'
      · exact (takeArgs_avail_rset h1').1
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, hav⟩ := takeOwnedUniqueArgs_jmp_sem host h1
        exact hav
    rcases hjenv.lookup hl with hdead | hinl | hlift
    · -- Case 1: `.dead j` — unreachable because `codeE` throws
      simp only [codeE, hdead, liftExcept, throw, throwThe, MonadExceptOf.throw] at hcode
      cases hcode
    · -- Case 2: `.inlined j capNames paramNames bodyExpr`
      obtain ⟨capNames, paramNames, bodyExpr, eo', resto', vm_d, jenv_d, nextL_d, st1J, st2J,
        hfindJ, hlo', hefId, hnrO, hnrF, hpnJ, hn1J, hbcJ, hlftJ,
        hnextEnd, hvmB_d, hvmA_d, hjeB_d, henv_d, htailJ, hweight⟩ := hinl
      rw [hlo, Option.some.injEq, Prod.mk.injEq] at hlo'
      obtain ⟨rfl, rfl⟩ := hlo'
      simp only [codeE, hfindJ, bind, pure] at hcode
      by_cases har : (args.length == paramNames.length) = true
      · simp only [har, ↓reduceIte] at hcode
        obtain ⟨⟨argExprs, stA⟩, haesL, hdone⟩ := Aiur.except_bind_ok.mp hcode
        obtain ⟨haes, rfl⟩ := liftExcept_ok haesL
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
        have hpnLen : paramNames.length = eo.params.length := by simp [hpnJ]
        have hargsPns : args.length = paramNames.length := beq_iff_eq.mp har
        have hwsLen : ws.length = ef.params.length := by
          have h1' : ws.length = args.length := firEvalArgs_length hws
          have h2' : args.length = eo.params.length := hargsPns.trans hpnLen
          omega
        have hvsLen : vs.length = eo.params.length := by rw [hlen', hwsLen, hpar]
        obtain ⟨Δb, Γb, lexd, lexb, owned', hostB, htypedB, heraseB, hscopeB⟩ := hbodyFn hwsLen
        have hdisjVm : ∀ p ∈ vm, p.2 ∉ paramNames :=
          hvmAvoids (.inlined j capNames paramNames bodyExpr) (List.mem_of_find?_eq_some hfindJ)
        obtain ⟨vs', ws', pvs, argVals, hvs', hws', _, hvrs, hencs, hcans, hbodyEv⟩ :=
          evalExprWith_bindLets_backward host.den (henv.availRel_of_ownedState host)
            hargsPns haes havArgs hdisjVm hev
        rw [hvs, Option.some.injEq] at hvs'
        subst hvs'
        rw [hws, Option.some.injEq] at hws'
        subst hws'
        have hargLen : argVals.length = paramNames.length :=
          hencs.length_eq.symm.trans (hvrs.length_eq.symm.trans (hvsLen.trans hpnLen.symm))
        let bodyLocals := (paramNames.zip argVals).reverse ++ locals
        have hpnGe : ∀ nm ∈ paramNames, ∃ k < eo.params.length, nm = localName (nextL_d + k) := by
          intro nm hnm
          rw [hpnJ, List.mem_map] at hnm
          obtain ⟨k, hk, rfl⟩ := hnm
          exact ⟨k, List.mem_range.mp hk, rfl⟩
        have hzipNotMemOfLt : ∀ (n : Nat), n < nextL_d →
            ∀ q ∈ (paramNames.zip argVals).reverse, q.1 ≠ localName n := by
          intro n hn q hq heq
          have hqm : q.1 ∈ paramNames := (List.of_mem_zip (List.mem_reverse.mp hq)).1
          obtain ⟨k, _, hEqK⟩ := hpnGe q.1 hqm
          have := localName_inj (hEqK.symm.trans heq)
          omega
        have hflLocB : bodyLocals.find? (·.1 == flParamName) = some (flParamName, flPtr) := by
          rw [find?_append_of_not_mem]
          · exact hflLoc
          · intro q hq heq
            have hqm : q.1 ∈ paramNames := (List.of_mem_zip (List.mem_reverse.mp hq)).1
            obtain ⟨k, _, hEqK⟩ := hpnGe q.1 hqm
            have hch := congrArg (fun s => s.toList.head?) (hEqK.symm.trans heq)
            simp [localName, flParamName] at hch
        have hbodyAgreeLt : ∀ n < nextL_d,
            bodyLocals.find? (·.1 == localName n) = locals.find? (·.1 == localName n) :=
          fun n hn => find?_append_of_not_mem (hzipNotMemOfLt n hn)
        have hpnNodup : paramNames.Nodup := by
          rw [hpnJ]; exact range_localName_nodup nextL_d eo.params.length
        have hbodyPnAgree : ∀ (k : Nat) (hk : k < eo.params.length),
            bodyLocals.find? (·.1 == localName (nextL_d + k)) =
              some (localName (nextL_d + k), argVals[k]'(by omega)) := by
          intro k hk
          have hkP : k < paramNames.length := hpnLen ▸ hk
          have hlu := lookup_zip_reverse_append_getElem (rest := locals) hpnNodup hargLen k hkP
          have hgetK : paramNames[k]'hkP = localName (nextL_d + k) := by simp [hpnJ]
          simpa only [bodyLocals, hgetK] using hlu
        have henvB : EnvRel P.source.ctors H st1J.nextLocal
            (IxCC.Own.bindAll eo.env eo.params vs) (bindVm vm_d eo.params paramNames)
            φ cellAddr cellClass bodyLocals := by
          rw [hn1J, hpnJ]
          exact (henv_d.congr_locals hbodyAgreeLt).bind_params hsim hvsLen hvrs hencs hcans hbodyPnAgree
        have hjenvB : JEnvRel P.source prog fid H φ cellAddr cellClass st1J.nextLocal
            bodyLocals jenv_d restf resto := by
          rw [hn1J]
          exact (htailJ.congr_locals fun j0 hj0 nm hnm => by
            obtain ⟨n, hn, rfl⟩ := hjeB_d j0 hj0 nm hnm
            exact hbodyAgreeLt n hn).bump_nextL (Nat.le_add_right _ _)
        have hvmAvoidsB : VmAvoidsInlined (bindVm vm_d eo.params paramNames) jenv_d :=
          VmAvoidsInlined.bindVm_fresh hvmA_d htailJ.inlined_bound fun nm hnm => by
            obtain ⟨k, _, rfl⟩ := hpnGe nm hnm
            exact ⟨nextL_d + k, Nat.le_add_right _ _, rfl⟩
        have hostB' : OwnedState (signatures P.source) H external (lexd ++ ef.params) Γb
            (IxCC.Fir.bindAll ef.env ef.params ws) (IxCC.Own.bindAll eo.env eo.params vs)
            owned' lexb Δb restf resto P.borrows P.uniqs retUniq P.source.ctors P.source.known
            priv .leaf [] jUniqs allowUniqReset duns retDun jDuns := by
          simpa [IxCC.Fir.JEntry.after, JEntry.after, hnrF, hnrO] using hostB
        have hscopeB' : scopeOk (signatures P.source) (lexd ++ ef.params) (stackArities restf)
            (eraseCode eo.body) = true := by
          rw [heraseB]
          simpa [IxCC.Fir.JEntry.after, hnrF] using hscopeB
        have hszB : eo.body.size + inlinedJWeight jenv_d resto ≤ fuel := by
          simp only [Code.size] at hsz; omega
        have hpost := ih hszB hostB' hscopeB' htypedB hbcJ hlftJ
          hok hsim hram hcanonS hflLocB henvB hvmAvoidsB (SlotEnvRel.of_leaf hostB') hjenvB
          LoadedRel.nil hbodyEv
        obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
          hfirB, hownB, hden, hbal, hr2, hp2, hnp, hru, hrd,
          hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩ := hpost
        have hlo' : vs.length = eo.params.length := hvsLen
        cases hchF : ef.charged with
        | false =>
          have hchO : eo.charged = false := hch.trans hchF
          refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass', ?_, ?_,
            hden, hbal, hr2, hp2, hnp, hru, hrd,
            hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩
          · show IxCC.Fir.eval P.source k ρf Jf (.jmp j args) = .ok wRes
            rw [IxCC.Fir.eval_jmp_of P.source k ρf Jf hl hws]
            simp only [IxCC.Fir.jumpTo, IxCC.Fir.JEntry.after, hwsLen, hchF, hnrF,
              Bool.false_eq_true, ↓reduceIte]
            rwa [heraseB] at hfirB
          · rw [eval_jmp, hlo, hvs]
            simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, jumpTo, JEntry.after,
              hlo', hchO, hnrO, Bool.false_eq_true, ↓reduceIte]
            exact hownB
        | true =>
          have hchO : eo.charged = true := hch.trans hchF
          refine ⟨haHeap, k + 1, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass', ?_, ?_,
            hden, hbal, hr2, hp2, hnp, hru, hrd,
            hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩
          · show IxCC.Fir.eval P.source (k + 1) ρf Jf (.jmp j args) = .ok wRes
            rw [IxCC.Fir.eval_jmp_of P.source (k + 1) ρf Jf hl hws]
            simp only [IxCC.Fir.jumpTo, IxCC.Fir.JEntry.after, hwsLen, hchF, hnrF,
              Bool.false_eq_true, ↓reduceIte]
            rwa [heraseB] at hfirB
          · rw [eval_jmp, hlo, hvs]
            simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, jumpTo, JEntry.after,
              hlo', hchO, hnrO, Bool.false_eq_true, ↓reduceIte]
            exact hownB
      · simp only [har, throw, throwThe, MonadExceptOf.throw] at hcode
        cases hcode
    · -- Case 3: `.lifted j fnName capNames paramCount`
      obtain ⟨fnName, capNames, paramCount, eo', resto', vm_d, jenv_d, nextL_d,
        paramNames, bodyExpr, st1J, st2J,
        hfindJ, hlo', hidJ, hefId, hparamLen, hcapNodup, hcapBound, hvmCap_d, hjeCap_d,
        hfnJ, hpnJ, hn1J, hbcJ, hlftJ,
        hnextLe, hvmB_d, hvmA_d, hjeB_d, henv_d, hcapT, htailJ⟩ := hlift
      rw [hlo, Option.some.injEq, Prod.mk.injEq] at hlo'
      obtain ⟨rfl, rfl⟩ := hlo'
      simp only [codeE, hfindJ, bind, pure] at hcode
      by_cases har : (args.length == paramCount) = true
      · simp only [har, ↓reduceIte] at hcode
        obtain ⟨⟨argExprs, stA⟩, haesL, hdone⟩ := Aiur.except_bind_ok.mp hcode
        obtain ⟨haes, rfl⟩ := liftExcept_ok haesL
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
        have hwsLen : ws.length = ef.params.length := by
          have h1' : ws.length = args.length := firEvalArgs_length hws
          have h2' : args.length = eo.params.length := (beq_iff_eq.mp har).trans hparamLen
          omega
        obtain ⟨Δb, Γb, lexd, lexb, owned', hostB, htypedB, heraseB, hscopeB⟩ := hbodyFn hwsLen
        simp only [MutExpr.map, varE, List.map_cons, List.map_append] at hev
        cases hev with
        | call hargsEv hfnCall hfnInv =>
          cases hargsEv with
          | cons hflEv hrestEv =>
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hflEv.toEvalExpr hflLoc
            obtain ⟨capVals, argVals, midStore, rfl, hcapLen', hcapEv, hargEv⟩ :=
              evalArgsWith_append_inv hrestEv
            obtain ⟨rfl, hcapLen, hcapLookup⟩ := evalArgsWith_map_varE hcapEv
            obtain ⟨rfl, vs', ws', pvs, hvs', hws', _, hvrs, hencs, hcans⟩ :=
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
            let bodyLocals := (flParamName, flPtr) :: (capNames ++ paramNames).zip (capVals ++ argVals)
            have hpnNodup : paramNames.Nodup := by
              rw [hpnJ]; exact range_localName_nodup nextL_d eo.params.length
            have hdisj : ∀ nm ∈ capNames, nm ∉ paramNames := by
              intro nm hnm hpnM
              obtain ⟨n, hn, rfl⟩ := hcapBound nm hnm
              rw [hpnJ, List.mem_map] at hpnM
              obtain ⟨k, _, hEq⟩ := hpnM
              have := localName_inj hEq
              omega
            have hallNodup : (capNames ++ paramNames).Nodup :=
              List.nodup_append.mpr ⟨hcapNodup, hpnNodup, fun nm hnm b hb he => hdisj nm hnm (he ▸ hb)⟩
            have hneFlCap : ∀ nm ∈ capNames, flParamName ≠ nm := by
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
            have hbodyCapAgree : ∀ nm ∈ capNames,
                bodyLocals.find? (·.1 == nm) = locals.find? (·.1 == nm) := by
              intro nm hnm
              obtain ⟨idxC, hidxC, rfl⟩ := List.getElem_of_mem hnm
              obtain ⟨hvk, hlocC⟩ := hcapLookup idxC hidxC
              have hidxAll : idxC < (capNames ++ paramNames).length := by simp; omega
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
              have hkAll : capNames.length + k < (capNames ++ paramNames).length := by
                simp [hpnLen]; omega
              have hlu := lookup_zip_append_getElem (vs := capVals ++ argVals) (rest := []) hallNodup
                (by rw [List.length_append, List.length_append, hcapLen, hargLen]) (capNames.length + k) hkAll
              have hgetK : (capNames ++ paramNames)[capNames.length + k]'hkAll =
                  localName (nextL_d + k) := by
                rw [List.getElem_append_right (Nat.le_add_right _ _)]
                simp [hpnJ]
              have hgetV : (capVals ++ argVals)[capNames.length + k]'(by simp [hcapLen, hargLen, hpnLen]; omega) =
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
            have henv_d_body : EnvRel P.source.ctors H nextL_d eo.env vm_d φ cellAddr cellClass bodyLocals :=
              henv_d.congr_locals_of_mem fun p hp => hbodyCapAgree p.2 (hvmCap_d p hp)
            have henvB : EnvRel P.source.ctors H st1J.nextLocal
                (IxCC.Own.bindAll eo.env eo.params vs) (bindVm vm_d eo.params paramNames)
                φ cellAddr cellClass bodyLocals := by
              rw [hn1J, hpnJ]
              exact henv_d_body.bind_params hsim hvsLen hvrs hencs hcans hbodyPnAgree
            have htailBody : JEnvRel P.source prog fid H φ cellAddr cellClass nextL_d bodyLocals
                jenv_d restf resto :=
              htailJ.congr_locals fun j0 hj0 nm hnm => hbodyCapAgree nm (hjeCap_d j0 hj0 nm hnm)
            have hcapTBody : ∀ nm ∈ capNames,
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
              have hlen1 : (ef.after restf).length = (eo.after resto).length := hlenS hostB.stack
              have hlen2 : restf.length = resto.length := htailJ.length_eq
              cases hro : eo.isRec <;> cases hrf : ef.isRec
              · rfl
              · simp [IxCC.Fir.JEntry.after, JEntry.after, hro, hrf, hlen2] at hlen1
              · simp [IxCC.Fir.JEntry.after, JEntry.after, hro, hrf, hlen2] at hlen1
              · rfl
            have hjenvB : JEnvRel P.source prog fid H φ cellAddr cellClass st1J.nextLocal bodyLocals
                (if eo.isRec then .lifted j fnName capNames paramCount :: jenv_d else jenv_d)
                (ef.after restf) (eo.after resto) := by
              rw [hn1J]
              cases hrec : eo.isRec with
              | false =>
                have hrecF : ef.isRec = false := hisRecEq.symm.trans hrec
                simp only [IxCC.Fir.JEntry.after, JEntry.after, hrec, hrecF, Bool.false_eq_true, ↓reduceIte]
                exact htailBody.bump_nextL (Nat.le_add_right _ _)
              | true =>
                have hrecF : ef.isRec = true := hisRecEq.symm.trans hrec
                simp only [IxCC.Fir.JEntry.after, JEntry.after, hrec, hrecF, ↓reduceIte]
                exact .consLifted hidJ hefId hparamLen hcapNodup hcapBound hvmCap_d hjeCap_d
                  hfnJ hpnJ hn1J (by simpa [hrec] using hbcJ)
                  hlftJ (Nat.le_add_right _ _) hvmB_d hvmA_d hjeB_d henv_d_body hcapTBody
                  htailBody (htailBody.bump_nextL (Nat.le_add_right _ _))
            have hvmAvoidsB0 : VmAvoidsInlined (bindVm vm_d eo.params paramNames) jenv_d :=
              VmAvoidsInlined.bindVm_fresh hvmA_d htailJ.inlined_bound fun nm hnm => by
                rw [hpnJ, List.mem_map] at hnm
                obtain ⟨k, _, rfl⟩ := hnm
                exact ⟨nextL_d + k, Nat.le_add_right _ _, rfl⟩
            have hvmAvoidsB : VmAvoidsInlined (bindVm vm_d eo.params paramNames)
                (if eo.isRec then .lifted j fnName capNames paramCount :: jenv_d else jenv_d) := by
              cases eo.isRec with
              | false => exact hvmAvoidsB0
              | true =>
                intro ji' hji'
                rcases List.mem_cons.mp hji' with rfl | hji''
                · trivial
                · exact hvmAvoidsB0 ji' hji''
            have hpost := hfnInv.2 fid j fnName capNames paramCount ef restf eo resto
              vm_d jenv_d nextL_d paramNames bodyExpr st1J st2J H st φ fl cellAddr cellClass
              external priv retUniq retDun (lexd ++ ef.params) Γb Δb jUniqs jDuns owned' lexb
              capVals argVals vs ws heap ram
              rfl rfl rfl hcapLen hargLen hfnJ hn1J hbcJ hlftJ hostB htypedB heraseB hscopeB
              hok hsim hram hcanonS henvB hvmAvoidsB hjenvB
            obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
              hfirB, hownB, hden, hbal, hr2, hp2, hnp, hru, hrd,
              hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩ := hpost
            have hlo' : vs.length = eo.params.length := hvsLen
            cases hchF : ef.charged with
            | false =>
              have hchO : eo.charged = false := hch.trans hchF
              refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass', ?_, ?_,
                hden, hbal, hr2, hp2, hnp, hru, hrd,
                hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩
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
              refine ⟨haHeap, k + 1, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass', ?_, ?_,
                hden, hbal, hr2, hp2, hnp, hru, hrd,
                hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩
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
      obtain ⟨⟨arityNames, stAr⟩, hallocAr, hrest0⟩ := Aiur.except_bind_ok.mp hcode
      obtain ⟨⟨altExprs, stA⟩, haltsE, hrest1⟩ := Aiur.except_bind_ok.mp hrest0
      obtain ⟨⟨dExpr, stB⟩, hoptE, hdone⟩ := Aiur.except_bind_ok.mp hrest1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Aiur.except_pure_ok.mp hdone)
      obtain ⟨hlftAr, hleAr, _, harSpec⟩ :=
        allocArityLocals_spec (collectAltArities ⟨P.source⟩ alts) st0 stAr arityNames hallocAr
      have hmonoA := altsE_state_mono ⟨P.source⟩ fid alts vm jenv activeSlots loaded x arityNames
        stAr stA altExprs haltsE
      have hmonoO := optE_state_mono ⟨P.source⟩ fid d vm jenv activeSlots loaded
        stA stB dExpr hoptE
      have harityBase : ∀ a fNames, (a, fNames) ∈ arityNames →
          fNames.length = a ∧ fNames.Nodup ∧
          ∀ fnm ∈ fNames, ∃ n, st0.nextLocal ≤ n ∧ fnm = localName n := by
        intro a fNames hm
        obtain ⟨hlen, hnd, hfn⟩ := harSpec a fNames hm
        exact ⟨hlen, hnd, fun fnm hfnm => let ⟨n, hge, _, hEq⟩ := hfn fnm hfnm; ⟨n, hge, hEq⟩⟩
      obtain ⟨pvx, mvx, hlocX, hvrX, hencX, _⟩ :=
        henv.availRel_of_ownedState host x nx vx hlu hax hvx
      rcases after with ⟨heapAfter, ramAfter⟩
      obtain ⟨key, fields, fs, chosen, extraLocals, hvyC, hwyC, hchMatch, hagree', hunpacked, hevCh⟩ :=
        evalExprWith_caseE_dispatch (cx := ⟨P.source⟩) sc rt.ctorsSmall rt.ctorsNodup hnoArr
          harityBase hok hsim hram hcanonS hlocX hvrX hencX hdenX hev
      have hflLoc' : (extraLocals ++ locals).find? (·.1 == flParamName) = some (flParamName, flPtr) := by
        rw [hagree' flParamName (Or.inl rfl)]; exact hflLoc
      have henv' : EnvRel P.source.ctors H st0.nextLocal ρo vm φ cellAddr cellClass (extraLocals ++ locals) :=
        henv.congr_locals fun n hn => hagree' (localName n) (Or.inr (Or.inl ⟨n, hn, rfl⟩))
      have hslots' : SlotEnvRel Γ slots φ cellAddr cellClass (extraLocals ++ locals) :=
        hslots.congr_locals fun s => hagree' (slotName s) (Or.inr (Or.inr ⟨s, rfl⟩))
      have hjenv' : JEnvRel P.source prog fid H φ cellAddr cellClass st0.nextLocal
          (extraLocals ++ locals) jenv Jf Jo :=
        hjenv.congr_locals fun j0 hj0 nm hnm => by
          obtain ⟨n, hn, rfl⟩ := hjenv.bound j0 hj0 nm hnm
          exact hagree' (localName n) (Or.inr (Or.inl ⟨n, hn, rfl⟩))
      have hloaded' : LoadedRel P.source.ctors H st0.nextLocal ρo loaded φ cellAddr cellClass
          (extraLocals ++ locals) :=
        hloaded.congr_locals fun n hn => hagree' (localName n) (Or.inr (Or.inl ⟨n, hn, rfl⟩))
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
        have hle0Body : st0.nextLocal ≤ stBody0.nextLocal := Nat.le_trans hleAr hleBody
        have hlft' : ∀ func ∈ stBody1.lifted, prog.findFunction? func.name = some (func.map Nat.cast) :=
          fun func hf' => hlifted func ((hlftBody.trans hmonoO.1).subset hf')
        have hostB := host.setCtor hxLive hvx hvyC
        have hslotsB : SlotEnvRel (Γ.setCtor x key) slots φ cellAddr cellClass (extraLocals ++ locals) := hslots'
        have hloadedB : LoadedRel P.source.ctors H stBody0.nextLocal ρo
            (if P.source.known.natSucc == some key || P.source.known.natZero == some key then loaded
             else match (⟨P.source⟩ : Cx).ctorEntry? key with
               | some (_, entry) =>
                 if entry.arity > 0 then
                   match arityNames.lookup entry.arity with
                   | some fNames => (x, key, fNames) :: loaded
                   | none => loaded
                 else loaded
               | none => loaded) φ cellAddr cellClass (extraLocals ++ locals) := by
          by_cases hnat : (P.source.known.natSucc == some key || P.source.known.natZero == some key) = true
          · simp only [hnat, ↓reduceIte]
            exact hloaded'.bump_nextL hle0Body
          · simp only [hnat, Bool.false_eq_true, ↓reduceIte]
            have hnotOr : P.source.known.natSucc ≠ some key ∧ P.source.known.natZero ≠ some key := by
              simpa [Bool.or_eq_true] using hnat
            cases hce : (⟨P.source⟩ : Cx).ctorEntry? key with
            | none => exact hloaded'.bump_nextL hle0Body
            | some pairC =>
              rcases pairC with ⟨idxC, entryC⟩
              by_cases harPos : entryC.arity > 0
              · simp only [harPos, ↓reduceIte]
                cases hluAr : arityNames.lookup entryC.arity with
                | none => exact hloaded'.bump_nextL hle0Body
                | some fNames =>
                  obtain ⟨l, rc, b, pvs, hltH, hvxLoc, hcl, hbKey, hbLen, hvrs, hcans, hfields⟩ :=
                    hunpacked idxC entryC fNames hnotOr.1 hnotOr.2 hce harPos
                      (by rw [hfind]; simp) hluAr
                  obtain ⟨_, _, hfSpec⟩ := harSpec entryC.arity fNames (lookup_mem hluAr)
                  exact LoadedRel.cons (hloaded'.bump_nextL hle0Body)
                    (fun fnm hfnm => let ⟨n, _, hnLt, hEq⟩ := hfSpec fnm hfnm
                      ⟨n, Nat.lt_of_lt_of_le hnLt hleBody, hEq⟩)
                    hltH (hvxLoc ▸ hvx) hcl hbKey hbLen hvrs hcans hfields
              · simp only [harPos, ↓reduceIte]
                exact hloaded'.bump_nextL hle0Body
        have hpost := ih (by simp only [Code.size] at hsz; omega) hostB hscopeBody htypedBody
          hcodeBody hlft' hok hsim hram hcanonS hflLoc' (henv'.bump_nextL hle0Body) hvmAvoids hslotsB
          (hjenv'.bump_nextL hle0Body) hloadedB hevCh
        obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
          hfirB, hownB, hden, hbal, hr2, hp2, hnp, hru, hrd,
          hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩ := hpost
        refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass', ?_, ?_,
          hden, hbal, hr2, hp2, hnp, hru, hrd,
          hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩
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
          have hle0A : st0.nextLocal ≤ stA.nextLocal := Nat.le_trans hleAr hmonoA.2.1
          have htypedD : checkCode Δ Γ cd P.borrows P.uniqs retUniq P.source.ctors P.source.known
              jUniqs allowUniqReset false duns retDun jDuns = .ok () := by
            simpa [checkOpt] using hopt
          have hscopeD : scopeOk (signatures P.source) live (stackArities Jf) (eraseCode cd) = true := by
            simpa [eraseOpt, scopeOpt] using hscopeOpt
          have hpost := ih (by simp only [Code.size, Code.optSize] at hsz; omega) host hscopeD htypedD
            hcodeD hlifted hok hsim hram hcanonS hflLoc' (henv'.bump_nextL hle0A) hvmAvoids hslots'
            (hjenv'.bump_nextL hle0A) (hloaded'.bump_nextL hle0A) hevCh
          obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
            hfirD, hownD, hden, hbal, hr2, hp2, hnp, hru, hrd,
            hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩ := hpost
          refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass', ?_, ?_,
            hden, hbal, hr2, hp2, hnp, hru, hrd,
            hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩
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
      obtain ⟨hafter, v', w', pv, hevA', hfa', _, hvr, henc, hcan⟩ :=
        evalExpr_argE_backward host.den (henv.availRel_of_ownedState host) ha
          (takeArg_avail ht) hev.toEvalExpr
      rw [hevA, Option.some.injEq] at hevA'
      subst hevA'
      rw [hfa, Option.some.injEq] at hfa'
      subst hfa'
      subst hafter
      refine ⟨rfl, 0, w, v, H, st, φ, fl, pv, cellAddr, cellClass, ?_, ?_, hd,
        hs.balance (by simpa using host.counts),
        ReachablePreserved.refl H external, PrivPreserved.refl, ?_, ?_, ?_,
        hok, hsim, .refl _ _, hvr, henc, hcan, hcanonS, hram, .refl H, .refl H φ⟩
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
              obtain ⟨rfl, vs', ws', pvs, hvs', hws', _, hvrs, hencs, hcans⟩ :=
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
              obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
                hfirCall, hownCall, hden, hbal, hr2, hp2, hnp, hru, hrd,
                hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩ :=
                hfnInv.1 g fd' H st φ fl cellAddr cellClass external priv vs ws pvs _ heap ram
                  rfl rfl rfl hgLt hfd hlenVs hok hsim hram hcanonS hds hvrs hencs hcans
                  hbalT hbrw huniq hdunCall host.privClosed hprivArgs
              refine ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass', ?_, ?_,
                hden, hbal, hr2, hp2, hnp, fun h => hru (hretU h), fun h => hrd (hretD h),
                hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩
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
    (rt : RuntimeEnv P.source.ctors (Cx.listIndices ⟨P.source⟩) prog)
    (hnoArr : ∀ e ∈ P.source.ctors, e.key ≠ .arr)
    (hdom : contractProgramDomain P.source = true)
    (hpins : BoolPinsOk P.source)
    (fid : IxCC.Fir.FunId)
    {c : Code}
    {H : IxCC.Own.Heap false} {st : PhysState} {φ : Nat → Option Nat} {fl : FreeLists}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {external : Nat → Nat} {priv : Nat → Prop} {retUniq retDun : Bool}
    {live : List IxCC.Fir.Var} {Γ : Ctx} {Δ : JCtx} {jUniqs : JUniq} {jDuns : JDun}
    {ρf : IxCC.Fir.Env} {ρo : IxCC.Own.Env} {owned : List RVal}
    {slots : IxCC.Src.NatMap RVal} {slotVals : List RVal}
    {lex : Joins} {Jf : List IxCC.Fir.JEntry} {Jo : List JEntry}
    {vm : VarMap} {jenv : List JEntryL} {activeSlots : List (Nat × SizeClass)} {loaded : LoadedMap}
    {st0 st1 : LowerState} {e : MutExpr Nat}
    {locals : MutEnvironment F Nat} {heap : MutHeap F} {ram : MutRam F}
    {mvRes : MutSourceValue F} {after : MutStore F}
    (host : OwnedState (signatures P.source) H external live Γ ρf ρo owned lex Δ Jf Jo
      P.borrows P.uniqs retUniq P.source.ctors P.source.known priv slots slotVals
      jUniqs allowUniqReset duns retDun jDuns)
    (hscope : scopeOk (signatures P.source) live (stackArities Jf) (eraseCode c) = true)
    (htyped : checkCode Δ Γ c P.borrows P.uniqs retUniq P.source.ctors P.source.known
      jUniqs allowUniqReset false duns retDun jDuns = .ok ())
    (hcode : codeE ⟨P.source⟩ fid vm jenv activeSlots loaded c st0 = .ok (e, st1))
    (hlifted : ∀ func ∈ st1.lifted, prog.findFunction? func.name = some (func.map Nat.cast))
    (hok : HeapOk H)
    (hsim : SimHeap H st φ fl)
    (hram : RamRel P.source.ctors st cellAddr cellClass ram)
    (hcanonS : PhysState.canonicalCtors P.source.ctors st)
    (hflLoc : locals.find? (·.1 == flParamName) = some (flParamName, flPtr))
    (henv : EnvRel P.source.ctors H st0.nextLocal ρo vm φ cellAddr cellClass locals)
    (hvmAvoids : VmAvoidsInlined vm jenv)
    (hslots : SlotEnvRel Γ slots φ cellAddr cellClass locals)
    (hjenv : JEnvRel P.source prog fid H φ cellAddr cellClass st0.nextLocal locals jenv Jf Jo)
    (hloaded : LoadedRel P.source.ctors H st0.nextLocal ρo loaded φ cellAddr cellClass locals)
    (hev : EvalExprWith prog (FnInv P prog allowUniqReset duns) locals
      (e.map Nat.cast) (heap, ram) mvRes after) :
    CodePost P allowUniqReset H external priv retUniq retDun ρf ρo Jf Jo c slots
      φ cellAddr cellClass heap mvRes after :=
  evalCode_backward_aux sc rt hnoArr hdom hpins fid (c.size + inlinedJWeight jenv Jo) (Nat.le_refl _)
    host hscope htyped hcode hlifted hok hsim hram hcanonS hflLoc henv hvmAvoids hslots hjenv hloaded hev

/-! ### 4.5 `lowerOwnPlain` Function Lookup & Main Call-Level Backward Soundness -/

private theorem lowerOwnPlain_fun_spec
    {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    (hlow : lowerOwnPlain P = .ok prog)
    (htc : typecheck (prog.toField F) = .ok ())
    {g : IxCC.Fir.FunId} {fd : IxCC.Fir.Fun}
    (hgLt : g < P.source.size) (hfd : P.source.fun? g = some fd) :
    ∃ (body : Code) (bodyExpr : MutExpr Nat) (stF : LowerState),
      let paramNames := (List.range fd.params.length).map localName
      P.bodies.get? g = some body ∧
      codeE ⟨P.source⟩ g (bindVm [] (fd.params.map Prod.fst) paramNames) [] [] [] body
        { nextLocal := fd.params.length } = .ok (bodyExpr, stF) ∧
      (prog.toField F).findFunction? (funName g) = some (({
        name := funName g
        params := (flParamName, mutFreeListsTy) :: paramNames.map (·, valTy)
        result := valTy
        body := bodyExpr
        isMutable := true } : MutFunction Nat).map Nat.cast) ∧
      (∀ func ∈ stF.lifted, (prog.toField F).findFunction? func.name = some (func.map Nat.cast)) := by
  have hmemFL : (g, fd) ∈ P.source.funList :=
    List.mem_filterMap.mpr ⟨g, List.mem_range.mpr hgLt, by simp [hfd]⟩
  obtain ⟨body, grp, hbody, hgrpOk, hmemProg⟩ := lowerOwnPlain_fun_mem hlow hmemFL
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
    params := (flParamName, mutFreeListsTy) ::
      ((List.range fd.params.length).map localName).map (·, valTy)
    result := valTy
    body := bodyExpr
    isMutable := true
  }
  have hmemMain : mainFn ∈ prog.functions :=
    hmemProg mainFn (by simp [mainFn])
  refine ⟨body, bodyExpr, stF, hbody, by simpa using hcodeB, ?_, ?_⟩
  · exact findFunction?_toField_of_mem_typecheck htc hmemMain
  · intro func hf'
    exact findFunction?_toField_of_mem_typecheck htc
      (hmemProg func (List.mem_cons_of_mem _ hf'))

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
  have rt : RuntimeEnv P.source.ctors (Cx.listIndices ⟨P.source⟩) (prog.toField F) :=
    RuntimeEnv.of_lowerOwnPlain hlow htc
  have hnoArr : ∀ e ∈ P.source.ctors, e.key ≠ .arr := lowerOwnPlain_ctors_no_arr hlow
  refine evalFn_strong_ind (FnInv P (prog.toField F) allowUniqReset duns) ?_ hev
  intro fnName args' locals bodyExpr' before' result' after' hprep hbodyEv
  constructor
  · -- Case (1): User function `funName g`
    intro g fd H st φ fl cellAddr cellClass external priv vs ws pvs argVals heap ram
      hname hargs hbef hgLt hfd hlenVs hok hsim hram hcanonS
      hds hvrs hencs hcans hbal hbrw huniq hdun hprivC hprivArgs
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
      have henv := envRel_funEntry (ps := fd.params.map Prod.fst) hsim
        (by simpa using hlenVs) hvrs hencs hcans
      simp only [List.length_map] at henv
      have hpost := evalCode_backward sc rt hnoArr hdom hpins g host
        (by rw [herase]; exact hscopeBody) htyped hcodeB hlftG hok hsim hram hcanonS
        (by simp) henv (fun _ h => by cases h) (SlotEnvRel.of_leaf host) .nil LoadedRel.nil hbodyEv
      obtain ⟨haHeap, k, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass',
        hfirB, hownB, hden, hbal', hr2, hp2, hnp, hru, hrd,
        hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩ := hpost
      have hwsLen : ws.length = fd.params.length := hds.length.symm.trans hlenVs
      refine ⟨haHeap, k + 1, wRes, vr, H', st', φ', fl', pvr, cellAddr', cellClass', ?_, ?_,
        hden, hbal', hr2, hp2, hnp, hru, hrd,
        hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', hnr2, hsub2⟩
      · rw [IxCC.Fir.evalCall_eq, hfd]
        simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, IxCC.Fir.callFun,
          hwsLen, ↓reduceIte]
        rwa [herase] at hfirB
      · rw [evalCall_of (P := P) (k := k + 1) (H := H) hfd hbodyP]
        simp only [callFun, hlenVs, ↓reduceIte]
        exact hownB
    · obtain ⟨_, hfindNone, _, _, _⟩ := mapCase
      rw [hfindG] at hfindNone; cases hfindNone
  · -- Case (2): Lifted join-point function `fnNameJ`
    intro fid j fnNameJ capNames paramCount ef restf eo resto vm_d jenv_d nextL_d
      paramNames bodyExpr st1 st2
      H st φ fl cellAddr cellClass external priv retUniq retDun live Γb Δb jUniqs jDuns
      owned' lexb capVals argVals vs ws heap ram
      hname hargs hbef hcapLen hargLen hfnJ hn1J hbcJ hlftJ hostB htypedB heraseB hscopeB
      hok hsim hram hcanonS henvB hvmAvoidsB hjenvB
    subst hname; subst hargs; subst hbef
    rcases prepareCall_spec hprep with fnCase | mapCase
    · obtain ⟨func', hfind', _, _, rfl, rfl⟩ := fnCase
      rw [hfnJ, Option.some.injEq] at hfind'
      subst hfind'
      simp only [MutFunction.map, List.map_cons, List.map_map, Function.comp_def,
        List.map_id', List.zip_cons_cons] at hbodyEv
      exact evalCode_backward sc rt hnoArr hdom hpins fid hostB (by rw [heraseB]; exact hscopeB)
        htypedB hbcJ hlftJ hok hsim hram hcanonS (by simp) henvB hvmAvoidsB
        (SlotEnvRel.of_leaf hostB) hjenvB LoadedRel.nil hbodyEv
    · obtain ⟨_, hfindNone, _, _, _⟩ := mapCase
      rw [hfnJ] at hfindNone; cases hfindNone

/-- **Function-level backward soundness of `lowerOwnPlain`:**
Any succeeding `Aiur.Mutable.EvalFn` execution of a lowered function `funName g` from
well-typed, balanced arguments back-simulates BOTH `IxCC.Fir.evalCall` and
`IxCC.Own.Plain.evalCall` (with zero `.stuck` disjunct), preserving `HeapOk`, 3-bucket `SimHeap`,
`CellAddrExtends`, `RamRel`, `ValRel`, `EncVal`, `PhysState.canonicalCtors`, and heap balance. -/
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
    {H : IxCC.Own.Heap false} {st : PhysState} {φ : Nat → Option Nat} {fl : FreeLists}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    {external : Nat → Nat} {priv : Nat → Prop}
    {vs : List RVal} {ws : List IxCC.Fir.Val} {pvs : List PhysVal}
    {argVals : List (MutSourceValue F)}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} {result : MutSourceValue F}
    (hlenVs : vs.length = fd.params.length)
    (hok : HeapOk H)
    (hsim : SimHeap H st φ fl)
    (hram : RamRel P.source.ctors st cellAddr cellClass ram)
    (hcanonS : PhysState.canonicalCtors P.source.ctors st)
    (hds : IxCC.Sem.Forall2 (IxCC.Own.Proof.Den H) vs ws)
    (hvrs : List.Forall₂ (ValRel φ) vs pvs)
    (hencs : List.Forall₂ (EncVal P.source.ctors cellAddr cellClass) pvs argVals)
    (hcans : ∀ pv ∈ pvs, PhysVal.canonicalCtor P.source.ctors pv)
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
      (st' : PhysState) (φ' : Nat → Option Nat) (fl' : FreeLists) (pv : PhysVal)
      (cellAddr' : Nat → Nat) (cellClass' : Nat → SizeClass),
      IxCC.Fir.evalCall P.source k g ws = .ok w ∧
      IxCC.Own.Plain.evalCall P k g vs H = .ok (v, H') ∧
      IxCC.Own.Proof.Den H' v w ∧
      Balance H' external [v] ∧
      HeapOk H' ∧
      SimHeap H' st' φ' fl' ∧
      CellAddrExtends cellAddr cellClass cellAddr' cellClass' ∧
      ValRel φ' v pv ∧
      EncVal P.source.ctors cellAddr' cellClass' pv result ∧
      PhysVal.canonicalCtor P.source.ctors pv ∧
      PhysState.canonicalCtors P.source.ctors st' ∧
      RamRel P.source.ctors st' cellAddr' cellClass' ram' := by
  have hinv := lowerOwnPlain_fn_backward sc hdom hpins hbodies hlow htc hev
  obtain ⟨hheap, k, w, v, H', st', φ', fl', pv, cellAddr', cellClass',
      hfir, hown, hden, hbal', _, _, _, _, _, hok', hsim', hext', hvr', henc', hcan', hcanonS', hram', _, _⟩ :=
    hinv.1 g fd H st φ fl cellAddr cellClass external priv vs ws pvs argVals heap ram
      rfl rfl rfl hgLt hfd hlenVs hok hsim hram hcanonS hds hvrs hencs hcans
      hbal hbrw huniq hdun hprivC hprivArgs
  exact ⟨hheap, k, w, v, H', st', φ', fl', pv, cellAddr', cellClass',
    hfir, hown, hden, hbal', hok', hsim', hext', hvr', henc', hcan', hcanonS', hram'⟩

end CodeBackward

/-! ## 5. Entry-Point Backward Soundness and Goldilocks STARK Soundness -/

/-- Exact scalar decoding relation between a field output `r : F` returned by `entryE` (`main<i>`)
and the `IxCC.Fir.Val` produced by `IxCC.Fir.evalCall`:
- either a 63-bit natural literal `m < fieldEntryLimit` (`2 ^ 63`, packed from `Val::N(lo, hi)`
  via `p_field_of_u64`), or
- a 0-arity constructor `c` (`Val::C0(idx)`) recorded in `ctors` with `entry.arity = 0`. -/
def ScalarOutputMatch {F : Type} [NatCast F] (ctors : List IxCC.Lam.CtorInfo)
    (w : IxCC.Fir.Val) (r : F) : Prop :=
  (∃ m < fieldEntryLimit, w = .lit (.nat m) ∧ r = (m : F)) ∨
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

private theorem localName_ne_flParamName (j : Nat) :
    localName j ≠ flParamName := by
  intro h
  have hch := congrArg (fun s => s.toList.head?) h
  simp [localName, flParamName] at hch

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
        letE flParamName (.alloc freeListsInitE) (
          entryWrapArgs (List.range fd.params.length) (
            .matchValue
              (.call (funName exp)
                (varE flParamName :: (List.range fd.params.length).map fun j => varE (localName j)))
              [ (pValN (.bind "_rlo") (.bind "_rhi"),
                  .call "p_field_of_u64" [varE "_rlo", varE "_rhi"]),
                (pValC0 (.bind "_r"), varE "_r"),
                (.wildcard, trapFieldE "entry: non-scalar result") ])) ∧
      (prog.toField F).findFunction? (entryName i) = some (entryFn.map Nat.cast) := by
  obtain ⟨entryFn, hentryOk, hmem⟩ := lowerOwnPlain_entry_mem hlow hexp
  have hentryOk' := hentryOk
  unfold entryE at hentryOk'
  cases hfd : P.source.fun? exp with
  | none => simp [hfd, throw, throwThe, MonadExceptOf.throw] at hentryOk'
  | some fd =>
    simp only [hfd] at hentryOk'
    by_cases hlt : exp < P.source.size
    · simp only [hlt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hentryOk'
      subst hentryOk'
      exact ⟨fd, _, rfl, hentryOk, rfl, rfl, rfl,
        findFunction?_toField_of_mem_typecheck htc hmem⟩
    · simp only [hlt, ↓reduceIte, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at hentryOk'
      cases hentryOk'

private theorem evalExpr_entryWrapArgs_backward
    {prog : MutProgram F} {ctors : List IxCC.Lam.CtorInfo}
    {cellAddr : Nat → Nat} {cellClass : Nat → SizeClass}
    (hp : PrimSpec.HasPrims prog) (sc : PrimSpec.SmallCast F)
    {ns : List Nat} (hns : ∀ n ∈ ns, n < fieldEntryLimit)
    {body : MutExpr Nat} {res : MutSourceValue F}
    {heap heap' : MutHeap F} {ram ram' : MutRam F} :
    ∀ (k base : Nat) (locals : MutEnvironment F Nat),
      base + k ≤ ns.length →
      (∀ j (hj : j < ns.length), base ≤ j →
        locals.find? (·.1 == entryParamName j) =
          some (entryParamName j, .field ((ns[j]'hj : Nat) : F))) →
      EvalExpr prog locals ((entryWrapArgs (List.range' base k) body).map Nat.cast)
        (heap, ram) res (heap', ram') →
      ∃ (locals' : MutEnvironment F Nat) (argVals : List (MutSourceValue F)),
        argVals.length = k ∧
        locals'.find? (·.1 == flParamName) = locals.find? (·.1 == flParamName) ∧
        (∀ j < base, locals'.find? (·.1 == localName j) = locals.find? (·.1 == localName j)) ∧
        (∀ t (ht : t < argVals.length),
          locals'.find? (·.1 == localName (base + t)) =
            some (localName (base + t), argVals[t]'ht)) ∧
        List.Forall₂ (EncVal ctors cellAddr cellClass)
          (((ns.drop base).take k).map fun n => PhysVal.imm (.lit (.nat n))) argVals ∧
        EvalExpr prog locals' (body.map Nat.cast) (heap, ram) res (heap', ram') := by
  intro k
  induction k with
  | zero =>
    intro base locals _ _ hev
    exact ⟨locals, [], rfl, rfl, fun _ _ => rfl, (fun _ ht => by cases ht), .nil, hev⟩
  | succ k ih =>
    intro base locals hsub hloc hev
    simp only [List.range'_succ, entryWrapArgs, letE, valNE, varE, MutExpr.map, MutPattern.map,
      List.map_cons, List.map_nil] at hev
    cases hev with
    | letValue hcall hpat hletL =>
      obtain ⟨_, mid1, hvArg, hfn⟩ := evalExpr_call1_inv hcall
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvArg (hloc base (by omega) (Nat.le_refl _))
      have hnb : ns[base]'(by omega) < PrimSpec.castBound :=
        hns (ns[base]'(by omega)) (List.getElem_mem (by omega))
      obtain ⟨rfl, rfl, lo, hi, rfl, hU64⟩ := PrimSpec.p_u64_of_field_sound_eq hp sc hnb hfn
      simp only [MutPattern.bindings, MutPattern.bindingsList, bind, Option.bind, pure,
        List.cons_append, List.nil_append, Option.some.injEq] at hpat
      subst hpat
      cases hletL with
      | letValue hvalN hpatL hrest =>
        obtain ⟨vLo, vHi, _, hvLo, hvHi, rfl⟩ := evalExpr_construct2_inv hvalN
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLo rfl
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvHi rfl
        simp only [MutPattern.bindings, Option.some.injEq] at hpatL
        subst hpatL
        let mvBase : MutSourceValue F := .construct valEnumName "N" [.field lo, .field hi]
        let locals₁ : MutEnvironment F Nat :=
          (localName base, mvBase) :: ("_lo", .field lo) :: ("_hi", .field hi) :: locals
        have hloc₁ : ∀ j (hj : j < ns.length), base + 1 ≤ j →
            locals₁.find? (·.1 == entryParamName j) =
              some (entryParamName j, .field ((ns[j]'hj : Nat) : F)) := by
          intro j hj hge
          simp only [locals₁, List.find?_cons,
            beq_false_of_ne (localName_ne_entryParamName base j),
            beq_false_of_ne (underscore_ne_entryParamName (s := "_lo") rfl j),
            beq_false_of_ne (underscore_ne_entryParamName (s := "_hi") rfl j)]
          exact hloc j hj (by omega)
        obtain ⟨locals', argVals', hlen', hfl', hprev', hcurr', hencs', hevBody⟩ :=
          ih (base + 1) locals₁ (by omega) hloc₁ hrest
        have hflEq : locals'.find? (·.1 == flParamName) = locals.find? (·.1 == flParamName) := by
          rw [hfl']
          simp only [locals₁, List.find?_cons, beq_false_of_ne (localName_ne_flParamName base)]
          simp [flParamName]
        refine ⟨locals', mvBase :: argVals', by simp [hlen'], hflEq, ?_, ?_, ?_, hevBody⟩
        · intro j hj
          rw [hprev' j (by omega)]
          simp only [locals₁, List.find?_cons,
            beq_false_of_ne (localName_ne_of_lt hj).symm,
            beq_false_of_ne (underscore_ne_localName (s := "_lo") rfl j),
            beq_false_of_ne (underscore_ne_localName (s := "_hi") rfl j)]
        · intro t ht
          cases t with
          | zero =>
            simp only [Nat.add_zero]
            rw [hprev' base (by omega)]
            simp [locals₁]
          | succ t =>
            have hadd : base + (t + 1) = base + 1 + t := by omega
            have ht' : t < argVals'.length := by simp at ht; omega
            simpa [hadd] using hcurr' t ht'
        · have hdrop : ns.drop base = ns[base]'(by omega) :: ns.drop (base + 1) :=
            List.drop_eq_getElem_cons (by omega)
          rw [hdrop, List.take_succ_cons, List.map_cons]
          exact .cons (.nat hU64) hencs'

private theorem evalArgs_entry_locals
    {prog : MutProgram F} {locals : MutEnvironment F Nat}
    {argVals : List (MutSourceValue F)}
    (hloc : ∀ j (hj : j < argVals.length),
      locals.find? (·.1 == localName j) = some (localName j, argVals[j]'hj)) :
    ∀ (k base : Nat) {s s' : MutStore F} {vs : List (MutSourceValue F)},
      base + k ≤ argVals.length →
      EvalArgs prog locals
        (((List.range' base k).map fun j => varE (localName j)).map (MutExpr.map Nat.cast))
        s vs s' →
      s' = s ∧ vs = (argVals.drop base).take k := by
  intro k
  induction k with
  | zero =>
    intro base s s' vs _ hev
    cases hev
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro base s s' vs hsub hev
    simp only [List.range'_succ, List.map_cons, varE, MutExpr.map] at hev
    cases hev with
    | cons hhead htail =>
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hhead (hloc base (by omega))
      obtain ⟨rfl, rfl⟩ := ih (base + 1) (by omega) htail
      refine ⟨rfl, ?_⟩
      have hdrop : argVals.drop base = argVals[base]'(by omega) :: argVals.drop (base + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hdrop]
      rfl

private theorem litArgs_valRel (ns : List Nat) :
    List.Forall₂ (ValRel (fun _ => none)) (IxCC.Own.Plain.litArgs ns)
      (ns.map fun n => PhysVal.imm (.lit (.nat n))) := by
  induction ns with
  | nil => exact .nil
  | cons n ns ih => exact .cons rfl ih

private theorem litArgs_canonicalCtor (ctors : List IxCC.Lam.CtorInfo) (ns : List Nat) :
    ∀ pv ∈ ns.map (fun n => PhysVal.imm (.lit (.nat n))), PhysVal.canonicalCtor ctors pv := by
  intro pv hpv
  rw [List.mem_map] at hpv
  obtain ⟨_, _, rfl⟩ := hpv
  trivial

/-- **Entry-point backward soundness of `compileFirToMutable`:**
Any succeeding `Aiur.Mutable.EvalFn` execution of a compiled entry point `main<i>` on 63-bit
natural inputs `ns` (`< fieldEntryLimit = 2 ^ 63`) starting from empty heap and RAM `([], [])`
leaves `heap = []` and back-simulates BOTH `IxCC.Fir.evalCall` on the **original** `fir`
(composing through certified `Pass.dcePurePrimFir_evalCall_eq`) and `IxCC.Own.Plain.evalCall`
(with zero `.stuck` disjunct), matching the decoded scalar result via `ScalarOutputMatch`. -/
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
    (hns : ∀ n ∈ ns, n < fieldEntryLimit)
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
  let fir' := starkFirOpt fir
  have hexp' : fir'.exports[i]? = some exp := by
    simpa [fir', starkFirOpt_exports] using hexp
  have hexpLt' : exp < fir'.size := by
    simpa [fir', starkFirOpt_size] using hexpLt
  have hp : PrimSpec.HasPrims (prog.toField F) := lowerOwnPlain_hasPrims hlow htc
  have hcontract := IxCC.Own.Plain.checkOwnedJ_contract hchk
  obtain ⟨hdom, hboolPins, hbrwV, huniqV, _, hbodies⟩ :=
    IxCC.Own.Plain.checkContractOwnedJ_parts hcontract
  have hpins : BoolPinsOk fir' := IxCC.Own.Plain.checkBoolPins_sound hboolPins
  have hexpMem : exp ∈ fir'.exports := List.mem_of_getElem? hexp'
  have hbrwAll := IxCC.Own.Plain.borrowsValid_export hbrwV hexpMem
  have huniqAll := IxCC.Own.Plain.uniqsValid_export huniqV hexpMem
  let sigs := IxCC.Own.Plain.ownSigs fir' P.bodies P.borrows P.uniqs false
  have hdunAll := IxCC.Own.Plain.zipAnd_all_false_left _ (sigs.duns.getD exp ([], false)).1 huniqAll
  obtain ⟨fd, entryFn, hfd, _, _, hparamsEq, hbodyEq, hfindEntry⟩ :=
    lowerOwnPlain_entry_spec (F := F) hlow htc (by rw [hPsrc]; exact hexp')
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
      simp only [letE, freeListsInitE, optNoneOfE,
        MutExpr.map, MutPattern.map, List.map_cons, List.map_nil] at hbodyEv
      cases hbodyEv with
      | letValue halloc hpat hwrap =>
        obtain ⟨vFl, hMid0, rMid0, hvFl, hmvFl, hsMid0⟩ := evalExpr_alloc_inv halloc
        cases hvFl with
        | tuple hflItems =>
          cases hflItems with
          | cons hS hfl1 =>
            cases hfl1 with
            | cons hM hfl2 =>
              cases hfl2 with
              | cons hL hflNil =>
                cases hflNil
                obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv hS
                obtain ⟨rfl, rfl⟩ := evalExpr_construct0_inv hM
                obtain ⟨rfl, hstL⟩ := evalExpr_construct0_inv hL
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hstL
                simp only [MutPattern.bindings, Option.some.injEq] at hpat
                subst hpat
                subst hmvFl
                subst hsMid0
                simp only [MutValue.type, optCellEnumNameOf, List.map_cons, List.map_nil,
                  List.length_nil, List.nil_append, List.cons_append] at hwrap
                have hflValEq : (MutValue.mutPtr
                    (MutTy.tuple [MutTy.enum optCellSEnumName, MutTy.enum optCellMEnumName,
                      MutTy.enum optCellLEnumName]) 0 : MutSourceValue F) = flPtr := rfl
                have hflInitEq : (MutValue.tuple
                    [.construct optCellSEnumName "None" [],
                     .construct optCellMEnumName "None" [],
                     .construct optCellLEnumName "None" []] : MutSourceValue F) =
                    encFreeLists (fun _ => 0) PhysState.empty := rfl
                rw [hflValEq, hflInitEq] at hwrap
                have hrangeEq : List.range fd.params.length = List.range' 0 fd.params.length :=
                  List.range_eq_range'
                rw [hrangeEq] at hwrap
                obtain ⟨locals', argVals, hargLen, hflLoc', _, hargLoc, hencs, hmatch⟩ :=
                  evalExpr_entryWrapArgs_backward (ctors := P.source.ctors)
                    (cellAddr := fun _ => 0) (cellClass := fun _ => .small)
                    hp sc hns fd.params.length 0 _ (by omega) (fun j hj _ => by
                      simp only [List.find?_cons, beq_false_of_ne (flParamName_ne_entryParamName j)]
                      have hlu := lookup_zip_append_getElem
                        (vs := ns.map fun (n : Nat) => (MutValue.field (n : F) : MutSourceValue F))
                        (rest := [])
                        (entryParamName_nodup fd.params.length)
                        (by simp [hnsLen]) j (by simp [← hnsLen, hj])
                      rw [← hrangeEq]
                      simpa using hlu) hwrap
                have hflLoc'' : locals'.find? (·.1 == flParamName) = some (flParamName, flPtr) := by
                  rw [hflLoc']; simp
                have htakeNs : (ns.drop 0).take fd.params.length = ns := by simp [hnsLen]
                rw [htakeNs] at hencs
                simp only [MutExpr.map, MutPattern.map, pValN, pValC0, varE, List.map_cons,
                  List.map_nil] at hmatch
                cases hmatch with
                | @matchValue _ _ _ _ midStore _ _ _ _ _ hcall hsel hbr =>
                  rcases midStore with ⟨heapMid, ramMid⟩
                  cases hcall with
                  | call hargsCall hfnCall =>
                    cases hargsCall with
                    | cons hflArg hnumArgs =>
                      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hflArg hflLoc''
                      obtain ⟨hsEq, hnumVals⟩ := evalArgs_entry_locals (argVals := argVals)
                        (fun j hj => by simpa using hargLoc j hj)
                        fd.params.length 0 (by omega) hnumArgs
                      have htakeArgs : (argVals.drop 0).take fd.params.length = argVals := by
                        simp [hargLen]
                      rw [hsEq, hnumVals, htakeArgs] at hfnCall
                      have hram0 : RamRel P.source.ctors PhysState.empty (fun _ => 0) (fun _ => .small)
                          [encFreeLists (F := F) (fun _ => 0) PhysState.empty] :=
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
                      obtain ⟨hheapMid, k, w, rv, H', st', φ', fl', pv, cellAddr', cellClass',
                          hfirCall', hownCall, hden, _, _, _, _, hvr, henc, _, _, _⟩ :=
                        lowerOwnPlain_call_backward (F := F) sc
                          (allowUniqReset := !mapHasEnsureUnique P.bodies) (duns := sigs.duns)
                          (by rw [hPsrc]; exact hdom)
                          (by rw [hPsrc]; exact hpins)
                          (by rw [hPsrc]; exact hbodies)
                          hlow htc
                          (by rw [hPsrc]; exact hexpLt')
                          (by rw [hPsrc]; exact hfd)
                          hlenLit IxCC.Own.Rc.heapOk_empty SimHeap.empty hram0
                          (canonicalCtors_empty P.source.ctors)
                          (IxCC.Own.Plain.dens_lits {} ns)
                          (litArgs_valRel ns) hencs (litArgs_canonicalCtor P.source.ctors ns)
                          hbal0 hbrw0 huniq0 hdun0
                          (IsoClosed.empty {})
                          (fun _ h => False.elim h)
                          hfnCall
                      rw [hPsrc] at hfirCall' henc
                      have hfirCall : IxCC.Fir.evalCall fir k exp (IxCC.Fir.litArgs ns) = .ok w := by
                        rw [starkFirOpt_evalCall_eq] at hfirCall'
                        exact hfirCall'
                      rw [starkFirOpt_ctors] at henc
                      cases henc with
                      | @nat m lo hi hU64 =>
                        have hrvEq : rv = .lit (.nat m) := by
                          cases rv <;> simp [ValRel] at hvr; exact congrArg RVal.lit hvr.symm
                        subst hrvEq
                        have hwEq : w = .lit (.nat m) := by
                          simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
                            Option.some.injEq] at hden
                          exact hden.symm
                        subst hwEq
                        simp [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hsel
                        obtain ⟨rfl, rfl⟩ := hsel
                        obtain ⟨_, _, _, _, hvLo, hvHi, hfnPack⟩ := evalExpr_call2_inv hbr
                        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvLo rfl
                        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvHi rfl
                        obtain ⟨hheapFin, _, hmCast, hresEq⟩ :=
                          PrimSpec.p_field_of_u64_sound hp sc hU64 hfnPack
                        have hrEq : r = (m : F) := by cases hresEq; rfl
                        have hheapEq : heap = [] := hheapFin.trans hheapMid
                        exact ⟨hheapEq, k, .lit (.nat m), .lit (.nat m), H', hfirCall, hownCall, hden,
                          Or.inl ⟨m, hmCast, rfl, hrEq⟩⟩
                      | @ctor0 c idx entry _ hce har0 _ =>
                        have hrvEq : rv = .ctor0 c := by
                          cases rv <;> simp [ValRel] at hvr; exact congrArg RVal.ctor0 hvr.symm
                        subst hrvEq
                        have hwEq : w = .ctor c [] := by
                          simp only [IxCC.Own.Proof.Den, IxCC.Own.Heap.value?, IxCC.Own.toFir,
                            Option.some.injEq] at hden
                          exact hden.symm
                        subst hwEq
                        simp [selectArm, MutPattern.bindings, MutPattern.bindingsList] at hsel
                        obtain ⟨rfl, rfl⟩ := hsel
                        obtain ⟨hfr, hstFin⟩ := evalExpr_var_eq hbr rfl
                        have hrEq : r = (idx : F) := by cases hfr; rfl
                        have hheapEq : heap = [] := (Prod.mk.inj hstFin).1.trans hheapMid
                        exact ⟨hheapEq, k, .ctor c [], .ctor0 c, H', hfirCall, hownCall, hden,
                          Or.inr ⟨c, idx, entry, rfl, hce, har0, hrEq⟩⟩
                      | arr0 =>
                        simp [selectArm, MutPattern.bindings] at hsel
                        obtain ⟨rfl, rfl⟩ := hsel
                        exact False.elim (trapFieldE_impossible hbr)
                      | ptr _ =>
                        simp [selectArm, MutPattern.bindings,
                          (valPtrCtorOf_ne_N _).symm, (valPtrCtorOf_ne_C0 _).symm] at hsel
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
with `trace.mutRows.length ≤ 2 ^ 39`, `∀ p ∈ trace.mutRows, 1 + p.1.ramOps.length ≤ 32`, and
`trace.totalSliceInitRows ≤ 2 ^ 39` for a compiled entry point `main<i>` on 63-bit natural
inputs `ns` (`< fieldEntryLimit = 2 ^ 63`) implies exact `.ok` evaluation in BOTH
`IxCC.Fir.evalCall` and `IxCC.Own.Plain.evalCall` (with zero `.stuck` disjunct) matching the
decoded Goldilocks output via `ScalarOutputMatch`. -/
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
    (hns : ∀ n ∈ ns, n < fieldEntryLimit)
    {wires : List (Aiur.Mutable.MutWireValue PrimSpec.GF)}
    {output : Aiur.Mutable.MutWireValue PrimSpec.GF}
    {tOut r : PrimSpec.GF}
    (trace : Aiur.Mutable.Circuit.AcceptedMutTrace system
      ⟨entryName i, wires, output, some (0, tOut)⟩)
    (hlen : trace.mutRows.length ≤ 2 ^ 39)
    (hramBound : ∀ p ∈ trace.mutRows, 1 + p.1.ramOps.length ≤ 32)
    (hsliceRows : trace.totalSliceInitRows ≤ 2 ^ 39)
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
    Aiur.Mutable.Circuit.mutable_circuit_sound_goldilocks hsys hentry trace
      hlen hramBound hsliceRows hargs hres
  cases hrep
  exact (compileFirToMutable_entry_backward PrimSpec.goldilocks_smallCast hcomp htc hexp hexpLt hns heval).2

/-- **General Goldilocks STARK circuit soundness (`compileFirToMutable_stark_sound_goldilocks_general`):**
Same end-to-end conclusion as `compileFirToMutable_stark_sound_goldilocks`, replacing the
per-row 32-RAM-op and slice-init row caps with the direct total timestamp budget
`trace.totalOwnTicks ≤ 2 ^ 56` (via `Aiur.Mutable.Circuit.mutable_circuit_sound`, discharging
`SmallCast PrimSpec.GF (trace.totalOwnTicks + 2 ^ 50)`), accommodating arbitrarily large user
and array-runtime chips. -/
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
    (hns : ∀ n ∈ ns, n < fieldEntryLimit)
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
  have hSmall : Aiur.Mutable.Circuit.OfflineRam.SmallCast PrimSpec.GF (trace.totalOwnTicks + 2 ^ 50) :=
    Aiur.Mutable.Circuit.OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (by
      have hmod : Aiur.Library.U32.Goldilocks.modulus = 2 ^ 64 - 2 ^ 32 + 1 := rfl
      omega)
  obtain ⟨source, heap, ram, _, heval, _, hrep⟩ :=
    Aiur.Mutable.Circuit.mutable_circuit_sound hsys hentry trace hSmall hargs hres
  cases hrep
  exact (compileFirToMutable_entry_backward PrimSpec.goldilocks_smallCast hcomp htc hexp hexpLt hns heval).2

/-- **Optimized Goldilocks STARK circuit soundness (`compileFirToMutable_opt_stark_sound_goldilocks`):**
End-to-end capstone composing certified circuit optimization (`checkMutSystemOpt`) and
`Aiur.Mutable.Circuit.optimized_mutable_circuit_sound_goldilocks` directly with
`compileFirToMutable_entry_backward`: any accepted trace of a certified optimized,
column-shared, lookup-merged `MutSystem` over Goldilocks implies exact `.ok` evaluation
in BOTH `IxCC.Fir.evalCall` (on the original `fir`) and `IxCC.Own.Plain.evalCall`, matching
the decoded output via `ScalarOutputMatch`. -/
theorem compileFirToMutable_opt_stark_sound_goldilocks
    {fir : IxCC.Fir.Program} {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    {origSys optSys : Aiur.Mutable.Circuit.MutSystem PrimSpec.GF}
    {cert : Aiur.Mutable.Circuit.MutOptCert PrimSpec.GF}
    (hcomp : compileFirToMutable fir = .ok (P, prog))
    (hsys : Aiur.Mutable.Circuit.compile (prog.toField PrimSpec.GF) = .ok origSys)
    (hopt : Aiur.Mutable.Circuit.checkMutSystemOpt origSys optSys cert = true)
    {i : Nat} {exp : IxCC.Fir.FunId}
    (hentry : checkEntry (prog.toField PrimSpec.GF) (entryName i) = .ok ())
    (hexp : fir.exports[i]? = some exp)
    (hexpLt : exp < fir.size)
    {ns : List Nat}
    (hns : ∀ n ∈ ns, n < fieldEntryLimit)
    {wires : List (Aiur.Mutable.MutWireValue PrimSpec.GF)}
    {output : Aiur.Mutable.MutWireValue PrimSpec.GF}
    {tOut r : PrimSpec.GF}
    (optTrace : Aiur.Mutable.Circuit.AcceptedMutTrace optSys
      ⟨entryName i, wires, output, some (0, tOut)⟩)
    (hlen : optTrace.mutRows.length ≤ 2 ^ 39)
    (hramBound : ∀ c ∈ origSys.chips, c.isMutable = true → 1 + c.ramOps.length ≤ 32)
    (hsliceRows : optTrace.totalSliceInitRows ≤ 2 ^ 39)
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
    Aiur.Mutable.Circuit.optimized_mutable_circuit_sound_goldilocks hsys hopt hentry optTrace
      hlen hramBound hsliceRows hargs hres
  cases hrep
  exact (compileFirToMutable_entry_backward PrimSpec.goldilocks_smallCast hcomp htc hexp hexpLt hns heval).2

/-- **General Optimized Goldilocks STARK circuit soundness
(`compileFirToMutable_opt_stark_sound_goldilocks_general`):**
Same end-to-end optimized STARK capstone with the direct total timestamp budget
`optTrace.totalOwnTicks ≤ 2 ^ 56` (via `Aiur.Mutable.Circuit.optimized_mutable_circuit_sound`),
accommodating arbitrarily large user and array-runtime chips. -/
theorem compileFirToMutable_opt_stark_sound_goldilocks_general
    {fir : IxCC.Fir.Program} {P : IxCC.Own.Plain.Program} {prog : MutProgram Nat}
    {origSys optSys : Aiur.Mutable.Circuit.MutSystem PrimSpec.GF}
    {cert : Aiur.Mutable.Circuit.MutOptCert PrimSpec.GF}
    (hcomp : compileFirToMutable fir = .ok (P, prog))
    (hsys : Aiur.Mutable.Circuit.compile (prog.toField PrimSpec.GF) = .ok origSys)
    (hopt : Aiur.Mutable.Circuit.checkMutSystemOpt origSys optSys cert = true)
    {i : Nat} {exp : IxCC.Fir.FunId}
    (hentry : checkEntry (prog.toField PrimSpec.GF) (entryName i) = .ok ())
    (hexp : fir.exports[i]? = some exp)
    (hexpLt : exp < fir.size)
    {ns : List Nat}
    (hns : ∀ n ∈ ns, n < fieldEntryLimit)
    {wires : List (Aiur.Mutable.MutWireValue PrimSpec.GF)}
    {output : Aiur.Mutable.MutWireValue PrimSpec.GF}
    {tOut r : PrimSpec.GF}
    (optTrace : Aiur.Mutable.Circuit.AcceptedMutTrace optSys
      ⟨entryName i, wires, output, some (0, tOut)⟩)
    (hticks : optTrace.totalOwnTicks ≤ 2 ^ 56)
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
  have hSmall : Aiur.Mutable.Circuit.OfflineRam.SmallCast PrimSpec.GF (optTrace.totalOwnTicks + 2 ^ 50) :=
    Aiur.Mutable.Circuit.OfflineRam.smallCast_zmod Aiur.Library.U32.Goldilocks.modulus (by
      have hmod : Aiur.Library.U32.Goldilocks.modulus = 2 ^ 64 - 2 ^ 32 + 1 := rfl
      omega)
  obtain ⟨source, heap, ram, _, heval, _, hrep⟩ :=
    Aiur.Mutable.Circuit.optimized_mutable_circuit_sound hsys hopt hentry optTrace hSmall hargs hres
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
      | store v | load v | alloc v | read v | sliceLen v | neg v =>
        simp only [MutExpr.map, inferType]
        rw [ih.1 v locals (by simp at hsz; omega)]
      | write p v | allocSlice p v | sliceRead p v
      | binary _ p v | assertEq _ p v | ptrEq p v | mutPtrEq p v =>
        simp only [MutExpr.map, inferType, henums]
        rw [ih.1 p locals (by simp at hsz; omega), ih.1 v locals (by simp at hsz; omega)]
      | sliceWrite s i v | sliceSub s i v =>
        simp only [MutExpr.map, inferType]
        rw [ih.1 s locals (by simp at hsz; omega), ih.1 i locals (by simp at hsz; omega),
          ih.1 v locals (by simp at hsz; omega)]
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

/-! ### Enum/Signature Monotonicity for `PrimSpec.primFunctions` -/

private theorem checkNames_mono_of_nil (decls : MutDeclarations) :
    ∀ (ty : MutTy), ty.checkNames [] = .ok () → ty.checkNames decls = .ok () := by
  suffices h : ∀ (n : Nat) (ty : MutTy), sizeOf ty ≤ n →
      ty.checkNames [] = .ok () → ty.checkNames decls = .ok () by
    exact fun ty => h (sizeOf ty) ty (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro ty hsz; cases ty <;> simp at hsz
  | succ n ih =>
    intro ty hsz hok
    cases ty with
    | field => simp [MutTy.checkNames]
    | ptr t | mutPtr t | mutSlice t =>
      simp only [MutTy.checkNames] at hok ⊢
      exact ih t (by simp at hsz; omega) hok
    | «enum» nm => simp [MutTy.checkNames, MutDeclarations.findEnum?] at hok
    | tuple items =>
      simp only [MutTy.checkNames] at hok ⊢
      have hfor : ∀ (xs : List MutTy),
          (∀ x ∈ xs, sizeOf x ≤ n) →
          (do
            forIn xs PUnit.unit fun item _ => do
              item.checkNames []
              pure (ForInStep.yield PUnit.unit)
            pure PUnit.unit) = Except.ok () →
          (do
            forIn xs PUnit.unit fun item _ => do
              item.checkNames decls
              pure (ForInStep.yield PUnit.unit)
            pure PUnit.unit) = Except.ok () := by
        intro xs hxs hfx
        induction xs with
        | nil => rfl
        | cons x rest ihx =>
          simp only [List.forIn_cons] at hfx ⊢
          cases hx : x.checkNames [] with
          | error e => simp [hx, bind, Except.bind] at hfx
          | ok u =>
            cases u
            rw [ih x (hxs x List.mem_cons_self) hx]
            simp only [hx, bind, Except.bind, pure, Except.pure] at hfx ⊢
            exact ihx (fun y hy => hxs y (List.mem_cons_of_mem x hy)) hfx
      exact hfor items (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp at hsz; omega) hok

private theorem layoutWith_eq_of_checkNames_nil
    (r₁ r₂ : String → Except Aiur.DeclError MutLayout) :
    ∀ (ty : MutTy), ty.checkNames [] = .ok () →
      ty.layoutWith r₁ = ty.layoutWith r₂ := by
  suffices h : ∀ (n : Nat) (ty : MutTy), sizeOf ty ≤ n →
      ty.checkNames [] = .ok () → ty.layoutWith r₁ = ty.layoutWith r₂ by
    exact fun ty => h (sizeOf ty) ty (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro ty hsz; cases ty <;> simp at hsz
  | succ n ih =>
    intro ty hsz hok
    cases ty with
    | field | ptr _ | mutPtr _ | mutSlice _ => simp [MutTy.layoutWith]
    | «enum» nm => simp [MutTy.checkNames, MutDeclarations.findEnum?] at hok
    | tuple items =>
      simp only [MutTy.checkNames] at hok
      simp only [MutTy.layoutWith]
      have hmap : ∀ (xs : List MutTy),
          (∀ x ∈ xs, sizeOf x ≤ n) →
          (do
            forIn xs PUnit.unit fun item _ => do
              item.checkNames []
              pure (ForInStep.yield PUnit.unit)
            pure PUnit.unit) = Except.ok () →
          xs.mapM (MutTy.layoutWith r₁) = xs.mapM (MutTy.layoutWith r₂) := by
        intro xs hxs hfx
        induction xs with
        | nil => rfl
        | cons x rest ihx =>
          simp only [List.forIn_cons] at hfx
          cases hx : x.checkNames [] with
          | error e => simp [hx, bind, Except.bind] at hfx
          | ok u =>
            cases u
            simp only [hx, bind, Except.bind, pure, Except.pure] at hfx
            simp only [List.mapM_cons, ih x (hxs x List.mem_cons_self) hx,
              ihx (fun y hy => hxs y (List.mem_cons_of_mem x hy)) hfx]
      rw [hmap items (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp at hsz; omega) hok]

private theorem pointerFree_mono_of_nil (decls : MutDeclarations) (ty : MutTy)
    (h : ty.pointerFree [] = true) : ty.pointerFree decls = true := by
  unfold MutTy.pointerFree MutDeclarations.layout at h ⊢
  cases hc : ty.checkNames [] with
  | error e => simp [hc, bind, Except.bind] at h
  | ok u =>
    cases u
    rw [checkNames_mono_of_nil decls ty hc]
    simp only [hc, bind, Except.bind, MutDeclarations.expand] at h ⊢
    rw [layoutWith_eq_of_checkNames_nil _ _ ty hc]
    exact h

private theorem requirePointerFree_mono_of_nil (decls : MutDeclarations) (ctx : String) (ty : MutTy)
    (h : requirePointerFree [] ctx ty = .ok ()) : requirePointerFree decls ctx ty = .ok () := by
  unfold requirePointerFree at h ⊢
  split at h
  · rename_i hpf
    rw [pointerFree_mono_of_nil decls ty hpf]; rfl
  · cases h

private theorem checkHintType_mono_of_nil (decls : MutDeclarations) (caller : String) (ty res : MutTy)
    (h : checkHintType [] caller ty = .ok res) : checkHintType decls caller ty = .ok res := by
  unfold checkHintType at h ⊢
  cases hc : ty.checkNames [] with
  | error e => simp [hc, Except.mapError, bind, Except.bind] at h
  | ok u =>
    cases u
    rw [checkNames_mono_of_nil decls ty hc]
    simp only [hc, Except.mapError, bind, Except.bind, pure, Except.pure] at h ⊢
    cases hpf : requirePointerFree [] s!"hint in '{caller}'" ty with
    | error e => simp [hpf] at h
    | ok u' =>
      cases u'
      rw [requirePointerFree_mono_of_nil decls _ ty hpf]
      rw [hpf] at h
      exact h

private theorem patternTypes_mono_of_nil {α : Type} (decls : MutDeclarations) (caller : String) :
    (∀ (pat : MutPattern α) (ty : MutTy) (bs : List (String × MutTy)),
      patternTypes [] caller pat ty = .ok bs → patternTypes decls caller pat ty = .ok bs) ∧
    (∀ (pats : List (MutPattern α)) (tys : List MutTy) (bs : List (String × MutTy)),
      patternTypesList [] caller pats tys = .ok bs →
        patternTypesList decls caller pats tys = .ok bs) := by
  suffices h : ∀ (n : Nat),
      (∀ (pat : MutPattern α) (ty : MutTy) (bs : List (String × MutTy)), sizeOf pat ≤ n →
        patternTypes [] caller pat ty = .ok bs → patternTypes decls caller pat ty = .ok bs) ∧
      (∀ (pats : List (MutPattern α)) (tys : List MutTy) (bs : List (String × MutTy)),
        sizeOf pats ≤ n →
        patternTypesList [] caller pats tys = .ok bs →
          patternTypesList decls caller pats tys = .ok bs) by
    exact ⟨fun p t b => (h (sizeOf p)).1 p t b (Nat.le_refl _),
      fun ps ts b => (h (sizeOf ps)).2 ps ts b (Nat.le_refl _)⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun p _ _ hsz => by cases p <;> simp at hsz,
      fun ps _ _ hsz => by cases ps <;> simp at hsz⟩
  | succ n ih =>
    constructor
    · intro pat ty bs hsz hok
      cases pat with
      | wildcard | bind _ | literal _ =>
        simp only [patternTypes] at hok ⊢
        exact hok
      | tuple ps =>
        cases ty with
        | tuple ts =>
          simp only [patternTypes] at hok ⊢
          split at hok
          · cases hok
          · rename_i hne
            simp only [hne]
            exact ih.2 ps ts bs (by simp at hsz; omega) hok
        | _ => simp [patternTypes] at hok
      | construct nm ctor ps =>
        simp only [patternTypes, MutDeclarations.findConstructor?, MutDeclarations.findEnum?,
          List.find?_nil] at hok
        cases hreq : requireType caller (.enum nm) ty <;>
          simp [hreq, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
    · intro pats tys bs hsz hok
      cases pats with
      | nil => cases tys <;> (simp only [patternTypesList] at hok ⊢; exact hok)
      | cons p ps =>
        cases tys with
        | nil => simp [patternTypesList] at hok
        | cons t ts =>
          simp only [patternTypesList] at hok ⊢
          obtain ⟨b1, hb1, rest⟩ := Aiur.except_bind_ok.mp hok
          obtain ⟨b2, hb2, hdone⟩ := Aiur.except_bind_ok.mp rest
          obtain rfl := Aiur.except_pure_ok.mp hdone
          rw [ih.1 p t b1 (by simp at hsz; omega) hb1,
            ih.2 ps ts b2 (by simp at hsz; omega) hb2]
          rfl

private theorem checkPattern_mono_of_nil {α : Type} (decls : MutDeclarations) (caller : String)
    {pat : MutPattern α} {ty : MutTy} {bs : List (String × MutTy)}
    (h : checkPattern [] caller pat ty = .ok bs) :
    checkPattern decls caller pat ty = .ok bs := by
  unfold checkPattern at h ⊢
  obtain ⟨bs', hpt, hrest⟩ := Aiur.except_bind_ok.mp h
  rw [(patternTypes_mono_of_nil decls caller).1 pat ty bs' hpt]
  exact hrest

private theorem inferType_mono_of_empty_enums {α : Type}
    {P₁ P₂ : MutProgram α} (hE : P₁.enums = [])
    (hSig : ∀ nm sig, P₁.findSignature? nm = some sig → P₂.findSignature? nm = some sig)
    (caller : String) (allowMut : Bool) :
    (∀ (e : MutExpr α) (locals : List (String × MutTy)) (ty : MutTy),
      inferType P₁ caller allowMut locals e = .ok ty →
      inferType P₂ caller allowMut locals e = .ok ty) ∧
    (∀ (es : List (MutExpr α)) (locals : List (String × MutTy)) (tys : List MutTy),
      inferTypes P₁ caller allowMut locals es = .ok tys →
      inferTypes P₂ caller allowMut locals es = .ok tys) ∧
    (∀ (arms : List (MutPattern α × MutExpr α)) (locals : List (String × MutTy))
        (scrut res : MutTy),
      checkArms P₁ caller allowMut locals scrut res arms = .ok () →
      checkArms P₂ caller allowMut locals scrut res arms = .ok ()) := by
  suffices h : ∀ (n : Nat),
      (∀ (e : MutExpr α) (locals : List (String × MutTy)) (ty : MutTy), sizeOf e ≤ n →
        inferType P₁ caller allowMut locals e = .ok ty →
        inferType P₂ caller allowMut locals e = .ok ty) ∧
      (∀ (es : List (MutExpr α)) (locals : List (String × MutTy)) (tys : List MutTy), sizeOf es ≤ n →
        inferTypes P₁ caller allowMut locals es = .ok tys →
        inferTypes P₂ caller allowMut locals es = .ok tys) ∧
      (∀ (arms : List (MutPattern α × MutExpr α)) (locals : List (String × MutTy))
          (scrut res : MutTy), sizeOf arms ≤ n →
        checkArms P₁ caller allowMut locals scrut res arms = .ok () →
        checkArms P₂ caller allowMut locals scrut res arms = .ok ()) by
    exact ⟨fun e l t => (h (sizeOf e)).1 e l t (Nat.le_refl _),
      fun es l ts => (h (sizeOf es)).2.1 es l ts (Nat.le_refl _),
      fun as l s r => (h (sizeOf as)).2.2 as l s r (Nat.le_refl _)⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun e _ _ h => by cases e <;> simp at h,
      fun es _ _ h => by cases es <;> simp at h,
      fun as _ _ _ h => by cases as <;> simp at h⟩
  | succ n ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro e locals ty hsz hok
      cases e with
      | literal _ | var _ =>
        simp only [inferType] at hok ⊢
        exact hok
      | tuple items =>
        simp only [inferType] at hok ⊢
        obtain ⟨tys, htys, hret⟩ := Aiur.except_bind_ok.mp hok
        rw [ih.2.1 items locals tys (by simp at hsz; omega) htys]
        exact hret
      | construct nm ctor args =>
        simp [inferType, hE, MutDeclarations.findConstructor?, MutDeclarations.findEnum?] at hok
      | project v idx =>
        simp only [inferType] at hok ⊢
        obtain ⟨tv, htv, hrest⟩ := Aiur.except_bind_ok.mp hok
        rw [ih.1 v locals tv (by simp at hsz; omega) htv]
        exact hrest
      | letValue pat v body =>
        simp only [inferType, hE] at hok
        simp only [inferType]
        obtain ⟨tv, htv, hrest1⟩ := Aiur.except_bind_ok.mp hok
        obtain ⟨bs, hbs, hbody⟩ := Aiur.except_bind_ok.mp hrest1
        rw [ih.1 v locals tv (by simp at hsz; omega) htv]
        simp only [bind, Except.bind]
        rw [checkPattern_mono_of_nil P₂.enums caller hbs]
        exact ih.1 body (bs ++ locals) ty (by simp at hsz; omega) hbody
      | store v | load v | sliceLen v | neg v =>
        simp only [inferType] at hok ⊢
        obtain ⟨tv, htv, hrest⟩ := Aiur.except_bind_ok.mp hok
        rw [ih.1 v locals tv (by simp at hsz; omega) htv]
        exact hrest
      | alloc v | read v =>
        simp only [inferType] at hok ⊢
        by_cases ham : (!allowMut) = true
        · simp [ham, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hok
        · simp only [ham, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          obtain ⟨tv, htv, hrest⟩ := Aiur.except_bind_ok.mp hok
          rw [ih.1 v locals tv (by simp at hsz; omega) htv]
          exact hrest
      | write p v =>
        simp only [inferType] at hok ⊢
        by_cases ham : (!allowMut) = true
        · simp [ham, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hok
        · simp only [ham, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          obtain ⟨tp, htp, hrest1⟩ := Aiur.except_bind_ok.mp hok
          rw [ih.1 p locals tp (by simp at hsz; omega) htp]
          simp only [bind, Except.bind]
          cases tp <;> try (simp at hrest1; done)
          obtain ⟨tv, htv, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
          rw [ih.1 v locals tv (by simp at hsz; omega) htv]
          exact hrest2
      | allocSlice p v =>
        simp only [inferType] at hok ⊢
        by_cases ham : (!allowMut) = true
        · simp [ham, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hok
        · simp only [ham, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          obtain ⟨tp, htp, hrest1⟩ := Aiur.except_bind_ok.mp hok
          rw [ih.1 p locals tp (by simp at hsz; omega) htp]
          simp only [bind, Except.bind]
          obtain ⟨tv, htv, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
          rw [ih.1 v locals tv (by simp at hsz; omega) htv]
          exact hrest2
      | sliceRead p v =>
        simp only [inferType] at hok ⊢
        by_cases ham : (!allowMut) = true
        · simp [ham, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hok
        · simp only [ham, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          obtain ⟨tp, htp, hrest1⟩ := Aiur.except_bind_ok.mp hok
          rw [ih.1 p locals tp (by simp at hsz; omega) htp]
          simp only [bind, Except.bind]
          cases tp <;> try (simp at hrest1; done)
          obtain ⟨tv, htv, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
          rw [ih.1 v locals tv (by simp at hsz; omega) htv]
          exact hrest2
      | binary _ p v =>
        simp only [inferType] at hok ⊢
        obtain ⟨tp, htp, hrest1⟩ := Aiur.except_bind_ok.mp hok
        obtain ⟨_, hreq, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
        obtain ⟨tv, htv, hrest3⟩ := Aiur.except_bind_ok.mp hrest2
        rw [ih.1 p locals tp (by simp at hsz; omega) htp]
        simp only [bind, Except.bind, hreq]
        rw [ih.1 v locals tv (by simp at hsz; omega) htv]
        exact hrest3
      | ptrEq p v | mutPtrEq p v =>
        simp only [inferType] at hok ⊢
        obtain ⟨tp, htp, hrest1⟩ := Aiur.except_bind_ok.mp hok
        rw [ih.1 p locals tp (by simp at hsz; omega) htp]
        simp only [bind, Except.bind]
        cases tp <;> try (simp at hrest1; done)
        obtain ⟨tv, htv, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
        rw [ih.1 v locals tv (by simp at hsz; omega) htv]
        exact hrest2
      | assertEq _ p v =>
        simp only [inferType, hE] at hok
        simp only [inferType]
        obtain ⟨tp, htp, hrest1⟩ := Aiur.except_bind_ok.mp hok
        obtain ⟨tv, htv, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
        obtain ⟨_, hreq, hrest3⟩ := Aiur.except_bind_ok.mp hrest2
        obtain ⟨_, hpf, hret⟩ := Aiur.except_bind_ok.mp hrest3
        rw [ih.1 p locals tp (by simp at hsz; omega) htp]
        simp only [bind, Except.bind]
        rw [ih.1 v locals tv (by simp at hsz; omega) htv]
        simp only [hreq, requirePointerFree_mono_of_nil P₂.enums _ tp hpf]
        exact hret
      | sliceWrite s i v =>
        simp only [inferType] at hok ⊢
        by_cases ham : (!allowMut) = true
        · simp [ham, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hok
        · simp only [ham, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          obtain ⟨ts, hts, hrest1⟩ := Aiur.except_bind_ok.mp hok
          rw [ih.1 s locals ts (by simp at hsz; omega) hts]
          simp only [bind, Except.bind]
          cases ts <;> try (simp at hrest1; done)
          obtain ⟨ti, hti, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
          obtain ⟨_, hreqI, hrest3⟩ := Aiur.except_bind_ok.mp hrest2
          obtain ⟨tv, htv, hrest4⟩ := Aiur.except_bind_ok.mp hrest3
          rw [ih.1 i locals ti (by simp at hsz; omega) hti]
          simp only [hreqI]
          rw [ih.1 v locals tv (by simp at hsz; omega) htv]
          exact hrest4
      | sliceSub s i v =>
        simp only [inferType] at hok ⊢
        obtain ⟨ts, hts, hrest1⟩ := Aiur.except_bind_ok.mp hok
        rw [ih.1 s locals ts (by simp at hsz; omega) hts]
        simp only [bind, Except.bind]
        cases ts <;> try (simp at hrest1; done)
        obtain ⟨ti, hti, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
        obtain ⟨_, hreqI, hrest3⟩ := Aiur.except_bind_ok.mp hrest2
        obtain ⟨tv, htv, hrest4⟩ := Aiur.except_bind_ok.mp hrest3
        rw [ih.1 i locals ti (by simp at hsz; omega) hti]
        simp only [hreqI]
        rw [ih.1 v locals tv (by simp at hsz; omega) htv]
        exact hrest4
      | hint hty key _ =>
        simp only [inferType, hE] at hok
        simp only [inferType]
        obtain ⟨tk, htk, hrest1⟩ := Aiur.except_bind_ok.mp hok
        obtain ⟨_, hpf, hcht⟩ := Aiur.except_bind_ok.mp hrest1
        rw [ih.1 key locals tk (by simp at hsz; omega) htk]
        simp only [bind, Except.bind, requirePointerFree_mono_of_nil P₂.enums _ tk hpf]
        exact checkHintType_mono_of_nil P₂.enums caller hty ty hcht
      | call nm args =>
        simp only [inferType] at hok ⊢
        cases hs : P₁.findSignature? nm with
        | none => simp [hs] at hok
        | some sig =>
          rw [hs] at hok
          rw [hSig nm sig hs]
          simp only [] at hok ⊢
          by_cases hmut : (sig.isMutable && !allowMut) = true
          · simp [hmut, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hok
          · simp only [hmut, Bool.false_eq_true, ↓reduceIte] at hok ⊢
            by_cases har : (sig.params.length != args.length) = true
            · simp [har, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hok
            · simp only [har, Bool.false_eq_true, ↓reduceIte] at hok ⊢
              obtain ⟨tys, htys, hrest⟩ := Aiur.except_bind_ok.mp hok
              rw [ih.2.1 args locals tys (by simp at hsz; omega) htys]
              exact hrest
      | matchValue scrut arms =>
        simp only [inferType, hE] at hok
        simp only [inferType]
        obtain ⟨ts, hts, hrest1⟩ := Aiur.except_bind_ok.mp hok
        rw [ih.1 scrut locals ts (by simp at hsz; omega) hts]
        simp only [bind, Except.bind]
        cases arms with
        | nil => cases hrest1
        | cons arm rest =>
          rcases arm with ⟨p, b⟩
          dsimp only
          obtain ⟨bs, hbs, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
          obtain ⟨tr, htr, hrest3⟩ := Aiur.except_bind_ok.mp hrest2
          obtain ⟨_, harms, hret⟩ := Aiur.except_bind_ok.mp hrest3
          rw [checkPattern_mono_of_nil P₂.enums caller hbs]
          dsimp only
          rw [ih.1 b (bs ++ locals) tr (by simp at hsz; omega) htr]
          dsimp only
          rw [ih.2.2 rest locals ts tr (by simp at hsz; omega) harms]
          exact hret
    · intro es locals tys hsz hok
      cases es with
      | nil =>
        simp only [inferTypes] at hok ⊢
        exact hok
      | cons e rest =>
        simp only [inferTypes] at hok ⊢
        obtain ⟨t, ht, hrest1⟩ := Aiur.except_bind_ok.mp hok
        obtain ⟨ts, hts, hret⟩ := Aiur.except_bind_ok.mp hrest1
        rw [ih.1 e locals t (by simp at hsz; omega) ht]
        simp only [bind, Except.bind]
        rw [ih.2.1 rest locals ts (by simp at hsz; omega) hts]
        exact hret
    · intro arms locals scrut res hsz hok
      cases arms with
      | nil =>
        simp only [checkArms] at hok ⊢
        exact hok
      | cons arm rest =>
        rcases arm with ⟨p, b⟩
        simp only [checkArms, hE] at hok
        simp only [checkArms]
        obtain ⟨bs, hbs, hrest1⟩ := Aiur.except_bind_ok.mp hok
        obtain ⟨tb, htb, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
        obtain ⟨_, hreq, hrest3⟩ := Aiur.except_bind_ok.mp hrest2
        rw [checkPattern_mono_of_nil P₂.enums caller hbs]
        simp only [bind, Except.bind]
        rw [ih.1 b (bs ++ locals) tb (by simp at hsz; omega) htb]
        simp only [hreq]
        exact ih.2.2 rest locals scrut res (by simp at hsz; omega) hrest3

private theorem checkFunction_mono_of_empty_enums {α : Type}
    {P₁ P₂ : MutProgram α} (hE : P₁.enums = [])
    (hSig : ∀ nm sig, P₁.findSignature? nm = some sig → P₂.findSignature? nm = some sig)
    {func : MutFunction α} (hok : Aiur.Mutable.checkFunction P₁ func = .ok ()) :
    Aiur.Mutable.checkFunction P₂ func = .ok () := by
  unfold Aiur.Mutable.checkFunction at hok ⊢
  rw [hE] at hok
  obtain ⟨_, hps, hrest1⟩ := Aiur.except_bind_ok.mp hok
  have hfor : ∀ (ps : List (String × MutTy)),
      (forIn ps PUnit.unit fun (x : String × MutTy) _ => match x with
        | (_, type) => do
          Except.mapError MutCheckError.invalidDeclarations (type.checkNames [])
          pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit →
      (forIn ps PUnit.unit fun (x : String × MutTy) _ => match x with
        | (_, type) => do
          Except.mapError MutCheckError.invalidDeclarations (type.checkNames P₂.enums)
          pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit := by
    intro ps hfx
    induction ps with
    | nil => rfl
    | cons p rest ihp =>
      rcases p with ⟨nm, ty⟩
      simp only [List.forIn_cons] at hfx ⊢
      cases hc : ty.checkNames [] with
      | error e => simp [hc, Except.mapError, bind, Except.bind] at hfx
      | ok u =>
        cases u
        rw [checkNames_mono_of_nil P₂.enums ty hc]
        simp only [hc, Except.mapError, bind, Except.bind, pure, Except.pure] at hfx ⊢
        exact ihp hfx
  rw [hfor func.params hps]
  simp only [bind, Except.bind] at hrest1 ⊢
  obtain ⟨_, hres, hrest2⟩ := Aiur.except_bind_ok.mp hrest1
  cases hrc : func.result.checkNames [] with
  | error e => simp [hrc, Except.mapError] at hres
  | ok u =>
    cases u
    rw [checkNames_mono_of_nil P₂.enums func.result hrc]
    simp only [Except.mapError]
    cases hdup : findDuplicate (func.params.map Prod.fst) [] with
    | some dup => simp [hdup, throw, throwThe, MonadExceptOf.throw] at hrest2
    | none =>
      simp only [hdup] at hrest2 ⊢
      obtain ⟨ty, hty, hreq⟩ := Aiur.except_bind_ok.mp hrest2
      rw [(inferType_mono_of_empty_enums hE hSig func.name func.isMutable).1 func.body func.params ty hty]
      exact hreq

private theorem findFunction?_toField_eq {F : Type} [NatCast F]
    (prog : MutProgram Nat) (nm : String) :
    (prog.toField F).findFunction? nm =
      (prog.findFunction? nm).map (MutFunction.map Nat.cast) := by
  unfold MutProgram.findFunction? MutProgram.toField MutProgram.map
  dsimp only
  induction prog.functions with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, List.find?_cons]
    have hnm : (MutFunction.map (Nat.cast : Nat → F) f).name = f.name := rfl
    rw [hnm]
    cases f.name == nm
    · exact ih
    · rfl

private theorem findTable?_toField_eq {F : Type} [NatCast F]
    (prog : MutProgram Nat) (nm : String) :
    (prog.toField F).findTable? nm =
      (prog.findTable? nm).map (PrimSpec.mapTable (Nat.cast : Nat → F)) := by
  unfold MutProgram.findTable? MutProgram.toField MutProgram.map
  dsimp only
  induction prog.tables with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.find?_cons]
    cases t.name == nm
    · exact ih
    · rfl

private theorem findDuplicate_none_nodup :
    ∀ (xs seen : List String), findDuplicate xs seen = none →
      xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen
  | [], _, _ => ⟨.nil, fun _ h => by cases h⟩
  | x :: xs, seen, h => by
      simp only [findDuplicate] at h
      split at h
      · cases h
      · rename_i hnotin
        obtain ⟨hnd, hseen⟩ := findDuplicate_none_nodup xs (x :: seen) h
        refine ⟨List.nodup_cons.mpr ⟨fun hx => hseen x hx List.mem_cons_self, hnd⟩, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hnotin
        · exact fun hs => hseen y hy' (List.mem_cons_of_mem x hs)

private theorem find?_eq_some_of_mem_nodup_name {α : Type} {f : α → String} :
    ∀ {xs : List α} {x : α}, (xs.map f).Nodup → x ∈ xs →
      xs.find? (fun y => f y == f x) = some x
  | [], _, _, h => by cases h
  | y :: ys, x, hnd, hx => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp
      · have hne : f y ≠ f x := fun he => hnd.1 (he ▸ List.mem_map_of_mem hx')
        simp only [List.find?_cons, beq_false_of_ne hne]
        exact find?_eq_some_of_mem_nodup_name hnd.2 hx'

private def nvMainFn : MutFunction Nat :=
  { name := "main0"
    params := []
    result := .field
    isMutable := true
    body :=
      letE flParamName (.alloc freeListsInitE) <|
      .matchValue
        (.call "f0" [varE flParamName])
        [ (pValN (.bind "_rlo") (.bind "_rhi"),
            .call "p_field_of_u64" [varE "_rlo", varE "_rhi"]),
          (pValC0 (.bind "_r"), varE "_r"),
          (.wildcard, trapFieldE "entry: non-scalar result") ] }

private def nvF0Fn : MutFunction Nat :=
  { name := "f0"
    params := [(flParamName, mutFreeListsTy)]
    result := valTy
    isMutable := true
    body := litU64E 42 }

private def nvProg : MutProgram Nat :=
  { functions := [nvMainFn, nvF0Fn] ++ runtimeFunctions [] none ++ defaultPrimFns
    enums := repEnums []
    tables := defaultPrimTables
    maps := defaultPrimMaps
    noMemoize := true }

private def nvP0 : MutProgram Nat := { nvProg with tables := [] }

private theorem nvProg_dupNat :
    findDuplicate (nvProg.functions.map (·.name) ++ nvProg.maps.map (·.name)) [] = none := by
  decide

private theorem nvProg_ndAll :
    (nvProg.functions.map (·.name) ++ nvProg.maps.map (·.name)).Nodup :=
  (findDuplicate_none_nodup _ [] nvProg_dupNat).1

private theorem nvProg_ndFuncs : (nvProg.functions.map (·.name)).Nodup :=
  (List.nodup_append.mp nvProg_ndAll).1

private theorem nvProg_disjFM : ∀ g ∈ nvProg.functions, ∀ m ∈ nvProg.maps, g.name ≠ m.name := by
  intro g hg m hm heq
  exact (List.nodup_append.mp nvProg_ndAll).2.2 g.name (List.mem_map_of_mem hg)
    m.name (List.mem_map_of_mem hm) heq

private theorem nvP0_findFunc : ∀ func ∈ nvP0.functions, nvP0.findFunction? func.name = some func :=
  fun _ hfunc => find?_eq_some_of_mem_nodup_name (f := MutFunction.name) nvProg_ndFuncs hfunc

private def nvOwnP : IxCC.Own.Plain.Program :=
  { source := nvConstFir
    bodies := IxCC.Src.NatMap.ofList [(0, .ret (.lit (.nat 42)))]
    borrows := IxCC.Src.NatMap.ofList [(0, [])]
    uniqs := IxCC.Src.NatMap.ofList [(0, ([], true))] }

private theorem nv_comp : compileFirToMutable nvConstFir = .ok (nvOwnP, nvProg) := by
  have hofList0 : ∀ {α : Type} (v : α),
      IxCC.Src.NatMap.ofList [(0, v)] = .node (some v) .leaf .leaf := fun _ => rfl
  have hdce : starkFirOpt nvConstFir = nvConstFir := rfl
  have hhasArr : IxCC.Own.Plain.firHasArrPrim nvConstFir = false := by decide
  have hborrows : IxCC.Own.Plain.Live.inferBorrowsDeep nvConstFir = nvOwnP.borrows := by
    decide
  have hannot : nvConstFir.funs.map (fun fd => IxCC.Own.Plain.Live.annotate .leaf fd.body) =
      IxCC.Src.NatMap.ofList [(0, (.ret (.lit (.nat 42)), .leaf))] := by
    rfl
  have huniqs :
      let res := IxCC.Own.Plain.Live.inferDeepUniqs nvConstFir nvOwnP.borrows
        (IxCC.Src.NatMap.ofList [(0, (.ret (.lit (.nat 42)), .leaf))])
      res.1 = nvOwnP.uniqs ∧ res.2.1 = nvOwnP.uniqs ∧
      res.2.2.1 = IxCC.Src.NatMap.ofList [(0, .leaf)] ∧
      res.2.2.2 = IxCC.Src.NatMap.ofList [(0, .leaf)] := by
    with_unfolding_all exact ⟨rfl, rfl, rfl, rfl⟩
  have hlive :
      let r := IxCC.Own.Plain.Live.liveMapDeep nvConstFir
      r.1 = nvOwnP.bodies ∧ r.2.1 = nvOwnP.borrows ∧ r.2.2.1 = nvOwnP.uniqs := by
    dsimp only [IxCC.Own.Plain.Live.liveMapDeep]
    rw [hborrows, hannot, huniqs.1, huniqs.2.1, huniqs.2.2.1, huniqs.2.2.2]
    refine ⟨?_, rfl, rfl⟩
    simp only [nvConstFir, nvOwnP, hofList0, IxCC.Own.Plain.Live.mapWithKeyAux,
      IxCC.Own.Plain.Live.liveBodyDeep, IxCC.Own.Plain.Live.placeFbipDeep,
      IxCC.Src.NatMap.get?, IxCC.Src.NatMap.getD, Option.getD_some,
      IxCC.Own.Plain.Ctx.entryOwned, IxCC.Own.Plain.Live.VSet.ofVars,
      IxCC.Own.Plain.Live.VSet.toSortedVars, IxCC.Own.Plain.Live.placeFbipCore,
      IxCC.Own.Plain.Live.sinkResets, IxCC.Own.Plain.Live.decs,
      List.map_nil, Option.map_some, beq_self_eq_true, ↓reduceIte]
    rfl
  have hchk : IxCC.Own.Plain.checkOwnedAuto nvConstFir nvOwnP.bodies nvOwnP.borrows nvOwnP.uniqs = true := by
    decide
  have hlow : lowerOwnPlain nvOwnP = .ok nvProg := by
    have h0lt : 0 < rcLimit := by unfold rcLimit; omega
    have h42lt : 42 < natLimit := by unfold natLimit; omega
    have hfunList : nvConstFir.funList =
        [(0, { key := .const 0 [], params := [], vars := 0, joins := 0,
               body := .ret (.lit (.nat 42)) })] := rfl
    have hli : Cx.listIndices ⟨nvConstFir⟩ = none := rfl
    unfold lowerOwnPlain
    dsimp only [nvOwnP]
    rw [hfunList, hli]
    simp only [allDistinct, nvConstFir, List.map_nil, List.length_nil, List.all_nil, h0lt, h42lt,
      Nat.zero_lt_one, ↓reduceIte, IxCC.Fir.Program.fun?, hofList0, IxCC.Src.NatMap.get?,
      beq_self_eq_true, List.mapM_cons, List.mapM_nil, funE, freshLocals, codeE, argE,
      liftExcept, entryE, entryWrapArgs, List.range_succ, List.range_zero, List.nil_append,
      List.length_cons, List.zip_cons_cons, List.zip_nil_right, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.cons_append, entryName_zero, funName_zero,
      bind, Except.bind, StateT.bind, StateT.run, pure, Except.pure, StateT.pure,
      nvMainFn, nvF0Fn, nvProg]
  unfold compileFirToMutable
  dsimp only
  rw [hdce, hhasArr]
  simp only [Bool.false_eq_true, ↓reduceIte, selectOwnedCandidate]
  rw [hlive.1, hlive.2.1, hlive.2.2, hchk]
  simp only [↓reduceIte, bind, Except.bind, pure, Except.pure]
  have hPeq : IxCC.Own.Plain.Program.mk nvConstFir nvOwnP.bodies nvOwnP.borrows nvOwnP.uniqs =
      nvOwnP := rfl
  rw [hPeq, hlow]

private theorem nvP0_sig_of_mem {func : MutFunction Nat} (h : func ∈ nvP0.functions) :
    nvP0.findSignature? func.name = some ⟨func.params, func.result, func.isMutable⟩ := by
  simp [MutProgram.findSignature?, nvP0_findFunc func h]

private theorem nvP0_enums : nvP0.enums = repEnums [] := rfl

private theorem requirePointerFree_field_nv (decls : MutDeclarations) (ctx : String) :
    requirePointerFree decls ctx .field = .ok () := by
  simp [requirePointerFree, MutTy.pointerFree, MutDeclarations.layout, MutDeclarations.expand,
    MutTy.layoutWith, MutLayout.pointerFree, MutTy.checkNames, bind, Except.bind, pure, Except.pure]

private theorem repEnums0_fc_optNoneS :
    (repEnums []).findConstructor? "OptCellS" "None" = some ⟨"None", []⟩ := rfl
private theorem repEnums0_fc_optNoneM :
    (repEnums []).findConstructor? "OptCellM" "None" = some ⟨"None", []⟩ := rfl
private theorem repEnums0_fc_optNoneL :
    (repEnums []).findConstructor? "OptCellL" "None" = some ⟨"None", []⟩ := rfl
private theorem repEnums0_fc_optSomeS :
    (repEnums []).findConstructor? "OptCellS" "Some" = some ⟨"Some", [.mutPtr (.enum "CellS")]⟩ := rfl
private theorem repEnums0_fc_optSomeM :
    (repEnums []).findConstructor? "OptCellM" "Some" = some ⟨"Some", [.mutPtr (.enum "CellM")]⟩ := rfl
private theorem repEnums0_fc_optSomeL :
    (repEnums []).findConstructor? "OptCellL" "Some" = some ⟨"Some", [.mutPtr (.enum "CellL")]⟩ := rfl
private theorem repEnums0_fc_optNone :
    (repEnums []).findConstructor? "OptCell" "None" = some ⟨"None", []⟩ := rfl
private theorem repEnums0_fc_optSlotS :
    (repEnums []).findConstructor? "OptCell" "SomeS" = some ⟨"SomeS", [.mutPtr (.enum "CellS")]⟩ := rfl
private theorem repEnums0_fc_optSlotM :
    (repEnums []).findConstructor? "OptCell" "SomeM" = some ⟨"SomeM", [.mutPtr (.enum "CellM")]⟩ := rfl
private theorem repEnums0_fc_optSlotL :
    (repEnums []).findConstructor? "OptCell" "SomeL" = some ⟨"SomeL", [.mutPtr (.enum "CellL")]⟩ := rfl
private theorem repEnums0_fc_valN :
    (repEnums []).findConstructor? "Val" "N" = some ⟨"N", [.field, .field]⟩ := rfl
private theorem repEnums0_fc_valE :
    (repEnums []).findConstructor? "Val" "E" = some ⟨"E", []⟩ := rfl
private theorem repEnums0_fc_valC0 :
    (repEnums []).findConstructor? "Val" "C0" = some ⟨"C0", [.field]⟩ := rfl
private theorem repEnums0_fc_valArr0 :
    (repEnums []).findConstructor? "Val" "Arr0" = some ⟨"Arr0", []⟩ := rfl
private theorem repEnums0_fc_valPS :
    (repEnums []).findConstructor? "Val" "PS" = some ⟨"PS", [.mutPtr (.enum "CellS")]⟩ := rfl
private theorem repEnums0_fc_valPM :
    (repEnums []).findConstructor? "Val" "PM" = some ⟨"PM", [.mutPtr (.enum "CellM")]⟩ := rfl
private theorem repEnums0_fc_valPL :
    (repEnums []).findConstructor? "Val" "PL" = some ⟨"PL", [.mutPtr (.enum "CellL")]⟩ := rfl
private theorem repEnums0_fc_bodyShellS :
    (repEnums []).findConstructor? "ObjBodyS" "Shell" = some ⟨"Shell", []⟩ := rfl
private theorem repEnums0_fc_bodyShellM :
    (repEnums []).findConstructor? "ObjBodyM" "Shell" = some ⟨"Shell", []⟩ := rfl
private theorem repEnums0_fc_bodyShellL :
    (repEnums []).findConstructor? "ObjBodyL" "Shell" = some ⟨"Shell", []⟩ := rfl
private theorem repEnums0_fc_bodyArr :
    (repEnums []).findConstructor? "ObjBodyS" "Arr" =
      some ⟨"Arr", [.field, .mutSlice (.enum "Val")]⟩ := rfl
private theorem repEnums0_fc_bodyS1 :
    (repEnums []).findConstructor? "ObjBodyS" "A1" =
      some ⟨"A1", [.field, .enum "Val"]⟩ := rfl
private theorem repEnums0_fc_bodyS2 :
    (repEnums []).findConstructor? "ObjBodyS" "A2" =
      some ⟨"A2", [.field, .enum "Val", .enum "Val"]⟩ := rfl
private theorem repEnums0_fc_bodyM3 :
    (repEnums []).findConstructor? "ObjBodyM" "A3" =
      some ⟨"A3", [.field, .enum "Val", .enum "Val", .enum "Val"]⟩ := rfl
private theorem repEnums0_fc_bodyM4 :
    (repEnums []).findConstructor? "ObjBodyM" "A4" =
      some ⟨"A4", [.field, .enum "Val", .enum "Val", .enum "Val", .enum "Val"]⟩ := rfl
private theorem repEnums0_fc_bodyM5 :
    (repEnums []).findConstructor? "ObjBodyM" "A5" =
      some ⟨"A5", [.field, .enum "Val", .enum "Val", .enum "Val", .enum "Val", .enum "Val"]⟩ := rfl
private theorem repEnums0_fc_cellLiveS :
    (repEnums []).findConstructor? "CellS" "Live" = some ⟨"Live", [.field, .enum "ObjBodyS"]⟩ := rfl
private theorem repEnums0_fc_cellLiveM :
    (repEnums []).findConstructor? "CellM" "Live" = some ⟨"Live", [.field, .enum "ObjBodyM"]⟩ := rfl
private theorem repEnums0_fc_cellLiveL :
    (repEnums []).findConstructor? "CellL" "Live" = some ⟨"Live", [.field, .enum "ObjBodyL"]⟩ := rfl
private theorem repEnums0_fc_cellFreeS :
    (repEnums []).findConstructor? "CellS" "Free" = some ⟨"Free", [.enum "OptCellS"]⟩ := rfl
private theorem repEnums0_fc_cellFreeM :
    (repEnums []).findConstructor? "CellM" "Free" = some ⟨"Free", [.enum "OptCellM"]⟩ := rfl
private theorem repEnums0_fc_cellFreeL :
    (repEnums []).findConstructor? "CellL" "Free" = some ⟨"Free", [.enum "OptCellL"]⟩ := rfl

private theorem repEnums0_cn_field : MutTy.field.checkNames (repEnums []) = .ok () := by
  simp [MutTy.checkNames]
private theorem repEnums0_cn_unit : (MutTy.tuple []).checkNames (repEnums []) = .ok () := by
  simp [MutTy.checkNames]
private theorem repEnums0_cn_optCellS : (MutTy.enum "OptCellS").checkNames (repEnums []) = .ok () := by
  simp [MutTy.checkNames, MutDeclarations.findEnum?, repEnums, optCellSDecl, optCellSEnumName]
private theorem repEnums0_cn_optCellM : (MutTy.enum "OptCellM").checkNames (repEnums []) = .ok () := by
  simp [MutTy.checkNames, MutDeclarations.findEnum?, repEnums, optCellSDecl, optCellMDecl,
    optCellSEnumName, optCellMEnumName]
private theorem repEnums0_cn_optCellL : (MutTy.enum "OptCellL").checkNames (repEnums []) = .ok () := by
  simp [MutTy.checkNames, MutDeclarations.findEnum?, repEnums, optCellSDecl, optCellMDecl,
    optCellLDecl, optCellSEnumName, optCellMEnumName, optCellLEnumName]
private theorem repEnums0_cn_freeLists :
    (MutTy.tuple [.enum "OptCellS", .enum "OptCellM", .enum "OptCellL"]).checkNames (repEnums []) = .ok () := by
  simp [MutTy.checkNames, repEnums0_cn_optCellS, repEnums0_cn_optCellM, repEnums0_cn_optCellL,
    bind, Except.bind, pure, Except.pure]
private theorem repEnums0_cn_mutFreeLists :
    (MutTy.mutPtr (.tuple [.enum "OptCellS", .enum "OptCellM", .enum "OptCellL"])).checkNames (repEnums []) = .ok () := by
  simp [MutTy.checkNames, repEnums0_cn_freeLists]
private theorem repEnums0_cn_optCell : (MutTy.enum "OptCell").checkNames (repEnums []) = .ok () := by
  simp [MutTy.checkNames, MutDeclarations.findEnum?, repEnums,
    optCellSDecl, optCellMDecl, optCellLDecl, optCellDecl,
    optCellSEnumName, optCellMEnumName, optCellLEnumName, optCellEnumName]
private theorem repEnums0_cn_val : (MutTy.enum "Val").checkNames (repEnums []) = .ok () := by
  simp [MutTy.checkNames, MutDeclarations.findEnum?, repEnums,
    optCellSDecl, optCellMDecl, optCellLDecl, optCellDecl, valDecl,
    optCellSEnumName, optCellMEnumName, optCellLEnumName, optCellEnumName, valEnumName]
private theorem repEnums0_cn_objBodyS : (MutTy.enum "ObjBodyS").checkNames (repEnums []) = .ok () := by
  simp [MutTy.checkNames, MutDeclarations.findEnum?, repEnums,
    optCellSDecl, optCellMDecl, optCellLDecl, optCellDecl, valDecl, objBodySDecl,
    optCellSEnumName, optCellMEnumName, optCellLEnumName, optCellEnumName, valEnumName, objBodySEnumName]
private theorem repEnums0_cn_objBodyM : (MutTy.enum "ObjBodyM").checkNames (repEnums []) = .ok () := by
  simp [MutTy.checkNames, MutDeclarations.findEnum?, repEnums,
    optCellSDecl, optCellMDecl, optCellLDecl, optCellDecl, valDecl, objBodySDecl, objBodyMDecl,
    optCellSEnumName, optCellMEnumName, optCellLEnumName, optCellEnumName, valEnumName,
    objBodySEnumName, objBodyMEnumName]
private theorem repEnums0_cn_objBodyL : (MutTy.enum "ObjBodyL").checkNames (repEnums []) = .ok () := by
  simp [MutTy.checkNames, MutDeclarations.findEnum?, repEnums,
    optCellSDecl, optCellMDecl, optCellLDecl, optCellDecl, valDecl,
    objBodySDecl, objBodyMDecl, objBodyLDecl,
    optCellSEnumName, optCellMEnumName, optCellLEnumName, optCellEnumName, valEnumName,
    objBodySEnumName, objBodyMEnumName, objBodyLEnumName]
private theorem repEnums0_cn_cellS : (MutTy.enum "CellS").checkNames (repEnums []) = .ok () := by
  simp [MutTy.checkNames, MutDeclarations.findEnum?, repEnums,
    optCellSDecl, optCellMDecl, optCellLDecl, optCellDecl, valDecl,
    objBodySDecl, objBodyMDecl, objBodyLDecl, cellSDecl,
    optCellSEnumName, optCellMEnumName, optCellLEnumName, optCellEnumName, valEnumName,
    objBodySEnumName, objBodyMEnumName, objBodyLEnumName, cellSEnumName]
private theorem repEnums0_cn_cellM : (MutTy.enum "CellM").checkNames (repEnums []) = .ok () := by
  simp [MutTy.checkNames, MutDeclarations.findEnum?, repEnums,
    optCellSDecl, optCellMDecl, optCellLDecl, optCellDecl, valDecl,
    objBodySDecl, objBodyMDecl, objBodyLDecl, cellSDecl, cellMDecl,
    optCellSEnumName, optCellMEnumName, optCellLEnumName, optCellEnumName, valEnumName,
    objBodySEnumName, objBodyMEnumName, objBodyLEnumName, cellSEnumName, cellMEnumName]
private theorem repEnums0_cn_cellL : (MutTy.enum "CellL").checkNames (repEnums []) = .ok () := by
  simp [MutTy.checkNames, MutDeclarations.findEnum?, repEnums,
    optCellSDecl, optCellMDecl, optCellLDecl, optCellDecl, valDecl,
    objBodySDecl, objBodyMDecl, objBodyLDecl, cellSDecl, cellMDecl, cellLDecl,
    optCellSEnumName, optCellMEnumName, optCellLEnumName, optCellEnumName, valEnumName,
    objBodySEnumName, objBodyMEnumName, objBodyLEnumName, cellSEnumName, cellMEnumName, cellLEnumName]
private theorem repEnums0_cn_mutCellS : (MutTy.mutPtr (.enum "CellS")).checkNames (repEnums []) = .ok () := by
  simp [MutTy.checkNames, repEnums0_cn_cellS]
private theorem repEnums0_cn_mutCellM : (MutTy.mutPtr (.enum "CellM")).checkNames (repEnums []) = .ok () := by
  simp [MutTy.checkNames, repEnums0_cn_cellM]
private theorem repEnums0_cn_mutCellL : (MutTy.mutPtr (.enum "CellL")).checkNames (repEnums []) = .ok () := by
  simp [MutTy.checkNames, repEnums0_cn_cellL]
private theorem repEnums0_cn_mutValSlice : (MutTy.mutSlice (.enum "Val")).checkNames (repEnums []) = .ok () := by
  simp [MutTy.checkNames, repEnums0_cn_val]
private theorem repEnums0_cn_pairField :
    (MutTy.tuple [.field, .field]).checkNames (repEnums []) = .ok () := by
  simp [MutTy.checkNames, bind, Except.bind, pure, Except.pure]

private theorem patternTypes_wildcard {α : Type} (decls : MutDeclarations) (c : String) (ty : MutTy) :
    patternTypes decls c (.wildcard : MutPattern α) ty = .ok [] := by
  simp [patternTypes, pure, Except.pure]
private theorem patternTypes_bind {α : Type} (decls : MutDeclarations) (c x : String) (ty : MutTy) :
    patternTypes decls c (.bind x : MutPattern α) ty = .ok [(x, ty)] := by
  simp [patternTypes, pure, Except.pure]
private theorem patternTypes_literal {α : Type} (decls : MutDeclarations) (c : String) (v : α) :
    patternTypes decls c (.literal v) .field = .ok [] := by
  simp [patternTypes, requireType, bind, Except.bind, pure, Except.pure]
private theorem patternTypes_tuple2 {α : Type} (decls : MutDeclarations) (c : String)
    (p1 p2 : MutPattern α) (t1 t2 : MutTy) :
    patternTypes decls c (.tuple [p1, p2]) (.tuple [t1, t2]) =
      (do
        let b1 ← patternTypes decls c p1 t1
        let b2 ← patternTypes decls c p2 t2
        pure (b1 ++ b2)) := by
  simp [patternTypes, patternTypesList, bind, Except.bind, pure, Except.pure]
  cases patternTypes decls c p1 t1 <;> simp
  cases patternTypes decls c p2 t2 <;> simp
private theorem patternTypes_tuple3 {α : Type} (decls : MutDeclarations) (c : String)
    (p1 p2 p3 : MutPattern α) (t1 t2 t3 : MutTy) :
    patternTypes decls c (.tuple [p1, p2, p3]) (.tuple [t1, t2, t3]) =
      (do
        let b1 ← patternTypes decls c p1 t1
        let b2 ← patternTypes decls c p2 t2
        let b3 ← patternTypes decls c p3 t3
        pure (b1 ++ (b2 ++ b3))) := by
  simp [patternTypes, patternTypesList, bind, Except.bind, pure, Except.pure]
  cases patternTypes decls c p1 t1 <;> simp
  cases patternTypes decls c p2 t2 <;> simp
  cases patternTypes decls c p3 t3 <;> simp
private theorem patternTypes_tuple4 {α : Type} (decls : MutDeclarations) (c : String)
    (p1 p2 p3 p4 : MutPattern α) (t1 t2 t3 t4 : MutTy) :
    patternTypes decls c (.tuple [p1, p2, p3, p4]) (.tuple [t1, t2, t3, t4]) =
      (do
        let b1 ← patternTypes decls c p1 t1
        let b2 ← patternTypes decls c p2 t2
        let b3 ← patternTypes decls c p3 t3
        let b4 ← patternTypes decls c p4 t4
        pure (b1 ++ (b2 ++ (b3 ++ b4)))) := by
  simp [patternTypes, patternTypesList, bind, Except.bind, pure, Except.pure]
  cases patternTypes decls c p1 t1 <;> simp
  cases patternTypes decls c p2 t2 <;> simp
  cases patternTypes decls c p3 t3 <;> simp
  cases patternTypes decls c p4 t4 <;> simp
private theorem patternTypes_pOptNoneS (c : String) :
    patternTypes (repEnums []) c (pOptNoneOf .small) (.enum "OptCellS") = .ok [] := by
  simp [pOptNoneOf, optCellEnumNameOf, optCellSEnumName, patternTypes, patternTypesList,
    requireType, repEnums0_fc_optNoneS, bind, Except.bind, pure, Except.pure]
private theorem patternTypes_pOptNoneM (c : String) :
    patternTypes (repEnums []) c (pOptNoneOf .medium) (.enum "OptCellM") = .ok [] := by
  simp [pOptNoneOf, optCellEnumNameOf, optCellMEnumName, patternTypes, patternTypesList,
    requireType, repEnums0_fc_optNoneM, bind, Except.bind, pure, Except.pure]
private theorem patternTypes_pOptNoneL (c : String) :
    patternTypes (repEnums []) c (pOptNoneOf .large) (.enum "OptCellL") = .ok [] := by
  simp [pOptNoneOf, optCellEnumNameOf, optCellLEnumName, patternTypes, patternTypesList,
    requireType, repEnums0_fc_optNoneL, bind, Except.bind, pure, Except.pure]
private theorem patternTypes_pOptSomeS (c : String) (p : MutPattern Nat) :
    patternTypes (repEnums []) c (pOptSomeOf .small p) (.enum "OptCellS") =
      patternTypes (repEnums []) c p (.mutPtr (.enum "CellS")) := by
  simp [pOptSomeOf, optCellEnumNameOf, optCellSEnumName, patternTypes, patternTypesList,
    requireType, repEnums0_fc_optSomeS, bind, Except.bind, pure, Except.pure]
  cases patternTypes (repEnums []) c p (.mutPtr (.enum "CellS")) <;> simp
private theorem patternTypes_pOptSomeM (c : String) (p : MutPattern Nat) :
    patternTypes (repEnums []) c (pOptSomeOf .medium p) (.enum "OptCellM") =
      patternTypes (repEnums []) c p (.mutPtr (.enum "CellM")) := by
  simp [pOptSomeOf, optCellEnumNameOf, optCellMEnumName, patternTypes, patternTypesList,
    requireType, repEnums0_fc_optSomeM, bind, Except.bind, pure, Except.pure]
  cases patternTypes (repEnums []) c p (.mutPtr (.enum "CellM")) <;> simp
private theorem patternTypes_pOptSomeL (c : String) (p : MutPattern Nat) :
    patternTypes (repEnums []) c (pOptSomeOf .large p) (.enum "OptCellL") =
      patternTypes (repEnums []) c p (.mutPtr (.enum "CellL")) := by
  simp [pOptSomeOf, optCellEnumNameOf, optCellLEnumName, patternTypes, patternTypesList,
    requireType, repEnums0_fc_optSomeL, bind, Except.bind, pure, Except.pure]
  cases patternTypes (repEnums []) c p (.mutPtr (.enum "CellL")) <;> simp
private theorem patternTypes_pOptNone (c : String) :
    patternTypes (repEnums []) c pOptNone (.enum "OptCell") = .ok [] := by
  simp [pOptNone, optCellEnumName, patternTypes, patternTypesList, requireType,
    repEnums0_fc_optNone, bind, Except.bind, pure, Except.pure]
private theorem patternTypes_pOptSlotS (c : String) (p : MutPattern Nat) :
    patternTypes (repEnums []) c (pOptSomeS p) (.enum "OptCell") =
      patternTypes (repEnums []) c p (.mutPtr (.enum "CellS")) := by
  simp [pOptSomeS, pOptSomeSlotOf, optCellEnumName, optSomeCtorOf, patternTypes, patternTypesList,
    requireType, repEnums0_fc_optSlotS, bind, Except.bind, pure, Except.pure]
  cases patternTypes (repEnums []) c p (.mutPtr (.enum "CellS")) <;> simp
private theorem patternTypes_pOptSlotM (c : String) (p : MutPattern Nat) :
    patternTypes (repEnums []) c (pOptSomeM p) (.enum "OptCell") =
      patternTypes (repEnums []) c p (.mutPtr (.enum "CellM")) := by
  simp [pOptSomeM, pOptSomeSlotOf, optCellEnumName, optSomeCtorOf, patternTypes, patternTypesList,
    requireType, repEnums0_fc_optSlotM, bind, Except.bind, pure, Except.pure]
  cases patternTypes (repEnums []) c p (.mutPtr (.enum "CellM")) <;> simp
private theorem patternTypes_pOptSlotL (c : String) (p : MutPattern Nat) :
    patternTypes (repEnums []) c (pOptSomeL p) (.enum "OptCell") =
      patternTypes (repEnums []) c p (.mutPtr (.enum "CellL")) := by
  simp [pOptSomeL, pOptSomeSlotOf, optCellEnumName, optSomeCtorOf, patternTypes, patternTypesList,
    requireType, repEnums0_fc_optSlotL, bind, Except.bind, pure, Except.pure]
  cases patternTypes (repEnums []) c p (.mutPtr (.enum "CellL")) <;> simp
private theorem patternTypes_pValN (c : String) (p1 p2 : MutPattern Nat) :
    patternTypes (repEnums []) c (pValN p1 p2) (.enum "Val") =
      (do
        let b1 ← patternTypes (repEnums []) c p1 .field
        let b2 ← patternTypes (repEnums []) c p2 .field
        pure (b1 ++ b2)) := by
  simp [pValN, valEnumName, patternTypes, patternTypesList, requireType,
    repEnums0_fc_valN, bind, Except.bind, pure, Except.pure]
  cases patternTypes (repEnums []) c p1 .field <;> simp
  cases patternTypes (repEnums []) c p2 .field <;> simp
private theorem patternTypes_pValC0 (c : String) (p : MutPattern Nat) :
    patternTypes (repEnums []) c (pValC0 p) (.enum "Val") =
      patternTypes (repEnums []) c p .field := by
  simp [pValC0, valEnumName, patternTypes, patternTypesList, requireType,
    repEnums0_fc_valC0, bind, Except.bind, pure, Except.pure]
  cases patternTypes (repEnums []) c p .field <;> simp
private theorem patternTypes_pValArr0 (c : String) :
    patternTypes (repEnums []) c pValArr0 (.enum "Val") = .ok [] := by
  simp [pValArr0, valEnumName, patternTypes, patternTypesList, requireType,
    repEnums0_fc_valArr0, bind, Except.bind, pure, Except.pure]
private theorem patternTypes_pValPS (c : String) (p : MutPattern Nat) :
    patternTypes (repEnums []) c (pValPS p) (.enum "Val") =
      patternTypes (repEnums []) c p (.mutPtr (.enum "CellS")) := by
  simp [pValPS, pValPtrOf, valEnumName, valPtrCtorOf, patternTypes, patternTypesList,
    requireType, repEnums0_fc_valPS, bind, Except.bind, pure, Except.pure]
  cases patternTypes (repEnums []) c p (.mutPtr (.enum "CellS")) <;> simp
private theorem patternTypes_pValPM (c : String) (p : MutPattern Nat) :
    patternTypes (repEnums []) c (pValPM p) (.enum "Val") =
      patternTypes (repEnums []) c p (.mutPtr (.enum "CellM")) := by
  simp [pValPM, pValPtrOf, valEnumName, valPtrCtorOf, patternTypes, patternTypesList,
    requireType, repEnums0_fc_valPM, bind, Except.bind, pure, Except.pure]
  cases patternTypes (repEnums []) c p (.mutPtr (.enum "CellM")) <;> simp
private theorem patternTypes_pValPL (c : String) (p : MutPattern Nat) :
    patternTypes (repEnums []) c (pValPL p) (.enum "Val") =
      patternTypes (repEnums []) c p (.mutPtr (.enum "CellL")) := by
  simp [pValPL, pValPtrOf, valEnumName, valPtrCtorOf, patternTypes, patternTypesList,
    requireType, repEnums0_fc_valPL, bind, Except.bind, pure, Except.pure]
  cases patternTypes (repEnums []) c p (.mutPtr (.enum "CellL")) <;> simp
private theorem patternTypes_pCellLiveS (c : String) (p1 p2 : MutPattern Nat) :
    patternTypes (repEnums []) c (pCellLiveOf .small p1 p2) (.enum "CellS") =
      (do
        let b1 ← patternTypes (repEnums []) c p1 .field
        let b2 ← patternTypes (repEnums []) c p2 (.enum "ObjBodyS")
        pure (b1 ++ b2)) := by
  simp [pCellLiveOf, cellEnumNameOf, cellSEnumName, patternTypes, patternTypesList,
    requireType, repEnums0_fc_cellLiveS, bind, Except.bind, pure, Except.pure]
  cases patternTypes (repEnums []) c p1 .field <;> simp
  cases patternTypes (repEnums []) c p2 (.enum "ObjBodyS") <;> simp
private theorem patternTypes_pCellLiveM (c : String) (p1 p2 : MutPattern Nat) :
    patternTypes (repEnums []) c (pCellLiveOf .medium p1 p2) (.enum "CellM") =
      (do
        let b1 ← patternTypes (repEnums []) c p1 .field
        let b2 ← patternTypes (repEnums []) c p2 (.enum "ObjBodyM")
        pure (b1 ++ b2)) := by
  simp [pCellLiveOf, cellEnumNameOf, cellMEnumName, patternTypes, patternTypesList,
    requireType, repEnums0_fc_cellLiveM, bind, Except.bind, pure, Except.pure]
  cases patternTypes (repEnums []) c p1 .field <;> simp
  cases patternTypes (repEnums []) c p2 (.enum "ObjBodyM") <;> simp
private theorem patternTypes_pCellLiveL (c : String) (p1 p2 : MutPattern Nat) :
    patternTypes (repEnums []) c (pCellLiveOf .large p1 p2) (.enum "CellL") =
      (do
        let b1 ← patternTypes (repEnums []) c p1 .field
        let b2 ← patternTypes (repEnums []) c p2 (.enum "ObjBodyL")
        pure (b1 ++ b2)) := by
  simp [pCellLiveOf, cellEnumNameOf, cellLEnumName, patternTypes, patternTypesList,
    requireType, repEnums0_fc_cellLiveL, bind, Except.bind, pure, Except.pure]
  cases patternTypes (repEnums []) c p1 .field <;> simp
  cases patternTypes (repEnums []) c p2 (.enum "ObjBodyL") <;> simp
private theorem patternTypes_pCellFreeS (c : String) (p : MutPattern Nat) :
    patternTypes (repEnums []) c (pCellFreeOf .small p) (.enum "CellS") =
      patternTypes (repEnums []) c p (.enum "OptCellS") := by
  simp [pCellFreeOf, cellEnumNameOf, cellSEnumName, patternTypes, patternTypesList,
    requireType, repEnums0_fc_cellFreeS, bind, Except.bind, pure, Except.pure]
  cases patternTypes (repEnums []) c p (.enum "OptCellS") <;> simp
private theorem patternTypes_pCellFreeM (c : String) (p : MutPattern Nat) :
    patternTypes (repEnums []) c (pCellFreeOf .medium p) (.enum "CellM") =
      patternTypes (repEnums []) c p (.enum "OptCellM") := by
  simp [pCellFreeOf, cellEnumNameOf, cellMEnumName, patternTypes, patternTypesList,
    requireType, repEnums0_fc_cellFreeM, bind, Except.bind, pure, Except.pure]
  cases patternTypes (repEnums []) c p (.enum "OptCellM") <;> simp
private theorem patternTypes_pCellFreeL (c : String) (p : MutPattern Nat) :
    patternTypes (repEnums []) c (pCellFreeOf .large p) (.enum "CellL") =
      patternTypes (repEnums []) c p (.enum "OptCellL") := by
  simp [pCellFreeOf, cellEnumNameOf, cellLEnumName, patternTypes, patternTypesList,
    requireType, repEnums0_fc_cellFreeL, bind, Except.bind, pure, Except.pure]
  cases patternTypes (repEnums []) c p (.enum "OptCellL") <;> simp
private theorem patternTypes_pBodyShellS (c : String) :
    patternTypes (repEnums []) c (pBodyShellOf .small) (.enum "ObjBodyS") = .ok [] := by
  simp [pBodyShellOf, objBodyEnumNameOf, objBodySEnumName, patternTypes, patternTypesList,
    requireType, repEnums0_fc_bodyShellS, bind, Except.bind, pure, Except.pure]
private theorem patternTypes_pBodyShellM (c : String) :
    patternTypes (repEnums []) c (pBodyShellOf .medium) (.enum "ObjBodyM") = .ok [] := by
  simp [pBodyShellOf, objBodyEnumNameOf, objBodyMEnumName, patternTypes, patternTypesList,
    requireType, repEnums0_fc_bodyShellM, bind, Except.bind, pure, Except.pure]
private theorem patternTypes_pBodyShellL (c : String) :
    patternTypes (repEnums []) c (pBodyShellOf .large) (.enum "ObjBodyL") = .ok [] := by
  simp [pBodyShellOf, objBodyEnumNameOf, objBodyLEnumName, patternTypes, patternTypesList,
    requireType, repEnums0_fc_bodyShellL, bind, Except.bind, pure, Except.pure]
private theorem patternTypes_pBodyArr (c : String) (p1 p2 : MutPattern Nat) :
    patternTypes (repEnums []) c (pBodyArr p1 p2) (.enum "ObjBodyS") =
      (do
        let b1 ← patternTypes (repEnums []) c p1 .field
        let b2 ← patternTypes (repEnums []) c p2 (.mutSlice (.enum "Val"))
        pure (b1 ++ b2)) := by
  simp [pBodyArr, objBodySEnumName, patternTypes, patternTypesList, requireType,
    repEnums0_fc_bodyArr, bind, Except.bind, pure, Except.pure]
  cases patternTypes (repEnums []) c p1 .field <;> simp
  cases patternTypes (repEnums []) c p2 (.mutSlice (.enum "Val")) <;> simp
private theorem natDigits_1 : natDigits 1 = ['1'] := by unfold natDigits; rfl
private theorem natDigits_2 : natDigits 2 = ['2'] := by unfold natDigits; rfl
private theorem natDigits_3 : natDigits 3 = ['3'] := by unfold natDigits; rfl
private theorem natDigits_4 : natDigits 4 = ['4'] := by unfold natDigits; rfl
private theorem natDigits_5 : natDigits 5 = ['5'] := by unfold natDigits; rfl

private theorem patternTypes_pBodyS1 (c : String) (p0 p1 : MutPattern Nat) :
    patternTypes (repEnums []) c (pBodyArity .small 1 p0 [p1]) (.enum "ObjBodyS") =
      (do
        let b0 ← patternTypes (repEnums []) c p0 .field
        let b1 ← patternTypes (repEnums []) c p1 (.enum "Val")
        pure (b0 ++ b1)) := by
  simp [pBodyArity, objBodyEnumNameOf, objBodySEnumName, arityCtorName, natDigits_1,
    patternTypes, patternTypesList, requireType, repEnums0_fc_bodyS1,
    bind, Except.bind, pure, Except.pure]
  cases patternTypes (repEnums []) c p0 .field <;> simp
  cases patternTypes (repEnums []) c p1 (.enum "Val") <;> simp
private theorem patternTypes_pBodyS2 (c : String) (p0 p1 p2 : MutPattern Nat) :
    patternTypes (repEnums []) c (pBodyArity .small 2 p0 [p1, p2]) (.enum "ObjBodyS") =
      (do
        let b0 ← patternTypes (repEnums []) c p0 .field
        let b1 ← patternTypes (repEnums []) c p1 (.enum "Val")
        let b2 ← patternTypes (repEnums []) c p2 (.enum "Val")
        pure (b0 ++ (b1 ++ b2))) := by
  simp [pBodyArity, objBodyEnumNameOf, objBodySEnumName, arityCtorName, natDigits_2,
    patternTypes, patternTypesList, requireType, repEnums0_fc_bodyS2,
    bind, Except.bind, pure, Except.pure]
  cases patternTypes (repEnums []) c p0 .field <;> simp
  cases patternTypes (repEnums []) c p1 (.enum "Val") <;> simp
  cases patternTypes (repEnums []) c p2 (.enum "Val") <;> simp
private theorem patternTypes_pBodyM3 (c : String) (p0 p1 p2 p3 : MutPattern Nat) :
    patternTypes (repEnums []) c (pBodyArity .medium 3 p0 [p1, p2, p3]) (.enum "ObjBodyM") =
      (do
        let b0 ← patternTypes (repEnums []) c p0 .field
        let b1 ← patternTypes (repEnums []) c p1 (.enum "Val")
        let b2 ← patternTypes (repEnums []) c p2 (.enum "Val")
        let b3 ← patternTypes (repEnums []) c p3 (.enum "Val")
        pure (b0 ++ (b1 ++ (b2 ++ b3)))) := by
  simp [pBodyArity, objBodyEnumNameOf, objBodyMEnumName, arityCtorName, natDigits_3,
    patternTypes, patternTypesList, requireType, repEnums0_fc_bodyM3,
    bind, Except.bind, pure, Except.pure]
  cases patternTypes (repEnums []) c p0 .field <;> simp
  cases patternTypes (repEnums []) c p1 (.enum "Val") <;> simp
  cases patternTypes (repEnums []) c p2 (.enum "Val") <;> simp
  cases patternTypes (repEnums []) c p3 (.enum "Val") <;> simp
private theorem patternTypes_pBodyM4 (c : String) (p0 p1 p2 p3 p4 : MutPattern Nat) :
    patternTypes (repEnums []) c (pBodyArity .medium 4 p0 [p1, p2, p3, p4]) (.enum "ObjBodyM") =
      (do
        let b0 ← patternTypes (repEnums []) c p0 .field
        let b1 ← patternTypes (repEnums []) c p1 (.enum "Val")
        let b2 ← patternTypes (repEnums []) c p2 (.enum "Val")
        let b3 ← patternTypes (repEnums []) c p3 (.enum "Val")
        let b4 ← patternTypes (repEnums []) c p4 (.enum "Val")
        pure (b0 ++ (b1 ++ (b2 ++ (b3 ++ b4))))) := by
  simp [pBodyArity, objBodyEnumNameOf, objBodyMEnumName, arityCtorName, natDigits_4,
    patternTypes, patternTypesList, requireType, repEnums0_fc_bodyM4,
    bind, Except.bind, pure, Except.pure]
  cases patternTypes (repEnums []) c p0 .field <;> simp
  cases patternTypes (repEnums []) c p1 (.enum "Val") <;> simp
  cases patternTypes (repEnums []) c p2 (.enum "Val") <;> simp
  cases patternTypes (repEnums []) c p3 (.enum "Val") <;> simp
  cases patternTypes (repEnums []) c p4 (.enum "Val") <;> simp
private theorem patternTypes_pBodyM5 (c : String) (p0 p1 p2 p3 p4 p5 : MutPattern Nat) :
    patternTypes (repEnums []) c (pBodyArity .medium 5 p0 [p1, p2, p3, p4, p5]) (.enum "ObjBodyM") =
      (do
        let b0 ← patternTypes (repEnums []) c p0 .field
        let b1 ← patternTypes (repEnums []) c p1 (.enum "Val")
        let b2 ← patternTypes (repEnums []) c p2 (.enum "Val")
        let b3 ← patternTypes (repEnums []) c p3 (.enum "Val")
        let b4 ← patternTypes (repEnums []) c p4 (.enum "Val")
        let b5 ← patternTypes (repEnums []) c p5 (.enum "Val")
        pure (b0 ++ (b1 ++ (b2 ++ (b3 ++ (b4 ++ b5)))))) := by
  simp [pBodyArity, objBodyEnumNameOf, objBodyMEnumName, arityCtorName, natDigits_5,
    patternTypes, patternTypesList, requireType, repEnums0_fc_bodyM5,
    bind, Except.bind, pure, Except.pure]
  cases patternTypes (repEnums []) c p0 .field <;> simp
  cases patternTypes (repEnums []) c p1 (.enum "Val") <;> simp
  cases patternTypes (repEnums []) c p2 (.enum "Val") <;> simp
  cases patternTypes (repEnums []) c p3 (.enum "Val") <;> simp
  cases patternTypes (repEnums []) c p4 (.enum "Val") <;> simp
  cases patternTypes (repEnums []) c p5 (.enum "Val") <;> simp

private theorem inferType_trapAssert (prog : MutProgram Nat) (c : String) (m : Bool)
    (locs : List (String × MutTy)) (msg : String) :
    inferType prog c m locs (trapAssert msg) = .ok (.tuple []) := by
  simp [trapAssert, litE, inferType, requireType, requirePointerFree_field_nv,
    bind, Except.bind, pure, Except.pure]

private theorem inferType_trapFieldE (prog : MutProgram Nat) (c : String) (m : Bool)
    (locs : List (String × MutTy)) (msg : String) :
    inferType prog c m locs (trapFieldE msg) = .ok .field := by
  simp [trapFieldE, seqE, litE, inferType, inferType_trapAssert,
    checkPattern, patternTypes_wildcard, findDuplicate,
    bind, Except.bind, pure, Except.pure]

private theorem inferType_trapValE {prog : MutProgram Nat} (hen : prog.enums = repEnums [])
    (c : String) (m : Bool) (locs : List (String × MutTy)) (msg : String) :
    inferType prog c m locs (trapValE msg) = .ok (.enum "Val") := by
  simp [trapValE, seqE, valEE, valEnumName, inferType, inferType_trapAssert,
    checkPattern, patternTypes_wildcard, findDuplicate,
    hen, repEnums0_fc_valE, inferTypes, bind, Except.bind, pure, Except.pure]

private theorem inferType_trapU64E (prog : MutProgram Nat) (c : String) (m : Bool)
    (locs : List (String × MutTy)) (msg : String) :
    inferType prog c m locs (trapU64E msg) = .ok (.tuple [.field, .field]) := by
  simp [trapU64E, seqE, litE, inferType, inferType_trapAssert,
    checkPattern, patternTypes_wildcard, findDuplicate,
    inferTypes, bind, Except.bind, pure, Except.pure]

private abbrev nvFLTy : MutTy :=
  .mutPtr (.tuple [.enum "OptCellS", .enum "OptCellM", .enum "OptCellL"])

private theorem nvP0_sig_f0 :
    nvP0.findSignature? "f0" = some ⟨[("fl", nvFLTy)], .enum "Val", true⟩ :=
  nvP0_sig_of_mem (func := nvF0Fn) (by simp [nvP0, nvProg])
private theorem nvP0_sig_field_of_u64 :
    nvP0.findSignature? "p_field_of_u64" = some ⟨[("lo", .field), ("hi", .field)], .field, false⟩ :=
  nvP0_sig_of_mem (func := PrimSpec.pFieldOfU64) (by simp [nvP0, nvProg, defaultPrimFns, PrimSpec.primFunctions])
private theorem nvP0_sig_add31 :
    nvP0.findSignature? "p_add31" = some ⟨[("a", .field), ("b", .field)], .field, false⟩ :=
  nvP0_sig_of_mem (func := PrimSpec.pAdd31) (by simp [nvP0, nvProg, defaultPrimFns, PrimSpec.primFunctions])
private theorem nvP0_sig_blt31 :
    nvP0.findSignature? "p_blt31" = some ⟨[("a", .field), ("b", .field)], .field, false⟩ :=
  nvP0_sig_of_mem (func := PrimSpec.pBlt31) (by simp [nvP0, nvProg, defaultPrimFns, PrimSpec.primFunctions])
private theorem nvP0_sig_range31 :
    nvP0.findSignature? "p_range31" = some ⟨[("x", .field)], .tuple [], false⟩ :=
  nvP0_sig_of_mem (func := PrimSpec.range31) (by simp [nvP0, nvProg, defaultPrimFns, PrimSpec.primFunctions])
private theorem nvP0_sig_blt :
    nvP0.findSignature? "p_blt" =
      some ⟨[("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)], .field, false⟩ :=
  nvP0_sig_of_mem (func := PrimSpec.pBlt) (by simp [nvP0, nvProg, defaultPrimFns, PrimSpec.primFunctions])
private theorem nvP0_sig_mul :
    nvP0.findSignature? "p_mul" =
      some ⟨[("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)],
        .tuple [.field, .field], false⟩ :=
  nvP0_sig_of_mem (func := PrimSpec.pMul) (by simp [nvP0, nvProg, defaultPrimFns, PrimSpec.primFunctions])
private theorem nvP0_sig_mod :
    nvP0.findSignature? "p_mod" =
      some ⟨[("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)],
        .tuple [.field, .field], false⟩ :=
  nvP0_sig_of_mem (func := PrimSpec.pMod) (by simp [nvP0, nvProg, defaultPrimFns, PrimSpec.primFunctions])
private theorem nvP0_sig_divmod :
    nvP0.findSignature? "p_u64_divmod" =
      some ⟨[("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)],
        .tuple [.field, .field, .field, .field], false⟩ :=
  nvP0_sig_of_mem (func := PrimSpec.pU64DivMod) (by simp [nvP0, nvProg, defaultPrimFns, PrimSpec.primFunctions])
private theorem nvP0_sig_gcd :
    nvP0.findSignature? "p_gcd" =
      some ⟨[("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)],
        .tuple [.field, .field], false⟩ :=
  nvP0_sig_of_mem (func := fn_gcd) (by simp [nvP0, nvProg, defaultPrimFns, extraPrimFunctions])
private theorem nvP0_sig_pow :
    nvP0.findSignature? "p_pow" =
      some ⟨[("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)],
        .tuple [.field, .field], false⟩ :=
  nvP0_sig_of_mem (func := fn_pow) (by simp [nvP0, nvProg, defaultPrimFns, extraPrimFunctions])
private theorem nvP0_sig_fpS :
    nvP0.findSignature? "rt_free_push_s" =
      some ⟨[("fl", nvFLTy), ("p", .mutPtr (.enum "CellS"))], .tuple [], true⟩ :=
  nvP0_sig_of_mem (func := fn_free_push_s) (by simp [nvP0, nvProg, runtimeFunctions])
private theorem nvP0_sig_fpM :
    nvP0.findSignature? "rt_free_push_m" =
      some ⟨[("fl", nvFLTy), ("p", .mutPtr (.enum "CellM"))], .tuple [], true⟩ :=
  nvP0_sig_of_mem (func := fn_free_push_m) (by simp [nvP0, nvProg, runtimeFunctions])
private theorem nvP0_sig_fpL :
    nvP0.findSignature? "rt_free_push_l" =
      some ⟨[("fl", nvFLTy), ("p", .mutPtr (.enum "CellL"))], .tuple [], true⟩ :=
  nvP0_sig_of_mem (func := fn_free_push_l) (by simp [nvP0, nvProg, runtimeFunctions])
private theorem nvP0_sig_acS :
    nvP0.findSignature? "rt_alloc_cell_s" =
      some ⟨[("fl", nvFLTy), ("body", .enum "ObjBodyS")], .mutPtr (.enum "CellS"), true⟩ :=
  nvP0_sig_of_mem (func := fn_alloc_cell_s) (by simp [nvP0, nvProg, runtimeFunctions])
private theorem nvP0_sig_acM :
    nvP0.findSignature? "rt_alloc_cell_m" =
      some ⟨[("fl", nvFLTy), ("body", .enum "ObjBodyM")], .mutPtr (.enum "CellM"), true⟩ :=
  nvP0_sig_of_mem (func := fn_alloc_cell_m) (by simp [nvP0, nvProg, runtimeFunctions])
private theorem nvP0_sig_acL :
    nvP0.findSignature? "rt_alloc_cell_l" =
      some ⟨[("fl", nvFLTy), ("body", .enum "ObjBodyL")], .mutPtr (.enum "CellL"), true⟩ :=
  nvP0_sig_of_mem (func := fn_alloc_cell_l) (by simp [nvP0, nvProg, runtimeFunctions])
private theorem nvP0_sig_inc :
    nvP0.findSignature? "rt_rc_inc" = some ⟨[("v", .enum "Val"), ("n", .field)], .tuple [], true⟩ :=
  nvP0_sig_of_mem (func := fn_rc_inc) (by simp [nvP0, nvProg, runtimeFunctions])
private theorem nvP0_sig_decS :
    nvP0.findSignature? "rt_rc_dec_s" =
      some ⟨[("fl", nvFLTy), ("p", .mutPtr (.enum "CellS"))], .tuple [], true⟩ :=
  nvP0_sig_of_mem (func := fn_rc_dec_s) (by simp [nvP0, nvProg, runtimeFunctions])
private theorem nvP0_sig_decM :
    nvP0.findSignature? "rt_rc_dec_m" =
      some ⟨[("fl", nvFLTy), ("p", .mutPtr (.enum "CellM"))], .tuple [], true⟩ :=
  nvP0_sig_of_mem (func := fn_rc_dec_m) (by simp [nvP0, nvProg, runtimeFunctions])
private theorem nvP0_sig_decL :
    nvP0.findSignature? "rt_rc_dec_l" =
      some ⟨[("fl", nvFLTy), ("p", .mutPtr (.enum "CellL"))], .tuple [], true⟩ :=
  nvP0_sig_of_mem (func := fn_rc_dec_l []) (by simp [nvP0, nvProg, runtimeFunctions])
private theorem nvP0_sig_dec :
    nvP0.findSignature? "rt_rc_dec" =
      some ⟨[("fl", nvFLTy), ("v", .enum "Val")], .tuple [], true⟩ :=
  nvP0_sig_of_mem (func := fn_rc_dec) (by simp [nvP0, nvProg, runtimeFunctions])
private theorem nvP0_sig_euS :
    nvP0.findSignature? "rt_ensure_unique_s" =
      some ⟨[("fl", nvFLTy), ("p", .mutPtr (.enum "CellS"))], .enum "Val", true⟩ :=
  nvP0_sig_of_mem (func := fn_ensure_unique_s) (by simp [nvP0, nvProg, runtimeFunctions])
private theorem nvP0_sig_euM :
    nvP0.findSignature? "rt_ensure_unique_m" =
      some ⟨[("fl", nvFLTy), ("p", .mutPtr (.enum "CellM"))], .enum "Val", true⟩ :=
  nvP0_sig_of_mem (func := fn_ensure_unique_m) (by simp [nvP0, nvProg, runtimeFunctions])
private theorem nvP0_sig_euL :
    nvP0.findSignature? "rt_ensure_unique_l" =
      some ⟨[("fl", nvFLTy), ("p", .mutPtr (.enum "CellL"))], .enum "Val", true⟩ :=
  nvP0_sig_of_mem (func := fn_ensure_unique_l []) (by simp [nvP0, nvProg, runtimeFunctions])
private theorem nvP0_sig_dec_range :
    nvP0.findSignature? "rt_arr_dec_range" =
      some ⟨[("fl", nvFLTy), ("data", .mutSlice (.enum "Val")), ("i", .field), ("stop", .field)],
        .tuple [], true⟩ :=
  nvP0_sig_of_mem (func := fn_arr_dec_range) (by simp [nvP0, nvProg, runtimeFunctions])
private theorem nvP0_sig_copy_move :
    nvP0.findSignature? "rt_arr_copy_move" =
      some ⟨[("src", .mutSlice (.enum "Val")), ("dst", .mutSlice (.enum "Val")),
        ("i", .field), ("stop", .field), ("dst_off", .field)], .tuple [], true⟩ :=
  nvP0_sig_of_mem (func := fn_arr_copy_move) (by simp [nvP0, nvProg, runtimeFunctions])
private theorem nvP0_sig_copy_inc :
    nvP0.findSignature? "rt_arr_copy_inc" =
      some ⟨[("src", .mutSlice (.enum "Val")), ("dst", .mutSlice (.enum "Val")),
        ("i", .field), ("stop", .field), ("dst_off", .field)], .tuple [], true⟩ :=
  nvP0_sig_of_mem (func := fn_arr_copy_inc) (by simp [nvP0, nvProg, runtimeFunctions])

private theorem check_main_f0_abs {P : MutProgram Nat} (hen : P.enums = repEnums [])
    (hsF0 : P.findSignature? "f0" = some ⟨[("fl", nvFLTy)], .enum "Val", true⟩)
    (hsPack : P.findSignature? "p_field_of_u64" = some ⟨[("lo", .field), ("hi", .field)], .field, false⟩) :
    Aiur.Mutable.checkFunction P nvMainFn = .ok () ∧
    Aiur.Mutable.checkFunction P nvF0Fn = .ok () := by
  constructor <;>
    simp [Aiur.Mutable.checkFunction, nvMainFn, nvF0Fn,
      letE, varE, litE, litU64E, valNE, freeListsInitE, optNoneOfE,
      inferType_trapFieldE, hsF0, hsPack, hen,
      mutFreeListsTy, freeListsTy, optCellSTy, optCellMTy, optCellLTy,
      optCellEnumNameOf, optCellSEnumName, optCellMEnumName, optCellLEnumName,
      valTy, valEnumName, flParamName,
      repEnums0_fc_optNoneS, repEnums0_fc_optNoneM, repEnums0_fc_optNoneL, repEnums0_fc_valN,
      repEnums0_cn_field, repEnums0_cn_mutFreeLists, repEnums0_cn_val,
      checkPattern, patternTypes_wildcard, patternTypes_bind,
      patternTypes_pValN, patternTypes_pValC0,
      inferType, inferTypes, checkArms, requireType, findDuplicate,
      bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_extra_abs {P : MutProgram Nat} (hen : P.enums = repEnums [])
    (hsMod : P.findSignature? "p_mod" =
      some ⟨[("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)],
        .tuple [.field, .field], false⟩)
    (hsGcd : P.findSignature? "p_gcd" =
      some ⟨[("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)],
        .tuple [.field, .field], false⟩)
    (hsDivMod : P.findSignature? "p_u64_divmod" =
      some ⟨[("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)],
        .tuple [.field, .field, .field, .field], false⟩)
    (hsPow : P.findSignature? "p_pow" =
      some ⟨[("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)],
        .tuple [.field, .field], false⟩)
    (hsMul : P.findSignature? "p_mul" =
      some ⟨[("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)],
        .tuple [.field, .field], false⟩) :
    Aiur.Mutable.checkFunction P fn_gcd = .ok () ∧
    Aiur.Mutable.checkFunction P fn_pow = .ok () := by
  constructor <;>
    simp [Aiur.Mutable.checkFunction, fn_gcd, fn_pow,
      varE, litE, inferType_trapU64E,
      hsMod, hsGcd, hsDivMod, hsPow, hsMul, hen,
      repEnums0_cn_field, repEnums0_cn_pairField,
      checkPattern, patternTypes_wildcard, patternTypes_bind, patternTypes_literal,
      patternTypes_tuple2, patternTypes_tuple4,
      inferType, inferTypes, checkArms, requireType, findDuplicate,
      bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_rt_sc_abs {P : MutProgram Nat} (hen : P.enums = repEnums [])
    (hsFPS : P.findSignature? "rt_free_push_s" = some ⟨[("fl", nvFLTy), ("p", .mutPtr (.enum "CellS"))], .tuple [], true⟩)
    (hsFPM : P.findSignature? "rt_free_push_m" = some ⟨[("fl", nvFLTy), ("p", .mutPtr (.enum "CellM"))], .tuple [], true⟩)
    (hsFPL : P.findSignature? "rt_free_push_l" = some ⟨[("fl", nvFLTy), ("p", .mutPtr (.enum "CellL"))], .tuple [], true⟩)
    (hsACS : P.findSignature? "rt_alloc_cell_s" = some ⟨[("fl", nvFLTy), ("body", .enum "ObjBodyS")], .mutPtr (.enum "CellS"), true⟩)
    (hsACM : P.findSignature? "rt_alloc_cell_m" = some ⟨[("fl", nvFLTy), ("body", .enum "ObjBodyM")], .mutPtr (.enum "CellM"), true⟩)
    (hsACL : P.findSignature? "rt_alloc_cell_l" = some ⟨[("fl", nvFLTy), ("body", .enum "ObjBodyL")], .mutPtr (.enum "CellL"), true⟩)
    (hsInc : P.findSignature? "rt_rc_inc" = some ⟨[("v", .enum "Val"), ("n", .field)], .tuple [], true⟩)
    (hsDec : P.findSignature? "rt_rc_dec" = some ⟨[("fl", nvFLTy), ("v", .enum "Val")], .tuple [], true⟩)
    (hsDecRange : P.findSignature? "rt_arr_dec_range" =
      some ⟨[("fl", nvFLTy), ("data", .mutSlice (.enum "Val")), ("i", .field), ("stop", .field)], .tuple [], true⟩)
    (hsCopyInc : P.findSignature? "rt_arr_copy_inc" =
      some ⟨[("src", .mutSlice (.enum "Val")), ("dst", .mutSlice (.enum "Val")),
        ("i", .field), ("stop", .field), ("dst_off", .field)], .tuple [], true⟩) :
    ∀ func ∈ [fn_free_push_s, fn_free_push_m, fn_free_push_l,
              fn_alloc_cell_s, fn_alloc_cell_m, fn_alloc_cell_l,
              fn_rc_dec_s, fn_rc_dec_m, fn_rc_dec_l [],
              fn_ensure_unique_s, fn_ensure_unique_m, fn_ensure_unique_l []],
      Aiur.Mutable.checkFunction P func = .ok () := by
  have htrapV : ∀ c m locs msg, inferType P c m locs (trapValE msg) = .ok (.enum "Val") :=
    fun c m locs msg => inferType_trapValE hen c m locs msg
  have hfpBody : ∀ sc, (fn_free_push_of sc).body =
      .letValue (.tuple [.bind "fs", .bind "fm", .bind "fl_"]) (.read (varE flParamName)) (
        seqE (.write (varE "p") (cellFreeOfE sc (varE (match sc with | .small => "fs" | .medium => "fm" | .large => "fl_"))))
          (.write (varE flParamName) (match sc with
            | .small => .tuple [optSomeOfE .small (varE "p"), varE "fm", varE "fl_"]
            | .medium => .tuple [varE "fs", optSomeOfE .medium (varE "p"), varE "fl_"]
            | .large => .tuple [varE "fs", varE "fm", optSomeOfE .large (varE "p")]))) := by
    intro sc; cases sc <;> rfl
  have hcheck_fp : ∀ sc, Aiur.Mutable.checkFunction P (fn_free_push_of sc) = .ok () := by
    intro sc
    unfold Aiur.Mutable.checkFunction
    rw [hfpBody sc]
    cases sc <;>
      simp [fn_free_push_of, seqE, varE, cellFreeOfE, optSomeOfE, hen,
        mutFreeListsTy, freeListsTy, optCellSTy, optCellMTy, optCellLTy,
        unitTy, mutCellTyOf, cellSTy, cellMTy, cellLTy,
        mutCellSTy, mutCellMTy, mutCellLTy, flParamName,
        optCellEnumNameOf, optCellSEnumName, optCellMEnumName, optCellLEnumName,
        cellEnumNameOf, cellSEnumName, cellMEnumName, cellLEnumName,
        repEnums0_fc_cellFreeS, repEnums0_fc_cellFreeM, repEnums0_fc_cellFreeL,
        repEnums0_fc_optSomeS, repEnums0_fc_optSomeM, repEnums0_fc_optSomeL,
        repEnums0_cn_unit, repEnums0_cn_mutFreeLists,
        repEnums0_cn_mutCellS, repEnums0_cn_mutCellM, repEnums0_cn_mutCellL,
        checkPattern, patternTypes_wildcard, patternTypes_bind, patternTypes_tuple3,
        inferType, inferTypes, requireType, findDuplicate,
        bind, Except.bind, pure, Except.pure, Except.mapError]
  have hacBody : ∀ sc, (fn_alloc_cell_of sc).body =
      .letValue (.tuple [.bind "fs", .bind "fm", .bind "fl_"]) (.read (varE flParamName)) (
        .matchValue (varE (match sc with | .small => "fs" | .medium => "fm" | .large => "fl_")) [
          (pOptSomeOf sc (.bind "p"),
            .matchValue (.read (varE "p")) [
              (pCellFreeOf sc (.bind "next"),
                seqE (.write (varE flParamName) (match sc with
                  | .small => .tuple [varE "next", varE "fm", varE "fl_"]
                  | .medium => .tuple [varE "fs", varE "next", varE "fl_"]
                  | .large => .tuple [varE "fs", varE "fm", varE "next"])) <|
                seqE (.write (varE "p") (cellLiveOfE sc (litE 1) (varE "body"))) <|
                varE "p"),
              (pCellLiveOf sc .wildcard .wildcard,
                .alloc (cellLiveOfE sc (litE 1) (varE "body")))
            ]),
          (pOptNoneOf sc,
            .alloc (cellLiveOfE sc (litE 1) (varE "body")))
        ]) := by
    intro sc; cases sc <;> rfl
  have hcheck_ac : ∀ sc, Aiur.Mutable.checkFunction P (fn_alloc_cell_of sc) = .ok () := by
    intro sc
    unfold Aiur.Mutable.checkFunction
    rw [hacBody sc]
    cases sc <;>
      simp [fn_alloc_cell_of, seqE, varE, litE, cellLiveOfE, hen,
        mutFreeListsTy, freeListsTy, optCellSTy, optCellMTy, optCellLTy,
        objBodyTyOf, objBodySTy, objBodyMTy, objBodyLTy,
        cellSTy, cellMTy, cellLTy,
        mutCellTyOf, mutCellSTy, mutCellMTy, mutCellLTy, flParamName,
        optCellSEnumName, optCellMEnumName, optCellLEnumName,
        objBodySEnumName, objBodyMEnumName, objBodyLEnumName,
        cellEnumNameOf, cellSEnumName, cellMEnumName, cellLEnumName,
        repEnums0_fc_cellLiveS, repEnums0_fc_cellLiveM, repEnums0_fc_cellLiveL,
        repEnums0_cn_mutFreeLists,
        repEnums0_cn_objBodyS, repEnums0_cn_objBodyM, repEnums0_cn_objBodyL,
        repEnums0_cn_mutCellS, repEnums0_cn_mutCellM, repEnums0_cn_mutCellL,
        checkPattern, patternTypes_wildcard, patternTypes_bind, patternTypes_tuple3,
        patternTypes_pOptSomeS, patternTypes_pOptSomeM, patternTypes_pOptSomeL,
        patternTypes_pOptNoneS, patternTypes_pOptNoneM, patternTypes_pOptNoneL,
        patternTypes_pCellFreeS, patternTypes_pCellFreeM, patternTypes_pCellFreeL,
        patternTypes_pCellLiveS, patternTypes_pCellLiveM, patternTypes_pCellLiveL,
        inferType, inferTypes, checkArms, requireType, findDuplicate,
        bind, Except.bind, pure, Except.pure, Except.mapError]
  have hdecBodyS : decBodyFieldsOfExpr .small [] flParamName "body" =
      .matchValue (varE "body") [
        (pBodyShellOf .small, unitE),
        (pBodyArr (.bind "_len") (.bind "_data"),
          .call rtArrDecRangeName [varE flParamName, varE "_data", litE 0, varE "_len"]),
        (pBodyArity .small 1 .wildcard [.bind "_f0"],
          seqE (.call rtRcDecName [varE flParamName, varE "_f0"]) unitE),
        (pBodyArity .small 2 .wildcard [.bind "_f0", .bind "_f1"],
          seqE (.call rtRcDecName [varE flParamName, varE "_f0"])
            (seqE (.call rtRcDecName [varE flParamName, varE "_f1"]) unitE))
      ] := by
    simp [decBodyFieldsOfExpr, decArityArm, fieldPatNames, fieldPats, fieldPatName, seqExprs,
      List.range_succ, List.range_zero, natDigits_zero, natDigits_1]
  have hdecBodyM : decBodyFieldsOfExpr .medium [] flParamName "body" =
      .matchValue (varE "body") [
        (pBodyShellOf .medium, unitE),
        (pBodyArity .medium 3 .wildcard [.bind "_f0", .bind "_f1", .bind "_f2"],
          seqE (.call rtRcDecName [varE flParamName, varE "_f0"])
            (seqE (.call rtRcDecName [varE flParamName, varE "_f1"])
              (seqE (.call rtRcDecName [varE flParamName, varE "_f2"]) unitE))),
        (pBodyArity .medium 4 .wildcard [.bind "_f0", .bind "_f1", .bind "_f2", .bind "_f3"],
          seqE (.call rtRcDecName [varE flParamName, varE "_f0"])
            (seqE (.call rtRcDecName [varE flParamName, varE "_f1"])
              (seqE (.call rtRcDecName [varE flParamName, varE "_f2"])
                (seqE (.call rtRcDecName [varE flParamName, varE "_f3"]) unitE)))),
        (pBodyArity .medium 5 .wildcard [.bind "_f0", .bind "_f1", .bind "_f2", .bind "_f3", .bind "_f4"],
          seqE (.call rtRcDecName [varE flParamName, varE "_f0"])
            (seqE (.call rtRcDecName [varE flParamName, varE "_f1"])
              (seqE (.call rtRcDecName [varE flParamName, varE "_f2"])
                (seqE (.call rtRcDecName [varE flParamName, varE "_f3"])
                  (seqE (.call rtRcDecName [varE flParamName, varE "_f4"]) unitE)))))
      ] := by
    simp [decBodyFieldsOfExpr, decArityArm, fieldPatNames, fieldPats, fieldPatName, seqExprs,
      List.range_succ, List.range_zero, natDigits_zero, natDigits_1, natDigits_2, natDigits_3, natDigits_4]
  have hdecBodyL : decBodyFieldsOfExpr .large [] flParamName "body" =
      .matchValue (varE "body") [(pBodyShellOf .large, unitE)] := rfl
  have hcheck_dec : ∀ sc, Aiur.Mutable.checkFunction P (fn_rc_dec_of sc []) = .ok () := by
    intro sc
    cases sc
    · unfold Aiur.Mutable.checkFunction
      simp only [fn_rc_dec_of, hdecBodyS]
      simp [seqE, varE, litE, subE, unitE, cellLiveOfE,
        inferType_trapAssert, hsFPS, hsDec, hsDecRange, hen,
        mutFreeListsTy, freeListsTy, optCellSTy, optCellMTy, optCellLTy,
        unitTy, cellSTy, mutCellTyOf, mutCellSTy, flParamName,
        optCellSEnumName, optCellMEnumName, optCellLEnumName,
        cellEnumNameOf, cellSEnumName, rtFreePushNameOf, rtFreePushSName,
        rtRcDecName, rtArrDecRangeName,
        repEnums0_fc_cellLiveS, repEnums0_cn_unit, repEnums0_cn_mutFreeLists, repEnums0_cn_mutCellS,
        checkPattern, patternTypes_wildcard, patternTypes_bind, patternTypes_literal,
        patternTypes_pCellLiveS, patternTypes_pCellFreeS,
        patternTypes_pBodyShellS, patternTypes_pBodyArr, patternTypes_pBodyS1, patternTypes_pBodyS2,
        inferType, inferTypes, checkArms, requireType, findDuplicate,
        bind, Except.bind, pure, Except.pure, Except.mapError]
    · unfold Aiur.Mutable.checkFunction
      simp only [fn_rc_dec_of, hdecBodyM]
      simp [seqE, varE, litE, subE, unitE, cellLiveOfE,
        inferType_trapAssert, hsFPM, hsDec, hen,
        mutFreeListsTy, freeListsTy, optCellSTy, optCellMTy, optCellLTy,
        unitTy, cellMTy, mutCellTyOf, mutCellMTy, flParamName,
        optCellSEnumName, optCellMEnumName, optCellLEnumName,
        cellEnumNameOf, cellMEnumName, rtFreePushNameOf, rtFreePushMName, rtRcDecName,
        repEnums0_fc_cellLiveM, repEnums0_cn_unit, repEnums0_cn_mutFreeLists, repEnums0_cn_mutCellM,
        checkPattern, patternTypes_wildcard, patternTypes_bind, patternTypes_literal,
        patternTypes_pCellLiveM, patternTypes_pCellFreeM,
        patternTypes_pBodyShellM, patternTypes_pBodyM3, patternTypes_pBodyM4, patternTypes_pBodyM5,
        inferType, inferTypes, checkArms, requireType, findDuplicate,
        bind, Except.bind, pure, Except.pure, Except.mapError]
    · unfold Aiur.Mutable.checkFunction
      simp only [fn_rc_dec_of, hdecBodyL]
      simp [seqE, varE, litE, subE, unitE, cellLiveOfE,
        inferType_trapAssert, hsFPL, hen,
        mutFreeListsTy, freeListsTy, optCellSTy, optCellMTy, optCellLTy,
        unitTy, cellLTy, mutCellTyOf, mutCellLTy, flParamName,
        optCellSEnumName, optCellMEnumName, optCellLEnumName,
        cellEnumNameOf, cellLEnumName, rtFreePushNameOf, rtFreePushLName,
        repEnums0_fc_cellLiveL, repEnums0_cn_unit, repEnums0_cn_mutFreeLists, repEnums0_cn_mutCellL,
        checkPattern, patternTypes_wildcard, patternTypes_bind, patternTypes_literal,
        patternTypes_pCellLiveL, patternTypes_pCellFreeL, patternTypes_pBodyShellL,
        inferType, inferTypes, checkArms, requireType, findDuplicate,
        bind, Except.bind, pure, Except.pure, Except.mapError]
  have hincBodyS : incBodyFieldsOfExpr .small [] "body" =
      .matchValue (varE "body") [
        (pBodyShellOf .small, unitE),
        (pBodyArr .wildcard .wildcard, unitE),
        (pBodyArity .small 1 .wildcard [.bind "_f0"],
          seqE (.call rtRcIncName [varE "_f0", litE 1]) unitE),
        (pBodyArity .small 2 .wildcard [.bind "_f0", .bind "_f1"],
          seqE (.call rtRcIncName [varE "_f0", litE 1])
            (seqE (.call rtRcIncName [varE "_f1", litE 1]) unitE))
      ] := by
    simp [incBodyFieldsOfExpr, incArityArm, fieldPatNames, fieldPats, fieldPatName, seqExprs,
      List.range_succ, List.range_zero, natDigits_zero, natDigits_1]
  have hincBodyM : incBodyFieldsOfExpr .medium [] "body" =
      .matchValue (varE "body") [
        (pBodyShellOf .medium, unitE),
        (pBodyArity .medium 3 .wildcard [.bind "_f0", .bind "_f1", .bind "_f2"],
          seqE (.call rtRcIncName [varE "_f0", litE 1])
            (seqE (.call rtRcIncName [varE "_f1", litE 1])
              (seqE (.call rtRcIncName [varE "_f2", litE 1]) unitE))),
        (pBodyArity .medium 4 .wildcard [.bind "_f0", .bind "_f1", .bind "_f2", .bind "_f3"],
          seqE (.call rtRcIncName [varE "_f0", litE 1])
            (seqE (.call rtRcIncName [varE "_f1", litE 1])
              (seqE (.call rtRcIncName [varE "_f2", litE 1])
                (seqE (.call rtRcIncName [varE "_f3", litE 1]) unitE)))),
        (pBodyArity .medium 5 .wildcard [.bind "_f0", .bind "_f1", .bind "_f2", .bind "_f3", .bind "_f4"],
          seqE (.call rtRcIncName [varE "_f0", litE 1])
            (seqE (.call rtRcIncName [varE "_f1", litE 1])
              (seqE (.call rtRcIncName [varE "_f2", litE 1])
                (seqE (.call rtRcIncName [varE "_f3", litE 1])
                  (seqE (.call rtRcIncName [varE "_f4", litE 1]) unitE)))))
      ] := by
    simp [incBodyFieldsOfExpr, incArityArm, fieldPatNames, fieldPats, fieldPatName, seqExprs,
      List.range_succ, List.range_zero, natDigits_zero, natDigits_1, natDigits_2, natDigits_3, natDigits_4]
  have heuBodyS : fn_ensure_unique_s.body =
      .matchValue (.read (varE "p")) [
        (pCellLiveOf .small (.bind "rc") (.bind "body"),
          .matchValue (varE "rc") [
            (.literal 0, trapValE "ensure_unique: zero rc"),
            (.literal 1, valPSE (varE "p")),
            (.wildcard,
              .matchValue (varE "body") [
                (pBodyArr (.bind "_len") (.bind "_data"),
                  letE "_new_data" (.allocSlice valEE (varE "_len")) <|
                  seqE (.call rtArrCopyIncName
                    [varE "_data", varE "_new_data", litE 0, varE "_len", litE 0]) <|
                  .matchValue (.read (varE "p")) [
                    (pCellLiveOf .small (.bind "rc1") .wildcard,
                      .matchValue (varE "rc1") [
                        (.literal 0, trapValE "ensure_unique: zero rc1"),
                        (.literal 1, trapValE "ensure_unique: rc1 dropped to 1"),
                        (.wildcard,
                          seqE (.write (varE "p")
                            (cellLiveOfE .small (subE (varE "rc1") (litE 1))
                              (bodyArrE (varE "_len") (varE "_data")))) <|
                          valPSE (.call rtAllocCellSName
                            [varE flParamName, bodyArrE (varE "_len") (varE "_new_data")]))
                      ]),
                    (pCellFreeOf .small .wildcard,
                      trapValE "ensure_unique: freed cell after inc")
                  ]),
                (.wildcard,
                  seqE (incBodyFieldsOfExpr .small [] "body")
                    (.matchValue (.read (varE "p")) [
                      (pCellLiveOf .small (.bind "rc1") (.bind "body1"),
                        .matchValue (varE "rc1") [
                          (.literal 0, trapValE "ensure_unique: zero rc1"),
                          (.literal 1, trapValE "ensure_unique: rc1 dropped to 1"),
                          (.wildcard,
                            seqE (.write (varE "p")
                              (cellLiveOfE .small (subE (varE "rc1") (litE 1)) (varE "body1"))) <|
                            valPtrOfE .small (.call (rtAllocCellNameOf .small) [varE flParamName, varE "body1"]))
                        ]),
                      (pCellFreeOf .small .wildcard, trapValE "ensure_unique: freed cell after inc")
                    ]))
              ])
          ]),
        (pCellFreeOf .small .wildcard, trapValE "ensure_unique: freed cell")
      ] := rfl
  have hcheck_euS : Aiur.Mutable.checkFunction P fn_ensure_unique_s = .ok () := by
    unfold Aiur.Mutable.checkFunction
    rw [heuBodyS, hincBodyS]
    simp [fn_ensure_unique_s,
      letE, seqE, varE, litE, subE, unitE, valEE, valPSE, valPtrOfE, bodyArrE, cellLiveOfE,
      htrapV, hsACS, hsInc, hsCopyInc, hen,
      mutFreeListsTy, freeListsTy, optCellSTy, optCellMTy, optCellLTy,
      optCellSEnumName, optCellMEnumName, optCellLEnumName,
      valTy, valEnumName, valPtrCtorOf, objBodySEnumName, cellEnumNameOf, cellSEnumName,
      mutCellSTy, cellSTy, flParamName, rtAllocCellNameOf, rtAllocCellSName, rtRcIncName, rtArrCopyIncName,
      repEnums0_fc_valE, repEnums0_fc_valPS, repEnums0_fc_bodyArr, repEnums0_fc_cellLiveS,
      repEnums0_cn_mutFreeLists, repEnums0_cn_mutCellS, repEnums0_cn_val,
      checkPattern, patternTypes_wildcard, patternTypes_bind, patternTypes_literal,
      patternTypes_pCellLiveS, patternTypes_pCellFreeS,
      patternTypes_pBodyShellS, patternTypes_pBodyArr, patternTypes_pBodyS1, patternTypes_pBodyS2,
      inferType, inferTypes, checkArms, requireType, findDuplicate,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  have heuM : fn_ensure_unique_m =
      { name := rtEnsureUniqueMName
        params := [(flParamName, mutFreeListsTy), ("p", mutCellMTy)]
        result := valTy
        isMutable := true
        body :=
          .matchValue (.read (varE "p")) [
            (pCellLiveOf .medium (.bind "rc") (.bind "body"),
              .matchValue (varE "rc") [
                (.literal 0, trapValE "ensure_unique: zero rc"),
                (.literal 1, valPtrOfE .medium (varE "p")),
                (.wildcard,
                  seqE (incBodyFieldsOfExpr .medium [] "body")
                    (.matchValue (.read (varE "p")) [
                      (pCellLiveOf .medium (.bind "rc1") (.bind "body1"),
                        .matchValue (varE "rc1") [
                          (.literal 0, trapValE "ensure_unique: zero rc1"),
                          (.literal 1, trapValE "ensure_unique: rc1 dropped to 1"),
                          (.wildcard,
                            seqE (.write (varE "p")
                              (cellLiveOfE .medium (subE (varE "rc1") (litE 1)) (varE "body1"))) <|
                            valPtrOfE .medium (.call (rtAllocCellNameOf .medium) [varE flParamName, varE "body1"]))
                        ]),
                      (pCellFreeOf .medium .wildcard, trapValE "ensure_unique: freed cell after inc")
                    ]))
              ]),
            (pCellFreeOf .medium .wildcard, trapValE "ensure_unique: freed cell")
          ] } := rfl
  have hcheck_euM : Aiur.Mutable.checkFunction P fn_ensure_unique_m = .ok () := by
    rw [heuM, hincBodyM]
    simp [Aiur.Mutable.checkFunction,
      seqE, varE, litE, subE, unitE, valPtrOfE, cellLiveOfE, htrapV,
      hsACM, hsInc, hen,
      mutFreeListsTy, freeListsTy, optCellSTy, optCellMTy, optCellLTy,
      optCellSEnumName, optCellMEnumName, optCellLEnumName,
      valTy, valEnumName, valPtrCtorOf, cellEnumNameOf, cellMEnumName,
      mutCellMTy, cellMTy, flParamName, rtAllocCellNameOf, rtAllocCellMName, rtRcIncName,
      repEnums0_fc_valPM, repEnums0_fc_cellLiveM,
      repEnums0_cn_mutFreeLists, repEnums0_cn_mutCellM, repEnums0_cn_val,
      checkPattern, patternTypes_wildcard, patternTypes_bind, patternTypes_literal,
      patternTypes_pCellLiveM, patternTypes_pCellFreeM,
      patternTypes_pBodyShellM, patternTypes_pBodyM3, patternTypes_pBodyM4, patternTypes_pBodyM5,
      inferType, inferTypes, checkArms, requireType, findDuplicate,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  have heuL : fn_ensure_unique_l [] =
      { name := rtEnsureUniqueLName
        params := [(flParamName, mutFreeListsTy), ("p", mutCellLTy)]
        result := valTy
        isMutable := true
        body :=
          .matchValue (.read (varE "p")) [
            (pCellLiveOf .large (.bind "rc") (.bind "body"),
              .matchValue (varE "rc") [
                (.literal 0, trapValE "ensure_unique: zero rc"),
                (.literal 1, valPtrOfE .large (varE "p")),
                (.wildcard,
                  seqE (.matchValue (varE "body") [(pBodyShellOf .large, unitE)])
                    (.matchValue (.read (varE "p")) [
                      (pCellLiveOf .large (.bind "rc1") (.bind "body1"),
                        .matchValue (varE "rc1") [
                          (.literal 0, trapValE "ensure_unique: zero rc1"),
                          (.literal 1, trapValE "ensure_unique: rc1 dropped to 1"),
                          (.wildcard,
                            seqE (.write (varE "p")
                              (cellLiveOfE .large (subE (varE "rc1") (litE 1)) (varE "body1"))) <|
                            valPtrOfE .large (.call (rtAllocCellNameOf .large) [varE flParamName, varE "body1"]))
                        ]),
                      (pCellFreeOf .large .wildcard, trapValE "ensure_unique: freed cell after inc")
                    ]))
              ]),
            (pCellFreeOf .large .wildcard, trapValE "ensure_unique: freed cell")
          ] } := rfl
  have hcheck_euL : Aiur.Mutable.checkFunction P (fn_ensure_unique_l []) = .ok () := by
    rw [heuL]
    simp [Aiur.Mutable.checkFunction,
      seqE, varE, litE, subE, unitE, valPtrOfE, cellLiveOfE, htrapV,
      hsACL, hen,
      mutFreeListsTy, freeListsTy, optCellSTy, optCellMTy, optCellLTy,
      optCellSEnumName, optCellMEnumName, optCellLEnumName,
      valTy, valEnumName, valPtrCtorOf, cellEnumNameOf, cellLEnumName,
      mutCellLTy, cellLTy, flParamName, rtAllocCellNameOf, rtAllocCellLName,
      repEnums0_fc_valPL, repEnums0_fc_cellLiveL,
      repEnums0_cn_mutFreeLists, repEnums0_cn_mutCellL, repEnums0_cn_val,
      checkPattern, patternTypes_wildcard, patternTypes_bind, patternTypes_literal,
      patternTypes_pCellLiveL, patternTypes_pCellFreeL, patternTypes_pBodyShellL,
      inferType, inferTypes, checkArms, requireType, findDuplicate,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  intro func hfunc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hfunc
  rcases hfunc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hcheck_fp .small
  · exact hcheck_fp .medium
  · exact hcheck_fp .large
  · exact hcheck_ac .small
  · exact hcheck_ac .medium
  · exact hcheck_ac .large
  · exact hcheck_dec .small
  · exact hcheck_dec .medium
  · exact hcheck_dec .large
  · exact hcheck_euS
  · exact hcheck_euM
  · exact hcheck_euL

private theorem check_rt_dispatch_abs {P : MutProgram Nat} (hen : P.enums = repEnums [])
    (hsAdd31 : P.findSignature? "p_add31" = some ⟨[("a", .field), ("b", .field)], .field, false⟩)
    (hsBlt31 : P.findSignature? "p_blt31" = some ⟨[("a", .field), ("b", .field)], .field, false⟩)
    (hsFPS : P.findSignature? "rt_free_push_s" = some ⟨[("fl", nvFLTy), ("p", .mutPtr (.enum "CellS"))], .tuple [], true⟩)
    (hsFPM : P.findSignature? "rt_free_push_m" = some ⟨[("fl", nvFLTy), ("p", .mutPtr (.enum "CellM"))], .tuple [], true⟩)
    (hsFPL : P.findSignature? "rt_free_push_l" = some ⟨[("fl", nvFLTy), ("p", .mutPtr (.enum "CellL"))], .tuple [], true⟩)
    (hsInc : P.findSignature? "rt_rc_inc" = some ⟨[("v", .enum "Val"), ("n", .field)], .tuple [], true⟩)
    (hsDecS : P.findSignature? "rt_rc_dec_s" = some ⟨[("fl", nvFLTy), ("p", .mutPtr (.enum "CellS"))], .tuple [], true⟩)
    (hsDecM : P.findSignature? "rt_rc_dec_m" = some ⟨[("fl", nvFLTy), ("p", .mutPtr (.enum "CellM"))], .tuple [], true⟩)
    (hsDecL : P.findSignature? "rt_rc_dec_l" = some ⟨[("fl", nvFLTy), ("p", .mutPtr (.enum "CellL"))], .tuple [], true⟩)
    (hsDec : P.findSignature? "rt_rc_dec" = some ⟨[("fl", nvFLTy), ("v", .enum "Val")], .tuple [], true⟩)
    (hsEUS : P.findSignature? "rt_ensure_unique_s" = some ⟨[("fl", nvFLTy), ("p", .mutPtr (.enum "CellS"))], .enum "Val", true⟩)
    (hsEUM : P.findSignature? "rt_ensure_unique_m" = some ⟨[("fl", nvFLTy), ("p", .mutPtr (.enum "CellM"))], .enum "Val", true⟩)
    (hsEUL : P.findSignature? "rt_ensure_unique_l" = some ⟨[("fl", nvFLTy), ("p", .mutPtr (.enum "CellL"))], .enum "Val", true⟩)
    (hsDecRange : P.findSignature? "rt_arr_dec_range" =
      some ⟨[("fl", nvFLTy), ("data", .mutSlice (.enum "Val")), ("i", .field), ("stop", .field)], .tuple [], true⟩)
    (hsCopyMove : P.findSignature? "rt_arr_copy_move" =
      some ⟨[("src", .mutSlice (.enum "Val")), ("dst", .mutSlice (.enum "Val")),
        ("i", .field), ("stop", .field), ("dst_off", .field)], .tuple [], true⟩)
    (hsCopyInc : P.findSignature? "rt_arr_copy_inc" =
      some ⟨[("src", .mutSlice (.enum "Val")), ("dst", .mutSlice (.enum "Val")),
        ("i", .field), ("stop", .field), ("dst_off", .field)], .tuple [], true⟩) :
    ∀ func ∈ [fn_rc_inc, fn_rc_dec, fn_drop_slot, fn_ensure_unique,
              fn_arr_dec_range, fn_arr_copy_move, fn_arr_copy_inc,
              fn_list_len none, fn_list_fill_inc none, fn_arr_to_list_loop none],
      Aiur.Mutable.checkFunction P func = .ok () := by
  have htrapV : ∀ c m locs msg, inferType P c m locs (trapValE msg) = .ok (.enum "Val") :=
    fun c m locs msg => inferType_trapValE hen c m locs msg
  have hrcIncBody : fn_rc_inc.body =
      .matchValue (varE "v") [
        (pValPS (.bind "p"),
          .matchValue (.read (varE "p")) [
            (pCellLiveOf .small (.bind "rc") (.bind "body"),
              .matchValue (varE "rc") [
                (.literal 0, seqE (trapAssert "rc_inc: zero rc") unitE),
                (.wildcard,
                  letE "rc1" (.call "p_add31" [varE "rc", varE "n"]) <|
                  .write (varE "p") (cellLiveOfE .small (varE "rc1") (varE "body")))
              ]),
            (pCellFreeOf .small .wildcard, seqE (trapAssert "rc_inc: freed cell") unitE)
          ]),
        (pValPM (.bind "p"),
          .matchValue (.read (varE "p")) [
            (pCellLiveOf .medium (.bind "rc") (.bind "body"),
              .matchValue (varE "rc") [
                (.literal 0, seqE (trapAssert "rc_inc: zero rc") unitE),
                (.wildcard,
                  letE "rc1" (.call "p_add31" [varE "rc", varE "n"]) <|
                  .write (varE "p") (cellLiveOfE .medium (varE "rc1") (varE "body")))
              ]),
            (pCellFreeOf .medium .wildcard, seqE (trapAssert "rc_inc: freed cell") unitE)
          ]),
        (pValPL (.bind "p"),
          .matchValue (.read (varE "p")) [
            (pCellLiveOf .large (.bind "rc") (.bind "body"),
              .matchValue (varE "rc") [
                (.literal 0, seqE (trapAssert "rc_inc: zero rc") unitE),
                (.wildcard,
                  letE "rc1" (.call "p_add31" [varE "rc", varE "n"]) <|
                  .write (varE "p") (cellLiveOfE .large (varE "rc1") (varE "body")))
              ]),
            (pCellFreeOf .large .wildcard, seqE (trapAssert "rc_inc: freed cell") unitE)
          ]),
        (.wildcard, unitE)
      ] := rfl
  intro func hfunc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hfunc
  rcases hfunc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold Aiur.Mutable.checkFunction
    rw [hrcIncBody]
    simp [fn_rc_inc, letE, seqE, varE, unitE, cellLiveOfE,
      inferType_trapAssert, hsAdd31, hen,
      unitTy, valTy, valEnumName, cellEnumNameOf, cellSEnumName, cellMEnumName, cellLEnumName,
      repEnums0_fc_cellLiveS, repEnums0_fc_cellLiveM, repEnums0_fc_cellLiveL,
      repEnums0_cn_field, repEnums0_cn_unit, repEnums0_cn_val,
      checkPattern, patternTypes_wildcard, patternTypes_bind, patternTypes_literal,
      patternTypes_pValPS, patternTypes_pValPM, patternTypes_pValPL,
      patternTypes_pCellLiveS, patternTypes_pCellLiveM, patternTypes_pCellLiveL,
      patternTypes_pCellFreeS, patternTypes_pCellFreeM, patternTypes_pCellFreeL,
      inferType, inferTypes, checkArms, requireType, findDuplicate,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  · simp [Aiur.Mutable.checkFunction, fn_rc_dec, varE, unitE, hsDecS, hsDecM, hsDecL, hen,
      mutFreeListsTy, freeListsTy, optCellSTy, optCellMTy, optCellLTy,
      optCellSEnumName, optCellMEnumName, optCellLEnumName,
      unitTy, valTy, valEnumName, flParamName, rtRcDecSName, rtRcDecMName, rtRcDecLName,
      repEnums0_cn_unit, repEnums0_cn_mutFreeLists, repEnums0_cn_val,
      checkPattern, patternTypes_wildcard, patternTypes_bind,
      patternTypes_pValPS, patternTypes_pValPM, patternTypes_pValPL,
      inferType, inferTypes, checkArms, requireType, findDuplicate,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  · simp [Aiur.Mutable.checkFunction, fn_drop_slot, varE, unitE, hsFPS, hsFPM, hsFPL, hen,
      mutFreeListsTy, freeListsTy, optCellSTy, optCellMTy, optCellLTy,
      optCellSEnumName, optCellMEnumName, optCellLEnumName,
      unitTy, optCellTy, optCellEnumName, flParamName,
      rtFreePushSName, rtFreePushMName, rtFreePushLName,
      repEnums0_cn_unit, repEnums0_cn_mutFreeLists, repEnums0_cn_optCell,
      checkPattern, patternTypes_bind,
      patternTypes_pOptNone, patternTypes_pOptSlotS, patternTypes_pOptSlotM, patternTypes_pOptSlotL,
      inferType, inferTypes, checkArms, requireType, findDuplicate,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  · simp [Aiur.Mutable.checkFunction, fn_ensure_unique, varE, hsEUS, hsEUM, hsEUL, hen,
      mutFreeListsTy, freeListsTy, optCellSTy, optCellMTy, optCellLTy,
      optCellSEnumName, optCellMEnumName, optCellLEnumName,
      valTy, valEnumName, flParamName,
      rtEnsureUniqueSName, rtEnsureUniqueMName, rtEnsureUniqueLName,
      repEnums0_cn_mutFreeLists, repEnums0_cn_val,
      checkPattern, patternTypes_wildcard, patternTypes_bind,
      patternTypes_pValPS, patternTypes_pValPM, patternTypes_pValPL,
      inferType, inferTypes, checkArms, requireType, findDuplicate,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  · simp [Aiur.Mutable.checkFunction, fn_arr_dec_range, letE, seqE, varE, litE, unitE, addE,
      hsBlt31, hsDec, hsDecRange, hen,
      mutFreeListsTy, freeListsTy, optCellSTy, optCellMTy, optCellLTy,
      optCellSEnumName, optCellMEnumName, optCellLEnumName,
      unitTy, mutValSliceTy, valTy, valEnumName, flParamName, rtRcDecName, rtArrDecRangeName,
      repEnums0_cn_field, repEnums0_cn_unit, repEnums0_cn_mutFreeLists, repEnums0_cn_mutValSlice,
      checkPattern, patternTypes_wildcard, patternTypes_bind, patternTypes_literal,
      inferType, inferTypes, checkArms, requireType, findDuplicate,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  · simp [Aiur.Mutable.checkFunction, fn_arr_copy_move, letE, seqE, varE, litE, unitE, addE,
      hsBlt31, hsCopyMove, hen,
      unitTy, mutValSliceTy, valTy, valEnumName, rtArrCopyMoveName,
      repEnums0_cn_field, repEnums0_cn_unit, repEnums0_cn_mutValSlice,
      checkPattern, patternTypes_wildcard, patternTypes_bind, patternTypes_literal,
      inferType, inferTypes, checkArms, requireType, findDuplicate,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  · simp [Aiur.Mutable.checkFunction, fn_arr_copy_inc, letE, seqE, varE, litE, unitE, addE,
      hsBlt31, hsInc, hsCopyInc, hen,
      unitTy, mutValSliceTy, valTy, valEnumName, rtRcIncName, rtArrCopyIncName,
      repEnums0_cn_field, repEnums0_cn_unit, repEnums0_cn_mutValSlice,
      checkPattern, patternTypes_wildcard, patternTypes_bind, patternTypes_literal,
      inferType, inferTypes, checkArms, requireType, findDuplicate,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  · simp [Aiur.Mutable.checkFunction, fn_list_len, inferType_trapFieldE, hen,
      valTy, valEnumName, repEnums0_cn_field, repEnums0_cn_val,
      requireType, findDuplicate, bind, Except.bind, pure, Except.pure, Except.mapError]
  · simp [Aiur.Mutable.checkFunction, fn_list_fill_inc, seqE, unitE, inferType_trapAssert, hen,
      unitTy, valTy, valEnumName, mutValSliceTy,
      repEnums0_cn_field, repEnums0_cn_unit, repEnums0_cn_val, repEnums0_cn_mutValSlice,
      checkPattern, patternTypes_wildcard,
      inferType, inferTypes, requireType, findDuplicate,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  · simp [Aiur.Mutable.checkFunction, fn_arr_to_list_loop, htrapV, hen,
      mutFreeListsTy, freeListsTy, optCellSTy, optCellMTy, optCellLTy,
      optCellSEnumName, optCellMEnumName, optCellLEnumName,
      valTy, valEnumName, mutValSliceTy, flParamName,
      repEnums0_cn_field, repEnums0_cn_mutFreeLists, repEnums0_cn_val, repEnums0_cn_mutValSlice,
      requireType, findDuplicate, bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_rt_arr1_abs {P : MutProgram Nat} (hen : P.enums = repEnums [])
    (hsAdd31 : P.findSignature? "p_add31" = some ⟨[("a", .field), ("b", .field)], .field, false⟩)
    (hsBlt31 : P.findSignature? "p_blt31" = some ⟨[("a", .field), ("b", .field)], .field, false⟩)
    (hsRange31 : P.findSignature? "p_range31" = some ⟨[("x", .field)], .tuple [], false⟩)
    (hsACS : P.findSignature? "rt_alloc_cell_s" =
      some ⟨[("fl", nvFLTy), ("body", .enum "ObjBodyS")], .mutPtr (.enum "CellS"), true⟩)
    (hsInc : P.findSignature? "rt_rc_inc" = some ⟨[("v", .enum "Val"), ("n", .field)], .tuple [], true⟩)
    (hsDec : P.findSignature? "rt_rc_dec" = some ⟨[("fl", nvFLTy), ("v", .enum "Val")], .tuple [], true⟩)
    (hsCopyMove : P.findSignature? "rt_arr_copy_move" =
      some ⟨[("src", .mutSlice (.enum "Val")), ("dst", .mutSlice (.enum "Val")),
        ("i", .field), ("stop", .field), ("dst_off", .field)], .tuple [], true⟩)
    (hsCopyInc : P.findSignature? "rt_arr_copy_inc" =
      some ⟨[("src", .mutSlice (.enum "Val")), ("dst", .mutSlice (.enum "Val")),
        ("i", .field), ("stop", .field), ("dst_off", .field)], .tuple [], true⟩) :
    ∀ func ∈ [fn_arr_empty, fn_arr_replicate, fn_arr_size, fn_arr_get, fn_arr_set,
              fn_arr_push, fn_arr_pop, fn_arr_of_list none, fn_arr_to_list none],
      Aiur.Mutable.checkFunction P func = .ok () := by
  have htrapV : ∀ c m locs msg, inferType P c m locs (trapValE msg) = .ok (.enum "Val") :=
    fun c m locs msg => inferType_trapValE hen c m locs msg
  intro func hfunc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hfunc
  rcases hfunc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Aiur.Mutable.checkFunction,
      fn_arr_empty, fn_arr_replicate, fn_arr_size, fn_arr_get, fn_arr_set,
      fn_arr_push, fn_arr_pop, fn_arr_of_list, fn_arr_to_list,
      letE, seqE, varE, litE, addE, subE,
      valNE, valEE, valArr0E, valPSE, valPtrOfE, bodyArrE, cellLiveOfE, htrapV,
      hsAdd31, hsBlt31, hsRange31, hsACS, hsInc, hsDec, hsCopyMove, hsCopyInc, hen,
      mutFreeListsTy, freeListsTy, optCellSTy, optCellMTy, optCellLTy,
      optCellSEnumName, optCellMEnumName, optCellLEnumName,
      valTy, valEnumName, valPtrCtorOf, objBodySEnumName, cellEnumNameOf, cellSEnumName,
      flParamName, rtAllocCellSName, rtRcIncName, rtRcDecName, rtArrCopyMoveName, rtArrCopyIncName,
      repEnums0_fc_valN, repEnums0_fc_valE, repEnums0_fc_valArr0, repEnums0_fc_valPS,
      repEnums0_fc_bodyArr, repEnums0_fc_cellLiveS,
      repEnums0_cn_mutFreeLists, repEnums0_cn_val,
      checkPattern, patternTypes_wildcard, patternTypes_bind, patternTypes_literal,
      patternTypes_pValN, patternTypes_pValArr0, patternTypes_pValPS,
      patternTypes_pCellLiveS, patternTypes_pCellFreeS, patternTypes_pBodyArr,
      inferType, inferTypes, checkArms, requireType, findDuplicate,
      bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_rt_arr_append_abs {P : MutProgram Nat} (hen : P.enums = repEnums [])
    (hsAdd31 : P.findSignature? "p_add31" = some ⟨[("a", .field), ("b", .field)], .field, false⟩)
    (hsACS : P.findSignature? "rt_alloc_cell_s" =
      some ⟨[("fl", nvFLTy), ("body", .enum "ObjBodyS")], .mutPtr (.enum "CellS"), true⟩)
    (hsDec : P.findSignature? "rt_rc_dec" = some ⟨[("fl", nvFLTy), ("v", .enum "Val")], .tuple [], true⟩)
    (hsCopyInc : P.findSignature? "rt_arr_copy_inc" =
      some ⟨[("src", .mutSlice (.enum "Val")), ("dst", .mutSlice (.enum "Val")),
        ("i", .field), ("stop", .field), ("dst_off", .field)], .tuple [], true⟩) :
    Aiur.Mutable.checkFunction P fn_arr_append = .ok () := by
  have htrapV : ∀ c m locs msg, inferType P c m locs (trapValE msg) = .ok (.enum "Val") :=
    fun c m locs msg => inferType_trapValE hen c m locs msg
  simp [Aiur.Mutable.checkFunction, fn_arr_append,
    letE, seqE, varE, litE,
    valEE, valArr0E, valPSE, valPtrOfE, bodyArrE, htrapV,
    hsAdd31, hsACS, hsDec, hsCopyInc, hen,
    mutFreeListsTy, freeListsTy, optCellSTy, optCellMTy, optCellLTy,
    optCellSEnumName, optCellMEnumName, optCellLEnumName,
    valTy, valEnumName, valPtrCtorOf, objBodySEnumName, flParamName,
    rtAllocCellSName, rtRcDecName, rtArrCopyIncName,
    repEnums0_fc_valE, repEnums0_fc_valArr0, repEnums0_fc_valPS, repEnums0_fc_bodyArr,
    repEnums0_cn_mutFreeLists, repEnums0_cn_val,
    checkPattern, patternTypes_wildcard, patternTypes_bind, patternTypes_literal,
    patternTypes_tuple2, patternTypes_pValArr0, patternTypes_pValPS,
    patternTypes_pCellLiveS, patternTypes_pCellFreeS, patternTypes_pBodyArr,
    inferType, inferTypes, checkArms, requireType, findDuplicate,
    bind, Except.bind, pure, Except.pure, Except.mapError]

private theorem check_rt_arr_extract_abs {P : MutProgram Nat} (hen : P.enums = repEnums [])
    (hsBlt31 : P.findSignature? "p_blt31" = some ⟨[("a", .field), ("b", .field)], .field, false⟩)
    (hsBlt : P.findSignature? "p_blt" =
      some ⟨[("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)], .field, false⟩)
    (hsACS : P.findSignature? "rt_alloc_cell_s" =
      some ⟨[("fl", nvFLTy), ("body", .enum "ObjBodyS")], .mutPtr (.enum "CellS"), true⟩)
    (hsCopyInc : P.findSignature? "rt_arr_copy_inc" =
      some ⟨[("src", .mutSlice (.enum "Val")), ("dst", .mutSlice (.enum "Val")),
        ("i", .field), ("stop", .field), ("dst_off", .field)], .tuple [], true⟩) :
    Aiur.Mutable.checkFunction P fn_arr_extract = .ok () := by
  have htrapV : ∀ c m locs msg, inferType P c m locs (trapValE msg) = .ok (.enum "Val") :=
    fun c m locs msg => inferType_trapValE hen c m locs msg
  simp [Aiur.Mutable.checkFunction, fn_arr_extract,
    letE, seqE, varE, litE, subE,
    valEE, valArr0E, valPSE, valPtrOfE, bodyArrE, htrapV,
    hsBlt31, hsACS, hsCopyInc, hen,
    mutFreeListsTy, freeListsTy, optCellSTy, optCellMTy, optCellLTy,
    optCellSEnumName, optCellMEnumName, optCellLEnumName,
    valTy, valEnumName, valPtrCtorOf, objBodySEnumName, flParamName,
    rtAllocCellSName, rtArrCopyIncName,
    repEnums0_fc_valE, repEnums0_fc_valArr0, repEnums0_fc_valPS, repEnums0_fc_bodyArr,
    repEnums0_cn_mutFreeLists, repEnums0_cn_val,
    checkPattern, patternTypes_wildcard, patternTypes_bind,
    patternTypes_tuple2, patternTypes_pValN, patternTypes_pValArr0, patternTypes_pValPS,
    patternTypes_pCellLiveS, patternTypes_pCellFreeS, patternTypes_pBodyArr,
    inferType, inferTypes, checkArms, requireType, findDuplicate,
    bind, Except.bind, pure, Except.pure, Except.mapError]
  repeat (
    conv => pattern inferType _ _ _ _ _; arg -1; whnf
    simp [varE, litE, hsBlt, checkPattern, patternTypes_wildcard, patternTypes_literal,
      findDuplicate, inferType, inferTypes, checkArms, requireType,
      bind, Except.bind, pure, Except.pure])

private theorem check_rt_arr_copy_slice_abs {P : MutProgram Nat} (hen : P.enums = repEnums [])
    (hsAdd31 : P.findSignature? "p_add31" = some ⟨[("a", .field), ("b", .field)], .field, false⟩)
    (hsBlt31 : P.findSignature? "p_blt31" = some ⟨[("a", .field), ("b", .field)], .field, false⟩)
    (hsBlt : P.findSignature? "p_blt" =
      some ⟨[("a_lo", .field), ("a_hi", .field), ("b_lo", .field), ("b_hi", .field)], .field, false⟩)
    (hsACS : P.findSignature? "rt_alloc_cell_s" =
      some ⟨[("fl", nvFLTy), ("body", .enum "ObjBodyS")], .mutPtr (.enum "CellS"), true⟩)
    (hsDec : P.findSignature? "rt_rc_dec" = some ⟨[("fl", nvFLTy), ("v", .enum "Val")], .tuple [], true⟩)
    (hsCopyInc : P.findSignature? "rt_arr_copy_inc" =
      some ⟨[("src", .mutSlice (.enum "Val")), ("dst", .mutSlice (.enum "Val")),
        ("i", .field), ("stop", .field), ("dst_off", .field)], .tuple [], true⟩) :
    Aiur.Mutable.checkFunction P fn_arr_copy_slice = .ok () := by
  have htrapV : ∀ c m locs msg, inferType P c m locs (trapValE msg) = .ok (.enum "Val") :=
    fun c m locs msg => inferType_trapValE hen c m locs msg
  simp [Aiur.Mutable.checkFunction, fn_arr_copy_slice,
    letE, seqE, varE, litE, addE, subE,
    valEE, valArr0E, valPSE, valPtrOfE, bodyArrE, htrapV,
    hsAdd31, hsBlt31, hsACS, hsDec, hsCopyInc, hen,
    mutFreeListsTy, freeListsTy, optCellSTy, optCellMTy, optCellLTy,
    optCellSEnumName, optCellMEnumName, optCellLEnumName,
    valTy, valEnumName, valPtrCtorOf, objBodySEnumName, flParamName,
    rtAllocCellSName, rtRcDecName, rtArrCopyIncName,
    repEnums0_fc_valE, repEnums0_fc_valArr0, repEnums0_fc_valPS, repEnums0_fc_bodyArr,
    repEnums0_cn_mutFreeLists, repEnums0_cn_val,
    checkPattern, patternTypes_wildcard, patternTypes_bind, patternTypes_literal,
    patternTypes_tuple2, patternTypes_tuple3, patternTypes_pValN, patternTypes_pValArr0,
    patternTypes_pValPS, patternTypes_pCellLiveS, patternTypes_pCellFreeS, patternTypes_pBodyArr,
    inferType, inferTypes, checkArms, requireType, findDuplicate,
    bind, Except.bind, pure, Except.pure, Except.mapError]
  repeat (
    conv => pattern inferType _ _ _ _ _; arg -1; whnf
    simp [varE, litE, hsBlt, checkPattern, patternTypes_wildcard, patternTypes_literal,
      findDuplicate, inferType, inferTypes, checkArms, requireType,
      bind, Except.bind, pure, Except.pure])

private theorem nv_tc : typecheck (nvProg.toField PrimSpec.GF) = .ok () := by
  apply typecheck_toField_of_withoutTables PrimSpec.goldilocks_smallCast rfl rfl
  unfold typecheckWithoutTables
  have hdecls : (checkMutDeclarations (nvProg.toField PrimSpec.GF).enums).mapError
      MutCheckError.invalidDeclarations = .ok () := by
    simp [nvProg, MutProgram.toField, MutProgram.map, repEnums_valid, Except.mapError]
  have hdup : findDuplicate ((nvProg.toField PrimSpec.GF).functions.map (·.name) ++
      (nvProg.toField PrimSpec.GF).maps.map (·.name)) [] = none := by
    have hfnNames : (nvProg.toField PrimSpec.GF).functions.map (·.name) =
        nvProg.functions.map (·.name) := by
      simp [MutProgram.toField, MutProgram.map, List.map_map, Function.comp_def, MutFunction.map]
    rw [hfnNames]
    exact nvProg_dupNat
  simp only [hdecls, hdup, bind, Except.bind]
  have hforMap : ∀ (fs : List (MutFunction Nat)),
      (for func in fs.map (MutFunction.map (Nat.cast : Nat → PrimSpec.GF)) do
        Aiur.Mutable.checkFunction (nvProg.toField PrimSpec.GF) func) =
      (for func in fs do Aiur.Mutable.checkFunction nvP0 func) := by
    intro fs
    induction fs with
    | nil => rfl
    | cons func rest ih =>
      have hcf : Aiur.Mutable.checkFunction (nvProg.toField PrimSpec.GF)
          (func.map (Nat.cast : Nat → PrimSpec.GF)) =
          Aiur.Mutable.checkFunction nvP0 func :=
        checkFunction_toField_tables_irrel nvProg (F := PrimSpec.GF) func
      simp only [List.map_cons, List.forIn_cons, hcf]
      cases Aiur.Mutable.checkFunction nvP0 func with
      | error _ => rfl
      | ok _ => exact ih
  have hforOk : ∀ (fs : List (MutFunction Nat)),
      (∀ func ∈ fs, Aiur.Mutable.checkFunction nvP0 func = .ok ()) →
      (for func in fs do Aiur.Mutable.checkFunction nvP0 func) = .ok () := by
    intro fs hfs
    induction fs with
    | nil => rfl
    | cons func rest ih =>
      simp only [List.forIn_cons, hfs func List.mem_cons_self]
      exact ih fun f' hf' => hfs f' (List.mem_cons_of_mem func hf')
  have hprimAll : ∀ func ∈ PrimSpec.primFunctions,
      Aiur.Mutable.checkFunction nvP0 func = .ok () := by
    have hptc := PrimSpec.primProgram_typecheck
    have hprimIn : ∀ func ∈ PrimSpec.primFunctions,
        Aiur.Mutable.checkFunction PrimSpec.primProgram func = .ok () := by
      unfold typecheck at hptc
      obtain ⟨_, _, r1⟩ := Aiur.except_bind_ok.mp hptc
      split at r1
      · cases r1
      · obtain ⟨_, _, r2⟩ := Aiur.except_bind_ok.mp r1
        exact fun func hf => Aiur.forIn_ok r2 func hf
    have hSig : ∀ nm sig, PrimSpec.primProgram.findSignature? nm = some sig →
        nvP0.findSignature? nm = some sig := by
      intro nm sig hfind
      unfold MutProgram.findSignature? at hfind ⊢
      cases hfn : PrimSpec.primProgram.findFunction? nm with
      | some f =>
        rw [hfn] at hfind
        simp only [Option.some.injEq] at hfind
        subst hfind
        have hfn' : PrimSpec.primProgram.functions.find? (·.name == nm) = some f := hfn
        have hmem : f ∈ PrimSpec.primFunctions := List.mem_of_find?_eq_some hfn'
        have hbeq := List.find?_some hfn'
        have hnm : f.name = nm := beq_iff_eq.mp hbeq
        subst hnm
        have hmemP0 : f ∈ nvP0.functions :=
          List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hmem)))
        simp [nvP0_findFunc f hmemP0]
      | none =>
        rw [hfn] at hfind
        cases hm : PrimSpec.primProgram.findMap? nm with
        | none => simp [hm] at hfind
        | some m =>
          rw [hm] at hfind
          simp only [Option.map_some, Option.some.injEq] at hfind
          subst hfind
          have hm' : PrimSpec.primProgram.maps.find? (·.name == nm) = some m := hm
          have hmemM : m ∈ PrimSpec.primMaps := List.mem_of_find?_eq_some hm'
          have hbeq := List.find?_some hm'
          have hnm : m.name = nm := beq_iff_eq.mp hbeq
          subst hnm
          have hnoF : nvP0.findFunction? m.name = none := by
            unfold MutProgram.findFunction?
            rw [List.find?_eq_none]
            intro g hg hbeq
            exact nvProg_disjFM g hg m hmemM (beq_iff_eq.mp hbeq)
          have hndMaps : (nvP0.maps.map (·.name)).Nodup :=
            (List.nodup_append.mp nvProg_ndAll).2.1
          have hfindM : nvP0.findMap? m.name = some m :=
            find?_eq_some_of_mem_nodup_name (f := MutMapDecl.name) hndMaps hmemM
          simp [hnoF, hfindM]
    intro func hfunc
    exact checkFunction_mono_of_empty_enums rfl hSig (hprimIn func hfunc)
  have hmainF0 := check_main_f0_abs nvP0_enums nvP0_sig_f0 nvP0_sig_field_of_u64
  have hextraCk := check_extra_abs nvP0_enums nvP0_sig_mod nvP0_sig_gcd nvP0_sig_divmod
    nvP0_sig_pow nvP0_sig_mul
  have hrtSc := check_rt_sc_abs nvP0_enums nvP0_sig_fpS nvP0_sig_fpM nvP0_sig_fpL
    nvP0_sig_acS nvP0_sig_acM nvP0_sig_acL nvP0_sig_inc
    nvP0_sig_dec nvP0_sig_dec_range nvP0_sig_copy_inc
  have hrtDisp := check_rt_dispatch_abs nvP0_enums nvP0_sig_add31 nvP0_sig_blt31
    nvP0_sig_fpS nvP0_sig_fpM nvP0_sig_fpL nvP0_sig_inc
    nvP0_sig_decS nvP0_sig_decM nvP0_sig_decL nvP0_sig_dec
    nvP0_sig_euS nvP0_sig_euM nvP0_sig_euL nvP0_sig_dec_range
    nvP0_sig_copy_move nvP0_sig_copy_inc
  have hrtArr1 := check_rt_arr1_abs nvP0_enums nvP0_sig_add31 nvP0_sig_blt31 nvP0_sig_range31
    nvP0_sig_acS nvP0_sig_inc nvP0_sig_dec nvP0_sig_copy_move nvP0_sig_copy_inc
  have hrtApp := check_rt_arr_append_abs nvP0_enums nvP0_sig_add31
    nvP0_sig_acS nvP0_sig_dec nvP0_sig_copy_inc
  have hrtExt := check_rt_arr_extract_abs nvP0_enums nvP0_sig_blt31 nvP0_sig_blt
    nvP0_sig_acS nvP0_sig_copy_inc
  have hrtCopy := check_rt_arr_copy_slice_abs nvP0_enums nvP0_sig_add31 nvP0_sig_blt31
    nvP0_sig_blt nvP0_sig_acS nvP0_sig_dec nvP0_sig_copy_inc
  change (for func in nvProg.functions.map (MutFunction.map (Nat.cast : Nat → PrimSpec.GF)) do
      Aiur.Mutable.checkFunction (nvProg.toField PrimSpec.GF) func) = .ok ()
  rw [hforMap]
  apply hforOk
  intro func hfunc
  simp only [nvProg, defaultPrimFns, List.mem_append] at hfunc
  rcases hfunc with (hmain | hrt) | (hprim | hextra)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmain
    rcases hmain with rfl | rfl
    · exact hmainF0.1
    · exact hmainF0.2
  · simp only [runtimeFunctions, List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact hrtSc _ (by simp)
    · exact hrtSc _ (by simp)
    · exact hrtSc _ (by simp)
    · exact hrtSc _ (by simp)
    · exact hrtSc _ (by simp)
    · exact hrtSc _ (by simp)
    · exact hrtDisp _ (by simp)
    · exact hrtSc _ (by simp)
    · exact hrtSc _ (by simp)
    · exact hrtSc _ (by simp)
    · exact hrtDisp _ (by simp)
    · exact hrtDisp _ (by simp)
    · exact hrtSc _ (by simp)
    · exact hrtSc _ (by simp)
    · exact hrtSc _ (by simp)
    · exact hrtDisp _ (by simp)
    · exact hrtDisp _ (by simp)
    · exact hrtDisp _ (by simp)
    · exact hrtDisp _ (by simp)
    · exact hrtDisp _ (by simp)
    · exact hrtDisp _ (by simp)
    · exact hrtDisp _ (by simp)
    · exact hrtArr1 _ (by simp)
    · exact hrtArr1 _ (by simp)
    · exact hrtArr1 _ (by simp)
    · exact hrtArr1 _ (by simp)
    · exact hrtArr1 _ (by simp)
    · exact hrtArr1 _ (by simp)
    · exact hrtArr1 _ (by simp)
    · exact hrtApp
    · exact hrtExt
    · exact hrtCopy
    · exact hrtArr1 _ (by simp)
    · exact hrtArr1 _ (by simp)
  · exact hprimAll func hprim
  · simp only [extraPrimFunctions, List.mem_cons, List.not_mem_nil, or_false] at hextra
    rcases hextra with rfl | rfl
    · exact hextraCk.1
    · exact hextraCk.2

private theorem nv_eval :
    EvalFn (nvProg.toField PrimSpec.GF) (entryName 0)
      [] ([], []) (.field (42 : PrimSpec.GF))
      ([], [encFreeLists (fun _ => 0) PhysState.empty]) := by
  let ram0 : MutRam PrimSpec.GF := [encFreeLists (fun _ => 0) PhysState.empty]
  have hfindProgFunc : ∀ func ∈ nvProg.functions, nvProg.findFunction? func.name = some func := by
    intro _ hfunc
    exact find?_eq_some_of_mem_nodup_name (f := MutFunction.name) nvProg_ndFuncs hfunc
  have hfindMain : (nvProg.toField PrimSpec.GF).findFunction? "main0" =
      some (nvMainFn.map Nat.cast) := by
    rw [findFunction?_toField_eq]
    have h := hfindProgFunc nvMainFn (by simp [nvProg])
    simpa [nvMainFn] using congrArg (Option.map (MutFunction.map Nat.cast)) h
  have hfindF0 : (nvProg.toField PrimSpec.GF).findFunction? "f0" =
      some (nvF0Fn.map Nat.cast) := by
    rw [findFunction?_toField_eq]
    have h := hfindProgFunc nvF0Fn (by simp [nvProg])
    simpa [nvF0Fn] using congrArg (Option.map (MutFunction.map Nat.cast)) h
  have hfindPack : (nvProg.toField PrimSpec.GF).findFunction? "p_field_of_u64" =
      some (PrimSpec.pFieldOfU64.map Nat.cast) := by
    rw [findFunction?_toField_eq]
    have h := hfindProgFunc PrimSpec.pFieldOfU64
      (by simp [nvProg, defaultPrimFns, PrimSpec.primFunctions])
    simpa [PrimSpec.pFieldOfU64] using congrArg (Option.map (MutFunction.map Nat.cast)) h
  have hfindR31 : (nvProg.toField PrimSpec.GF).findFunction? "p_range31" =
      some (PrimSpec.range31.map Nat.cast) := by
    rw [findFunction?_toField_eq]
    have h := hfindProgFunc PrimSpec.range31
      (by simp [nvProg, defaultPrimFns, PrimSpec.primFunctions])
    simpa [PrimSpec.range31] using congrArg (Option.map (MutFunction.map Nat.cast)) h
  have hnotFnOfMap : ∀ m ∈ nvProg.maps, (nvProg.toField PrimSpec.GF).findFunction? m.name = none := by
    intro m hm
    rw [findFunction?_toField_eq]
    have hnone : nvProg.findFunction? m.name = none := by
      unfold MutProgram.findFunction?
      rw [List.find?_eq_none]
      intro g hg hbeq
      exact nvProg_disjFM g hg m hm (beq_iff_eq.mp hbeq)
    simp [hnone]
  have hrange256 : List.range 256 = 0 :: List.range' 1 255 := by
    rw [List.range_eq_range']; rfl
  have hevU8PairZero : EvalFn (nvProg.toField PrimSpec.GF) "u8_pair_range"
      [.field (0 : PrimSpec.GF), .field (0 : PrimSpec.GF)] ([], ram0)
      (.tuple []) ([], ram0) := by
    refine EvalFn.intro (locals := []) (expr := .tuple []) ?_ (EvalExpr.tuple .nil)
    have hnotFn : (nvProg.toField PrimSpec.GF).findFunction? "u8_pair_range" = none :=
      hnotFnOfMap PrimSpec.u8PairRangeMap (by simp [nvProg, defaultPrimMaps, PrimSpec.primMaps])
    have hmap : (nvProg.toField PrimSpec.GF).findMap? "u8_pair_range" = some PrimSpec.u8PairRangeMap := rfl
    have htblIn : (nvProg.toField PrimSpec.GF).findTable? "u8_pair_in" =
        some (PrimSpec.mapTable Nat.cast PrimSpec.u8PairInTable) := by
      rw [findTable?_toField_eq]
      have h : nvProg.findTable? "u8_pair_in" = some PrimSpec.u8PairInTable := by
        simp [MutProgram.findTable?, nvProg, defaultPrimTables, PrimSpec.primTables,
          PrimSpec.u8RangeInTable, PrimSpec.u8RangeOutTable, PrimSpec.u7RangeInTable,
          PrimSpec.u7RangeOutTable, PrimSpec.u8PairInTable]
      rw [h]; rfl
    have htblOut : (nvProg.toField PrimSpec.GF).findTable? "u8_pair_unit_out" =
        some (PrimSpec.mapTable Nat.cast PrimSpec.u8PairUnitOutTable) := by
      rw [findTable?_toField_eq]
      have h : nvProg.findTable? "u8_pair_unit_out" = some PrimSpec.u8PairUnitOutTable := by
        simp [MutProgram.findTable?, nvProg, defaultPrimTables, PrimSpec.primTables,
          PrimSpec.u8RangeInTable, PrimSpec.u8RangeOutTable, PrimSpec.u7RangeInTable,
          PrimSpec.u7RangeOutTable, PrimSpec.u8PairInTable, PrimSpec.u8PairUnitOutTable]
      rw [h]; rfl
    have hpairHead : ∃ tl, PrimSpec.u8Pairs = (0, 0) :: tl := by
      refine ⟨(List.range' 1 255).map (fun b => (0, b)) ++
          (List.range' 1 255).flatMap (fun a => (0 :: List.range' 1 255).map fun b => (a, b)), ?_⟩
      unfold PrimSpec.u8Pairs
      rw [hrange256, List.flatMap_cons, List.map_cons, List.cons_append]
    obtain ⟨tl, htl⟩ := hpairHead
    simp [-List.reduceReplicate, prepareCall, lookupMap, MutProgram.mapRows, hnotFn, hmap,
      htblIn, htblOut, PrimSpec.u8PairRangeMap, PrimSpec.mapTable, PrimSpec.u8PairInTable,
      PrimSpec.u8PairUnitOutTable, PrimSpec.u8PairInRows, PrimSpec.u8PairUnitOutRows, htl,
      MutValue.type, MutValue.wellFormed, MutValue.toConstant?, MutValue.hasType,
      MutConstant.map, MutConstant.toExpr]
  have hevU8Zero : EvalFn (nvProg.toField PrimSpec.GF) "u8_range"
      [.field (0 : PrimSpec.GF)] ([], ram0)
      (.tuple []) ([], ram0) := by
    refine EvalFn.intro (locals := []) (expr := .tuple []) ?_ (EvalExpr.tuple .nil)
    have hnotFn : (nvProg.toField PrimSpec.GF).findFunction? "u8_range" = none :=
      hnotFnOfMap PrimSpec.u8RangeMap (by simp [nvProg, defaultPrimMaps, PrimSpec.primMaps])
    have hmap : (nvProg.toField PrimSpec.GF).findMap? "u8_range" = some PrimSpec.u8RangeMap := rfl
    have htblIn : (nvProg.toField PrimSpec.GF).findTable? "u8_range_in" =
        some (PrimSpec.mapTable Nat.cast PrimSpec.u8RangeInTable) := by
      rw [findTable?_toField_eq]
      have h : nvProg.findTable? "u8_range_in" = some PrimSpec.u8RangeInTable := by
        simp [MutProgram.findTable?, nvProg, defaultPrimTables, PrimSpec.primTables,
          PrimSpec.u8RangeInTable]
      rw [h]; rfl
    have htblOut : (nvProg.toField PrimSpec.GF).findTable? "u8_range_out" =
        some (PrimSpec.mapTable Nat.cast PrimSpec.u8RangeOutTable) := by
      rw [findTable?_toField_eq]
      have h : nvProg.findTable? "u8_range_out" = some PrimSpec.u8RangeOutTable := by
        simp [MutProgram.findTable?, nvProg, defaultPrimTables, PrimSpec.primTables,
          PrimSpec.u8RangeInTable, PrimSpec.u8RangeOutTable]
      rw [h]; rfl
    have hrep256 : List.replicate 256 (MutValue.tuple [] : MutConstant Nat) =
        .tuple [] :: List.replicate 255 (.tuple []) := rfl
    simp [-List.reduceReplicate, prepareCall, lookupMap, MutProgram.mapRows, hnotFn, hmap,
      htblIn, htblOut, PrimSpec.u8RangeMap, PrimSpec.mapTable, PrimSpec.u8RangeInTable,
      PrimSpec.u8RangeOutTable, PrimSpec.rangeInRows, PrimSpec.rangeOutRows, hrange256, hrep256,
      MutValue.type, MutValue.wellFormed, MutValue.toConstant?, MutValue.hasType,
      MutConstant.map, MutConstant.toExpr]
  have hevU7Zero : EvalFn (nvProg.toField PrimSpec.GF) "u7_range"
      [.field (0 : PrimSpec.GF)] ([], ram0)
      (.tuple []) ([], ram0) := by
    refine EvalFn.intro (locals := []) (expr := .tuple []) ?_ (EvalExpr.tuple .nil)
    have hnotFn : (nvProg.toField PrimSpec.GF).findFunction? "u7_range" = none :=
      hnotFnOfMap PrimSpec.u7RangeMap (by simp [nvProg, defaultPrimMaps, PrimSpec.primMaps])
    have hmap : (nvProg.toField PrimSpec.GF).findMap? "u7_range" = some PrimSpec.u7RangeMap := rfl
    have htblIn : (nvProg.toField PrimSpec.GF).findTable? "u7_range_in" =
        some (PrimSpec.mapTable Nat.cast PrimSpec.u7RangeInTable) := by
      rw [findTable?_toField_eq]
      have h : nvProg.findTable? "u7_range_in" = some PrimSpec.u7RangeInTable := by
        simp [MutProgram.findTable?, nvProg, defaultPrimTables, PrimSpec.primTables,
          PrimSpec.u8RangeInTable, PrimSpec.u8RangeOutTable, PrimSpec.u7RangeInTable]
      rw [h]; rfl
    have htblOut : (nvProg.toField PrimSpec.GF).findTable? "u7_range_out" =
        some (PrimSpec.mapTable Nat.cast PrimSpec.u7RangeOutTable) := by
      rw [findTable?_toField_eq]
      have h : nvProg.findTable? "u7_range_out" = some PrimSpec.u7RangeOutTable := by
        simp [MutProgram.findTable?, nvProg, defaultPrimTables, PrimSpec.primTables,
          PrimSpec.u8RangeInTable, PrimSpec.u8RangeOutTable, PrimSpec.u7RangeInTable,
          PrimSpec.u7RangeOutTable]
      rw [h]; rfl
    have hrange128 : List.range 128 = 0 :: List.range' 1 127 := by
      rw [List.range_eq_range']; rfl
    have hrep128 : List.replicate 128 (MutValue.tuple [] : MutConstant Nat) =
        .tuple [] :: List.replicate 127 (.tuple []) := rfl
    simp [-List.reduceReplicate, prepareCall, lookupMap, MutProgram.mapRows, hnotFn, hmap,
      htblIn, htblOut, PrimSpec.u7RangeMap, PrimSpec.mapTable, PrimSpec.u7RangeInTable,
      PrimSpec.u7RangeOutTable, PrimSpec.rangeInRows, PrimSpec.rangeOutRows, hrange128, hrep128,
      MutValue.type, MutValue.wellFormed, MutValue.toConstant?, MutValue.hasType,
      MutConstant.map, MutConstant.toExpr]
  have hevR31Zero : EvalFn (nvProg.toField PrimSpec.GF) "p_range31"
      [.field (0 : PrimSpec.GF)] ([], ram0)
      (.tuple []) ([], ram0) := by
    refine EvalFn.intro (locals := [("x", .field (0 : PrimSpec.GF))])
      (expr := (PrimSpec.range31.map (Nat.cast : Nat → PrimSpec.GF)).body) ?_ ?_
    · simp [prepareCall, hfindR31, PrimSpec.range31, MutFunction.map, MutValue.type]
    · simp only [PrimSpec.range31, MutFunction.map, MutExpr.map, MutPattern.map,
        List.map_cons, List.map_nil]
      refine EvalExpr.letValue
        (middle := ([], ram0))
        (input := MutConstant.toValue
          (MutValue.tuple [.field (0 : PrimSpec.GF), .field 0, .field 0, .field 0]))
        (bindings := [("b0", .field 0), ("b1", .field 0), ("b2", .field 0), ("b3", .field 0)])
        ?_ (by simp [MutPattern.bindings, MutPattern.bindingsList, MutConstant.toValue,
          MutValue.mapAddress]) ?_
      · exact EvalExpr.hint (EvalExpr.var rfl) (by
          simp [MutValue.WellTyped, MutValue.hasType, MutValue.type, MutValue.wellFormed])
      · refine EvalExpr.letValue (bindings := [])
          (EvalExpr.call (EvalArgs.cons (EvalExpr.var rfl) (EvalArgs.cons (EvalExpr.var rfl) .nil))
            hevU8PairZero)
          (by simp [MutPattern.bindings]) ?_
        refine EvalExpr.letValue (bindings := [])
          (EvalExpr.call (EvalArgs.cons (EvalExpr.var rfl) .nil) hevU8Zero)
          (by simp [MutPattern.bindings]) ?_
        refine EvalExpr.letValue (bindings := [])
          (EvalExpr.call (EvalArgs.cons (EvalExpr.var rfl) .nil) hevU7Zero)
          (by simp [MutPattern.bindings]) ?_
        refine EvalExpr.assertEq (x := .field (0 : PrimSpec.GF)) (y := .field (0 : PrimSpec.GF))
          (EvalExpr.var rfl) ?_ (by simp [evalAssertEq, MutValue.pointerFree])
        refine EvalExpr.binary (x := .field (0 : PrimSpec.GF)) (y := .field (0 : PrimSpec.GF))
          (EvalExpr.binary (x := .field (0 : PrimSpec.GF)) (y := .field (0 : PrimSpec.GF))
            (EvalExpr.binary (x := .field (0 : PrimSpec.GF)) (y := .field (0 : PrimSpec.GF))
              (EvalExpr.var rfl)
              (EvalExpr.binary EvalExpr.literal (EvalExpr.var rfl) (by simp [evalBinOp]))
              (by simp [evalBinOp]))
            (EvalExpr.binary EvalExpr.literal (EvalExpr.var rfl) (by simp [evalBinOp]))
            (by simp [evalBinOp]))
          (EvalExpr.binary EvalExpr.literal (EvalExpr.var rfl) (by simp [evalBinOp]))
          (by simp [evalBinOp])
  have hevPack42 : EvalFn (nvProg.toField PrimSpec.GF) "p_field_of_u64"
      [.field (42 : PrimSpec.GF), .field (0 : PrimSpec.GF)]
      ([], ram0)
      (.field (42 : PrimSpec.GF)) ([], ram0) := by
    refine EvalFn.intro (locals := [("lo", .field (42 : PrimSpec.GF)), ("hi", .field (0 : PrimSpec.GF))])
      (expr := (PrimSpec.pFieldOfU64.map (Nat.cast : Nat → PrimSpec.GF)).body) ?_ ?_
    · simp [prepareCall, hfindPack, PrimSpec.pFieldOfU64, MutFunction.map, MutValue.type]
    · simp only [PrimSpec.pFieldOfU64, MutFunction.map, MutExpr.map, MutPattern.map,
        List.map_cons, List.map_nil]
      refine EvalExpr.letValue (bindings := [])
        (EvalExpr.call (EvalArgs.cons (EvalExpr.var rfl) .nil) hevR31Zero)
        (by simp [MutPattern.bindings]) ?_
      refine EvalExpr.binary (x := .field (42 : PrimSpec.GF)) (y := .field (0 : PrimSpec.GF))
        (EvalExpr.var rfl)
        (EvalExpr.binary EvalExpr.literal (EvalExpr.var rfl) (by simp [evalBinOp]))
        (by simp [evalBinOp])
  have hevF0 : EvalFn (nvProg.toField PrimSpec.GF) "f0"
      [flPtr] ([], ram0)
      (.construct valEnumName "N" [.field (42 : PrimSpec.GF), .field (0 : PrimSpec.GF)])
      ([], ram0) := by
    refine EvalFn.intro (locals := [(flParamName, flPtr)])
      (expr := (nvF0Fn.map (Nat.cast : Nat → PrimSpec.GF)).body) ?_ ?_
    · simp [prepareCall, hfindF0, nvF0Fn, MutFunction.map, flPtr, mutFreeListsTy, freeListsTy,
        optCellSTy, optCellMTy, optCellLTy, MutValue.type]
    · simp only [nvF0Fn, MutFunction.map, litU64E, valNE, litE, limbLimit,
        MutExpr.map, List.map_cons, List.map_nil]
      exact EvalExpr.construct (EvalArgs.cons EvalExpr.literal (EvalArgs.cons EvalExpr.literal .nil))
  rw [entryName_zero]
  refine EvalFn.intro (locals := [])
    (expr := (nvMainFn.map (Nat.cast : Nat → PrimSpec.GF)).body) ?_ ?_
  · simp [prepareCall, hfindMain, nvMainFn, MutFunction.map]
  · simp only [nvMainFn, MutFunction.map, letE, freeListsInitE, optNoneOfE,
      optCellEnumNameOf, varE, pValN, pValC0, MutExpr.map, MutPattern.map,
      List.map_cons, List.map_nil]
    refine EvalExpr.letValue (middle := ([], ram0)) (input := flPtr)
      (bindings := [(flParamName, flPtr)]) ?_ ?_ ?_
    · simpa [ram0, flPtr, encFreeLists, encOptCellOf, freeListsTy, optCellSTy, optCellMTy,
        optCellLTy, optCellEnumNameOf, optCellSEnumName, optCellMEnumName, optCellLEnumName,
        PhysState.empty, MutValue.type] using
        EvalExpr.alloc (program := nvProg.toField PrimSpec.GF) (locals := [])
          (midHeap := []) (midRam := [])
          (EvalExpr.tuple (F := PrimSpec.GF)
            (EvalArgs.cons (EvalExpr.construct (name := optCellSEnumName) (ctor := "None") EvalArgs.nil)
              (EvalArgs.cons (EvalExpr.construct (name := optCellMEnumName) (ctor := "None") EvalArgs.nil)
                (EvalArgs.cons (EvalExpr.construct (name := optCellLEnumName) (ctor := "None") EvalArgs.nil)
                  EvalArgs.nil))))
    · simp [MutPattern.bindings]
    · simp only [List.cons_append, List.nil_append]
      refine EvalExpr.matchValue (middle := ([], ram0))
        (input := .construct valEnumName "N" [.field (42 : PrimSpec.GF), .field (0 : PrimSpec.GF)])
        (bindings := [("_rlo", .field (42 : PrimSpec.GF)), ("_rhi", .field (0 : PrimSpec.GF))])
        (body := .call "p_field_of_u64" [.var "_rlo", .var "_rhi"]) ?_ ?_ ?_
      · refine EvalExpr.call ?_ hevF0
        exact EvalArgs.cons (EvalExpr.var rfl) .nil
      · simp [selectArm, MutPattern.bindings, MutPattern.bindingsList]
      · refine EvalExpr.call ?_ hevPack42
        exact EvalArgs.cons (EvalExpr.var rfl) (EvalArgs.cons (EvalExpr.var rfl) .nil)

/-- Concrete Goldilocks non-vacuity witness instantiating `compileFirToMutable_entry_backward`
on `nvConstFir` (`f0() = 42`): proves all premises hold simultaneously over `PrimSpec.GF`
(compilation, fast table-bridge typechecking, and big-step `EvalFn` derivation) and derives exact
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
  obtain ⟨hheap, k, w, rv, H', hfir, hown, hden, hmatch⟩ :=
    compileFirToMutable_entry_backward PrimSpec.goldilocks_smallCast nv_comp nv_tc
      (i := 0) (exp := 0) rfl (by decide) (ns := []) (fun _ h => by cases h) nv_eval
  exact ⟨nvOwnP, nvProg, [], [encFreeLists (fun _ => 0) PhysState.empty], k, w, rv, H',
    nv_comp, nv_tc, nv_eval, hheap, hfir, hown, hden, hmatch⟩

end NonVacuity

end IxCCAiur.Mutable
