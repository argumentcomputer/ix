import IxCC.Recheck.UnboxedCheck
import IxCC.Own.Plain.Proof.InPlace

/-!
# Soundness Proofs for `@[unboxed]` (`IxCC.Recheck.Proof.UnboxedCheck`)

Proves:
- `shapeUnboxed_rejects_boxed`: explicit rejection lemmas for `.nat`, `.data _`,
  `.fn _ _`, `.inter _ _`, `.any`, and boxed `.arr`.
- `scalarPrimUnboxed_rejects_tagged_prims`: explicit rejection of tagged-only
  scalar primitives (`.natPow`, `.natGcd`, `.natShl`) and unsupported word
  comparison ops (`.decEq`, `.decLt`, `.decLe`).
- `checkUnboxed_rejects_none_arrLayout` & `checkUnboxed_rejects_none_rcOwn`:
  fail-closed rejection when `arrLayout` or `rcOwn` is absent.
- `funUnboxedFir_spec`: decomposes `funUnboxedFir F L f = true` into
  `arrLayoutOk`, unboxed parameter/local/return shapes with exact `varWidth` /
  `retWidth` agreement, and `unboxedNoCoercions = true`.
- `funcHasNatOverflow_false_spec`: any function `g` with `funcHasNatOverflow P g = false`
  exists in `P` and has zero `.fail .natOverflow` blocks.
- **`checkUnboxed_sound`**: whenever `checkUnboxed` accepts function `f` over
  `reach` in `P`, then:
  1. `arrLayout? = some L` and `rcOwn? = some rcOwn` with `arrLayoutOk rcOwn.fir L = true`;
  2. every `g` transitively reachable from `f` (`LirReach P f g`) is a source function
     (`g < rcOwn.layout.sourceCount`) or a runtime procedure
     `Cfg.Rc.RawGate.allow rcOwn.layout rcOwn.ll .unboxed` admits, and has
     `funcHasNatOverflow P g = false`;
  3. for every reachable user function `g` (`LirReach P f g`, `g < cfgSize`),
     `funUnboxedFir rcOwn.fir L g = true`.
-/

set_option autoImplicit false

namespace IxCC.Recheck.UnboxedCheck

open IxCC.Fir (Var JoinId FunId Arg Rhs Code Alt)
open IxCC.Cfg.Rc.Raw (ArrLayout arrLayoutOk)
open IxCC.Own.Plain.InPlace (InPlaceOwnCtx LirReach lirCallees checkLirReachClosed
  lirReach_mem_of_closed)

/-! ## Shape rejection lemmas -/

/-- `shapeUnboxed` rejects every boxed/unbounded shape class. -/
theorem shapeUnboxed_rejects_boxed :
    shapeUnboxed .nat = false ∧
    shapeUnboxed .any = false ∧
    (∀ d, shapeUnboxed (.data d) = false) ∧
    (∀ a b, shapeUnboxed (.fn a b) = false) ∧
    (∀ a b, shapeUnboxed (.inter a b) = false) ∧
    (∀ e len, e.elemKind = .boxed → shapeUnboxed (.arr e len) = false) := by
  refine ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro e len h
  simp [shapeUnboxed, h]

/-- `shapeUnboxed` admits `.irr`, `.word w`, bounded `.natLt b` (`b ≤ 2^64`),
`.enum ind`, and packed arrays. -/
theorem shapeUnboxed_admits_unboxed :
    shapeUnboxed .irr = true ∧
    (∀ w, shapeUnboxed (.word w) = true) ∧
    (∀ ind, shapeUnboxed (.enum ind) = true) ∧
    (∀ b, (Shape.widthOfBound b).isSome = true → shapeUnboxed (.natLt b) = true) ∧
    (∀ e len, e.elemKind ≠ .boxed → shapeUnboxed (.arr e len) = true) := by
  refine ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ h => h, ?_⟩
  intro e len h
  simp [shapeUnboxed, bne_iff_ne, h]

/-- `scalarPrimUnboxed` rejects tagged-only `Nat` primitives (`.natPow`, `.natGcd`,
`.natShl`) and unsupported word comparison ops (`.decEq`, `.decLt`, `.decLe`). -/
theorem scalarPrimUnboxed_rejects_tagged_prims (L : ArrLayout) (f : FunId) (x : Var)
    (args : List Arg) :
    scalarPrimUnboxed L f x .natPow args = false ∧
    scalarPrimUnboxed L f x .natGcd args = false ∧
    scalarPrimUnboxed L f x .natShl args = false ∧
    (∀ w, scalarPrimUnboxed L f x (.word w .decEq) args = false) ∧
    (∀ w, scalarPrimUnboxed L f x (.word w .decLt) args = false) ∧
    (∀ w, scalarPrimUnboxed L f x (.word w .decLe) args = false) := by
  refine ⟨?_, ?_, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ <;>
    simp [scalarPrimUnboxed, Rt.LowerRaw.isNatRaw64]

/-! ## Fail-closed rejection when `arrLayout?` or `rcOwn?` is absent -/

theorem checkUnboxed_rejects_none_arrLayout {cfgSize : Nat}
    {rcOwn? : Option InPlaceOwnCtx}
    {P : Lir.Program} {f : Lir.FunId} {reach : List Lir.FunId} :
    (checkUnboxed cfgSize none rcOwn? P f reach).isOk = false := by
  rfl

theorem checkUnboxed_rejects_none_rcOwn {cfgSize : Nat}
    {L : ArrLayout}
    {P : Lir.Program} {f : Lir.FunId} {reach : List Lir.FunId} :
    (checkUnboxed cfgSize (some L) none P f reach).isOk = false := by
  rfl

/-! ## Component specifications -/

theorem funUnboxedFir_spec {F : Fir.Program} {L : ArrLayout} {f : FunId}
    (h : funUnboxedFir F L f = true) :
    arrLayoutOk F L = true ∧
    ∃ fd, F.fun? f = some fd ∧
      (∀ p ∈ fd.params, varUnboxed L (L.cert.fn f) f p.1 = true) ∧
      (∀ x ∈ codeLocalVars fd.body, varUnboxed L (L.cert.fn f) f x = true) ∧
      retUnboxed L (L.cert.fn f) f = true ∧
      unboxedNoCoercions F L f .leaf fd.body = true := by
  unfold funUnboxedFir at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hlok, hrest⟩ := h
  cases hfd : F.fun? f with
  | none => simp [hfd] at hrest
  | some fd =>
    simp only [hfd, Bool.and_eq_true, List.all_eq_true] at hrest
    obtain ⟨⟨⟨hps, hls⟩, hret⟩, hnc⟩ := hrest
    exact ⟨hlok, fd, rfl, hps, hls, hret, hnc⟩

theorem funcHasNatOverflow_false_spec {P : Lir.Program} {g : Lir.FunId}
    (h : funcHasNatOverflow P g = false) :
    ∃ fn, P.funcs[g]? = some fn ∧
      (∀ blk ∈ fn.blocks.toList, blk.term ≠ .fail .natOverflow) := by
  unfold funcHasNatOverflow at h
  cases hfn : P.funcs[g]? with
  | none => simp [hfn] at h
  | some fn =>
    simp only [hfn, lirHasNatOverflow] at h
    refine ⟨fn, rfl, ?_⟩
    intro blk hblk heq
    have hany : fn.blocks.toList.any (fun b => b.term == .fail .natOverflow) = true := by
      rw [List.any_eq_true]
      exact ⟨blk, hblk, by simpa using heq⟩
    rw [hany] at h
    cases h

/-- What `varUnboxed` admits: an unboxed shape whose layout width agrees with its slot, or a
`.nat` the layout holds in a raw 64-bit register. -/
theorem varUnboxed_iff {L : ArrLayout} {fs : Fir.Shape.FunShapes} {f : FunId} {x : Var} :
    varUnboxed L fs f x = true ↔
      (shapeUnboxed (fs.var x) = true ∧ varSlotOk L f x (fs.var x) = true) ∨
        (fs.var x = .nat ∧ L.varWidth f x = some .w64) := by
  simp [varUnboxed, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]

/-! ## Top-level `@[unboxed]` soundness theorem -/

/-- **`@[unboxed]` Soundness (`checkUnboxed_sound`)**: whenever `checkUnboxed`
accepts function `f` over `reach` in `P`, then:
1. Both `arrLayout? = some L` and `rcOwn? = some rcOwn` are present with
   `arrLayoutOk rcOwn.fir L = true`;
2. Every `g` transitively reachable from `f` (`LirReach P f g`) is a source function or a
   runtime procedure `Cfg.Rc.RawGate.allow rcOwn.layout rcOwn.ll .unboxed` admits (no
   constructor cell, constructor reset/reuse or boxed array procedure), and has
   `funcHasNatOverflow P g = false`;
3. Every reachable user function `g` (`LirReach P f g`, `g < cfgSize`) satisfies
   `funUnboxedFir rcOwn.fir L g = true` (every param/local/join/return is
   `shapeUnboxed` with matching `varWidth`/`retWidth`, and zero `tagged ↔ raw`
   boundary coercions). -/
theorem checkUnboxed_sound {cfgSize : Nat} {arrLayout? : Option ArrLayout}
    {rcOwn? : Option InPlaceOwnCtx}
    {P : Lir.Program} {f : Lir.FunId} {reach : List Lir.FunId}
    (h : checkUnboxed cfgSize arrLayout? rcOwn? P f reach = .ok ()) :
    ∃ (L : ArrLayout) (rcOwn : InPlaceOwnCtx),
      arrLayout? = some L ∧
      rcOwn? = some rcOwn ∧
      arrLayoutOk rcOwn.fir L = true ∧
      (∀ g, LirReach P f g → g < rcOwn.layout.sourceCount ∨
        g ∈ Cfg.Rc.RawGate.allow rcOwn.layout rcOwn.ll .unboxed) ∧
      (∀ g, LirReach P f g → funcHasNatOverflow P g = false) ∧
      (∀ g, LirReach P f g → g < cfgSize → funUnboxedFir rcOwn.fir L g = true) := by
  cases arrLayout? with
  | none => simp [checkUnboxed, throw, throwThe, MonadExceptOf.throw] at h
  | some L =>
    cases rcOwn? with
    | none => simp [checkUnboxed, throw, throwThe, MonadExceptOf.throw] at h
    | some rcOwn =>
      unfold checkUnboxed at h
      simp only [bind, Except.bind] at h
      by_cases hcl : checkLirReachClosed P f reach
      · simp only [hcl, ↓reduceIte, pure, Except.pure] at h
        by_cases hlok : arrLayoutOk rcOwn.fir L
        · simp only [hlok, ↓reduceIte] at h
          cases hgate : Cfg.Rc.RawGate.firstRefused rcOwn.layout.sourceCount
              (Cfg.Rc.RawGate.allow rcOwn.layout rcOwn.ll .unboxed) reach with
          | some bad => simp [hgate, throw, throwThe, MonadExceptOf.throw] at h
          | none =>
          simp only [hgate] at h
          cases hfb : reach.find? (funcHasNatOverflow P) with
          | some bad => simp [hfb, throw, throwThe, MonadExceptOf.throw] at h
          | none =>
            simp only [hfb] at h
            cases huf : reach.find? (fun g => g < cfgSize && !funUnboxedFir rcOwn.fir L g) with
            | some bad => simp [huf, throw, throwThe, MonadExceptOf.throw] at h
            | none =>
              refine ⟨L, rcOwn, rfl, rfl, hlok, ?_, ?_, ?_⟩
              · intro g hrg
                exact Cfg.Rc.RawGate.firstRefused_eq_none hgate g (lirReach_mem_of_closed hcl hrg)
              · intro g hrg
                have hmem := lirReach_mem_of_closed hcl hrg
                have hne := List.find?_eq_none.mp hfb g hmem
                cases hval : funcHasNatOverflow P g with
                | false => rfl
                | true => exact False.elim (hne hval)
              · intro g hrg hlt
                have hmem := lirReach_mem_of_closed hcl hrg
                have hne := List.find?_eq_none.mp huf g hmem
                cases hval : funUnboxedFir rcOwn.fir L g with
                | true => rfl
                | false =>
                  exfalso
                  apply hne
                  simp [hlt, hval]
        · simp [hlok, throw, throwThe, MonadExceptOf.throw] at h
      · simp [hcl, throw, throwThe, MonadExceptOf.throw] at h

end IxCC.Recheck.UnboxedCheck
