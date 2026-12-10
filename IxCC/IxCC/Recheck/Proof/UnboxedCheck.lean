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
- `boxedOrTaggedProcs_arr_contains_arrReuse`: all 5 array-route constructor
  reuse runtime procedures (`arrIsUniqueProc`, `arrResetWrapper`,
  `arrResetUWrapper`, `arrReuseWrapper`, `arrReuseUWrapper`) belong to
  `boxedOrTaggedProcs layout true`.
- `checkUnboxed_rejects_none_arrLayout` & `checkUnboxed_rejects_none_rcOwn`:
  fail-closed rejection when `arrLayout` or `rcOwn` is absent.
- `funUnboxedFir_spec`: decomposes `funUnboxedFir F L f = true` into
  `arrLayoutOk`, unboxed parameter/local/return shapes with exact `varWidth` /
  `retWidth` agreement, and `unboxedNoCoercions = true`.
- `funcHasBoxedOrTaggedFallback_false_spec`: any function `g` with
  `funcHasBoxedOrTaggedFallback boxedProcs P g = false` exists in `P`, has zero
  `.fail .natOverflow` blocks, is not in `boxedProcs`, and calls zero
  `boxedProcs`.
- **`checkUnboxed_sound`**: whenever `checkUnboxed` accepts function `f` over
  `reach` in `P`, then:
  1. `arrLayout? = some L` and `rcOwn? = some rcOwn` with `arrLayoutOk rcOwn.fir L = true`;
  2. for every `g` transitively reachable from `f` (`LirReach P f g`),
     `funcHasBoxedOrTaggedFallback boxedProcs P g = false` (no `.fail .natOverflow`,
     no boxed ctor/array/reuse ops);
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

/-- On the array-RC route, `boxedOrTaggedProcs layout true` includes all 5 constructor
reuse runtime procedures (`arrIsUniqueProc`, `arrResetWrapper`, `arrResetUWrapper`,
`arrReuseWrapper`, `arrReuseUWrapper`) located at `arrReuseBase layout`. -/
theorem boxedOrTaggedProcs_arr_contains_arrReuse (layout : Cfg.Rc.Native.Layout) :
    Cfg.Rc.ArrayNative.arrIsUniqueProc layout ∈ boxedOrTaggedProcs layout true ∧
    (∀ i < layout.ctors.length,
      Cfg.Rc.ArrayNative.arrResetWrapper layout i ∈ boxedOrTaggedProcs layout true ∧
      Cfg.Rc.ArrayNative.arrResetUWrapper layout i ∈ boxedOrTaggedProcs layout true ∧
      Cfg.Rc.ArrayNative.arrReuseWrapper layout i ∈ boxedOrTaggedProcs layout true ∧
      Cfg.Rc.ArrayNative.arrReuseUWrapper layout i ∈ boxedOrTaggedProcs layout true) := by
  unfold boxedOrTaggedProcs
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_cons,
    List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false]
  refine ⟨Or.inr (Or.inl trivial), fun i hi =>
    ⟨Or.inr (Or.inr ⟨i, hi, Or.inl rfl⟩),
     Or.inr (Or.inr ⟨i, hi, Or.inr (Or.inl rfl)⟩),
     Or.inr (Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inl rfl))⟩),
     Or.inr (Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inr rfl))⟩)⟩⟩

/-! ## Fail-closed rejection when `arrLayout?` or `rcOwn?` is absent -/

theorem checkUnboxed_rejects_none_arrLayout {cfgSize : Nat}
    {rcOwn? : Option InPlaceOwnCtx} {boxedProcs : List Lir.FunId}
    {P : Lir.Program} {f : Lir.FunId} {reach : List Lir.FunId} :
    (checkUnboxed cfgSize none rcOwn? boxedProcs P f reach).isOk = false := by
  rfl

theorem checkUnboxed_rejects_none_rcOwn {cfgSize : Nat}
    {L : ArrLayout} {boxedProcs : List Lir.FunId}
    {P : Lir.Program} {f : Lir.FunId} {reach : List Lir.FunId} :
    (checkUnboxed cfgSize (some L) none boxedProcs P f reach).isOk = false := by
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

theorem funcHasBoxedOrTaggedFallback_false_spec {boxedProcs : List Lir.FunId}
    {P : Lir.Program} {g : Lir.FunId}
    (h : funcHasBoxedOrTaggedFallback boxedProcs P g = false) :
    ∃ fn, P.funcs[g]? = some fn ∧
      g ∉ boxedProcs ∧
      (∀ blk ∈ fn.blocks.toList, blk.term ≠ .fail .natOverflow) ∧
      (∀ c ∈ lirCallees fn, c ∉ boxedProcs) := by
  unfold funcHasBoxedOrTaggedFallback at h
  cases hfn : P.funcs[g]? with
  | none => simp [hfn] at h
  | some fn =>
    simp only [hfn, Bool.or_eq_false_iff, lirHasNatOverflow] at h
    obtain ⟨⟨hg, hovf⟩, hcal⟩ := h
    refine ⟨fn, rfl, ?_, ?_, ?_⟩
    · intro hmem
      have hc : boxedProcs.contains g = true := List.contains_iff_mem.mpr hmem
      rw [hc] at hg
      cases hg
    · intro blk hblk heq
      have hany : fn.blocks.toList.any (fun b => b.term == .fail .natOverflow) = true := by
        rw [List.any_eq_true]
        exact ⟨blk, hblk, by simpa using heq⟩
      rw [hany] at hovf
      cases hovf
    · intro c hc hmem
      have hany : (lirCallees fn).any boxedProcs.contains = true := by
        rw [List.any_eq_true]
        exact ⟨c, hc, List.contains_iff_mem.mpr hmem⟩
      rw [hany] at hcal
      cases hcal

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
2. Every `g` transitively reachable from `f` (`LirReach P f g`) has
   `funcHasBoxedOrTaggedFallback boxedProcs P g = false` (zero `.fail .natOverflow`,
   zero boxed ctor allocators, zero constructor reuse wrappers, zero boxed array ops);
3. Every reachable user function `g` (`LirReach P f g`, `g < cfgSize`) satisfies
   `funUnboxedFir rcOwn.fir L g = true` (every param/local/join/return is
   `shapeUnboxed` with matching `varWidth`/`retWidth`, and zero `tagged ↔ raw`
   boundary coercions). -/
theorem checkUnboxed_sound {cfgSize : Nat} {arrLayout? : Option ArrLayout}
    {rcOwn? : Option InPlaceOwnCtx} {boxedProcs : List Lir.FunId}
    {P : Lir.Program} {f : Lir.FunId} {reach : List Lir.FunId}
    (h : checkUnboxed cfgSize arrLayout? rcOwn? boxedProcs P f reach = .ok ()) :
    ∃ (L : ArrLayout) (rcOwn : InPlaceOwnCtx),
      arrLayout? = some L ∧
      rcOwn? = some rcOwn ∧
      arrLayoutOk rcOwn.fir L = true ∧
      (∀ g, LirReach P f g → funcHasBoxedOrTaggedFallback boxedProcs P g = false) ∧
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
          cases hfb : reach.find? (funcHasBoxedOrTaggedFallback boxedProcs P) with
          | some bad => simp [hfb, throw, throwThe, MonadExceptOf.throw] at h
          | none =>
            simp only [hfb] at h
            cases huf : reach.find? (fun g => g < cfgSize && !funUnboxedFir rcOwn.fir L g) with
            | some bad => simp [huf, throw, throwThe, MonadExceptOf.throw] at h
            | none =>
              refine ⟨L, rcOwn, rfl, rfl, hlok, ?_, ?_⟩
              · intro g hrg
                have hmem := lirReach_mem_of_closed hcl hrg
                have hne := List.find?_eq_none.mp hfb g hmem
                cases hval : funcHasBoxedOrTaggedFallback boxedProcs P g with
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

/-- **`rawAgrees` is exact agreement**: every parameter, local and join parameter of `g` is raw at
width 64 in `L` iff the raw layout `R` makes it raw, and tagged otherwise; likewise its result. -/
theorem rawAgrees_sound {F : Fir.Program} {L : ArrLayout} {R : Cfg.Rc.RawLayout} {g : FunId}
    {fd : Fir.Fun} (h : rawAgrees F L R g = true) (hfd : F.fun? g = some fd) :
    (∀ x ∈ fd.params.map (·.1) ++ codeLocalVars fd.body,
      L.varWidth g x = if R.isRaw g x then some .w64 else none) ∧
    L.retWidth g = if R.retRaw g then some .w64 else none := by
  simp only [rawAgrees, hfd, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h

/-- **Soundness of `checkUnboxedRoute`**: `checkUnboxed` accepts, and on the scalar route the
checked layout agrees with the raw layout `R` (`rawAgrees`) on every reachable user function. -/
theorem checkUnboxedRoute_sound {cfgSize : Nat} {arrLayout? : Option ArrLayout}
    {raw? : Option Cfg.Rc.RawLayout} {rcOwn? : Option InPlaceOwnCtx}
    {boxedProcs : List Lir.FunId} {P : Lir.Program} {f : Lir.FunId} {reach : List Lir.FunId}
    (h : checkUnboxedRoute cfgSize arrLayout? raw? rcOwn? boxedProcs P f reach = .ok ()) :
    checkUnboxed cfgSize arrLayout? rcOwn? boxedProcs P f reach = .ok () ∧
      ∀ R L rcOwn, raw? = some R → arrLayout? = some L → rcOwn? = some rcOwn →
        ∀ g, LirReach P f g → g < cfgSize → rawAgrees rcOwn.fir L R g = true := by
  unfold checkUnboxedRoute at h
  cases hcu : checkUnboxed cfgSize arrLayout? rcOwn? boxedProcs P f reach with
  | error e => simp [hcu, bind, Except.bind] at h
  | ok u =>
    cases u
    refine ⟨rfl, ?_⟩
    intro R L rcOwn hR hL hO g hrg hlt
    subst hR hL hO
    simp only [hcu, bind, Except.bind] at h
    have hcl : checkLirReachClosed P f reach = true := by
      unfold checkUnboxed at hcu
      by_cases hc : checkLirReachClosed P f reach
      · exact hc
      · simp [hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hcu
    have hmem := lirReach_mem_of_closed hcl hrg
    cases hf : reach.find? (fun g => g < cfgSize && !rawAgrees rcOwn.fir L R g) with
    | some bad => simp [hf, throw, throwThe, MonadExceptOf.throw] at h
    | none =>
      have hne := List.find?_eq_none.mp hf g hmem
      cases hval : rawAgrees rcOwn.fir L R g with
      | true => rfl
      | false => exact False.elim (hne (by simp [hlt, hval]))

end IxCC.Recheck.UnboxedCheck
