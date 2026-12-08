import IxCC.Recheck.UnboxedCheck

/-!
# Soundness Proofs for `@[unboxed]` (`IxCC.Recheck.Proof.UnboxedCheck`)

Proves:
- `shapeUnboxed_rejects_boxed`: explicit rejection lemmas for `.nat`, `.data _`,
  `.fn _ _`, `.inter _ _`, `.any`, and boxed `.arr`.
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
  2. for every `g` transitively reachable from `f` (`Reach P f g`),
     `funcHasBoxedOrTaggedFallback boxedProcs P g = false` (no `.fail .natOverflow`,
     no boxed ctor/array ops);
  3. for every reachable user function `g` (`Reach P f g`, `g < cfgSize`),
     `funUnboxedFir rcOwn.fir L g = true`.
-/

set_option autoImplicit false

namespace IxCC.Recheck.UnboxedCheck

open IxCC.Fir (Var JoinId FunId Arg Rhs Code Alt)
open IxCC.Cfg.Rc.Raw (ArrLayout arrLayoutOk)
open IxCC.Recheck.DefAsserts (Reach RcOwnCtx callees checkReachClosed reach_mem_of_closed)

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

/-! ## Fail-closed rejection when `arrLayout?` or `rcOwn?` is absent -/

theorem checkUnboxed_rejects_none_arrLayout {cfgSize : Nat}
    {rcOwn? : Option RcOwnCtx} {boxedProcs : List Lir.FunId}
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
      (∀ c ∈ callees fn, c ∉ boxedProcs) := by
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
      have hany : fn.blocks.any (fun b => b.term == .fail .natOverflow) = true := by
        rw [Array.any_eq_true]
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hblk
        refine ⟨i, by simpa using hi, ?_⟩
        simpa [Array.getElem_toList] using heq
      rw [hany] at hovf
      cases hovf
    · intro c hc hmem
      have hany : (callees fn).any boxedProcs.contains = true := by
        rw [List.any_eq_true]
        exact ⟨c, hc, List.contains_iff_mem.mpr hmem⟩
      rw [hany] at hcal
      cases hcal

/-! ## Top-level `@[unboxed]` soundness theorem -/

/-- **`@[unboxed]` Soundness (`checkUnboxed_sound`)**: whenever `checkUnboxed`
accepts function `f` over `reach` in `P`, then:
1. Both `arrLayout? = some L` and `rcOwn? = some rcOwn` are present with
   `arrLayoutOk rcOwn.fir L = true`;
2. Every `g` transitively reachable from `f` (`Reach P f g`) has
   `funcHasBoxedOrTaggedFallback boxedProcs P g = false` (zero `.fail .natOverflow`,
   zero boxed ctor allocators, zero boxed array ops);
3. Every reachable user function `g` (`Reach P f g`, `g < cfgSize`) satisfies
   `funUnboxedFir rcOwn.fir L g = true` (every param/local/join/return is
   `shapeUnboxed` with matching `varWidth`/`retWidth`, and zero `tagged ↔ raw`
   boundary coercions). -/
theorem checkUnboxed_sound {cfgSize : Nat} {arrLayout? : Option ArrLayout}
    {rcOwn? : Option RcOwnCtx} {boxedProcs : List Lir.FunId}
    {P : Lir.Program} {f : Lir.FunId} {reach : List Lir.FunId}
    (h : checkUnboxed cfgSize arrLayout? rcOwn? boxedProcs P f reach = .ok ()) :
    ∃ (L : ArrLayout) (rcOwn : RcOwnCtx),
      arrLayout? = some L ∧
      rcOwn? = some rcOwn ∧
      arrLayoutOk rcOwn.fir L = true ∧
      (∀ g, Reach P f g → funcHasBoxedOrTaggedFallback boxedProcs P g = false) ∧
      (∀ g, Reach P f g → g < cfgSize → funUnboxedFir rcOwn.fir L g = true) := by
  cases arrLayout? with
  | none => simp [checkUnboxed, throw, throwThe, MonadExceptOf.throw] at h
  | some L =>
    cases rcOwn? with
    | none => simp [checkUnboxed, throw, throwThe, MonadExceptOf.throw] at h
    | some rcOwn =>
      unfold checkUnboxed at h
      simp only [bind, Except.bind] at h
      by_cases hcl : checkReachClosed P f reach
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
                have hmem := reach_mem_of_closed hcl hrg
                have hne := List.find?_eq_none.mp hfb g hmem
                cases hval : funcHasBoxedOrTaggedFallback boxedProcs P g with
                | false => rfl
                | true => exact False.elim (hne hval)
              · intro g hrg hlt
                have hmem := reach_mem_of_closed hcl hrg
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
