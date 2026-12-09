import IxCC.Cfg.Rc.Proof.Array.ReuseWrappers
import IxCC.Cfg.Rc.Proof.Array.BasicSteps

/-! # Certified RC Array Physical Step Lemmas for Constructor `reset` and `reuse`

Proves the physical simulation steps `arr_physical_reuse` and `arr_physical_reset` over
`ArrActivation`, `ArrHeapState`, `ArrShapeState`, and `CursorRaw` on the certified RC array
route (`ArrayNative.consume` with `allowReuse := true`):
* `arr_physical_reuse`: lowers `.reuse x s ctor args uniq k` through `arrReuseUWrapper` /
  `arrReuseWrapper` (in-place rewrite on a unique live shell or fallback allocation on `.erased`),
  automatically boxing any raw scalar fields via `CursorRaw.step_call` while keeping `x` and
  `slotBase + s` tagged, and preserving `ArrShapeState`, `ArrKindsPreserved`, and `UOk`.
* `arr_physical_reset`: lowers `.reset s x ctor fields uniq k` through `arrResetUWrapper` /
  `arrResetWrapper` (unique in-place shell + dead-field `Gen.decArr` loop, shared live-field
  `Procs.inc` loop + `Gen.decArr`, or immediate fast path), preserving `ArrShapeState`,
  `ArrKindsPreserved`, `UOk` (via `ProjNotUniq`), and `LiveBack`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## Section 1: ABI, Context-Inversion, `promoteResetFields`, and Shape Helpers -/

/-- Every constructor-reuse runtime wrapper (`g ≥ arrReuseBase (layoutOf P)`) uses all-tagged
arguments (`paramWidths = []`) and returns a tagged word (`retWidth = none`). -/
theorem arrRawTablesOf_reuse_abi (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    {g : Nat} (hgeReuse : ArrayNative.arrReuseBase (layoutOf P) ≤ g) :
    (arrRawTablesOf F P pairs).paramWidths g 0 = [] ∧
    (arrRawTablesOf F P pairs).retWidth g = none := by
  have hgeSrc : P.base.size ≤ g := by
    simp only [ArrayNative.arrReuseBase, ArrayNative.arrBase, Layout.init, Layout.incProc, layoutOf] at hgeReuse
    omega
  rw [arrRawTablesOf_paramWidths_ge F P pairs hgeSrc, arrRawTablesOf_retWidth_ge F P pairs hgeSrc]
  have hge := hgeReuse
  simp only [ArrayNative.arrReuseBase, ArrayNative.arrBase, Layout.init, Layout.incProc] at hge
  have h1 : (ArrayNative.arrBase (layoutOf P) + 67 ≤ g &&
      g < ArrayNative.arrBase (layoutOf P) + 67 + 40) = false := by
    rw [Bool.and_eq_false_iff]; right
    simp only [ArrayNative.arrBase, Layout.init, Layout.incProc]
    exact decide_eq_false (by omega)
  have h2 : (ArrayNative.arrBase (layoutOf P) + 122 ≤ g &&
      g < ArrayNative.arrBase (layoutOf P) + 126) = false := by
    rw [Bool.and_eq_false_iff]; right
    simp only [ArrayNative.arrBase, Layout.init, Layout.incProc]
    exact decide_eq_false (by omega)
  have h3 : (ArrayUniq.setUniqBase (layoutOf P) + 1 ≤ g &&
      g < ArrayUniq.setUniqBase (layoutOf P) + 5) = false := by
    rw [Bool.and_eq_false_iff]; right
    simp only [ArrayUniq.setUniqBase, Layout.init, Layout.incProc]
    exact decide_eq_false (by omega)
  constructor
  · unfold ArrayNative.runtimeParamWidths ArrayUniq.uniqRuntimeParamWidths
    dsimp only
    rw [h1, ite_eq_right (by decide), h2, ite_eq_right (by decide), h3, ite_eq_right (by decide)]
  · unfold ArrayNative.runtimeRetWidth
    dsimp only
    rw [h1, ite_eq_right (by decide)]

private theorem arr_reset_inv {ctors : List Lam.CtorInfo} {K : Lam.Known} {Γ : Ctx}
    {s : Nat} {x : Fir.Var} {ctor : Fir.CtorInfo}
    {fields : List (Option Fir.Var)} {uniq : Bool} {Γ' : Ctx}
    (h : Γ.reset ctors s x ctor fields uniq K = .ok Γ') :
    Fir.CtorInfo.ofKey ctors ctor.key = some ctor ∧
    K.natZero ≠ some ctor.key ∧ K.natSucc ≠ some ctor.key ∧
    (∃ cls, Ctx.validReuseCtor ctor = some cls ∧
      Γ.rset.contains s = false ∧
      Γ.ctorOf.get? x = some ctor.key ∧
      fields.length = ctor.arity ∧
      Γ.isImm x = false ∧
      (uniq = true → Γ.isUniq x = true) ∧
      ∃ Γ₁ Γ₂, Γ.take x = .ok Γ₁ ∧
        Ctx.promoteResetFields Γ x ctor.key 0 fields Γ₁ = .ok Γ₂ ∧
        Γ' = { Γ₂.release with rset := Γ₂.rset.insert s (cls, uniq) }) := by
  unfold Ctx.reset at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hct : (Fir.CtorInfo.ofKey ctors ctor.key == some ctor) with
  | false => simp [hct] at h
  | true =>
    simp only [hct, ↓reduceIte] at h
    have hct' : Fir.CtorInfo.ofKey ctors ctor.key = some ctor := beq_iff_eq.mp hct
    cases hnat : (K.natZero == some ctor.key || K.natSucc == some ctor.key) with
    | true => simp [hnat] at h
    | false =>
      simp only [hnat, Bool.false_eq_true, ↓reduceIte] at h
      have hnz : K.natZero ≠ some ctor.key := fun he => by simp [he] at hnat
      have hns : K.natSucc ≠ some ctor.key := fun he => by simp [he] at hnat
      cases hvc : Ctx.validReuseCtor ctor with
      | none => simp [hvc] at h
      | some cls =>
        simp only [hvc] at h
        cases hrs : Γ.rset.contains s with
        | true => simp [hrs] at h
        | false =>
          simp only [hrs, Bool.false_eq_true, ↓reduceIte] at h
          cases hco : (Γ.ctorOf.get? x == some ctor.key) with
          | false => simp [hco] at h
          | true =>
            simp only [hco, ↓reduceIte] at h
            have hco' : Γ.ctorOf.get? x = some ctor.key := beq_iff_eq.mp hco
            cases hfl : (fields.length == ctor.arity) with
            | false => simp [hfl] at h
            | true =>
              simp only [hfl, ↓reduceIte] at h
              have hfl' : fields.length = ctor.arity := beq_iff_eq.mp hfl
              cases him : Γ.isImm x with
              | true => simp [him] at h
              | false =>
                simp only [him, Bool.false_eq_true, ↓reduceIte] at h
                cases huq : (uniq && !Γ.isUniq x) with
                | true => simp [huq] at h
                | false =>
                  simp only [huq, Bool.false_eq_true, ↓reduceIte] at h
                  have huq' : uniq = true → Γ.isUniq x = true := fun hu => by subst hu; simpa using huq
                  cases ht : Γ.take x with
                  | error _ => simp [ht] at h
                  | ok Γ₁ =>
                    simp only [ht] at h
                    cases hprom : Ctx.promoteResetFields Γ x ctor.key 0 fields Γ₁ with
                    | error _ => simp [hprom] at h
                    | ok Γ₂ =>
                      simp only [hprom, Except.ok.injEq] at h
                      exact ⟨hct', hnz, hns, cls, rfl, rfl, hco', hfl', rfl, huq', Γ₁, Γ₂, rfl, hprom, h.symm⟩

private theorem arr_reuse_inv {ctors : List Lam.CtorInfo} {K : Lam.Known} {Γ : Ctx}
    {x : Fir.Var} {s : Nat} {ctor : Fir.CtorInfo}
    {args : List Fir.Arg} {uniq : Bool} {Γ' : Ctx}
    (h : Γ.reuse ctors x s ctor args uniq K = .ok Γ') :
    Γ.known x = false ∧
    Fir.CtorInfo.ofKey ctors ctor.key = some ctor ∧
    K.natZero ≠ some ctor.key ∧ K.natSucc ≠ some ctor.key ∧
    (∃ cls slotUniq, Ctx.validReuseCtor ctor = some cls ∧
      args.length = ctor.arity ∧
      Γ.rset.get? s = some (cls, slotUniq) ∧
      (uniq = true → slotUniq = true) ∧
      ∃ Γ₂, ({ Γ with rset := Γ.rset.erase s } : Ctx).takeArgs args = .ok Γ₂ ∧
        Γ' = (Γ₂.addUniqOwn x).markDun x (slotUniq && Γ.allDun args)) := by
  unfold Ctx.reuse at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hkn : Γ.known x with
  | true => simp [hkn] at h
  | false =>
    simp only [hkn, Bool.false_eq_true, ↓reduceIte] at h
    cases hct : (Fir.CtorInfo.ofKey ctors ctor.key == some ctor) with
    | false => simp [hct] at h
    | true =>
      simp only [hct, ↓reduceIte] at h
      have hct' : Fir.CtorInfo.ofKey ctors ctor.key = some ctor := beq_iff_eq.mp hct
      cases hnat : (K.natZero == some ctor.key || K.natSucc == some ctor.key) with
      | true => simp [hnat] at h
      | false =>
        simp only [hnat, Bool.false_eq_true, ↓reduceIte] at h
        have hnz : K.natZero ≠ some ctor.key := fun he => by simp [he] at hnat
        have hns : K.natSucc ≠ some ctor.key := fun he => by simp [he] at hnat
        cases hvc : Ctx.validReuseCtor ctor with
        | none => simp [hvc] at h
        | some cls =>
          simp only [hvc] at h
          cases hal : (args.length == ctor.arity) with
          | false => simp [hal] at h
          | true =>
            simp only [hal, ↓reduceIte] at h
            have hal' : args.length = ctor.arity := beq_iff_eq.mp hal
            cases hrs : Γ.rset.get? s with
            | none => simp [hrs] at h
            | some pair =>
              obtain ⟨slotCls, slotUniq⟩ := pair
              simp only [hrs] at h
              cases hcm : (slotCls == cls) with
              | false => simp [hcm] at h
              | true =>
                simp only [hcm, ↓reduceIte] at h
                have hce : slotCls = cls := beq_iff_eq.mp hcm
                subst hce
                cases huq : (uniq && !slotUniq) with
                | true => simp [huq] at h
                | false =>
                  simp only [huq, Bool.false_eq_true, ↓reduceIte] at h
                  have huq' : uniq = true → slotUniq = true := fun hu => by subst hu; simpa using huq
                  cases ht : ({ Γ with rset := Γ.rset.erase s } : Ctx).takeArgs args with
                  | error _ => simp [ht] at h
                  | ok Γ₂ =>
                    simp only [ht, Except.ok.injEq] at h
                    exact ⟨rfl, hct', hnz, hns, slotCls, slotUniq, rfl, hal', rfl, huq', Γ₂, rfl, h.symm⟩

private theorem arr_promoteResetFields_props {Γ0 : Ctx} {x : Fir.Var} {key : Key.CtorKey}
    {U : Src.NatSet} (hpnu0 : ProjNotUniq Γ0) :
    ∀ {idx : Nat} {fields : List (Option Fir.Var)} {Γc Γ₂ : Ctx},
      (∀ z, Γc.isImm z = Γ0.isImm z) →
      (∀ z, Γc.isUniq z = true → Γ0.isUniq z = true) →
      ArrayUniq.UOk Γc U →
      Ctx.promoteResetFields Γ0 x key idx fields Γc = .ok Γ₂ →
      Γ₂.projOf = Γc.projOf ∧
      Γ₂.rset = Γc.rset ∧
      (∀ z, Γ₂.isImm z = Γc.isImm z) ∧
      Γ₂.epoch = Γc.epoch ∧
      (∀ z, Γ₂.isUniq z = true → Γc.isUniq z = true) ∧
      (∀ z, Γ₂.avail z = true → Γ0.avail z = true ∨ Γc.avail z = true) ∧
      (∀ y e, Γ₂.brw.get? y = some e → Γc.brw.get? y = some e) ∧
      ArrayUniq.UOk Γ₂ U := by
  intro idx fields
  induction fields generalizing idx with
  | nil =>
    intro Γc Γ₂ _ _ hu hprom
    simp only [Ctx.promoteResetFields, Except.ok.injEq] at hprom; subst hprom
    exact ⟨rfl, rfl, fun _ => rfl, rfl, fun _ hz => hz, fun _ hz => Or.inr hz, fun _ _ hy => hy, hu⟩
  | cons f rest ih =>
    intro Γc Γ₂ himm huniq hu hprom
    cases f with
    | none => exact ih himm huniq hu hprom
    | some v =>
      simp only [Ctx.promoteResetFields, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at hprom
      split at hprom
      · cases hprom
      · cases hp : (Γ0.projOf.get? v == some (x, key, idx)) with
        | false => simp [hp] at hprom
        | true =>
          simp only [hp, ↓reduceIte] at hprom
          have hpv : Γ0.projOf.get? v = some (x, key, idx) := beq_iff_eq.mp hp
          cases hav : Γ0.avail v with
          | false => simp [hav] at hprom
          | true =>
            simp only [hav, ↓reduceIte] at hprom
            by_cases himV : Γc.isImm v = true
            · simp only [himV, ↓reduceIte] at hprom
              exact ih himm huniq hu hprom
            · have himVf : Γc.isImm v = false := Bool.eq_false_iff.mpr himV
              simp only [himVf, Bool.false_eq_true, ↓reduceIte] at hprom
              let Γm : Ctx := ({ Γc with brw := Γc.brw.erase v, uniq := Γc.uniq.erase v, dun := Γc.dun.erase v }.addOwn v 1)
              have himmM : ∀ z, Γm.isImm z = Γ0.isImm z := fun z => himm z
              have huniqMc : ∀ z, Γm.isUniq z = true → Γc.isUniq z = true := fun z hz => by
                simp only [Γm, Ctx.addOwn, Ctx.isUniq, Src.NatMap.contains, Src.NatMap.get?_erase] at hz
                split at hz
                · simp at hz
                · exact hz
              have himV0 : Γ0.isImm v = false := by rw [← himm v]; exact himVf
              have hnuV0 : Γ0.isUniq v = false := hpnu0 v (by simp [hpv]) himV0
              have hnuVc : Γc.isUniq v = false := by
                cases hv : Γc.isUniq v with
                | false => rfl
                | true => rw [huniq v hv] at hnuV0; cases hnuV0
              have huM : ArrayUniq.UOk Γm U := by
                intro z hz
                rcases hu z hz with hiz | huz
                · exact Or.inl hiz
                · have hne : z ≠ v := fun he => by subst he; rw [hnuVc] at huz; cases huz
                  exact Or.inr (by
                    simp only [Γm, Ctx.addOwn, Ctx.isUniq, Src.NatMap.contains,
                      Src.NatMap.get?_erase, hne, ↓reduceIte]
                    exact huz)
              obtain ⟨hproj2, hrset2, himm2, hep2, huniq2, hav2, hbrw2, hu2⟩ :=
                ih himmM (fun z hz => huniq z (huniqMc z hz)) huM hprom
              refine ⟨hproj2, hrset2, himm2, hep2, fun z hz => huniqMc z (huniq2 z hz), fun z hz => ?_,
                fun y e hy => ?_, hu2⟩
              · rcases hav2 z hz with h0 | hm
                · exact Or.inl h0
                · by_cases hzv : z = v
                  · subst hzv; exact Or.inl hav
                  · right
                    simp only [Γm, Ctx.avail_eq, Ctx.addOwn, Ctx.isImm, Ctx.tokens, Ctx.borrowed,
                      Ctx.isPbrw, Src.NatMap.getD, Src.NatMap.get?_insert, Src.NatMap.get?_erase,
                      hzv, ↓reduceIte] at hm ⊢
                    exact hm
              · have hm := hbrw2 y e hy
                simp only [Γm, Ctx.addOwn, Src.NatMap.get?_erase] at hm
                split at hm
                · cases hm
                · exact hm

private theorem arr_ctx_release_avail_sub {Γ : Ctx}
    (hepoch : ∀ y e, Γ.brw.get? y = some e → e ≤ Γ.epoch)
    {z : Fir.Var} (hz : Γ.release.avail z = true) : Γ.avail z = true := by
  simp only [Ctx.avail_eq, Ctx.release, Ctx.isImm, Ctx.tokens, Ctx.borrowed, Ctx.isPbrw,
    Bool.or_eq_true] at hz ⊢
  rcases hz with ((h1 | h2) | h3) | h4
  · exact .inl (.inl (.inl h1))
  · exact .inl (.inl (.inr h2))
  · exfalso; have hge := hepoch z (Γ.epoch + 1) (by simpa using h3); omega
  · exact .inr h4

private theorem arr_ctx_addUniqOwn_avail_ne {Γ : Ctx} {x z : Fir.Var} (hne : z ≠ x)
    (hz : (Γ.addUniqOwn x).avail z = true) : Γ.avail z = true := by
  simp only [Ctx.avail_eq, Ctx.addUniqOwn, Ctx.addOwn, Ctx.isImm, Ctx.tokens, Ctx.borrowed,
    Ctx.isPbrw, Src.NatMap.getD, Src.NatMap.get?_insert, hne, ↓reduceIte] at hz ⊢
  exact hz

private theorem arr_takeArgs_avail {Γ Γ' : Ctx} {args : List Fir.Arg}
    (ht : Γ.takeArgs args = .ok Γ') : ∀ y, Fir.Arg.var y ∈ args → Γ.avail y = true := by
  induction args generalizing Γ with
  | nil => intro _ hm; cases hm
  | cons a as ih =>
    intro y hm
    simp only [Ctx.takeArgs, bind, Except.bind] at ht
    cases h1 : Γ.takeArg a with
    | error _ => simp [h1] at ht
    | ok Γ₁ =>
      simp only [h1] at ht
      rcases List.mem_cons.mp hm with rfl | hm'
      · simp only [Ctx.takeArg] at h1
        rcases Own.Plain.Ctx.take_ok h1 with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
        · simp [Ctx.avail_eq, hi]
        · simp [Ctx.avail_eq, Ctx.tokens, Src.NatMap.getD, hn]
      · exact (Own.Plain.Ctx.takeArg_weaker h1).avail (ih ht y hm')

private theorem arr_envRoots_perm {ρ : Own.Env} {xs ys : List Nat}
    (hp : xs.Perm ys) {vs : List RVal} (h : Own.Plain.EnvRoots ρ xs vs) :
    ∃ ws, Own.Plain.EnvRoots ρ ys ws ∧ Own.Plain.SameRefs vs ws := by
  induction hp generalizing vs with
  | nil =>
    have hnil := Own.Plain.EnvRoots.nil_inv h
    subst hnil
    exact ⟨[], rfl, Own.Plain.SameRefs.refl []⟩
  | @cons x l₁ l₂ _ ih =>
    simp only [Own.Plain.EnvRoots, List.map_cons, Own.evalArgs, Own.evalArg] at h
    cases hx : ρ.get? x with
    | none => simp [hx] at h
    | some v =>
      cases hrest : Own.evalArgs ρ (l₁.map Fir.Arg.var) with
      | none => simp [hx, hrest] at h
      | some vrest =>
        simp only [hx, hrest, Option.some.injEq] at h; subst h
        obtain ⟨ws, hws, hsr⟩ := ih hrest
        have hws' : Own.evalArgs ρ (l₂.map Fir.Arg.var) = some ws := hws
        exact ⟨v :: ws, by simp [Own.Plain.EnvRoots, Own.evalArgs, Own.evalArg, hx, hws'], fun l => by
          have := hsr l; simp only [refsIn] at this ⊢; omega⟩
  | swap x y l =>
    simp only [Own.Plain.EnvRoots, List.map_cons, Own.evalArgs, Own.evalArg] at h
    cases hy : ρ.get? y with
    | none => simp [hy] at h
    | some vy =>
      cases hx : ρ.get? x with
      | none => simp [hy, hx] at h
      | some vx =>
        cases hrest : Own.evalArgs ρ (l.map Fir.Arg.var) with
        | none => simp [hy, hx, hrest] at h
        | some vrest =>
          simp only [hy, hx, hrest, Option.some.injEq] at h; subst h
          exact ⟨vx :: vy :: vrest, by simp [Own.Plain.EnvRoots, Own.evalArgs, Own.evalArg, hx, hy, hrest],
            fun loc => by simp only [refsIn]; omega⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨v1, h1, hs1⟩ := ih1 h
    obtain ⟨v2, h2, hs2⟩ := ih2 h1
    exact ⟨v2, h2, fun l => (hs1 l).trans (hs2 l)⟩

private theorem reuse_slotVals_erase_sameRefs {Γ Γ' : Ctx} {rslots : Src.NatMap RVal}
    {slotVals slotVals' : List RVal} {s : Nat} {sv : RVal}
    (hs1 : ∃ keys, Ctx.SlotKeys Γ keys ∧ Own.Plain.EnvRoots rslots keys slotVals)
    (hs2 : ∃ keys', Ctx.SlotKeys Γ' keys' ∧ Own.Plain.EnvRoots (rslots.erase s) keys' slotVals')
    (hsv : rslots.get? s = some sv) (hscont : Γ.rset.contains s = true)
    (hrset : Γ'.rset = Γ.rset.erase s) :
    Own.Plain.SameRefs slotVals (sv :: slotVals') := by
  obtain ⟨skeys, hsk, hsroots⟩ := hs1
  obtain ⟨skeys', hsk', hsroots'⟩ := hs2
  obtain ⟨hsmem, hsk₁⟩ := hsk.erase hscont (Γ' := Γ') hrset
  obtain ⟨slotVals₁, hsroots₁_old, hssame⟩ := Own.Plain.EnvRoots.erase hsv hsroots hsmem
  have hsroots₁ : Own.Plain.EnvRoots (rslots.erase s) (skeys.erase s) slotVals₁ :=
    hsroots₁_old.congr (fun s' hs' => by
      have hne : s' ≠ s := (hsk.nodup.mem_erase_iff.mp hs').1
      simp [Src.NatMap.get?_erase, hne])
  have hperm : (skeys.erase s).Perm skeys' :=
    (List.perm_ext_iff_of_nodup hsk₁.nodup hsk'.nodup).mpr (fun s' => by
      rw [hsk₁.mem s', hsk'.mem s'])
  obtain ⟨slotVals₂, hsroots₂, hsr⟩ := arr_envRoots_perm hperm hsroots₁
  have heq : slotVals₂ = slotVals' := Option.some.inj (hsroots₂.symm.trans hsroots')
  subst heq
  intro l; have h1 := hssame l; have h2 := hsr l; simp only [refsIn] at h1 ⊢; omega

private theorem reuse_bindParams_range_aux : ∀ (n off : Nat) (env : Lir.Env) (ws : List Lir.Word)
    (_hlen : ws.length = n),
    ∃ env', Lir.bindParams env ((List.range n).map (off + ·)) ws = some env' ∧
      (∀ r < off, env'[r]? = env[r]?) ∧
      (∀ j (hj : j < n), env'[off + j]? = some (ws[j]'(by omega)))
  | 0, _, env, [], _ => ⟨env, rfl, fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1, off, env, w :: ws, hlen => by
    have hmap : (List.range (n + 1)).map (off + ·) = off :: (List.range n).map ((off + 1) + ·) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1; apply List.map_congr_left; intro x _; simp only [Function.comp_apply]; omega
    obtain ⟨env', hbp, hlo, hhi⟩ := reuse_bindParams_range_aux n (off + 1) (env.insert off w) ws (by simpa using hlen)
    refine ⟨env', by rw [hmap]; simpa [Lir.bindParams] using hbp, fun r hr => ?_, fun j hj => ?_⟩
    · rw [hlo r (by omega), Lir.env_insert_ne _ _ (by omega)]
    · cases j with
      | zero => simpa using (hlo off (by omega)).trans (by simp)
      | succ j' =>
        have := hhi j' (by omega)
        simpa [show off + (j' + 1) = off + 1 + j' by omega] using this

private theorem reuse_bindParams_range (n : Nat) (ws : List Lir.Word) (hlen : ws.length = n) :
    ∃ env', Lir.bindParams {} (List.range n) ws = some env' ∧
      ∀ j (hj : j < n), env'[j]? = some (ws[j]'(by omega)) := by
  obtain ⟨env', hbp, _, hset⟩ := reuse_bindParams_range_aux n 0 {} ws hlen
  refine ⟨env', ?_, fun j hj => by simpa using hset j hj⟩
  simpa using hbp

private theorem arr_heapHistory_reuseCell {nc : Bool} {H H' : Heap nc} {l : Nat} {b' : Body}
    (hc : H.cell? l = some (.live 1 .dyn b'))
    {b'' : Body} (hrc : reuseCell H l b'' = some (.loc H.size, H'))
    (addresses : AddressMap) (address : Lir.Word) :
    H'.size = H.size + 1 ∧
    HeapHistory H.size addresses H'.size (placeAddr addresses H.size address) := by
  obtain ⟨_, rfl⟩ := reuseCell_of_some hc hrc
  refine ⟨reusedHeap_size H l b'', ⟨by rw [reusedHeap_size]; omega, ?_⟩⟩
  intro loc hlt; simp [placeAddr, Nat.ne_of_lt hlt]

private theorem arr_envBounded_insert {n : Nat} {env : Own.Env}
    (hb : Own.Plain.EnvBounded n env) {x : Nat} {v : RVal} (hv : Own.Plain.Bounded n v) :
    Own.Plain.EnvBounded n (env.insert x v) := by
  intro y u hy
  by_cases h : y = x
  · subst h; rw [Src.NatMap.get?_insert_self] at hy; cases hy; exact hv
  · rw [Src.NatMap.get?_insert_ne _ _ h] at hy; exact hb y u hy

private theorem arr_shape_withCode {F : Fir.Program} {H : Own.Heap} {addresses : AddressMap}
    {mem : X86.Memory} {f : Nat} {Γ : Ctx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {c₁ c₂ : Own.Plain.Code}
    (s : ArrShapeState F H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins c₁)
    (h : Own.Plain.eraseCode c₁ = Own.Plain.eraseCode c₂) :
    ArrShapeState F H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins c₂ :=
  { codeOk := h ▸ s.codeOk
    codeFlows := h ▸ s.codeFlows
    arrCode := h ▸ s.arrCode
    noSwitchRaw := h ▸ s.noSwitchRaw
    envOk := s.envOk
    envRepOk := s.envRepOk
    immEnvRepOk := s.immEnvRepOk
    joinsOk := s.joinsOk
    joinsImmRepOk := s.joinsImmRepOk }

private theorem reuse_args_valRepOk_of_flow {cert : Fir.Shape.ShapeCert} {rep : RepModel Own.RVal}
    {fs fs0 : Fir.Shape.FunShapes} {ρ : Own.Env} {tbl : Array Bool}
    (href : FsRefines fs fs0)
    (htbl : Fir.ShapeInfer.allBoxedTableOk cert tbl = true) :
    ∀ {as : List Fir.Arg} {σs : List Shape.Shape} {vs : List Own.RVal},
      Fir.Shape.ArgsOk fs as σs →
      Fir.ShapeInfer.argsFlowData tbl fs0 as σs = true →
      Own.evalArgs ρ as = some vs →
      (∀ a v, a ∈ as → Own.evalArg ρ a = some v → ValRepOk cert rep (Fir.Shape.argShape fs0 a) v) →
      ValsRepOk cert rep σs vs
  | [], [], [], .nil, _, _, _ => .nil
  | [], [], _ :: _, .nil, _, hev, _ => by simp [Own.evalArgs] at hev
  | a :: as, σ :: σs, vs, .cons ha hrest, hflow, hev, hrep => by
    simp only [Own.evalArgs] at hev
    cases hav : Own.evalArg ρ a with
    | none => simp [hav] at hev
    | some v0 =>
      cases hvas : Own.evalArgs ρ as with
      | none => simp [hav, hvas] at hev
      | some vs' =>
        simp only [hav, hvas, Option.some.injEq] at hev; subst hev
        simp only [Fir.ShapeInfer.argsFlowData, Bool.and_eq_true] at hflow
        have hle : (Fir.Shape.argShape fs a).le σ = true := by
          cases ha with | var h => exact h | nat h => exact h | str => rfl | erased h => exact h
        exact .cons
          (href.flowOkRep_sound_rep htbl (ShapeLeRep.of_le hle) hflow.1 (hrep a v0 List.mem_cons_self hav))
          (reuse_args_valRepOk_of_flow href htbl hrest hflow.2 hvas
            (fun b u hb hu => hrep b u (List.mem_cons_of_mem _ hb) hu))

private theorem reuse_args_allBoxed_of_flow_any {cert : Fir.Shape.ShapeCert} {rep : RepModel Own.RVal}
    {fs : Fir.Shape.FunShapes} {ρ : Own.Env} {tbl : Array Bool}
    (htbl : Fir.ShapeInfer.allBoxedTableOk cert tbl = true) :
    ∀ {as : List Fir.Arg} {vs : List Own.RVal},
      Fir.ShapeInfer.argsFlowData tbl fs as (List.replicate as.length .any) = true →
      Own.evalArgs ρ as = some vs →
      (∀ a v, a ∈ as → Own.evalArg ρ a = some v → ValRepOk cert rep (Fir.Shape.argShape fs a) v) →
      ∀ v ∈ vs, AllBoxed rep v
  | [], [], _, _, _, _, hm => nomatch hm
  | [], _ :: _, _, hev, _, _, _ => by simp [Own.evalArgs] at hev
  | a :: as, vs, hflow, hev, hrep, v, hv => by
    simp only [Own.evalArgs] at hev
    cases hav : Own.evalArg ρ a with
    | none => simp [hav] at hev
    | some v0 =>
      cases hvas : Own.evalArgs ρ as with
      | none => simp [hav, hvas] at hev
      | some vs' =>
        simp only [hav, hvas, Option.some.injEq] at hev; subst hev
        simp only [List.length_cons, List.replicate_succ, Fir.ShapeInfer.argsFlowData,
          Bool.and_eq_true] at hflow
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact valRepOk_allBoxed_of_flow htbl hflow.1 rfl (hrep a v List.mem_cons_self hav)
        · exact reuse_args_allBoxed_of_flow_any htbl hflow.2 hvas
            (fun b u hb hu => hrep b u (List.mem_cons_of_mem _ hb) hu) v hv'

private theorem arr_evalArgs_mem_den {H' : Heap} {ρo : Own.Env} {as : List Fir.Arg}
    {vs : List RVal} {ws : List Fir.Val}
    (hev : Own.evalArgs ρo as = some vs) (hden : Sem.Forall2 (Own.Proof.Den H') vs ws) :
    ∀ a v, a ∈ as → Own.evalArg ρo a = some v → ∃ w, Own.Proof.Den H' v w := by
  induction as generalizing vs ws with
  | nil => intro _ _ hm; cases hm
  | cons a0 rest ih =>
    intro a v hm hv
    simp only [Own.evalArgs] at hev
    cases h0 : Own.evalArg ρo a0 with
    | none => simp [h0] at hev
    | some v0 =>
      cases h1 : Own.evalArgs ρo rest with
      | none => simp [h0, h1] at hev
      | some vs' =>
        simp only [h0, h1, Option.some.injEq] at hev; subst hev
        cases hden with
        | cons hd0 hds =>
          rcases List.mem_cons.mp hm with rfl | hm'
          · rw [h0] at hv; cases hv; exact ⟨_, hd0⟩
          · exact ih h1 hds a v hm' hv

private theorem arr_ctorOk_of_validReuse {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {pairs : List (Nat × Cfg.Fun)} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {ctor : Fir.CtorInfo} {cls : Nat}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    (hof : Fir.CtorInfo.ofKey F.ctors ctor.key = some ctor)
    (hnz : F.known.natZero ≠ some ctor.key) (hns : F.known.natSucc ≠ some ctor.key)
    (hvc : Ctx.validReuseCtor ctor = some cls) :
    Rt.Proof.CtorOk (arrTablesOf P pairs) ctor := by
  have hgen := checkScopedProgramN_generate checked
  have htbl := generate_tables hgen
  have hctors : P.base.ctors = F.ctors := congrArg Own.Tables.ctors htbl
  have hknown : P.base.known = F.known := congrArg Own.Tables.known htbl
  obtain ⟨_, _, _, htag, _, _, _, _, _, _, _, _⟩ := validReuseCtor_full hvc
  refine ⟨by rw [arrTablesOf_ctors, hctors]; exact hof, ?_, htag⟩
  simp [Rt.Lower.isNatKey, arrTablesOf_known, hknown, beq_false_of_ne hnz, beq_false_of_ne hns]

private theorem arr_ctor_ne_arr {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ctor : Fir.CtorInfo}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    (hnoArr : (!decide ((P.base.ctors.any (·.key == .arr)) = true)) = true)
    (hof : Fir.CtorInfo.ofKey F.ctors ctor.key = some ctor) :
    ctor.key ≠ .arr := by
  intro heq
  have hctors : P.base.ctors = F.ctors := generate_ctors (checkScopedProgramN_generate checked)
  rw [← hctors, heq] at hof
  unfold Fir.CtorInfo.ofKey at hof
  cases hf : P.base.ctors.find? (·.key == .arr) with
  | none => simp [hf] at hof
  | some c' =>
    have hany : P.base.ctors.any (·.key == .arr) = true :=
      List.any_eq_true.mpr ⟨c', List.mem_of_find?_eq_some hf,
        List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == .arr) hf⟩
    simp [hany] at hnoArr

private theorem toFirList_to_dens {H : Heap} :
    ∀ {vs : List RVal} {ws : List Fir.Val},
      Own.toFirList H (H.size + 1) vs = some ws → Sem.Forall2 (Own.Proof.Den H) vs ws
  | [], [], _ => .nil
  | [], _ :: _, h => by simp [Own.toFirList] at h
  | v :: vs, [], h => by
    simp only [Own.toFirList] at h
    cases h1 : Own.toFir H (H.size + 1) v with
    | none => simp [h1] at h
    | some _ =>
      cases h2 : Own.toFirList H (H.size + 1) vs with
      | none => simp [h1, h2] at h
      | some _ => simp [h1, h2] at h
  | v :: vs, w :: ws, h => by
    simp only [Own.toFirList] at h
    cases h1 : Own.toFir H (H.size + 1) v with
    | none => simp [h1] at h
    | some w' =>
      cases h2 : Own.toFirList H (H.size + 1) vs with
      | none => simp [h1, h2] at h
      | some ws' =>
        simp only [h1, h2, Option.some.injEq, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .cons h1 (toFirList_to_dens h2)

private theorem listRel_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, ListRel R xs ys →
      ∀ {j : Nat} {x : α}, xs[j]? = some x → ∃ y, ys[j]? = some y ∧ R x y
  | [], [], .nil, _, _, h => by simp at h
  | x :: xs, y :: ys, .cons hxy hrest, 0, x', h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    exact ⟨y, rfl, hxy⟩
  | _ :: xs, _ :: ys, .cons _ hrest, j + 1, x', h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact listRel_getElem? hrest h

private theorem arr_fails_prefix_res {α β : Type} {step : α → Sem.Step α β} {s s' : α} {c : Nat}
    (h : Sem.Star step s c s') (hf : Sem.Fails step s') : Sem.Fails step s :=
  let ⟨c', t, r, ht, hr⟩ := hf
  ⟨c + c', t, r, h.trans ht, hr⟩

/-! ## Section 2: `arr_physical_reuse` -/

section ReuseAndReset
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}

/-- **Reuse a reset slot** (`.reuse x s ctor args uniq k`) on the certified RC array route:
executes `arrReuseUWrapper` (`uniq = true`) or `arrReuseWrapper` (`uniq = false`, in-place on
`.loc l` or fallback fresh allocation on `.erased`) via `CursorRaw.step_call`. -/
theorem arr_physical_reuse
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} {s : Nat} {ctor : Fir.CtorInfo} {args : List Fir.Arg} {uniq : Bool}
    {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.reuse x s ctor args uniq k)
      borrows bodies uniqs ll := by
  intro H addresses external retUniq priv rslots slotVals jUniqs uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.ctor ctor args) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv _ _ _ _
  have scopeFacts := before.scope
  simp only [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] at scopeFacts
  obtain ⟨freshBool, _, bodyScope⟩ := scopeFacts
  have fresh : x ∉ live := by simpa using freshBool
  obtain ⟨Γ', hreuse, typed⟩ := Own.Plain.checkCode_reuse before.typed
  obtain ⟨_, hct, hnz, hns, cls, slotUniq, hvc, halen, hrs, huq, Γ₂, ht, hΓ'eq⟩ :=
    arr_reuse_inv hreuse
  obtain ⟨hpos, _, _, htag, hnsc, hnobj, hfk, _, _, hclsLay, _, _⟩ := validReuseCtor_full hvc
  let Γ₁ : Ctx := { Γ with rset := Γ.rset.erase s }
  have htinv₁ : Own.Plain.TakeInv H Γ₁ sourceEnv ownedEnv roots := by
    obtain ⟨toks0, htok0, hroots0⟩ := before.owned.roots
    exact ⟨before.owned.den, ⟨toks0, htok0.same rfl rfl, hroots0⟩, before.owned.immOk⟩
  obtain ⟨vs, logical, owned₁, ownArgs, sourceArgs, den, _, hrefsOwned, hweaker₂⟩ :=
    Own.Plain.takeArgs_sem htinv₁ ht
  have hvlen : vs.length = ctor.arity := (Own.evalArgs_length ownedEnv ownArgs).trans halen
  have hllen : logical.length = ctor.arity := den.length.symm.trans hvlen
  have hfirRhs : Fir.evalRhs F sourceEnv (.ctor ctor args) = .ok (.ctor ctor logical) := by
    rw [Fir.evalRhs_ctor, sourceArgs]; simp [Sem.Result.ofOption, hllen]
  rw [Fir.eval_bind_ctor, hfirRhs]
  simp only [Sem.Result.bind_ok]
  obtain ⟨sv, v, H', owned', slotVals', hsv, hev, state, hreach, hpriv⟩ :=
    Own.Plain.reuse_step before.owned fresh hreuse hfirRhs
  obtain ⟨fd, scope, params, acc, nextB, first, lo, slotBase, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := before.layout
  simp only [names, Bool.and_eq_true, decide_eq_true_eq] at scopedNames
  simp only [varsBelow, Bool.and_eq_true, decide_eq_true_eq] at vb
  simp only [reuseCtorsOk, Bool.and_eq_true, decide_eq_true_eq] at rc
  let ci := heapCtorIndex F.ctors ctor.key
  let ins := reuseMarker P.base.size x (slotBase + s) ci uniq args
  let tail := Cfg.Proof.spine (skeleton P.base.size first k F.ctors slotBase)
  have head : source.rest = ins :: tail := cursor
  have xReal : x < funcFirst bodies source.fn sourceFunction := by
    obtain ⟨_, blockLookup⟩ := Cfg.Proof.impl_head layout
    have hfb := checked_source_boundsN admission.scopedProgram range sourceLookup lookup
    have heach := (functionBounds_block hfb blockLookup).2.1
    have hmem : ins ∈ acc.reverse ++ Cfg.Proof.spine
        (skeleton P.base.size first (.reuse x s ctor args uniq k) F.ctors slotBase) := by
      simp [ins, ci, reuseMarker, skeleton, Cfg.Proof.spine]
    have hbd := List.all_eq_true.mp heach _ hmem
    have hnr : reserved P.base.size ins = false := by simp [ins, reuseMarker, reserved]
    have hir : isReuseOp P.base.size ins = true := by simp [ins, reuseMarker, isReuseOp]
    have hdr : decodeReset P.base.size ins = none := by simp [ins, reuseMarker, decodeReset]
    have hdu : decodeReuse P.base.size ins = some (x, slotBase + s, ci, uniq, args) := by
      cases uniq <;> simp [ins, reuseMarker, decodeReuse]
    simp only [instrBound, hnr, hir, hdr, hdu, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq] at hbd
    exact hbd.1.1
  have supply := arrChecked_sup_of_lookup admission.scopedProgram admission.consuming range
    sourceLookup before.frame.lookup
  obtain ⟨row, hrow, htagRow, harityRow⟩ := layout_ctor_at_indexN admission.scopedProgram hct hpos
  have hneArrC : ctor.key ≠ .arr := arr_ctor_ne_arr admission.scopedProgram admission.noArrCtor hct
  obtain ⟨actual, rest, hcons0, hrem, pos⟩ := before.frame.cursor.next head
  obtain ⟨cRow, hcRow, _, _, _, _, _, _, hwDst, _, hactEq⟩ := arrConsume_reuse hcons0
  rw [hrow] at hcRow; cases hcRow
  subst hactEq
  let callee := if uniq then ArrayNative.arrReuseUWrapper (layoutOf P) ci
                else ArrayNative.arrReuseWrapper (layoutOf P) ci
  have hcons : ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn ins
      (arrUniqSetsOf F bodies borrows uniqs) =
      .ok (.bind x (.fir (.call callee (.var (slotBase + s) :: args)))) := hcons0
  have hgeReuse : ArrayNative.arrReuseBase (layoutOf P) ≤ callee := by
    cases uniq <;> simp only [callee, ↓reduceIte, Bool.false_eq_true,
      ArrayNative.arrReuseUWrapper, ArrayNative.arrReuseWrapper, Lir.FunId] <;> omega
  have habi := arrRawTablesOf_reuse_abi F P pairs hgeReuse
  have hframeArgs : Own.evalArgs source.env (.var (slotBase + s) :: args) = some (sv :: vs) := by
    simp only [Own.evalArgs, Own.evalArg, slotSub s sv hsv, Cfg.Proof.evalArgs_sub sub ownArgs]
  have hfits : WantsFit ((arrRawTablesOf F P pairs).paramWidths callee 0) (sv :: vs) := by
    rw [habi.1]; exact WantsFit.of_tagged (fun _ h => nomatch h)
  let lp := arrSourceStage P (arrRawSource config F P pairs) main ll
  have hlenSpan := arr_source_stage_len P (arrRawSource config F P pairs)
  have hreuseWrap : lp.funcs[ArrayNative.arrReuseWrapper (layoutOf P) ci]? =
      some (mkReuseWrapper ((layoutOf P).allocProc ci) (CellLayout.ofFields ctor.arity ctor.tag) cls) := by
    have h1 := arrRaw_reuseWrapper hlenSpan main ci hrow ll
    dsimp only at h1
    rw [harityRow, htagRow, hclsLay] at h1
    simpa [lp, arrSourceStage] using h1
  have hreuseUWrap : lp.funcs[ArrayNative.arrReuseUWrapper (layoutOf P) ci]? =
      some (mkReuseUWrapper (CellLayout.ofFields ctor.arity ctor.tag) cls) := by
    have h1 := arrRaw_reuseUWrapper hlenSpan main ci hrow ll
    dsimp only at h1
    rw [harityRow, htagRow, hclsLay] at h1
    simpa [lp, arrSourceStage] using h1
  have hallocProc : lp.funcs[(layoutOf P).allocProc ci]? =
      some (Gen.alloc (CellLayout.ofFields ctor.arity ctor.tag)) := by
    have h1 := arrRaw_alloc_proc hlenSpan main ci hrow ll
    rw [harityRow, htagRow] at h1
    simpa [lp, arrSourceStage] using h1
  have hcalleeFn : lp.funcs[callee]? = some (if uniq
      then mkReuseUWrapper (CellLayout.ofFields ctor.arity ctor.tag) cls
      else mkReuseWrapper ((layoutOf P).allocProc ci) (CellLayout.ofFields ctor.arity ctor.tag) cls) := by
    cases uniq <;> simpa [callee] using (by first | exact hreuseUWrap | exact hreuseWrap)
  have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers) before.running
  rcases CursorRaw.step_call
      (source := { source with rest := .bind x (.fir (.call callee (.var (slotBase + s) :: args))) :: rest })
      before.frame.lookup pos before.frame.words before.frame.raws supply rfl xReal
      hframeArgs hfits memory context callers with
    ⟨lbl, ppos, dst, las, argWords, ρl₁, fnObj, blk, hppos, hpreStar, hfnObj, hblk, hstmt,
      hevalArgs, hslots, hkeep1, hresume⟩ | failure
  · have hrelWords : ListRel (fun v w => valueWord addresses v = some w) (sv :: vs) argWords :=
      SlotsRelW.to_tagged (by rw [habi.1]; intro _ h; cases h) hslots
    have hwsLen : argWords.length = ctor.arity + 1 := by
      have h1 := hrelWords.length_eq; simp at h1; omega
    obtain ⟨wrapEnv, hbindWrap, hwrapGet⟩ := reuse_bindParams_range (ctor.arity + 1) argWords hwsLen
    have henter : Lir.enter lp callee argWords = some { fn := callee, label := 0, pos := 0, env := wrapEnv } := by
      cases uniq <;>
        simp [Lir.enter, hcalleeFn, mkReuseUWrapper, mkReuseWrapper, CellLayout.ofFields, hbindWrap]
    let cont : Lir.Frame := { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] }
    have hcall1 : Lir.step lp (Lir.atState memory context target.fn lbl ppos ρl₁ callers) =
        .next { mem := memory, ctx := context, stack := { fn := callee, label := 0, pos := 0, env := wrapEnv } :: cont :: callers } true :=
      Lir.step_call (mem := memory) (ctx := context) (rest := callers)
        hfnObj hblk hppos hstmt hevalArgs henter
    have hsvRel : valueWord addresses sv = some (argWords[0]'(by omega)) := by
      obtain ⟨w0, hw0, hvw0⟩ := listRel_getElem? hrelWords (j := 0) (x := sv) rfl
      rw [List.getElem?_eq_getElem (by omega : 0 < argWords.length)] at hw0
      cases hw0; exact hvw0
    have hwrap0 : wrapEnv[0]? = some (argWords[0]'(by omega)) := hwrapGet 0 (by omega)
    let wordsFn : Nat → Lir.Word := fun j => argWords[j + 1]!
    have hwrapArgs : ∀ j < ctor.arity, wrapEnv[j + 1]? = some (wordsFn j) := by
      intro j hj
      have hj1 : j + 1 < argWords.length := by omega
      simpa [wordsFn, hj1] using hwrapGet (j + 1) (by omega)
    have hargVals : ∀ j u, vs[j]? = some u → valueWord addresses u = some (wordsFn j) := by
      intro j u hj
      have hjLt : j < ctor.arity := by have := (List.getElem?_eq_some_iff.mp hj).1; omega
      obtain ⟨wj, hwj, hvwj⟩ := listRel_getElem? hrelWords (j := j + 1) (x := u) (by simpa using hj)
      have hj1 : j + 1 < argWords.length := by omega
      rw [List.getElem?_eq_getElem hj1] at hwj; cases hwj
      simpa [wordsFn, hj1] using hvwj
    have hframeOnlyArgs : Own.evalArgs source.env args = some vs := Cfg.Proof.evalArgs_sub sub ownArgs
    have hfieldBounds := before.frame.bounded.args args hframeOnlyArgs
    have hbodyOk : BodyOk H.size { ctor, fields := vs } :=
      ⟨hvlen, hpos, fun loc hm => hfieldBounds (.loc loc) hm⟩
    have hliveArgs := arrConsumed_call_live before.frame.cursor head hcons before.frame.lookup
    have hliveOnlyArgs : ∀ a ∈ args, Rt.Proof.LiveArg (Rt.Proof.Fused (arrTablesOf P pairs) function) a :=
      fun a ha => hliveArgs a (List.mem_cons_of_mem _ ha)
    have hbodyCtorOk : ArrBodyCtorOk (arrTablesOf P pairs) { ctor, fields := vs } :=
      ⟨.inl ⟨arr_ctorOk_of_validReuse admission.scopedProgram hct hnz hns hvc,
        by simp [Fir.CtorInfo.fieldless]; omega⟩,
        before.frame.compatible.args hliveOnlyArgs hframeOnlyArgs⟩
    have hscont : Γ.rset.contains s = true := by simp [Src.NatMap.contains, hrs]
    have hsrSlots := reuse_slotVals_erase_sameRefs before.owned.slotRoots state.slotRoots hsv hscont
      (by
        rw [hΓ'eq]
        simpa [Γ₁, Ctx.markDun, Ctx.addUniqOwn] using hweaker₂.rset)
    have huok' : ArrayUniq.UOk Γ' ((ArrayUniq.eraseArgs uniqVars args).insert x) := by
      rw [hΓ'eq]
      exact (before.uok.takeArgs ht).addUniqOwn x
    have hpnu' : ProjNotUniq Γ' := by
      rw [hΓ'eq]
      have hpnu1 : ProjNotUniq Γ₁ := before.projNotUniq
      exact (hpnu1.of_weaker hweaker₂).of_addUniqOwn
        (by rw [hweaker₂.projOf]; exact (projOf_none_of_fresh before.owned fresh).1)
    have havailSub : ∀ z, z ≠ x → Γ'.avail z = true → Γ.avail z = true := fun z hne hz => by
      rw [hΓ'eq] at hz
      exact hweaker₂.avail (arr_ctx_addUniqOwn_avail_ne hne hz)
    have hnotfl : ctor.fieldless = false := by simp [Fir.CtorInfo.fieldless]; omega
    -- Common post-wrapper continuation shared by both the fallback and in-place reuse paths.
    have finishReuse : ∀ (resAddr : Lir.Word) (Hout : Heap) (memOut : X86.Memory) (bumpOut : Lir.Word)
        (slotsOut : List Slot) (listsOut : Nat → List Lir.Word) (wCost : Nat),
        H' = Hout → v = .loc H.size → Hout.size = H.size + 1 →
        Hout.cell? H.size = some (.live 1 .dyn { ctor, fields := vs }) →
        HeapOk Hout → ArrHeapCtorOk (arrTablesOf P pairs) Hout →
        UnifiedAllocatorReady Hout (placeAddr addresses H.size resAddr) memOut
          (holdRoots external (owned' ++ slotVals')) context base bumpOut limit slotsOut listsOut →
        ArrKindsPreserved H Hout addresses (placeAddr addresses H.size resAddr) memory memOut →
        LiveBack H Hout →
        HeapHistory H.size addresses Hout.size (placeAddr addresses H.size resAddr) →
        Sem.Star (Lir.semStep lp)
          { mem := memory, ctx := context,
            stack := { fn := callee, label := 0, pos := 0, env := wrapEnv } :: cont :: callers }
          wCost
          { mem := memOut, ctx := context,
            stack := { cont with env := cont.env.insert dst resAddr, dsts := [] } :: callers } →
        ArrResultAt P pairs lp H addresses external context base limit regionBytes clock
          { mem := memory, ctx := context, stack := target :: callers } callers
          (Fir.eval F clock (sourceEnv.insert x (.ctor ctor logical)) sourceJoins (Own.Plain.eraseCode k))
          F.ctors retUniq priv ((arrLayoutOf F).retWidth source.fn) (some memory)
          (some ((arrLayoutOf F).cert, ((arrLayoutOf F).cert.fn source.fn).ret))
          (!Own.Plain.mapHasEnsureUnique bodies) := by
      intro resAddr Hout memOut bumpOut slotsOut listsOut wCost hHEq hvEq hszOut hcellOut
        hHokOut hhcokOut hreadyOut hak hlb hhist hwrapStar
      subst hHEq; subst hvEq
      have hfitRes : WantFit ((arrLayoutOf F).varWidth source.fn x) (.loc H.size) := by
        rw [hwDst]; trivial
      have hslotRet : SlotValW (placeAddr addresses H.size resAddr)
          ((arrRawTablesOf F P pairs).retWidth callee) (.loc H.size) resAddr := by
        rw [habi.2]; show valueWord (placeAddr addresses H.size resAddr) (.loc H.size) = some resAddr
        simp [valueWord, placeAddr]
      have hW1 : FusedWords (placeAddr addresses H.size resAddr)
          (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
          (funcFirst bodies source.fn sourceFunction) source.env ρl₁ :=
        (before.frame.words.agree fun hy _ => hkeep1 _ (before.frame.words.dom hy)).placeFresh
          before.frame.bounded resAddr
      have hR1 : RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env ρl₁ :=
        before.frame.raws.agree fun hy _ => hkeep1 _ (before.frame.words.dom hy)
      rcases hresume (addresses' := placeAddr addresses H.size resAddr) (mem' := memOut)
          (callers' := callers) hslotRet hfitRes hW1 hR1 with
        ⟨after, afterRun, hpostStar, hcurAfter, hWafter, hRafter⟩ | hfailPost
      · have hbound' : Own.Plain.EnvBounded H'.size (source.env.insert x (.loc H.size)) :=
          arr_envBounded_insert (before.frame.bounded.mono (by omega)) (by show H.size < H'.size; omega)
        have hframe' : ArrFrameState F P pairs lp (placeAddr addresses H.size resAddr) H'.size
            (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x (.loc H.size) } after
            (arrUniqSetsOf F bodies borrows uniqs) :=
          ⟨before.frame.lookup, ⟨rest, hrem, hcurAfter⟩, hWafter, hRafter, hbound',
            before.frame.compatible.bind x trivial⟩
        have afterLayout : At F P { source with rest := tail, env := source.env.insert x (.loc H.size) }
            (ownedEnv.insert x (.loc H.size)) ownedJoins k (rslots.erase s) := by
          refine ⟨fd, scope, params, ins :: acc, nextB, first, x + 1, slotBase,
            lookup, range, layout, rfl, Cfg.Proof.Sub.insert sub x _, ?_, vb.1,
            (slotSub.erase s).insert_var vb.1 _, scopedNames.2, vb.2, rc.2, ?_⟩
          · intro y u hy
            by_cases eq : y = x
            · subst y; exact Nat.lt_succ_self x
            · rw [Src.NatMap.get?_insert_ne _ _ eq] at hy
              exact Nat.lt_of_lt_of_le (below y u hy) (by omega)
          · apply (joins.agree ?_).mono (show lo ≤ x + 1 by omega)
            intro y hy; exact Src.NatMap.get?_insert_ne _ _ (by omega : y ≠ x)
        have hparts := admission.arrLayoutParts
        obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
        have hcodeOk := hco0.of_nonCase (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
        cases hcodeOk with | bind hrhsOk hkOk =>
        have hvalOkFs : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
            (fs.var x) (.ctor ctor logical) :=
          Fir.Proof.Shape.rhsSound hparts.checked.wf henvFs hrhsOk hfirRhs
        have hvalOk : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
            (((arrLayoutOf F).cert.fn source.fn).var x) (.ctor ctor logical) :=
          Fir.Proof.Shape.leSound Fir.Shape.arrEnc (arrLayoutOf F).cert _ _ _ (href.var_le x) hvalOkFs
        have hdenNew : Own.Proof.Den H' (.loc H.size) (.ctor ctor logical) := by
          have hxAv : Γ'.avail x = true := by
            rw [hΓ'eq]; simp [Ctx.avail_eq, Ctx.markDun, Ctx.addUniqOwn, Ctx.addOwn, Ctx.tokens,
              Src.NatMap.getD, Src.NatMap.get?_insert_self]
          obtain ⟨v', w', hv', hw', hd'⟩ := state.den x hxAv
          rw [Src.NatMap.get?_insert_self] at hv' hw'
          cases hv'; cases hw'; exact hd'
        have hdenFields : Sem.Forall2 (Own.Proof.Den H') vs logical := by
          obtain ⟨r', m', b', ws', hc', hctorEq, hfl'⟩ := Own.Proof.den_loc hdenNew
          rw [hcellOut] at hc'; cases hc'
          cases hctorEq
          exact toFirList_to_dens (Own.Proof.toFirList_ext (Own.Proof.Ext.refl H') (Nat.le_succ H'.size) hfl')
        have hargRep' : ∀ a u, a ∈ args → Own.evalArg ownedEnv a = some u →
            ValRepOk (arrLayoutOf F).cert
              (arrRepModel H' (placeAddr addresses H.size resAddr) memOut)
              (Fir.Shape.argShape ((arrLayoutOf F).cert.fn source.fn) a) u := fun a u ha hu => by
          have h0 := arrShape_arg_valRepOk before.shape hu (fun y hy => by
            subst hy; exact arr_takeArgs_avail ht y ha)
          have hbu : Own.Plain.Bounded H.size u := by
            cases a with
            | var y => exact before.lexical.2.2.2.1 y u hu
            | lit _ | erased => cases hu; trivial
          exact ValRepOk_preserve heap.ready heap.ordered hak hlb.2 h0
            (arr_evalArgs_mem_den ownArgs hdenFields a u ha hu) hbu
        have hnoArrNew : (arrRepModel H' (placeAddr addresses H.size resAddr) memOut).asArr
            (.loc H.size) = none := by
          have hne : ctor ≠ Fir.arrInfo vs.length := fun heq => hneArrC (by rw [heq]; rfl)
          simp [arrRepModel, hcellOut, hne]
        have hctorNew : (arrRepModel H' (placeAddr addresses H.size resAddr) memOut).asCtor
            (.loc H.size) = some (ctor.key, vs) := by
          have hne : ctor ≠ Fir.arrInfo vs.length := fun heq => hneArrC (by rw [heq]; rfl)
          simp [arrRepModel, hcellOut, hne]
        have hflows := before.shape.codeFlows
        simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Fir.ShapeInfer.rhsFlowsData,
          Bool.and_eq_true] at hflows
        have hresRep : ValRepOk (arrLayoutOf F).cert
            (arrRepModel H' (placeAddr addresses H.size resAddr) memOut)
            (((arrLayoutOf F).cert.fn source.fn).var x) (.loc H.size) := by
          have hflRhs := hflows.1
          have hctorShape : ∀ {r τ},
              Fir.Shape.RhsOk F (arrLayoutOf F).cert fs r τ →
              r = .ctor ctor args →
              τ = .any ∨
              (∃ d D fl, τ = .data d ∧ (arrLayoutOf F).cert.data? d = some D ∧
                (ctor.key, fl) ∈ D.ctors ∧
                Fir.Shape.ArgsOk fs args fl) ∨
              (∃ σ₁ σ₂, τ = .fn σ₁ σ₂) := by
            intro r τ hr hEq
            induction hr with
            | ctorData hD hmem hargs => cases hEq; exact .inr (.inl ⟨_, _, _, rfl, hD, hmem, hargs⟩)
            | ctorEnum _ _ => cases hEq; simp at halen; omega
            | ctorFn _ => cases hEq; exact .inr (.inr ⟨_, _, rfl⟩)
            | ctorAny => cases hEq; exact .inl rfl
            | @weaken _ _ τ' _ hle ih =>
              rcases ih hEq with rfl | ⟨d, D, fl, rfl, hD, hmem, hargs⟩ | ⟨σ₁, σ₂, rfl⟩
              · cases τ' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
              · cases τ' with
                | any => exact .inl rfl
                | data d' =>
                  have : d = d' := by simpa [Shape.Shape.le] using hle
                  subst this; exact .inr (.inl ⟨d, D, fl, rfl, hD, hmem, hargs⟩)
                | _ => simp [Shape.Shape.le] at hle
              · cases τ' with
                | any => exact .inl rfl
                | fn a b => exact .inr (.inr ⟨a, b, rfl⟩)
                | _ => simp [Shape.Shape.le] at hle
            | _ => cases hEq
          rcases hctorShape hrhsOk rfl with hAny | ⟨d, D, fl, hData, hD, hmem, hargsOk⟩ | ⟨σ₁, σ₂, hFn⟩
          · have hAny0 : ((arrLayoutOf F).cert.fn source.fn).var x = .any :=
              (href.var_eq_of_not_natLt x (fun _ h => by rw [hAny] at h; cases h)).symm.trans hAny
            rw [hAny0] at hflRhs ⊢
            exact .any (.ctor hnoArrNew hctorNew
              (reuse_args_allBoxed_of_flow_any hparts.allBoxedOk hflRhs ownArgs hargRep'))
          · have hData0 : ((arrLayoutOf F).cert.fn source.fn).var x = .data d :=
              (href.var_eq_of_not_natLt x (fun _ h => by rw [hData] at h; cases h)).symm.trans hData
            rw [hData0] at hflRhs ⊢
            have hcf : Fir.Shape.ctorFields D ctor.key = some fl := by
              unfold Fir.Shape.ctorFields
              cases hf : D.ctors.find? (·.1 == ctor.key) with
              | none =>
                exfalso; have hnone := List.find?_eq_none.mp hf (ctor.key, fl) hmem; simp at hnone
              | some pair =>
                have hm2 := List.mem_of_find?_eq_some hf
                have hk2 : pair.1 = ctor.key := beq_iff_eq.mp (List.find?_some (p := fun (x : Key.CtorKey × List Shape.Shape) => x.1 == ctor.key) hf)
                have heqFl : pair.2 = fl := hparts.checked.wf d D hD ctor.key pair.2 fl (hk2 ▸ hm2) hmem
                simp [heqFl]
            simp only [hD, Option.bind_some, hcf] at hflRhs
            exact .data hD hmem hnoArrNew hctorNew
              (reuse_args_valRepOk_of_flow href hparts.allBoxedOk hargsOk hflRhs ownArgs hargRep')
          · have hFn0 : ((arrLayoutOf F).cert.fn source.fn).var x = .fn σ₁ σ₂ :=
              (href.var_eq_of_not_natLt x (fun _ h => by rw [hFn] at h; cases h)).symm.trans hFn
            rw [hFn0] at hflRhs ⊢
            exact .fn (.ctor hnoArrNew hctorNew
              (reuse_args_allBoxed_of_flow_any hparts.allBoxedOk hflRhs ownArgs hargRep'))
        have hshapeAsBind : ArrShapeState F H addresses memory source.fn Γ sourceEnv ownedEnv
            sourceJoins ownedJoins (.bind x (.ctor ctor args) k) :=
          arr_shape_withCode before.shape rfl
        have hshape' : ArrShapeState F H' (placeAddr addresses H.size resAddr) memOut source.fn Γ'
            (sourceEnv.insert x (.ctor ctor logical)) (ownedEnv.insert x (.loc H.size))
            sourceJoins ownedJoins k :=
          arrShape_bind_update hshapeAsBind heap.ready heap.ordered hak hlb before.lexical.2.2.2.1
            ⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩
            hvalOk hresRep havailSub (fun z u hne ha hz => by
              obtain ⟨v', w', hv', _, hdw⟩ := state.den z ha
              rw [Src.NatMap.get?_insert_ne _ _ hne] at hv'
              have : v' = u := Option.some.inj (hv'.symm.trans hz); subst this
              exact ⟨w', hdw⟩)
        have heap' : ArrHeapState P pairs H' (placeAddr addresses H.size resAddr) memOut external
            (owned' ++ slotVals') context base bumpOut limit regionBytes slotsOut listsOut :=
          ⟨hreadyOut, hHokOut, hhcokOut, heap.extent⟩
        have hfused' := arrConsumed_call_done before.frame.lookup before.frame.cursor head hcons
          (source.env.insert x (.loc H.size))
        have activation : ArrActivation F P pairs lp H' (placeAddr addresses H.size resAddr)
            memOut external (live ++ [x]) Γ' Δ
            (sourceEnv.insert x (.ctor ctor logical)) (ownedEnv.insert x (.loc H.size))
            owned' lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x (.loc H.size) } after
            borrows uniqs retUniq priv (rslots.erase s) slotVals' jUniqs
            (arrUniqSetsOf F bodies borrows uniqs)
            ((ArrayUniq.eraseArgs uniqVars args).insert x)
            (!Own.Plain.mapHasEnsureUnique bodies) :=
          ⟨state, typed, afterLayout, hframe', hshape', bodyScope, afterRun, hfused',
            fun hno => (code_hasToList_bind (before.noToList hno)).2, before.joinsNoToList,
            huok', before.uniqSetsOk, before.joinsUniqOk, before.uniqDecsOk, before.joinsDecsOk, hpnu',
            before.slotsNonArr.of_erase before.owned hlb (fun s' hne hs' => by
              rw [hΓ'eq] at hs'
              simp only [Ctx.markDun, Ctx.addUniqOwn, Ctx.addOwn, hweaker₂.rset, Γ₁, Src.NatMap.contains,
                Src.NatMap.get?_erase, ite_eq_right hne] at hs'
              exact hs')⟩
        have htrace : Sem.Star (Lir.semStep lp)
            { mem := memory, ctx := context, stack := target :: callers } (0 + (1 + wCost) + 0)
            { mem := memOut, ctx := context, stack := after :: callers } := by
          rw [hinit, arr_state_eq (mem := memOut) (context := context) (callers := callers) afterRun]
          have hmid := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans hwrapStar
          exact (hpreStar.trans hmid).trans hpostStar
        exact ArrResultAt.prefix htrace hreach hpriv hhist hlb ⟨memOut, rfl, hak⟩ (by omega)
          (next H' (placeAddr addresses H.size resAddr) external retUniq priv (rslots.erase s)
            slotVals' jUniqs ((ArrayUniq.eraseArgs uniqVars args).insert x) (live ++ [x]) Γ' Δ
            (sourceEnv.insert x (.ctor ctor logical)) (ownedEnv.insert x (.loc H.size)) owned'
            lex ownedJoins sourceFunction function
            { source with rest := tail, env := source.env.insert x (.loc H.size) } after memOut
            context base bumpOut limit regionBytes slotsOut listsOut callers sourceLookup
            activation heap')
      · exact ArrResultAt.of_fails (by
          rw [hinit]
          have hmid := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans hwrapStar
          exact arr_fails_prefix_res (hpreStar.trans hmid) hfailPost)
    -- Split on `before.owned.rsetOk s cls slotUniq hrs` (`sv = .erased` vs `sv = .loc l`).
    obtain ⟨sv0, hsv0, hsvCase⟩ := before.owned.rsetOk s cls slotUniq hrs
    have hEqSv : sv0 = sv := Option.some.inj (hsv0.symm.trans hsv)
    subst hEqSv
    rcases hsvCase with ⟨rfl, hsluF⟩ | ⟨l, b, rfl, hcl, hvcb, hbfErased, _, _, _⟩
    · -- Fallback allocation on `.erased` (`uniq = false`).
      have huqF : uniq = false := by
        cases hu : uniq with
        | false => rfl
        | true => exact absurd (huq hu) (by simp [hsluF])
      subst huqF
      simp only [Bool.false_eq_true, ↓reduceIte] at hcalleeFn
      have hw0Eq : argWords[0]'(by omega) = 1 := Option.some.inj (hsvRel.symm.trans rfl)
      rw [hw0Eq] at hwrap0
      have hsrReady : Own.Plain.SameRefs (roots ++ slotVals) (vs ++ (owned₁ ++ slotVals')) := by
        intro j; have h1 := hrefsOwned j; have h2 := hsrSlots j
        simp only [refsIn_append, refsIn, reduceCtorEq, ↓reduceIte] at h1 h2 ⊢; omega
      have hreadySplit : UnifiedAllocatorReady H addresses memory
          (fun j => holdRoots external (owned₁ ++ slotVals') j + refsIn j vs)
          context base bump limit slots lists := by
        refine heap.ready.congr_external ?_
        funext j; have h1 := hsrReady j; simp only [holdRoots, refsIn_append] at h1 ⊢; omega
      rcases arr_reuse_wrapper_fallback_exec hcalleeFn hallocProc heap.ordered hreadySplit hneArrC
          hvc hvlen hwrap0 hwrapArgs hargVals cont callers rfl with
        ⟨address, bump', mem', slots', lists', hreadyOut, hak, hwrapTrace⟩ | hfail
      · have hevEq : v = (H.alloc .rc { ctor, fields := vs }).1 ∧
            H' = (H.alloc .rc { ctor, fields := vs }).2 := by
          simp only [Own.Plain.evalReuseVal, ownArgs, hnotfl, Bool.not_false, hvlen,
            decide_true, Bool.and_self, ↓reduceIte, Bool.false_eq_true, Sem.Result.ok.injEq] at hev
          exact ⟨(congrArg Prod.fst hev).symm, (congrArg Prod.snd hev).symm⟩
        have hbalOut : Balance (H.alloc .rc { ctor, fields := vs }).2 external
            ((H.alloc .rc { ctor, fields := vs }).1 :: (owned₁ ++ slotVals')) := by
          have hb := hreadyOut.idle.balance
          intro j; have h1 := hb j
          simp only [unifiedCursorTokens, List.map_nil, List.flatten_nil, List.append_nil,
            Option.toList_none, holdRoots, refsIn_append, refsIn, Nat.add_zero] at h1 ⊢
          omega
        have hsrOut : Own.Plain.SameRefs (owned' ++ slotVals')
            ((H.alloc .rc { ctor, fields := vs }).1 :: (owned₁ ++ slotVals')) :=
          sameRefs_of_balance (by rw [← hevEq.2]; exact state.counts) hbalOut
        have hreadyFinal : UnifiedAllocatorReady (H.alloc .rc { ctor, fields := vs }).2
            (placeAddr addresses H.size address) mem' (holdRoots external (owned' ++ slotVals'))
            context base bump' limit slots' lists' := by
          refine hreadyOut.congr_external ?_
          funext j; have h1 := hsrOut j; simp only [holdRoots, refsIn_append, refsIn] at h1 ⊢; omega
        have hcellNew : (H.alloc .rc { ctor, fields := vs }).2.cell? H.size =
            some (.live 1 .dyn { ctor, fields := vs }) := by
          simpa [Own.AllocPol.mode] using Own.Proof.alloc_cell .rc H { ctor, fields := vs }
        have hhist : HeapHistory H.size addresses (H.alloc .rc { ctor, fields := vs }).2.size
            (placeAddr addresses H.size address) :=
          ⟨by rw [Own.Proof.alloc_size]; omega, fun loc hlt => by simp [placeAddr, Nat.ne_of_lt hlt]⟩
        exact finishReuse address (H.alloc .rc { ctor, fields := vs }).2 mem' bump' slots' lists' 1
          hevEq.2 (hevEq.1.trans (Own.Proof.alloc_fst .rc H { ctor, fields := vs }))
          (Own.Proof.alloc_size .rc H { ctor, fields := vs }) hcellNew
          (heapOk_alloc heap.ordered hbodyOk) (heap.compatible.alloc hbodyCtorOk)
          hreadyFinal hak (LiveBack.of_alloc H .rc { ctor, fields := vs }) hhist hwrapTrace
      · exact ArrResultAt.of_fails (by
          rw [hinit]
          exact arr_fails_prefix_res (hpreStar.trans (Sem.Star.single (Lir.semStep_next.mpr hcall1)))
            (reaches_resource_fails hfail))
    · -- In-place reuse on unique live shell `.loc l` (`uniq = true` or `uniq = false`).
      have hclsB : Gen.classOf b.ctor = cls := (validReuseCtor_full hvcb).2.2.2.2.2.2.2.2.2.2.1
      have hneArrB : b.ctor.key ≠ .arr :=
        before.slotsNonArr s l 1 .dyn b hscont hsv hcl
      have hbfZero : ∀ j, refsIn j b.fields = 0 := by
        intro j; rw [hbfErased]
        induction b.ctor.arity with
        | zero => rfl
        | succ m ih => simp [List.replicate, refsIn, ih]
      have hsrReady : Own.Plain.SameRefs (roots ++ slotVals) (.loc l :: (vs ++ (owned₁ ++ slotVals'))) := by
        intro j; have h1 := hrefsOwned j; have h2 := hsrSlots j
        simp only [refsIn_append, refsIn] at h1 h2 ⊢; omega
      have hreadySplit : UnifiedAllocatorReady H addresses memory
          (fun j => external j + refsIn j (.loc l :: (vs ++ (owned₁ ++ slotVals'))))
          context base bump limit slots lists := by
        refine heap.ready.congr_external ?_
        funext j; have h1 := hsrReady j; simp only [holdRoots] at h1 ⊢; omega
      obtain ⟨H₁, slots', hrc, hreadyOut, hak, hwrapTrace⟩ :=
        arr_reuse_wrapper_inplace_exec hcalleeFn hreadySplit hcl hsvRel hneArrB hneArrC hbfZero
          hvc hclsB hvlen hwrap0 hwrapArgs hargVals cont callers rfl
      have hevEq : v = .loc H.size ∧ H' = H₁ := by
        simp only [Own.Plain.evalReuseVal, ownArgs, hnotfl, Bool.not_false, hvlen,
          decide_true, Bool.and_self, ↓reduceIte, hrc, Sem.Result.ofOption,
          Sem.Result.ok.injEq, Prod.mk.injEq] at hev
        exact ⟨hev.1.symm, hev.2.symm⟩
      have hbalOut : Balance H₁ external (.loc H.size :: (owned₁ ++ slotVals')) := by
        have hb := hreadyOut.idle.balance
        intro j; have h1 := hb j
        simp only [unifiedCursorTokens, List.map_nil, List.flatten_nil, List.append_nil,
          Option.toList_none, refsIn, Nat.add_zero] at h1 ⊢
        omega
      have hsrOut : Own.Plain.SameRefs (owned' ++ slotVals') (.loc H.size :: (owned₁ ++ slotVals')) :=
        sameRefs_of_balance (by rw [← hevEq.2]; exact state.counts) hbalOut
      have hreadyFinal : UnifiedAllocatorReady H₁ (placeAddr addresses H.size (argWords[0]'(by omega)))
          (Gen.writeCell memory addresses (argWords[0]'(by omega)) { ctor, fields := vs } cls)
          (holdRoots external (owned' ++ slotVals')) context base bump limit slots' lists :=
        hreadyOut.congr_external (holdRoots_sameRefs hsrOut).symm
      obtain ⟨hsize', hhist⟩ := arr_heapHistory_reuseCell hcl hrc addresses (argWords[0]'(by omega))
      obtain ⟨_, hH1Eq⟩ := reuseCell_of_some hcl hrc
      have hlLt : l < H.size := Own.Proof.cell?_some hcl
      have hcellNew : H₁.cell? H.size = some (.live 1 .dyn { ctor, fields := vs }) := by
        rw [hH1Eq]; exact Own.Rc.reusedHeap_new H l { ctor, fields := vs }
      exact finishReuse (argWords[0]'(by omega)) H₁
        (Gen.writeCell memory addresses (argWords[0]'(by omega)) { ctor, fields := vs } cls)
        bump slots' lists 0 hevEq.2 hevEq.1 hsize' hcellNew
        (by rw [hH1Eq]; exact heapOk_reuseCell heap.ordered hlLt hbodyOk)
        (heap.compatible.reuseCell hbodyCtorOk hrc)
        hreadyFinal hak (LiveBack.of_reuseCell hrc) hhist hwrapTrace
  · exact ArrResultAt.of_fails (by rw [hinit]; exact failure)

/-! ## Section 3: `arr_physical_reset` -/

/-- **Reset a scrutinee into a slot** (`.reset s x ctor fields uniq k`) on the certified RC array
route: executes `arrResetUWrapper` (`uniq = true`) or `arrResetWrapper` (`uniq = false`, unique /
shared / immediate paths) via `CursorRaw.step_call`. -/
theorem arr_physical_reset
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {s : Nat} {x : Fir.Var} {ctor : Fir.CtorInfo} {fields : List (Option Fir.Var)} {uniq : Bool}
    {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.reset s x ctor fields uniq k)
      borrows bodies uniqs ll := by
  intro H addresses external retUniq priv rslots slotVals jUniqs uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  obtain ⟨hallow, Γ', hreset, typed⟩ := Own.Plain.checkCode_reset_full before.typed
  obtain ⟨hct, hnz, hns, cls, hvc, hsfree, hco, hfl, hnimm, huq, Γ₁, Γ₂, ht, hprom, hΓ'eq⟩ :=
    arr_reset_inv hreset
  obtain ⟨hpos, h61, hmaxF, htag, hnsc, hnobj, hfk, _, _, hclsLay, _, _⟩ := validReuseCtor_full hvc
  obtain ⟨sv, H', owned', slotVals', hev, state, hreach, hpriv⟩ :=
    Own.Plain.reset_step before.owned hreset hallow
  obtain ⟨vx, _, owned₁, hvx, _, _, _, hrefsX, hweaker₁⟩ :=
    Own.Plain.take_sem before.owned.takeInv ht
  obtain ⟨fd, scope, params, acc, nextB, first, lo, slotBase, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := before.layout
  simp only [reuseCtorsOk, Bool.and_eq_true, decide_eq_true_eq] at rc
  let ci := heapCtorIndex F.ctors ctor.key
  let mask := Own.Plain.fieldsMask fields
  let ins := resetMarker P.base.size (slotBase + s) x ci mask uniq
  let tail := Cfg.Proof.spine (skeleton P.base.size first k F.ctors slotBase)
  have head : source.rest = ins :: tail := cursor
  have slotReal : slotBase + s < funcFirst bodies source.fn sourceFunction := by
    obtain ⟨_, blockLookup⟩ := Cfg.Proof.impl_head layout
    have hfb := checked_source_boundsN admission.scopedProgram range sourceLookup lookup
    have heach := (functionBounds_block hfb blockLookup).2.1
    have hmem : ins ∈ acc.reverse ++ Cfg.Proof.spine
        (skeleton P.base.size first (.reset s x ctor fields uniq k) F.ctors slotBase) := by
      simp [ins, ci, mask, resetMarker, skeleton, Cfg.Proof.spine]
    have hbd := List.all_eq_true.mp heach _ hmem
    have hnr : reserved P.base.size ins = false := by simp [ins, resetMarker, reserved]
    have hir : isReuseOp P.base.size ins = true := by simp [ins, resetMarker, isReuseOp]
    have hdr : decodeReset P.base.size ins = some (slotBase + s, x, ci, mask, uniq) := by
      cases uniq <;> simp [ins, resetMarker, decodeReset]
    have hdu : decodeReuse P.base.size ins = none := by simp [ins, resetMarker, decodeReuse]
    simp only [instrBound, hnr, hir, hdr, hdu, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq] at hbd
    exact hbd.1
  have supply := arrChecked_sup_of_lookup admission.scopedProgram admission.consuming range
    sourceLookup before.frame.lookup
  obtain ⟨row, hrow, htagRow, harityRow⟩ := layout_ctor_at_indexN admission.scopedProgram hct hpos
  have hneArrC : ctor.key ≠ .arr := arr_ctor_ne_arr admission.scopedProgram admission.noArrCtor hct
  obtain ⟨actual, rest, hcons0, hrem, pos⟩ := before.frame.cursor.next head
  obtain ⟨cRow, hcRow, _, _, _, hwSlot, hwX, hactEq⟩ := arrConsume_reset hcons0
  rw [hrow] at hcRow; cases hcRow
  subst hactEq
  let callee := if uniq then ArrayNative.arrResetUWrapper (layoutOf P) ci
                else ArrayNative.arrResetWrapper (layoutOf P) ci
  have hcons : ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn ins
      (arrUniqSetsOf F bodies borrows uniqs) =
      .ok (.bind (slotBase + s) (.fir (.call callee [.var x, .lit (.nat mask)]))) := hcons0
  have hgeReuse : ArrayNative.arrReuseBase (layoutOf P) ≤ callee := by
    cases uniq <;> simp only [callee, ↓reduceIte, Bool.false_eq_true,
      ArrayNative.arrResetUWrapper, ArrayNative.arrResetWrapper, Lir.FunId] <;> omega
  have habi := arrRawTablesOf_reuse_abi F P pairs hgeReuse
  have hmaskLt : mask < 2 ^ 61 :=
    Nat.lt_of_lt_of_le (fieldsMask_lt fields) (Nat.pow_le_pow_right (by omega) (by omega))
  have hmaskNat := natWord_fieldsMask (fs := fields) (by omega)
  have hframeArgs : Own.evalArgs source.env [.var x, .lit (.nat mask)] = some [vx, .lit (.nat mask)] := by
    simp only [Own.evalArgs, Own.evalArg, sub x vx hvx]
  have hfits : WantsFit ((arrRawTablesOf F P pairs).paramWidths callee 0) [vx, .lit (.nat mask)] := by
    rw [habi.1]; exact WantsFit.of_tagged (fun _ h => nomatch h)
  -- `promoteResetFields` context properties (giving `UOk`, `ProjNotUniq`, and `availSub`).
  obtain ⟨hproj2, hrset2, himm2, hep2, huniq2, hav2, hbrw2, hu2⟩ :=
    arr_promoteResetFields_props before.projNotUniq hweaker₁.isImm hweaker₁.isUniq
      (before.uok.take ht) hprom
  have huok' : ArrayUniq.UOk Γ' (uniqVars.erase x) := by
    rw [hΓ'eq]; exact hu2
  have hpnu' : ProjNotUniq Γ' := by
    rw [hΓ'eq]
    exact before.projNotUniq.of_sub (hproj2.trans hweaker₁.projOf)
      (fun z hz => by
        show Γ₂.isImm z = true
        rw [himm2 z, hweaker₁.isImm z]; exact hz)
      (fun z hz => hweaker₁.isUniq z (huniq2 z hz))
  have havailSub : ∀ z, Γ'.avail z = true → Γ.avail z = true := fun z hz => by
    rw [hΓ'eq] at hz
    have he2 : ∀ y e, Γ₂.brw.get? y = some e → e ≤ Γ₂.epoch := fun y e hy => by
      rw [hep2, hweaker₁.epoch]
      exact before.owned.epochs y e (by rw [← hweaker₁.brw]; exact hbrw2 y e hy)
    have hz2 := arr_ctx_release_avail_sub he2 hz
    rcases hav2 z hz2 with h0 | h1
    · exact h0
    · exact hweaker₁.avail h1
  have mkAfterLayout : ∀ sv',
      At F P { source with rest := tail, env := source.env.insert (slotBase + s) sv' }
        ownedEnv ownedJoins k (rslots.insert s sv') := by
    intro sv'
    refine ⟨fd, scope, params, ins :: acc, nextB, first, lo, slotBase,
      lookup, range, layout, rfl, ?_, below, loSlot, slotSub.insert_slot s sv',
      scopedNames, vb, rc.2, ?_⟩
    · intro y u hy
      have hlt := below y u hy
      rw [Src.NatMap.get?_insert_ne _ _ (by omega : y ≠ slotBase + s)]
      exact sub y u hy
    · apply joins.agree
      intro y hy; exact Src.NatMap.get?_insert_ne _ _ (by omega : y ≠ slotBase + s)
  let lp := arrSourceStage P (arrRawSource config F P pairs) main ll
  have hlenSpan := arr_source_stage_len P (arrRawSource config F P pairs)
  have hisULookup : lp.funcs[ArrayNative.arrIsUniqueProc (layoutOf P)]? = some Gen.isUnique := by
    simpa [lp, arrSourceStage] using arrRaw_isUniqueProc hlenSpan main ll
  have hincLookup : lp.funcs[(layoutOf P).incProc]? = some Rt.Rc.Procs.inc := by
    simpa [lp, arrSourceStage] using arrRaw_inc_proc hlenSpan main ll
  have hdecLookup : lp.funcs[(layoutOf P).decProc]? = some Gen.decArr := by
    simpa [lp, arrSourceStage] using arrRaw_dec_proc hlenSpan main ll
  have hresetWrap : lp.funcs[ArrayNative.arrResetWrapper (layoutOf P) ci]? =
      some (mkResetWrapper (ArrayNative.arrIsUniqueProc (layoutOf P)) (layoutOf P).incProc
        (layoutOf P).decProc (CellLayout.ofFields ctor.arity ctor.tag) cls) := by
    have h1 := arrRaw_resetWrapper hlenSpan main ci hrow ll
    dsimp only at h1
    rw [harityRow, htagRow, hclsLay] at h1
    simpa [lp, arrSourceStage] using h1
  have hresetUWrap : lp.funcs[ArrayNative.arrResetUWrapper (layoutOf P) ci]? =
      some (mkResetUWrapper (layoutOf P).decProc (CellLayout.ofFields ctor.arity ctor.tag) cls) := by
    have h1 := arrRaw_resetUWrapper hlenSpan main ci hrow ll
    dsimp only at h1
    rw [harityRow, htagRow, hclsLay] at h1
    simpa [lp, arrSourceStage] using h1
  have hcalleeFn : lp.funcs[callee]? = some (if uniq
      then mkResetUWrapper (layoutOf P).decProc (CellLayout.ofFields ctor.arity ctor.tag) cls
      else mkResetWrapper (ArrayNative.arrIsUniqueProc (layoutOf P)) (layoutOf P).incProc
        (layoutOf P).decProc (CellLayout.ofFields ctor.arity ctor.tag) cls) := by
    cases uniq <;> simpa [callee] using (by first | exact hresetUWrap | exact hresetWrap)
  have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers) before.running
  rcases CursorRaw.step_call
      (source := { source with rest := .bind (slotBase + s) (.fir (.call callee [.var x, .lit (.nat mask)])) :: rest })
      before.frame.lookup pos before.frame.words before.frame.raws supply rfl slotReal
      hframeArgs hfits memory context callers with
    ⟨lbl, ppos, dst, las, argWords, ρl₁, fnObj, blk, hppos, hpreStar, hfnObj, hblk, hstmt,
      hevalArgs, hslots, hkeep1, hresume⟩ | failure
  · cases hslots with
    | cons hslot0 hslots1 =>
      cases hslots1 with
      | cons hslot1 hslots2 =>
        cases hslots2
        rename_i vxWord maskWord
        have hvxWord : valueWord addresses vx = some vxWord := by simpa [habi.1, SlotValW] using hslot0
        have hmaskWord0 : valueWord addresses (.lit (.nat mask)) = some maskWord := by
          simpa [habi.1, SlotValW] using hslot1
        have hmaskWordEq : maskWord = UInt64.ofNat (2 * mask + 1) := by
          simp only [valueWord, mask, hmaskNat, Option.some.injEq] at hmaskWord0
          exact hmaskWord0.symm
        subst hmaskWordEq
        let wrapEnv : Lir.Env := (({} : Lir.Env).insert 0 vxWord).insert 1 (UInt64.ofNat (2 * mask + 1))
        have henter : Lir.enter lp callee [vxWord, UInt64.ofNat (2 * mask + 1)] =
            some { fn := callee, label := 0, pos := 0, env := wrapEnv } := by
          cases uniq <;>
            simp [Lir.enter, hcalleeFn, mkResetUWrapper, mkResetWrapper, Lir.bindParams, wrapEnv]
        let cont : Lir.Frame := { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] }
        have hcall1 : Lir.step lp (Lir.atState memory context target.fn lbl ppos ρl₁ callers) =
            .next { mem := memory, ctx := context, stack := { fn := callee, label := 0, pos := 0, env := wrapEnv } :: cont :: callers } true :=
          Lir.step_call (mem := memory) (ctx := context) (rest := callers)
            hfnObj hblk hppos hstmt hevalArgs henter
        have hwrap0 : wrapEnv[0]? = some vxWord := by
          rw [Lir.env_insert_ne _ _ (by omega)]; exact Lir.env_insert_self ..
        have hwrap1 : wrapEnv[1]? = some (UInt64.ofNat (2 * mask + 1)) := Lir.env_insert_self ..
        have hsrStart : Own.Plain.SameRefs (roots ++ slotVals) (vx :: (owned₁ ++ slotVals)) := by
          intro j; have h1 := hrefsX j; simp only [refsIn_append, refsIn] at h1 ⊢; omega
        have hreadyStart : UnifiedAllocatorReady H addresses memory
            (holdRoots external (vx :: (owned₁ ++ slotVals))) context base bump limit slots lists :=
          heap.ready.congr_external (holdRoots_sameRefs hsrStart)
        have hnotfl : ctor.fieldless = false := by simp [Fir.CtorInfo.fieldless]; omega
        -- Common post-wrapper continuation shared by all 3 reset paths (imm / unique / shared).
        have finishReset : ∀ (svOut : RVal) (retW : Lir.Word) (Hout : Heap) (addrsOut : AddressMap)
            (memOut : X86.Memory) (slotsOut : List Slot) (listsOut : Nat → List Lir.Word) (wCost : Nat),
            sv = svOut → H' = Hout →
            valueWord addrsOut svOut = some retW →
            Own.Plain.Bounded Hout.size svOut →
            ArrValueCtorOk (arrTablesOf P pairs) svOut →
            FusedWords addrsOut
              (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
              (funcFirst bodies source.fn sourceFunction) source.env ρl₁ →
            HeapOk Hout → ArrHeapCtorOk (arrTablesOf P pairs) Hout →
            UnifiedAllocatorReady Hout addrsOut memOut
              (holdRoots external (owned' ++ slotVals')) context base bump limit slotsOut listsOut →
            ArrKindsPreserved H Hout addresses addrsOut memory memOut →
            LiveBack H Hout →
            HeapHistory H.size addresses Hout.size addrsOut →
            (∀ l' r' m' b', svOut = .loc l' → Hout.cell? l' = some (.live r' m' b') → b'.ctor.key ≠ .arr) →
            Sem.Star (Lir.semStep lp)
              { mem := memory, ctx := context,
                stack := { fn := callee, label := 0, pos := 0, env := wrapEnv } :: cont :: callers }
              wCost
              { mem := memOut, ctx := context,
                stack := { cont with env := cont.env.insert dst retW, dsts := [] } :: callers } →
            ArrResultAt P pairs lp H addresses external context base limit regionBytes clock
              { mem := memory, ctx := context, stack := target :: callers } callers
              (Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode (.reset s x ctor fields uniq k)))
              F.ctors retUniq priv ((arrLayoutOf F).retWidth source.fn) (some memory)
              (some ((arrLayoutOf F).cert, ((arrLayoutOf F).cert.fn source.fn).ret))
              (!Own.Plain.mapHasEnsureUnique bodies) := by
          intro svOut retW Hout addrsOut memOut slotsOut listsOut wCost hsvEq hHEq hvwOut hbvOut
            hcokOut hW1 hHokOut hhcokOut hreadyOut hak hlb hhist hslotOkNew hwrapStar
          subst hsvEq; subst hHEq
          have hfitRes : WantFit ((arrLayoutOf F).varWidth source.fn (slotBase + s)) sv := by
            rw [hwSlot]; trivial
          have hslotRet : SlotValW addrsOut ((arrRawTablesOf F P pairs).retWidth callee) sv retW := by
            rw [habi.2]; exact hvwOut
          have hR1 : RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env ρl₁ :=
            before.frame.raws.agree fun hy _ => hkeep1 _ (before.frame.words.dom hy)
          rcases hresume (addresses' := addrsOut) (mem' := memOut) (callers' := callers)
              hslotRet hfitRes hW1 hR1 with
            ⟨after, afterRun, hpostStar, hcurAfter, hWafter, hRafter⟩ | hfailPost
          · have hbound' : Own.Plain.EnvBounded H'.size (source.env.insert (slotBase + s) sv) :=
              arr_envBounded_insert (before.frame.bounded.mono hlb.1) hbvOut
            have hframe' : ArrFrameState F P pairs lp addrsOut H'.size
                (funcFirst bodies source.fn sourceFunction) function
                { source with rest := tail, env := source.env.insert (slotBase + s) sv } after
                (arrUniqSetsOf F bodies borrows uniqs) :=
              ⟨before.frame.lookup, ⟨rest, hrem, hcurAfter⟩, hWafter, hRafter, hbound',
                before.frame.compatible.bind (slotBase + s) hcokOut⟩
            have hshape' : ArrShapeState F H' addrsOut memOut source.fn Γ' sourceEnv ownedEnv
                sourceJoins ownedJoins k :=
              arr_shape_withCode
                (before.shape.preserve heap.ready heap.ordered hak hlb before.lexical.2.2.2.1
                  havailSub (fun z u ha hz => by
                    obtain ⟨v', w', hv', _, hdw⟩ := state.den z ha
                    have : v' = u := Option.some.inj (hv'.symm.trans hz); subst this
                    exact ⟨w', hdw⟩)) rfl
            have heap' : ArrHeapState P pairs H' addrsOut memOut external (owned' ++ slotVals')
                context base bump limit regionBytes slotsOut listsOut :=
              ⟨hreadyOut, hHokOut, hhcokOut, heap.extent⟩
            have hfused' := arrConsumed_call_done before.frame.lookup before.frame.cursor head hcons
              (source.env.insert (slotBase + s) sv)
            have activation : ArrActivation F P pairs lp H' addrsOut memOut external live Γ' Δ
                sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
                (funcFirst bodies source.fn sourceFunction) function
                { source with rest := tail, env := source.env.insert (slotBase + s) sv } after
                borrows uniqs retUniq priv (rslots.insert s sv) slotVals' jUniqs
                (arrUniqSetsOf F bodies borrows uniqs) (uniqVars.erase x)
                (!Own.Plain.mapHasEnsureUnique bodies) :=
              ⟨state, typed, mkAfterLayout sv, hframe', hshape', before.scope, afterRun, hfused',
                before.noToList, before.joinsNoToList, huok', before.uniqSetsOk, before.joinsUniqOk,
                before.uniqDecsOk, before.joinsDecsOk, hpnu',
                fun s' l' r' m' b' hs' hrs' hcl' => by
                  by_cases hss : s' = s
                  · subst hss; rw [Src.NatMap.get?_insert_self] at hrs'; cases hrs'
                    exact hslotOkNew l' r' m' b' rfl hcl'
                  · rw [Src.NatMap.get?_insert_ne _ _ hss] at hrs'
                    have hs0 : Γ.rset.contains s' = true := by
                      rw [hΓ'eq] at hs'
                      simp only [hrset2, hweaker₁.rset, Src.NatMap.contains,
                        Src.NatMap.get?_insert, ite_eq_right hss] at hs'
                      exact hs'
                    cases hg : Γ.rset.get? s' with
                    | none => simp [Src.NatMap.contains, hg] at hs0
                    | some p =>
                      obtain ⟨sv0, hsv0, hcase0⟩ := before.owned.rsetOk s' p.1 p.2 hg
                      rw [hrs'] at hsv0; cases hsv0
                      rcases hcase0 with ⟨hEq, _⟩ | ⟨l0, b0, hEq, hcl0, _⟩
                      · cases hEq
                      · cases hEq
                        obtain ⟨r0, hcl1⟩ := hlb.2 l' r' m' b' (Own.Proof.cell?_some hcl0) hcl'
                        exact before.slotsNonArr s' l' r0 m' b' hs0 hrs' hcl1⟩
            have htrace : Sem.Star (Lir.semStep lp)
                { mem := memory, ctx := context, stack := target :: callers } (0 + (1 + wCost) + 0)
                { mem := memOut, ctx := context, stack := after :: callers } := by
              rw [hinit, arr_state_eq (mem := memOut) (context := context) (callers := callers) afterRun]
              have hmid := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans hwrapStar
              exact (hpreStar.trans hmid).trans hpostStar
            exact ArrResultAt.prefix htrace hreach hpriv hhist hlb ⟨memOut, rfl, hak⟩ (by omega)
              (next H' addrsOut external retUniq priv (rslots.insert s sv) slotVals' jUniqs
                (uniqVars.erase x) live Γ' Δ sourceEnv ownedEnv owned' lex ownedJoins sourceFunction
                function { source with rest := tail, env := source.env.insert (slotBase + s) sv }
                after memOut context base bump limit regionBytes slotsOut listsOut callers
                sourceLookup activation heap')
          · exact ArrResultAt.of_fails (by
              rw [hinit]
              have hmid := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans hwrapStar
              exact arr_fails_prefix_res (hpreStar.trans hmid) hfailPost)
        -- Shared immediate handler for `.lit`, `.ctor0`, `.erased`.
        have finishImm : (∀ l, vx ≠ .loc l) →
            ArrResultAt P pairs lp H addresses external context base limit regionBytes clock
              { mem := memory, ctx := context, stack := target :: callers } callers
              (Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode (.reset s x ctor fields uniq k)))
              F.ctors retUniq priv ((arrLayoutOf F).retWidth source.fn) (some memory)
              (some ((arrLayoutOf F).cert, ((arrLayoutOf F).cert.fn source.fn).ret))
              (!Own.Plain.mapHasEnsureUnique bodies) := by
          intro himm
          have hevParts : uniq = false ∧ mask = 0 ∧ sv = .erased ∧ H' = H := by
            cases hvxCases : vx with
            | loc l => exact absurd hvxCases (himm l)
            | lit _ | ctor0 _ | erased =>
              subst hvxCases
              simp only [Own.Plain.evalResetMask, hnotfl, Bool.false_eq_true, ↓reduceIte, hvx] at hev
              change (if uniq || (mask != 0) then Sem.Result.stuck else Sem.Result.ok (.erased, H)) =
                Sem.Result.ok (sv, H') at hev
              cases hu : uniq with
              | true => simp [hu] at hev
              | false =>
                cases hm : (mask != 0) with
                | true => simp [hu, hm] at hev
                | false =>
                  simp only [hu, hm, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                    Sem.Result.ok.injEq, Prod.mk.injEq] at hev
                  exact ⟨rfl, by simpa [bne] using hm, hev.1.symm, hev.2.symm⟩
          obtain ⟨huqF, hmask0, hsvE, hHEq⟩ := hevParts
          subst huqF
          simp only [Bool.false_eq_true, ↓reduceIte] at hcalleeFn
          have hwrap1' : wrapEnv[1]? = some 1 := by simpa [hmask0] using hwrap1
          obtain ⟨mem', slots', lists', costW, hreadyOut, hak, hwrapTrace⟩ :=
            arr_reset_wrapper_imm_exec hcalleeFn hisULookup hdecLookup hvc hreadyStart himm hvxWord
              hwrap0 hwrap1' cont callers rfl
          have hbalOut : Balance H external (owned₁ ++ slotVals) := by
            have hb := hreadyOut.idle.balance
            intro j; have h1 := hb j
            simp only [unifiedCursorTokens, List.map_nil, List.flatten_nil, List.append_nil,
              Option.toList_none, holdRoots, refsIn, Nat.add_zero] at h1 ⊢
            omega
          have hsrOut := sameRefs_of_balance (by rw [← hHEq]; exact state.counts) hbalOut
          have hreadyFinal := hreadyOut.congr_external (holdRoots_sameRefs hsrOut).symm
          have hW1 : FusedWords addresses
              (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
              (funcFirst bodies source.fn sourceFunction) source.env ρl₁ :=
            before.frame.words.agree fun hy _ => hkeep1 _ (before.frame.words.dom hy)
          exact finishReset .erased 1 H addresses mem' slots' lists' costW hsvE hHEq rfl trivial
            trivial hW1 heap.ordered heap.compatible hreadyFinal hak (LiveBack.refl H)
            (HeapHistory.refl H.size addresses) (fun _ _ _ _ h => by cases h) hwrapTrace
        cases vx with
        | loc l =>
          have havailX : Γ.avail x = true := by
            rcases Own.Plain.Ctx.take_ok ht with ⟨hi, _⟩ | ⟨_, m, hm, _⟩
            · simp [Ctx.avail_eq, hi]
            · simp [Ctx.avail_eq, Ctx.tokens_eq, hm]
          obtain ⟨vx', _, hvx', hac⟩ := before.owned.ctorOfOk x ctor.key havailX hco
          have hvxEq : vx' = .loc l := Option.some.inj (hvx'.symm.trans hvx)
          subst hvxEq
          cases hcl : H.cell? l with
          | none => simp [RVal.asCtor, hcl] at hac
          | some c =>
            cases c with
            | dead => simp [RVal.asCtor, hcl] at hac
            | live rcCell mode b =>
              obtain ⟨rfl, _, _, _, _, _⟩ := heap.ready.idle.live_slot hcl
              have hbkey : b.ctor.key = ctor.key := by
                simp only [RVal.asCtor, hcl, Option.some.injEq,
                  Prod.mk.injEq] at hac
                exact hac.1
              have hbctor : b.ctor = ctor := by
                rcases heap.compatible l rcCell .dyn b hcl with
                  ⟨⟨hcok, _⟩ | ⟨hbc, _⟩ | ⟨nb, hnatB, _⟩, _⟩
                · have htable := hcok.table
                  have hctors : P.base.ctors = F.ctors :=
                    generate_ctors (checkScopedProgramN_generate admission.scopedProgram)
                  rw [arrTablesOf_ctors, hctors, hbkey] at htable
                  exact Option.some.inj (htable.symm.trans hct)
                · exfalso
                  have hkeyArr : ctor.key = .arr := by rw [← hbkey, hbc]; rfl
                  exact hneArrC hkeyArr
                · exfalso
                  have hkeyArr : ctor.key = .arr := by rw [← hbkey, hnatB]; rfl
                  exact hneArrC hkeyArr
              by_cases hrc1 : rcCell = 1
              · -- Unique in-place shell reset (`rc = 1, mode = .dyn`).
                subst hrc1
                obtain ⟨H₁, H₂, mem', slots', lists', costW, hrc, hda, hreadyOut, hak, hwrapTrace⟩ :=
                  arr_reset_wrapper_unique_exec hcalleeFn hisULookup hdecLookup hneArrC hvc hmaskLt
                    hreadyStart hcl hvxWord hbctor hwrap0 hwrap1 cont callers rfl
                have hevEq : sv = .loc H.size ∧ H' = H₂ := by
                  simp only [Own.Plain.evalResetMask, hnotfl, Bool.false_eq_true, ↓reduceIte, hvx, hcl,
                    hrc] at hev
                  have hda' : dropAll H₁ (b.fields.zipIdx.filterMap fun (u, j) =>
                      if !Nat.testBit (Own.Plain.fieldsMask fields) j then some u else none) = some H₂ := hda
                  simp only [hda', Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
                    Prod.mk.injEq] at hev
                  exact ⟨hev.1.symm, hev.2.symm⟩
                have hbalOut : Balance H₂ external (.loc H.size ::
                    ((b.fields.zipIdx.filterMap fun (u, j) => if Nat.testBit mask j then some u else none) ++
                      (owned₁ ++ slotVals))) := by
                  have hb := hreadyOut.idle.balance
                  intro j; have h1 := hb j
                  simp only [unifiedCursorTokens, List.map_nil, List.flatten_nil, List.append_nil,
                    Option.toList_none, holdRoots, refsIn, Nat.add_zero] at h1 ⊢
                  omega
                have hsrOut := sameRefs_of_balance (by rw [← hevEq.2]; exact state.counts) hbalOut
                have hreadyFinal := hreadyOut.congr_external (holdRoots_sameRefs hsrOut).symm
                have hlLt : l < H.size := Own.Proof.cell?_some hcl
                have hshellOk : BodyOk H.size (Own.Plain.resetShell ctor) := by
                  refine ⟨by simp [Own.Plain.resetShell], hpos, fun _ hm => ?_⟩
                  simp [Own.Plain.resetShell] at hm
                have hshellCtorOk : ArrBodyCtorOk (arrTablesOf P pairs) (Own.Plain.resetShell ctor) := by
                  refine ⟨.inl ⟨arr_ctorOk_of_validReuse admission.scopedProgram hct hnz hns hvc,
                    hnotfl⟩, fun u hu => ?_⟩
                  simp only [Own.Plain.resetShell, List.mem_replicate] at hu
                  rw [hu.2]; trivial
                obtain ⟨hsize1, history1⟩ := arr_heapHistory_reuseCell hcl hrc addresses vxWord
                obtain ⟨_, hH1Eq⟩ := reuseCell_of_some hcl hrc
                have hsize2 : H₂.size = H.size + 1 :=
                  (dropAll_size H₁ _ hda).trans hsize1
                have hhist : HeapHistory H.size addresses H₂.size (placeAddr addresses H.size vxWord) :=
                  ⟨by omega, history1.retained⟩
                have hbal1 : Balance H₁
                    (holdRoots external (.loc H.size ::
                      ((b.fields.zipIdx.filterMap fun (u, j) => if Nat.testBit mask j then some u else none) ++
                        (owned₁ ++ slotVals))))
                    (b.fields.zipIdx.filterMap fun (u, j) => if !Nat.testBit mask j then some u else none) := by
                  rw [hH1Eq]
                  apply balance_hold.mp
                  obtain ⟨H₁', hrc', hrb⟩ := Own.Rc.reuseCell_balance (b' := Own.Plain.resetShell ctor)
                    (kept := b.fields ++ (owned₁ ++ slotVals)) hcl (hsrStart.balance before.owned.counts) (by
                      intro j
                      have hrep : ∀ n, refsIn j (List.replicate n RVal.erased) = 0 := fun n => by
                        induction n with
                        | zero => rfl
                        | succ m ih => simp [List.replicate, refsIn, ih]
                      simp only [Own.Plain.resetShell, refsIn_append, hrep, Nat.zero_add])
                  obtain ⟨_, rfl⟩ := reuseCell_of_some hcl hrc'
                  refine Own.Plain.SameRefs.balance ?_ hrb
                  intro j
                  have hpart := Own.Plain.refsIn_zipIdx_partition mask b.fields 0 j
                  simp only [refsIn_append, refsIn] at hpart ⊢; omega
                have hok2 : HeapOk H₂ := by
                  have hok1 : HeapOk H₁ := by rw [hH1Eq]; exact heapOk_reuseCell heap.ordered hlLt hshellOk
                  obtain ⟨H₃, hda₃, _, hok₃⟩ := dropAll_heapOk H₁ _ hbal1 hok1
                  rw [hda] at hda₃; cases hda₃; exact hok₃
                have hcok2 : ArrHeapCtorOk (arrTablesOf P pairs) H₂ :=
                  (heap.compatible.reuseCell hshellCtorOk hrc).dropAll H₁ _ hda
                have hlb : LiveBack H H₂ :=
                  (LiveBack.of_reuseCell hrc).trans (LiveBack.of_dropAll H₁ _ hda)
                have hW1 : FusedWords (placeAddr addresses H.size vxWord)
                    (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
                    (funcFirst bodies source.fn sourceFunction) source.env ρl₁ :=
                  (before.frame.words.agree fun hy _ => hkeep1 _ (before.frame.words.dom hy)).placeFresh
                    before.frame.bounded vxWord
                exact finishReset (.loc H.size) vxWord H₂ (placeAddr addresses H.size vxWord)
                  mem' slots' lists' costW hevEq.1 hevEq.2 (by simp [valueWord, placeAddr])
                  (by show H.size < H₂.size; omega) trivial hW1 hok2 hcok2 hreadyFinal hak hlb
                  hhist (fun l' r' m' b' hEq hcl' => by
                    cases hEq
                    obtain ⟨r0, hcl0⟩ := (LiveBack.of_dropAll H₁ _ hda).2 H.size r' m' b'
                      (by omega) hcl'
                    have hcell1 : H₁.cell? H.size = some (.live 1 .dyn (Own.Plain.resetShell ctor)) := by
                      rw [hH1Eq, Own.Rc.reusedHeap_cell hlLt (Own.Plain.resetShell ctor) H.size]; simp
                    rw [hcell1] at hcl0; cases hcl0; exact hneArrC) hwrapTrace
              · -- Shared live cell (`rc ≠ 1, mode = .dyn`, `uniq = false`).
                have huqF : uniq = false := by
                  cases hu : uniq with
                  | false => rfl
                  | true =>
                    cases rcCell with
                    | zero => simp [Own.Plain.evalResetMask, hnotfl, hvx, hcl, hu] at hev
                    | succ m =>
                      cases m with
                      | zero => exact absurd rfl hrc1
                      | succ _ => simp [Own.Plain.evalResetMask, hnotfl, hvx, hcl, hu] at hev
                subst huqF
                simp only [Bool.false_eq_true, ↓reduceIte] at hcalleeFn
                rcases arr_reset_wrapper_shared_exec hcalleeFn hisULookup hincLookup hdecLookup
                    hneArrC hvc hmaskLt heap.ordered hreadyStart hcl hrc1 hvxWord hbctor
                    hwrap0 hwrap1 cont callers rfl with
                  ⟨H₁, H₂, mem', slots', lists', costW, hi, hda, hreadyOut, hak, hwrapTrace⟩ | hfail
                · have hi' : Own.Plain.incList H (b.fields.zipIdx.filterMap fun (u, j) =>
                      if Nat.testBit (Own.Plain.fieldsMask fields) j then some u else none) = some H₁ := hi
                  have hevEq : sv = .erased ∧ H' = H₂ := by
                    cases rcCell with
                    | zero =>
                      simp only [Own.Plain.evalResetMask, hnotfl, Bool.false_eq_true, ↓reduceIte, hvx, hcl,
                        hi', hda, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hev
                      exact ⟨hev.1.symm, hev.2.symm⟩
                    | succ m =>
                      cases m with
                      | zero => exact absurd rfl hrc1
                      | succ _ =>
                        simp only [Own.Plain.evalResetMask, hnotfl, Bool.false_eq_true, ↓reduceIte, hvx, hcl,
                          hi', hda, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hev
                        exact ⟨hev.1.symm, hev.2.symm⟩
                  have hbalOut : Balance H₂ external
                      ((b.fields.zipIdx.filterMap fun (u, j) => if Nat.testBit mask j then some u else none) ++
                        (owned₁ ++ slotVals)) := by
                    have hb := hreadyOut.idle.balance
                    intro j; have h1 := hb j
                    simp only [unifiedCursorTokens, List.map_nil, List.flatten_nil, List.append_nil,
                      Option.toList_none, holdRoots, refsIn, Nat.add_zero] at h1 ⊢
                    omega
                  have hsrOut := sameRefs_of_balance (by rw [← hevEq.2]; exact state.counts) hbalOut
                  have hreadyFinal := hreadyOut.congr_external (holdRoots_sameRefs hsrOut).symm
                  have hsize2 : H₂.size = H.size :=
                    (dropAll_size H₁ [.loc l] hda).trans (incList_size hi)
                  have hbal1 : Balance H₁
                      (holdRoots external
                        ((b.fields.zipIdx.filterMap fun (u, j) => if Nat.testBit mask j then some u else none) ++
                          (owned₁ ++ slotVals))) [.loc l] := by
                    apply balance_hold.mp
                    have hliveBrw : ∀ u ∈ (b.fields.zipIdx.filterMap fun (u, j) =>
                        if Nat.testBit mask j then some u else none), Own.Plain.BorrowVal H u := by
                      intro u hu
                      have hmem : u ∈ b.fields := Own.Plain.zipIdx_filterMap_mem_fst (Nat.testBit mask) hu
                      exact Own.Plain.BorrowVal.asCtor_field (parent := .loc l)
                        (show RVal.asCtor F.known H (.loc l) = some (b.ctor.key, b.fields) by
                          simp [RVal.asCtor, hcl]) hmem
                    obtain ⟨H₁', hi'', hb₁', _, _, _⟩ := Own.Plain.incList_sound (P := fun _ => False) _
                      before.owned.counts hliveBrw (Own.Plain.IsoClosed.empty _) (fun _ h => False.elim h)
                    rw [hi] at hi''; cases hi''
                    refine Own.Plain.SameRefs.balance ?_ hb₁'
                    intro j; have h1 := hrefsX j
                    simp only [List.cons_append, refsIn_append, refsIn] at h1 ⊢; omega
                  have hok2 : HeapOk H₂ := by
                    obtain ⟨H₃, hda₃, _, hok₃⟩ := dropAll_heapOk H₁ [.loc l] hbal1 (heapOk_incList heap.ordered hi)
                    rw [hda] at hda₃; cases hda₃; exact hok₃
                  have hcok2 : ArrHeapCtorOk (arrTablesOf P pairs) H₂ :=
                    (heap.compatible.incList hi).dropAll H₁ [.loc l] hda
                  have hlb : LiveBack H H₂ :=
                    (LiveBack.of_incList hi).trans (LiveBack.of_dropAll H₁ [.loc l] hda)
                  have hW1 : FusedWords addresses
                      (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
                      (funcFirst bodies source.fn sourceFunction) source.env ρl₁ :=
                    before.frame.words.agree fun hy _ => hkeep1 _ (before.frame.words.dom hy)
                  exact finishReset .erased 1 H₂ addresses mem' slots' lists' costW hevEq.1 hevEq.2
                    rfl trivial trivial hW1 hok2 hcok2 hreadyFinal hak hlb
                    ⟨by omega, fun _ _ => rfl⟩ (fun _ _ _ _ h => by cases h) hwrapTrace
                · exact ArrResultAt.of_fails (by
                    rw [hinit]
                    exact arr_fails_prefix_res
                      (hpreStar.trans (Sem.Star.single (Lir.semStep_next.mpr hcall1))) hfail)
        | lit _ => exact finishImm (fun _ h => by cases h)
        | ctor0 _ => exact finishImm (fun _ h => by cases h)
        | erased => exact finishImm (fun _ h => by cases h)
  · exact ArrResultAt.of_fails (by rw [hinit]; exact failure)

end ReuseAndReset

end IxCC.Cfg.Rc.Proof.Array
