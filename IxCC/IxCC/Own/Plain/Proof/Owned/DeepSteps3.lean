import IxCC.Own.Plain.Proof.Owned.DeepSteps2

/-! # Non-array `rhs` step and join declaration/jump steps for `checkDeepCode`

- `deep_rhs_step`: wraps `rhs_stepN` on `st.flat` for `.arg`, `.ctor`, `.proj`, and non-array
  `.prim` bindings, proving `IsoPreserved`, `DeepUniqVal` on newly constructed `dun` cells via
  `DeepUniqVal.of_alloc_fields`, and `dunOk` transport via `DeepOwnedState.transportDun`.
- `DeepOwnedStack.rebind`, `DeepOwnedEntry.after_stack`, `DeepOwnedState.declare`, and
  `deep_jump_body`: mirror `Owned/Joins.lean` with `jDuns` deep-unique join parameters. -/

set_option autoImplicit false

namespace IxCC.Own.Plain

variable {nc : Bool}

open Rc
open IxCC.Sem (Result)
open IxCC.Fir (Var Arg)

/-! ## Section 1: Helpers reused by `deep_rhs_step` -/

theorem DeepOwnedState.not_isDun_of_fresh {functions : Signatures} {H : Heap nc}
    {external : Nat → Nat} {live : List Var} {Γ : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env}
    {owned : List RVal} {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    {x : Var} (hx : x ∉ live) : Γ.isDun x = false := by
  cases hd : Γ.isDun x with
  | false => rfl
  | true =>
    have hu := st.dunSubUniq x hd
    obtain ⟨hmeta, _, _, _⟩ := st.flat.uniqOk x hu
    have hk : Γ.ctx.known x = true := by
      cases hi : Γ.ctx.isImm x with
      | true => simp [Ctx.known_eq, hi]
      | false =>
        have ht1 := (hmeta hi).1
        simp only [Ctx.known_eq, Ctx.tokens_eq] at ht1 ⊢
        cases ho : Γ.ctx.own.get? x with
        | none => simp [ho] at ht1
        | some _ => simp [Src.NatMap.contains, ho]
    exact absurd (st.flat.known x hk) hx

private theorem evalArgs_mem_arg_rhs {ρo : Own.Env} :
    ∀ {args : List Arg} {vs : List RVal}, Own.evalArgs ρo args = some vs →
      ∀ v, v ∈ vs → ∃ a, a ∈ args ∧ Own.evalArg ρo a = some v
  | [], _, hev, _, hm => by simp [Own.evalArgs] at hev; subst hev; cases hm
  | a :: as, vs, hev, v, hm => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some v0 =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : v0 :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨a', hm'', ha'⟩ := evalArgs_mem_arg_rhs has v hm'
          exact ⟨a', List.mem_cons_of_mem _ hm'', ha'⟩

private theorem takeArgsCheckDun_dunSubUniq' :
    ∀ {Γa Γb : DeepCtx} {as : List Arg} {allD : Bool},
      (∀ z, Γa.isDun z = true → Γa.ctx.isUniq z = true) →
      Γa.takeArgsCheckDun as = .ok (Γb, allD) →
      ∀ z, Γb.isDun z = true → Γb.ctx.isUniq z = true
  | _, _, [], _, hsubA, hta, z, hz => by
    simp only [DeepCtx.takeArgsCheckDun, Except.ok.injEq, Prod.mk.injEq] at hta
    obtain ⟨rfl, _⟩ := hta; exact hsubA z hz
  | _, _, .lit _ :: _, _, hsubA, hta, z, hz => by
    simp only [DeepCtx.takeArgsCheckDun] at hta
    exact takeArgsCheckDun_dunSubUniq' hsubA hta z hz
  | _, _, .erased :: _, _, hsubA, hta, z, hz => by
    simp only [DeepCtx.takeArgsCheckDun] at hta
    exact takeArgsCheckDun_dunSubUniq' hsubA hta z hz
  | Γa, Γb, .var z0 :: as, allD, hsubA, hta, z, hz => by
    simp only [DeepCtx.takeArgsCheckDun] at hta
    cases htz : Γa.take z0 with
    | error _ => simp [htz, bind, Except.bind] at hta
    | ok Γm =>
      simp only [htz, bind, Except.bind] at hta
      cases htr : Γm.takeArgsCheckDun as with
      | error _ => simp [htr] at hta
      | ok p =>
        obtain ⟨Γr, dr⟩ := p
        simp only [htr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hta
        obtain ⟨rfl, _⟩ := hta
        obtain ⟨htzc, hiz, hniz⟩ := DeepCtx.take_ctx htz
        apply takeArgsCheckDun_dunSubUniq' _ htr z hz
        intro y hy
        rcases Ctx.take_ok htzc with ⟨hiz0, hEqM⟩ | ⟨hiz0, _, _, hEqM⟩
        · rw [DeepCtx.isDun, hiz hiz0] at hy
          rw [hEqM]; exact hsubA y hy
        · rw [DeepCtx.isDun, hniz hiz0] at hy
          obtain ⟨hyne, hyd⟩ := natSet_contains_erase.mp hy
          rw [hEqM]
          simp only [Ctx.isUniq, Src.NatMap.contains, Src.NatMap.get?_erase, hyne, ↓reduceIte]
          exact hsubA y hyd

private theorem takeArgsCheckDun_arg_prop' :
    ∀ {Γa Γb : DeepCtx} {as : List Arg} {allD : Bool},
      Γa.takeArgsCheckDun as = .ok (Γb, allD) →
      ∀ z, Arg.var z ∈ as →
        Γa.ctx.avail z = true ∧
        (Γa.ctx.isImm z = false → 0 < Γa.ctx.tokens z ∧ Γb.isDun z = false)
  | _, _, [], _, _, _, hmz => by cases hmz
  | _, _, .lit _ :: _, _, hta, z, hmz => by
    simp only [DeepCtx.takeArgsCheckDun] at hta
    rcases List.mem_cons.mp hmz with hEq | hmz'
    · cases hEq
    · exact takeArgsCheckDun_arg_prop' hta z hmz'
  | _, _, .erased :: _, _, hta, z, hmz => by
    simp only [DeepCtx.takeArgsCheckDun] at hta
    rcases List.mem_cons.mp hmz with hEq | hmz'
    · cases hEq
    · exact takeArgsCheckDun_arg_prop' hta z hmz'
  | Γa, Γb, .var z0 :: as, allD, hta, z, hmz => by
    simp only [DeepCtx.takeArgsCheckDun] at hta
    cases htz : Γa.take z0 with
    | error _ => simp [htz, bind, Except.bind] at hta
    | ok Γm =>
      simp only [htz, bind, Except.bind] at hta
      cases htr : Γm.takeArgsCheckDun as with
      | error _ => simp [htr] at hta
      | ok p =>
        obtain ⟨Γr, dr⟩ := p
        simp only [htr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hta
        obtain ⟨rfl, _⟩ := hta
        obtain ⟨htzc, _, hniz⟩ := DeepCtx.take_ctx htz
        obtain ⟨_, hsubR⟩ := DeepCtx.takeArgsCheckDun_ctx htr
        rcases List.mem_cons.mp hmz with hEq | hmz'
        · cases hEq
          rcases Ctx.take_ok htzc with ⟨hiz0, _⟩ | ⟨hiz0, n, hn, _⟩
          · exact ⟨by simp [Ctx.avail_eq, hiz0], fun hni => absurd hiz0 (by simp [hni])⟩
          · refine ⟨by simp [Ctx.avail_eq, Ctx.tokens_eq, hn], fun hni => ⟨by simp [Ctx.tokens_eq, hn], ?_⟩⟩
            cases hbd : Γr.isDun z0 with
            | false => rfl
            | true =>
              have hm := hsubR z0 hbd
              rw [DeepCtx.isDun, hniz hni] at hm
              exact absurd (natSet_contains_erase.mp hm).1 (by simp)
        · obtain ⟨havM, hniM⟩ := takeArgsCheckDun_arg_prop' htr z hmz'
          have hwkM := Ctx.take_weaker htzc
          refine ⟨hwkM.avail havM, fun hni => ?_⟩
          have hniM' : Γm.ctx.isImm z = false := by rw [hwkM.isImm z]; exact hni
          obtain ⟨htokM, hbdF⟩ := hniM hniM'
          have hle := hwkM.tokens z
          exact ⟨by omega, hbdF⟩

theorem takeConsumedDun_noConsume :
    ∀ (Γ : DeepCtx) {us : List ArgUse} (args : List Arg),
      ArgUse.consume ∉ us → Γ.takeConsumedDun us args = .ok (Γ, true)
  | Γ, [], args, _ => by cases args <;> rfl
  | Γ, u :: us, [], _ => by cases u <;> rfl
  | Γ, u :: us, a :: as, h => by
    cases u with
    | consume => exact absurd List.mem_cons_self h
    | read =>
      simp only [DeepCtx.takeConsumedDun]
      exact takeConsumedDun_noConsume Γ as (fun hm => h (List.mem_cons_of_mem _ hm))
    | imm =>
      simp only [DeepCtx.takeConsumedDun]
      exact takeConsumedDun_noConsume Γ as (fun hm => h (List.mem_cons_of_mem _ hm))

private theorem markImmDun_dunSubUniq :
    ∀ (Γ : DeepCtx) (us : List ArgUse) (args : List Arg),
      (∀ y, Γ.isDun y = true → Γ.ctx.isUniq y = true) →
      ∀ y, (Γ.markImmDun us args).isDun y = true → (Γ.markImmDun us args).ctx.isUniq y = true
  | Γ, [], _, hsub, y, hy => hsub y hy
  | Γ, u :: _, [], hsub, y, hy => by cases u <;> exact hsub y hy
  | Γ, .imm :: us, .var x :: as, hsub, y, hy => by
    simp only [DeepCtx.markImmDun] at hy ⊢
    apply markImmDun_dunSubUniq _ us as _ y hy
    intro z hz
    by_cases hzx : z = x
    · subst z; simp [DeepCtx.setImmDun, Ctx.isUniq, Ctx.setImmUniq, Src.NatSet.insert,
        Src.NatMap.contains, Src.NatMap.get?_insert]
    · simp only [DeepCtx.isDun, DeepCtx.setImmDun, Src.NatSet.insert, Src.NatMap.contains,
        Src.NatMap.get?_insert_ne _ _ hzx] at hz
      simp only [DeepCtx.setImmDun, Ctx.isUniq, Ctx.setImmUniq, Src.NatSet.insert,
        Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hzx]
      exact hsub z hz
  | Γ, .imm :: us, .lit _ :: as, hsub, y, hy => markImmDun_dunSubUniq Γ us as hsub y hy
  | Γ, .imm :: us, .erased :: as, hsub, y, hy => markImmDun_dunSubUniq Γ us as hsub y hy
  | Γ, .read :: us, _ :: as, hsub, y, hy => markImmDun_dunSubUniq Γ us as hsub y hy
  | Γ, .consume :: us, _ :: as, hsub, y, hy => markImmDun_dunSubUniq Γ us as hsub y hy

private theorem markImmDun_props :
    ∀ (Γ : DeepCtx) (us : List ArgUse) (args : List Arg),
      (∀ y, (Γ.markImmDun us args).ctx.isImm y = false → Γ.ctx.isImm y = false) ∧
      (Γ.markImmDun us args).ctx.rset = Γ.ctx.rset ∧
      (Γ.markImmDun us args).ctx.pbrw = Γ.ctx.pbrw ∧
      (∀ y, (Γ.markImmDun us args).ctx.avail y = true →
        Γ.ctx.avail y = true ∨ (Γ.markImmDun us args).ctx.isImm y = true)
  | Γ, [], _ => ⟨fun _ h => h, rfl, rfl, fun _ h => Or.inl h⟩
  | Γ, u :: _, [] => by cases u <;> exact ⟨fun _ h => h, rfl, rfl, fun _ h => Or.inl h⟩
  | Γ, .imm :: us, .var x :: as => by
    obtain ⟨h1, h2, h3, h4⟩ := markImmDun_props (Γ.setImmDun x) us as
    refine ⟨fun y hy => ?_, h2, h3, fun y hy => ?_⟩
    · have h1y := h1 y hy
      by_cases hyx : y = x
      · subst y; simp [DeepCtx.setImmDun, Ctx.isImm, Ctx.setImmUniq, Ctx.setImm,
          Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert] at h1y
      · simpa [DeepCtx.setImmDun, Ctx.isImm, Ctx.setImmUniq, Ctx.setImm,
          Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx] using h1y
    · rcases h4 y hy with hav1 | himm'
      · by_cases hyx : y = x
        · subst y
          right
          -- Once `x` is marked imm, `markImmDun` never removes from `imm`!
          cases hix' : ((Γ.setImmDun x).markImmDun us as).ctx.isImm x with
          | true => exact hix'
          | false =>
            have h1x := h1 x hix'
            simp [DeepCtx.setImmDun, Ctx.isImm, Ctx.setImmUniq, Ctx.setImm,
              Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert] at h1x
        · left
          simp only [DeepCtx.setImmDun, Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq,
            Ctx.isPbrw, Ctx.setImmUniq, Ctx.setImm, Src.NatSet.insert, Src.NatMap.contains,
            Src.NatMap.get?_insert_ne _ _ hyx, Src.NatMap.get?_erase, hyx] at hav1 ⊢
          exact hav1
      · exact Or.inr himm'
  | Γ, .imm :: us, .lit _ :: as => markImmDun_props Γ us as
  | Γ, .imm :: us, .erased :: as => markImmDun_props Γ us as
  | Γ, .read :: us, _ :: as => markImmDun_props Γ us as
  | Γ, .consume :: us, _ :: as => markImmDun_props Γ us as

private theorem asCtor_field_avoid_iso {H : Heap nc} {K : Lam.Known} {iso : Nat → Prop}
    (hiso : IsoClosed H iso) {parent v : RVal} {key : Key.CtorKey} {fields : List RVal}
    (hpar : ∀ k, iso k → parent ≠ .loc k)
    (hc : parent.asCtor K H = some (key, fields)) (hm : v ∈ fields) :
    ∀ k, iso k → v ≠ .loc k := by
  cases parent with
  | loc l =>
    obtain ⟨rc', m', b', hcl, ⟨n, _, hpeel⟩ | ⟨_, _, hbf⟩⟩ := Proof.asCtor_loc_inv hc
    · intro k _ hEq; subst hEq
      obtain ⟨_, he'⟩ := Proof.asCtor_lit_fields hpeel _ hm
      cases he'
    · rw [← hbf] at hm
      exact hiso.field_avoid (fun hl => hpar l hl rfl) hcl hm
  | lit lit =>
    cases lit with
    | str _ => simp [RVal.asCtor] at hc
    | nat n =>
      cases n with
      | zero =>
        cases hk : K.natZero with
        | none => simp [RVal.asCtor, hk] at hc
        | some _ =>
          simp only [RVal.asCtor, hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
          rw [← hc.2] at hm; cases hm
      | succ n' =>
        cases hk : K.natSucc with
        | none => simp [RVal.asCtor, hk] at hc
        | some _ =>
          simp only [RVal.asCtor, hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
          rw [← hc.2] at hm
          simp only [List.mem_singleton] at hm; subst hm
          intro _ _ hEq; cases hEq
  | ctor0 c =>
    simp only [RVal.asCtor, Option.some.injEq, Prod.mk.injEq] at hc
    rw [← hc.2] at hm; cases hm
  | erased => simp [RVal.asCtor] at hc

/-- **A read-only primitive's binding under `DeepCtx`**, from the flat state after it: nothing
taken and nothing released, the result an immediate in the same heap or a fresh natural's leaf
cell (`hPrimHeap`), bound as an immediate or as an owned, statically unique value. -/
theorem deep_bind_readOnly {F : Fir.Program} {functions : Signatures} {H : Heap nc}
    {external : Nat → Nat} {live : List Var} {Γ Γ' : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env}
    {owned : List RVal} {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals jUniqs jDuns strictCtor0)
    {x : Var} (hx : x ∉ live) {r : Fir.Rhs} {args : List Arg} (s : PrimSig) {w : Fir.Val}
    {v : RVal} {H' : Heap nc} {owned' : List RVal}
    (hev : evalRhs { ctors := F.ctors, known := F.known } ρo H r = .ok (v, H'))
    (flat' : OwnedState functions H' external (live ++ [x]) Γ'.ctx (ρf.insert x w) (ρo.insert x v)
      owned' [] .leaf [] [] borrows uniqs retUniq F.ctors F.known (fun _ => False) slots slotVals
      jUniqs strictCtor0)
    (hreach : ReachablePreserved H H' external)
    (hΓ'Eq : Γ' = match s.result with
        | .imm => (Γ.markImmDun s.args args).setImmDun x
        | .fresh true => (Γ.markImmDun s.args args).addUniqOwn x
        | .fresh false => (Γ.markImmDun s.args args).addOwn x 1
        | .borrowed _ => (Γ.markImmDun s.args args).setBorrow x)
    (hresCase : s.result = .imm ∨ s.result = .fresh true)
    (hPrimHeap : (H' = H ∧ ImmVal v) ∨ ∃ n, (v, H') = H.alloc .rc (Own.natBody n)) :
    ∃ v H' owned',
      evalRhs { ctors := F.ctors, known := F.known } ρo H r = .ok (v, H') ∧
      DeepOwnedState functions H' external (live ++ [x]) Γ' (ρf.insert x w) (ρo.insert x v)
        owned' lex Δ Jf Jo borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals
        jUniqs jDuns strictCtor0 ∧
      ReachablePreserved H H' external ∧ IsoPreserved H H' iso := by
  let Γ₂ := Γ.markImmDun s.args args
  let keepDun : Var → Prop := fun y => Γ.isDun y = true
  have hisoAll : IsoPreserved H H' (st.localIso keepDun) ∧ IsoClosed H' iso ∧ (∀ k, iso k → v ≠ .loc k) := by
    rcases hPrimHeap with ⟨hH'Eq, himmV⟩ | ⟨n, hEqA⟩
    · subst H'
      exact ⟨IsoPreserved.refl H _, st.isoClosed, fun k _ => himmV k⟩
    · have hvEq : v = (H.alloc .rc (Own.natBody n)).1 := (Prod.mk.inj hEqA).1
      have hHEq : H' = (H.alloc .rc (Own.natBody n)).2 := (Prod.mk.inj hEqA).2
      subst hvEq; subst hHEq
      have hbf0 : ∀ k, refsIn k (Own.natBody n).fields = 0 := fun _ => rfl
      obtain ⟨hpA, _⟩ := IsoPreserved.alloc (st.localIso_closed keepDun) (b := Own.natBody n) (fun k _ => hbf0 k)
      obtain ⟨_, hcl0'⟩ := IsoPreserved.alloc st.isoClosed (b := Own.natBody n) (fun k _ => hbf0 k)
      refine ⟨hpA, hcl0', fun k hk hEq => ?_⟩
      simp only [Heap.alloc, RVal.loc.injEq] at hEq
      have hlt := st.isoClosed.1 k hk; simp only [Heap.size] at hlt; omega
  have hiso : IsoPreserved H H' iso := hisoAll.1.mono (fun _ h => Or.inl h)
  obtain ⟨himm2, hrset2, hpbrw2, hav2⟩ := markImmDun_props Γ s.args args
  have hsub2 := markImmDun_dunSubUniq Γ s.args args st.dunSubUniq
  have hdun2Sub := (DeepCtx.markImmDun_ctx Γ s.args args).2
  have hsub' : ∀ y, Γ'.isDun y = true → Γ'.ctx.isUniq y = true := by
    intro y hy
    rcases hresCase with hres | hres
    · rw [hΓ'Eq, hres] at hy ⊢
      by_cases hyx : y = x
      · subst y; simp [DeepCtx.setImmDun, Ctx.isUniq, Ctx.setImmUniq, Src.NatSet.insert,
          Src.NatMap.contains, Src.NatMap.get?_insert]
      · simp only [DeepCtx.isDun, DeepCtx.setImmDun, Src.NatSet.insert, Src.NatMap.contains,
          Src.NatMap.get?_insert_ne _ _ hyx] at hy
        simp only [DeepCtx.setImmDun, Ctx.isUniq, Ctx.setImmUniq, Src.NatSet.insert,
          Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx]
        exact hsub2 y hy
    · rw [hΓ'Eq, hres] at hy ⊢
      by_cases hyx : y = x
      · subst y; simp [DeepCtx.addUniqOwn, Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert,
          Src.NatMap.contains, Src.NatMap.get?_insert]
      · simp only [DeepCtx.addUniqOwn, Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert,
          Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx]
        exact hsub2 y hy
  have hdun' : ∀ y, Γ'.isDun y = true →
      ∃ u, (ρo.insert x v).get? y = some u ∧
        DeepUniqVal F.ctors H' external (owned' ++ slotVals) u strictCtor0 := by
    apply st.transportDun keepDun flat' hisoAll.1 hsub'
    intro y hyd hnim
    have hyne : y ≠ x := by
      intro he; subst y
      rcases hresCase with hres | hres
      · rw [hΓ'Eq, hres] at hnim
        simp [DeepCtx.setImmDun, Ctx.isImm, Ctx.setImmUniq, Ctx.setImm, Src.NatSet.insert,
          Src.NatMap.contains, Src.NatMap.get?_insert] at hnim
      · rw [hΓ'Eq, hres] at hyd hnim
        rcases hdun2Sub x hyd with hx0 | hximm
        · have hkX : Γ.ctx.known x = true := by
            have hu0 := st.dunSubUniq x hx0
            obtain ⟨hmeta, _, _, _⟩ := st.flat.uniqOk x hu0
            cases hi : Γ.ctx.isImm x with
            | true => simp [Ctx.known_eq, hi]
            | false =>
              have ht1 := (hmeta hi).1
              simp only [Ctx.known_eq, Ctx.tokens_eq] at ht1 ⊢
              cases ho : Γ.ctx.own.get? x with
              | none => simp [ho] at ht1
              | some _ => simp [Src.NatMap.contains, ho]
          exact absurd (st.flat.known x hkX) hx
        · simp only [DeepCtx.addUniqOwn] at hnim
          have hnim2x : Γ₂.ctx.isImm x = false := hnim
          change Γ₂.ctx.isImm x = true at hximm
          rw [hximm] at hnim2x; cases hnim2x
    have hy2 : Γ₂.isDun y = true := by
      rcases hresCase with hres | hres
      · rw [hΓ'Eq, hres] at hyd
        simpa [DeepCtx.isDun, DeepCtx.setImmDun, Src.NatSet.insert, Src.NatMap.contains,
          Src.NatMap.get?_insert_ne _ _ hyne] using hyd
      · rw [hΓ'Eq, hres] at hyd; exact hyd
    have hnim2 : Γ₂.ctx.isImm y = false := by
      rcases hresCase with hres | hres
      · rw [hΓ'Eq, hres] at hnim
        simpa [DeepCtx.setImmDun, Ctx.isImm, Ctx.setImmUniq, Ctx.setImm, Src.NatSet.insert,
          Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyne] using hnim
      · rw [hΓ'Eq, hres] at hnim; exact hnim
    rcases hdun2Sub y hy2 with hyd0 | hyimm2
    · exact Or.inl ⟨hyd0, hyd0, himm2 y hnim2, Src.NatMap.get?_insert_ne _ _ hyne⟩
    · rw [hnim2] at hyimm2; cases hyimm2
  have hrsetEq : Γ'.ctx.rset = Γ.ctx.rset := by
    rcases hresCase with hres | hres <;> (rw [hΓ'Eq, hres]; exact hrset2)
  have hpbrwEq : Γ'.ctx.pbrw = Γ.ctx.pbrw := by
    rcases hresCase with hres | hres <;> (rw [hΓ'Eq, hres]; exact hpbrw2)
  refine ⟨v, H', owned', hev,
    ⟨flat', hisoAll.2.1,
     fun k hk y hy => by
       by_cases hyx : y = x
       · subst y; rw [Src.NatMap.get?_insert_self]
         exact fun h => hisoAll.2.2 k hk (Option.some.inj h)
       · rw [Src.NatMap.get?_insert_ne _ _ hyx]
         have havy2 : Γ₂.ctx.avail y = true := by
           rcases hresCase with hres | hres
           · rw [hΓ'Eq, hres] at hy
             simp only [DeepCtx.setImmDun, Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq,
               Ctx.borrowed_eq, Ctx.isPbrw, Ctx.setImmUniq, Ctx.setImm, Src.NatSet.insert,
               Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx, Src.NatMap.get?_erase, hyx] at hy ⊢
             exact hy
           · rw [hΓ'Eq, hres] at hy
             simp only [DeepCtx.addUniqOwn, Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq,
               Ctx.borrowed_eq, Ctx.isPbrw, Ctx.addUniqOwn, Ctx.addOwn,
               Src.NatMap.get?_insert_ne _ _ hyx] at hy ⊢
             exact hy
         rcases hav2 y havy2 with hav0 | himm2Y
         · exact st.isoNoVar k hk y hav0
         · -- `y` became `imm` in `Γ₂`, so `flat'.immOk y` gives `ImmVal`!
           have himm' : Γ'.ctx.isImm y = true := by
             rcases hresCase with hres | hres
             · rw [hΓ'Eq, hres]
               simp only [DeepCtx.setImmDun, Ctx.isImm, Ctx.setImmUniq, Ctx.setImm,
                 Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx]
               exact himm2Y
             · rw [hΓ'Eq, hres]; exact himm2Y
           obtain ⟨u', hu', himmU⟩ := flat'.immOk y himm'
           rw [Src.NatMap.get?_insert_ne _ _ hyx] at hu'
           intro hEq; have : u' = .loc k := Option.some.inj (hu'.symm.trans hEq)
           subst this; exact himmU k rfl,
     fun k hk s hs => st.isoNoSlot k hk s (by rw [← hrsetEq]; exact hs),
     hsub', hdun',
     by rw [hpbrwEq]; exact st.stack.bind x v w hx,
     st.scope.bind x⟩,
    hreach, hiso⟩

/-! ## Section 2: `deep_rhs_step` -/

theorem deep_rhs_step {F : Fir.Program} {functions : Signatures} {H : Heap nc}
    {external : Nat → Nat} {live : List Var} {Γ Γ' : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env}
    {owned : List RVal} {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (pins : BoolPinsOk F)
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals jUniqs jDuns strictCtor0)
    {x : Var} {r : Fir.Rhs} (hx : x ∉ live)
    (hn : ∀ f args, r ≠ .call f args)
    (ha : r.isArrPrim = false)
    (hns : ∀ c args, r = .ctor c args → nc = true → c.nscalar = 0)
    (hsp : succProj nc F.known.natSucc r = none)
    (hbind : Γ.bindStepDeep x r borrows uniqs duns F.ctors nc = .ok Γ')
    {w : Fir.Val} (hw : Fir.evalRhs F ρf r = .ok w) :
    ∃ v H' owned',
      evalRhs { ctors := F.ctors, known := F.known } ρo H r = .ok (v, H') ∧
      DeepOwnedState functions H' external (live ++ [x]) Γ' (ρf.insert x w) (ρo.insert x v)
        owned' lex Δ Jf Jo borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals
        jUniqs jDuns strictCtor0 ∧
      ReachablePreserved H H' external ∧ IsoPreserved H H' iso := by
  have hctx := DeepCtx.bindStepDeep_ctx st.dunSubUniq hbind
  have hsp' : ∀ y c i, r = .proj y c i →
      nc = false ∨ (F.known.natSucc == some c && i == 0) = false := by
    intro y c i hr
    subst hr
    cases nc with
    | false => exact .inl rfl
    | true =>
      refine .inr ?_
      cases hb : (F.known.natSucc == some c && i == 0) with
      | false => rfl
      | true => simp [succProj, hb] at hsp
  obtain ⟨v, H', owned', hev, flat', hreach, _⟩ :=
    rhs_stepN pins st.flat hx hn hns (by rw [bindStepN_of_none hsp]; exact hctx) hw
  cases r with
  | call f args => exact absurd rfl (hn f args)
  | arg a =>
    have hH' : H' = H ∧ Own.evalArg ρo a = some v := by
      rw [evalRhs_of_not_prim _ _ _ (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)] at hev
      simp only [Own.evalRhs] at hev
      cases ha' : Own.evalArg ρo a with
      | none => simp [ha'] at hev
      | some v0 =>
        simp only [ha', Result.ok.injEq, Prod.mk.injEq] at hev
        exact ⟨hev.2.symm, congrArg some hev.1⟩
    obtain ⟨hH'Eq, havA⟩ := hH'
    subst H'
    have hiso : IsoPreserved H H iso := IsoPreserved.refl H iso
    cases a with
    | lit l =>
      simp only [DeepCtx.bindStepDeep, Except.ok.injEq] at hbind; subst hbind
      simp only [Own.evalArg, Option.some.injEq] at havA; subst v
      have hsub' : ∀ y, (Γ.setImmDun x).isDun y = true → (Γ.setImmDun x).ctx.isUniq y = true := by
        intro y hy
        by_cases hyx : y = x
        · subst y; simp [DeepCtx.setImmDun, Ctx.isUniq, Ctx.setImmUniq, Src.NatSet.insert,
            Src.NatMap.contains, Src.NatMap.get?_insert]
        · simp only [DeepCtx.isDun, DeepCtx.setImmDun, Src.NatSet.insert, Src.NatMap.contains,
            Src.NatMap.get?_insert_ne _ _ hyx] at hy
          simp only [DeepCtx.setImmDun, Ctx.isUniq, Ctx.setImmUniq, Src.NatSet.insert,
            Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx]
          exact st.dunSubUniq y hy
      have hdun' : ∀ y, (Γ.setImmDun x).isDun y = true →
          ∃ u, (ρo.insert x (.lit l)).get? y = some u ∧
            DeepUniqVal F.ctors H external (owned' ++ slotVals) u strictCtor0 := by
        apply st.transportDun (fun y => y ≠ x ∧ Γ.isDun y = true) flat' (IsoPreserved.refl H _) hsub'
        intro y hyd hnim
        have hyne : y ≠ x := fun he => by
          subst y; simp [DeepCtx.setImmDun, Ctx.isImm, Ctx.setImmUniq, Ctx.setImm,
            Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert] at hnim
        have hyd0 : Γ.isDun y = true := by
          simpa [DeepCtx.isDun, DeepCtx.setImmDun, Src.NatSet.insert, Src.NatMap.contains,
            Src.NatMap.get?_insert_ne _ _ hyne] using hyd
        have hnim0 : Γ.ctx.isImm y = false := by
          simpa [DeepCtx.setImmDun, Ctx.isImm, Ctx.setImmUniq, Ctx.setImm, Src.NatSet.insert,
            Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyne] using hnim
        exact Or.inl ⟨⟨hyne, hyd0⟩, hyd0, hnim0, Src.NatMap.get?_insert_ne _ _ hyne⟩
      refine ⟨.lit l, H, owned', hev,
        ⟨flat', st.isoClosed,
         fun k hk y hy => by
           by_cases hyx : y = x
           · subst y; rw [Src.NatMap.get?_insert_self]; intro h; cases h
           · rw [Src.NatMap.get?_insert_ne _ _ hyx]
             apply st.isoNoVar k hk y
             simp only [DeepCtx.setImmDun, Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq,
               Ctx.isPbrw, Ctx.setImmUniq, Ctx.setImm, Src.NatSet.insert, Src.NatMap.contains,
               Src.NatMap.get?_insert_ne _ _ hyx, Src.NatMap.get?_erase, hyx] at hy ⊢
             exact hy,
         st.isoNoSlot, hsub', hdun', st.stack.bind x (.lit l) w hx, st.scope.bind x⟩,
        hreach, hiso⟩
    | erased =>
      simp only [DeepCtx.bindStepDeep, Except.ok.injEq] at hbind; subst hbind
      simp only [Own.evalArg, Option.some.injEq] at havA; subst v
      have hsub' : ∀ y, (Γ.setImmDun x).isDun y = true → (Γ.setImmDun x).ctx.isUniq y = true := by
        intro y hy
        by_cases hyx : y = x
        · subst y; simp [DeepCtx.setImmDun, Ctx.isUniq, Ctx.setImmUniq, Src.NatSet.insert,
            Src.NatMap.contains, Src.NatMap.get?_insert]
        · simp only [DeepCtx.isDun, DeepCtx.setImmDun, Src.NatSet.insert, Src.NatMap.contains,
            Src.NatMap.get?_insert_ne _ _ hyx] at hy
          simp only [DeepCtx.setImmDun, Ctx.isUniq, Ctx.setImmUniq, Src.NatSet.insert,
            Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx]
          exact st.dunSubUniq y hy
      have hdun' : ∀ y, (Γ.setImmDun x).isDun y = true →
          ∃ u, (ρo.insert x .erased).get? y = some u ∧
            DeepUniqVal F.ctors H external (owned' ++ slotVals) u strictCtor0 := by
        apply st.transportDun (fun y => y ≠ x ∧ Γ.isDun y = true) flat' (IsoPreserved.refl H _) hsub'
        intro y hyd hnim
        have hyne : y ≠ x := fun he => by
          subst y; simp [DeepCtx.setImmDun, Ctx.isImm, Ctx.setImmUniq, Ctx.setImm,
            Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert] at hnim
        have hyd0 : Γ.isDun y = true := by
          simpa [DeepCtx.isDun, DeepCtx.setImmDun, Src.NatSet.insert, Src.NatMap.contains,
            Src.NatMap.get?_insert_ne _ _ hyne] using hyd
        have hnim0 : Γ.ctx.isImm y = false := by
          simpa [DeepCtx.setImmDun, Ctx.isImm, Ctx.setImmUniq, Ctx.setImm, Src.NatSet.insert,
            Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyne] using hnim
        exact Or.inl ⟨⟨hyne, hyd0⟩, hyd0, hnim0, Src.NatMap.get?_insert_ne _ _ hyne⟩
      refine ⟨.erased, H, owned', hev,
        ⟨flat', st.isoClosed,
         fun k hk y hy => by
           by_cases hyx : y = x
           · subst y; rw [Src.NatMap.get?_insert_self]; intro h; cases h
           · rw [Src.NatMap.get?_insert_ne _ _ hyx]
             apply st.isoNoVar k hk y
             simp only [DeepCtx.setImmDun, Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq,
               Ctx.isPbrw, Ctx.setImmUniq, Ctx.setImm, Src.NatSet.insert, Src.NatMap.contains,
               Src.NatMap.get?_insert_ne _ _ hyx, Src.NatMap.get?_erase, hyx] at hy ⊢
             exact hy,
         st.isoNoSlot, hsub', hdun', st.stack.bind x .erased w hx, st.scope.bind x⟩,
        hreach, hiso⟩
    | var y =>
      simp only [Own.evalArg] at havA
      simp only [DeepCtx.bindStepDeep] at hbind
      cases hiy : Γ.ctx.isImm y with
      | true =>
        simp only [hiy, ↓reduceIte, Except.ok.injEq] at hbind
        obtain ⟨vy0, hvy0, himmV⟩ := st.flat.immOk y hiy
        have : vy0 = v := Option.some.inj (hvy0.symm.trans havA); subst vy0
        have hsub' : ∀ z, Γ'.isDun z = true → Γ'.ctx.isUniq z = true := by
          intro z hz
          rw [← hbind] at hz ⊢
          cases hdy : Γ.isDun y with
          | true =>
            simp only [hdy, ↓reduceIte] at hz ⊢
            by_cases hzx : z = x
            · subst z; simp [DeepCtx.setImmDun, Ctx.isUniq, Ctx.setImmUniq, Src.NatSet.insert,
                Src.NatMap.contains, Src.NatMap.get?_insert]
            · simp only [DeepCtx.isDun, DeepCtx.setImmDun, Src.NatSet.insert, Src.NatMap.contains,
                Src.NatMap.get?_insert_ne _ _ hzx] at hz
              simp only [DeepCtx.setImmDun, Ctx.isUniq, Ctx.setImmUniq, Src.NatSet.insert,
                Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hzx]
              exact st.dunSubUniq z hz
          | false =>
            simp only [hdy, Bool.false_eq_true, ↓reduceIte] at hz ⊢
            cases huy : Γ.ctx.isUniq y with
            | true =>
              simp only [huy, ↓reduceIte] at hz ⊢
              obtain ⟨hzne, hzd⟩ := natSet_contains_erase.mp hz
              simp only [Ctx.isUniq, Ctx.setImmUniq, Src.NatSet.insert, Src.NatMap.contains,
                Src.NatMap.get?_insert_ne _ _ hzne]
              exact st.dunSubUniq z hzd
            | false =>
              simp only [huy, Bool.false_eq_true, ↓reduceIte] at hz ⊢
              obtain ⟨hzne, hzd⟩ := natSet_contains_erase.mp hz
              simp only [DeepCtx.setImm, Ctx.isUniq, Ctx.setImm, Src.NatMap.contains,
                Src.NatMap.get?_erase, hzne, ↓reduceIte]
              exact st.dunSubUniq z hzd
        have hdun' : ∀ z, Γ'.isDun z = true →
            ∃ u, (ρo.insert x v).get? z = some u ∧
              DeepUniqVal F.ctors H external (owned' ++ slotVals) u strictCtor0 := by
          apply st.transportDun (fun z => z ≠ x ∧ Γ.isDun z = true) flat' (IsoPreserved.refl H _) hsub'
          intro z hzd hnim
          have hzne : z ≠ x := by
            intro he; subst z; rw [← hbind] at hnim
            cases hdy : Γ.isDun y with
            | true =>
              simp only [hdy, ↓reduceIte] at hnim
              simp [DeepCtx.setImmDun, Ctx.isImm, Ctx.setImmUniq, Ctx.setImm,
                Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert] at hnim
            | false =>
              simp only [hdy, Bool.false_eq_true, ↓reduceIte] at hnim
              cases huy : Γ.ctx.isUniq y with
              | true =>
                simp only [huy, ↓reduceIte] at hnim
                simp [Ctx.isImm, Ctx.setImmUniq, Ctx.setImm,
                  Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert] at hnim
              | false =>
                simp only [huy, Bool.false_eq_true, ↓reduceIte] at hnim
                simp [DeepCtx.setImm, Ctx.isImm, Ctx.setImm,
                  Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert] at hnim
          have hzd0 : Γ.isDun z = true := by
            rw [← hbind] at hzd
            cases hdy : Γ.isDun y with
            | true =>
              simp only [hdy, ↓reduceIte] at hzd
              simpa [DeepCtx.isDun, DeepCtx.setImmDun, Src.NatSet.insert, Src.NatMap.contains,
                Src.NatMap.get?_insert_ne _ _ hzne] using hzd
            | false =>
              simp only [hdy, Bool.false_eq_true, ↓reduceIte] at hzd
              cases huy : Γ.ctx.isUniq y with
              | true =>
                simp only [huy, ↓reduceIte, DeepCtx.isDun] at hzd
                exact (natSet_contains_erase.mp hzd).2
              | false =>
                simp only [huy, Bool.false_eq_true, ↓reduceIte, DeepCtx.isDun, DeepCtx.setImm] at hzd
                exact (natSet_contains_erase.mp hzd).2
          have hnim0 : Γ.ctx.isImm z = false := by
            rw [← hbind] at hnim
            cases hdy : Γ.isDun y with
            | true =>
              simp only [hdy, ↓reduceIte] at hnim
              simpa [DeepCtx.setImmDun, Ctx.isImm, Ctx.setImmUniq, Ctx.setImm,
                Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hzne] using hnim
            | false =>
              simp only [hdy, Bool.false_eq_true, ↓reduceIte] at hnim
              cases huy : Γ.ctx.isUniq y with
              | true =>
                simp only [huy, ↓reduceIte] at hnim
                simpa [Ctx.isImm, Ctx.setImmUniq, Ctx.setImm, Src.NatSet.insert,
                  Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hzne] using hnim
              | false =>
                simp only [huy, Bool.false_eq_true, ↓reduceIte] at hnim
                simpa [DeepCtx.setImm, Ctx.isImm, Ctx.setImm, Src.NatSet.insert,
                  Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hzne] using hnim
          exact Or.inl ⟨⟨hzne, hzd0⟩, hzd0, hnim0, Src.NatMap.get?_insert_ne _ _ hzne⟩
        have hrsetEq : Γ'.ctx.rset = Γ.ctx.rset := by
          rw [← hbind]; cases Γ.isDun y <;> cases Γ.ctx.isUniq y <;> rfl
        have hpbrwEq : Γ'.ctx.pbrw = Γ.ctx.pbrw := by
          rw [← hbind]; cases Γ.isDun y <;> cases Γ.ctx.isUniq y <;> rfl
        refine ⟨v, H, owned', hev,
          ⟨flat', st.isoClosed,
           fun k hk z hz => by
             by_cases hzx : z = x
             · subst z; rw [Src.NatMap.get?_insert_self]; intro h; exact himmV k (Option.some.inj h)
             · rw [Src.NatMap.get?_insert_ne _ _ hzx]
               apply st.isoNoVar k hk z
               rw [← hbind] at hz
               cases hdy : Γ.isDun y with
               | true =>
                 simp only [hdy, ↓reduceIte] at hz
                 simp only [DeepCtx.setImmDun, Ctx.avail_eq, Ctx.isImm,
                   Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw, Ctx.setImmUniq, Ctx.setImm,
                   Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hzx,
                   Src.NatMap.get?_erase, hzx] at hz ⊢
                 exact hz
               | false =>
                 simp only [hdy, Bool.false_eq_true, ↓reduceIte] at hz
                 cases huy : Γ.ctx.isUniq y with
                 | true =>
                   simp only [huy, ↓reduceIte] at hz
                   simp only [Ctx.avail_eq, Ctx.isImm,
                     Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw, Ctx.setImmUniq, Ctx.setImm,
                     Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hzx,
                     Src.NatMap.get?_erase, hzx] at hz ⊢
                   exact hz
                 | false =>
                   simp only [huy, Bool.false_eq_true, ↓reduceIte] at hz
                   simp only [DeepCtx.setImm, Ctx.avail_eq,
                     Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw, Ctx.setImm,
                     Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hzx,
                     Src.NatMap.get?_erase, hzx] at hz ⊢
                   exact hz,
           fun k hk s hs => st.isoNoSlot k hk s (by rw [← hrsetEq]; exact hs),
           hsub', hdun',
           by rw [hpbrwEq]; exact st.stack.bind x v w hx,
           st.scope.bind x⟩,
          hreach, hiso⟩
      | false =>
        simp only [hiy, Bool.false_eq_true, ↓reduceIte] at hbind
        cases hpb : (Γ.ctx.tokens y == 0 && Γ.ctx.isPbrw y) with
        | true =>
          simp only [hpb, ↓reduceIte, Except.ok.injEq] at hbind; subst hbind
          have hpby : Γ.ctx.isPbrw y = true := (Bool.and_eq_true _ _).mp hpb |>.2
          have havy : Γ.ctx.avail y = true := by simp [Ctx.avail_eq, hpby]
          have hxNotDun := st.not_isDun_of_fresh hx
          have hsub' : ∀ z, (Γ.setPbrw x).isDun z = true → (Γ.setPbrw x).ctx.isUniq z = true := by
            intro z hz
            exact st.dunSubUniq z hz
          have hdun' : ∀ z, (Γ.setPbrw x).isDun z = true →
              ∃ u, (ρo.insert x v).get? z = some u ∧
                DeepUniqVal F.ctors H external (owned' ++ slotVals) u strictCtor0 := by
            apply st.transportDun (fun z => z ≠ x ∧ Γ.isDun z = true) flat' (IsoPreserved.refl H _) hsub'
            intro z hzd hnim
            have hzd0 : Γ.isDun z = true := hzd
            have hzne : z ≠ x := fun he => by subst he; rw [hxNotDun] at hzd0; cases hzd0
            have hnim0 : Γ.ctx.isImm z = false := by
              simpa [DeepCtx.setPbrw, Ctx.isImm, Ctx.setPbrw, Src.NatMap.contains,
                Src.NatMap.get?_erase, hzne] using hnim
            exact Or.inl ⟨⟨hzne, hzd0⟩, hzd0, hnim0, Src.NatMap.get?_insert_ne _ _ hzne⟩
          refine ⟨v, H, owned', hev,
            ⟨flat', st.isoClosed,
             fun k hk z hz => by
               by_cases hzx : z = x
               · subst z; rw [Src.NatMap.get?_insert_self]
                 intro h; exact st.isoNoVar k hk y havy (Option.some.inj h ▸ havA)
               · rw [Src.NatMap.get?_insert_ne _ _ hzx]
                 apply st.isoNoVar k hk z
                 simp only [DeepCtx.setPbrw, Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq,
                   Ctx.isPbrw, Ctx.setPbrw, Src.NatSet.insert, Src.NatMap.contains,
                   Src.NatMap.get?_insert_ne _ _ hzx] at hz ⊢
                 exact hz,
             st.isoNoSlot, hsub', hdun',
             (st.stack.mono_pbrw (fun z hz => by
               by_cases hzx : z = x
               · subst z; simp [DeepCtx.setPbrw, Ctx.setPbrw, Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert]
               · simp only [DeepCtx.setPbrw, Ctx.setPbrw, Src.NatSet.insert, Src.NatMap.contains,
                   Src.NatMap.get?_insert_ne _ _ hzx]
                 exact hz)).bind x v w hx,
             st.scope.bind x⟩,
            hreach, hiso⟩
        | false =>
          simp only [hpb, Bool.false_eq_true, ↓reduceIte] at hbind
          cases ht : Γ.take y with
          | error _ => simp [ht, bind, Except.bind] at hbind
          | ok Γ₁ =>
            simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hbind
            obtain ⟨Γo, hbind, hΓ'⟩ : ∃ Γo, (if Γ.isDun y && (Γ.ctx.tokens y == 1) then Γ₁.addDunOwn x
                else if Γ.ctx.isUniq y && (Γ.ctx.tokens y == 1) then Γ₁.addUniqOwn x
                else Γ₁.addOwn x 1) = Γo ∧
                Γ' = { Γo with ctx := Γo.ctx.markDun x (Γ.ctx.isDun y && Γ.ctx.tokens y == 1) } :=
              ⟨_, rfl, hbind.symm⟩
            obtain ⟨htc, _, hniT⟩ := DeepCtx.take_ctx ht
            have hwk1 := Ctx.take_weaker htc
            have havy : Γ.ctx.avail y = true := by
              rcases Ctx.take_ok htc with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
              · simp [hiy] at hi
              · simp [Ctx.avail_eq, Ctx.tokens_eq, hn]
            have hsub1 : ∀ z, Γ₁.isDun z = true → Γ₁.ctx.isUniq z = true := by
              intro z hz
              rw [DeepCtx.isDun, hniT hiy] at hz
              obtain ⟨hzne, hzd⟩ := natSet_contains_erase.mp hz
              rcases Ctx.take_ok htc with ⟨hi, _⟩ | ⟨_, _, _, hEq1⟩
              · simp [hiy] at hi
              · rw [hEq1]
                simp only [Ctx.isUniq, Src.NatMap.contains, Src.NatMap.get?_erase, hzne, ↓reduceIte]
                exact st.dunSubUniq z hzd
            have hsubO : ∀ z, Γo.isDun z = true → Γo.ctx.isUniq z = true := by
              intro z hz
              rw [← hbind] at hz ⊢
              cases hwd : (Γ.isDun y && (Γ.ctx.tokens y == 1)) with
              | true =>
                simp only [hwd, ↓reduceIte] at hz ⊢
                by_cases hzx : z = x
                · subst z; simp [DeepCtx.addDunOwn, Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert,
                    Src.NatMap.contains, Src.NatMap.get?_insert]
                · simp only [DeepCtx.isDun, DeepCtx.addDunOwn, Src.NatSet.insert, Src.NatMap.contains,
                    Src.NatMap.get?_insert_ne _ _ hzx] at hz
                  simp only [DeepCtx.addDunOwn, Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert,
                    Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hzx]
                  exact hsub1 z hz
              | false =>
                simp only [hwd, Bool.false_eq_true, ↓reduceIte] at hz ⊢
                cases hwu : (Γ.ctx.isUniq y && (Γ.ctx.tokens y == 1)) with
                | true =>
                  simp only [hwu, ↓reduceIte] at hz ⊢
                  by_cases hzx : z = x
                  · subst z; simp [DeepCtx.addUniqOwn, Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert,
                      Src.NatMap.contains, Src.NatMap.get?_insert]
                  · simp only [DeepCtx.addUniqOwn, Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert,
                      Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hzx]
                    exact hsub1 z hz
                | false =>
                  simp only [hwu, Bool.false_eq_true, ↓reduceIte] at hz ⊢
                  exact hsub1 z hz
            have hsame : SameRefs (owned ++ slotVals) (owned' ++ slotVals) := by
              intro k
              have h1 := st.flat.counts k
              have h2 := flat'.counts k
              omega
            have hsub' : ∀ z, Γ'.isDun z = true → Γ'.ctx.isUniq z = true := by
              subst hΓ'; exact hsubO
            have hdun' : ∀ z, Γ'.isDun z = true →
                ∃ u, (ρo.insert x v).get? z = some u ∧
                  DeepUniqVal F.ctors H external (owned' ++ slotVals) u strictCtor0 := by
              apply st.transportDun (fun z => z ≠ x ∧ Γ.isDun z = true) flat' (IsoPreserved.refl H _) hsub'
              intro z hzd hnim
              replace hzd : Γo.isDun z = true := by subst hΓ'; exact hzd
              replace hnim : Γo.ctx.isImm z = false := by subst hΓ'; exact hnim
              by_cases hzx : z = x
              · subst z
                right
                refine ⟨v, Src.NatMap.get?_insert_self .., ?_⟩
                rw [← hbind] at hzd
                cases hwd : (Γ.isDun y && (Γ.ctx.tokens y == 1)) with
                | true =>
                  have hdy : Γ.isDun y = true := (Bool.and_eq_true _ _).mp hwd |>.1
                  obtain ⟨v', hv', hdY⟩ := st.dunOk y hdy
                  have : v' = v := Option.some.inj (hv'.symm.trans havA); subst v'
                  exact ⟨hdY.1.sameRefs hsame, hdY.2⟩
                | false =>
                  have hx1 : Γ₁.isDun x = true := by
                    simp only [hwd, Bool.false_eq_true, ↓reduceIte] at hzd
                    cases hwu : (Γ.ctx.isUniq y && (Γ.ctx.tokens y == 1)) with
                    | true => simp only [hwu, ↓reduceIte, DeepCtx.addUniqOwn] at hzd; exact hzd
                    | false => simp only [hwu, Bool.false_eq_true, ↓reduceIte, DeepCtx.addOwn] at hzd; exact hzd
                  rw [DeepCtx.isDun, hniT hiy] at hx1
                  have hkX : Γ.ctx.known x = true := by
                    have hu0 := st.dunSubUniq x (natSet_contains_erase.mp hx1).2
                    obtain ⟨hmeta, _, _, _⟩ := st.flat.uniqOk x hu0
                    cases hi : Γ.ctx.isImm x with
                    | true => simp [Ctx.known_eq, hi]
                    | false =>
                      have ht1 := (hmeta hi).1
                      simp only [Ctx.known_eq, Ctx.tokens_eq] at ht1 ⊢
                      cases ho : Γ.ctx.own.get? x with
                      | none => simp [ho] at ht1
                      | some _ => simp [Src.NatMap.contains, ho]
                  exact absurd (st.flat.known x hkX) hx
              · left
                have hz1 : Γ₁.isDun z = true := by
                  rw [← hbind] at hzd
                  cases hwd : (Γ.isDun y && (Γ.ctx.tokens y == 1)) with
                  | true =>
                    simp only [hwd, ↓reduceIte] at hzd
                    simpa [DeepCtx.isDun, DeepCtx.addDunOwn, Src.NatSet.insert,
                      Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hzx] using hzd
                  | false =>
                    simp only [hwd, Bool.false_eq_true, ↓reduceIte] at hzd
                    cases hwu : (Γ.ctx.isUniq y && (Γ.ctx.tokens y == 1)) with
                    | true => simp only [hwu, ↓reduceIte, DeepCtx.addUniqOwn] at hzd; exact hzd
                    | false => simp only [hwu, Bool.false_eq_true, ↓reduceIte, DeepCtx.addOwn] at hzd; exact hzd
                rw [DeepCtx.isDun, hniT hiy] at hz1
                have hzd0 := (natSet_contains_erase.mp hz1).2
                have hnim0 : Γ.ctx.isImm z = false := by
                  rw [← hbind] at hnim
                  have h1 : Γ₁.ctx.isImm z = false := by
                    cases hwd : (Γ.isDun y && (Γ.ctx.tokens y == 1)) with
                    | true => simp only [hwd, ↓reduceIte] at hnim; exact hnim
                    | false =>
                      simp only [hwd, Bool.false_eq_true, ↓reduceIte] at hnim
                      cases hwu : (Γ.ctx.isUniq y && (Γ.ctx.tokens y == 1)) with
                      | true => simp only [hwu, ↓reduceIte] at hnim; exact hnim
                      | false => simp only [hwu, Bool.false_eq_true, ↓reduceIte] at hnim; exact hnim
                  exact (hwk1.isImm z).symm.trans h1
                exact ⟨⟨hzx, hzd0⟩, hzd0, hnim0, Src.NatMap.get?_insert_ne _ _ hzx⟩
            have hrsetEq : Γ'.ctx.rset = Γ.ctx.rset := by
              rw [hΓ']; show Γo.ctx.rset = Γ.ctx.rset; rw [← hbind]
              cases (Γ.isDun y && (Γ.ctx.tokens y == 1)) <;>
                (try cases (Γ.ctx.isUniq y && (Γ.ctx.tokens y == 1))) <;> exact hwk1.rset
            have hpbrwEq : Γ'.ctx.pbrw = Γ.ctx.pbrw := by
              rw [hΓ']; show Γo.ctx.pbrw = Γ.ctx.pbrw; rw [← hbind]
              cases (Γ.isDun y && (Γ.ctx.tokens y == 1)) <;>
                (try cases (Γ.ctx.isUniq y && (Γ.ctx.tokens y == 1))) <;> exact hwk1.pbrw
            refine ⟨v, H, owned', hev,
              ⟨flat', st.isoClosed,
               fun k hk z hz => by
                 by_cases hzx : z = x
                 · subst z; rw [Src.NatMap.get?_insert_self]
                   intro h; exact st.isoNoVar k hk y havy (Option.some.inj h ▸ havA)
                 · rw [Src.NatMap.get?_insert_ne _ _ hzx]
                   apply st.isoNoVar k hk z
                   apply hwk1.avail
                   simp only [hΓ', Ctx.avail_markDun] at hz
                   rw [← hbind] at hz
                   cases hwd : (Γ.isDun y && (Γ.ctx.tokens y == 1)) with
                   | true =>
                     simp only [hwd, ↓reduceIte] at hz
                     simp only [DeepCtx.addDunOwn, Ctx.avail_eq, Ctx.isImm,
                       Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw, Ctx.addUniqOwn, Ctx.addOwn,
                       Src.NatMap.get?_insert_ne _ _ hzx] at hz ⊢
                     exact hz
                   | false =>
                     simp only [hwd, Bool.false_eq_true, ↓reduceIte] at hz
                     cases hwu : (Γ.ctx.isUniq y && (Γ.ctx.tokens y == 1)) with
                     | true =>
                       simp only [hwu, ↓reduceIte] at hz
                       simp only [DeepCtx.addUniqOwn,
                         Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw,
                         Ctx.addUniqOwn, Ctx.addOwn, Src.NatMap.get?_insert_ne _ _ hzx] at hz ⊢
                       exact hz
                     | false =>
                       simp only [hwu, Bool.false_eq_true, ↓reduceIte] at hz
                       simp only [DeepCtx.addOwn,
                         Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw,
                         Ctx.addOwn, Src.NatMap.get?_insert_ne _ _ hzx] at hz ⊢
                       exact hz,
               fun k hk s hs => st.isoNoSlot k hk s (by rw [← hrsetEq]; exact hs),
               hsub', hdun',
               by rw [hpbrwEq]; exact st.stack.bind x v w hx,
               st.scope.bind x⟩,
              hreach, hiso⟩
  | ctor c args =>
    simp only [DeepCtx.bindStepDeep] at hbind
    cases har : (c.arity == 0) with
    | true =>
      simp only [har, ↓reduceIte, Except.ok.injEq] at hbind
      have hflC : c.fieldless = true := by
        simp only [Fir.CtorInfo.fieldless]; exact har
      have hH' : v = .ctor0 c ∧ H' = H := by
        rw [evalRhs_of_not_prim _ _ _ (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)] at hev
        simp only [Own.evalRhs] at hev
        cases hvs : Own.evalArgs ρo args with
        | none => simp [hvs] at hev
        | some vs =>
          simp only [hvs, hflC, ↓reduceIte] at hev
          split at hev
          · simp only [Result.ok.injEq, Prod.mk.injEq] at hev; exact ⟨hev.1.symm, hev.2.symm⟩
          · cases hev
      obtain ⟨rfl, hH'Eq⟩ := hH'
      subst H'
      have hiso : IsoPreserved H H iso := IsoPreserved.refl H iso
      have hsub' : ∀ y, Γ'.isDun y = true → Γ'.ctx.isUniq y = true := by
        intro y hy
        rw [← hbind] at hy ⊢
        cases hcv : ctor0Valid F.ctors c with
        | true =>
          simp only [hcv, ↓reduceIte, DeepCtx.isDun, DeepCtx.setImmDun, Ctx.isUniq, Ctx.setImmUniq,
            Src.NatSet.insert, Src.NatMap.contains] at hy ⊢
          by_cases hyx : y = x
          · subst y; simp [Src.NatMap.get?_insert]
          · rw [Src.NatMap.get?_insert_ne _ _ hyx] at hy ⊢; exact st.dunSubUniq y hy
        | false =>
          simp only [hcv, Bool.false_eq_true, ↓reduceIte, DeepCtx.isDun, DeepCtx.setImm,
            Ctx.isUniq, Ctx.setImm, Src.NatMap.contains] at hy ⊢
          obtain ⟨hyne, hyd0⟩ := natSet_contains_erase.mp hy
          rw [Src.NatMap.get?_erase, ite_eq_right hyne]; exact st.dunSubUniq y hyd0
      have hdun' : ∀ y, Γ'.isDun y = true →
          ∃ u, (ρo.insert x (.ctor0 c)).get? y = some u ∧
            DeepUniqVal F.ctors H external (owned' ++ slotVals) u strictCtor0 := by
        apply st.transportDun (fun y => y ≠ x ∧ Γ.isDun y = true) flat' (IsoPreserved.refl H _) hsub'
        intro y hyd hnim
        have hyne : y ≠ x := fun he => by
          subst y; rw [← hbind] at hnim
          cases hcv : ctor0Valid F.ctors c <;>
            simp [hcv, DeepCtx.setImmDun, DeepCtx.setImm, Ctx.isImm, Ctx.setImmUniq, Ctx.setImm,
              Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert] at hnim
        have hyd0 : Γ.isDun y = true := by
          rw [← hbind] at hyd
          cases hcv : ctor0Valid F.ctors c with
          | true =>
            simpa [hcv, DeepCtx.isDun, DeepCtx.setImmDun, Src.NatSet.insert, Src.NatMap.contains,
              Src.NatMap.get?_insert_ne _ _ hyne] using hyd
          | false =>
            simp only [hcv, Bool.false_eq_true, ↓reduceIte, DeepCtx.isDun, DeepCtx.setImm] at hyd
            exact (natSet_contains_erase.mp hyd).2
        have hnim0 : Γ.ctx.isImm y = false := by
          rw [← hbind] at hnim
          cases hcv : ctor0Valid F.ctors c with
          | true =>
            simpa [hcv, DeepCtx.setImmDun, Ctx.isImm, Ctx.setImmUniq, Ctx.setImm,
              Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyne] using hnim
          | false =>
            simpa [hcv, DeepCtx.setImm, Ctx.isImm, Ctx.setImm, Src.NatSet.insert,
              Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyne] using hnim
        exact Or.inl ⟨⟨hyne, hyd0⟩, hyd0, hnim0, Src.NatMap.get?_insert_ne _ _ hyne⟩
      have hrsetEq : Γ'.ctx.rset = Γ.ctx.rset := by rw [← hbind]; cases ctor0Valid F.ctors c <;> rfl
      have hpbrwEq : Γ'.ctx.pbrw = Γ.ctx.pbrw := by rw [← hbind]; cases ctor0Valid F.ctors c <;> rfl
      refine ⟨.ctor0 c, H, owned', hev,
        ⟨flat', st.isoClosed,
         fun k hk y hy => by
           by_cases hyx : y = x
           · subst y; rw [Src.NatMap.get?_insert_self]; intro h; cases h
           · rw [Src.NatMap.get?_insert_ne _ _ hyx]
             apply st.isoNoVar k hk y
             rw [← hbind] at hy
             cases hcv : ctor0Valid F.ctors c with
             | true =>
               simp only [hcv, ↓reduceIte, DeepCtx.setImmDun, Ctx.avail_eq, Ctx.isImm,
                 Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw, Ctx.setImmUniq, Ctx.setImm,
                 Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx,
                 Src.NatMap.get?_erase, hyx] at hy ⊢
               exact hy
             | false =>
               simp only [hcv, Bool.false_eq_true, ↓reduceIte, DeepCtx.setImm, Ctx.avail_eq,
                 Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw, Ctx.setImm,
                 Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx,
                 Src.NatMap.get?_erase, hyx] at hy ⊢
               exact hy,
         fun k hk s hs => st.isoNoSlot k hk s (by rw [← hrsetEq]; exact hs),
         hsub', hdun',
         by rw [hpbrwEq]; exact st.stack.bind x (.ctor0 c) w hx,
         st.scope.bind x⟩,
        hreach, hiso⟩
    | false =>
      simp only [har, Bool.false_eq_true, ↓reduceIte] at hbind
      cases ht : Γ.takeArgsCheckDun args with
      | error _ => simp [ht, bind, Except.bind] at hbind
      | ok p =>
        obtain ⟨Γ₁, allDun⟩ := p
        simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hbind
        obtain ⟨htc, hsub1⟩ := DeepCtx.takeArgsCheckDun_ctx ht
        have hwk1 := Ctx.takeArgs_weaker htc
        have hctxEq' : Γ'.ctx = (Γ₁.ctx.addUniqOwn x).markDun x (Γ.ctx.allDun args) := by
          rw [← hbind]
        have hflF : c.fieldless = false := by
          simp only [Fir.CtorInfo.fieldless]; exact har
        have hAlloc : ∃ vs, Own.evalArgs ρo args = some vs ∧
            (v, H') = H.alloc .rc { ctor := c, fields := vs } := by
          rw [evalRhs_of_not_prim _ _ _ (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)] at hev
          simp only [Own.evalRhs] at hev
          cases hvs : Own.evalArgs ρo args with
          | none => simp [hvs] at hev
          | some vs =>
            simp only [hvs, hflF, Bool.false_eq_true, ↓reduceIte] at hev
            split at hev
            · exact ⟨vs, rfl, (Result.ok.inj hev).symm⟩
            · cases hev
        obtain ⟨vs, hvs, hEqAlloc⟩ := hAlloc
        have hvEq : v = (H.alloc .rc { ctor := c, fields := vs }).1 := (Prod.mk.inj hEqAlloc).1
        have hHEq : H' = (H.alloc .rc { ctor := c, fields := vs }).2 := (Prod.mk.inj hEqAlloc).2
        subst hvEq; subst hHEq
        let keepDun : Var → Prop := fun y => Γ₁.isDun y = true
        have hvsAvoid : ∀ k, st.localIso keepDun k → refsIn k vs = 0 := by
          intro k hk
          apply refsIn_zero_of_avoid
          intro u hu hEq; subst hEq
          obtain ⟨a, hma, ha⟩ := evalArgs_mem_arg_rhs hvs (.loc k) hu
          cases a with
          | lit _ | erased => simp [Own.evalArg] at ha
          | var y0 =>
            obtain ⟨havY0, hniY0⟩ := takeArgsCheckDun_arg_prop' ht y0 hma
            rcases hk with hp | ⟨s, cls, u', hrs, hsl⟩ | ⟨y, vy, hky, hyd, hni, hvy, hrk⟩
            · exact st.isoNoVar k hp y0 havY0 ha
            · exact st.avail_avoid_slot hrs hsl y0 havY0 ha
            · cases hiy0 : Γ.ctx.isImm y0 with
              | true =>
                obtain ⟨u', hu', himm⟩ := st.flat.immOk y0 hiy0
                have : u' = .loc k := Option.some.inj (hu'.symm.trans ha); subst u'
                exact himm k rfl
              | false =>
                obtain ⟨htok0, hbdF⟩ := hniY0 hiy0
                have hneYY0 : y ≠ y0 := fun he => by subst he; rw [hky] at hbdF; cases hbdF
                exact st.tok_avoid_dun hneYY0 htok0 ha hyd hni hvy k hrk rfl
        obtain ⟨hpA, _⟩ := IsoPreserved.alloc (st.localIso_closed keepDun) (b := { ctor := c, fields := vs }) hvsAvoid
        obtain ⟨_, hcl0'⟩ := IsoPreserved.alloc st.isoClosed (b := { ctor := c, fields := vs })
          (fun k hk => hvsAvoid k (Or.inl hk))
        have hiso : IsoPreserved H _ iso := hpA.mono (fun _ h => Or.inl h)
        have hsub1U := takeArgsCheckDun_dunSubUniq' st.dunSubUniq ht
        have hsub' : ∀ y, Γ'.isDun y = true → Γ'.ctx.isUniq y = true := by
          intro y hy
          rw [hctxEq']
          by_cases hyx : y = x
          · subst y; simp [Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert]
          · have hy1 : Γ₁.isDun y = true := by
              rw [← hbind] at hy
              cases had : allDun with
              | true =>
                simpa [had, DeepCtx.isDun, DeepCtx.addDunOwn, Src.NatSet.insert,
                  Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx] using hy
              | false => simp only [had, Bool.false_eq_true, ↓reduceIte, DeepCtx.addUniqOwn] at hy; exact hy
            simp only [Ctx.isUniq, Ctx.uniq_markDun, Ctx.addUniqOwn, Src.NatSet.insert, Src.NatMap.contains,
              Src.NatMap.get?_insert_ne _ _ hyx]
            exact hsub1U y hy1
        have hdun' : ∀ y, Γ'.isDun y = true →
            ∃ u, (ρo.insert x (H.alloc .rc { ctor := c, fields := vs }).1).get? y = some u ∧
              DeepUniqVal F.ctors (H.alloc .rc { ctor := c, fields := vs }).2 external (owned' ++ slotVals) u strictCtor0 := by
          apply st.transportDun keepDun flat' hpA hsub'
          intro y hyd hnim
          by_cases hyx : y = x
          · subst y
            right
            refine ⟨(H.alloc .rc { ctor := c, fields := vs }).1, Src.NatMap.get?_insert_self .., ?_⟩
            cases had : allDun with
            | false =>
              rw [← hbind] at hyd
              simp only [had, Bool.false_eq_true, ↓reduceIte, DeepCtx.addUniqOwn] at hyd
              have hkX : Γ.ctx.known x = true := by
                have hu0 := st.dunSubUniq x (hsub1 x hyd)
                obtain ⟨hmeta, _, _, _⟩ := st.flat.uniqOk x hu0
                cases hi : Γ.ctx.isImm x with
                | true => simp [Ctx.known_eq, hi]
                | false =>
                  have ht1 := (hmeta hi).1
                  simp only [Ctx.known_eq, Ctx.tokens_eq] at ht1 ⊢
                  cases ho : Γ.ctx.own.get? x with
                  | none => simp [ho] at ht1
                  | some _ => simp [Src.NatMap.contains, ho]
              exact absurd (st.flat.known x hkX) hx
            | true =>
              have huX : Γ'.ctx.isUniq x = true := by
                rw [hctxEq']; simp [Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert]
              obtain ⟨_, v', hv', hvu'⟩ := flat'.uniqOk x huX
              rw [Src.NatMap.get?_insert_self] at hv'
              have : v' = (H.alloc .rc { ctor := c, fields := vs }).1 := (Option.some.inj hv').symm; subst v'
              apply DeepUniqVal.of_alloc_fields hvu'
              have hvsDun := takeArgsCheckDun_deepUniq st.dunOk hvs ht had
              intro u hu
              have hdu := hvsDun u hu
              exact ⟨(fun c' he => by subst he; exact hdu.1), hdu.2⟩
          · left
            have hy1 : Γ₁.isDun y = true := by
              rw [← hbind] at hyd
              cases had : allDun with
              | true =>
                simpa [had, DeepCtx.isDun, DeepCtx.addDunOwn, Src.NatSet.insert,
                  Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx] using hyd
              | false => simp only [had, Bool.false_eq_true, ↓reduceIte, DeepCtx.addUniqOwn] at hyd; exact hyd
            have hnim0 : Γ.ctx.isImm y = false := by
              rw [hctxEq'] at hnim; exact (hwk1.isImm y).symm.trans hnim
            exact ⟨hy1, hsub1 y hy1, hnim0, Src.NatMap.get?_insert_ne _ _ hyx⟩
        refine ⟨(H.alloc .rc { ctor := c, fields := vs }).1, (H.alloc .rc { ctor := c, fields := vs }).2, owned', hev,
          ⟨flat', hcl0',
           fun k hk y hy => by
             by_cases hyx : y = x
             · subst y; rw [Src.NatMap.get?_insert_self]
               intro hEq
               have h1 := Option.some.inj hEq
               simp only [Heap.alloc, RVal.loc.injEq] at h1
               have hlt := st.isoClosed.1 k hk; simp only [Heap.size] at hlt; omega
             · rw [Src.NatMap.get?_insert_ne _ _ hyx]
               apply st.isoNoVar k hk y
               apply hwk1.avail
               rw [hctxEq'] at hy
               simp only [Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw,
                 Ctx.markDun, Ctx.addUniqOwn, Ctx.addOwn, Src.NatMap.get?_insert_ne _ _ hyx] at hy ⊢
               exact hy,
           fun k hk s hs => st.isoNoSlot k hk s (by rw [hctxEq'] at hs; simpa [Src.NatMap.contains, hwk1.rset] using hs),
           hsub', hdun',
           by rw [hctxEq']; simp only [Ctx.markDun, Ctx.addUniqOwn, Ctx.addOwn, hwk1.pbrw]
              exact st.stack.bind x (H.alloc .rc { ctor := c, fields := vs }).1 w hx,
           st.scope.bind x⟩,
          hreach, hiso⟩
  | proj y key idx =>
    simp only [DeepCtx.bindStepDeep] at hbind
    cases hneed : Γ.ctx.need y "projected" with
    | error _ => simp [hneed, bind, Except.bind] at hbind
    | ok u =>
      cases u
      simp only [hneed, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hbind
      have havy : Γ.ctx.avail y = true := Ctx.need_avail hneed
      have hProj : H' = H ∧ ∃ vy fs, ρo.get? y = some vy ∧ vy.asCtor F.known H = some (key, fs) ∧
          fs[idx]? = some v := by
        rw [evalRhs_proj_of_not_succ _ _ _ (hsp' y key idx rfl)] at hev
        simp only [Own.evalRhs] at hev
        cases hvy : ρo.get? y with
        | none => simp [hvy] at hev
        | some vy =>
          simp only [hvy] at hev
          cases hac : vy.asCtor F.known H with
          | none => simp [hac] at hev
          | some p =>
            obtain ⟨key', fs⟩ := p
            simp only [hac] at hev
            split at hev
            · next hkeyEq =>
              subst hkeyEq
              cases hget : fs[idx]? with
              | none => simp [hget, Result.ofOption, Result.map, Result.bind] at hev
              | some u' =>
                simp only [hget, Result.ofOption, Result.map, Result.bind_ok,
                  Result.ok.injEq, Prod.mk.injEq] at hev
                exact ⟨hev.2.symm, vy, fs, rfl, hac, hget.trans (congrArg some hev.1)⟩
            · cases hev
      obtain ⟨hH'Eq, vy, fs, hvy, hac, hget⟩ := hProj
      subst H'
      have hiso : IsoPreserved H H iso := IsoPreserved.refl H iso
      have hvAvoid : ∀ k, iso k → v ≠ .loc k :=
        asCtor_field_avoid_iso st.isoClosed (fun k hk hEq => st.isoNoVar k hk y havy (hEq ▸ hvy))
          hac (List.mem_of_getElem? hget)
      have hxNotDun := st.not_isDun_of_fresh hx
      have hsub' : ∀ z, Γ'.isDun z = true → Γ'.ctx.isUniq z = true := by
        intro z hz
        rw [← hbind] at hz ⊢
        cases hiy : Γ.ctx.isImm y with
        | true =>
          simp only [hiy, ↓reduceIte] at hz ⊢
          by_cases hzx : z = x
          · subst z; simp [DeepCtx.setProj, DeepCtx.setImmDun, Ctx.isUniq, Ctx.setProj,
              Ctx.setImmUniq, Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert]
          · simp only [DeepCtx.isDun, DeepCtx.setProj, DeepCtx.setImmDun, Src.NatSet.insert,
              Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hzx] at hz
            simp only [DeepCtx.setProj, DeepCtx.setImmDun, Ctx.isUniq, Ctx.setProj, Ctx.setImmUniq,
              Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hzx]
            exact st.dunSubUniq z hz
        | false =>
          simp only [hiy, Bool.false_eq_true, ↓reduceIte] at hz ⊢
          cases hpb : Γ.ctx.isPbrw y with
          | true =>
            simp only [hpb, ↓reduceIte] at hz ⊢
            exact st.dunSubUniq z hz
          | false =>
            simp only [hpb, Bool.false_eq_true, ↓reduceIte] at hz ⊢
            exact st.dunSubUniq z hz
      have hdun' : ∀ z, Γ'.isDun z = true →
          ∃ u, (ρo.insert x v).get? z = some u ∧
            DeepUniqVal F.ctors H external (owned' ++ slotVals) u strictCtor0 := by
        apply st.transportDun (fun z => z ≠ x ∧ Γ.isDun z = true) flat' (IsoPreserved.refl H _) hsub'
        intro z hzd hnim
        have hzne : z ≠ x := by
          intro he; subst z; rw [← hbind] at hzd hnim
          cases hiy : Γ.ctx.isImm y with
          | true =>
            simp only [hiy, ↓reduceIte] at hnim
            simp [DeepCtx.setProj, DeepCtx.setImmDun, Ctx.isImm, Ctx.setProj, Ctx.setImmUniq,
              Ctx.setImm, Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert] at hnim
          | false =>
            simp only [hiy, Bool.false_eq_true, ↓reduceIte] at hzd
            cases hpb : Γ.ctx.isPbrw y with
            | true =>
              simp only [hpb, ↓reduceIte] at hzd
              have hzd0 : Γ.isDun x = true := hzd
              rw [hxNotDun] at hzd0; cases hzd0
            | false =>
              simp only [hpb, Bool.false_eq_true, ↓reduceIte] at hzd
              have hzd0 : Γ.isDun x = true := hzd
              rw [hxNotDun] at hzd0; cases hzd0
        have hzd0 : Γ.isDun z = true := by
          rw [← hbind] at hzd
          cases hiy : Γ.ctx.isImm y with
          | true =>
            simp only [hiy, ↓reduceIte] at hzd
            simpa [DeepCtx.isDun, DeepCtx.setProj, DeepCtx.setImmDun, Src.NatSet.insert,
              Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hzne] using hzd
          | false =>
            simp only [hiy, Bool.false_eq_true, ↓reduceIte] at hzd
            cases hpb : Γ.ctx.isPbrw y with
            | true => simp only [hpb, ↓reduceIte] at hzd; exact hzd
            | false => simp only [hpb, Bool.false_eq_true, ↓reduceIte] at hzd; exact hzd
        have hnim0 : Γ.ctx.isImm z = false := by
          rw [← hbind] at hnim
          cases hiy : Γ.ctx.isImm y with
          | true =>
            simp only [hiy, ↓reduceIte] at hnim
            simpa [DeepCtx.setProj, DeepCtx.setImmDun, Ctx.isImm, Ctx.setProj, Ctx.setImmUniq,
              Ctx.setImm, Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hzne] using hnim
          | false =>
            simp only [hiy, Bool.false_eq_true, ↓reduceIte] at hnim
            cases hpb : Γ.ctx.isPbrw y with
            | true =>
              simp only [hpb, ↓reduceIte] at hnim
              simpa [DeepCtx.setProj, DeepCtx.setPbrw, Ctx.isImm, Ctx.setProj, Ctx.setPbrw,
                Src.NatMap.contains, Src.NatMap.get?_erase, hzne] using hnim
            | false =>
              simp only [hpb, Bool.false_eq_true, ↓reduceIte] at hnim
              simpa [DeepCtx.setProj, DeepCtx.setBorrow, Ctx.isImm, Ctx.setProj, Ctx.setBorrow,
                Src.NatMap.contains, Src.NatMap.get?_erase, hzne] using hnim
        exact Or.inl ⟨⟨hzne, hzd0⟩, hzd0, hnim0, Src.NatMap.get?_insert_ne _ _ hzne⟩
      have hrsetEq : Γ'.ctx.rset = Γ.ctx.rset := by
        rw [← hbind]; cases Γ.ctx.isImm y <;> (try cases Γ.ctx.isPbrw y) <;> rfl
      have hpbrwSub : ∀ z, Γ.ctx.pbrw.contains z = true → Γ'.ctx.pbrw.contains z = true := by
        intro z hz
        rw [← hbind]
        cases hiy : Γ.ctx.isImm y with
        | true => exact hz
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hpb : Γ.ctx.isPbrw y with
          | true =>
            simp only [↓reduceIte]
            by_cases hzx : z = x
            · subst z; simp [DeepCtx.setProj, DeepCtx.setPbrw, Ctx.setProj, Ctx.setPbrw,
                Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert]
            · simp only [DeepCtx.setProj, DeepCtx.setPbrw,
                Ctx.setProj, Ctx.setPbrw, Src.NatSet.insert, Src.NatMap.contains,
                Src.NatMap.get?_insert_ne _ _ hzx]
              exact hz
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hz
      refine ⟨v, H, owned', hev,
        ⟨flat', st.isoClosed,
         fun k hk z hz => by
           by_cases hzx : z = x
           · subst z; rw [Src.NatMap.get?_insert_self]
             intro h; exact hvAvoid k hk (Option.some.inj h)
           · rw [Src.NatMap.get?_insert_ne _ _ hzx]
             apply st.isoNoVar k hk z
             rw [← hbind] at hz
             cases hiy : Γ.ctx.isImm y with
             | true =>
               simp only [hiy, ↓reduceIte] at hz
               simp only [DeepCtx.setProj, DeepCtx.setImmDun, Ctx.avail_eq,
                 Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw, Ctx.setProj, Ctx.setImmUniq,
                 Ctx.setImm, Src.NatSet.insert, Src.NatMap.contains,
                 Src.NatMap.get?_insert_ne _ _ hzx, Src.NatMap.get?_erase, hzx] at hz ⊢
               exact hz
             | false =>
               simp only [hiy, Bool.false_eq_true, ↓reduceIte] at hz
               cases hpb : Γ.ctx.isPbrw y with
               | true =>
                 simp only [hpb, ↓reduceIte] at hz
                 simp only [DeepCtx.setProj, DeepCtx.setPbrw,
                   Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw, Ctx.setProj,
                   Ctx.setPbrw, Src.NatSet.insert, Src.NatMap.contains,
                   Src.NatMap.get?_insert_ne _ _ hzx] at hz ⊢
                 exact hz
               | false =>
                 simp only [hpb, Bool.false_eq_true, ↓reduceIte] at hz
                 simp only [DeepCtx.setProj, DeepCtx.setBorrow, Ctx.avail_eq, Ctx.isImm,
                   Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw, Ctx.setProj, Ctx.setBorrow,
                   Src.NatMap.get?_insert_ne _ _ hzx] at hz ⊢
                 exact hz,
         fun k hk s hs => st.isoNoSlot k hk s (by rw [← hrsetEq]; exact hs),
         hsub', hdun',
         (st.stack.mono_pbrw hpbrwSub).bind x v w hx,
         st.scope.bind x⟩,
        hreach, hiso⟩
  | prim op args =>
    have hnotArr : op.isArr = false := ha
    have hnotArrEq : ∀ aop, op ≠ .arr aop := fun aop he => by subst he; simp [Lam.Prim.isArr] at hnotArr
    -- Invert `evalRhs` on non-array `prim`: either `H' = H` and `ImmVal v`, or `(v, H') = H.alloc .rc (Own.natBody n)`.
    have hPrimHeap : (H' = H ∧ ImmVal v) ∨ ∃ n, (v, H') = H.alloc .rc (Own.natBody n) := by
      cases nc with
      | false =>
        left
        rw [evalRhs_prim_false _ _ _ hnotArr] at hev
        simp only [Own.evalRhs] at hev
        cases hvs : Own.evalArgs ρo args with
        | none => simp [hvs] at hev
        | some vs =>
          simp only [hvs, Result.map] at hev
          cases hpr : Own.primResult { ctors := F.ctors, known := F.known } op vs with
          | ok v0 =>
            simp only [hpr, Result.bind_ok, Result.ok.injEq, Prod.mk.injEq] at hev
            obtain ⟨rfl, rfl⟩ := hev
            refine ⟨rfl, ?_⟩
            unfold Own.primResult at hpr
            cases hvs' : Own.natArgs vs with
            | none => simp [hvs'] at hpr
            | some ns =>
              simp only [hvs'] at hpr
              cases hsem : op.sem ns with
              | none => simp [hsem] at hpr
              | some res =>
                simp only [hsem] at hpr
                cases res with
                | nat _ => simp only [Result.ok.injEq] at hpr; subst hpr; intro _ h; cases h
                | bool b =>
                  cases hpin : (if b then F.known.boolTrue else F.known.boolFalse) with
                  | none => simp [hpin] at hpr
                  | some c =>
                    simp only [hpin] at hpr
                    unfold Own.ctor0Of at hpr
                    cases hok : Fir.CtorInfo.ofKey F.ctors c with
                    | none => simp [hok, Result.ofOption] at hpr
                    | some info =>
                      simp only [hok] at hpr
                      cases hfl : info.fieldless with
                      | false => simp [hfl, Result.ofOption] at hpr
                      | true =>
                        simp only [hfl, ↓reduceIte, Result.ofOption, Result.ok.injEq] at hpr
                        subst hpr; intro _ h; cases h
          | timeout | trap | stuck | resource _ => simp [hpr, Result.bind] at hev
      | true =>
        rw [evalRhs_prim_true _ _ _ hnotArr] at hev
        cases hvs : Own.evalArgs ρo args with
        | none => simp [hvs, Result.ofOption, Result.bind] at hev
        | some vs =>
          simp only [hvs, Result.ofOption, Result.bind_ok, evalPrim] at hev
          cases hns' : natArgsIn H vs with
          | none => simp [hns'] at hev
          | some ns =>
            simp only [hns'] at hev
            cases hsem : op.sem ns with
            | none => simp [hsem] at hev
            | some res =>
              simp only [hsem] at hev
              cases res with
              | nat n =>
                cases hw' : scalarImmResult op with
                | true =>
                  simp only [hw', ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hev
                  obtain ⟨rfl, rfl⟩ := hev
                  exact Or.inl ⟨rfl, fun _ h => by cases h⟩
                | false =>
                  simp only [hw', Bool.false_eq_true, ↓reduceIte, placeNat] at hev
                  split at hev
                  · simp only [Result.ok.injEq, Prod.mk.injEq] at hev
                    obtain ⟨rfl, rfl⟩ := hev
                    exact Or.inl ⟨rfl, fun _ h => by cases h⟩
                  · exact Or.inr ⟨n, (Result.ok.inj hev).symm⟩
              | bool b =>
                cases hpin : (if b then F.known.boolTrue else F.known.boolFalse) with
                | none => simp [hpin] at hev
                | some c =>
                  simp only [hpin] at hev
                  unfold Own.ctor0Of at hev
                  cases hok : Fir.CtorInfo.ofKey F.ctors c with
                  | none => simp [hok, Result.map, Result.bind] at hev
                  | some info =>
                    simp only [hok] at hev
                    cases hfl : info.fieldless with
                    | false => simp [hfl, Result.map, Result.bind] at hev
                    | true =>
                      simp only [hfl, ↓reduceIte, Result.map, Result.bind_ok,
                        Result.ok.injEq, Prod.mk.injEq] at hev
                      obtain ⟨rfl, rfl⟩ := hev
                      exact Or.inl ⟨rfl, fun _ h => by cases h⟩
    -- Invert `bindStepDeep` on non-array `prim`: `primStepDeep` with `lamSig op args.length nc`
    simp only [DeepCtx.bindStepDeep] at hbind
    obtain ⟨_, Γ₁, allCD, _, htcD, _, hEq'⟩ := DeepCtx.primStepDeep_ctx hbind
    have hsigEq : primSig F.ctors op args.length nc = lamSig op args.length nc := by
      unfold primSig
      split
      · exact absurd rfl (hnotArrEq _)
      · rfl
    have hnoCons : ArgUse.consume ∉ (lamSig op args.length nc).args := by
      cases nc <;> simp [lamSig, PrimSig.scalar, PrimSig.natCell]
    have hΓ1 : Γ₁ = Γ ∧ allCD = true := by
      rw [hsigEq, takeConsumedDun_noConsume Γ args hnoCons] at htcD
      simp only [Except.ok.injEq, Prod.mk.injEq] at htcD
      exact ⟨htcD.1.symm, htcD.2.symm⟩
    obtain ⟨hG1, hall⟩ := hΓ1
    subst Γ₁; subst allCD
    have hrelF : (lamSig op args.length nc).release = false := by
      cases nc <;> rfl
    let Γ₂ := Γ.markImmDun (lamSig op args.length nc).args args
    have hΓ'Eq : Γ' = match (lamSig op args.length nc).result with
        | .imm => Γ₂.setImmDun x
        | .fresh true => Γ₂.addUniqOwn x
        | .fresh false => Γ₂.addOwn x 1
        | .borrowed _ => Γ₂.setBorrow x := by
      rw [hsigEq] at hEq'
      have hshF : (lamSig op args.length nc).shareRead = false := by cases nc <;> rfl
      simp only [hrelF, hshF, DeepCtx.cutDunIf_false, Bool.false_eq_true, ↓reduceIte,
        Ctx.freshDun_of_never (lamSig_freshDun op args.length nc), Ctx.markDun_false] at hEq'
      exact hEq'
    have hresCase : (lamSig op args.length nc).result = .imm ∨
        (lamSig op args.length nc).result = .fresh true := by
      cases nc with
      | false => exact Or.inl rfl
      | true =>
        simp only [lamSig, PrimSig.natCell]
        cases scalarImmResult op <;> simp
    exact deep_bind_readOnly st hx (lamSig op args.length nc) hev flat' hreach hΓ'Eq hresCase
      hPrimHeap

/-! ## Section 3: the field of a `Nat.succ` in the big-`Nat` mode -/

/-- **The heap after the field of a `Nat.succ` in the big-`Nat` mode**: the same heap and an
immediate, a fresh natural's leaf cell, or the field of a constructor cell under the key with one
more reference (`succField`). -/
theorem evalRhs_succ_heap {T : Own.Tables} {ρ : Own.Env} {H : Heap true} {y : Var}
    {c : Key.CtorKey} (hs : T.known.natSucc = some c) {v : RVal} {H' : Heap true}
    (h : evalRhs T ρ H (.proj y c 0) = .ok (v, H')) :
    (H' = H ∧ ImmVal v) ∨ (∃ n, (v, H') = H.alloc .rc (Own.natBody n)) ∨
    ∃ vy fs, ρ.get? y = some vy ∧ vy.asCtor T.known H = some (c, fs) ∧ fs[0]? = some v ∧
      Rc.inc H v 1 = some H' := by
  rw [evalRhs_proj_succ T ρ H hs] at h
  cases hvy : ρ.get? y with
  | none => simp [hvy] at h
  | some vy =>
    simp only [hvy] at h
    cases hn : vy.natIn H with
    | none =>
      simp only [hn, succField] at h
      right; right
      cases hac : vy.asCtor T.known H with
      | none => simp [Own.evalRhs, hvy, hac] at h
      | some p =>
        obtain ⟨key', fs⟩ := p
        by_cases hk : key' = c
        · subst hk
          cases hget : fs[0]? with
          | none =>
            simp [Own.evalRhs, hvy, hac, hget, Result.ofOption, Result.map, Result.bind] at h
          | some f =>
            simp only [Own.evalRhs, hvy, hac, ↓reduceIte, hget, Result.ofOption, Result.map,
              Result.bind_ok] at h
            cases hi : Rc.inc H f 1 with
            | none => simp [hi] at h
            | some H₂ =>
              simp only [hi, Result.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨vy, fs, rfl, hac, hget, hi⟩
        · simp [Own.evalRhs, hvy, hac, hk] at h
    | some n =>
      cases n with
      | zero => simp [hn] at h
      | succ m =>
        have hna : natArgsIn H [vy] = some [m + 1] := by simp [natArgsIn, hn]
        simp only [hn, evalPrim, hna, Lam.Prim.sem, Src.PrimOp.eval2, scalarImmResult,
          Bool.false_eq_true, ↓reduceIte, placeNat, Nat.add_sub_cancel] at h
        split at h
        · simp only [Result.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact Or.inl ⟨rfl, fun _ h => by cases h⟩
        · exact Or.inr (Or.inl ⟨m, (Result.ok.inj h).symm⟩)

/-- The deep checker's step at the field of a `Nat.succ` (`DeepCtx.bindStepDeepN`): the flat
step under `succSig`, and only the immediate deeply unique variables stay marked. -/
theorem primStepDeep_succSig {Γ Γ' : DeepCtx} {x y : Var}
    (h : (Γ.primStepDeep .natPred succSig x [.var y]).map DeepCtx.clearNonImmDun = .ok Γ') :
    primStep Γ.ctx succSig x [.var y] = .ok Γ'.ctx ∧ Γ'.dun = interSet Γ'.ctx.imm Γ.dun := by
  cases h0 : Γ.primStepDeep .natPred succSig x [.var y] with
  | error e => rw [h0] at h; cases h
  | ok Γ₀ =>
    rw [h0] at h
    simp only [Except.map, Except.ok.injEq] at h
    subst h
    obtain ⟨hc, Γ₁, allCD, _, ht, _, hEq⟩ := DeepCtx.primStepDeep_ctx h0
    rw [takeConsumedDun_noConsume Γ _ (by simp [succSig])] at ht
    cases ht
    refine ⟨hc, ?_⟩
    rw [hEq]
    rfl

/-- **The field of a `Nat.succ` in the big-`Nat` mode under `DeepCtx`**: `succ_proj_step` on the
flat state; the isolated cells are untouched (an immediate, a fresh cell, or the increment of a
field of an available value, `asCtor_field_avoid_iso`), and every surviving deeply unique variable
is an immediate. -/
theorem deep_succ_step {F : Fir.Program} {functions : Signatures} {H : Heap true}
    {external : Nat → Nat} {live : List Var} {Γ Γ' : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env}
    {owned : List RVal} {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (pins : BoolPinsOk F)
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals jUniqs jDuns strictCtor0)
    {x y : Var} (hx : x ∉ live) {c : Key.CtorKey} (hs : F.known.natSucc = some c)
    (hbind : (Γ.primStepDeep .natPred succSig x [.var y]).map DeepCtx.clearNonImmDun = .ok Γ')
    {w : Fir.Val} (hw : Fir.evalRhs F ρf (.proj y c 0) = .ok w) :
    ∃ v H' owned',
      evalRhs { ctors := F.ctors, known := F.known } ρo H (.proj y c 0) = .ok (v, H') ∧
      DeepOwnedState functions H' external (live ++ [x]) Γ' (ρf.insert x w) (ρo.insert x v)
        owned' lex Δ Jf Jo borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals
        jUniqs jDuns strictCtor0 ∧
      ReachablePreserved H H' external ∧ IsoPreserved H H' iso := by
  obtain ⟨hc, hdunEq⟩ := primStepDeep_succSig hbind
  obtain ⟨hy, hΓc⟩ := primStep_succSig hc
  obtain ⟨v, H', owned', hev, flat', hreach, _⟩ := succ_proj_step pins st.flat hx hs hc hw
  have hisoAll : IsoPreserved H H' iso ∧ IsoClosed H' iso ∧ (∀ k, iso k → v ≠ .loc k) := by
    rcases evalRhs_succ_heap (T := { ctors := F.ctors, known := F.known }) hs hev with
      ⟨hH, himm⟩ | ⟨n, hEqA⟩ | ⟨vy, fs, hvy, hac, hget, hinc⟩
    · rw [hH]; exact ⟨IsoPreserved.refl H iso, st.isoClosed, fun k _ => himm k⟩
    · have hvEq : v = (H.alloc .rc (Own.natBody n)).1 := (Prod.mk.inj hEqA).1
      have hHEq : H' = (H.alloc .rc (Own.natBody n)).2 := (Prod.mk.inj hEqA).2
      subst hvEq; subst hHEq
      obtain ⟨hpA, hcl⟩ := IsoPreserved.alloc st.isoClosed (b := Own.natBody n) (fun _ _ => rfl)
      refine ⟨hpA, hcl, fun k hk hEq => ?_⟩
      simp only [Heap.alloc, RVal.loc.injEq] at hEq
      have hlt := st.isoClosed.1 k hk; simp only [Heap.size] at hlt; omega
    · have hu : ∀ k, iso k → v ≠ .loc k :=
        asCtor_field_avoid_iso st.isoClosed (fun k hk hEq => st.isoNoVar k hk y hy (hEq ▸ hvy))
          hac (List.mem_of_getElem? hget)
      obtain ⟨h1, h2⟩ := IsoPreserved.inc st.isoClosed hu hinc
      exact ⟨h1, h2, hu⟩
  have himmDun : ∀ z, Γ'.isDun z = true → Γ'.ctx.isImm z = true ∧ Γ.isDun z = true := by
    intro z hz
    simp only [DeepCtx.isDun, hdunEq, contains_interSet, Bool.and_eq_true] at hz
    exact hz
  have hsub' : ∀ z, Γ'.isDun z = true → Γ'.ctx.isUniq z = true := by
    intro z hz
    have h0 := st.dunSubUniq z (himmDun z hz).2
    rw [hΓc]
    exact h0
  have hdun' : ∀ z, Γ'.isDun z = true →
      ∃ u, (ρo.insert x v).get? z = some u ∧
        DeepUniqVal F.ctors H' external (owned' ++ slotVals) u strictCtor0 := by
    intro z hz
    obtain ⟨u, hu, himm⟩ := flat'.immOk z (himmDun z hz).1
    obtain ⟨_, u', hu', hvu⟩ := flat'.uniqOk z (hsub' z hz)
    have : u' = u := Option.some.inj (hu'.symm.trans hu); subst u'
    refine ⟨u, hu, ?_⟩
    cases u with
    | loc l => exact absurd rfl (himm l)
    | lit _ | erased => exact ⟨trivial, fun k hr => False.elim (ReachFromVal.imm_false himm hr)⟩
    | ctor0 c => exact ⟨hvu, fun k hr => False.elim (ReachFromVal.imm_false himm hr)⟩
  have hrsetEq : Γ'.ctx.rset = Γ.ctx.rset := by rw [hΓc]; rfl
  have hpbrwEq : Γ'.ctx.pbrw = Γ.ctx.pbrw := by rw [hΓc]; rfl
  refine ⟨v, H', owned', hev,
    ⟨flat', hisoAll.2.1,
     fun k hk z hz => by
       by_cases hzx : z = x
       · subst z; rw [Src.NatMap.get?_insert_self]
         exact fun h => hisoAll.2.2 k hk (Option.some.inj h)
       · rw [Src.NatMap.get?_insert_ne _ _ hzx]
         rw [hΓc] at hz
         simp only [Ctx.avail_eq, Ctx.isImm_addOwn, Ctx.tokens_addOwn, hzx, ↓reduceIte,
           Ctx.borrowed_eq, Ctx.brw_addOwn, Ctx.epoch_addOwn, Ctx.isPbrw_addOwn] at hz
         exact st.isoNoVar k hk z ((Ctx.cutDunIf_weaker Γ.ctx true).avail (by
           simp only [Ctx.avail_eq, Ctx.borrowed_eq]; exact hz)),
     fun k hk s hs => st.isoNoSlot k hk s (by rw [← hrsetEq]; exact hs),
     hsub', hdun',
     by rw [hpbrwEq]; exact st.stack.bind x v w hx,
     st.scope.bind x⟩,
    hreach, hisoAll.1⟩

/-- **A binding that calls nothing and is not an array primitive, under `DeepCtx`, against the
source's step**, under the deep checker's step `bindStepDeepN`: the field of a `Nat.succ` in the
big-`Nat` mode by `deep_succ_step`, every other one by `deep_rhs_step`. -/
theorem deep_rhs_stepN {F : Fir.Program} {functions : Signatures} {H : Heap nc}
    {external : Nat → Nat} {live : List Var} {Γ Γ' : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env}
    {owned : List RVal} {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (pins : BoolPinsOk F)
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals jUniqs jDuns strictCtor0)
    {x : Var} {r : Fir.Rhs} (hx : x ∉ live)
    (hn : ∀ f args, r ≠ .call f args)
    (ha : r.isArrPrim = false)
    (hns : ∀ c args, r = .ctor c args → nc = true → c.nscalar = 0)
    (hbind : Γ.bindStepDeepN x r borrows uniqs duns F.ctors nc F.known.natSucc = .ok Γ')
    {w : Fir.Val} (hw : Fir.evalRhs F ρf r = .ok w) :
    ∃ v H' owned',
      evalRhs { ctors := F.ctors, known := F.known } ρo H r = .ok (v, H') ∧
      DeepOwnedState functions H' external (live ++ [x]) Γ' (ρf.insert x w) (ρo.insert x v)
        owned' lex Δ Jf Jo borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals
        jUniqs jDuns strictCtor0 ∧
      ReachablePreserved H H' external ∧ IsoPreserved H H' iso := by
  obtain ⟨y, hsp⟩ | hsp : (∃ y, succProj nc F.known.natSucc r = some y) ∨
      succProj nc F.known.natSucc r = none := by
    cases succProj nc F.known.natSucc r <;> simp
  · obtain ⟨c, rfl, hs, rfl⟩ := succProj_some hsp
    simp only [DeepCtx.bindStepDeepN, hsp] at hbind
    exact deep_succ_step pins st hx hs hbind hw
  rw [DeepCtx.bindStepDeepN_of_none hsp] at hbind
  exact deep_rhs_step pins st hx hn ha hns hsp hbind hw

end IxCC.Own.Plain
