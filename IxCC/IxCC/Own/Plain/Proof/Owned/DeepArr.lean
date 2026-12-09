import IxCC.Own.Plain.Proof.Owned.DeepSteps3

/-! # Array primitive step and join declaration/jump steps for `checkDeepCode`

- `deep_arr_step`: wraps `arr_step` on `st.flat`, proving `IsoPreserved`, `IsoClosed`, and
  `DeepUniqVal` preservation across `.val`, `.list`, empty `.arr`, in-place `.arr` reuse
  (`inPlace_dun_result`), and copy `.arr` (`replicate` with immediate fill, `push` on empty array
  via `placeCopy_push_empty_dun`).
- `DeepOwnedStack.rebind`, `DeepOwnedEntry.after_stack`, `DeepOwnedState.declare`, and
  `deep_jump_body`: mirror `Owned/Joins.lean` with `jDuns` deep-unique join parameters. -/

set_option autoImplicit false

namespace IxCC.Own.Plain

variable {nc : Bool}

open Rc
open IxCC.Sem (Result)
open IxCC.Fir (Var Arg)

/-! ## Section 1: Helpers for `deep_arr_step` -/

private theorem mem_of_mem_dropLast {α : Type} : ∀ {xs : List α} {x : α}, x ∈ xs.dropLast → x ∈ xs
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: xs, x, h => by
    simp only [List.dropLast, List.mem_cons] at h ⊢
    rcases h with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (List.mem_cons.mp (mem_of_mem_dropLast h'))

private theorem markImmDun_noImm : ∀ (Γ : DeepCtx) {us : List ArgUse} (args : List Arg),
    ArgUse.imm ∉ us → Γ.markImmDun us args = Γ
  | Γ, [], args, _ => by cases args <;> rfl
  | Γ, u :: _, [], _ => by cases u <;> rfl
  | Γ, u :: us, a :: as, h => by
    cases u with
    | imm => exact absurd List.mem_cons_self h
    | read =>
      simp only [DeepCtx.markImmDun]
      exact markImmDun_noImm Γ as (fun hm => h (List.mem_cons_of_mem _ hm))
    | consume =>
      simp only [DeepCtx.markImmDun]
      exact markImmDun_noImm Γ as (fun hm => h (List.mem_cons_of_mem _ hm))

private theorem takeConsumedDun_dunSubUniq :
    ∀ {Γa Γb : DeepCtx} {us : List ArgUse} {as : List Arg} {allD : Bool},
      (∀ z, Γa.isDun z = true → Γa.ctx.isUniq z = true) →
      Γa.takeConsumedDun us as = .ok (Γb, allD) →
      ∀ z, Γb.isDun z = true → Γb.ctx.isUniq z = true
  | _, _, [], _, _, hsub, h, z, hz => by
    simp only [DeepCtx.takeConsumedDun, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; exact hsub z hz
  | _, _, u :: _, [], _, hsub, h, z, hz => by
    cases u <;> (simp only [DeepCtx.takeConsumedDun, Except.ok.injEq, Prod.mk.injEq] at h; exact h.1 ▸ hsub z (h.1 ▸ hz))
  | _, _, .read :: _, _ :: _, _, hsub, h, z, hz => by
    simp only [DeepCtx.takeConsumedDun] at h
    exact takeConsumedDun_dunSubUniq hsub h z hz
  | _, _, .imm :: _, _ :: _, _, hsub, h, z, hz => by
    simp only [DeepCtx.takeConsumedDun] at h
    exact takeConsumedDun_dunSubUniq hsub h z hz
  | _, _, .consume :: _, .lit _ :: _, _, hsub, h, z, hz => by
    simp only [DeepCtx.takeConsumedDun] at h
    exact takeConsumedDun_dunSubUniq hsub h z hz
  | _, _, .consume :: _, .erased :: _, _, hsub, h, z, hz => by
    simp only [DeepCtx.takeConsumedDun] at h
    exact takeConsumedDun_dunSubUniq hsub h z hz
  | Γa, Γb, .consume :: us, .var z0 :: as, allD, hsub, h, z, hz => by
    simp only [DeepCtx.takeConsumedDun] at h
    cases htz : Γa.take z0 with
    | error _ => simp [htz, bind, Except.bind] at h
    | ok Γm =>
      simp only [htz, bind, Except.bind] at h
      cases htr : Γm.takeConsumedDun us as with
      | error _ => simp [htr] at h
      | ok p =>
        obtain ⟨Γr, dr⟩ := p
        simp only [htr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        obtain ⟨htzc, hiz, hniz⟩ := DeepCtx.take_ctx htz
        apply takeConsumedDun_dunSubUniq _ htr z hz
        intro y hy
        rcases Ctx.take_ok htzc with ⟨hiz0, hEqM⟩ | ⟨hiz0, _, _, hEqM⟩
        · rw [DeepCtx.isDun, hiz hiz0] at hy
          rw [hEqM]; exact hsub y hy
        · rw [DeepCtx.isDun, hniz hiz0] at hy
          obtain ⟨hyne, hyd⟩ := natSet_contains_erase.mp hy
          rw [hEqM]
          simp only [Ctx.isUniq, Src.NatMap.contains, Src.NatMap.get?_erase, hyne, ↓reduceIte]
          exact hsub y hyd

private theorem takeConsumedDun_arg_prop {ρo : Own.Env} :
    ∀ {Γa Γb : DeepCtx} {us : List ArgUse} {as : List Arg} {vs : List RVal} {allD : Bool},
      Own.evalArgs ρo as = some vs →
      Γa.takeConsumedDun us as = .ok (Γb, allD) →
      ∀ u, u ∈ consumedVals us vs →
        ImmVal u ∨
        ∃ z, ρo.get? z = some u ∧ Γa.ctx.avail z = true ∧
          (Γa.ctx.isImm z = false → 0 < Γa.ctx.tokens z ∧ Γb.isDun z = false)
  | _, _, [], _, _, _, _, _, _, hu => by cases hu
  | _, _, u :: _, [], vs, _, hev, _, _, hu => by
    have : vs = [] := by simpa [Own.evalArgs] using hev.symm
    subst this; cases u <;> cases hu
  | Γa, Γb, .read :: us, a :: as, vs, allD, hev, ht, u, hu => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some v0 =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : v0 :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        exact takeConsumedDun_arg_prop has ht u (by simpa [consumedVals] using hu)
  | Γa, Γb, .imm :: us, a :: as, vs, allD, hev, ht, u, hu => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some v0 =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : v0 :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        exact takeConsumedDun_arg_prop has ht u (by simpa [consumedVals] using hu)
  | Γa, Γb, .consume :: us, a :: as, vs, allD, hev, ht, u, hu => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some v0 =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : v0 :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        cases a with
        | lit l =>
          simp only [Own.evalArg, Option.some.injEq] at ha; subst ha
          rcases List.mem_cons.mp (by simpa [consumedVals] using hu) with rfl | hu'
          · exact Or.inl (fun _ h => by cases h)
          · exact takeConsumedDun_arg_prop has ht u hu'
        | erased =>
          simp only [Own.evalArg, Option.some.injEq] at ha; subst ha
          rcases List.mem_cons.mp (by simpa [consumedVals] using hu) with rfl | hu'
          · exact Or.inl (fun _ h => by cases h)
          · exact takeConsumedDun_arg_prop has ht u hu'
        | var z0 =>
          simp only [DeepCtx.takeConsumedDun] at ht
          cases htz : Γa.take z0 with
          | error _ => simp [htz, bind, Except.bind] at ht
          | ok Γm =>
            simp only [htz, bind, Except.bind] at ht
            cases htr : Γm.takeConsumedDun us as with
            | error _ => simp [htr] at ht
            | ok p =>
              obtain ⟨Γr, dr⟩ := p
              simp only [htr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ht
              obtain ⟨rfl, _⟩ := ht
              obtain ⟨htzc, _, hniz⟩ := DeepCtx.take_ctx htz
              obtain ⟨_, hsubR⟩ := DeepCtx.takeConsumedDun_ctx Γm us as Γr dr htr
              rcases List.mem_cons.mp (by simpa [consumedVals] using hu) with rfl | hu'
              · right
                refine ⟨z0, ha, ?_, fun hni => ?_⟩
                · rcases Ctx.take_ok htzc with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
                  · simp [Ctx.avail_eq, hi]
                  · simp [Ctx.avail_eq, Ctx.tokens_eq, hn]
                · rcases Ctx.take_ok htzc with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
                  · rw [hi] at hni; cases hni
                  · refine ⟨by simp [Ctx.tokens_eq, hn], ?_⟩
                    cases hbd : Γr.isDun z0 with
                    | false => rfl
                    | true =>
                      have hm := hsubR z0 hbd
                      rw [DeepCtx.isDun, hniz hni] at hm
                      exact absurd (natSet_contains_erase.mp hm).1 (by simp)
              · rcases takeConsumedDun_arg_prop has htr u hu' with himm | ⟨z, hz, havM, hniM⟩
                · exact Or.inl himm
                · right
                  have hwkM := Ctx.take_weaker htzc
                  refine ⟨z, hz, hwkM.avail havM, fun hni => ?_⟩
                  have hniM' : Γm.ctx.isImm z = false := by rw [hwkM.isImm z]; exact hni
                  obtain ⟨htokM, hbdF⟩ := hniM hniM'
                  have hle := hwkM.tokens z
                  exact ⟨by omega, hbdF⟩

/-- For any array op with `DeepCtx.arrOpMayShareRead op = false`, every element of a produced array comes
from a consumed argument, an element of a consumed array, or a `Nat` literal (`toLimbs`). -/
private theorem arr_nonShare_elem_origin {H : Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    {op : Src.ArrOp} {vs : List RVal} {ps : List PVal}
    (hns : DeepCtx.arrOpMayShareRead op = false)
    (he : op.eval (Own.pmodel H lc) (vs.map .val) = .ok (.arr ps)) :
    ∀ x, x ∈ ps → ∃ u, x = .val u ∧
      (u ∈ consumedVals (arrSig op).args vs ∨
       (∃ a, a ∈ consumedVals (arrSig op).args vs ∧ ∃ fs, a.asArr H = some fs ∧ u ∈ fs) ∨
       ∃ n, u = .lit (.nat n)) := by
  cases op with
  | append | extract | copySlice | ofList | toList => simp [DeepCtx.arrOpMayShareRead] at hns
  | size | get | ofLimbs =>
    have ho := eval_origin he
    simp [ResultOrigin, arrSig] at ho
  | empty =>
    match vs, he with
    | [c], he =>
      simp only [List.map, Src.ArrOp.eval] at he
      split at he
      · simp only [Result.ok.injEq, Own.pmodel, Own.PVal.arr.injEq] at he; subst he
        intro _ hx; cases hx
      · cases he
    | [], he | _ :: _ :: _, he => simp [Src.ArrOp.eval] at he
  | replicate =>
    match vs, he with
    | [n, v], he =>
      simp only [List.map, Src.ArrOp.eval] at he
      split at he
      · simp only [Result.ok.injEq, Own.pmodel, Own.PVal.arr.injEq] at he; subst he
        intro x hx
        have := List.eq_of_mem_replicate hx; subst this
        exact ⟨v, rfl, Or.inl (by simp [consumedVals, arrSig])⟩
      · cases he
    | [], he | [_], he | _ :: _ :: _ :: _, he => simp [Src.ArrOp.eval] at he
  | set =>
    match vs, he with
    | [a, i, v], he =>
      simp only [List.map, Src.ArrOp.eval] at he
      split at he
      · next xs n hxs _ =>
        split at he
        · simp only [Result.ok.injEq, Own.pmodel, Own.PVal.arr.injEq] at he; subst he
          intro x hx
          rcases List.mem_or_eq_of_mem_set hx with hx | rfl
          · obtain ⟨fs, hfs, rfl⟩ := pmodel_asArr_val hxs
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
            exact ⟨u, rfl, Or.inr (Or.inl ⟨a, by simp [consumedVals, arrSig], fs, hfs, hu⟩)⟩
          · exact ⟨v, rfl, Or.inl (by simp [consumedVals, arrSig])⟩
        · cases he
      · cases he
    | [], he | [_], he | [_, _], he | _ :: _ :: _ :: _ :: _, he => simp [Src.ArrOp.eval] at he
  | push =>
    match vs, he with
    | [a, v], he =>
      simp only [List.map, Src.ArrOp.eval] at he
      split at he
      · next xs hxs =>
        simp only [Result.ok.injEq, Own.pmodel, Own.PVal.arr.injEq] at he; subst he
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨fs, hfs, rfl⟩ := pmodel_asArr_val hxs
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
          exact ⟨u, rfl, Or.inr (Or.inl ⟨a, by simp [consumedVals, arrSig], fs, hfs, hu⟩)⟩
        · simp only [List.mem_singleton] at hx; subst hx
          exact ⟨v, rfl, Or.inl (by simp [consumedVals, arrSig])⟩
      · cases he
    | [], he | [_], he | _ :: _ :: _ :: _, he => simp [Src.ArrOp.eval] at he
  | pop =>
    match vs, he with
    | [a], he =>
      simp only [List.map, Src.ArrOp.eval] at he
      split at he
      · next xs hxs =>
        simp only [Result.ok.injEq, Own.pmodel, Own.PVal.arr.injEq] at he; subst he
        intro x hx
        obtain ⟨fs, hfs, rfl⟩ := pmodel_asArr_val hxs
        have hx' : x ∈ fs.map .val := mem_of_mem_dropLast hx
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx'
        exact ⟨u, rfl, Or.inr (Or.inl ⟨a, by simp [consumedVals, arrSig], fs, hfs, hu⟩)⟩
      · cases he
    | [], he | _ :: _ :: _, he => simp [Src.ArrOp.eval] at he
  | toLimbs =>
    match vs, he with
    | [n], he =>
      simp only [List.map, Src.ArrOp.eval] at he
      split at he
      · simp only [Result.ok.injEq, Own.pmodel, Own.PVal.arr.injEq] at he; subst he
        intro x hx
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
        exact ⟨.lit (.nat w), rfl, Or.inr (Or.inr ⟨w, rfl⟩)⟩
      · cases he
    | [], he | _ :: _ :: _, he => simp [Src.ArrOp.eval] at he

private theorem incList_imm {H : Heap nc} :
    ∀ {us : List RVal}, (∀ u, u ∈ us → ImmVal u) → incList H us = some H
  | [], _ => rfl
  | u :: us, h => by
    have hu : ImmVal u := h u List.mem_cons_self
    have hi : Rc.inc H u 1 = some H := by
      cases u with
      | loc l => exact absurd rfl (hu l)
      | lit _ | ctor0 _ | erased => rfl
    simp only [incList, hi, bind, Option.bind]
    exact incList_imm (fun v hv => h v (List.mem_cons_of_mem _ hv))

private theorem dropAll_imm {H : Heap nc} :
    ∀ {us : List RVal}, (∀ u, u ∈ us → ImmVal u) → Rc.dropAll H us = some H
  | [], _ => by rw [Rc.dropAll.eq_def]
  | u :: us, h => by
    have hu : ImmVal u := h u List.mem_cons_self
    have hrel : Rc.releaseOne H u us = some (H, us) := by
      cases u with
      | loc l => exact absurd rfl (hu l)
      | lit _ | ctor0 _ | erased => rfl
    rw [Rc.dropAll.eq_def]; simp only
    split
    · next h' => rw [hrel] at h'; cases h'
    · next H1 ps1 h' =>
      rw [hrel] at h'; cases h'
      exact dropAll_imm (fun v hv => h v (List.mem_cons_of_mem _ hv))

/-! ## Section 2: `deep_arr_step` -/

theorem deep_arr_step_base {functions : Signatures} {H : Heap nc} {external : Nat → Nat}
    {live : List Var} {Γ Γ' : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal}
    {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {F : Fir.Program} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals jUniqs jDuns strictCtor0)
    {x : Var} (hx : x ∉ live) {op : Src.ArrOp} (hbase : nc = false ∨ op ≠ .ofLimbs) {args : List Arg}
    (hc : DeepCtx.primStepDeep Γ (.arr op) (primSig F.ctors (.arr op) args.length nc) x args = .ok Γ') :
    Fir.evalRhs F ρf (.prim (.arr op) args) = .stuck ∨
    (Fir.evalRhs F ρf (.prim (.arr op) args) = .trap ∧
      evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr op) args) = .trap) ∨
    ∃ w v H' owned',
      Fir.evalRhs F ρf (.prim (.arr op) args) = .ok w ∧
      evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr op) args) = .ok (v, H') ∧
      DeepOwnedState functions H' external (live ++ [x]) Γ' (ρf.insert x w) (ρo.insert x v) owned'
        lex Δ Jf Jo borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals
        jUniqs jDuns strictCtor0 ∧
      ReachablePreserved H H' external ∧ IsoPreserved H H' iso := by
  obtain ⟨hprimC, Γ₁, allCD, hneed, htcD, _, hEq'⟩ := DeepCtx.primStepDeep_ctx hc
  rcases arr_step_base st.flat hx hbase hprimC with hstuck | ⟨hft, hot⟩ |
      ⟨w, v, H', owned', hw, hev, flat', hreach, _⟩
  · exact Or.inl hstuck
  · exact Or.inr (Or.inl ⟨hft, hot⟩)
  · refine Or.inr (Or.inr ⟨w, v, H', owned', hw, hev, ?_⟩)
    -- Wait: bundle `DeepOwnedState ∧ ReachablePreserved ∧ IsoPreserved` directly!
    -- Invert the evaluator and context update cleanly.
    obtain ⟨htcC, hsub1⟩ :=
      DeepCtx.takeConsumedDun_ctx Γ (primSig F.ctors (.arr op) args.length nc).args args Γ₁ allCD htcD
    have hsigArgs : (primSig F.ctors (.arr op) args.length nc).args = (arrSig op).args := rfl
    have hsigRel : (primSig F.ctors (.arr op) args.length nc).release = (arrSig op).release := rfl
    have hsigRes : (primSig F.ctors (.arr op) args.length nc).result =
        ((arrSig op).uniqueIf (ctor0Valid F.ctors (Fir.arrInfo 0))).result := by
      rw [primSig_arr _ _ hbase]
    have hps : primSig F.ctors (.arr op) args.length nc =
        (arrSig op).uniqueIf (ctor0Valid F.ctors (Fir.arrInfo 0)) := primSig_arr _ _ hbase
    have hav := Ctx.needArgs_avail hneed
    obtain ⟨vs, ws, hvs, hws, _⟩ := needArgs_sem st.flat.den hav
    let lc := Fir.listCtors F.ctors F.known
    have hownEv : evalArr H op vs lc = .ok (v, H') := by
      rw [evalRhs_arr_base _ _ _ hbase, hvs] at hev
      simpa [Result.ofOption, lc] using hev
    rw [hsigArgs] at htcC htcD
    obtain ⟨owned₁, inv₁, hs₁, hwk₁⟩ := takeConsumed_vals st.takeInv hvs htcC
    have hmark1 : Γ₁.markImmDun (arrSig op).args args = Γ₁ := markImmDun_noImm Γ₁ args (arrSig_no_imm op)
    let Γ₃a : DeepCtx := (if (arrSig op).release then Γ₁.release else Γ₁).cutDunIf (arrSig op).shareRead
    let Γ₃ : DeepCtx := if DeepCtx.arrOpMayShareRead op then Γ₃a.clearNonImmDun else Γ₃a
    have hΓ'Eq : Γ' = match (primSig F.ctors (.arr op) args.length nc).result with
        | .imm => Γ₃.setImmDun x
        | .fresh true =>
          { (if Γ.arrResultIsDun op args allCD then Γ₃.addDunOwn x else Γ₃.addUniqOwn x) with
            ctx := (Γ₃.ctx.addUniqOwn x).markDun x
              (Γ.ctx.freshDun (primSig F.ctors (.arr op) args.length nc) args) }
        | .fresh false => Γ₃.addOwn x 1
        | .borrowed _ => Γ₃.setBorrow x := by
      have hmark1' : Γ₁.markImmDun (primSig F.ctors (.arr op) args.length nc).args args = Γ₁ := hmark1
      dsimp only [Γ₃, Γ₃a]
      dsimp only at hEq'
      rw [hmark1'] at hEq'
      exact hEq'
    let keepDun : Var → Prop := fun y => if DeepCtx.arrOpMayShareRead op then False else Γ₁.isDun y = true
    have hisoCl := st.localIso_closed keepDun
    have hbal₀ : Balance H external (consumedVals (arrSig op).args vs ++ (owned₁ ++ slotVals)) := by
      refine SameRefs.balance ?_ st.flat.counts
      intro k; have := hs₁ k; simp only [refsIn_append] at this ⊢; omega
    have hfresh0 := st.flat.counts H.size
    rw [dynCount_fresh] at hfresh0
    have hfreshExt : external H.size = 0 := by omega
    have hfreshEdge : edgeCount H H.size = 0 := by omega
    have hfreshOwned : refsIn H.size (owned ++ slotVals) = 0 := by omega
    -- Every argument value `u ∈ vs` avoids `iso` and every live reset slot.
    have hargNoIso : ∀ u, u ∈ vs → ∀ k, iso k → u ≠ .loc k := fun u hu k hk =>
      evalArgs_avoid (fun y hy => st.isoNoVar k hk y hy) hav hvs u hu
    have hargNoSlot : ∀ u, u ∈ vs → ∀ s cls u' k,
        Γ.ctx.rset.get? s = some (cls, u') → slots.get? s = some (.loc k) → u ≠ .loc k :=
      fun u hu s cls u' k hrs hsl =>
        evalArgs_avoid (fun y hy => st.avail_avoid_slot hrs hsl y hy) hav hvs u hu
    -- Every consumed value avoids `st.localIso keepDun`.
    have hconsNoLoc : ∀ u, u ∈ consumedVals (arrSig op).args vs →
        ∀ k, st.localIso keepDun k → u ≠ .loc k := by
      intro u hu k hk hEq; subst hEq
      rcases takeConsumedDun_arg_prop hvs htcD (.loc k) hu with himm | ⟨z, hz, havZ, hniZ⟩
      · exact himm k rfl
      · rcases hk with hp | ⟨s, cls, u', hrs, hsl⟩ | ⟨y, vy, hky, hyd, hni, hvy, hrk⟩
        · exact st.isoNoVar k hp z havZ hz
        · exact st.avail_avoid_slot hrs hsl z havZ hz
        · cases hsh : DeepCtx.arrOpMayShareRead op with
          | true => simp [keepDun, hsh] at hky
          | false =>
            simp only [keepDun, hsh, Bool.false_eq_true, ↓reduceIte] at hky
            cases hiz : Γ.ctx.isImm z with
            | true =>
              obtain ⟨vz, hvz, himmZ⟩ := st.flat.immOk z hiz
              have : vz = .loc k := Option.some.inj (hvz.symm.trans hz); subst vz
              exact himmZ k rfl
            | false =>
              obtain ⟨htokZ, hbdF⟩ := hniZ hiz
              have hneYZ : y ≠ z := fun he => by subst he; rw [hky] at hbdF; cases hbdF
              exact st.tok_avoid_dun hneYZ htokZ hz hyd hni hvy k hrk rfl
    -- Extract the `op.eval` outcome from `evalArr H op vs lc = .ok (v, H')`.
    have hEvalOk : ∃ pv, op.eval (Own.pmodel H lc) (vs.map .val) = .ok pv := by
      unfold evalArr at hownEv
      cases hte : op.eval (Own.pmodel H lc) (vs.map .val) with
      | ok pv => exact ⟨pv, rfl⟩
      | trap | stuck | timeout | resource _ => simp [hte] at hownEv
    obtain ⟨pv, ht⟩ := hEvalOk
    -- Sub-goals common to all 3 `pv` branches: `IsoPreserved H H' (st.localIso keepDun)`,
    -- `IsoClosed H' iso`, `∀ k, iso k → v ≠ .loc k`, and when `Γ'.isDun x = true ∧ Γ'.ctx.isImm x = false`,
    -- `DeepUniqVal F.ctors H' external (owned' ++ slotVals) v strictCtor0`.
    have hMain : IsoPreserved H H' (st.localIso keepDun) ∧ IsoClosed H' iso ∧
        (∀ k, iso k → v ≠ .loc k) ∧
        (Γ'.isDun x = true → Γ'.ctx.isImm x = false →
          DeepUniqVal F.ctors H' external (owned' ++ slotVals) v strictCtor0) := by
      cases pv with
      | val u =>
        obtain ⟨hnil, hu⟩ : ResultOrigin H lc op vs (.val u) := eval_origin ht
        have hev' : evalArr H op vs lc = .ok (u, H) := by
          rw [evalArr_val ht, hnil]; simp [Rc.dropAll, Result.ofOption]
        have hEqVH : v = u ∧ H' = H := Prod.mk.inj (Result.ok.inj (hownEv.symm.trans hev'))
        obtain ⟨rfl, hH'Eq⟩ := hEqVH
        subst H'
        refine ⟨IsoPreserved.refl H _, st.isoClosed, fun k hk => ?_, fun hdx hnim => ?_⟩
        · rcases hu with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, a, ha, fs, hfs, hmf⟩ | ⟨_, _, rfl⟩
          · intro h; cases h
          · intro h; cases h
          · exact st.isoClosed.asArr_avoid (hargNoIso a ha) hfs hmf k hk
          · intro h; cases h
        · -- `val u`: `size`/`ofLimbs` give `.imm` (contradicts `hnim`); `toList`/`get` erase `x` from `dun`!
          rcases hu with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _, _, _, _⟩ | ⟨rfl, _, _⟩
          · rw [hΓ'Eq] at hnim
            simp [hps, arrSig, PrimSig.uniqueIf, DeepCtx.setImmDun, Ctx.isImm,
              Ctx.setImmUniq, Ctx.setImm, Src.NatSet.insert, Src.NatMap.contains,
              Src.NatMap.get?_insert] at hnim
          · -- `toList`: `result = .fresh false` ⇒ `Γ' = Γ₃.addOwn x 1`, `Γ₃ = Γ₃a.clearNonImmDun`, so `Γ'.isDun x` ⇒ `Γ'.ctx.isImm x`!
            rw [hΓ'Eq] at hdx hnim
            simp only [hps, arrSig, PrimSig.uniqueIf, Bool.false_and, DeepCtx.addOwn,
              Γ₃, DeepCtx.arrOpMayShareRead, ↓reduceIte] at hdx hnim
            have himX := ((DeepCtx.clearNonImmDun_ctx Γ₃a).2 x).mp hdx |>.1
            change Γ₃a.ctx.isImm x = true at himX
            have hctxImm : (Γ₃a.clearNonImmDun.ctx.addOwn x 1).isImm x = Γ₃a.ctx.isImm x := rfl
            rw [hctxImm, himX] at hnim; cases hnim
          · -- `get`: `result = .borrowed _` ⇒ `Γ' = Γ₃.setBorrow x` ⇒ `Γ₃.isDun x = true`, impossible since `x ∉ live`!
            rw [hΓ'Eq] at hdx
            simp only [hps, arrSig, PrimSig.uniqueIf, DeepCtx.setBorrow, Γ₃, Γ₃a,
              DeepCtx.arrOpMayShareRead, Bool.false_eq_true, ↓reduceIte] at hdx
            have hx0 := hsub1 x hdx
            rw [st.not_isDun_of_fresh hx] at hx0; cases hx0
          · rw [hΓ'Eq] at hnim
            simp [hps, arrSig, PrimSig.uniqueIf, DeepCtx.setImmDun, Ctx.isImm,
              Ctx.setImmUniq, Ctx.setImm, Src.NatSet.insert, Src.NatMap.contains,
              Src.NatMap.get?_insert] at hnim
      | list ps =>
        obtain ⟨rfl, hlcSome, us, rfl, horig⟩ := eval_list_vals ht
        cases hlcEq : lc with
        | none => simp [hlcEq] at hlcSome
        | some pair =>
          obtain ⟨nilC, consC⟩ := pair
          rw [hlcEq] at hownEv
          rw [evalArr_list (hlcEq ▸ ht)] at hownEv
          have hconsNil : consumedVals (arrSig .toList).args vs = [] :=
            consumedVals_nil_of vs (by simp [arrSig])
          rw [hconsNil] at hownEv
          cases hall : allocList nilC consC H us with
          | none => simp [hall] at hownEv
          | some p =>
            obtain ⟨r, H1⟩ := p
            have hdrop : Rc.dropAll H1 [] = some H1 := by rw [Rc.dropAll.eq_def]
            simp only [hall, hdrop, Option.map_some, Result.ofOption,
              Result.ok.injEq, Prod.mk.injEq] at hownEv
            obtain ⟨rfl, rfl⟩ := hownEv
            have husAvoid : ∀ u, u ∈ us → ∀ k, st.localIso keepDun k → u ≠ .loc k := by
              intro u hu k hk
              have hkdF : ∀ y, ¬ keepDun y := fun y h => by simp [keepDun, DeepCtx.arrOpMayShareRead] at h
              have havArg : ∀ a, a ∈ vs → ∀ j, st.localIso keepDun j → a ≠ .loc j := by
                intro a ha j hj
                rcases hj with hp | ⟨s, cls, u', hrs, hsl⟩ | ⟨y, _, hky, _⟩
                · exact hargNoIso a ha j hp
                · exact hargNoSlot a ha s cls u' j hrs hsl
                · exact False.elim (hkdF y hky)
              rcases horig u hu with hcm | ⟨a, ha, _, fs, hfs, hmf⟩ | ⟨nC, cC, _, a, ha, _, fs, hfs, hmf⟩ | ⟨_, rfl⟩
              · rw [hconsNil] at hcm; cases hcm
              · exact hisoCl.asArr_avoid (havArg a ha) hfs hmf k hk
              · exact hisoCl.asListAux_avoid (H.size + 1) (havArg a ha) hfs u hmf k hk
              · intro h; cases h
            obtain ⟨hpL, _, _⟩ := IsoPreserved.allocList hisoCl husAvoid hall
            obtain ⟨_, hcl0', hrIso⟩ := IsoPreserved.allocList st.isoClosed
              (fun u hu k hk => husAvoid u hu k (Or.inl hk)) hall
            refine ⟨hpL, hcl0', hrIso, fun hdx hnim => ?_⟩
            rw [hΓ'Eq] at hdx hnim
            simp only [hps, arrSig, PrimSig.uniqueIf, Bool.false_and, DeepCtx.addOwn,
              Γ₃, DeepCtx.arrOpMayShareRead, ↓reduceIte] at hdx hnim
            have himX := ((DeepCtx.clearNonImmDun_ctx Γ₃a).2 x).mp hdx |>.1
            change Γ₃a.ctx.isImm x = true at himX
            have hctxImm : (Γ₃a.clearNonImmDun.ctx.addOwn x 1).isImm x = Γ₃a.ctx.isImm x := rfl
            rw [hctxImm, himX] at hnim; cases hnim
      | arr ps =>
        obtain ⟨us, rfl, horig⟩ := eval_arr_vals ht
        rw [evalArr_arr ht] at hownEv
        -- Every `u ∈ us` avoids `st.localIso keepDun`.
        have husAvoid : ∀ u, u ∈ us → ∀ k, st.localIso keepDun k → u ≠ .loc k := by
          intro u hu k hk
          cases hsh : DeepCtx.arrOpMayShareRead op with
          | true =>
            have hkdF : ∀ y, ¬ keepDun y := fun y h => by simp [keepDun, hsh] at h
            have havArg : ∀ a, a ∈ vs → ∀ j, st.localIso keepDun j → a ≠ .loc j := by
              intro a ha j hj
              rcases hj with hp | ⟨s, cls, u', hrs, hsl⟩ | ⟨y, _, hky, _⟩
              · exact hargNoIso a ha j hp
              · exact hargNoSlot a ha s cls u' j hrs hsl
              · exact False.elim (hkdF y hky)
            rcases horig u hu with hcm | ⟨a, ha, _, fs, hfs, hmf⟩ | ⟨_, _, _, a, ha, _, fs, hfs, hmf⟩ | ⟨_, rfl⟩
            · exact hconsNoLoc u hcm k hk
            · exact hisoCl.asArr_avoid (havArg a ha) hfs hmf k hk
            · exact hisoCl.asListAux_avoid (H.size + 1) (havArg a ha) hfs u hmf k hk
            · intro h; cases h
          | false =>
            have hnsO := arr_nonShare_elem_origin hsh ht (.val u) (List.mem_map.mpr ⟨u, hu, rfl⟩)
            obtain ⟨u', hEq', hcases⟩ := hnsO
            cases hEq'
            rcases hcases with hcm | ⟨a, haC, fs, hfs, hmf⟩ | ⟨_, rfl⟩
            · exact hconsNoLoc u hcm k hk
            · exact hisoCl.asArr_avoid (hconsNoLoc a haC) hfs hmf k hk
            · intro h; cases h
        cases hus : us with
        | nil =>
          subst us
          rw [placeArr_nil] at hownEv
          cases hda : Rc.dropAll H (consumedVals (arrSig op).args vs) with
          | none => simp [hda, Result.ofOption] at hownEv
          | some H1 =>
            simp only [hda, Option.map_some, Result.ofOption, Result.ok.injEq, Prod.mk.injEq] at hownEv
            obtain ⟨rfl, rfl⟩ := hownEv
            obtain ⟨hpD, _⟩ := IsoPreserved.dropAll H (consumedVals (arrSig op).args vs) hisoCl hconsNoLoc hda
            obtain ⟨_, hcl0'⟩ := IsoPreserved.dropAll H (consumedVals (arrSig op).args vs) st.isoClosed
              (fun u hu k hk => hconsNoLoc u hu k (Or.inl hk)) hda
            refine ⟨hpD, hcl0', (fun _ _ h => by cases h), fun hdx _ => ?_⟩
            -- `v = .ctor0 (Fir.arrInfo 0)`: get `UniqVal` from `flat'.uniqOk x`!
            have hsubX : Γ'.ctx.isUniq x = true := by
              have hresArr : (arrSig op).result = .fresh true := (eval_origin ht).1
              rw [hΓ'Eq] at hdx ⊢
              simp only [hsigRes, PrimSig.uniqueIf, hresArr] at hdx ⊢
              cases hcv : ctor0Valid F.ctors (Fir.arrInfo 0) with
              | true =>
                simp only [Bool.true_and]
                cases Γ.arrResultIsDun op args allCD <;>
                  simp [Ctx.isUniq, Ctx.addUniqOwn,
                    Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert]
              | false =>
                -- `result = .fresh false` ⇒ `Γ' = Γ₃.addOwn x 1`, so `Γ₃.isDun x = true`, impossible since `x ∉ live`!
                simp only [hcv, Bool.true_and, DeepCtx.addOwn] at hdx
                have hx0 : Γ.isDun x = true := by
                  have h3a : Γ₃a.isDun x = true := by
                    cases hsh : DeepCtx.arrOpMayShareRead op with
                    | true =>
                      simp only [Γ₃, hsh, ↓reduceIte] at hdx
                      exact ((DeepCtx.clearNonImmDun_ctx Γ₃a).2 x).mp hdx |>.2
                    | false => simp only [Γ₃, hsh, Bool.false_eq_true, ↓reduceIte] at hdx; exact hdx
                  have h1x : Γ₁.isDun x = true := by
                    cases hrl : (arrSig op).release <;> simp [Γ₃a, hrl, DeepCtx.release] at h3a <;> exact h3a
                  exact hsub1 x h1x
                have hkX : Γ.ctx.known x = true := by
                  obtain ⟨hmeta, _, _, _⟩ := st.flat.uniqOk x (st.dunSubUniq x hx0)
                  cases hi : Γ.ctx.isImm x with
                  | true => simp [Ctx.known_eq, hi]
                  | false =>
                    have ht1 := (hmeta hi).1
                    simp only [Ctx.known_eq, Ctx.tokens_eq] at ht1 ⊢
                    cases ho : Γ.ctx.own.get? x with
                    | none => simp [ho] at ht1
                    | some _ => simp [Src.NatMap.contains, ho]
                exact absurd (st.flat.known x hkX) hx
            obtain ⟨_, v', hv', hvu'⟩ := flat'.uniqOk x hsubX
            rw [Src.NatMap.get?_insert_self] at hv'
            have : v' = .ctor0 (Fir.arrInfo 0) := (Option.some.inj hv').symm; subst v'
            exact ⟨hvu', fun _ hr => False.elim (ReachFromVal.imm_false (fun _ h => by cases h) hr)⟩
        | cons u0 us' =>
          subst us
          cases hin : inPlace H op vs with
          | some pr =>
            obtain ⟨l, removed⟩ := pr
            rw [placeArr_inPlace hin] at hownEv
            obtain ⟨b, others, hcl, hcons, _, hrem⟩ := inPlace_spec hin ht
            cases hrc : Rc.reuseCell H l (arrBody (u0 :: us')) with
            | none => simp [placeInPlace, hrc] at hownEv
            | some rp =>
              obtain ⟨r, H₁⟩ := rp
              cases hd₂ : Rc.dropAll H₁ removed with
              | none => simp [placeInPlace, hrc, hd₂, Option.map, Result.ofOption] at hownEv
              | some H₂ =>
                simp only [placeInPlace, hrc, hd₂, Option.map_some,
                  Result.ofOption, Result.ok.injEq, Prod.mk.injEq] at hownEv
                obtain ⟨rfl, rfl⟩ := hownEv
                obtain ⟨hrEq, _⟩ := reuseCell_of_some hcl hrc
                subst r
                have hnl : ¬ st.localIso keepDun l := fun hl =>
                  hconsNoLoc (.loc l) (by rw [hcons]; exact List.mem_cons_self) l hl rfl
                have hbf : ∀ k, st.localIso keepDun k → refsIn k (arrBody (u0 :: us')).fields = 0 := by
                  intro k hk
                  exact refsIn_zero_of_avoid (fun u hu => husAvoid u hu k hk)
                obtain ⟨hp1, hcl1⟩ := IsoPreserved.reuseCell hisoCl hnl hbf hrc
                obtain ⟨_, hcl01⟩ := IsoPreserved.reuseCell st.isoClosed (fun hl => hnl (Or.inl hl))
                  (fun k hk => hbf k (Or.inl hk)) hrc
                have hremAvoid : ∀ u, u ∈ removed → ∀ k, st.localIso keepDun k → u ≠ .loc k :=
                  fun u hu => hisoCl.field_avoid hnl hcl (hrem u hu)
                obtain ⟨hp2, _⟩ := IsoPreserved.dropAll H₁ removed hcl1 hremAvoid hd₂
                obtain ⟨_, hcl02⟩ := IsoPreserved.dropAll H₁ removed hcl01
                  (fun u hu k hk => hremAvoid u hu k (Or.inl hk)) hd₂
                refine ⟨hp1.trans hp2, hcl02, fun k hk hEq => ?_, fun hdx _ => ?_⟩
                · cases hEq; have := st.isoClosed.1 H.size hk; omega
                · -- `Γ'.isDun x = true`: extract `ctor0Valid` + `arrResultIsDun = true`, hence `allCD = true`!
                  have hresArr : (arrSig op).result = .fresh true := (eval_origin ht).1
                  have hconds : ctor0Valid F.ctors (Fir.arrInfo 0) = true ∧
                      Γ.arrResultIsDun op args allCD = true := by
                    rw [hΓ'Eq] at hdx
                    simp only [hsigRes, PrimSig.uniqueIf, hresArr] at hdx
                    cases hcv : ctor0Valid F.ctors (Fir.arrInfo 0) with
                    | false =>
                      simp only [hcv, Bool.true_and, DeepCtx.addOwn] at hdx
                      have hx0 : Γ.isDun x = true := by
                        have h3a : Γ₃a.isDun x = true := by
                          cases hsh : DeepCtx.arrOpMayShareRead op with
                          | true => simp only [Γ₃, hsh, ↓reduceIte] at hdx; exact ((DeepCtx.clearNonImmDun_ctx Γ₃a).2 x).mp hdx |>.2
                          | false => simp only [Γ₃, hsh, Bool.false_eq_true, ↓reduceIte] at hdx; exact hdx
                        have h1x : Γ₁.isDun x = true := by
                          cases hrl : (arrSig op).release <;> simp [Γ₃a, hrl, DeepCtx.release] at h3a <;> exact h3a
                        exact hsub1 x h1x
                      have hkX : Γ.ctx.known x = true := by
                        obtain ⟨hmeta, _, _, _⟩ := st.flat.uniqOk x (st.dunSubUniq x hx0)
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
                      simp only [hcv, Bool.true_and] at hdx
                      cases hdA : Γ.arrResultIsDun op args allCD with
                      | true => exact ⟨rfl, rfl⟩
                      | false =>
                        simp only [hdA, Bool.false_eq_true, ↓reduceIte, DeepCtx.addUniqOwn] at hdx
                        have hx0 : Γ.isDun x = true := by
                          have h3a : Γ₃a.isDun x = true := by
                            cases hsh : DeepCtx.arrOpMayShareRead op with
                            | true => simp only [Γ₃, hsh, ↓reduceIte] at hdx; exact ((DeepCtx.clearNonImmDun_ctx Γ₃a).2 x).mp hdx |>.2
                            | false => simp only [Γ₃, hsh, Bool.false_eq_true, ↓reduceIte] at hdx; exact hdx
                          have h1x : Γ₁.isDun x = true := by
                            cases hrl : (arrSig op).release <;> simp [Γ₃a, hrl, DeepCtx.release] at h3a <;> exact h3a
                          exact hsub1 x h1x
                        have hkX : Γ.ctx.known x = true := by
                          obtain ⟨hmeta, _, _, _⟩ := st.flat.uniqOk x (st.dunSubUniq x hx0)
                          cases hi : Γ.ctx.isImm x with
                          | true => simp [Ctx.known_eq, hi]
                          | false =>
                            have ht1 := (hmeta hi).1
                            simp only [Ctx.known_eq, Ctx.tokens_eq] at ht1 ⊢
                            cases ho : Γ.ctx.own.get? x with
                            | none => simp [ho] at ht1
                            | some _ => simp [Src.NatMap.contains, ho]
                        exact absurd (st.flat.known x hkX) hx
                  have hallCD : allCD = true := by
                    have h2 := hconds.2
                    cases op with
                    | set | push | pop => exact h2
                    | empty | replicate | size | get | append | extract | copySlice | ofList
                    | toList | toLimbs | ofLimbs => simp [inPlace] at hin
                  have huX : Γ'.ctx.isUniq x = true := by
                    rw [hΓ'Eq]; simp [hsigRes, PrimSig.uniqueIf, hresArr, hconds.1, hconds.2,
                      DeepCtx.addDunOwn, Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert,
                      Src.NatMap.contains, Src.NatMap.get?_insert]
                  obtain ⟨_, v', hv', hvu'⟩ := flat'.uniqOk x huX
                  rw [Src.NatMap.get?_insert_self] at hv'
                  have : v' = .loc H.size := (Option.some.inj hv').symm; subst v'
                  exact inPlace_dun_result hin ht hrc hd₂ hbal₀ hs₁ hfreshExt hfreshEdge hfreshOwned
                    (takeConsumedDun_deepUniq st.dunOk hvs htcD hallCD) hvu'
          | none =>
            rw [placeArr_copy hin] at hownEv
            have hcopy : placeCopy H op vs (u0 :: us') = .ok (v, H') := hownEv
            unfold placeCopy at hownEv
            cases hinc : incList H (u0 :: us') with
            | none => simp [hinc] at hownEv
            | some H₁ =>
              simp only [hinc] at hownEv
              let H₂ := (H₁.alloc .rc (arrBody (u0 :: us'))).2
              let r := (H₁.alloc .rc (arrBody (u0 :: us'))).1
              cases hd₂ : Rc.dropAll H₂ (consumedVals (arrSig op).args vs) with
              | none => simp [H₂, hd₂, Option.map, Result.ofOption] at hownEv
              | some H₃ =>
                simp only [H₂, hd₂, Option.map_some, Result.ofOption, Result.ok.injEq,
                  Prod.mk.injEq] at hownEv
                obtain ⟨rfl, rfl⟩ := hownEv
                obtain ⟨hp1, hcl1⟩ := IsoPreserved.incList hisoCl husAvoid hinc
                obtain ⟨_, hcl01⟩ := IsoPreserved.incList st.isoClosed
                  (fun u hu k hk => husAvoid u hu k (Or.inl hk)) hinc
                have hbf : ∀ k, st.localIso keepDun k → refsIn k (arrBody (u0 :: us')).fields = 0 :=
                  fun k hk => refsIn_zero_of_avoid (fun u hu => husAvoid u hu k hk)
                obtain ⟨hp2, hcl2⟩ := IsoPreserved.alloc hcl1 (b := arrBody (u0 :: us')) hbf
                obtain ⟨_, hcl02⟩ := IsoPreserved.alloc hcl01 (b := arrBody (u0 :: us'))
                  (fun k hk => hbf k (Or.inl hk))
                obtain ⟨hp3, _⟩ := IsoPreserved.dropAll H₂ (consumedVals (arrSig op).args vs) hcl2 hconsNoLoc hd₂
                obtain ⟨_, hcl03⟩ := IsoPreserved.dropAll H₂ (consumedVals (arrSig op).args vs) hcl02
                  (fun u hu k hk => hconsNoLoc u hu k (Or.inl hk)) hd₂
                have hsz1 : H₁.size = H.size := by
                  have haux : ∀ (H0 H0' : Heap nc) (xs : List RVal), incList H0 xs = some H0' →
                      H0'.size = H0.size := by
                    intro H0 H0' xs
                    induction xs generalizing H0 with
                    | nil => intro h; cases h; rfl
                    | cons a as ih =>
                      intro h; unfold incList at h
                      cases hi : Rc.inc H0 a 1 with
                      | none => simp [hi] at h
                      | some Hm =>
                        simp only [hi, bind, Option.bind] at h
                        exact (ih Hm h).trans (changeCount_sameBodies hi).1.symm
                  exact haux H H₁ (u0 :: us') hinc
                refine ⟨(hp1.trans hp2).trans hp3, hcl03, fun k hk hEq => ?_, fun hdx _ => ?_⟩
                · simp only [Heap.alloc, RVal.loc.injEq] at hEq
                  have hlt := st.isoClosed.1 k hk
                  simp only [Heap.size] at hlt hsz1; omega
                · -- `Γ'.isDun x = true` in `placeCopy`: `.replicate` (imm fill), `.set` (boxed nat index), or `.push` (empty array)!
                  have hresArr : (arrSig op).result = .fresh true := (eval_origin ht).1
                  have hconds : ctor0Valid F.ctors (Fir.arrInfo 0) = true ∧
                      Γ.arrResultIsDun op args allCD = true := by
                    rw [hΓ'Eq] at hdx
                    simp only [hsigRes, PrimSig.uniqueIf, hresArr] at hdx
                    cases hcv : ctor0Valid F.ctors (Fir.arrInfo 0) with
                    | false =>
                      simp only [hcv, Bool.true_and, DeepCtx.addOwn] at hdx
                      have hx0 : Γ.isDun x = true := by
                        have h3a : Γ₃a.isDun x = true := by
                          cases hsh : DeepCtx.arrOpMayShareRead op with
                          | true => simp only [Γ₃, hsh, ↓reduceIte] at hdx; exact ((DeepCtx.clearNonImmDun_ctx Γ₃a).2 x).mp hdx |>.2
                          | false => simp only [Γ₃, hsh, Bool.false_eq_true, ↓reduceIte] at hdx; exact hdx
                        have h1x : Γ₁.isDun x = true := by
                          cases hrl : (arrSig op).release <;> simp [Γ₃a, hrl, DeepCtx.release] at h3a <;> exact h3a
                        exact hsub1 x h1x
                      have hkX : Γ.ctx.known x = true := by
                        obtain ⟨hmeta, _, _, _⟩ := st.flat.uniqOk x (st.dunSubUniq x hx0)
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
                      simp only [hcv, Bool.true_and] at hdx
                      cases hdA : Γ.arrResultIsDun op args allCD with
                      | true => exact ⟨rfl, rfl⟩
                      | false =>
                        simp only [hdA, Bool.false_eq_true, ↓reduceIte, DeepCtx.addUniqOwn] at hdx
                        have hx0 : Γ.isDun x = true := by
                          have h3a : Γ₃a.isDun x = true := by
                            cases hsh : DeepCtx.arrOpMayShareRead op with
                            | true => simp only [Γ₃, hsh, ↓reduceIte] at hdx; exact ((DeepCtx.clearNonImmDun_ctx Γ₃a).2 x).mp hdx |>.2
                            | false => simp only [Γ₃, hsh, Bool.false_eq_true, ↓reduceIte] at hdx; exact hdx
                          have h1x : Γ₁.isDun x = true := by
                            cases hrl : (arrSig op).release <;> simp [Γ₃a, hrl, DeepCtx.release] at h3a <;> exact h3a
                          exact hsub1 x h1x
                        have hkX : Γ.ctx.known x = true := by
                          obtain ⟨hmeta, _, _, _⟩ := st.flat.uniqOk x (st.dunSubUniq x hx0)
                          cases hi : Γ.ctx.isImm x with
                          | true => simp [Ctx.known_eq, hi]
                          | false =>
                            have ht1 := (hmeta hi).1
                            simp only [Ctx.known_eq, Ctx.tokens_eq] at ht1 ⊢
                            cases ho : Γ.ctx.own.get? x with
                            | none => simp [ho] at ht1
                            | some _ => simp [Src.NatMap.contains, ho]
                        exact absurd (st.flat.known x hkX) hx
                  have huX : Γ'.ctx.isUniq x = true := by
                    rw [hΓ'Eq]; simp [hsigRes, PrimSig.uniqueIf, hresArr, hconds.1, hconds.2,
                      DeepCtx.addDunOwn, Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert,
                      Src.NatMap.contains, Src.NatMap.get?_insert]
                  obtain ⟨_, v', hv', hvu'⟩ := flat'.uniqOk x huX
                  rw [Src.NatMap.get?_insert_self] at hv'
                  have : v' = r := (Option.some.inj hv').symm; subst v'
                  have hdA := hconds.2
                  cases op with
                  | empty =>
                    match vs, ht with
                    | [_], ht =>
                      simp only [List.map, Src.ArrOp.eval] at ht
                      split at ht
                      · simp only [Result.ok.injEq, Own.pmodel, Own.PVal.arr.injEq] at ht; cases ht
                      · cases ht
                    | [], ht | _ :: _ :: _, ht => simp [Src.ArrOp.eval] at ht
                  | replicate =>
                    match args, hdA, hvs, ht with
                    | [nArg, fillArg], hdA, hvs, ht =>
                      simp only [DeepCtx.arrResultIsDun] at hdA
                      cases hnA : Own.evalArg ρo nArg with
                      | none => simp [Own.evalArgs, hnA] at hvs
                      | some vn =>
                        cases hfA : Own.evalArg ρo fillArg with
                        | none => simp [Own.evalArgs, hnA, hfA] at hvs
                        | some vfill =>
                          have hvsEq : [vn, vfill] = vs := by simpa [Own.evalArgs, hnA, hfA] using hvs
                          subst vs
                          simp only [List.map, Src.ArrOp.eval] at ht
                          split at ht
                          · next n _ =>
                            simp only [Result.ok.injEq, Own.pmodel, Own.PVal.arr.injEq] at ht
                            have hrep : u0 :: us' = List.replicate n vfill :=
                              map_val_inj (by rw [List.map_replicate]; exact ht.symm)
                            have himmFill : ImmUniq F.ctors vfill strictCtor0 := by
                              cases fillArg with
                              | lit _ | erased =>
                                simp only [Own.evalArg, Option.some.injEq] at hfA; subst vfill
                                exact ⟨(fun _ h => by cases h), trivial⟩
                              | var fy =>
                                simp only [DeepCtx.isImmArg, Bool.and_eq_true] at hdA
                                obtain ⟨v1, hv1, himm1⟩ := st.flat.immOk fy hdA.1
                                have : v1 = vfill := Option.some.inj (hv1.symm.trans hfA); subst v1
                                obtain ⟨v2, hv2, hd2⟩ := st.dunOk fy hdA.2
                                have : v2 = vfill := Option.some.inj (hv2.symm.trans hfA); subst v2
                                refine ⟨himm1, ?_⟩
                                cases vfill with
                                | loc l => exact absurd rfl (himm1 l)
                                | ctor0 _ => exact hd2.1
                                | lit _ | erased => trivial
                            have hincEq : H₁ = H := Option.some.inj (hinc.symm.trans
                              (incList_imm (fun u hu => by rw [hrep] at hu; rw [List.eq_of_mem_replicate hu]; exact himmFill.1)))
                            subst hincEq
                            have hdropEq : H₃ = H₂ := Option.some.inj (hd₂.symm.trans
                              (dropAll_imm (fun u hu => by
                                simp only [consumedVals, arrSig, List.mem_singleton] at hu
                                subst hu; exact himmFill.1)))
                            subst hdropEq
                            apply DeepUniqVal.of_imm_fields_alloc hvu'
                            intro u hu; simp only [arrBody] at hu
                            rw [hrep] at hu; rw [List.eq_of_mem_replicate hu]; exact himmFill
                          · cases ht
                    | [], hdA, _, _ | [_], hdA, _, _ | _ :: _ :: _ :: _, hdA, _, _ =>
                      simp [DeepCtx.arrResultIsDun] at hdA
                  | set =>
                    have hallCD : allCD = true := hdA
                    have hconsD := takeConsumedDun_deepUniq st.dunOk hvs htcD hallCD
                    match vs, ht, hin, hs₁, hd₂ with
                    | [a, i, val], ht, hin, hs₁, hd₂ =>
                      simp only [List.map, Src.ArrOp.eval] at ht
                      split at ht
                      · next xs n hxs hn =>
                        obtain ⟨fs, hfs, rfl⟩ := pmodel_asArr_val hxs
                        split at ht
                        · next hlt =>
                          simp only [Result.ok.injEq, Own.pmodel, Own.PVal.arr.injEq] at ht
                          have hsetUs : u0 :: us' = fs.set n val :=
                            map_val_inj (by rw [List.map_set]; exact ht.symm)
                          have hdA0 := hconsD a (by simp [consumedVals, arrSig])
                          have hdVal := hconsD val (by simp [consumedVals, arrSig])
                          cases a with
                          | lit _ | erased => simp [RVal.asArr] at hfs
                          | ctor0 c =>
                            simp only [RVal.asArr] at hfs
                            split at hfs
                            · simp only [Option.some.injEq] at hfs; subst hfs; simp at hlt
                            · cases hfs
                          | loc l =>
                            obtain ⟨b, hcl, _, _, _⟩ := hdA0.1
                            have hfb := asArr_cell hcl hfs; subst hfb
                            have hlt' : n < b.fields.length := by simpa using hlt
                            have hget : b.fields[n]? = some b.fields[n] := List.getElem?_eq_getElem hlt'
                            have hs1' : SameRefs owned ([.loc l, val] ++ owned₁) := by
                              simpa [consumedVals, arrSig] using hs₁
                            have hinc' : incList H (b.fields.set n val) = some H₁ := by
                              rw [← hsetUs]; exact hinc
                            have hd2' : Rc.dropAll (H₁.alloc .rc (arrBody (b.fields.set n val))).2 [.loc l, val] = some H₃ := by
                              rw [← hsetUs]; simpa [H₂, consumedVals, arrSig] using hd₂
                            have hvu'' : UniqVal F.ctors H₃ external (owned' ++ slotVals)
                                (H₁.alloc .rc (arrBody (b.fields.set n val))).1 strictCtor0 := by
                              rw [← hsetUs]; exact hvu'
                            have hres := placeCopy_set_dun hcl hget st.flat.counts hs1' hdA0 hdVal hinc' hd2' hvu''
                            rw [← hsetUs] at hres; exact hres
                        · cases ht
                      · cases ht
                    | [], ht, _, _, _ | [_], ht, _, _, _ | [_, _], ht, _, _, _ | _ :: _ :: _ :: _ :: _, ht, _, _, _ =>
                      simp [Src.ArrOp.eval] at ht
                  | pop =>
                    have hallCD : allCD = true := hdA
                    have hconsD := takeConsumedDun_deepUniq st.dunOk hvs htcD hallCD
                    match vs, ht, hin with
                    | [a], ht, hin =>
                      simp only [List.map, Src.ArrOp.eval] at ht
                      split at ht
                      · next xs hxs =>
                        obtain ⟨fs, hfs, rfl⟩ := pmodel_asArr_val hxs
                        simp only [Result.ok.injEq, Own.pmodel, Own.PVal.arr.injEq] at ht
                        have hdropL : u0 :: us' = fs.dropLast :=
                          map_val_inj (by rw [List.map_dropLast]; exact ht.symm)
                        have hdA0 := hconsD a (by simp [consumedVals, arrSig])
                        cases a with
                        | lit _ | erased => simp [RVal.asArr] at hfs
                        | ctor0 c =>
                          simp only [RVal.asArr] at hfs
                          split at hfs
                          · simp only [Option.some.injEq] at hfs; subst hfs; simp at hdropL
                          · cases hfs
                        | loc l =>
                          obtain ⟨b, hcl, _, _, _⟩ := hdA0.1
                          have hfb := asArr_cell hcl hfs; subst hfb
                          cases hgl : b.fields.getLast? with
                          | some last => simp [inPlace, uniqueBody, hcl, hgl] at hin
                          | none =>
                            have : b.fields = [] := List.getLast?_eq_none_iff.mp hgl
                            rw [this] at hdropL; cases hdropL
                      · cases ht
                    | [], ht, _ | _ :: _ :: _, ht, _ => simp [Src.ArrOp.eval] at ht
                  | push =>
                    have hallCD : allCD = true := hdA
                    have hconsD := takeConsumedDun_deepUniq st.dunOk hvs htcD hallCD
                    match vs, ht, hin, hcopy with
                    | [a, val], ht, hin, hcopy =>
                      simp only [List.map, Src.ArrOp.eval] at ht
                      split at ht
                      · next xs hxs =>
                        obtain ⟨fs, hfs, rfl⟩ := pmodel_asArr_val hxs
                        simp only [Result.ok.injEq, Own.pmodel, Own.PVal.arr.injEq] at ht
                        have happ : u0 :: us' = fs ++ [val] :=
                          map_val_inj (by rw [List.map_append]; exact ht.symm)
                        have hdA0 := hconsD a (by simp [consumedVals, arrSig])
                        have hdVal := hconsD val (by simp [consumedVals, arrSig])
                        cases a with
                        | lit _ | erased => simp [RVal.asArr] at hfs
                        | loc l =>
                          obtain ⟨b, hcl, _, _, _⟩ := hdA0.1
                          simp [inPlace, uniqueBody, hcl] at hin
                        | ctor0 c =>
                          simp only [RVal.asArr] at hfs
                          split at hfs
                          · simp only [Option.some.injEq] at hfs; subst fs
                            simp only [List.nil_append, List.cons.injEq] at happ
                            obtain ⟨rfl, rfl⟩ := happ
                            have hcopy' : placeCopy H .push [.ctor0 (Fir.arrInfo 0), u0] [u0] = .ok (r, H₃) := by
                              unfold placeCopy at hcopy ⊢
                              have hdaEq : ∀ Hm : Heap nc, Rc.dropAll Hm [.ctor0 c, u0] = Rc.dropAll Hm [.ctor0 (Fir.arrInfo 0), u0] := fun Hm => by
                                rw [Rc.dropAll.eq_def (pending := [.ctor0 c, u0]),
                                  Rc.dropAll.eq_def (pending := [.ctor0 (Fir.arrInfo 0), u0])]
                                simp only [Rc.releaseOne]
                              simpa only [consumedVals, arrSig, hdaEq] using hcopy
                            exact placeCopy_push_empty_dun hdVal hcopy' hvu'
                          · cases hfs
                      · cases ht
                    | [], ht, _, _ | [_], ht, _, _ | _ :: _ :: _ :: _, ht, _, _ =>
                      simp [Src.ArrOp.eval] at ht
                  | size | get | append | extract | copySlice | ofList | toList | toLimbs | ofLimbs =>
                    simp [DeepCtx.arrResultIsDun] at hdA
    obtain ⟨hpresAll, hisoCl', hvNoIso, hvDun⟩ := hMain
    have hiso : IsoPreserved H H' iso := hpresAll.mono (fun _ h => Or.inl h)
    -- `dunSubUniq`, `dunOk`, `isoNoVar`, `isoNoSlot`, `stack`, `scope` for `Γ'`.
    have hsub1U := takeConsumedDun_dunSubUniq st.dunSubUniq htcD
    have hsub3a : ∀ y, Γ₃a.isDun y = true → Γ₃a.ctx.isUniq y = true := by
      intro y hy
      cases hrl : (arrSig op).release <;> simp [Γ₃a, hrl, DeepCtx.release] at hy ⊢ <;> exact hsub1U y hy
    have hsub3 : ∀ y, Γ₃.isDun y = true → Γ₃.ctx.isUniq y = true := by
      intro y hy
      cases hsh : DeepCtx.arrOpMayShareRead op with
      | true =>
        simp only [Γ₃, hsh, ↓reduceIte] at hy ⊢
        exact hsub3a y (((DeepCtx.clearNonImmDun_ctx Γ₃a).2 y).mp hy).2
      | false =>
        simp only [Γ₃, hsh, Bool.false_eq_true, ↓reduceIte] at hy ⊢
        exact hsub3a y hy
    have hsub' : ∀ y, Γ'.isDun y = true → Γ'.ctx.isUniq y = true := by
      intro y hy
      rw [hΓ'Eq] at hy ⊢
      cases hres : (primSig F.ctors (.arr op) args.length nc).result with
      | imm =>
        simp only [hres] at hy ⊢
        by_cases hyx : y = x
        · subst y; simp [DeepCtx.setImmDun, Ctx.isUniq, Ctx.setImmUniq, Src.NatSet.insert,
            Src.NatMap.contains, Src.NatMap.get?_insert]
        · simp only [DeepCtx.isDun, DeepCtx.setImmDun, Src.NatSet.insert, Src.NatMap.contains,
            Src.NatMap.get?_insert_ne _ _ hyx] at hy
          simp only [DeepCtx.setImmDun, Ctx.isUniq, Ctx.setImmUniq, Src.NatSet.insert,
            Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx]
          exact hsub3 y hy
      | fresh u =>
        cases u with
        | false => simp only [hres, DeepCtx.addOwn] at hy ⊢; exact hsub3 y hy
        | true =>
          simp only [hres] at hy ⊢
          cases hda : Γ.arrResultIsDun op args allCD with
          | true =>
            simp only [hda, ↓reduceIte] at hy ⊢
            by_cases hyx : y = x
            · subst y; simp [Ctx.isUniq, Ctx.uniq_markDun, Ctx.addUniqOwn, Src.NatSet.insert,
                Src.NatMap.contains, Src.NatMap.get?_insert]
            · simp only [DeepCtx.isDun, DeepCtx.addDunOwn, Src.NatSet.insert, Src.NatMap.contains,
                Src.NatMap.get?_insert_ne _ _ hyx] at hy
              simp only [Ctx.isUniq, Ctx.uniq_markDun, Ctx.addUniqOwn, Src.NatSet.insert,
                Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx]
              exact hsub3 y hy
          | false =>
            simp only [hda, Bool.false_eq_true, ↓reduceIte] at hy ⊢
            by_cases hyx : y = x
            · subst y; simp [Ctx.isUniq, Ctx.uniq_markDun, Ctx.addUniqOwn, Src.NatSet.insert,
                Src.NatMap.contains, Src.NatMap.get?_insert]
            · simp only [Ctx.isUniq, Ctx.uniq_markDun, Ctx.addUniqOwn, Src.NatSet.insert,
                Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx]
              exact hsub3 y hy
      | borrowed _ =>
        simp only [hres] at hy ⊢
        exact hsub3 y hy
    have hdun' : ∀ y, Γ'.isDun y = true →
        ∃ u, (ρo.insert x v).get? y = some u ∧
          DeepUniqVal F.ctors H' external (owned' ++ slotVals) u strictCtor0 := by
      apply st.transportDun keepDun flat' hpresAll hsub'
      intro y hyd hnim
      by_cases hyx : y = x
      · subst y; exact Or.inr ⟨v, Src.NatMap.get?_insert_self .., hvDun hyd hnim⟩
      · left
        have hy3 : Γ₃.isDun y = true := by
          rw [hΓ'Eq] at hyd
          cases hres : (primSig F.ctors (.arr op) args.length nc).result with
          | imm =>
            simp only [hres, DeepCtx.isDun, DeepCtx.setImmDun, Src.NatSet.insert,
              Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx] at hyd
            exact hyd
          | fresh u =>
            cases u with
            | false => simp only [hres, DeepCtx.addOwn] at hyd; exact hyd
            | true =>
              simp only [hres] at hyd
              cases hda : Γ.arrResultIsDun op args allCD with
              | true =>
                simp only [hda, ↓reduceIte] at hyd
                simpa [DeepCtx.isDun, DeepCtx.addDunOwn, Src.NatSet.insert,
                  Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx] using hyd
              | false => simp only [hda, Bool.false_eq_true, ↓reduceIte, DeepCtx.addUniqOwn] at hyd; exact hyd
          | borrowed _ =>
            simp only [hres, DeepCtx.setBorrow] at hyd
            exact hyd
        have hnim3 : Γ₃.ctx.isImm y = false := by
          rw [hΓ'Eq] at hnim
          cases hres : (primSig F.ctors (.arr op) args.length nc).result with
          | imm =>
            simp only [hres] at hnim
            simpa [DeepCtx.setImmDun, Ctx.isImm, Ctx.setImmUniq, Ctx.setImm,
              Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx] using hnim
          | fresh u =>
            cases u with
            | false => simp only [hres] at hnim; exact hnim
            | true =>
              simp only [hres] at hnim
              cases hda : Γ.arrResultIsDun op args allCD with
              | true => exact hnim
              | false => exact hnim
          | borrowed _ =>
            simp only [hres] at hnim
            simpa [DeepCtx.setBorrow, Ctx.isImm, Ctx.setBorrow, Src.NatMap.contains,
              Src.NatMap.get?_erase, hyx] using hnim
        have hshF : DeepCtx.arrOpMayShareRead op = false := by
          cases hsh : DeepCtx.arrOpMayShareRead op with
          | false => rfl
          | true =>
            simp only [Γ₃, hsh, ↓reduceIte] at hy3 hnim3
            have him3a := ((DeepCtx.clearNonImmDun_ctx Γ₃a).2 y).mp hy3 |>.1
            change Γ₃a.ctx.isImm y = true at him3a
            rw [show Γ₃a.clearNonImmDun.ctx.isImm y = Γ₃a.ctx.isImm y from rfl, him3a] at hnim3
            cases hnim3
        have hy1 : Γ₁.isDun y = true := by
          simp only [Γ₃, hshF, Bool.false_eq_true, ↓reduceIte] at hy3
          cases hrl : (arrSig op).release <;> simp [Γ₃a, hrl, DeepCtx.release] at hy3 <;> exact hy3
        have hnim1 : Γ₁.ctx.isImm y = false := by
          simp only [Γ₃, hshF, Bool.false_eq_true, ↓reduceIte] at hnim3
          cases hrl : (arrSig op).release <;> simp [Γ₃a, hrl, DeepCtx.release] at hnim3 <;> exact hnim3
        exact ⟨by simp [keepDun, hshF, hy1], hsub1 y hy1, (hwk₁.isImm y).symm.trans hnim1,
          Src.NatMap.get?_insert_ne _ _ hyx⟩
    have hctx3rset : Γ₃.ctx.rset = Γ.ctx.rset := by
      have h3a : Γ₃a.ctx.rset = Γ₁.ctx.rset := by dsimp only [Γ₃a]; cases (arrSig op).release <;> rfl
      have h3 : Γ₃.ctx.rset = Γ₃a.ctx.rset := by dsimp only [Γ₃]; cases DeepCtx.arrOpMayShareRead op <;> rfl
      exact (h3.trans h3a).trans hwk₁.rset
    have hctx3pbrw : Γ₃.ctx.pbrw = Γ.ctx.pbrw := by
      have h3a : Γ₃a.ctx.pbrw = Γ₁.ctx.pbrw := by dsimp only [Γ₃a]; cases (arrSig op).release <;> rfl
      have h3 : Γ₃.ctx.pbrw = Γ₃a.ctx.pbrw := by dsimp only [Γ₃]; cases DeepCtx.arrOpMayShareRead op <;> rfl
      exact (h3.trans h3a).trans hwk₁.pbrw
    have hrsetEq : Γ'.ctx.rset = Γ.ctx.rset := by
      rw [hΓ'Eq]
      cases (primSig F.ctors (.arr op) args.length nc).result with
      | imm => exact hctx3rset
      | fresh u =>
        cases u with
        | false => exact hctx3rset
        | true => cases Γ.arrResultIsDun op args allCD <;> exact hctx3rset
      | borrowed _ => exact hctx3rset
    have hpbrwEq : Γ'.ctx.pbrw = Γ.ctx.pbrw := by
      rw [hΓ'Eq]
      cases (primSig F.ctors (.arr op) args.length nc).result with
      | imm => exact hctx3pbrw
      | fresh u =>
        cases u with
        | false => exact hctx3pbrw
        | true => cases Γ.arrResultIsDun op args allCD <;> exact hctx3pbrw
      | borrowed _ => exact hctx3pbrw
    refine ⟨⟨flat', hisoCl', fun k hk y hy => ?_,
      fun k hk s hs => st.isoNoSlot k hk s (by rw [← hrsetEq]; exact hs),
      hsub', hdun', by rw [hpbrwEq]; exact st.stack.bind x v w hx, st.scope.bind x⟩,
      hreach, hiso⟩
    by_cases hyx : y = x
    · subst y; rw [Src.NatMap.get?_insert_self]
      intro h; exact hvNoIso k hk (Option.some.inj h)
    · rw [Src.NatMap.get?_insert_ne _ _ hyx]
      apply st.isoNoVar k hk y
      apply hwk₁.avail
      have hav3 : Γ₃.ctx.avail y = true := by
        rw [hΓ'Eq] at hy
        cases hres : (primSig F.ctors (.arr op) args.length nc).result with
        | imm =>
          simp only [hres, DeepCtx.setImmDun, Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq,
            Ctx.borrowed_eq, Ctx.isPbrw, Ctx.setImmUniq, Ctx.setImm, Src.NatSet.insert,
            Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx, Src.NatMap.get?_erase, hyx] at hy ⊢
          exact hy
        | fresh u =>
          cases u with
          | false =>
            simp only [hres, DeepCtx.addOwn, Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq,
              Ctx.borrowed_eq, Ctx.isPbrw, Ctx.addOwn, Src.NatMap.get?_insert_ne _ _ hyx] at hy ⊢
            exact hy
          | true =>
            simp only [hres] at hy
            cases hda : Γ.arrResultIsDun op args allCD with
            | true =>
              simp only [Ctx.avail_eq, Ctx.markDun,
                Ctx.isImm,
                Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw, Ctx.addUniqOwn, Ctx.addOwn,
                Src.NatMap.get?_insert_ne _ _ hyx] at hy ⊢
              exact hy
            | false =>
              simp only [Ctx.avail_eq,
                Ctx.markDun,
                Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw, Ctx.addUniqOwn, Ctx.addOwn,
                Src.NatMap.get?_insert_ne _ _ hyx] at hy ⊢
              exact hy
        | borrowed _ =>
          simp only [hres, DeepCtx.setBorrow, Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq,
            Ctx.borrowed_eq, Ctx.isPbrw, Ctx.setBorrow, Src.NatMap.get?_insert_ne _ _ hyx] at hy ⊢
          exact hy
      have hav3a : Γ₃a.ctx.avail y = true := by
        cases hsh : DeepCtx.arrOpMayShareRead op <;> simp [Γ₃, hsh, DeepCtx.clearNonImmDun] at hav3 <;> exact hav3
      cases hrl : (arrSig op).release with
      | false => simp [Γ₃a, hrl] at hav3a; exact hav3a
      | true =>
        simp only [Γ₃a, hrl, ↓reduceIte, DeepCtx.release] at hav3a
        -- Every borrowed var in `Γ₁.ctx` has epoch `≤ Γ₁.ctx.epoch`.
        have he1 : ∀ z e, Γ₁.ctx.brw.get? z = some e → e ≤ Γ₁.ctx.epoch := by
          intro z e hz
          rw [hwk₁.epoch]
          exact st.flat.epochs z e (by rw [← hwk₁.brw]; exact hz)
        simp only [Ctx.avail_eq, Ctx.isImm, Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw,
          Ctx.release, Bool.or_eq_true] at hav3a ⊢
        rcases hav3a with ((hi | htk) | hb) | hpb
        · exact Or.inl (Or.inl (Or.inl hi))
        · exact Or.inl (Or.inl (Or.inr htk))
        · have := he1 y (Γ₁.ctx.epoch + 1) (eq_of_beq hb); omega
        · exact Or.inr hpb

/-! ## Section 3: Join declarations and jumps (`DeepOwnedStack`, `DeepOwnedState.declare`, `deep_jump_body`) -/

theorem DeepOwnedStack.rebind {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known} {Δ : JCtx}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool} {pbrw : Src.NatSet}
    {ρf : Fir.Env} {ρo : Own.Env} {live : List Var} {lex : Joins}
    {Jf : List Fir.JEntry} {Jo : List JEntry}
    (h : DeepOwnedStack (nc := nc) borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
      pbrw ρf ρo live lex Jf Jo)
    (ps : List Var) (vs : List RVal) (ws : List Fir.Val) (hf : fresh live ps = true) :
    DeepOwnedStack (nc := nc) borrows uniqs duns retUniq retDun ctors known Δ jUniqs jDuns strictCtor0
      pbrw (Fir.bindAll ρf ps ws) (Own.bindAll ρo ps vs) (live ++ ps) lex Jf Jo := by
  cases h with
  | nil => exact .nil _ _ _ _
  | cons entry oview fview tail =>
    refine .cons entry (oview.rebind ps vs hf) (fun x hx => ?_) tail
    rw [Fir.Proof.bindAll_get_notin (fresh_avoids hf (oview.order.subset hx))]
    exact fview x hx

theorem DeepOwnedEntry.after_stack {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {Δ Δd : JCtx}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool} {pbrw : Src.NatSet} {Γd : DeepCtx}
    {lexd captured : List Var} {older : Joins} {restf : List Fir.JEntry} {resto : List JEntry}
    {ef : Fir.JEntry} {eo : JEntry}
    (entry : DeepOwnedEntry (nc := nc) borrows uniqs duns retUniq retDun ctors K Δ Δd pbrw Γd lexd
      captured restf ef eo jUniqs jDuns strictCtor0)
    (tail : DeepOwnedStack (nc := nc) borrows uniqs duns retUniq retDun ctors K Δ jUniqs jDuns strictCtor0
      Γd.ctx.pbrw ef.env eo.env lexd older restf resto)
    (hn : lexd.Nodup) (hf : Plain.fresh lexd ef.params = true) (vs : List RVal) (ws : List Fir.Val) :
    DeepOwnedStack (nc := nc) borrows uniqs duns retUniq retDun ctors K
      (if ef.isRec then Δd.insert ef.id captured else Δd) jUniqs jDuns strictCtor0
      Γd.ctx.pbrw (Fir.bindAll ef.env ef.params ws) (Own.bindAll eo.env eo.params vs)
      (lexd ++ ef.params) (if ef.isRec then (ef.id, lexd) :: older else older)
      (ef.after restf) (eo.after resto) := by
  have tail' : DeepOwnedStack (nc := nc) borrows uniqs duns retUniq retDun ctors K
      (if ef.isRec then Δd.insert ef.id captured else Δd) jUniqs jDuns strictCtor0 Γd.ctx.pbrw
      ef.env eo.env lexd older restf resto := by
    apply tail.transfer
    intro e he
    rw [← entry.agree e he]
    split
    · exact Src.NatMap.get?_insert_ne _ _ (entry.fresh e he)
    · rfl
  rw [entry.params]
  cases hr : ef.isRec with
  | false =>
    have hro : eo.isRec = false := by rw [entry.isRec]; exact hr
    simp only [Fir.JEntry.after, JEntry.after, hr, hro, Bool.false_eq_true, ↓reduceIte]
    simp only [hr, Bool.false_eq_true, ↓reduceIte] at tail'
    exact tail'.rebind ef.params vs ws hf
  | true =>
    have hro : eo.isRec = true := by rw [entry.isRec]; exact hr
    simp only [Fir.JEntry.after, JEntry.after, ite_eq_left hr, ite_eq_left hro]
    simp only [ite_eq_left hr] at tail'
    have entry' : DeepOwnedEntry (nc := nc) borrows uniqs duns retUniq retDun ctors K
        (Δd.insert ef.id captured) Δd Γd.ctx.pbrw Γd lexd captured restf
        { ef with charged := true } { eo with charged := true } jUniqs jDuns strictCtor0 :=
      ⟨entry.id, rfl, entry.params, entry.isRec, entry.erases, entry.typed, entry.imm,
        entry.immIn, entry.pbrwIn, fun _ h => h, entry.sub, entry.nodup,
        Src.NatMap.get?_insert_self ..,
        fun e he => (Src.NatMap.get?_insert_ne _ _ (entry.fresh e he)).symm, entry.fresh⟩
    have oview : CaptureView eo.env (Own.bindAll eo.env ef.params vs) lexd (lexd ++ ef.params) :=
      (CaptureView.declare eo.env lexd hn).rebind ef.params vs hf
    exact .cons entry' oview
      (fun x hx => (Fir.Proof.bindAll_get_notin (ρf := ef.env) (ws := ws) (fresh_avoids hf hx)).symm) tail'

theorem DeepOwnedState.declare {functions : Signatures} {H : Heap nc} {external : Nat → Nat}
    {live : List Var} {Γ : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal}
    {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    {j : Fir.JoinId} {ps captured : List Var} {rec : Bool} {body : Code}
    (hnd : nodupVars captured = true) (hneed : Γ.ctx.needCaptured j captured = .ok ())
    (htyped : checkDeepCode (if rec then Δ.insert j captured else Δ)
      (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j [])) body
      borrows uniqs duns retUniq retDun ctors K jUniqs jDuns strictCtor0 nc = .ok ())
    (hnone : (stackArities Jf).lookup j = none) (hf : fresh live ps = true)
    (hb : scopeOk functions (live ++ ps)
      (if rec then (j, ps.length) :: stackArities Jf else stackArities Jf) (eraseCode body) = true) :
    DeepOwnedState functions H external live Γ ρf ρo owned ((j, live) :: lex) (Δ.insert j captured)
      ({ id := j, charged := false, env := ρf, params := ps, body := eraseCode body, isRec := rec } :: Jf)
      ({ id := j, charged := false, env := ρo, params := ps, body, isRec := rec } :: Jo)
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0 := by
  have hfresh := lookup_none_fresh hnone
  have hcap := Ctx.needCaptured_avail hneed
  have entry : DeepOwnedEntry (nc := nc) borrows uniqs duns retUniq retDun ctors K
      (Δ.insert j captured) Δ Γ.ctx.pbrw Γ live captured Jf
      { id := j, charged := false, env := ρf, params := ps, body := eraseCode body, isRec := rec }
      { id := j, charged := false, env := ρo, params := ps, body, isRec := rec }
      jUniqs jDuns strictCtor0 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, htyped, fun x hx => ?_, fun x hx => st.flat.known x ?_,
      fun x hx => st.flat.known x ?_, fun _ h => h,
      fun c hc => st.flat.known c (Ctx.avail_known (hcap c hc)), nodupVars_nodup hnd,
      Src.NatMap.get?_insert_self .., fun e he => (Src.NatMap.get?_insert_ne _ _ (hfresh e he)).symm,
      hfresh⟩
    · obtain ⟨v, hv, himm⟩ := st.flat.immOk x hx
      obtain ⟨v', w, hv', hw, hd⟩ := st.flat.den x (by simp [Ctx.avail_eq, hx])
      have : v' = v := Option.some.inj (hv'.symm.trans hv); subst this
      have himmU : Γ.ctx.isUniq x = true → ImmUniq ctors v' strictCtor0 := fun hux => by
        obtain ⟨_, u', hu', hvu⟩ := st.flat.uniqOk x hux
        have : u' = v' := Option.some.inj (hu'.symm.trans hv); subst this
        refine ⟨himm, ?_⟩
        cases u' with
        | loc l => exact absurd rfl (himm l)
        | ctor0 c => exact hvu
        | lit _ | erased => trivial
      exact ⟨v', w, hv, hw, himm, himmU, fun hdx => ⟨st.dunSubUniq x hdx, himmU (st.dunSubUniq x hdx)⟩,
        fun H' => den_imm himm hd⟩
    · simp [Ctx.known_eq, hx]
    · simp [Ctx.known_eq, hx]
  exact { st with
    stack := .cons entry (CaptureView.declare ρo live st.flat.distinct) (fun _ _ => rfl)
      (st.stack.transfer (fun e he => Src.NatMap.get?_insert_ne _ _ (hfresh e he)))
    scope := .cons
      (e := { id := j, charged := false, env := ρf, params := ps, body := eraseCode body, isRec := rec })
      (List.Sublist.refl _) ⟨hf, hb⟩ st.scope }

private theorem bindAll_get_entryUniqueParams_deep {y : Var} :
    ∀ (ρ : Own.Env) (ps : List Var) (us : List Bool) (vs : List RVal),
      ps.Nodup → vs.length = ps.length → y ∈ Ctx.entryUniqueParams ps us →
      ∃ v, (Own.bindAll ρ ps vs).get? y = some v ∧ v ∈ selectUniqueVals [] us vs
  | _, [], _, _, _, _, hm => by simp [Ctx.entryUniqueParams] at hm
  | _, _ :: _, [], _, _, _, hm => by simp [Ctx.entryUniqueParams] at hm
  | _, _ :: _, false :: _, [], _, hlen, _ => by simp at hlen
  | _, _ :: _, true :: _, [], _, hlen, _ => by simp at hlen
  | ρ, p :: ps, false :: us, u :: vs, hnd, hlen, hm => by
    simp only [Ctx.entryUniqueParams] at hm
    simp only [Own.bindAll, selectUniqueVals]
    exact bindAll_get_entryUniqueParams_deep (ρ.insert p u) ps us vs (List.nodup_cons.mp hnd).2
      (by simpa using hlen) hm
  | ρ, p :: ps, true :: us, u :: vs, hnd, hlen, hm => by
    obtain ⟨hpNot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [Ctx.entryUniqueParams, List.mem_cons] at hm
    simp only [Own.bindAll, selectUniqueVals]
    rcases hm with rfl | hm'
    · refine ⟨u, ?_, List.mem_cons_self⟩
      rw [get_bindAll_untouched _ _ _ _ hpNot, Src.NatMap.get?_insert_self]
    · obtain ⟨v, hv, hmem⟩ :=
        bindAll_get_entryUniqueParams_deep (ρ.insert p u) ps us vs hnd' (by simpa using hlen) hm'
      exact ⟨v, hv, List.mem_cons_of_mem u hmem⟩

private theorem entryUniqueParams_zipAnd_sub :
    ∀ (ps : List Var) (us ds : List Bool) (y : Var),
      y ∈ Ctx.entryUniqueParams ps (zipAnd us ds) → y ∈ Ctx.entryUniqueParams ps us
  | [], _, _, _, h => by simp [Ctx.entryUniqueParams] at h
  | _ :: _, [], _, _, h => by simp [zipAnd, Ctx.entryUniqueParams] at h
  | _ :: _, _ :: _, [], _, h => by simp [zipAnd, Ctx.entryUniqueParams] at h
  | p :: ps, u :: us, d :: ds, y, h => by
    cases u with
    | false =>
      simp only [zipAnd, Bool.false_and, Ctx.entryUniqueParams] at h ⊢
      exact entryUniqueParams_zipAnd_sub ps us ds y h
    | true =>
      cases d with
      | false =>
        simp only [zipAnd, Bool.and_false, Ctx.entryUniqueParams] at h ⊢
        exact List.mem_cons_of_mem _ (entryUniqueParams_zipAnd_sub ps us ds y h)
      | true =>
        simp only [zipAnd, Bool.and_true, Ctx.entryUniqueParams, List.mem_cons] at h ⊢
        rcases h with rfl | h'
        · exact Or.inl rfl
        · exact Or.inr (entryUniqueParams_zipAnd_sub ps us ds y h')

private theorem takeOwnedUniqueArgs_nil_nil : ∀ (Γ : Ctx) (args : List Arg),
    Γ.takeOwnedUniqueArgs [] [] args = Γ.takeArgs args
  | _, [] => rfl
  | _, .lit _ :: as => takeOwnedUniqueArgs_nil_nil _ as
  | _, .erased :: as => takeOwnedUniqueArgs_nil_nil _ as
  | Γ, .var x :: as => by
    simp only [Ctx.takeOwnedUniqueArgs, Ctx.takeArgs, Ctx.takeArg]
    cases Γ.take x <;> simp [bind, Except.bind, takeOwnedUniqueArgs_nil_nil]

theorem deep_jump_body {functions : Signatures} {H : Heap nc} {external : Nat → Nat}
    {live : List Var} {Γ : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal}
    {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun ctors K iso slots slotVals jUniqs jDuns strictCtor0)
    {j : Fir.JoinId} {args : List Arg} {captured : List Var} {Γ₁ Γ₂ : DeepCtx} {what : String}
    (hΔ : Δ.get? j = some captured)
    (h1 : Γ.takeOwnedUniqDunArgs [] (jUniqs.getD j [])
        (zipAnd (jUniqs.getD j []) (jDuns.getD j [])) args = .ok Γ₁)
    (h2 : Γ₁.takeVars captured = .ok Γ₂) (h3 : Γ₂.ctx.closed what = .ok ())
    {ef : Fir.JEntry} {restf : List Fir.JEntry} (hl : Fir.lookupJ j Jf = some (ef, restf)) :
    ∃ (vs : List RVal) (ws : List Fir.Val) (eo : JEntry) (resto : List JEntry),
      Own.evalArgs ρo args = some vs ∧ Fir.evalArgs ρf args = some ws ∧
      vs.length = ws.length ∧ lookupJ j Jo = some (eo, resto) ∧ eo.params = ef.params ∧
      eo.charged = ef.charged ∧
      (ws.length = ef.params.length →
        ∃ (Δb : JCtx) (Γb : DeepCtx) (lexd : List Var) (lexb : Joins) (owned' : List RVal),
          DeepOwnedState functions H external (lexd ++ ef.params) Γb
            (Fir.bindAll ef.env ef.params ws) (Own.bindAll eo.env eo.params vs) owned' lexb Δb
            (ef.after restf) (eo.after resto) borrows uniqs duns retUniq retDun ctors K iso
            .leaf [] jUniqs jDuns strictCtor0 ∧
          checkDeepCode Δb Γb eo.body borrows uniqs duns retUniq retDun ctors K jUniqs jDuns
            strictCtor0 nc = .ok () ∧
          eraseCode eo.body = ef.body ∧
          scopeOk functions (lexd ++ ef.params) (stackArities (ef.after restf)) ef.body = true) := by
  obtain ⟨lexd, captured', older, Δd, Γd, eo, resto, hlo, entry, oview, fview, tail, escope,
    tscope⟩ := st.stack.lookup st.scope hl
  have hid := Fir.lookupJ_id hl
  have hc : captured' = captured := by
    have := entry.here; rw [hid, hΔ] at this; exact (Option.some.inj this).symm
  subst captured'
  obtain ⟨h1c, _⟩ := DeepCtx.takeOwnedUniqDunArgs_ctx h1
  obtain ⟨h2c, _⟩ := DeepCtx.takeVars_ctx h2
  have h1jmp : (if (jUniqs.getD j []).isEmpty then Γ.ctx.takeArgs args
      else Γ.ctx.takeOwnedUniqueArgs [] (jUniqs.getD j []) args) = .ok Γ₁.ctx := by
    cases hju : jUniqs.getD j [] with
    | nil =>
      rw [hju] at h1c
      simpa only [List.isEmpty_nil, ↓reduceIte, ← takeOwnedUniqueArgs_nil_nil] using h1c
    | cons _ _ => simpa only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hju] using h1c
  obtain ⟨vs, ws, owned₁, hvs, hws, hds, inv₁, hs₁, hw₁, hUv, havArgs⟩ :=
    takeOwnedUniqueArgs_jmp_sem st.flat h1jmp
  have hDv := takeOwnedUniqDunArgs_deepUniq st.dunOk hvs h1
  obtain ⟨cvs, owned₂, hcvs, havail, inv₂, hs₂, hw₂⟩ := takeVars_sem inv₁ h2c
  obtain ⟨toks₂, htok₂, hr₂⟩ := inv₂.roots
  have hnil := closed_nil htok₂ h3
  subst hnil
  have ho₂ := EnvRoots.nil_inv hr₂
  subst ho₂
  obtain ⟨skeys, hsk, hsroots⟩ := st.flat.slotRoots
  have hsnil := (hsk.same (hw₂.trans hw₁).rset).closed_nil (closed_rset h3)
  subst hsnil
  have hsv := EnvRoots.nil_inv hsroots
  subst hsv
  have hvsNoIso : ∀ k, iso k → ∀ v, v ∈ vs → v ≠ .loc k := fun k hk =>
    evalArgs_avoid (fun y hy => st.isoNoVar k hk y hy) havArgs hvs
  refine ⟨vs, ws, eo, resto, hvs, hws, hds.length, hlo, entry.params, entry.charged, fun hlen => ?_⟩
  let p : Var → Bool := fun c => !Γd.ctx.isImm c
  have hsubC : ∀ c, c ∈ captured → c ∈ lexd := entry.sub
  have hsav : ∀ c, c ∈ lexd → eo.env.get? c = ρo.get? c := oview.agree
  obtain ⟨cvsF, hcF, hsF⟩ := EnvRoots.filter p hcvs (fun c hc hpc => by
    have hi : Γd.ctx.isImm c = true := by simpa [p] using hpc
    obtain ⟨v, _, hv, _, himm, _, _, _⟩ := entry.imm c hi
    exact ⟨v, by rw [← hsav c (hsubC c hc)]; exact hv, himm⟩)
  have hfilt : ∀ c, c ∈ captured.filter p → c ∈ lexd := fun c hc => hsubC c ((List.mem_filter.mp hc).1)
  have hnlex : lexd.Nodup := oview.captured_nodup
  have hfreshF : fresh (captured.filter p) ef.params = true := fresh_mono escope.1 hfilt
  have hnodupE : (Γd.ctx.entered captured ef.params).Nodup :=
    fresh_nodup_append (entry.nodup.filter p) hfreshF
  have hcF' : EnvRoots eo.env (captured.filter p) cvsF := hcF.congr (fun c hc => hsav c (hfilt c hc))
  have hvlen : vs.length = ef.params.length := hds.length.trans hlen
  have hroots : EnvRoots (Own.bindAll eo.env eo.params vs) (Γd.ctx.entered captured ef.params)
      (cvsF ++ vs) := by
    rw [entry.params]; exact hcF'.bindAll ef.params vs hvlen hfreshF
  have hrefs : SameRefs owned (cvsF ++ vs) := by
    have h0 : SameRefs owned (vs ++ cvsF) :=
      hs₁.trans (SameRefs.append (SameRefs.refl vs) (hs₂.trans (by simpa using hsF)))
    exact h0.trans (SameRefs.comm vs cvsF)
  have hbal : Balance H external ((cvsF ++ vs) ++ []) := by
    simpa using hrefs.balance (by simpa using st.flat.counts)
  have hdenF : EnvDen H (captured.filter p) ef.env eo.env := by
    intro c hc
    have hcC : c ∈ captured := (List.mem_filter.mp hc).1
    obtain ⟨v, w, hv, hw, hd⟩ := inv₁.den c (havail c hcC)
    exact ⟨v, w, by rw [hsav c (hsubC c hcC)]; exact hv, by rw [fview c (hsubC c hcC)]; exact hw, hd⟩
  have hdenB := hdenF.bindAll ef.params hds hvlen
  have hbody : ∀ x, x ∈ lexd → (Own.bindAll eo.env eo.params vs).get? x = eo.env.get? x ∧
      (Fir.bindAll ef.env ef.params ws).get? x = ef.env.get? x := by
    intro x hx
    have hnp : x ∉ ef.params := fresh_avoids escope.1 hx
    refine ⟨?_, Fir.Proof.bindAll_get_notin hnp⟩
    rw [entry.params]; exact get_bindAll_untouched eo.env ef.params vs x hnp
  let us := jUniqs.getD ef.id []
  let ds := jDuns.getD ef.id []
  have hus_eq : us = jUniqs.getD j [] := by simp [us, hid]
  have hds_eq : ds = jDuns.getD j [] := by simp [ds, hid]
  have htokB := Ctx.Tokens.enterWith Γd.ctx captured ef.params us hnodupE
  have hown : ∀ y, (Γd.ctx.enterWith captured ef.params us).own.contains y = true →
      y ∈ Γd.ctx.entered captured ef.params := fun y hy => Ctx.ownHas_ofList hnodupE hy
  have hbrwB : ∀ y, (Γd.ctx.enterWith captured ef.params us).brw.get? y = none := fun _ => rfl
  have hbindParamMem : ∀ y v, y ∈ ef.params → (Own.bindAll eo.env eo.params vs).get? y = some v →
      v ∈ vs := by
    intro y v hy hv
    have hget : ∀ (ρ : Own.Env) (ps : List Var) (vals : List RVal),
        vals.length = ps.length → y ∈ ps → (Own.bindAll ρ ps vals).get? y = some v → v ∈ vals := by
      intro ρ ps
      induction ps generalizing ρ with
      | nil => intro _ _ hm; cases hm
      | cons q qs ih =>
        intro vals hlen' hm hv'
        cases vals with
        | nil => simp at hlen'
        | cons u us' =>
          by_cases hq : y ∈ qs
          · exact List.mem_cons_of_mem _ (ih (ρ.insert q u) us' (by simpa using hlen') hq hv')
          · rcases List.mem_cons.mp hm with rfl | hq'
            · simp only [Own.bindAll] at hv'
              rw [get_bindAll_untouched _ _ _ _ hq, Src.NatMap.get?_insert_self] at hv'
              cases hv'; exact List.mem_cons_self
            · exact absurd hq' hq
    rw [entry.params] at hv
    exact hget eo.env ef.params vs hvlen hy hv
  have hnodupAll := fresh_nodup_append hnlex escope.1
  have hpsNodup : ef.params.Nodup := (List.nodup_append.mp hnodupAll).2.1
  let Γb := Γd.enterWith captured ef.params us ds
  have hflat : OwnedState functions H external (lexd ++ ef.params) Γb.ctx
      (Fir.bindAll ef.env ef.params ws) (Own.bindAll eo.env eo.params vs) (cvsF ++ vs)
      [] .leaf [] [] borrows uniqs retUniq ctors K (fun _ => False) .leaf [] jUniqs strictCtor0 := by
    refine ⟨fun y hy => ?_, ⟨_, htokB, hroots⟩, ⟨[], Ctx.SlotKeys.empty rfl, rfl⟩, hbal,
      fun y hy => ?_, hnodupAll, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_,
      fun y e hy => ?_, fun _ _ hc => by simp [Γb, DeepCtx.enterWith, Ctx.enterWith, Src.NatMap.get?] at hc,
      fun _ _ _ _ hp => by simp [Γb, DeepCtx.enterWith, Ctx.enterWith, Src.NatMap.get?] at hp,
      fun _ _ _ hc => by simp [Γb, DeepCtx.enterWith, Ctx.enterWith, Src.NatMap.get?] at hc,
      fun _ _ _ _ _ _ hp => by simp [Γb, DeepCtx.enterWith, Ctx.enterWith, Src.NatMap.get?] at hp,
      fun y hy => ?_, fun _ _ _ hrs => by simp [Γb, DeepCtx.enterWith, Ctx.enterWith, Src.NatMap.get?] at hrs,
      IsoClosed.empty H, fun _ h => False.elim h,
      fun _ h => False.elim h, .nil _ _ _ _, .nil _,
      fun y hy => (Ctx.contains_foldl_insert_unit _ _ _).2 (Or.inl hy),
      fun y hy => by
        simp only [Γb, Ctx.isDun, DeepCtx.enterWith, Ctx.enterWith, contains_interSet,
          Bool.and_eq_true] at hy
        obtain ⟨v, _, hv, _, _, himmU, _, _⟩ := entry.imm y hy.1
        exact ⟨v, by rw [(hbody y (entry.immIn y hy.1)).1]; exact hv, DunVal.of_immUniq (himmU hy.2)⟩⟩
    · simp only [Γb, DeepCtx.enterWith, Ctx.avail_eq, Ctx.borrowed_eq, hbrwB, Bool.or_eq_true,
        decide_eq_true_eq] at hy
      rcases hy with ((hi | hp) | hb) | hpb
      · obtain ⟨v, w, hv, hw, _, _, _, hall⟩ := entry.imm y hi
        obtain ⟨h1', h2'⟩ := hbody y (entry.immIn y hi)
        exact ⟨v, w, by rw [h1']; exact hv, by rw [h2']; exact hw, hall H⟩
      · have hm : y ∈ Γd.ctx.entered captured ef.params := htokB.mem hp
        rw [entry.params]; exact hdenB y hm
      · simp at hb
      · have hpbΓ : Γ.ctx.isPbrw y = true := entry.pbrwSub y hpb
        obtain ⟨v, w, hv, hw, hd⟩ := st.flat.den y (by simp [Ctx.avail_eq, hpbΓ])
        have hlex := entry.pbrwIn y hpb
        obtain ⟨h1', h2'⟩ := hbody y hlex
        exact ⟨v, w, by rw [h1', hsav y hlex]; exact hv, by rw [h2', fview y hlex]; exact hw, hd⟩
    · simp only [Γb, DeepCtx.enterWith, Ctx.known_eq, hbrwB, Option.isSome_none, Bool.or_false,
        Bool.or_eq_true] at hy
      rcases hy with (hi | ho) | hpb
      · exact List.mem_append_left _ (entry.immIn y hi)
      · rcases List.mem_append.mp (hown y ho) with hm | hm
        · exact List.mem_append_left _ (hfilt y hm)
        · exact List.mem_append_right _ hm
      · exact List.mem_append_left _ (entry.pbrwIn y hpb)
    · obtain ⟨v, _, hv, _, himm, _, _, _⟩ := entry.imm y hy
      exact ⟨v, by rw [(hbody y (entry.immIn y hy)).1]; exact hv, himm⟩
    · simp [Γb, DeepCtx.enterWith, Ctx.borrowed_eq, hbrwB] at hy
    · have hpbΓ : Γ.ctx.isPbrw y = true := entry.pbrwSub y hy
      obtain ⟨v, hv, hreach⟩ := st.flat.pbrwOk y hpbΓ
      have hlex := entry.pbrwIn y hy
      exact ⟨v, by rw [(hbody y hlex).1, hsav y hlex]; exact hv, hreach⟩
    · simp [Γb, DeepCtx.enterWith, hbrwB] at hy
    · simp only [Γb, DeepCtx.enterWith, Ctx.isUniq, Ctx.enterWith, Ctx.contains_foldl_insert_unit,
        contains_interSet, Bool.and_eq_true] at hy
      rcases hy with ⟨hi, hu⟩ | hparam
      · obtain ⟨v, _, hv, _, _, himmU, _, _⟩ := entry.imm y hi
        exact ⟨(fun hc => by simp only [Γb, DeepCtx.enterWith, Ctx.isImm, Ctx.enterWith] at hc; rw [hi] at hc; cases hc),
          v, by rw [(hbody y (entry.immIn y hi)).1]; exact hv, (himmU hu).toUniqVal⟩
      · have hyP : y ∈ ef.params := Ctx.entryUniqueParams_mem hparam
        have hyNotLex : y ∉ lexd := fun hx => fresh_avoids escope.1 hx hyP
        have hyNotPbrw : (Γd.ctx.enterWith captured ef.params us).isPbrw y = false := by
          cases hpb : Γd.ctx.isPbrw y with
          | false => exact hpb
          | true => exact absurd (entry.pbrwIn y hpb) hyNotLex
        have hyTok : (Γd.ctx.enterWith captured ef.params us).tokens y = 1 := by
          rw [← htokB.count y]
          have hm : y ∈ Γd.ctx.entered captured ef.params := List.mem_append_right _ hyP
          have := Ctx.count_nodup hnodupE (y := y)
          simpa [hm] using this
        obtain ⟨v, hv, hvU⟩ := bindAll_get_entryUniqueParams_deep eo.env ef.params us vs hpsNodup hvlen hparam
        rw [hus_eq] at hvU
        have hvu : UniqVal ctors H external ((cvsF ++ vs) ++ []) v strictCtor0 :=
          (hUv v hvU).sameRefs (fun l => by simpa using hrefs l)
        refine ⟨fun _ => ⟨hyTok, hyNotPbrw⟩, v, ?_, hvu⟩
        rw [entry.params]; exact hv
  refine ⟨_, Γb, lexd, _, cvsF ++ vs, ⟨hflat, st.isoClosed, fun k hk y hy => ?_,
    fun _ _ _ hs => by simp [Γb, DeepCtx.enterWith, Ctx.enterWith, Src.NatMap.contains, Src.NatMap.get?] at hs,
    fun y hy => ?_, fun y hy => ?_,
    entry.after_stack tail hnlex escope.1 vs ws, StackScope.after escope tscope⟩,
    entry.typed, entry.erases, by rw [stackArities_after]; exact escope.2⟩
  · simp only [Γb, DeepCtx.enterWith, Ctx.avail_eq, Ctx.borrowed_eq, hbrwB, Bool.or_eq_true,
      decide_eq_true_eq] at hy
    rcases hy with ((hi | hp) | hb) | hpb
    · obtain ⟨v, _, hv, _, himm, _, _, _⟩ := entry.imm y hi
      rw [(hbody y (entry.immIn y hi)).1, hv]
      intro hEq; cases hEq; exact himm k rfl
    · have hm : y ∈ Γd.ctx.entered captured ef.params := htokB.mem hp
      rcases List.mem_append.mp hm with hm' | hm'
      · have hcC : y ∈ captured := (List.mem_filter.mp hm').1
        rw [(hbody y (hfilt y hm')).1, hsav y (hfilt y hm')]
        exact st.isoNoVar k hk y (hw₁.avail (havail y hcC))
      · intro hEq
        exact hvsNoIso k hk (.loc k) (hbindParamMem y (.loc k) hm' hEq) rfl
    · simp at hb
    · have hpbΓ : Γ.ctx.isPbrw y = true := entry.pbrwSub y hpb
      have hlex := entry.pbrwIn y hpb
      rw [(hbody y hlex).1, hsav y hlex]
      exact st.isoNoVar k hk y (by simp [Ctx.avail_eq, hpbΓ])
  · simp only [Γb, DeepCtx.isDun, DeepCtx.enterWith, Ctx.isUniq, Ctx.enterWith,
      Ctx.contains_foldl_insert_unit, contains_interSet, Bool.and_eq_true] at hy ⊢
    rcases hy with ⟨hi, hd⟩ | hparam
    · obtain ⟨_, _, _, _, _, _, hdu, _⟩ := entry.imm y hi
      exact Or.inl ⟨hi, (hdu hd).1⟩
    · exact Or.inr (entryUniqueParams_zipAnd_sub ef.params us ds y hparam)
  · simp only [Γb, DeepCtx.isDun, DeepCtx.enterWith, Ctx.contains_foldl_insert_unit,
      contains_interSet, Bool.and_eq_true] at hy
    rcases hy with ⟨hi, hd⟩ | hparam
    · obtain ⟨v, _, hv, _, himm, _, hdu, _⟩ := entry.imm y hi
      refine ⟨v, by rw [(hbody y (entry.immIn y hi)).1]; exact hv, ?_⟩
      exact ⟨(hdu hd).2.toUniqVal, fun _ hr => False.elim (ReachFromVal.imm_false himm hr)⟩
    · obtain ⟨v, hv, hvD⟩ :=
        bindAll_get_entryUniqueParams_deep eo.env ef.params (zipAnd us ds) vs hpsNodup hvlen hparam
      rw [hus_eq, hds_eq] at hvD
      have hdv0 := hDv v hvD
      refine ⟨v, by rw [entry.params]; exact hv, ?_⟩
      exact ⟨hdv0.1.sameRefs (fun l => by simpa using hrefs l), hdv0.2⟩


/-- **An array primitive under `DeepCtx`, against the source's step**, in either mode:
`deep_arr_step_base`, and for the big-`Nat` mode's `ofLimbs` `ofLimbs_step_true` on the flat state
with the binding of a read-only primitive's natural (`deep_bind_readOnly`). -/
theorem deep_arr_step {functions : Signatures} {H : Heap nc} {external : Nat → Nat}
    {live : List Var} {Γ Γ' : DeepCtx} {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal}
    {lex : Joins} {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List JEntry}
    {borrows : BorrowSigs} {uniqs : UniqSigs} {duns : DunSigs}
    {retUniq retDun : Bool} {F : Fir.Program} {iso : Nat → Prop}
    {slots : Src.NatMap RVal} {slotVals : List RVal}
    {jUniqs : JUniq} {jDuns : JDun} {strictCtor0 : Bool}
    (st : DeepOwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals jUniqs jDuns strictCtor0)
    {x : Var} (hx : x ∉ live) {op : Src.ArrOp} {args : List Arg}
    (hc : DeepCtx.primStepDeep Γ (.arr op) (primSig F.ctors (.arr op) args.length nc) x args = .ok Γ') :
    Fir.evalRhs F ρf (.prim (.arr op) args) = .stuck ∨
    (Fir.evalRhs F ρf (.prim (.arr op) args) = .trap ∧
      evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr op) args) = .trap) ∨
    ∃ w v H' owned',
      Fir.evalRhs F ρf (.prim (.arr op) args) = .ok w ∧
      evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr op) args) = .ok (v, H') ∧
      DeepOwnedState functions H' external (live ++ [x]) Γ' (ρf.insert x w) (ρo.insert x v) owned'
        lex Δ Jf Jo borrows uniqs duns retUniq retDun F.ctors F.known iso slots slotVals
        jUniqs jDuns strictCtor0 ∧
      ReachablePreserved H H' external ∧ IsoPreserved H H' iso := by
  by_cases hbase : nc = false ∨ op ≠ .ofLimbs
  · exact deep_arr_step_base st hx hbase hc
  have hnc : nc = true := by
    have h : ¬nc = false := fun h => hbase (Or.inl h)
    simpa using h
  have hop : op = .ofLimbs := Classical.byContradiction fun h => hbase (Or.inr h)
  subst hnc hop
  obtain ⟨hprimC, Γ₁, allCD, _, htcD, _, hEq'⟩ := DeepCtx.primStepDeep_ctx hc
  rcases ofLimbs_step_true st.flat hx hprimC with hstuck | ⟨hft, hot⟩ |
      ⟨w, v, H', owned', hw, hev, flat', hreach, _⟩
  · exact Or.inl hstuck
  · exact Or.inr (Or.inl ⟨hft, hot⟩)
  rw [primSig_ofLimbs_true, takeConsumedDun_noConsume Γ args (by simp)] at htcD
  simp only [Except.ok.injEq, Prod.mk.injEq] at htcD
  obtain ⟨rfl, rfl⟩ := htcD
  have hΓ'Eq : Γ' = (Γ.markImmDun [.read] args).addUniqOwn x := by
    simpa [primSig_ofLimbs_true, DeepCtx.arrOpMayShareRead, DeepCtx.arrResultIsDun,
      Ctx.freshDun, DeepCtx.addUniqOwn] using hEq'
  have hPrimHeap : (H' = H ∧ ImmVal v) ∨ ∃ n, (v, H') = H.alloc .rc (Own.natBody n) := by
    cases hvs : Own.evalArgs ρo args with
    | none => simp [evalRhs_arrN, hvs, Result.ofOption, Result.bind] at hev
    | some vs =>
    let lc := Fir.listCtors F.ctors F.known
    cases ht : Src.ArrOp.eval (Own.pmodel H lc) .ofLimbs (vs.map .val) with
    | ok pv =>
      cases pv with
      | list ps =>
        obtain ⟨hop, _⟩ := eval_list_vals ht
        cases hop
      | arr ps =>
        obtain ⟨hres, _⟩ : ResultOrigin H lc .ofLimbs vs (.arr ps) := eval_origin ht
        cases hres
      | val u =>
        obtain ⟨hnil, hu⟩ : ResultOrigin H lc .ofLimbs vs (.val u) := eval_origin ht
        obtain ⟨n, rfl⟩ : ∃ n, u = .lit (.nat n) := by
          rcases hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hn⟩
          · cases h
          · cases h
          · cases h
          · exact hn
        have hev0 : evalArr H .ofLimbs vs lc = .ok (.lit (.nat n), H) := by
          rw [evalArr_val ht, hnil]; simp [Rc.dropAll, Result.ofOption]
        have hcomp : evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr .ofLimbs) args) =
            .ok (placeNat H n) := by
          rw [evalRhs_arrN, hvs]
          change evalArrN H .ofLimbs vs lc = _
          rw [evalArrN_ofLimbs_true, hev0]
        have hp : placeNat H n = (v, H') := Result.ok.inj (hcomp.symm.trans hev)
        by_cases hlt : n < natCellMin
        · simp only [placeNat, hlt, ↓reduceIte, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          exact Or.inl ⟨rfl, fun _ h => by cases h⟩
        · simp only [placeNat, hlt, ↓reduceIte] at hp
          exact Or.inr ⟨n, hp.symm⟩
    | _ =>
      rw [evalRhs_arrN, hvs] at hev
      change evalArrN H .ofLimbs vs lc = _ at hev
      rw [evalArrN_ofLimbs_true] at hev
      unfold evalArr at hev
      rw [ht] at hev
      simp at hev
  obtain ⟨v₁, H₁, owned₁, hev₁, st₁, hreach₁, hiso₁⟩ :=
    deep_bind_readOnly st hx { args := [.read], result := .fresh true, release := false } hev flat'
      hreach hΓ'Eq (Or.inr rfl) hPrimHeap
  exact Or.inr (Or.inr ⟨w, v₁, H₁, owned₁, hw, hev₁, st₁, hreach₁, hiso₁⟩)

end IxCC.Own.Plain
