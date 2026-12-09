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

private theorem reachFromVal_no_edge_eq {H : Heap nc} {u : RVal} {l : Nat}
    (hedge : edgeCount H l = 0) (hr : ReachFromVal H u l) : u = .loc l := by
  cases hr with
  | root hv => exact hv
  | @step p rc m b _ _ hcp hml =>
    have h1 := refsIn_fields_le hcp l
    have h2 := refsIn_pos hml
    omega

/-- In-place array update (`set`/`push`/`pop` with `allCD = true`): `DeepUniqVal` on the
reused result cell after `Rc.reuseCell` + `Rc.dropAll H₁ removed`. -/
private theorem inPlace_dun_result {ctors : List Lam.CtorInfo} {H H₁ H' : Heap nc}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {external : Nat → Nat}
    {owned owned₁ owned' slotVals : List RVal} {op : Src.ArrOp}
    {vs us removed : List RVal} {l : Nat} {strictCtor0 : Bool}
    (hin : inPlace H op vs = some (l, removed))
    (ht : op.eval (Own.pmodel H lc) (vs.map .val) = .ok (.arr (us.map .val)))
    (hrc : Rc.reuseCell H l (arrBody us) = some (.loc H.size, H₁))
    (hd₂ : Rc.dropAll H₁ removed = some H')
    (hbal₀ : Balance H external (consumedVals (arrSig op).args vs ++ (owned₁ ++ slotVals)))
    (hs₁ : SameRefs owned (consumedVals (arrSig op).args vs ++ owned₁))
    (hfreshExt : external H.size = 0) (hfreshEdge : edgeCount H H.size = 0)
    (hfreshOwned : refsIn H.size (owned ++ slotVals) = 0)
    (hconsDun : ∀ u, u ∈ consumedVals (arrSig op).args vs →
      DeepUniqVal ctors H external (owned ++ slotVals) u strictCtor0)
    (hu' : UniqVal ctors H' external (owned' ++ slotVals) (.loc H.size) strictCtor0) :
    DeepUniqVal ctors H' external (owned' ++ slotVals) (.loc H.size) strictCtor0 := by
  obtain ⟨b, others, hcl, hcons, hmass, hrem⟩ := inPlace_spec hin ht
  have hdL : DeepUniqVal ctors H external (owned ++ slotVals) (.loc l) strictCtor0 :=
    hconsDun (.loc l) (by rw [hcons]; exact List.mem_cons_self)
  obtain ⟨b', hcl', hextL, hedgeL, hrefsL⟩ := hdL.1
  have : b' = b := (Cell.live.inj (Option.some.inj (hcl'.symm.trans hcl))).2.2
  subst b'
  have hb_loc : Balance H external (.loc l :: (others ++ (owned₁ ++ slotVals))) := by
    have h := hbal₀; rw [hcons] at h; exact h
  have hmass' : ∀ k, refsIn k (b.fields ++ (others ++ (owned₁ ++ slotVals))) =
      refsIn k ((arrBody us).fields ++ (removed ++ (owned₁ ++ slotVals))) := by
    intro k; have := hmass k; simp only [arrBody, refsIn_append] at this ⊢; omega
  obtain ⟨H₁', hrc', hbal₁'⟩ := reuseCell_balance hcl hb_loc hmass'
  have hH1eq : H₁' = H₁ := (Prod.mk.inj (Option.some.inj (hrc'.symm.trans hrc))).2
  subst H₁'
  obtain ⟨_, hH₁⟩ := reuseCell_of_some hcl hrc
  have hfreshParts : refsIn H.size (consumedVals (arrSig op).args vs) = 0 ∧
      refsIn H.size owned₁ = 0 ∧ refsIn H.size slotVals = 0 := by
    rw [refsIn_append, hs₁ H.size, refsIn_append] at hfreshOwned; omega
  have hremFresh : refsIn H.size removed = 0 := refsIn_zero_of_avoid (fun v hv hEq => by
    subst hEq
    have h1 := refsIn_fields_le hcl H.size
    have h2 := refsIn_pos (hrem _ hv)
    omega)
  have hfreshUs : refsIn H.size us = 0 := by
    have h1 := refsIn_fields_le hcl H.size
    have h2 := hfreshParts.1
    rw [hcons] at h2; simp only [refsIn] at h2
    have h3 := hmass H.size
    omega
  have hedgeFresh₁ : edgeCount H₁ H.size = 0 := by
    rw [hH₁, reusedHeap, edgeCount_alloc]
    have hfree := edgeCount_free hcl H.size
    simp only [arrBody]; omega
  -- Every `u ∈ us` that is a `.loc` or `.ctor0` comes from either `b.fields` or `others`.
  have hus_from : ∀ u, u ∈ us → (∀ k, u = .loc k → u ∈ b.fields ∨ u ∈ others) ∧
      (∀ c, u = .ctor0 c → u ∈ b.fields ∨ u ∈ others) := by
    intro u hu
    constructor
    · intro k hEq; subst hEq
      have hp := refsIn_pos hu
      have hmk := hmass k
      by_cases hb0 : 0 < refsIn k b.fields
      · exact Or.inl (mem_of_refsIn_pos hb0)
      · have ho0 : 0 < refsIn k others := by omega
        exact Or.inr (mem_of_refsIn_pos ho0)
    · intro c hEq; subst hEq
      cases op with
      | set =>
        match vs, hin, ht with
        | [.loc l', .lit (.nat i), v], hin, ht =>
          simp only [inPlace] at hin
          cases huB : uniqueBody H l' with
          | none => simp [huB] at hin
          | some b0 =>
            cases hf : b0.fields[i]? with
            | none => simp [huB, hf] at hin
            | some old =>
              simp only [huB, hf, Option.some.injEq, Prod.mk.injEq] at hin
              obtain ⟨rfl, rfl⟩ := hin
              have hcl0 := uniqueBody_some huB
              have hb0eq : b0 = b := (Cell.live.inj (Option.some.inj (hcl0.symm.trans hcl))).2.2
              subst b0
              simp only [List.map, Src.ArrOp.eval] at ht
              split at ht
              · next xs n hxs hn =>
                obtain ⟨fs, hfs, rfl⟩ := pmodel_asArr_val hxs
                have hfb := asArr_cell hcl hfs; subst hfb
                have hni : n = i := by simp [Own.pmodel, Own.PVal.asNat] at hn; exact hn.symm
                subst hni
                split at ht
                · simp only [Result.ok.injEq, Own.pmodel, Own.PVal.arr.injEq] at ht
                  have hus : us = b.fields.set n v := map_val_inj (by rw [List.map_set]; exact ht.symm)
                  subst hus
                  rcases List.mem_or_eq_of_mem_set hu with hm | rfl
                  · exact Or.inl hm
                  · have hoth : others = [.ctor0 c] := by simp [consumedVals, arrSig] at hcons; exact hcons.symm
                    rw [hoth]; exact Or.inr List.mem_cons_self
                · cases ht
              · cases ht
        | [], hin, _ | [_], hin, _ | [_, _], hin, _ | _ :: _ :: _ :: _ :: _, hin, _ => simp [inPlace] at hin
        | [.lit _, _, _], hin, _ | [.ctor0 _, _, _], hin, _ | [.erased, _, _], hin, _ => simp [inPlace] at hin
        | [.loc _, .loc _, _], hin, _ | [.loc _, .ctor0 _, _], hin, _ | [.loc _, .erased, _], hin, _
        | [.loc _, .lit (.str _), _], hin, _ => simp [inPlace] at hin
      | push =>
        match vs, hin, ht with
        | [.loc l', v], hin, ht =>
          simp only [inPlace] at hin
          cases huB : uniqueBody H l' with
          | none => simp [huB] at hin
          | some b0 =>
            simp only [huB, Option.some.injEq, Prod.mk.injEq] at hin
            obtain ⟨rfl, rfl⟩ := hin
            have hcl0 := uniqueBody_some huB
            have hb0eq : b0 = b := (Cell.live.inj (Option.some.inj (hcl0.symm.trans hcl))).2.2
            subst b0
            simp only [List.map, Src.ArrOp.eval] at ht
            split at ht
            · next xs hxs =>
              obtain ⟨fs, hfs, rfl⟩ := pmodel_asArr_val hxs
              have hfb := asArr_cell hcl hfs; subst hfb
              simp only [Result.ok.injEq, Own.pmodel, Own.PVal.arr.injEq] at ht
              have hus : us = b.fields ++ [v] := map_val_inj (by simp [ht])
              subst hus
              rcases List.mem_append.mp hu with hm | hm
              · exact Or.inl hm
              · simp only [List.mem_singleton] at hm; subst hm
                have hoth : others = [.ctor0 c] := by simp [consumedVals, arrSig] at hcons; exact hcons.symm
                rw [hoth]; exact Or.inr List.mem_cons_self
            · cases ht
        | [], hin, _ | [_], hin, _ | _ :: _ :: _ :: _, hin, _ => simp [inPlace] at hin
        | [.lit _, _], hin, _ | [.ctor0 _, _], hin, _ | [.erased, _], hin, _ => simp [inPlace] at hin
      | pop =>
        match vs, hin, ht with
        | [.loc l'], hin, ht =>
          simp only [inPlace] at hin
          cases huB : uniqueBody H l' with
          | none => simp [huB] at hin
          | some b0 =>
            cases hf : b0.fields.getLast? with
            | none => simp [huB, hf] at hin
            | some last =>
              simp only [huB, hf, Option.some.injEq, Prod.mk.injEq] at hin
              obtain ⟨rfl, rfl⟩ := hin
              have hcl0 := uniqueBody_some huB
              have hb0eq : b0 = b := (Cell.live.inj (Option.some.inj (hcl0.symm.trans hcl))).2.2
              subst b0
              simp only [List.map, Src.ArrOp.eval] at ht
              split at ht
              · next xs hxs =>
                obtain ⟨fs, hfs, rfl⟩ := pmodel_asArr_val hxs
                have hfb := asArr_cell hcl hfs; subst hfb
                simp only [Result.ok.injEq, Own.pmodel, Own.PVal.arr.injEq] at ht
                have hus : us = b.fields.dropLast := map_val_inj (by rw [List.map_dropLast]; exact ht.symm)
                subst hus
                exact Or.inl (mem_of_mem_dropLast hu)
              · cases ht
        | [], hin, _ | _ :: _ :: _, hin, _ => simp [inPlace] at hin
        | [.lit _], hin, _ | [.ctor0 _], hin, _ | [.erased], hin, _ => simp [inPlace] at hin
      | empty | replicate | size | get | append | extract | copySlice | ofList | toList
      | toLimbs | ofLimbs => simp [inPlace] at hin
  have huniq1 : UniqVal ctors H₁ external (.loc H.size :: (removed ++ (owned₁ ++ slotVals)))
      (.loc H.size) strictCtor0 := by
    refine ⟨arrBody us, ?_, hfreshExt, hedgeFresh₁, ?_⟩
    · rw [hH₁]; exact reusedHeap_new H l _
    · simp only [refsIn, ↓reduceIte, refsIn_append]; omega
  have hd1 : DeepUniqVal ctors H₁ external (.loc H.size :: (removed ++ (owned₁ ++ slotVals)))
      (.loc H.size) strictCtor0 := by
    apply DeepUniqVal.of_reuse_fields hrc huniq1
    intro u hu
    simp only [arrBody] at hu
    have hnotL : ∀ u', (u' ∈ b.fields ∨ u' ∈ others) → ¬ ReachFromVal H u' l := by
      intro u' hm hr
      have hEq := reachFromVal_no_edge_eq hedgeL hr
      subst hEq
      rcases hm with hmb | hmo
      · have h1 := refsIn_fields_le hcl l
        have h2 := refsIn_pos hmb
        omega
      · have h2 := refsIn_pos hmo
        rw [refsIn_append, hs₁ l, refsIn_append, hcons] at hrefsL
        simp only [refsIn, ↓reduceIte] at hrefsL
        omega
    cases u with
    | lit _ | erased =>
      exact ⟨(fun _ h => by cases h), fun hr => ReachFromVal.imm_false (fun _ h => by cases h) hr,
        fun _ hr => False.elim (ReachFromVal.imm_false (fun _ h => by cases h) hr)⟩
    | ctor0 c =>
      rcases (hus_from (.ctor0 c) hu).2 c rfl with hmb | hmo
      · refine ⟨fun c' hEq => ?_, fun hr => ReachFromVal.imm_false (fun _ h => by cases h) hr,
          fun _ hr => False.elim (ReachFromVal.imm_false (fun _ h => by cases h) hr)⟩
        cases hEq
        obtain ⟨b'', hcl'', _, hleaf⟩ := hdL.2 l (.root rfl)
        have : b'' = b := (Cell.live.inj (Option.some.inj (hcl''.symm.trans hcl))).2.2
        subst b''
        exact hleaf c hmb
      · have hdO := hconsDun (.ctor0 c) (by rw [hcons]; exact List.mem_cons_of_mem _ hmo)
        exact ⟨(fun c' hEq => by cases hEq; exact hdO.1),
          fun hr => ReachFromVal.imm_false (fun _ h => by cases h) hr,
          fun _ hr => False.elim (ReachFromVal.imm_false (fun _ h => by cases h) hr)⟩
    | loc k =>
      rcases (hus_from (.loc k) hu).1 k rfl with hmb | hmo
      · refine ⟨(fun _ h => by cases h), hnotL (.loc k) (Or.inl hmb), fun q hrq => ?_⟩
        -- Every `q` reachable from `.loc k` is reachable from `.loc l` via `b.fields`!
        have hrL : ReachFromVal H (.loc l) q := by
          induction hrq with
          | root hv => cases hv; exact .step (.root rfl) hcl hmb
          | @step p' rc' m' bp' q' _ hcp' hmq' ih => exact .step ih hcp' hmq'
        exact hdL.2 q hrL
      · have hdO := hconsDun (.loc k) (by rw [hcons]; exact List.mem_cons_of_mem _ hmo)
        exact ⟨(fun _ h => by cases h), hnotL (.loc k) (Or.inr hmo), hdO.2⟩
  -- `IsoClosed H₁ (ReachFromVal H₁ (.loc H.size))` from `hbal₁'` + `hd1`!
  have hisoCl1 : IsoClosed H₁ (ReachFromVal H₁ (.loc H.size)) :=
    IsoClosed.of_deepUniqVal hbal₁' hd1
  -- Every `rem ∈ removed` avoids `ReachFromVal H₁ (.loc H.size)` by `hbal₁'`!
  have hremAvoid : ∀ rem, rem ∈ removed → ∀ k, ReachFromVal H₁ (.loc H.size) k → rem ≠ .loc k := by
    intro rem hrm k hrk hEq; subst hEq
    cases hrk with
    | root hv =>
      cases hv
      have hpos := refsIn_pos hrm
      omega
    | @step p rc' m' bp' _ _ hcp' hmk' =>
      obtain ⟨bk, hck, _, _⟩ := hd1.2 k (.step ‹_› hcp' hmk')
      have hbalK := hbal₁' k
      have hdynK : dynCount H₁ k = 1 := by simp [dynCount, hck]
      have hposE : 0 < edgeCount H₁ k := by
        have h1 := refsIn_fields_le hcp' k
        have h2 := refsIn_pos hmk'
        omega
      have hposR : 0 < refsIn k removed := refsIn_pos hrm
      simp only [refsIn, refsIn_append] at hbalK
      omega
  obtain ⟨hpres, _⟩ := IsoPreserved.dropAll H₁ removed hisoCl1 hremAvoid hd₂
  refine hd1.of_isoPreserved hpres (fun k hrk => by obtain ⟨_, _, he, _⟩ := hd1.2 k hrk; exact he) ?_
  intro l' hEq; cases hEq
  obtain ⟨_, _, _, _, hrefs'⟩ := hu'
  exact hrefs'

private theorem dropAll_append (H : Heap nc) (xs ys : List RVal) :
    Rc.dropAll H (xs ++ ys) = (Rc.dropAll H xs).bind (fun H' => Rc.dropAll H' ys) := by
  match xs with
  | [] =>
    rw [List.nil_append, Rc.dropAll.eq_def (pending := [])]
    rfl
  | x :: xs' =>
    rw [List.cons_append, Rc.dropAll.eq_def (pending := x :: (xs' ++ ys)),
      Rc.dropAll.eq_def (pending := x :: xs')]
    dsimp only
    have hrel : ∀ H' ps', Rc.releaseOne H x xs' = some (H', ps') →
        Rc.releaseOne H x (xs' ++ ys) = some (H', ps' ++ ys) := by
      intro H' ps' hr
      cases x with
      | lit _ | ctor0 _ | erased =>
        simp only [Rc.releaseOne, Option.some.injEq, Prod.mk.injEq] at hr ⊢
        exact ⟨hr.1, congrArg (· ++ ys) hr.2⟩
      | loc l =>
        simp only [Rc.releaseOne] at hr ⊢
        cases hc : H.cell? l with
        | none => simp [hc] at hr
        | some cell =>
          cases cell with
          | dead => simp [hc] at hr
          | live rc m b =>
            cases m with
            | static =>
              simp only [hc, Option.some.injEq, Prod.mk.injEq] at hr ⊢
              exact ⟨hr.1, congrArg (· ++ ys) hr.2⟩
            | dyn =>
              cases rc with
              | zero => simp [hc] at hr
              | succ rc' =>
                cases rc' with
                | zero =>
                  simp only [hc, Option.some.injEq, Prod.mk.injEq] at hr ⊢
                  exact ⟨hr.1, by rw [← hr.2, List.append_assoc]⟩
                | succ _ =>
                  simp only [hc, Option.some.injEq, Prod.mk.injEq] at hr ⊢
                  exact ⟨hr.1, congrArg (· ++ ys) hr.2⟩
    have hrelN : Rc.releaseOne H x xs' = none → Rc.releaseOne H x (xs' ++ ys) = none := by
      intro hr
      cases x with
      | lit _ | ctor0 _ | erased => simp [Rc.releaseOne] at hr
      | loc l =>
        simp only [Rc.releaseOne] at hr ⊢
        cases hc : H.cell? l with
        | none => rfl
        | some cell =>
          cases cell with
          | dead => rfl
          | live rc m b =>
            cases m with
            | static => simp [hc] at hr
            | dyn =>
              cases rc with
              | zero => rfl
              | succ rc' => cases rc' <;> simp [hc] at hr
    cases hr : Rc.releaseOne H x xs' with
    | none =>
      have hr2 := hrelN hr
      split
      · rfl
      · next _ _ h => rw [hr2] at h; cases h
    | some p =>
      obtain ⟨H₁, ps₁⟩ := p
      have hr2 := hrel H₁ ps₁ hr
      have hdec := releaseOne_decreases hr
      split
      · next h => rw [hr2] at h; cases h
      · next H1' ps1' h =>
        rw [hr2] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact dropAll_append H₁ ps₁ ys
termination_by (mass H, xs.length)
decreasing_by exact hdec

private theorem incList_unique_cells :
    ∀ {H H₁ : Heap nc} {xs : List RVal},
      (∀ k, RVal.loc k ∈ xs → ∃ bk, H.cell? k = some (.live 1 .dyn bk)) →
      (∀ k, refsIn k xs ≤ 1) →
      incList H xs = some H₁ →
      H₁.size = H.size ∧
      (∀ k, RVal.loc k ∈ xs → ∀ bk, H.cell? k = some (.live 1 .dyn bk) →
        H₁.cell? k = some (.live 2 .dyn bk)) ∧
      (∀ k, RVal.loc k ∉ xs → H₁.cell? k = H.cell? k)
  | H, H₁, [], _, _, h => by
    simp only [incList, Option.some.injEq] at h; subst h
    exact ⟨rfl, (fun _ hm => by cases hm), fun _ _ => rfl⟩
  | H, H₁, x :: xs, hcells, hnd, h => by
    unfold incList at h
    cases hi : Rc.inc H x 1 with
    | none => simp [hi] at h
    | some Hm =>
      simp only [hi, bind, Option.bind] at h
      cases x with
      | lit _ | ctor0 _ | erased =>
        simp only [Rc.inc, changeCount, Option.some.injEq] at hi; subst Hm
        obtain ⟨hsz, hin, hout⟩ := incList_unique_cells
          (fun k hm => hcells k (List.mem_cons_of_mem _ hm))
          (fun k => by have := hnd k; simp only [refsIn] at this; omega) h
        refine ⟨hsz, fun k hm bk hck => ?_, fun k hnm => ?_⟩
        · rcases List.mem_cons.mp hm with hEq | hm'
          · cases hEq
          · exact hin k hm' bk hck
        · exact hout k (fun hm' => hnm (List.mem_cons_of_mem _ hm'))
      | loc lx =>
        obtain ⟨bx, hcx⟩ := hcells lx List.mem_cons_self
        rw [inc_dyn hcx (by omega) 1] at hi
        cases hi
        have hltX : lx < H.size := Proof.cell?_some hcx
        have hnotIn : RVal.loc lx ∉ xs := fun hm => by
          have h1 := hnd lx
          have h2 := refsIn_pos hm
          simp only [refsIn, ↓reduceIte] at h1; omega
        have hszM : (setCell H lx (.live 2 .dyn bx)).size = H.size := setCell_size H lx _
        have hcellsM : ∀ k, RVal.loc k ∈ xs →
            ∃ bk, (setCell H lx (.live 2 .dyn bx)).cell? k = some (.live 1 .dyn bk) := by
          intro k hm
          have hne : lx ≠ k := fun he => hnotIn (he ▸ hm)
          obtain ⟨bk, hck⟩ := hcells k (List.mem_cons_of_mem _ hm)
          exact ⟨bk, by rw [setCell_cell H lx _ hltX k, ite_eq_right hne]; exact hck⟩
        obtain ⟨hsz, hin, hout⟩ := incList_unique_cells hcellsM
          (fun k => by have := hnd k; simp only [refsIn] at this; omega) h
        refine ⟨hsz.trans hszM, fun k hm bk hck => ?_, fun k hnm => ?_⟩
        · rcases List.mem_cons.mp hm with hEq | hm'
          · cases hEq
            have : bk = bx := (Cell.live.inj (Option.some.inj (hck.symm.trans hcx))).2.2
            subst bk
            rw [hout lx hnotIn, setCell_cell H lx _ hltX lx, ite_eq_left rfl]
          · have hne : lx ≠ k := fun he => hnotIn (he ▸ hm')
            exact hin k hm' bk (by rw [setCell_cell H lx _ hltX k, ite_eq_right hne]; exact hck)
        · have hne : lx ≠ k := fun he => hnm (he ▸ List.mem_cons_self)
          rw [hout k (fun hm' => hnm (List.mem_cons_of_mem _ hm')), setCell_cell H lx _ hltX k,
            ite_eq_right hne]

private theorem dropAll_dec_rc2 :
    ∀ {H : Heap nc} (xs : List RVal),
      (∀ k, RVal.loc k ∈ xs → ∃ bk, H.cell? k = some (.live 2 .dyn bk)) →
      (∀ k, refsIn k xs ≤ 1) →
      ∃ H', Rc.dropAll H xs = some H' ∧ H'.size = H.size ∧
        (∀ k, RVal.loc k ∈ xs → ∀ bk, H.cell? k = some (.live 2 .dyn bk) →
          H'.cell? k = some (.live 1 .dyn bk)) ∧
        (∀ k, RVal.loc k ∉ xs → H'.cell? k = H.cell? k)
  | H, [], _, _ =>
    ⟨H, by rw [Rc.dropAll.eq_def], rfl, (fun _ hm => by cases hm), fun _ _ => rfl⟩
  | H, x :: xs, hcells, hnd => by
    cases x with
    | lit _ | ctor0 _ | erased =>
      obtain ⟨H', hd', hsz, hin, hout⟩ := dropAll_dec_rc2 xs
        (fun k hm => hcells k (List.mem_cons_of_mem _ hm))
        (fun k => by have := hnd k; simp only [refsIn] at this; omega)
      refine ⟨H', ?_, hsz, fun k hm bk hck => ?_, fun k hnm => ?_⟩
      · rw [Rc.dropAll.eq_def]; simp only [Rc.releaseOne]; exact hd'
      · rcases List.mem_cons.mp hm with hEq | hm'
        · cases hEq
        · exact hin k hm' bk hck
      · exact hout k (fun hm' => hnm (List.mem_cons_of_mem _ hm'))
    | loc lx =>
      obtain ⟨bx, hcx⟩ := hcells lx List.mem_cons_self
      have hltX : lx < H.size := Proof.cell?_some hcx
      have hnotIn : RVal.loc lx ∉ xs := fun hm => by
        have h1 := hnd lx; have h2 := refsIn_pos hm
        simp only [refsIn, ↓reduceIte] at h1; omega
      have hszM : (setCell H lx (.live 1 .dyn bx)).size = H.size := setCell_size H lx _
      have hcellsM : ∀ k, RVal.loc k ∈ xs →
          ∃ bk, (setCell H lx (.live 1 .dyn bx)).cell? k = some (.live 2 .dyn bk) := by
        intro k hm
        have hne : lx ≠ k := fun he => hnotIn (he ▸ hm)
        obtain ⟨bk, hck⟩ := hcells k (List.mem_cons_of_mem _ hm)
        exact ⟨bk, by rw [setCell_cell H lx _ hltX k, ite_eq_right hne]; exact hck⟩
      obtain ⟨H', hd', hsz, hin, hout⟩ := dropAll_dec_rc2 xs hcellsM
        (fun k => by have := hnd k; simp only [refsIn] at this; omega)
      have hrel : Rc.releaseOne H (.loc lx) xs = some (setCell H lx (.live 1 .dyn bx), xs) := by
        simp [Rc.releaseOne, hcx]
      refine ⟨H', ?_, hsz.trans hszM, fun k hm bk hck => ?_, fun k hnm => ?_⟩
      · rw [Rc.dropAll.eq_def]; simp only
        split
        · next h => rw [hrel] at h; cases h
        · next H1 ps1 h => rw [hrel] at h; cases h; exact hd'
      · rcases List.mem_cons.mp hm with hEq | hm'
        · cases hEq
          have : bk = bx := (Cell.live.inj (Option.some.inj (hck.symm.trans hcx))).2.2
          subst bk
          rw [hout lx hnotIn, setCell_cell H lx _ hltX lx, ite_eq_left rfl]
        · have hne : lx ≠ k := fun he => hnotIn (he ▸ hm')
          exact hin k hm' bk (by rw [setCell_cell H lx _ hltX k, ite_eq_right hne]; exact hck)
      · have hne : lx ≠ k := fun he => hnm (he ▸ List.mem_cons_self)
        rw [hout k (fun hm' => hnm (List.mem_cons_of_mem _ hm')), setCell_cell H lx _ hltX k,
          ite_eq_right hne]

private theorem list_split_set {α : Type} :
    ∀ (xs : List α) (n : Nat) (old val : α), xs[n]? = some old →
      ∃ pre post, xs = pre ++ old :: post ∧ xs.set n val = pre ++ val :: post
  | [], _, _, _, h => by simp at h
  | x :: xs, 0, old, val, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    exact ⟨[], xs, rfl, rfl⟩
  | x :: xs, n + 1, old, val, h => by
    obtain ⟨pre, post, h1, h2⟩ := list_split_set xs n old val (by simpa using h)
    exact ⟨x :: pre, post, by simp [h1], by simp [List.set_cons_succ, h2]⟩

private theorem edgeCount_two_distinct {H : Heap nc} {p1 p2 rc1 rc2 k : Nat} {m1 m2 : OMode}
    {b1 b2 : Body} (hne : p1 ≠ p2)
    (hc1 : H.cell? p1 = some (.live rc1 m1 b1)) (hc2 : H.cell? p2 = some (.live rc2 m2 b2))
    (hm1 : RVal.loc k ∈ b1.fields) (hm2 : RVal.loc k ∈ b2.fields) :
    2 ≤ edgeCount H k := by
  have hge2 : ∀ (cs : List Cell) (i j : Nat) (ci cj : Cell),
      i ≠ j → cs[i]? = some ci → cs[j]? = some cj →
      fieldRefs k ci + fieldRefs k cj ≤ total (fieldRefs k) cs := by
    intro cs
    induction cs with
    | nil => intro _ _ _ _ _ hi _; simp at hi
    | cons c cs ih =>
      intro i j ci cj hij hi hj
      cases i with
      | zero =>
        cases j with
        | zero => exact absurd rfl hij
        | succ j' =>
          simp at hi; subst ci
          have hj' : cs[j']? = some cj := by simpa using hj
          have hle : fieldRefs k cj ≤ total (fieldRefs k) cs := by
            clear hj hij ih c
            induction cs generalizing j' with
            | nil => simp at hj'
            | cons d ds ihd =>
              cases j' with
              | zero => simp at hj'; subst cj; simp [total]
              | succ k' => have := ihd k' (by simpa using hj'); simp [total]; omega
          simp [total]; omega
      | succ i' =>
        cases j with
        | zero =>
          simp at hj; subst cj
          have hi' : cs[i']? = some ci := by simpa using hi
          have hle : fieldRefs k ci ≤ total (fieldRefs k) cs := by
            clear hi hij ih c
            induction cs generalizing i' with
            | nil => simp at hi'
            | cons d ds ihd =>
              cases i' with
              | zero => simp at hi'; subst ci; simp [total]
              | succ k' => have := ihd k' (by simpa using hi'); simp [total]; omega
          simp [total]; omega
        | succ j' =>
          have := ih i' j' ci cj (fun h => hij (congrArg Nat.succ h)) (by simpa using hi) (by simpa using hj)
          simp [total]; omega
  have h1 : H.cells.toList[p1]? = some (.live rc1 m1 b1) := by simpa [Heap.cell?] using hc1
  have h2 : H.cells.toList[p2]? = some (.live rc2 m2 b2) := by simpa [Heap.cell?] using hc2
  have htot := hge2 H.cells.toList p1 p2 _ _ hne h1 h2
  have hp1 := refsIn_pos hm1
  have hp2 := refsIn_pos hm2
  simp only [edgeCount, fieldRefs] at htot ⊢
  omega

/-- Copy-path `Array.set` (triggered in `nc = true` when the index is a boxed `Nat` cell):
`incList` increments the surviving/new elements `1 → 2`, `alloc` creates the new array cell,
and `dropAll [.loc l, val]` frees `l`, drops the replaced element `old` (disjoint), and
decrements the surviving/new elements back `2 → 1`, preserving `DeepUniqVal`. -/
private theorem placeCopy_set_dun {ctors : List Lam.CtorInfo} {H H₁ H₃ : Heap nc}
    {external : Nat → Nat} {owned owned₁ owned' slotVals : List RVal}
    {l n : Nat} {b : Body} {old val : RVal} {strictCtor0 : Bool}
    (hcl : H.cell? l = some (.live 1 .dyn b))
    (hget : b.fields[n]? = some old)
    (hbal : Balance H external (owned ++ slotVals))
    (hs₁ : SameRefs owned ([.loc l, val] ++ owned₁))
    (hdL : DeepUniqVal ctors H external (owned ++ slotVals) (.loc l) strictCtor0)
    (hdVal : DeepUniqVal ctors H external (owned ++ slotVals) val strictCtor0)
    (hinc : incList H (b.fields.set n val) = some H₁)
    (hd₂ : Rc.dropAll (H₁.alloc .rc (arrBody (b.fields.set n val))).2 [.loc l, val] = some H₃)
    (hu' : UniqVal ctors H₃ external (owned' ++ slotVals)
      (H₁.alloc .rc (arrBody (b.fields.set n val))).1 strictCtor0) :
    DeepUniqVal ctors H₃ external (owned' ++ slotVals)
      (H₁.alloc .rc (arrBody (b.fields.set n val))).1 strictCtor0 := by
  obtain ⟨pre, post, hbfEq, hsetEq⟩ := list_split_set b.fields n old val hget
  have hltL : l < H.size := Proof.cell?_some hcl
  obtain ⟨b', hcl', _, hedgeL, hrefsL⟩ := hdL.1
  have : b' = b := (Cell.live.inj (Option.some.inj (hcl'.symm.trans hcl))).2.2; subst b'
  -- Helper: any `q` reachable from a field `u ∈ b.fields` is reachable from `.loc l`, hence `rc = 1` & `ext = 0`.
  have hfieldReach : ∀ u, u ∈ b.fields → ∀ q, ReachFromVal H u q → ReachFromVal H (.loc l) q := by
    intro u hu q hrq
    induction hrq with
    | root hv => subst hv; exact .step (.root rfl) hcl hu
    | @step p' rc' m' bp' q' _ hcp' hmq' ih => exact .step ih hcp' hmq'
  -- `b.fields` has `refsIn k b.fields ≤ 1` for every `k`, and `val` is disjoint from `ReachFromVal H (.loc l)`.
  have hrefsB : ∀ k, refsIn k b.fields ≤ 1 := by
    intro k
    by_cases hm : RVal.loc k ∈ b.fields
    · obtain ⟨bk, hck, _, _⟩ := hdL.2 k (.step (.root rfl) hcl hm)
      have hbalK := hbal k
      have hdynK : dynCount H k = 1 := by simp [dynCount, hck]
      have hle := refsIn_fields_le hcl k
      omega
    · have := refsIn_zero_of_avoid (l := k) (fun v hv hEq => hm (hEq ▸ hv))
      omega
  have hvalDisj : ∀ q, ReachFromVal H (.loc l) q → ∀ q', ReachFromVal H val q' → q ≠ q' := by
    intro q hrL q' hrV hEq; subst hEq
    -- `val` is a distinct consumed root from `.loc l`, so `ReachFromVal H val` cannot intersect `ReachFromVal H (.loc l)`.
    cases hrL with
    | root hv =>
      cases hv
      have hEqV := reachFromVal_no_edge_eq hedgeL hrV
      subst hEqV
      rw [refsIn_append, hs₁ l, refsIn_append] at hrefsL
      simp only [refsIn, ↓reduceIte] at hrefsL; omega
    | @step p rc' m' bp' _ _ hcp' hmq' =>
      obtain ⟨bq, hcq, _, _⟩ := hdL.2 q (.step ‹_› hcp' hmq')
      cases hrV with
      | root hv =>
        subst hv
        have hbalQ := hbal q
        have hdynQ : dynCount H q = 1 := by simp [dynCount, hcq]
        have hposE : 0 < edgeCount H q := by
          have h1 := refsIn_fields_le hcp' q; have h2 := refsIn_pos hmq'; omega
        have hposO : 0 < refsIn q (owned ++ slotVals) := by
          rw [refsIn_append, hs₁ q, refsIn_append]; simp only [refsIn, ↓reduceIte]; omega
        omega
      | @step p2 rc2 m2 bp2 _ hrp2 hcp2 hmq2 =>
        have hclVal := IsoClosed.of_deepUniqVal hbal hdVal
        have hlInV : ReachFromVal H val l := by
          have hwalk : ∀ r, ReachFromVal H (.loc l) r → ReachFromVal H val r → ReachFromVal H val l := by
            intro r hrr
            induction hrr with
            | root hv => cases hv; intro h; exact h
            | @step pa rca ma bpa qa hrpa hcpa hmqa ih =>
              intro hqa
              by_cases hpa : ReachFromVal H val pa
              · exact ih hpa
              · have h0 := hclVal.2 pa rca ma bpa hpa hcpa qa hqa
                have hp := refsIn_pos hmqa; omega
          exact hwalk q (.step ‹_› hcp' hmq') (.step hrp2 hcp2 hmq2)
        have hEqV := reachFromVal_no_edge_eq hedgeL hlInV
        subst hEqV
        rw [refsIn_append, hs₁ l, refsIn_append] at hrefsL
        simp only [refsIn, ↓reduceIte] at hrefsL; omega
  -- Hence `us := b.fields.set n val = pre ++ val :: post` has `refsIn k us ≤ 1` and all `.loc k ∈ us` are `.live 1 .dyn`.
  have hus_nd : ∀ k, refsIn k (b.fields.set n val) ≤ 1 := by
    intro k
    rw [hsetEq]
    have h1 := hrefsB k; rw [hbfEq] at h1
    simp only [refsIn_append, refsIn] at h1 ⊢
    by_cases hv : val = .loc k
    · subst hv
      have hnotPre : refsIn k pre = 0 := refsIn_zero_of_avoid (fun u hu hEq =>
        hvalDisj k (.step (.root rfl) hcl (by rw [hbfEq]; exact List.mem_append_left _ (hEq ▸ hu))) k (.root rfl) rfl)
      have hnotPost : refsIn k post = 0 := refsIn_zero_of_avoid (fun u hu hEq =>
        hvalDisj k (.step (.root rfl) hcl (by rw [hbfEq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (hEq ▸ hu)))) k (.root rfl) rfl)
      simp only [↓reduceIte]; omega
    · simp only [hv, ↓reduceIte]; omega
  have hus_cells : ∀ k, RVal.loc k ∈ b.fields.set n val → ∃ bk, H.cell? k = some (.live 1 .dyn bk) := by
    intro k hm
    rcases List.mem_or_eq_of_mem_set hm with hmb | hEq
    · obtain ⟨bk, hck, _, _⟩ := hdL.2 k (.step (.root rfl) hcl hmb); exact ⟨bk, hck⟩
    · subst hEq; obtain ⟨bk, hck, _, _⟩ := hdVal.2 k (.root rfl); exact ⟨bk, hck⟩
  obtain ⟨hsz1, hincIn, hincOut⟩ := incList_unique_cells hus_cells hus_nd hinc
  let H₂ := (H₁.alloc .rc (arrBody (b.fields.set n val))).2
  have hlocEq : (H₁.alloc .rc (arrBody (b.fields.set n val))).1 = .loc H.size := by
    simp [Heap.alloc, Heap.size] at hsz1 ⊢; exact hsz1
  have hnotL_us : RVal.loc l ∉ b.fields.set n val := fun hm => by
    rcases List.mem_or_eq_of_mem_set hm with hmb | hEq
    · have h1 := refsIn_fields_le hcl l; have h2 := refsIn_pos hmb; omega
    · exact hvalDisj l (.root rfl) l (.root hEq.symm) rfl
  have hcl2 : H₂.cell? l = some (.live 1 .dyn b) := by
    have hne : l ≠ H₁.cells.size := by
      have : H₁.cells.size = H.cells.size := hsz1
      rw [this]; exact Nat.ne_of_lt hltL
    simp only [H₂, Heap.alloc, Heap.cell?, Array.getElem?_push, hne, ↓reduceIte]
    exact (hincOut l hnotL_us).trans hcl
  -- Step 1 of `dropAll H₂ [.loc l, val]`: frees `l`, leaving `H₂' = setCell H₂ l .dead` and `b.fields ++ [val]`.
  let H₂' := setCell H₂ l .dead
  have hrelL : Rc.releaseOne H₂ (.loc l) [val] = some (H₂', b.fields ++ [val]) := by
    simp [Rc.releaseOne, hcl2, H₂']
  have hd_step1 : Rc.dropAll H₂' (b.fields ++ [val]) = some H₃ := by
    rw [Rc.dropAll.eq_def] at hd₂; simp only at hd₂
    split at hd₂
    · next h => rw [hrelL] at h; cases h
    · next Hm psm h => rw [hrelL] at h; cases h; exact hd₂
  -- Split `b.fields ++ [val] = pre ++ [old] ++ (post ++ [val])` using `dropAll_append`!
  have hsplit : b.fields ++ [val] = pre ++ ([old] ++ (post ++ [val])) := by
    rw [hbfEq]; simp [List.append_assoc]
  rw [hsplit, dropAll_append] at hd_step1
  -- All `.loc k ∈ pre`, `.loc k ∈ post`, and `val` (if `.loc`) have `rc = 2` in `H₂'`.
  have hlt2 : l < H₂.size := by
    have hltL' : l < H.cells.size := hltL
    have hsz1' : H₁.cells.size = H.cells.size := hsz1
    simp only [H₂, Heap.alloc, Heap.size, Array.size_push]; omega
  have hH2'_cell : ∀ k, k < H.size → k ≠ l → H₂'.cell? k = H₁.cell? k := by
    intro k hlt hne
    rw [setCell_cell H₂ l .dead hlt2 k, ite_eq_right hne.symm]
    have hneS : k ≠ H₁.cells.size := by
      have : H₁.cells.size = H.cells.size := hsz1; rw [this]; exact Nat.ne_of_lt hlt
    simp only [H₂, Heap.alloc, Heap.cell?, Array.getElem?_push, hneS, ↓reduceIte]
  have hH2'_new : H₂'.cell? H.size = some (.live 1 .dyn (arrBody (b.fields.set n val))) := by
    rw [setCell_cell H₂ l .dead hlt2 H.size, ite_eq_right (Nat.ne_of_lt hltL)]
    have hszEq : H.size = H₁.cells.size := hsz1.symm
    simp only [H₂, Heap.alloc, Heap.cell?, Array.getElem?_push, hszEq, ↓reduceIte, AllocPol.mode]
  have hpre_rc2 : ∀ k, RVal.loc k ∈ pre → ∃ bk, H₂'.cell? k = some (.live 2 .dyn bk) := by
    intro k hm
    have hmus : RVal.loc k ∈ b.fields.set n val := by rw [hsetEq]; exact List.mem_append_left _ hm
    obtain ⟨bk, hck⟩ := hus_cells k hmus
    have hne : k ≠ l := fun he => hnotL_us (he ▸ hmus)
    exact ⟨bk, (hH2'_cell k (Proof.cell?_some hck) hne).trans (hincIn k hmus bk hck)⟩
  have hpre_nd : ∀ k, refsIn k pre ≤ 1 := fun k => by
    have := hus_nd k; rw [hsetEq, refsIn_append] at this; omega
  obtain ⟨H_pre, hd_pre, hsz_pre, hpre_in, hpre_out⟩ := dropAll_dec_rc2 pre hpre_rc2 hpre_nd
  rw [hd_pre, Option.bind_some, dropAll_append] at hd_step1
  cases hd_old : Rc.dropAll H_pre [old] with
  | none => rw [hd_old] at hd_step1; cases hd_step1
  | some H_old =>
    rw [hd_old, Option.bind_some] at hd_step1
    -- Disjointness between `old` and any surviving field `u ∈ pre ++ post` of `b.fields = pre ++ old :: post`.
    have hsibDisj : ∀ u, (u ∈ pre ∨ u ∈ post) → ∀ q, ReachFromVal H u q → ¬ ReachFromVal H old q := by
      intro u hu q hrU hrOld
      have huB : u ∈ b.fields := by
        rw [hbfEq]; rcases hu with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      have holdB : old ∈ b.fields := by rw [hbfEq]; exact List.mem_append_right _ List.mem_cons_self
      cases u with
      | lit _ | ctor0 _ | erased => exact ReachFromVal.imm_false (fun _ h => by cases h) hrU
      | loc ku =>
        cases hold : old with
        | lit _ | ctor0 _ | erased =>
          rw [hold] at hrOld; exact ReachFromVal.imm_false (fun _ h => by cases h) hrOld
        | loc kd =>
          rw [hold] at hrOld holdB
          have hkuD := hdL.field_disjoint hbal hcl huB
          have hkdD := hdL.field_disjoint hbal hcl holdB
          have hneKD : ku ≠ kd := by
            intro hEq; subst hEq
            have h1 := hrefsB ku; rw [hbfEq] at h1
            simp only [refsIn_append, refsIn, hold, ↓reduceIte] at h1
            rcases hu with h2 | h2
            · have := refsIn_pos h2; omega
            · have := refsIn_pos h2; omega
          induction hrU with
          | root hv =>
            cases hv
            cases hrOld with
            | root hvd => cases hvd; exact hneKD rfl
            | @step p rc' m' bp' _ hrp hcp hmk =>
              have hpne : p ≠ l := by
                intro hEq; subst hEq
                have := reachFromVal_no_edge_eq hedgeL hrp
                cases this; exact hkdD.2.2.2 rfl
              have hge := edgeCount_two_distinct hpne hcp hcl hmk huB
              omega
          | @step p rc' m' bp' q' hrp hcp hmq ih =>
            have hpne : p ≠ l := by
              intro hEq; subst hEq
              have := reachFromVal_no_edge_eq hedgeL hrp
              cases this; exact hkuD.2.2.2 rfl
            cases hrOld with
            | root hvd =>
              cases hvd
              have hge := edgeCount_two_distinct hpne hcp hcl hmq holdB
              omega
            | @step p' rc'' m'' bp'' _ hrp' hcp' hmq' =>
              by_cases hpp : p' = p
              · subst hpp; exact ih hrp'
              · have hge := edgeCount_two_distinct hpp hcp' hcp hmq' hmq
                obtain ⟨bq, hcq, _, _⟩ := hdL.2 q' (hfieldReach (.loc ku) huB q' (.step hrp hcp hmq))
                have hbalQ := hbal q'
                have hdynQ : dynCount H q' = 1 := by simp [dynCount, hcq]
                omega
    -- Show `IsoClosed H_pre iso_set` and `old` avoids `iso_set`!
    let iso_set : Nat → Prop := fun k =>
      k = H.size ∨ ∃ u, u ∈ b.fields.set n val ∧ ReachFromVal H u k
    have hHpre_size : H_pre.size = H.size + 1 := by
      have hsz2' : H₂'.size = H.size + 1 := by
        rw [setCell_size]; simp only [H₂, Heap.alloc, Heap.size, Array.size_push]
        have : H₁.cells.size = H.cells.size := hsz1; omega
      exact hsz_pre.trans hsz2'
    have hHpre_cell_eq : ∀ k, k < H.size → k ≠ l → RVal.loc k ∉ (val :: post) → H_pre.cell? k = H.cell? k := by
      intro k hlt hne hnotVP
      by_cases hmp : RVal.loc k ∈ pre
      · have hmus : RVal.loc k ∈ b.fields.set n val := by rw [hsetEq]; exact List.mem_append_left _ hmp
        obtain ⟨bk, hck⟩ := hus_cells k hmus
        have h2 := (hH2'_cell k hlt hne).trans (hincIn k hmus bk hck)
        exact (hpre_in k hmp bk h2).trans hck.symm
      · rw [hpre_out k hmp, hH2'_cell k hlt hne, hincOut k]
        intro hmus; rw [hsetEq] at hmus
        rcases List.mem_append.mp hmus with hm1 | hm2
        · exact hmp hm1
        · exact hnotVP hm2
    have hHpre_fields : ∀ p rc m bp, H_pre.cell? p = some (.live rc m bp) →
        (p = H.size ∧ bp = arrBody (b.fields.set n val)) ∨
        (p < H.size ∧ p ≠ l ∧ ∃ rc0, H.cell? p = some (.live rc0 m bp)) := by
      intro p rc m bp hcp
      by_cases hpS : p = H.size
      · subst hpS
        have hnotP : RVal.loc H.size ∉ pre := fun hm => by
          obtain ⟨_, hck⟩ := hus_cells H.size (by rw [hsetEq]; exact List.mem_append_left _ hm)
          exact Nat.lt_irrefl _ (Proof.cell?_some hck)
        rw [hpre_out H.size hnotP, hH2'_new] at hcp
        obtain ⟨-, -, rfl⟩ := Cell.live.inj (Option.some.inj hcp)
        exact Or.inl ⟨rfl, rfl⟩
      · have hlt : p < H.size := by
          have := Proof.cell?_some hcp; rw [hHpre_size] at this; omega
        have hneL : p ≠ l := by
          intro he; subst p
          have hnotP : RVal.loc l ∉ pre := fun hm => hnotL_us (by rw [hsetEq]; exact List.mem_append_left _ hm)
          rw [hpre_out l hnotP, setCell_cell H₂ l .dead hlt2 l, ite_eq_left rfl] at hcp
          cases hcp
        right; refine ⟨hlt, hneL, ?_⟩
        by_cases hvp : RVal.loc p ∈ val :: post
        · have hmus : RVal.loc p ∈ b.fields.set n val := by rw [hsetEq]; exact List.mem_append_right _ hvp
          obtain ⟨bk, hck⟩ := hus_cells p hmus
          have hnotP : RVal.loc p ∉ pre := fun hm => by
            have := hus_nd p; rw [hsetEq, refsIn_append] at this
            have h1 := refsIn_pos hm; have h2 := refsIn_pos hvp; omega
          rw [hpre_out p hnotP, hH2'_cell p hlt hneL, hincIn p hmus bk hck] at hcp
          obtain ⟨-, rfl, rfl⟩ := Cell.live.inj (Option.some.inj hcp)
          exact ⟨1, hck⟩
        · rw [hHpre_cell_eq p hlt hneL hvp] at hcp
          exact ⟨rc, hcp⟩
    -- Prove `IsoClosed H_pre iso_set`!
    have hisoCl : IsoClosed H_pre iso_set := by
      refine ⟨fun k hk => ?_, fun p rc m bp hnp hcp k hk => ?_⟩
      · rw [hHpre_size]
        rcases hk with rfl | ⟨u, hu, hru⟩
        · omega
        · rcases List.mem_or_eq_of_mem_set hu with hmb | rfl
          · obtain ⟨_, hck, _, _⟩ := hdL.2 k (hfieldReach u hmb k hru)
            have := Proof.cell?_some hck; omega
          · obtain ⟨_, hck, _, _⟩ := hdVal.2 k hru
            have := Proof.cell?_some hck; omega
      · apply refsIn_zero_of_avoid
        intro v hv hEq; subst hEq
        have hmk : RVal.loc k ∈ bp.fields := hv
        rcases hHpre_fields p rc m bp hcp with ⟨rfl, _⟩ | ⟨hltP, hneL, rc0, hcp0⟩
        · exact hnp (Or.inl rfl)
        · rcases hk with rfl | ⟨u, hu, hru⟩
          · have h1 := refsIn_fields_le hcp0 H.size
            have h2 := refsIn_pos hmk
            have hbalS := hbal H.size; rw [dynCount_fresh] at hbalS; omega
          · rcases List.mem_or_eq_of_mem_set hu with hmb | rfl
            · have hrkL : ReachFromVal H (.loc l) k := hfieldReach u hmb k hru
              have hclL := IsoClosed.of_deepUniqVal hbal hdL
              have hrpL : ReachFromVal H (.loc l) p := by
                by_cases h : ReachFromVal H (.loc l) p
                · exact h
                · have h0 := hclL.2 p rc0 m bp h hcp0 k hrkL
                  have hp := refsIn_pos hmk; omega
              have hpf : ∃ f, f ∈ b.fields ∧ ReachFromVal H f p := by
                have hstepL : ∀ z, ReachFromVal H (.loc l) z → z ≠ l → ∃ f, f ∈ b.fields ∧ ReachFromVal H f z := by
                  intro z hrz
                  induction hrz with
                  | root hv => cases hv; intro hc; exact absurd rfl hc
                  | @step p1 rc1 m1 b1 q1 hr1 hc1 hm1 ih1 =>
                    intro _
                    by_cases h1 : p1 = l
                    · subst h1
                      have : b1 = b := (Cell.live.inj (Option.some.inj (hc1.symm.trans hcl))).2.2
                      subst b1
                      exact ⟨.loc q1, hm1, .root rfl⟩
                    · obtain ⟨f, hmf, hrf⟩ := ih1 h1
                      exact ⟨f, hmf, .step hrf hc1 hm1⟩
                exact hstepL p hrpL hneL
              obtain ⟨f, hmf, hrfp⟩ := hpf
              have hhrfk : ReachFromVal H f k := .step hrfp hcp0 hmk
              have hfInSet : f ∈ b.fields.set n val := by
                rw [hbfEq] at hmf
                rcases List.mem_append.mp hmf with hm1 | hm2
                · rw [hsetEq]; exact List.mem_append_left _ hm1
                · rcases List.mem_cons.mp hm2 with rfl | hm3
                  · rw [hsetEq] at hu
                    rcases List.mem_append.mp hu with hu1 | hu2
                    · exact False.elim (hsibDisj u (Or.inl hu1) k hru hhrfk)
                    · rcases List.mem_cons.mp hu2 with rfl | hu3
                      · exact False.elim (hvalDisj k hrkL k hru rfl)
                      · exact False.elim (hsibDisj u (Or.inr hu3) k hru hhrfk)
                  · rw [hsetEq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hm3)
              exact hnp (Or.inr ⟨f, hfInSet, hrfp⟩)
            · have hclVal := IsoClosed.of_deepUniqVal hbal hdVal
              have hrpV : ReachFromVal H u p := by
                by_cases h : ReachFromVal H u p
                · exact h
                · have h0 := hclVal.2 p rc0 m bp h hcp0 k hru
                  have hp := refsIn_pos hmk; omega
              exact hnp (Or.inr ⟨u, by rw [hsetEq]; exact List.mem_append_right _ List.mem_cons_self, hrpV⟩)
    -- `old` avoids `iso_set`!
    have holdAvoid : ∀ u, u ∈ [old] → ∀ k, iso_set k → u ≠ .loc k := by
      intro u hu k hk hEq; simp only [List.mem_singleton] at hu; subst hu; subst hEq
      rcases hk with rfl | ⟨w, hw, hrw⟩
      · have h1 := refsIn_fields_le hcl H.size
        have h2 := refsIn_pos (by rw [hbfEq]; exact List.mem_append_right _ List.mem_cons_self : RVal.loc H.size ∈ b.fields)
        have hbalS := hbal H.size; rw [dynCount_fresh] at hbalS; omega
      · rw [hsetEq] at hw
        rcases List.mem_append.mp hw with hw1 | hw2
        · exact hsibDisj w (Or.inl hw1) k hrw (.root rfl)
        · rcases List.mem_cons.mp hw2 with rfl | hw3
          · exact hvalDisj k (.step (.root rfl) hcl (by rw [hbfEq]; exact List.mem_append_right _ List.mem_cons_self)) k hrw rfl
          · exact hsibDisj w (Or.inr hw3) k hrw (.root rfl)
    obtain ⟨hpresOld, _⟩ := IsoPreserved.dropAll H_pre [old] hisoCl holdAvoid hd_old
    -- Now drop `post` and `[val]` (each root has `rc = 2` in `H_old` because `old` preserved `iso_set`!).
    have hvp_rc2 : ∀ k, RVal.loc k ∈ post ++ [val] → ∃ bk, H_old.cell? k = some (.live 2 .dyn bk) := by
      intro k hm
      have hmus : RVal.loc k ∈ b.fields.set n val := by
        rw [hsetEq]
        rcases List.mem_append.mp hm with h1 | h2
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h1)
        · simp only [List.mem_singleton] at h2; subst h2
          exact List.mem_append_right _ List.mem_cons_self
      obtain ⟨bk, hck⟩ := hus_cells k hmus
      have hnotP : RVal.loc k ∉ pre := fun hmp => by
        have := hus_nd k; rw [hsetEq, refsIn_append] at this
        have h1 := refsIn_pos hmp
        have h2 : 0 < refsIn k (val :: post) := by
          rcases List.mem_append.mp hm with h1' | h2'
          · exact refsIn_pos (List.mem_cons_of_mem _ h1')
          · simp only [List.mem_singleton] at h2'; subst h2'; exact refsIn_pos List.mem_cons_self
        omega
      have hneL : k ≠ l := fun he => hnotL_us (he ▸ hmus)
      have h2 := (hH2'_cell k (Proof.cell?_some hck) hneL).trans (hincIn k hmus bk hck)
      have hpre_k := (hpre_out k hnotP).trans h2
      have hkIso : iso_set k := Or.inr ⟨.loc k, hmus, .root rfl⟩
      exact ⟨bk, (hpresOld k hkIso).1.trans hpre_k⟩
    have hvp_nd : ∀ k, refsIn k (post ++ [val]) ≤ 1 := fun k => by
      have := hus_nd k; rw [hsetEq] at this
      simp only [refsIn_append, refsIn] at this ⊢; omega
    obtain ⟨H_fin, hd_fin, _, hfin_in, hfin_out⟩ := dropAll_dec_rc2 (post ++ [val]) hvp_rc2 hvp_nd
    rw [hd_fin] at hd_step1
    have hH3eq : H_fin = H₃ := Option.some.inj hd_step1
    subst H_fin
    -- Finally: in `H₃`, `H₃.cell? H.size = some (.live 1 .dyn (arrBody (b.fields.set n val)))`,
    -- and every `k` reachable from `u ∈ b.fields.set n val` has `H₃.cell? k = H.cell? k`!
    have hH3_new : H₃.cell? H.size = some (.live 1 .dyn (arrBody (b.fields.set n val))) := by
      have hnotVP : RVal.loc H.size ∉ post ++ [val] := fun hm => by
        have hmus : RVal.loc H.size ∈ b.fields.set n val := by
          rw [hsetEq]
          rcases List.mem_append.mp hm with h1 | h2
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h1)
          · simp only [List.mem_singleton] at h2; subst h2; exact List.mem_append_right _ List.mem_cons_self
        obtain ⟨_, hck⟩ := hus_cells H.size hmus
        exact Nat.lt_irrefl _ (Proof.cell?_some hck)
      have hnotP : RVal.loc H.size ∉ pre := fun hm => by
        obtain ⟨_, hck⟩ := hus_cells H.size (by rw [hsetEq]; exact List.mem_append_left _ hm)
        exact Nat.lt_irrefl _ (Proof.cell?_some hck)
      rw [hfin_out H.size hnotVP, (hpresOld H.size (Or.inl rfl)).1, hpre_out H.size hnotP, hH2'_new]
    have hH3_sub : ∀ k, (∃ u, u ∈ b.fields.set n val ∧ ReachFromVal H u k) → H₃.cell? k = H.cell? k := by
      intro k ⟨u, hu, hru⟩
      have hkIso : iso_set k := Or.inr ⟨u, hu, hru⟩
      by_cases hmvp : RVal.loc k ∈ post ++ [val]
      · have hmus : RVal.loc k ∈ b.fields.set n val := by
          rw [hsetEq]
          rcases List.mem_append.mp hmvp with h1 | h2
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h1)
          · simp only [List.mem_singleton] at h2; subst h2; exact List.mem_append_right _ List.mem_cons_self
        obtain ⟨bk, hck⟩ := hus_cells k hmus
        have hnotP : RVal.loc k ∉ pre := fun hmp => by
          have := hus_nd k; rw [hsetEq, refsIn_append] at this
          have h1 := refsIn_pos hmp
          have h2 : 0 < refsIn k (val :: post) := by
            rcases List.mem_append.mp hmvp with h1' | h2'
            · exact refsIn_pos (List.mem_cons_of_mem _ h1')
            · simp only [List.mem_singleton] at h2'; subst h2'; exact refsIn_pos List.mem_cons_self
          omega
        have hneL : k ≠ l := fun he => hnotL_us (he ▸ hmus)
        have h2 := (hH2'_cell k (Proof.cell?_some hck) hneL).trans (hincIn k hmus bk hck)
        have hold_k : H_old.cell? k = some (.live 2 .dyn bk) :=
          (hpresOld k hkIso).1.trans ((hpre_out k hnotP).trans h2)
        exact (hfin_in k hmvp bk hold_k).trans hck.symm
      · rw [hfin_out k hmvp, (hpresOld k hkIso).1]
        have hltK : k < H.size := by
          rcases List.mem_or_eq_of_mem_set hu with hmb | rfl
          · obtain ⟨_, hck, _, _⟩ := hdL.2 k (hfieldReach u hmb k hru); exact Proof.cell?_some hck
          · obtain ⟨_, hck, _, _⟩ := hdVal.2 k hru; exact Proof.cell?_some hck
        have hneL : k ≠ l := by
          intro he; subst k
          rcases List.mem_or_eq_of_mem_set hu with hmb | rfl
          · have := reachFromVal_no_edge_eq hedgeL hru
            subst this; have h1 := refsIn_fields_le hcl l; have h2 := refsIn_pos hmb; omega
          · exact hvalDisj l (.root rfl) l hru rfl
        have hnotVP' : RVal.loc k ∉ val :: post := fun hm => by
          rcases List.mem_cons.mp hm with h1 | h2
          · exact hmvp (List.mem_append_right _ (by simp [h1]))
          · exact hmvp (List.mem_append_left _ h2)
        exact hHpre_cell_eq k hltK hneL hnotVP'
    -- Certify `DeepUniqVal` at `.loc H.size` in `H₃`!
    rw [hlocEq] at hu' ⊢
    refine ⟨hu', ?_⟩
    obtain ⟨_, _, hextNew, _, _⟩ := hu'
    have hsplitR : ∀ q, ReachFromVal H₃ (.loc H.size) q →
        q = H.size ∨ ∃ u, u ∈ b.fields.set n val ∧ ReachFromVal H u q := by
      intro q hrq
      induction hrq with
      | root hv => cases hv; exact Or.inl rfl
      | @step p' rc' m' bp' q' _ hcp' hmq' ih =>
        rcases ih with rfl | ⟨u, hu', hru'⟩
        · rw [hH3_new] at hcp'
          obtain ⟨-, -, rfl⟩ := Cell.live.inj (Option.some.inj hcp')
          exact Or.inr ⟨.loc q', hmq', .root rfl⟩
        · rw [hH3_sub p' ⟨u, hu', hru'⟩] at hcp'
          exact Or.inr ⟨u, hu', .step hru' hcp' hmq'⟩
    intro q hrq
    rcases hsplitR q hrq with rfl | ⟨u, hu', hru'⟩
    · refine ⟨arrBody (b.fields.set n val), hH3_new, hextNew, fun c hc => ?_⟩
      simp only [arrBody] at hc
      rcases List.mem_or_eq_of_mem_set hc with hmb | hEq
      · obtain ⟨b'', hcl'', _, hleaf⟩ := hdL.2 l (.root rfl)
        have : b'' = b := (Cell.live.inj (Option.some.inj (hcl''.symm.trans hcl))).2.2; subst b''
        exact hleaf c hmb
      · subst hEq; exact hdVal.1
    · rw [hH3_sub q ⟨u, hu', hru'⟩]
      rcases List.mem_or_eq_of_mem_set hu' with hmb | rfl
      · exact hdL.2 q (hfieldReach u hmb q hru')
      · exact hdVal.2 q hru'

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
        | .fresh true => if Γ.arrResultIsDun op args allCD then Γ₃.addDunOwn x else Γ₃.addUniqOwn x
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
                  simp [DeepCtx.addDunOwn, DeepCtx.addUniqOwn, Ctx.isUniq, Ctx.addUniqOwn,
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
            · subst y; simp [DeepCtx.addDunOwn, Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert,
                Src.NatMap.contains, Src.NatMap.get?_insert]
            · simp only [DeepCtx.isDun, DeepCtx.addDunOwn, Src.NatSet.insert, Src.NatMap.contains,
                Src.NatMap.get?_insert_ne _ _ hyx] at hy
              simp only [DeepCtx.addDunOwn, Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert,
                Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hyx]
              exact hsub3 y hy
          | false =>
            simp only [hda, Bool.false_eq_true, ↓reduceIte] at hy ⊢
            by_cases hyx : y = x
            · subst y; simp [DeepCtx.addUniqOwn, Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert,
                Src.NatMap.contains, Src.NatMap.get?_insert]
            · simp only [DeepCtx.addUniqOwn, Ctx.isUniq, Ctx.addUniqOwn, Src.NatSet.insert,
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
              | true => simp only [hda, ↓reduceIte] at hnim; exact hnim
              | false => simp only [hda, Bool.false_eq_true, ↓reduceIte] at hnim; exact hnim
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
              simp only [hda, ↓reduceIte, DeepCtx.addDunOwn, Ctx.avail_eq, Ctx.isImm,
                Ctx.tokens_eq, Ctx.borrowed_eq, Ctx.isPbrw, Ctx.addUniqOwn, Ctx.addOwn,
                Src.NatMap.get?_insert_ne _ _ hyx] at hy ⊢
              exact hy
            | false =>
              simp only [hda, Bool.false_eq_true, ↓reduceIte, DeepCtx.addUniqOwn, Ctx.avail_eq,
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
    simpa [primSig_ofLimbs_true, DeepCtx.arrOpMayShareRead, DeepCtx.arrResultIsDun] using hEq'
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
