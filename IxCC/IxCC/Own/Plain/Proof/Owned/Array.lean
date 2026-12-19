import IxCC.Own.Plain.Proof.Owned.Reset
import IxCC.Own.Plain.Proof.Arrays
import IxCC.Own.Proof.Immortal

/-! # An array primitive, against the source's step

`arr_step`: from the checker's verdict on `x := op args` for an array operation under its
signature (`primStep` with `primSig`, which is `arrSig`) and the source's outcome, Own's outcome
(`Own.Plain.evalArr`) and the state after the binding. Fir and Own compute the same operation
over their value models (`Src.ArrOp.eval_refines` at `Own.Proof.modelRel_pden`), so a source trap
is an Own trap and a source value is matched. On a value:
* `size`, `toList`: an immediate, nothing consumed, the heap unchanged (`prim_step_pure`);
* `get`: the element, borrowed from its array as a projection's field is (`bindBorrow`);
* an array: the consumed arguments' tokens are taken (`takeConsumed_vals`), then
  - the empty array is the immediate, and the consumed values are released (`release_step`);
  - in place (`set`, `push`, `pop` of a cell with one reference, `inPlace_spec`): the reused
    cell takes the old elements and the stored value (`reuseCell_balance`), the element it no
    longer holds is released, and every value held elsewhere keeps its cells
    (`ReachablePreserved.reuseCell_hold`);
  - by copy: every element is incremented (`incList_held`), the cell allocated, and the consumed
    values released (`release_step`);
  and the result is bound as a fresh cell with one reference (`bindUniqOwned`), or as owned when
  a table row gives the reserved key fields (`primSig`). -/

set_option autoImplicit false

namespace IxCC.Own.Plain

variable {nc : Bool}

open Rc
open IxCC.Sem (Result)
open IxCC.Fir (Var Arg)

/-! ## Pieces that need no ownership state -/

/-- A signature that marks no argument an immediate leaves the context alone. -/
theorem markImm_noImm : ∀ (Γ : Ctx) {us : List ArgUse} (args : List Arg),
    ArgUse.imm ∉ us → markImm Γ us args = Γ
  | Γ, [], args, _ => by cases args <;> rfl
  | Γ, u :: us, [], _ => by cases u <;> rfl
  | Γ, u :: us, a :: as, h => by
    have ih := markImm_noImm Γ (us := us) as (fun hm => h (List.mem_cons_of_mem _ hm))
    cases u with
    | imm => exact absurd List.mem_cons_self h
    | read => cases a <;> exact ih
    | consume => cases a <;> exact ih

/-- A signature that consumes nothing consumes no value. -/
theorem consumedVals_nil_of : ∀ {us : List ArgUse} (vs : List RVal), ArgUse.consume ∉ us →
    consumedVals us vs = []
  | [], vs, _ => by cases vs <;> rfl
  | u :: us, [], _ => by cases u <;> rfl
  | u :: us, v :: vs, h => by
    cases u with
    | consume => exact absurd List.mem_cons_self h
    | read => exact consumedVals_nil_of (us := us) vs (fun hm => h (List.mem_cons_of_mem _ hm))
    | imm => exact consumedVals_nil_of (us := us) vs (fun hm => h (List.mem_cons_of_mem _ hm))

theorem consume_mem_of_consumedVals {us : List ArgUse} {vs : List RVal}
    (h : consumedVals us vs ≠ []) : ArgUse.consume ∈ us :=
  if hm : ArgUse.consume ∈ us then hm else absurd (consumedVals_nil_of vs hm) h

theorem canDup_mem {H : Heap nc} {external : Nat → Nat} {pending : List RVal} {v : RVal}
    (hb : Balance H external pending) (hv : v ∈ pending) : CanDup H v := by
  cases v with
  | loc l =>
    have h := hb l
    have hp := refsIn_pos hv
    change 0 < dynCount H l
    omega
  | lit _ | ctor0 _ | erased => trivial

/-- An element of an array is backed by an edge of its cell. -/
theorem asArr_borrowVal {H : Heap nc} {a u : RVal} {fs : List RVal} (h : a.asArr H = some fs)
    (hu : u ∈ fs) : BorrowVal H u := by
  cases a with
  | loc l =>
    rw [RVal.asArr_loc] at h
    split at h
    · next rc m b hc =>
      split at h
      · simp only [Option.some.injEq] at h; subst h
        cases u with
        | loc k =>
          change 0 < edgeCount H k
          have h1 := refsIn_fields_le hc k
          have h2 := refsIn_pos hu
          omega
        | lit _ | ctor0 _ | erased => trivial
      · cases h
    · cases h
  | ctor0 c =>
    simp only [RVal.asArr] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; cases hu
    · cases h
  | lit _ | erased => simp [RVal.asArr] at h

/-- An element of a pinned boxed list in `H` is backed by an edge of its `cons` cell. -/
theorem asListAux_borrowVal {H : Heap nc} {nilC consC : Fir.CtorInfo} :
    ∀ (fuel : Nat) {v u : RVal} {fs : List RVal},
      RVal.asListAux nilC consC H fuel v = some fs → u ∈ fs → BorrowVal H u
  | _, .ctor0 _, _, _, h, hu => by
    simp only [RVal.asListAux] at h
    split at h
    · cases h; cases hu
    · cases h
  | _, .lit _, _, _, h, _ => by simp [RVal.asListAux] at h
  | _, .erased, _, _, h, _ => by simp [RVal.asListAux] at h
  | 0, .loc _, _, _, h, _ => by simp [RVal.asListAux] at h
  | fuel + 1, .loc l, u, fs, h, hu => by
    simp only [RVal.asListAux] at h
    cases hc : H.cell? l with
    | none => simp [hc] at h
    | some cell =>
      cases cell with
      | dead => simp [hc] at h
      | live rc m b =>
        simp only [hc] at h
        split at h
        · cases h; cases hu
        · split at h
          · cases hbf : b.fields with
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
                  rcases List.mem_cons.mp hu with rfl | hu'
                  · cases u with
                    | loc k =>
                      change 0 < edgeCount H k
                      have h1 := refsIn_fields_le hc k
                      have h2 : 0 < refsIn k b.fields := by rw [hbf]; simp [refsIn]; omega
                      omega
                    | lit _ | ctor0 _ | erased => trivial
                  · exact asListAux_borrowVal fuel hfs' hu'
          · cases h

theorem asList_borrowVal {H : Heap nc} {nilC consC : Fir.CtorInfo} {l u : RVal} {fs : List RVal}
    (h : l.asList nilC consC H = some fs) (hu : u ∈ fs) : BorrowVal H u :=
  asListAux_borrowVal (H.size + 1) h hu

theorem asArr_cell {H : Heap nc} {l rc : Nat} {m : OMode} {b : Body} {fs : List RVal}
    (hc : H.cell? l = some (.live rc m b)) (h : (RVal.loc l).asArr H = some fs) : fs = b.fields := by
  rw [RVal.asArr_loc, hc] at h
  simp only at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

theorem uniqueBody_some {H : Heap nc} {l : Nat} {b : Body} (h : uniqueBody H l = some b) :
    H.cell? l = some (.live 1 .dyn b) := by
  unfold uniqueBody at h
  split at h
  · next b' hc => cases h; exact hc
  · cases h

theorem map_val_inj : ∀ {xs ys : List RVal}, xs.map PVal.val = ys.map PVal.val → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq, PVal.val.injEq] at h
    rw [h.1, map_val_inj h.2]

theorem dropLast_append_of_getLast? : ∀ {l : List RVal} {a : RVal},
    l.getLast? = some a → l.dropLast ++ [a] = l
  | [], _, h => by cases h
  | [x], a, h => by
    have : x = a := by simpa using h
    subst this; rfl
  | x :: y :: l, a, h => by
    have h' : (y :: l).getLast? = some a := h
    show x :: ((y :: l).dropLast ++ [a]) = x :: y :: l
    rw [dropLast_append_of_getLast? h']

theorem refsIn_set (k : Nat) : ∀ {fs : List RVal} {i : Nat} {old : RVal} (v : RVal),
    fs[i]? = some old → refsIn k (fs.set i v) + refsIn k [old] = refsIn k fs + refsIn k [v]
  | [], _, _, _, h => by simp at h
  | f :: fs, 0, old, v, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [List.set_cons_zero, refsIn]; omega
  | f :: fs, i + 1, old, v, h => by
    have := refsIn_set k (fs := fs) (i := i) v (by simpa using h)
    simp only [List.set_cons_succ, refsIn] at this ⊢; omega

/-- **What an in-place update is**: `set`, `push` or `pop` of a cell with one reference, whose
token the primitive consumes first; the old elements and the other consumed values are, location
by location, the new elements and the ones the update drops, which were the cell's. -/
theorem inPlace_spec {H : Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {op : Src.ArrOp}
    {vs us removed : List RVal} {l : Nat}
    (hin : inPlace H op vs = some (l, removed))
    (he : op.eval (Own.pmodel H lc) (vs.map .val) = .ok (.arr (us.map .val))) :
    ∃ b others, H.cell? l = some (.live 1 .dyn b) ∧
      consumedVals (arrSig op).args vs = .loc l :: others ∧
      (∀ k, refsIn k b.fields + refsIn k others = refsIn k us + refsIn k removed) ∧
      (∀ v, v ∈ removed → v ∈ b.fields) := by
  cases op with
  | set =>
    match vs, hin, he with
    | [.loc l', .lit (.nat i), v], hin, he =>
      simp only [inPlace] at hin
      cases hu : uniqueBody H l' with
      | none => simp [hu] at hin
      | some b =>
        cases hf : b.fields[i]? with
        | none => simp [hu, hf] at hin
        | some old =>
          simp only [hu, hf, Option.some.injEq, Prod.mk.injEq] at hin
          obtain ⟨rfl, rfl⟩ := hin
          have hcl := uniqueBody_some hu
          simp only [List.map, Src.ArrOp.eval] at he
          split at he
          · next xs n hxs hn =>
            obtain ⟨fs, hfs, rfl⟩ := pmodel_asArr_val hxs
            have hfb := asArr_cell hcl hfs
            subst hfb
            have hni : n = i := by
              simp only [Own.pmodel, Own.PVal.asNat, Option.some.injEq] at hn; exact hn.symm
            subst hni
            split at he
            · simp only [Result.ok.injEq, Own.pmodel, Own.PVal.arr.injEq] at he
              have hus : us = b.fields.set n v := map_val_inj (by rw [List.map_set]; exact he.symm)
              subst hus
              refine ⟨b, [v], hcl, rfl, fun k => (refsIn_set k v hf).symm, ?_⟩
              intro u hu'
              simp only [List.mem_singleton] at hu'; subst hu'
              exact List.mem_of_getElem? hf
            · cases he
          · cases he
    | [], hin, _ | [_], hin, _ | [_, _], hin, _ | _ :: _ :: _ :: _ :: _, hin, _ =>
      simp [inPlace] at hin
    | [.lit _, _, _], hin, _ | [.ctor0 _, _, _], hin, _ | [.erased, _, _], hin, _ =>
      simp [inPlace] at hin
    | [.loc _, .loc _, _], hin, _ | [.loc _, .ctor0 _, _], hin, _ | [.loc _, .erased, _], hin, _
    | [.loc _, .lit (.str _), _], hin, _ =>
      simp [inPlace] at hin
  | push =>
    match vs, hin, he with
    | [.loc l', v], hin, he =>
      simp only [inPlace] at hin
      cases hu : uniqueBody H l' with
      | none => simp [hu] at hin
      | some b =>
        simp only [hu, Option.some.injEq, Prod.mk.injEq] at hin
        obtain ⟨rfl, rfl⟩ := hin
        have hcl := uniqueBody_some hu
        simp only [List.map, Src.ArrOp.eval] at he
        split at he
        · next xs hxs =>
          obtain ⟨fs, hfs, rfl⟩ := pmodel_asArr_val hxs
          have hfb := asArr_cell hcl hfs
          subst hfb
          simp only [Result.ok.injEq, Own.pmodel, Own.PVal.arr.injEq] at he
          have hus : us = b.fields ++ [v] := map_val_inj (by simp [he])
          subst hus
          refine ⟨b, [v], hcl, rfl, fun k => by simp only [refsIn_append, refsIn]; omega, ?_⟩
          intro u hu'; cases hu'
        · cases he
    | [], hin, _ | [_], hin, _ | _ :: _ :: _ :: _, hin, _ => simp [inPlace] at hin
    | [.lit _, _], hin, _ | [.ctor0 _, _], hin, _ | [.erased, _], hin, _ => simp [inPlace] at hin
  | pop =>
    match vs, hin, he with
    | [.loc l'], hin, he =>
      simp only [inPlace] at hin
      cases hu : uniqueBody H l' with
      | none => simp [hu] at hin
      | some b =>
        cases hf : b.fields.getLast? with
        | none => simp [hu, hf] at hin
        | some last =>
          simp only [hu, hf, Option.some.injEq, Prod.mk.injEq] at hin
          obtain ⟨rfl, rfl⟩ := hin
          have hcl := uniqueBody_some hu
          simp only [List.map, Src.ArrOp.eval] at he
          split at he
          · next xs hxs =>
            obtain ⟨fs, hfs, rfl⟩ := pmodel_asArr_val hxs
            have hfb := asArr_cell hcl hfs
            subst hfb
            simp only [Result.ok.injEq, Own.pmodel, Own.PVal.arr.injEq] at he
            have hus : us = b.fields.dropLast := map_val_inj (by rw [List.map_dropLast]; exact he.symm)
            subst hus
            have hsplit := dropLast_append_of_getLast? hf
            refine ⟨b, [], hcl, rfl, fun k => ?_, ?_⟩
            · have := congrArg (refsIn k) hsplit
              rw [refsIn_append] at this
              simp only [refsIn] at this ⊢; omega
            · intro u hu'
              simp only [List.mem_singleton] at hu'; subst hu'
              rw [← hsplit]; exact List.mem_append_right _ List.mem_cons_self
          · cases he
    | [], hin, _ | _ :: _ :: _, hin, _ => simp [inPlace] at hin
    | [.lit _], hin, _ | [.ctor0 _], hin, _ | [.erased], hin, _ => simp [inPlace] at hin
  | empty | replicate | size | get | append | extract | copySlice | ofList | toList | toLimbs
  | ofLimbs =>
    simp [inPlace] at hin

/-- The values of a primitive's arguments avoid a location no available variable holds. -/
theorem evalArgs_avoid {Γ : Ctx} {ρo : Own.Env} {l : Nat}
    (hnv : ∀ x, Γ.avail x = true → ρo.get? x ≠ some (.loc l)) :
    ∀ {args : List Arg} {vs : List RVal}, (∀ x, Arg.var x ∈ args → Γ.avail x = true) →
      Own.evalArgs ρo args = some vs → ∀ v, v ∈ vs → v ≠ .loc l
  | [], vs, _, h, v, hv => by
    simp only [Own.evalArgs, Option.some.injEq] at h; subst h; cases hv
  | a :: as, vs, hav, h, v, hv => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at h
    | some u =>
      cases hs : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, hs] at h
      | some us =>
        have : u :: us = vs := by simpa [Own.evalArgs, ha, hs] using h
        subst this
        rcases List.mem_cons.mp hv with rfl | hv
        · intro hEq; subst hEq
          cases a with
          | var y => exact hnv y (hav y List.mem_cons_self) ha
          | lit _ => simp [Own.evalArg] at ha
          | erased => simp [Own.evalArg] at ha
        · exact evalArgs_avoid hnv (fun y hy => hav y (List.mem_cons_of_mem _ hy)) hs v hv

/-! ## Taking the consumed arguments -/

/-- **The consumed arguments' tokens**: after `takeConsumed`, the tokens taken are, location by
location, the values the signature consumes (`consumedVals`; a literal or an immediate is free). -/
theorem takeConsumed_vals {H : Heap nc} {ρf : Fir.Env} {ρo : Own.Env} :
    ∀ {us : List ArgUse} {args : List Arg} {vs : List RVal} {Γ Γ' : Ctx} {owned : List RVal},
      TakeInv H Γ ρf ρo owned → Own.evalArgs ρo args = some vs →
      takeConsumed Γ us args = .ok Γ' →
      ∃ owned', TakeInv H Γ' ρf ρo owned' ∧
        SameRefs owned (consumedVals us vs ++ owned') ∧ Ctx.Weaker Γ' Γ
  | [], args, vs, Γ, Γ', owned, h, _, ht => by
    have hΓ : Γ = Γ' := by cases args <;> exact Except.ok.inj ht
    subst hΓ
    refine ⟨owned, h, ?_, Ctx.Weaker.refl _⟩
    rw [consumedVals_nil_of vs (by simp)]; exact SameRefs.refl _
  | u :: us, [], vs, Γ, Γ', owned, h, hv, ht => by
    have hΓ : Γ = Γ' := by cases u <;> exact Except.ok.inj ht
    subst hΓ
    simp only [Own.evalArgs, Option.some.injEq] at hv; subst hv
    exact ⟨owned, h, by cases u <;> exact SameRefs.refl _, Ctx.Weaker.refl _⟩
  | u :: us, a :: as, vs, Γ, Γ', owned, h, hv, ht => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hv
    | some v =>
      cases hs : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, hs] at hv
      | some vs' =>
        have : v :: vs' = vs := by simpa [Own.evalArgs, ha, hs] using hv
        subst this
        by_cases hm : u = .consume ∧ ∃ y, a = .var y
        · obtain ⟨rfl, y, rfl⟩ := hm
          have ht0 : (Γ.take y >>= fun Γ₁ => takeConsumed Γ₁ us as) = .ok Γ' := ht
          cases hty : Γ.take y with
          | error e => rw [hty] at ht0; cases ht0
          | ok Γ₁ =>
            rw [hty] at ht0
            obtain ⟨v', _, owned₁, hv', _, _, h₁, hs₁, hw₁⟩ := take_sem h hty
            have hvv : v' = v := Option.some.inj (hv'.symm.trans ha)
            subst hvv
            obtain ⟨owned', h', hs', hw'⟩ := takeConsumed_vals h₁ hs ht0
            exact ⟨owned', h', hs₁.trans (SameRefs.cons v' hs'), hw'.trans hw₁⟩
        · have hstep : takeConsumed Γ (u :: us) (a :: as) = takeConsumed Γ us as := by
            cases u <;> cases a <;> first | rfl | exact absurd ⟨rfl, _, rfl⟩ hm
          rw [hstep] at ht
          obtain ⟨owned', h', hs', hw'⟩ := takeConsumed_vals h hs ht
          refine ⟨owned', h', ?_, hw'⟩
          cases u with
          | consume =>
            have himm : ImmVal v := by
              cases a with
              | var y => exact absurd ⟨rfl, y, rfl⟩ hm
              | lit _ =>
                simp only [Own.evalArg, Option.some.injEq] at ha; subst ha
                exact fun _ h => by cases h
              | erased =>
                simp only [Own.evalArg, Option.some.injEq] at ha; subst ha
                exact fun _ h => by cases h
            exact hs'.trans (SameRefs.imm_cons himm _).symm
          | read => exact hs'
          | imm => exact hs'

/-! ## Incrementing the elements -/

/-- Incrementing values each held among the roots or backed by an edge (an array's elements):
the roots gain them; edges, every value's readback, every reachable cell and every live body are
kept. -/
theorem incList_held {H : Heap nc} {external : Nat → Nat} {P : Nat → Prop} :
    ∀ (vs : List RVal) {roots : List RVal},
      Balance H external roots →
      (∀ u, u ∈ vs → u ∈ roots ∨ BorrowVal H u) →
      IsoClosed H P →
      (∀ l, P l → refsIn l vs = 0) →
      ∃ H', incList H vs = some H' ∧ Balance H' external (vs ++ roots) ∧
        (∀ ext, ReachablePreserved H H' ext) ∧ (∀ k, edgeCount H' k = edgeCount H k) ∧
        PrivPreserved H H' P ∧ (∀ root, H.value? root = H'.value? root) ∧ H'.size = H.size ∧
        (∀ v, BorrowVal H v → BorrowVal H' v) ∧
        (∀ (K : Lam.Known) (v : RVal) (key : Key.CtorKey) (fs : List RVal),
          v.asCtor K H = some (key, fs) → v.asCtor K H' = some (key, fs))
  | [], roots, hb, _, hpe, _ =>
    ⟨H, rfl, hb, fun ext => ReachablePreserved.refl H ext, fun _ => rfl, PrivPreserved.refl,
      fun _ => rfl, rfl, fun _ h => h, fun _ _ _ _ h => h⟩
  | u :: us, roots, hb, hheld, hpe, hpv => by
    have hcu : CanDup H u := by
      rcases hheld u List.mem_cons_self with hm | hbu
      · exact canDup_mem hb hm
      · exact hbu.canDup hb
    obtain ⟨H₁, hi, hb₁, hval₁⟩ := inc_root hb hcu
    have hedge₁ : ∀ k, edgeCount H₁ k = edgeCount H k := inc_edgeCount hi
    have hne : ∀ l, P l → u ≠ .loc l := fun l hl hEq => by
      have h0 := hpv l hl
      subst hEq; simp [refsIn] at h0
    have hpriv₁ : PrivPreserved H H₁ P := PrivPreserved.inc hpe hne hi
    have hheld₁ : ∀ z, z ∈ us → z ∈ u :: roots ∨ BorrowVal H₁ z := fun z hz => by
      rcases hheld z (List.mem_cons_of_mem _ hz) with hm | hbz
      · exact Or.inl (List.mem_cons_of_mem _ hm)
      · exact Or.inr (hbz.inc hi)
    have hus_priv : ∀ l, P l → refsIn l us = 0 := fun l hl => by
      have h0 := hpv l hl; simp only [refsIn] at h0; omega
    obtain ⟨H₂, hinc, hb₂, hrp₂, hedge₂, hpriv₂, hval₂, hsz₂, hbrw₂, hac₂⟩ :=
      incList_held us hb₁ hheld₁ (hpe.of_privPreserved hpriv₁) hus_priv
    have hsz₁ : H₁.size = H.size := (changeCount_sameBodies hi).1.symm
    refine ⟨H₂, by simp only [incList, hi]; exact hinc, ?_, ?_, ?_, hpriv₁.trans hpriv₂, ?_, ?_,
      ?_, ?_⟩
    · refine SameRefs.balance ?_ hb₂
      intro k; simp only [List.cons_append, refsIn_append, refsIn]; omega
    · intro ext
      exact (ReachablePreserved.inc hi).trans (hrp₂ ext)
    · intro k; rw [hedge₂ k, hedge₁ k]
    · intro root; rw [hval₁ root, hval₂ root]
    · rw [hsz₂, hsz₁]
    · intro v hv; exact hbrw₂ v (hv.inc hi)
    · intro K v key fs hac; exact hac₂ K v key fs (asCtor_inc hi hac)

/-! ## Releasing the consumed values -/

section
variable {functions : Signatures} {H : Heap nc} {external : Nat → Nat} {live : List Var}
  {Γ : Ctx} {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal} {lex : Joins} {Δ : JCtx}
  {Jf : List Fir.JEntry} {Jo : List JEntry} {borrows : BorrowSigs} {uniqs : UniqSigs}
  {retUniq : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {priv : Nat → Prop}
  {slots : Src.NatMap RVal} {slotVals : List RVal} {jUniqs : JUniq} {strictCtor0 : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}

/-- Once `dun` is cut to its immediates, a borrowed value avoiding `priv` avoids everything
private: no deeply unique subtree is left in `localPriv`. -/
theorem OwnedPre.cut_avoid_of_borrow {c : Bool}
    (pre : OwnedPre functions H external live (Γ.cutDunIf c) ρf ρo owned lex Δ
      Jf Jo borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    (hc : c = true) {u : RVal} (hb : BorrowVal H u) (hp : ∀ l, priv l → u ≠ .loc l) :
    ∀ l, pre.localPriv l → u ≠ .loc l :=
  pre.localPrivK_avoid_of_borrow (fun z _ hz hi => by
    have h := (Ctx.isDun_cutDunIf.1 hz).1 hc
    change Γ.isImm z = false at hi
    rw [h] at hi
    cases hi) hb hp

/-- What is private after a step that may release is what was private before (a release keeps the
reset slots, the unique and deeply unique variables and the immediates; the deeply unique
subtrees are the same cells when the heap step preserves them). -/
theorem OwnedPre.localPriv_releaseIf (pre : OwnedPre functions H external live Γ ρf ρo owned lex Δ
      Jf Jo borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {H' : Heap nc} {owned' : List RVal} {rel : Bool}
    (pre' : OwnedPre functions H' external live (if rel then Γ.release else Γ) ρf ρo owned' lex Δ
      Jf Jo borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    (hp : PrivPreserved H H' pre.localPriv) {l : Nat} (h : pre'.localPriv l) : pre.localPriv l := by
  cases rel <;>
  · rcases h with h | h | h | ⟨z, vz, hkz, hz, hi, hv, hr⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨z, vz, hkz, hz, hi, hv,
        (ReachFromVal.iff_of_privPreserved (hp.mono (pre.dun_reach_localPrivK hz hkz hv)) l).1 hr⟩))

/-- **Releasing the consumed values** (`dropAll`), a release when the signature says so; a
signature that releases nothing consumes nothing. Every value held by the roots `rest` keeps its
cells. -/
theorem release_step (pre : OwnedPre functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {consumed rest : List RVal} {rel : Bool} (hrel : consumed ≠ [] → rel = true)
    (hb : Balance H external (consumed ++ rest))
    (hrest : ∀ k, refsIn k (owned ++ slotVals) ≤ refsIn k rest)
    (hloc : ∀ l, pre.localPriv l → refsIn l consumed = 0) :
    ∃ H', Rc.dropAll H consumed = some H' ∧
      OwnedPre functions H' external live (if rel then Γ.release else Γ) ρf ρo owned lex Δ Jf Jo
        borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun jDuns ∧
      Balance H' external rest ∧ ReachablePreserved H H' (holdRoots external rest) ∧
      PrivPreserved H H' pre.localPriv := by
  have hheld : Balance H (holdRoots external rest) consumed := balance_hold.mp hb
  obtain ⟨H', hd, hb'⟩ := dropAll_balance H consumed hheld
  have hrp : ReachablePreserved H H' (holdRoots external rest) :=
    ReachablePreserved.dropAll H consumed hheld hd
  have hpriv : PrivPreserved H H' pre.localPriv :=
    PrivPreserved.dropAll H consumed pre.localPriv_closed hloc hd
  refine ⟨H', hd, ?_, balance_unhold hb', hrp, hpriv⟩
  cases rel with
  | true =>
    simp only [↓reduceIte]
    exact pre.release.call (release_borrowed pre.epochs)
      (hrp.mono_ext (fun l => by simp only [holdRoots]; have := hrest l; omega)) hpriv
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnil : consumed = [] := by
      cases consumed with
      | nil => rfl
      | cons c cs => exact absurd (hrel (List.cons_ne_nil c cs)) (by simp)
    subst hnil
    simp only [Rc.dropAll, Option.some.injEq] at hd
    subst hd
    exact pre

end

/-! ## The step -/

theorem dens_of_pdens_map {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {H : Heap nc} :
    ∀ {us : List RVal} {ws : List Fir.Val},
      Own.Proof.PDens lc H (us.map .val) ws → Sem.Forall2 (Proof.Den H) us ws
  | [], _, h => by cases h; exact .nil
  | _ :: _, _, h => by
    cases h with
    | cons hp hps =>
      cases hp with
      | val hd => exact .cons hd (dens_of_pdens_map hps)

/-- `allocListStep_owned` in either mode, for a `cons` constructor whose key is not the reserved
`.arr` in the big-`Nat` mode (so its cells are not naturals'). -/
theorem allocListStep_ownedN {nilC consC : Fir.CtorInfo} {external : Nat → Nat} {P : Nat → Prop}
    {roots : List RVal} (hcons : nc = true → consC.key ≠ .arr) :
    ∀ {xs : List RVal} {wsHead wsTail : List Fir.Val} {H : Heap nc} {acc : RVal},
      Sem.Forall2 (Proof.Den H) xs wsHead →
      Balance H external (acc :: roots) →
      Proof.Den H acc (Fir.Val.ofList nilC consC wsTail) →
      (∀ u, u ∈ xs → BorrowVal H u) →
      IsoClosed H P →
      (∀ l, P l → refsIn l xs = 0) →
      (∀ l, P l → acc ≠ .loc l) →
      ∃ r H', allocListStep consC H acc xs = some (r, H') ∧
        Balance H' external (r :: roots) ∧
        Proof.Den H' r (Fir.Val.ofList nilC consC (wsHead.reverse ++ wsTail)) ∧
        (∀ v w, Proof.Den H v w → Proof.Den H' v w) ∧
        (∀ v, BorrowVal H v → BorrowVal H' v) ∧
        ReachablePreserved H H' external ∧
        (∀ (K : Lam.Known) (v : RVal) (key : Key.CtorKey) (fs : List RVal),
          v.asCtor K H = some (key, fs) → v.asCtor K H' = some (key, fs)) ∧
        PrivPreserved H H' P ∧
        (∀ l, P l → r ≠ .loc l)
  | [], [], wsTail, H, acc, .nil, hb, haccD, _, hPl, _, haccP =>
    ⟨acc, H, rfl, hb, by simpa using haccD, fun _ _ h => h, fun _ h => h,
      ReachablePreserved.refl H external, fun _ _ _ _ h => h,
      PrivPreserved.refl, haccP⟩
  | x :: xs, wx :: wsHead, wsTail, H, acc, .cons hxD hxsD, hb, haccD, hbrw, hPl, hxsP, haccP => by
    have hcu : CanDup H x := (hbrw x List.mem_cons_self).canDup hb
    obtain ⟨H₁, hi, hb₁, hval₁⟩ := inc_root hb hcu
    have hsz₁ : H₁.size = H.size := (changeCount_sameBodies hi).1.symm
    have hxP : ∀ l, P l → x ≠ .loc l := fun l hl hEq => by
      have h0 := hxsP l hl; subst hEq; simp [refsIn] at h0
    have hxsP' : ∀ l, P l → refsIn l xs = 0 := fun l hl => by
      have h0 := hxsP l hl; simp only [refsIn] at h0; omega
    have hpriv₁ : PrivPreserved H H₁ P := PrivPreserved.inc hPl hxP hi
    let bCons : Body := { ctor := consC, fields := [x, acc] }
    let loc := (H₁.alloc .rc bCons).1
    let H₂ := (H₁.alloc .rc bCons).2
    have hbal₂ : Balance H₂ external (loc :: roots) := by
      have hb1' : Balance H₁ (holdRoots external roots) bCons.fields := by
        apply balance_hold.mp
        refine SameRefs.balance ?_ hb₁
        intro k; simp only [bCons, refsIn_append, refsIn]; omega
      have hb2' := balance_alloc (b := bCons) hb1'
      exact balance_hold.mpr (by simpa only [loc, H₂] using hb2')
    have hden₁ : ∀ v w, Proof.Den H v w → Proof.Den H₁ v w := fun v w hd => by
      unfold Proof.Den at hd ⊢; rw [← hval₁ v]; exact hd
    have hden₂ : ∀ v w, Proof.Den H v w → Proof.Den H₂ v w := fun v w hd =>
      (hden₁ v w hd).ext (Proof.Ext.alloc .rc H₁ bCons)
    have hlocD : Proof.Den H₂ loc (Fir.Val.ofList nilC consC (wx :: wsTail)) := by
      simpa only [Fir.Val.ofList, loc, H₂, bCons] using
        Proof.den_allocN .rc H₁ consC (.cons (hden₁ x wx hxD) (.cons (hden₁ acc _ haccD) .nil))
          (by cases nc with
            | false => rfl
            | true => exact natCellAt_of_key_ne (hcons rfl))
    have hbrw₂ : ∀ v, BorrowVal H v → BorrowVal H₂ v := fun v hv => (hv.inc hi).alloc bCons
    have hrp₂ : ReachablePreserved H H₂ external :=
      (ReachablePreserved.inc hi).trans (ReachablePreserved.alloc H₁ external bCons)
    have hac₂ : ∀ (K : Lam.Known) (v : RVal) (key : Key.CtorKey) (fs : List RVal),
        v.asCtor K H = some (key, fs) → v.asCtor K H₂ = some (key, fs) := fun K v key fs hac =>
      asCtor_alloc (asCtor_inc hi hac)
    have hpriv₂ : PrivPreserved H H₂ P :=
      hpriv₁.trans (PrivPreserved.alloc (hPl.of_privPreserved hpriv₁)
        (fun l hl => by
          have h1 := hxP l hl
          have h2 := haccP l hl
          simp [bCons, refsIn, h1, h2]))
    have hlocP : ∀ l, P l → loc ≠ .loc l := fun l hl hEq => by
      have hlt : l < H.size := hPl.1 l hl
      simp only [loc, Proof.alloc_fst, RVal.loc.injEq] at hEq
      omega
    have hPl₂ : IsoClosed H₂ P := hPl.of_privPreserved hpriv₂
    obtain ⟨r, H', hal', hb', hrD', hden', hbrw', hrp', hac', hpriv', hrP'⟩ :=
      allocListStep_ownedN (nilC := nilC) (consC := consC) (external := external) (P := P) hcons
        (roots := roots) (wsTail := wx :: wsTail)
        (Sem.Forall2.mono hden₂ hxsD) hbal₂ hlocD
        (fun u hu => hbrw₂ u (hbrw u (List.mem_cons_of_mem _ hu))) hPl₂ hxsP' hlocP
    refine ⟨r, H', ?_, hb', ?_, fun v w hd => hden' v w (hden₂ v w hd),
      fun v hv => hbrw' v (hbrw₂ v hv), hrp₂.trans hrp',
      fun K v k fs h => hac' K v k fs (hac₂ K v k fs h), hpriv₂.trans hpriv', hrP'⟩
    · simp only [allocListStep, hi, bind, Option.bind]
      exact hal'
    · simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hrD'

/-- **Allocating a boxed linked list spine (`allocListStep`) under ownership balance**:
increments each borrowed element `x ∈ xs`, allocates a fresh `consC` cell `[x, acc]`, and
preserves `Balance`, `Den`, `BorrowVal`, `ReachablePreserved`, `asCtor`, and `PrivPreserved`. -/
theorem allocListStep_owned {nilC consC : Fir.CtorInfo} {external : Nat → Nat} {P : Nat → Prop}
    {roots : List RVal} :
    ∀ {xs : List RVal} {wsHead wsTail : List Fir.Val} {H : Heap} {acc : RVal},
      Sem.Forall2 (Proof.Den H) xs wsHead →
      Balance H external (acc :: roots) →
      Proof.Den H acc (Fir.Val.ofList nilC consC wsTail) →
      (∀ u, u ∈ xs → BorrowVal H u) →
      IsoClosed H P →
      (∀ l, P l → refsIn l xs = 0) →
      (∀ l, P l → acc ≠ .loc l) →
      ∃ r H', allocListStep consC H acc xs = some (r, H') ∧
        Balance H' external (r :: roots) ∧
        Proof.Den H' r (Fir.Val.ofList nilC consC (wsHead.reverse ++ wsTail)) ∧
        (∀ v w, Proof.Den H v w → Proof.Den H' v w) ∧
        (∀ v, BorrowVal H v → BorrowVal H' v) ∧
        ReachablePreserved H H' external ∧
        (∀ (K : Lam.Known) (v : RVal) (key : Key.CtorKey) (fs : List RVal),
          v.asCtor K H = some (key, fs) → v.asCtor K H' = some (key, fs)) ∧
        PrivPreserved H H' P ∧
        (∀ l, P l → r ≠ .loc l) :=
  allocListStep_ownedN (nc := false) (fun h => nomatch h)

theorem forall2_reverse {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, Sem.Forall2 R xs ys → Sem.Forall2 R xs.reverse ys.reverse
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => by
    simp only [List.reverse_cons]
    exact (forall2_reverse hs).append (.cons h .nil)

/-- An element drawn by an array primitive avoids a closed set that its arguments avoid. -/
theorem elem_avoid_priv {H : Heap nc} {priv : Nat → Prop} (hiso : IsoClosed H priv)
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {op : Src.ArrOp} {vs : List RVal} {u : RVal}
    (hargs : ∀ l, priv l → ∀ v, v ∈ vs → v ≠ .loc l) (hu : ElemOrigin H lc op vs u) :
    ∀ l, priv l → u ≠ .loc l := by
  rcases hu with hcm | ⟨a, ha, _, fs, hfs, hm⟩ | ⟨_, _, _, a, ha, _, fs, hfs, hm⟩ | ⟨_, rfl⟩
  · exact fun l hl => hargs l hl u (mem_consumedVals hcm)
  · exact hiso.asArr_avoid (fun k hk => hargs k hk a ha) hfs hm
  · exact hiso.asList_avoid (fun k hk => hargs k hk a ha) hfs u hm
  · exact fun _ _ h => by cases h

/-! ## Deep uniqueness of an array result: heap lemmas -/

private theorem mem_of_mem_dropLast {α : Type} : ∀ {xs : List α} {x : α}, x ∈ xs.dropLast → x ∈ xs
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: xs, x, h => by
    simp only [List.dropLast, List.mem_cons] at h ⊢
    rcases h with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (List.mem_cons.mp (mem_of_mem_dropLast h'))

/-- Immediate-fill array allocation (`Array.replicate n fill` with immediate `fill` satisfying
`ImmUniq`) yields a `DeepUniqVal` cell. -/
theorem DeepUniqVal.of_imm_fields_alloc {ctors : List Lam.CtorInfo} {H : Heap nc}
    {external : Nat → Nat} {owned' : List RVal} {b : Body} {strictCtor0 : Bool}
    (hu : UniqVal ctors (H.alloc .rc b).2 external owned' (H.alloc .rc b).1 strictCtor0)
    (himm : ∀ u, u ∈ b.fields → ImmUniq ctors u strictCtor0) :
    DeepUniqVal ctors (H.alloc .rc b).2 external owned' (H.alloc .rc b).1 strictCtor0 :=
  DeepUniqVal.of_alloc_fields hu (fun u hu' =>
    ⟨fun c he => by subst he; exact (himm (.ctor0 c) hu').2,
     fun _ hr => False.elim (ReachFromVal.imm_false (himm u hu').1 hr)⟩)

/-- `placeCopy` on `push (.ctor0 (Fir.arrInfo 0)) v` where `v` is `DeepUniqVal`: the `incList H [v]`
and `dropAll _ [.ctor0 _, v]` cancel, leaving every cell `< H.size` identical to `H` and producing
a `DeepUniqVal` fresh array cell `[v]`. -/
theorem placeCopy_push_empty_dun {ctors : List Lam.CtorInfo} {H H' : Heap nc}
    {external : Nat → Nat} {owned owned' : List RVal} {v r : RVal} {strictCtor0 : Bool}
    (hdv : DeepUniqVal ctors H external owned v strictCtor0)
    (hcopy : placeCopy H .push [.ctor0 (Fir.arrInfo 0), v] [v] = .ok (r, H'))
    (hu : UniqVal ctors H' external owned' r strictCtor0) :
    DeepUniqVal ctors H' external owned' r strictCtor0 := by
  unfold placeCopy at hcopy
  simp only [incList, arrSig, consumedVals] at hcopy
  cases v with
  | lit l =>
    have hdrop : Rc.dropAll (H.alloc .rc (arrBody [.lit l])).2 [.ctor0 (Fir.arrInfo 0), .lit l] =
        some (H.alloc .rc (arrBody [.lit l])).2 := by
      rw [Rc.dropAll.eq_def]; simp only [Rc.releaseOne]
      rw [Rc.dropAll.eq_def]; simp only [Rc.releaseOne]
      rw [Rc.dropAll.eq_def]
    simp only [Rc.inc, changeCount, bind, Option.bind] at hcopy
    rw [hdrop] at hcopy
    simp only [Option.map_some, Result.ofOption, Result.ok.injEq, Prod.mk.injEq] at hcopy
    obtain ⟨rfl, rfl⟩ := hcopy
    apply DeepUniqVal.of_imm_fields_alloc hu
    intro u hu'; simp only [arrBody, List.mem_singleton] at hu'; subst hu'
    exact ⟨(fun _ h => by cases h), trivial⟩
  | ctor0 c =>
    have hdrop : Rc.dropAll (H.alloc .rc (arrBody [.ctor0 c])).2 [.ctor0 (Fir.arrInfo 0), .ctor0 c] =
        some (H.alloc .rc (arrBody [.ctor0 c])).2 := by
      rw [Rc.dropAll.eq_def]; simp only [Rc.releaseOne]
      rw [Rc.dropAll.eq_def]; simp only [Rc.releaseOne]
      rw [Rc.dropAll.eq_def]
    simp only [Rc.inc, changeCount, bind, Option.bind] at hcopy
    rw [hdrop] at hcopy
    simp only [Option.map_some, Result.ofOption, Result.ok.injEq, Prod.mk.injEq] at hcopy
    obtain ⟨rfl, rfl⟩ := hcopy
    apply DeepUniqVal.of_imm_fields_alloc hu
    intro u hu'; simp only [arrBody, List.mem_singleton] at hu'; subst hu'
    exact ⟨(fun _ h => by cases h), hdv.1⟩
  | erased =>
    have hdrop : Rc.dropAll (H.alloc .rc (arrBody [.erased])).2 [.ctor0 (Fir.arrInfo 0), .erased] =
        some (H.alloc .rc (arrBody [.erased])).2 := by
      rw [Rc.dropAll.eq_def]; simp only [Rc.releaseOne]
      rw [Rc.dropAll.eq_def]; simp only [Rc.releaseOne]
      rw [Rc.dropAll.eq_def]
    simp only [Rc.inc, changeCount, bind, Option.bind] at hcopy
    rw [hdrop] at hcopy
    simp only [Option.map_some, Result.ofOption, Result.ok.injEq, Prod.mk.injEq] at hcopy
    obtain ⟨rfl, rfl⟩ := hcopy
    apply DeepUniqVal.of_imm_fields_alloc hu
    intro u hu'; simp only [arrBody, List.mem_singleton] at hu'; subst hu'
    exact ⟨(fun _ h => by cases h), trivial⟩
  | loc lv =>
    obtain ⟨bv, hcv, _, _, _⟩ := hdv.1
    have hlt : lv < H.size := Proof.cell?_some hcv
    rw [inc_dyn hcv (by omega) 1] at hcopy
    let H₁ := setCell H lv (.live 2 .dyn bv)
    let H₂ := (H₁.alloc .rc (arrBody [.loc lv])).2
    have hsz1 : H₁.cells.size = H.cells.size := setCell_size H lv _
    have hne1 : lv ≠ H₁.cells.size := by rw [hsz1]; exact Nat.ne_of_lt hlt
    have hcv2 : H₂.cell? lv = some (.live 2 .dyn bv) := by
      simp only [H₂, Heap.alloc, Heap.cell?, Array.getElem?_push, hne1, ↓reduceIte]
      exact (setCell_cell H lv _ hlt lv).trans (ite_eq_left rfl)
    have hdrop : Rc.dropAll H₂ [.ctor0 (Fir.arrInfo 0), .loc lv] =
        some (setCell H₂ lv (.live 1 .dyn bv)) := by
      rw [Rc.dropAll.eq_def]; simp only [Rc.releaseOne]
      have hrel : Rc.releaseOne H₂ (.loc lv) [] = some (setCell H₂ lv (.live 1 .dyn bv), []) := by
        simp [Rc.releaseOne, hcv2]
      rw [Rc.dropAll.eq_def]; simp only
      split
      · next h => rw [hrel] at h; cases h
      · next H' ps' h =>
        rw [hrel] at h; cases h
        rw [Rc.dropAll.eq_def]
    change Result.ofOption ((Rc.dropAll H₂ [.ctor0 (Fir.arrInfo 0), .loc lv]).map
      ((H₁.alloc .rc (arrBody [.loc lv])).1, ·)) = .ok (r, H') at hcopy
    rw [hdrop] at hcopy
    simp only [Option.map_some, Result.ofOption, Result.ok.injEq, Prod.mk.injEq] at hcopy
    obtain ⟨rfl, rfl⟩ := hcopy
    have hlocEq : (H₁.alloc .rc (arrBody [.loc lv])).1 = (H.alloc .rc (arrBody [.loc lv])).1 := by
      simp [Heap.alloc, hsz1]
    have hcellEq : ∀ k, (setCell H₂ lv (.live 1 .dyn bv)).cell? k =
        (H.alloc .rc (arrBody [.loc lv])).2.cell? k := by
      intro k
      have hlt2 : lv < H₂.size := by
        simp only [H₂, Heap.alloc, Heap.size, Array.size_push, hsz1]
        change lv < H.size at hlt; simp only [Heap.size] at hlt; omega
      rw [setCell_cell H₂ lv _ hlt2 k]
      by_cases hkl : lv = k
      · subst hkl
        have hne : lv ≠ H.cells.size := Nat.ne_of_lt hlt
        simp only [↓reduceIte, Heap.alloc, Heap.cell?, Array.getElem?_push, hne]
        exact hcv.symm
      · rw [ite_eq_right hkl]
        simp only [H₂, Heap.alloc, Heap.cell?, Array.getElem?_push, hsz1]
        by_cases hks : k = H.cells.size
        · simp [hks]
        · simp only [hks, ↓reduceIte]
          change H₁.cell? k = H.cell? k
          rw [setCell_cell H lv _ hlt k, ite_eq_right hkl]
    have hHeq : setCell H₂ lv (.live 1 .dyn bv) = (H.alloc .rc (arrBody [.loc lv])).2 := by
      cases hs : setCell H₂ lv (.live 1 .dyn bv) with
      | mk cs1 =>
        cases ha : (H.alloc .rc (arrBody [.loc lv])).2 with
        | mk cs2 =>
          congr 1
          apply Array.ext'
          apply List.ext_getElem?
          intro k
          have hk := hcellEq k
          rw [hs, ha] at hk
          simpa [Heap.cell?] using hk
    rw [hHeq, hlocEq] at hu ⊢
    apply DeepUniqVal.of_alloc_fields hu
    intro u hu'
    simp only [arrBody, List.mem_singleton] at hu'
    subst hu'
    exact ⟨(fun _ h => by cases h), hdv.2⟩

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
theorem inPlace_dun_result {ctors : List Lam.CtorInfo} {H H₁ H' : Heap nc}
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
  obtain ⟨hpres, _⟩ := PrivPreserved.dropAll_closed H₁ removed hisoCl1 hremAvoid hd₂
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
theorem placeCopy_set_dun {ctors : List Lam.CtorInfo} {H H₁ H₃ : Heap nc}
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
    obtain ⟨hpresOld, _⟩ := PrivPreserved.dropAll_closed H_pre [old] hisoCl holdAvoid hd_old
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

/-- What a primitive's `freshDun` claim needs of its argument values `vs` (uses `us`) in a heap:
`consumed`, every consumed value deeply unique; `immFill`, two arguments, the second an immediate
valid as a unique value. `Ctx.freshDun` establishes it (`OwnedState.freshDun_sem`). -/
def FreshDunSem (ctors : List Lam.CtorInfo) (H : Heap nc) (external : Nat → Nat)
    (owned : List RVal) (strictCtor0 : Bool) : FreshDun → List ArgUse → List RVal → Prop
  | .never, _, _ => False
  | .always, _, _ => True
  | .consumed, us, vs => ∀ u, u ∈ consumedVals us vs → DunVal ctors H external owned u strictCtor0
  | .immFill, _, vs => ∃ n fill, vs = [n, fill] ∧ ImmUniq ctors fill strictCtor0

theorem FreshDunSem.consumed {ctors : List Lam.CtorInfo} {H : Heap nc} {external : Nat → Nat}
    {owned : List RVal} {strictCtor0 : Bool} {us : List ArgUse} {vs : List RVal}
    (h : FreshDunSem ctors H external owned strictCtor0 .consumed us vs) :
    ∀ u, u ∈ consumedVals us vs → DunVal ctors H external owned u strictCtor0 := h

/-- An array primitive marks its result deeply unique only when its unique-result claim is kept
and `Ctx.freshDun` holds of `arrSig`. -/
theorem Ctx.resultDun_arr {Γ : Ctx} {op : Src.ArrOp} {ok : Bool} {args : List Arg}
    (h : Γ.resultDun ((arrSig op).uniqueIf ok) args = true) :
    ok = true ∧ Γ.freshDun (arrSig op) args = true := by
  unfold Ctx.resultDun at h
  split at h
  · next hres =>
    refine ⟨?_, h⟩
    cases ok with
    | true => rfl
    | false => cases op <;> simp [PrimSig.uniqueIf, arrSig] at hres
  · cases h

/-- **A copied array is deeply unique** when its primitive's `freshDun` claim holds of the
arguments (`FreshDunSem`): `empty` and `pop` never copy a non-empty result of deeply unique
arguments; `replicate` fills the cell with an immediate (`incList` and the release change
nothing); `set` copies when its index is not a literal (`placeCopy_set_dun`); `push` copies onto
the empty array (`placeCopy_push_empty_dun`). -/
theorem placeCopy_dun {ctors : List Lam.CtorInfo} {H H₁ H₃ : Heap nc}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {external : Nat → Nat}
    {owned owned₁ owned' slotVals : List RVal} {op : Src.ArrOp} {vs : List RVal} {u : RVal}
    {us : List RVal} {strictCtor0 : Bool}
    (ht : op.eval (Own.pmodel H lc) (vs.map .val) = .ok (.arr ((u :: us).map .val)))
    (hin : inPlace H op vs = none)
    (hsem : FreshDunSem ctors H external (owned ++ slotVals) strictCtor0 (arrSig op).freshDun
      (arrSig op).args vs)
    (hbal : Balance H external (owned ++ slotVals))
    (hs₁ : SameRefs owned (consumedVals (arrSig op).args vs ++ owned₁))
    (hinc : incList H (u :: us) = some H₁)
    (hd₃ : Rc.dropAll (H₁.alloc .rc (arrBody (u :: us))).2 (consumedVals (arrSig op).args vs) =
      some H₃)
    (hb₃ : Balance H₃ external (owned' ++ slotVals))
    (hu : UniqVal ctors H₃ external (owned' ++ slotVals) (H₁.alloc .rc (arrBody (u :: us))).1
      strictCtor0) :
    DunVal ctors H₃ external (owned' ++ slotVals) (H₁.alloc .rc (arrBody (u :: us))).1
      strictCtor0 := by
  have hcopy : placeCopy H op vs (u :: us) =
      .ok ((H₁.alloc .rc (arrBody (u :: us))).1, H₃) := by
    simp [placeCopy, hinc, hd₃, Result.ofOption]
  refine DunVal.of_balance hb₃ ?_
  cases op with
  | size | get | append | extract | copySlice | ofList | toList | toLimbs | ofLimbs =>
    exact (hsem : False).elim
  | empty =>
    match vs, ht with
    | [_], ht =>
      simp only [List.map, Src.ArrOp.eval] at ht
      split at ht
      · simp only [Result.ok.injEq, Own.pmodel, Own.PVal.arr.injEq] at ht; cases ht
      · cases ht
    | [], ht | _ :: _ :: _, ht => simp [Src.ArrOp.eval] at ht
  | replicate =>
    obtain ⟨n, fill, rfl, himmF⟩ :=
      (hsem : ∃ n fill, vs = [n, fill] ∧ ImmUniq ctors fill strictCtor0)
    simp only [List.map, Src.ArrOp.eval] at ht
    split at ht
    · next k _ =>
      simp only [Result.ok.injEq, Own.pmodel, Own.PVal.arr.injEq] at ht
      have hrep : u :: us = List.replicate k fill :=
        map_val_inj (by rw [List.map_replicate]; exact ht.symm)
      have hH₁ : H₁ = H := Option.some.inj (hinc.symm.trans (incList_imm (fun v hv => by
        rw [hrep] at hv; rw [List.eq_of_mem_replicate hv]; exact himmF.1)))
      subst H₁
      have hH₃ := Option.some.inj (hd₃.symm.trans (dropAll_imm (fun v hv => by
        simp only [consumedVals, arrSig, List.mem_singleton] at hv
        subst hv; exact himmF.1)))
      subst H₃
      apply DeepUniqVal.of_imm_fields_alloc hu
      intro v hv; simp only [arrBody] at hv
      rw [hrep] at hv; rw [List.eq_of_mem_replicate hv]; exact himmF
    · cases ht
  | set =>
    have hconsD : ∀ v, v ∈ consumedVals (arrSig .set).args vs →
        DeepUniqVal ctors H external (owned ++ slotVals) v strictCtor0 :=
      fun v hv => (FreshDunSem.consumed hsem v hv).1
    match vs, ht, hs₁, hd₃, hconsD with
    | [a, _, val], ht, hs₁, hd₃, hconsD =>
      simp only [List.map, Src.ArrOp.eval] at ht
      split at ht
      · next xs n hxs _ =>
        obtain ⟨fs, hfs, rfl⟩ := pmodel_asArr_val hxs
        split at ht
        · next hlt =>
          simp only [Result.ok.injEq, Own.pmodel, Own.PVal.arr.injEq] at ht
          have hsetUs : u :: us = fs.set n val :=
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
            have hd2' : Rc.dropAll (H₁.alloc .rc (arrBody (b.fields.set n val))).2
                [.loc l, val] = some H₃ := by
              rw [← hsetUs]; simpa [consumedVals, arrSig] using hd₃
            have hvu'' : UniqVal ctors H₃ external (owned' ++ slotVals)
                (H₁.alloc .rc (arrBody (b.fields.set n val))).1 strictCtor0 := by
              rw [← hsetUs]; exact hu
            have hres := placeCopy_set_dun hcl hget hbal hs1' hdA0 hdVal hinc' hd2' hvu''
            rw [← hsetUs] at hres; exact hres
        · cases ht
      · cases ht
    | [], ht, _, _, _ | [_], ht, _, _, _ | [_, _], ht, _, _, _
    | _ :: _ :: _ :: _ :: _, ht, _, _, _ =>
      simp [Src.ArrOp.eval] at ht
  | pop =>
    have hconsD : ∀ v, v ∈ consumedVals (arrSig .pop).args vs →
        DeepUniqVal ctors H external (owned ++ slotVals) v strictCtor0 :=
      fun v hv => (FreshDunSem.consumed hsem v hv).1
    match vs, ht, hin, hconsD with
    | [a], ht, hin, hconsD =>
      simp only [List.map, Src.ArrOp.eval] at ht
      split at ht
      · next xs hxs =>
        obtain ⟨fs, hfs, rfl⟩ := pmodel_asArr_val hxs
        simp only [Result.ok.injEq, Own.pmodel, Own.PVal.arr.injEq] at ht
        have hdropL : u :: us = fs.dropLast :=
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
    | [], ht, _, _ | _ :: _ :: _, ht, _, _ => simp [Src.ArrOp.eval] at ht
  | push =>
    have hconsD : ∀ v, v ∈ consumedVals (arrSig .push).args vs →
        DeepUniqVal ctors H external (owned ++ slotVals) v strictCtor0 :=
      fun v hv => (FreshDunSem.consumed hsem v hv).1
    match vs, ht, hin, hcopy, hconsD with
    | [a, val], ht, hin, hcopy, hconsD =>
      simp only [List.map, Src.ArrOp.eval] at ht
      split at ht
      · next xs hxs =>
        obtain ⟨fs, hfs, rfl⟩ := pmodel_asArr_val hxs
        simp only [Result.ok.injEq, Own.pmodel, Own.PVal.arr.injEq] at ht
        have happ : u :: us = fs ++ [val] :=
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
            obtain ⟨huv, rfl⟩ := happ
            subst val
            have hcopy' : placeCopy H .push [.ctor0 (Fir.arrInfo 0), u] [u] =
                .ok ((H₁.alloc .rc (arrBody [u])).1, H₃) := by
              unfold placeCopy at hcopy ⊢
              have hdaEq : ∀ Hm : Heap nc, Rc.dropAll Hm [.ctor0 c, u] =
                  Rc.dropAll Hm [.ctor0 (Fir.arrInfo 0), u] := fun Hm => by
                rw [Rc.dropAll.eq_def (pending := [.ctor0 c, u]),
                  Rc.dropAll.eq_def (pending := [.ctor0 (Fir.arrInfo 0), u])]
                simp only [Rc.releaseOne]
              simpa only [consumedVals, arrSig, hdaEq] using hcopy
            exact placeCopy_push_empty_dun hdVal hcopy' hu
          · cases hfs
      · cases ht
    | [], ht, _, _, _ | [_], ht, _, _, _ | _ :: _ :: _ :: _, ht, _, _, _ =>
      simp [Src.ArrOp.eval] at ht

theorem uniqueIf_fresh {s : PrimSig} {ok : Bool} (h : s.result = .fresh true) :
    (s.uniqueIf ok).result = .fresh ok := by
  simp [PrimSig.uniqueIf, h]

section
variable {functions : Signatures} {H : Heap nc} {external : Nat → Nat} {live : List Var}
  {Γ : Ctx} {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal} {lex : Joins} {Δ : JCtx}
  {Jf : List Fir.JEntry} {Jo : List JEntry} {borrows : BorrowSigs} {uniqs : UniqSigs}
  {retUniq : Bool} {priv : Nat → Prop} {slots : Src.NatMap RVal} {slotVals : List RVal} {jUniqs : JUniq} {strictCtor0 : Bool} {duns : DunSigs} {retDun : Bool} {jDuns : JDun}

/-- Binding a fresh array: owned, statically unique when the signature claims it. -/
theorem bind_fresh_arr {F : Fir.Program} {Γ₁ : Ctx} {owned₁ : List RVal}
    (pre : OwnedPre functions H external live Γ₁ ρf ρo owned₁ lex Δ Jf Jo
      borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {x : Var} (hx : x ∉ live) {v : RVal} {w : Fir.Val} (hd : Proof.Den H v w)
    (hb : Balance H external ((v :: owned₁) ++ slotVals)) (ok : Bool)
    (hvU : ok = true → UniqVal F.ctors H external ((v :: owned₁) ++ slotVals) v strictCtor0)
    (hpv : ∀ l, pre.localPriv l → v ≠ .loc l) :
    OwnedState functions H external (live ++ [x]) (bindResult Γ₁ x (.fresh ok)) (ρf.insert x w)
      (ρo.insert x v) (v :: owned₁) lex Δ Jf Jo borrows uniqs retUniq F.ctors F.known priv
      slots slotVals jUniqs strictCtor0 duns retDun jDuns := by
  cases ok with
  | true => exact pre.bindUniqOwned hx hd hb (hvU rfl) hpv
  | false => exact pre.bindOwned hx hd hb hpv

/-- `bind_fresh_arr`, the result also marked deeply unique when `d` (which needs the unique-result
claim and the value a `DunVal`). -/
theorem bind_fresh_arr_dun {F : Fir.Program} {Γ₁ : Ctx} {owned₁ : List RVal}
    (pre : OwnedPre functions H external live Γ₁ ρf ρo owned₁ lex Δ Jf Jo
      borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {x : Var} (hx : x ∉ live) {v : RVal} {w : Fir.Val} (hd : Proof.Den H v w)
    (hb : Balance H external ((v :: owned₁) ++ slotVals)) (ok : Bool)
    (hvU : ok = true → UniqVal F.ctors H external ((v :: owned₁) ++ slotVals) v strictCtor0)
    (hpv : ∀ l, pre.localPriv l → v ≠ .loc l) {d : Bool}
    (hdun : d = true →
      ok = true ∧ DunVal F.ctors H external ((v :: owned₁) ++ slotVals) v strictCtor0) :
    OwnedState functions H external (live ++ [x]) ((bindResult Γ₁ x (.fresh ok)).markDun x d)
      (ρf.insert x w) (ρo.insert x v) (v :: owned₁) lex Δ Jf Jo borrows uniqs retUniq F.ctors
      F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns := by
  refine (bind_fresh_arr pre hx hd hb ok hvU hpv).markDun (fun hdt => ?_)
  obtain ⟨rfl, hv⟩ := hdun hdt
  exact ⟨by simp [bindResult, Ctx.isUniq_addUniqOwn], v, Src.NatMap.get?_insert_self .., hv⟩

/-- The values of the consumed arguments of a primitive whose consumed arguments are deeply unique
(`Ctx.consumedDun`, read before the takes) are `DunVal`s. -/
theorem OwnedState.consumedDun_vals {ctors : List Lam.CtorInfo} {K : Lam.Known}
    (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun jDuns) :
    ∀ {us : List ArgUse} {args : List Arg} {vs : List RVal}, Own.evalArgs ρo args = some vs →
      Γ.consumedDun us args = true → ∀ u, u ∈ consumedVals us vs →
      DunVal ctors H external (owned ++ slotVals) u strictCtor0
  | [], _, vs, _, _, u, hu => by cases vs <;> simp [consumedVals] at hu
  | x :: _, [], vs, hev, _, u, hu => by
    have : vs = [] := by simpa [Own.evalArgs] using hev.symm
    subst this; cases x <;> simp [consumedVals] at hu
  | x :: us, a :: as, vs, hev, h, u, hu => by
    cases ha : Own.evalArg ρo a with
    | none => simp [Own.evalArgs, ha] at hev
    | some va =>
      cases has : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha, has] at hev
      | some vs' =>
        have : va :: vs' = vs := by simpa [Own.evalArgs, ha, has] using hev
        subst this
        cases x with
        | consume =>
          simp only [Ctx.consumedDun, Bool.and_eq_true] at h
          simp only [consumedVals, List.mem_cons] at hu
          rcases hu with hu0 | hu'
          · subst u
            cases a with
            | var y =>
              obtain ⟨v, hv, hd⟩ := st.dunOk y h.1
              rw [show va = v from Option.some.inj (ha.symm.trans hv)]; exact hd
            | lit l =>
              simp only [Own.evalArg, Option.some.injEq] at ha; subst va
              exact DunVal.of_immUniq ⟨(fun _ h => by cases h), trivial⟩
            | erased =>
              simp only [Own.evalArg, Option.some.injEq] at ha; subst va
              exact DunVal.of_immUniq ⟨(fun _ h => by cases h), trivial⟩
          · exact st.consumedDun_vals has h.2 u hu'
        | read | imm =>
          simp only [Ctx.consumedDun] at h
          simp only [consumedVals] at hu
          exact st.consumedDun_vals has h u hu

/-- What `Ctx.freshDun` establishes of a primitive's argument values (`FreshDunSem`). -/
theorem OwnedState.freshDun_sem {ctors : List Lam.CtorInfo} {K : Lam.Known}
    (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {sig : PrimSig} {args : List Arg} {vs : List RVal} (hvs : Own.evalArgs ρo args = some vs)
    (h : Γ.freshDun sig args = true) :
    FreshDunSem ctors H external (owned ++ slotVals) strictCtor0 sig.freshDun sig.args vs := by
  unfold Ctx.freshDun at h
  cases hfd : sig.freshDun with
  | never => rw [hfd] at h; cases h
  | always => trivial
  | consumed => rw [hfd] at h; exact st.consumedDun_vals hvs h
  | immFill =>
    rw [hfd] at h
    match args, hvs, h with
    | [a, f], hvs, h =>
      cases ha : Own.evalArg ρo a with
      | none => simp [Own.evalArgs, ha] at hvs
      | some va =>
        cases hf : Own.evalArg ρo f with
        | none => simp [Own.evalArgs, ha, hf] at hvs
        | some vf =>
          have hvsEq : vs = [va, vf] := by simpa [Own.evalArgs, ha, hf] using hvs.symm
          refine ⟨va, vf, hvsEq, ?_⟩
          cases f with
          | lit _ =>
            simp only [Own.evalArg, Option.some.injEq] at hf; subst vf
            exact ⟨(fun _ h => by cases h), trivial⟩
          | erased =>
            simp only [Own.evalArg, Option.some.injEq] at hf; subst vf
            exact ⟨(fun _ h => by cases h), trivial⟩
          | var y =>
            simp only [Bool.and_eq_true] at h
            obtain ⟨v1, hv1, himm1⟩ := st.immOk y h.1
            have : v1 = vf := Option.some.inj (hv1.symm.trans hf)
            subst vf
            obtain ⟨v2, hv2, hd2⟩ := st.dunOk y h.2
            have : v2 = v1 := Option.some.inj (hv2.symm.trans hv1)
            subst v2
            refine ⟨himm1, ?_⟩
            cases v1 with
            | loc l => exact absurd rfl (himm1 l)
            | ctor0 _ => exact hd2.1.1
            | lit _ | erased => trivial
    | [], _, h | [_], _, h | _ :: _ :: _ :: _, _, h => simp at h

/-- **An array primitive under its signature, against the source's step**, outside the
big-`Nat` mode's `ofLimbs` (`arr_step` adds that case). The source is stuck; or both trap (an
index out of range); or both return, and the state after the binding holds. -/
theorem arr_step_base {F : Fir.Program}
    (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {x : Var} (hx : x ∉ live) {op : Src.ArrOp} (hbase : nc = false ∨ op ≠ .ofLimbs)
    {args : List Arg} {Γ' : Ctx}
    (hc : primStep Γ (primSig F.ctors (.arr op) args.length nc) x args = .ok Γ') :
    Fir.evalRhs F ρf (.prim (.arr op) args) = .stuck ∨
    (Fir.evalRhs F ρf (.prim (.arr op) args) = .trap ∧
      evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr op) args) = .trap) ∨
    ∃ w v H' owned', Fir.evalRhs F ρf (.prim (.arr op) args) = .ok w ∧
      evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr op) args) = .ok (v, H') ∧
      OwnedState functions H' external (live ++ [x]) Γ' (ρf.insert x w) (ρo.insert x v) owned'
        lex Δ Jf Jo borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns ∧
      ReachablePreserved H H' external ∧ PrivPreserved H H' priv := by
  obtain ⟨Γ₁, hneed, htake, _, hΓ'⟩ := primStep_ok hc
  have hav := Ctx.needArgs_avail hneed
  obtain ⟨vs, ws, hvs, hws, hds⟩ := needArgs_sem st.den hav
  -- a deeply unique result: the unique-result claim kept, and `freshDun`'s facts of the arguments
  have hfdOf : Γ.resultDun ((arrSig op).uniqueIf (ctor0Valid F.ctors (Fir.arrInfo 0))) args =
      true → ctor0Valid F.ctors (Fir.arrInfo 0) = true ∧
        FreshDunSem F.ctors H external (owned ++ slotVals) strictCtor0 (arrSig op).freshDun
          (arrSig op).args vs := fun h =>
    let ⟨hok, hf⟩ := Ctx.resultDun_arr h
    ⟨hok, st.freshDun_sem hvs hf⟩
  let lc := Fir.listCtors F.ctors F.known
  have hfir : Fir.evalRhs F ρf (.prim (.arr op) args) = op.eval (Fir.modelOf lc) ws := by
    simp only [Fir.evalRhs, hws]; exact Fir.primResult_arr F op ws
  have hown : evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr op) args) =
      evalArr H op vs lc := by
    rw [evalRhs_arr, hvs]; rfl
  rw [hfir, hown]
  -- the signature: `arrSig`'s uses and release; no argument is an immediate
  change takeConsumed Γ (arrSig op).args args = .ok Γ₁ at htake
  rw [show (primSig F.ctors (.arr op) args.length nc).args = (arrSig op).args from rfl,
    show (primSig F.ctors (.arr op) args.length nc).release = (arrSig op).release from rfl,
    show (primSig F.ctors (.arr op) args.length nc).shareRead = (arrSig op).shareRead from rfl,
    markImm_noImm Γ₁ args (arrSig_no_imm op)] at hΓ'
  have hcutRel : (if (arrSig op).release = true then Γ₁.release else Γ₁).cutDunIf
      (arrSig op).shareRead = if (arrSig op).release = true then (Γ₁.cutDunIf (arrSig op).shareRead).release
        else Γ₁.cutDunIf (arrSig op).shareRead := by
    split <;> rfl
  rw [hcutRel] at hΓ'
  -- the consumed arguments' tokens; `dun` cut to its immediates when the result may share a read
  -- argument's cells
  obtain ⟨owned₁, inv₁, hs₁, hwk₀⟩ := takeConsumed_vals st.takeInv hvs htake
  have hwk₁ : Ctx.Weaker (Γ₁.cutDunIf (arrSig op).shareRead) Γ :=
    (Ctx.cutDunIf_weaker Γ₁ _).trans hwk₀
  have hroots₁ : ∃ toks, Ctx.Tokens (Γ₁.cutDunIf (arrSig op).shareRead) toks ∧
      EnvRoots ρo toks owned₁ := by
    obtain ⟨t, ht, hr⟩ := inv₁.roots; exact ⟨t, ht.same rfl rfl, hr⟩
  have hle₁ : ∀ k, refsIn k owned₁ ≤ refsIn k owned := fun k => by
    have := hs₁ k; rw [refsIn_append] at this; omega
  have pre₁ := st.pre.weaker hwk₁ hroots₁ hle₁
  have hargAvoid : ∀ l, priv l → ∀ v, v ∈ vs → v ≠ .loc l := fun l hl =>
    evalArgs_avoid (fun y hy => st.privNoVar l hl y hy) hav hvs
  have hconsLoc : ∀ l, pre₁.localPriv l → refsIn l (consumedVals (arrSig op).args vs) = 0 :=
    taken_avoids_localPriv st hwk₁ hroots₁ hs₁ (fun l hl =>
      refsIn_zero_of_avoid (fun v hv => hargAvoid l hl v (mem_consumedVals hv)))
  have hconsAvoid : ∀ a, a ∈ consumedVals (arrSig op).args vs → ∀ l, pre₁.localPriv l →
      a ≠ .loc l := fun a ha l hl hEq => by
    subst hEq
    have h1 := hconsLoc l hl
    have h2 := refsIn_pos ha
    omega
  -- an element avoids everything private: a consumed value, an element of a consumed argument, or
  -- an element of a read argument once `dun` is cut
  have helemAvoid : ∀ u, ElemOrigin H lc op vs u → ∀ l, pre₁.localPriv l → u ≠ .loc l := by
    intro u hu
    have hu' := hu
    rcases hu with hcm | ⟨a, _, hsrc, fs, hfs, hm⟩ | ⟨_, _, _, a, _, hsrc, fs, hfs, hm⟩ | ⟨_, rfl⟩
    · exact hconsAvoid u hcm
    · rcases hsrc with hc | hsr
      · exact pre₁.localPriv_closed.asArr_avoid (hconsAvoid a hc) hfs hm
      · exact pre₁.cut_avoid_of_borrow hsr (asArr_borrowVal hfs hm)
          (elem_avoid_priv pre₁.privClosed hargAvoid hu')
    · rcases hsrc with hc | hsr
      · exact pre₁.localPriv_closed.asList_avoid (hconsAvoid a hc) hfs u hm
      · exact pre₁.cut_avoid_of_borrow hsr (asList_borrowVal hfs hm)
          (elem_avoid_priv pre₁.privClosed hargAvoid hu')
    · exact fun _ _ h => by cases h
  have hbal₀ : Balance H external
      (consumedVals (arrSig op).args vs ++ (owned₁ ++ slotVals)) := by
    refine SameRefs.balance ?_ st.counts
    intro k; have := hs₁ k; simp only [refsIn_append] at this ⊢; omega
  have hrel : consumedVals (arrSig op).args vs ≠ [] → (arrSig op).release = true :=
    fun h => arrSig_consume_release op (consume_mem_of_consumedVals h)
  -- nothing refers to the next fresh location
  have hfresh0 := st.counts H.size
  rw [dynCount_fresh] at hfresh0
  have hfreshExt : external H.size = 0 := by omega
  have hfreshEdge : edgeCount H H.size = 0 := by omega
  have hfreshOwned : refsIn H.size (owned ++ slotVals) = 0 := by omega
  have hfreshParts : refsIn H.size (consumedVals (arrSig op).args vs) = 0 ∧
      refsIn H.size owned₁ = 0 ∧ refsIn H.size slotVals = 0 := by
    rw [refsIn_append, hs₁ H.size, refsIn_append] at hfreshOwned; omega
  -- Fir and Own compute the same operation
  have hR := Src.ArrOp.eval_refines
    (Own.Proof.modelRel_pden (lc := lc) (fun n c h => let s := Fir.listCtors_spec h; ⟨s.2.2.1, s.2.2.2.1⟩) H)
    op (Own.Proof.forall2_val_of_dens (lc := lc) hds)
  generalize op.eval (Fir.modelOf lc) ws = s at hR ⊢
  generalize ht : op.eval (Own.pmodel H lc) (vs.map .val) = t at hR
  cases hR with
  | stuck => exact Or.inl rfl
  | trap => exact Or.inr (Or.inl ⟨rfl, evalArr_of_trap ht⟩)
  | timeout => exact absurd ht (Src.ArrOp.eval_ne_timeout _ op _)
  | resource f => exact absurd ht (Src.ArrOp.eval_ne_resource _ op _ f)
  | @ok wf pv hp =>
  refine Or.inr (Or.inr ?_)
  change Own.Proof.PDen lc H pv wf at hp
  cases pv with
  | val u =>
    obtain ⟨hnil, hu⟩ : ResultOrigin H lc op vs (.val u) := eval_origin ht
    have hd : Proof.Den H u wf := by cases hp with | val h => exact h
    have hev : evalArr H op vs lc = .ok (u, H) := by
      rw [evalArr_val_base hbase ht, hnil]; simp [Rc.dropAll, Result.ofOption]
    rcases hu with ⟨rfl, n, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, a, ha, fs, hfs, hmem⟩ | ⟨rfl, n, rfl⟩
    · -- `size`: an immediate
      have sound : (primSig F.ctors (.arr .size) args.length nc).PureSound F.ctors vs
          (.lit (.nat n)) :=
        ⟨fun _ _ hi _ => absurd (List.mem_of_getElem? hi) (arrSig_no_imm .size),
         fun _ _ hi _ => by
           have := List.mem_of_getElem? hi; simp [primSig, arrSig, PrimSig.uniqueIf] at this,
         ⟨(fun _ h => by cases h), trivial⟩⟩
      obtain ⟨owned', st', _⟩ := prim_step_pure st hx hc hvs hd sound
      exact ⟨wf, _, H, owned', rfl, hev, st', ReachablePreserved.refl H external,
        PrivPreserved.refl⟩
    · -- `toList` (unpinned): `□`
      have sound : (primSig F.ctors (.arr .toList) args.length nc).PureSound F.ctors vs .erased :=
        ⟨fun _ _ hi _ => absurd (List.mem_of_getElem? hi) (arrSig_no_imm .toList),
         fun _ _ hi _ => by
           have := List.mem_of_getElem? hi; simp [primSig, arrSig, PrimSig.uniqueIf] at this,
         ⟨(fun _ h => by cases h), trivial⟩⟩
      obtain ⟨owned', st', _⟩ := prim_step_pure st hx hc hvs hd sound
      exact ⟨wf, _, H, owned', rfl, hev, st', ReachablePreserved.refl H external,
        PrivPreserved.refl⟩
    · -- `get`: the element, borrowed from its array
      have hΓ₁ : Γ₁ = Γ := by
        rw [takeConsumed_noConsume Γ args (by simp [arrSig])] at htake
        exact (Except.ok.inj htake).symm
      rw [hΓ₁] at hΓ'
      have hΓget : Γ' = Γ.setBorrow x := by rw [hΓ']; rfl
      subst hΓget
      exact ⟨wf, u, H, owned, rfl, hev,
        st.pre.bindBorrow hx hd (asArr_borrowVal hfs hmem)
          (fun l hl => st.privClosed.asArr_avoid (fun k hk => hargAvoid k hk a ha) hfs hmem l hl)
          st.counts,
        ReachablePreserved.refl H external, PrivPreserved.refl⟩
    · -- `ofLimbs`: an immediate `Nat`
      have sound : (primSig F.ctors (.arr .ofLimbs) args.length nc).PureSound F.ctors vs
          (.lit (.nat n)) :=
        ⟨fun _ _ hi _ => absurd (List.mem_of_getElem? hi) (arrSig_no_imm .ofLimbs),
         fun _ _ hi _ => by
           have := List.mem_of_getElem? hi; simp [primSig, arrSig, PrimSig.uniqueIf] at this,
         ⟨(fun _ h => by cases h), trivial⟩⟩
      obtain ⟨owned', st', _⟩ := prim_step_pure st hx hc hvs hd sound
      exact ⟨wf, _, H, owned', rfl, hev, st', ReachablePreserved.refl H external,
        PrivPreserved.refl⟩
  | list ps =>
    obtain ⟨rfl, hlcSome, us, rfl, horig⟩ := eval_list_vals ht
    cases hp with
    | @list nilC consC _ ws' hEq hps =>
      have hdus : Sem.Forall2 (Proof.Den H) us ws' := dens_of_pdens_map hps
      have hΓ₁ : Γ₁ = Γ := by
        rw [takeConsumed_noConsume Γ args (by simp [arrSig])] at htake
        exact (Except.ok.inj htake).symm
      have hconsNil : consumedVals (arrSig .toList).args vs = [] :=
        consumedVals_nil_of vs (by simp [arrSig])
      have hΓres : Γ' = bindResult (Γ₁.cutDunIf true) x (.fresh false) := by
        rw [hΓ', primSig_arr _ _ (by decide)]; rfl
      have hbalNil : Balance H external (.ctor0 nilC :: (owned₁ ++ slotVals)) := by
        rw [hconsNil, List.nil_append] at hbal₀
        exact (SameRefs.imm_cons (fun _ h => by cases h) _).symm.balance hbal₀
      have hbrwUs : ∀ u, u ∈ us.reverse → BorrowVal H u := fun u hu => by
        rcases horig u (List.mem_reverse.mp hu) with hcm | ⟨_, _, _, _, hfs, hm⟩ | ⟨_, _, _, _, _, _, _, hfs, hm⟩ | ⟨_, rfl⟩
        · rw [hconsNil] at hcm; cases hcm
        · exact asArr_borrowVal hfs hm
        · exact asList_borrowVal hfs hm
        · trivial
      have husLoc : ∀ l, pre₁.localPriv l → refsIn l us.reverse = 0 := fun l hl =>
        refsIn_zero_of_avoid (fun u hu => helemAvoid u (horig _ (List.mem_reverse.mp hu)) l hl)
      obtain ⟨r, H', hal, hb', hrD, hden', hbrw', hrp', hac', hpriv', hrP⟩ :=
        allocListStep_ownedN (nilC := nilC) (consC := consC) (external := external)
          (P := pre₁.localPriv) (fun _ => (Fir.listCtors_spec hEq).2.2.2.1) (roots := owned₁ ++ slotVals) (wsTail := [])
          (forall2_reverse hdus) hbalNil (Proof.den_ctor0 H nilC) hbrwUs
          pre₁.localPriv_closed husLoc (fun _ _ h => by cases h)
      have hev : evalArr H .toList vs lc = .ok (r, H') := by
        rw [hEq, evalArr_list (hEq ▸ ht)]
        simp only [allocList, hal, hconsNil, Rc.dropAll, Option.map_some, Result.ofOption]
      have hpre' := pre₁.transport hden' hbrw' hrp'
        (fun _ key v fs _ _ hac => hac' F.known v key fs hac) hpriv'
      rw [List.reverse_reverse, List.append_nil] at hrD
      refine ⟨_, r, H', r :: owned₁, rfl, hev, ?_, hrp', hpriv'.mono (fun _ h => Or.inl h)⟩
      rw [hΓres]
      exact bind_fresh_arr hpre' hx hrD hb' false (fun h => by cases h)
        (fun l hl => hrP l (pre₁.localPrivK_of_privPreserved hpre' hpriv' hl))
  | arr ps =>
    obtain ⟨hres, _⟩ : ResultOrigin H lc op vs (.arr ps) := eval_origin ht
    obtain ⟨us, rfl, horig⟩ := eval_arr_vals ht
    obtain ⟨ws', rfl, hdus⟩ : ∃ ws' : List Fir.Val, wf = .ctor (Fir.arrInfo ws'.length) ws' ∧
        Sem.Forall2 (Proof.Den H) us ws' := by
      cases hp with
      | arr hps => exact ⟨_, rfl, dens_of_pdens_map hps⟩
    rw [evalArr_arr ht]
    -- the result: a fresh array, unique when the table leaves `.arr` field-less
    have hop : op ≠ .ofLimbs := by
      rintro rfl; obtain ⟨_, h⟩ := eval_ofLimbs_val ht; cases h
    rw [primSig_arr _ _ hop, uniqueIf_fresh hres] at hΓ'
    subst hΓ'
    -- the elements: consumed values, or fields of an argument array/list
    have helemHeld : ∀ u, u ∈ us →
        u ∈ consumedVals (arrSig op).args vs ++ (owned₁ ++ slotVals) ∨ BorrowVal H u :=
      fun u hu => by
        rcases horig u hu with hcm | ⟨_, _, _, _, hfs, hm⟩ | ⟨_, _, _, _, _, _, _, hfs, hm⟩ | ⟨_, rfl⟩
        · exact Or.inl (List.mem_append_left _ hcm)
        · exact Or.inr (asArr_borrowVal hfs hm)
        · exact Or.inr (asList_borrowVal hfs hm)
        · exact Or.inr trivial
    have helemLoc : ∀ l, pre₁.localPriv l → refsIn l us = 0 := fun l hl =>
      refsIn_zero_of_avoid (fun u hu => helemAvoid u (horig _ hu) l hl)
    have hfreshUs : refsIn H.size us = 0 := refsIn_zero_of_avoid (fun u hu hEq => by
      subst hEq
      rcases horig _ hu with hcm | ⟨_, _, _, _, hfs, hm⟩ | ⟨_, _, _, _, _, _, _, hfs, hm⟩ | ⟨_, hlit⟩
      · have := refsIn_pos hcm; omega
      · have h1 : 0 < edgeCount H H.size := asArr_borrowVal hfs hm; omega
      · have h1 : 0 < edgeCount H H.size := asList_borrowVal hfs hm; omega
      · cases hlit)
    have hlocLt : ∀ l, pre₁.localPriv l → l < H.size := fun l hl => (pre₁.localPriv_closed.1 _ hl)
    cases us with
    | nil =>
      -- the empty array: the immediate; the consumed values released
      have hws : ws' = [] := by cases hdus; rfl
      subst hws
      obtain ⟨H', hd', pre₂, hb', hrp, hpriv⟩ :=
        release_step pre₁ (rel := (arrSig op).release) hrel hbal₀ (fun _ => Nat.le_refl _)
          hconsLoc
      have hev : placeArr H op vs [] = .ok (.ctor0 (Fir.arrInfo 0), H') := by
        rw [placeArr_nil, hd']; rfl
      refine ⟨_, .ctor0 (Fir.arrInfo 0), H', .ctor0 (Fir.arrInfo 0) :: owned₁, rfl, hev, ?_,
        hrp.of_holdRoots, hpriv.mono (fun _ h => Or.inl h)⟩
      exact bind_fresh_arr_dun pre₂ hx (Proof.den_ctor0 H' _)
        ((SameRefs.imm_cons (fun _ h => by cases h) _).symm.balance hb') _
        (fun hok _ => ctor0Valid_ok hok) (fun _ _ h => by cases h)
        (fun hdn => ⟨(hfdOf hdn).1, DunVal.of_immUniq
          ⟨(fun _ h => by cases h), fun _ => ctor0Valid_ok (hfdOf hdn).1⟩⟩)
    | cons u us =>
      have hlen : (u :: us).length = ws'.length := hdus.length
      cases hin : inPlace H op vs with
      | none =>
        -- by copy: every element incremented, the cell allocated, the consumed values released
        obtain ⟨H₁, hinc, hb₁, hrp₁, hedge₁, hpriv₁, hval₁, hsz₁, hbrw₁, hac₁⟩ :=
          incList_held (P := pre₁.localPriv) (u :: us) hbal₀ helemHeld
            pre₁.localPriv_closed helemLoc
        have hb₂ : Balance (H₁.alloc .rc (arrBody (u :: us))).2 external
            ((H₁.alloc .rc (arrBody (u :: us))).1 ::
              (consumedVals (arrSig op).args vs ++ (owned₁ ++ slotVals))) :=
          balance_hold.mpr (balance_alloc (b := arrBody (u :: us)) (balance_hold.mp hb₁))
        have hrpH₂ : ReachablePreserved H (H₁.alloc .rc (arrBody (u :: us))).2 external :=
          (hrp₁ external).trans (ReachablePreserved.alloc H₁ external _)
        have hprivH₂ : PrivPreserved H (H₁.alloc .rc (arrBody (u :: us))).2 pre₁.localPriv :=
          hpriv₁.trans (PrivPreserved.alloc (pre₁.localPriv_closed.of_privPreserved hpriv₁)
            (fun l hl => helemLoc l hl))
        have pre₂ := pre₁.transport
          (fun v w hd => by
            have h₁ : Proof.Den H₁ v w := by
              unfold Proof.Den at hd ⊢; rw [← hval₁ v]; exact hd
            exact h₁.ext (Proof.Ext.alloc .rc H₁ _))
          (fun v hv => (hbrw₁ v hv).alloc _) hrpH₂
          (fun _ key v fs _ _ hac => asCtor_alloc (hac₁ F.known v key fs hac)) hprivH₂
        have hb₂' : Balance (H₁.alloc .rc (arrBody (u :: us))).2 external
            (consumedVals (arrSig op).args vs ++
              ((H₁.alloc .rc (arrBody (u :: us))).1 :: (owned₁ ++ slotVals))) := by
          refine SameRefs.balance ?_ hb₂
          intro k; simp only [refsIn_append, refsIn]; omega
        obtain ⟨H₃, hd₃, pre₃, hb₃, hrp₃, hpriv₃⟩ :=
          release_step pre₂ (rel := (arrSig op).release) hrel hb₂'
            (fun k => by simp only [refsIn]; omega)
            (fun l hl => hconsLoc l (pre₁.localPrivK_of_privPreserved pre₂ hprivH₂ hl))
        have hm : (H₁.alloc .rc (arrBody (u :: us))).1 = .loc H.size := by
          rw [Proof.alloc_fst, hsz₁]
        have hev : placeArr H op vs (u :: us) =
            .ok ((H₁.alloc .rc (arrBody (u :: us))).1, H₃) := by
          rw [placeArr_copy hin]
          simp [placeCopy, hinc, hd₃, Result.ofOption]
        -- the new cell keeps its one reference and no edge
        have hcell₂ : (H₁.alloc .rc (arrBody (u :: us))).2.cell? H.size =
            some (.live 1 .dyn (arrBody (u :: us))) := by
          rw [← hsz₁]; simpa [AllocPol.mode] using Proof.alloc_cell .rc H₁ (arrBody (u :: us))
        have hedge₂ : edgeCount (H₁.alloc .rc (arrBody (u :: us))).2 H.size = 0 := by
          rw [edgeCount_alloc, hedge₁, hfreshEdge]; simpa [arrBody] using hfreshUs
        obtain ⟨hcell₃, hedge₃⟩ := PrivPreserved.dropAll_noEdge (Proof.cell?_some hcell₂) hedge₂
          hfreshParts.1 hd₃
        have hden₂ : Proof.Den (H₁.alloc .rc (arrBody (u :: us))).2
            (H₁.alloc .rc (arrBody (u :: us))).1 (.ctor (Fir.arrInfo ws'.length) ws') := by
          rw [← hlen]
          exact Proof.den_allocN .rc H₁ (Fir.arrInfo (u :: us).length)
            (Sem.Forall2.mono (fun v w hd => by
              unfold Proof.Den at hd ⊢; rw [← hval₁ v]; exact hd) hdus) (natCellAt_arr _ _)
        have hden₃ : Proof.Den H₃ (H₁.alloc .rc (arrBody (u :: us))).1
            (.ctor (Fir.arrInfo ws'.length) ws') := by
          refine hrp₃.den ?_ hden₂
          rw [hm]
          exact .root (by simp only [holdRoots, refsIn, ↓reduceIte]; omega)
        refine ⟨_, _, H₃, (H₁.alloc .rc (arrBody (u :: us))).1 :: owned₁, rfl, hev, ?_,
          hrpH₂.trans hrp₃.of_holdRoots, (hprivH₂.trans (hpriv₃.mono
            (fun _ h => pre₁.localPrivK_to_privPreserved pre₂ hprivH₂ h))).mono (fun _ h => Or.inl h)⟩
        have hvU : UniqVal F.ctors H₃ external
            (((H₁.alloc .rc (arrBody (u :: us))).1 :: owned₁) ++ slotVals)
            (H₁.alloc .rc (arrBody (u :: us))).1 strictCtor0 := by
          rw [hm]
          refine ⟨arrBody (u :: us), hcell₃.trans hcell₂, hfreshExt, hedge₃, ?_⟩
          simp only [List.cons_append, refsIn_append, refsIn, ↓reduceIte]; omega
        refine bind_fresh_arr_dun pre₃ hx hden₃ hb₃ _ (fun _ => hvU) (fun l hl hEq => ?_)
          (fun hdn => ⟨(hfdOf hdn).1,
            placeCopy_dun ht hin (hfdOf hdn).2 st.counts hs₁ hinc hd₃ hb₃ hvU⟩)
        · rw [hm] at hEq; cases hEq
          exact absurd (hlocLt _ (pre₁.localPriv_releaseIf pre₃ (hprivH₂.trans (hpriv₃.mono
            (fun _ h => pre₁.localPrivK_to_privPreserved pre₂ hprivH₂ h))) hl)) (Nat.lt_irrefl _)
      | some pr =>
        -- in place: the unique cell reused for the new elements, the dropped element released
        obtain ⟨l, removed⟩ := pr
        obtain ⟨b, others, hcl, hcons, hmass, hrem⟩ := inPlace_spec hin ht
        have hb_loc : Balance H external (.loc l :: (others ++ (owned₁ ++ slotVals))) := by
          have h := hbal₀; rw [hcons] at h; exact h
        have hmass' : ∀ k, refsIn k (b.fields ++ (others ++ (owned₁ ++ slotVals))) =
            refsIn k ((arrBody (u :: us)).fields ++ (removed ++ (owned₁ ++ slotVals))) := by
          intro k; have := hmass k; simp only [arrBody, refsIn_append] at this ⊢; omega
        obtain ⟨H₁, hrc, hbal₁⟩ := reuseCell_balance hcl hb_loc hmass'
        have hheld : Balance H₁ (holdRoots external (.loc H.size :: (owned₁ ++ slotVals)))
            removed := by
          apply balance_hold.mp
          refine SameRefs.balance ?_ hbal₁
          intro k; simp only [refsIn_append, refsIn]; omega
        obtain ⟨H₂, hd₂, hb₂⟩ := dropAll_balance H₁ removed hheld
        have hev : placeArr H op vs (u :: us) = .ok (.loc H.size, H₂) := by
          rw [placeArr_inPlace hin]
          simp [placeInPlace, hrc, hd₂, Result.ofOption]
        -- every value held elsewhere keeps its cells
        have hrp₁ := ReachablePreserved.reuseCell_hold hcl hb_loc hrc
        have hrp₂ := ReachablePreserved.dropAll H₁ removed hheld hd₂
        have hrpHold : ReachablePreserved H H₂ (holdRoots external (owned₁ ++ slotVals)) :=
          (hrp₁.mono_ext (fun k => by simp only [holdRoots, refsIn_append]; omega)).trans
            (hrp₂.mono_ext (fun k => by simp only [holdRoots, refsIn]; omega))
        have hlNe : ∀ k, pre₁.localPriv k → l ≠ k := fun k hk hEq => by
          subst hEq
          have h1 := hconsLoc l hk
          rw [hcons] at h1; simp [refsIn] at h1
        have hpriv₁ : PrivPreserved H H₁ pre₁.localPriv :=
          PrivPreserved.reuseCell hcl hrc pre₁.localPriv_closed hlNe
            (fun k hk => helemLoc k hk)
        have hremLoc : ∀ k, pre₁.localPriv k → refsIn k removed = 0 := fun k hk =>
          refsIn_zero_of_avoid (fun v hv hEq => by
            subst hEq
            exact pre₁.localPriv_closed.field_avoid (fun hk' => hlNe l hk' rfl) hcl (hrem _ hv) k hk rfl)
        have hpriv₂ : PrivPreserved H₁ H₂ pre₁.localPriv :=
          PrivPreserved.dropAll H₁ removed (pre₁.localPriv_closed.of_privPreserved hpriv₁) hremLoc hd₂
        have hrelT : (arrSig op).release = true := hrel (by rw [hcons]; simp)
        have pre₂ : OwnedPre functions H₂ external live
            (if (arrSig op).release = true then (Γ₁.cutDunIf (arrSig op).shareRead).release
              else Γ₁.cutDunIf (arrSig op).shareRead) ρf ρo owned₁ lex Δ Jf Jo
            borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns := by
          rw [hrelT]
          exact pre₁.release.call (release_borrowed pre₁.epochs) hrpHold (hpriv₁.trans hpriv₂)
        -- the result: the reused cell, with the new elements
        have hden₁ : Proof.Den H₁ (.loc H.size) (.ctor (Fir.arrInfo (u :: us).length) ws') :=
          ReachablePreserved.reuseCell_denN hcl hb_loc hrc hdus (fun v hv => by
            simp only [arrBody] at hv
            cases v with
            | loc k =>
              have hp := refsIn_pos hv
              have hmk := hmass k
              exact .root (by simp only [holdRoots, refsIn_append]; omega)
            | lit _ | ctor0 _ | erased => exact .imm (fun _ h => by cases h)) (natCellAt_arr _ _)
        have hden₂ : Proof.Den H₂ (.loc H.size) (.ctor (Fir.arrInfo ws'.length) ws') := by
          rw [← hlen]
          exact hrp₂.den (.root (by simp only [holdRoots, refsIn, ↓reduceIte]; omega)) hden₁
        obtain ⟨_, hH₁⟩ := reuseCell_of_some hcl hrc
        have hedgeFresh₁ : edgeCount H₁ H.size = 0 := by
          rw [hH₁, reusedHeap, edgeCount_alloc]
          have hfree := edgeCount_free hcl H.size
          simp only [arrBody]; omega
        have hremFresh : refsIn H.size removed = 0 := refsIn_zero_of_avoid (fun v hv hEq => by
          subst hEq
          have h1 := refsIn_fields_le hcl H.size
          have h2 := refsIn_pos (hrem _ hv)
          omega)
        obtain ⟨hcell₂, hedge₂⟩ := PrivPreserved.dropAll_noEdge
          (by rw [hH₁]; exact Proof.cell?_some (reusedHeap_new H l (arrBody (u :: us)))) hedgeFresh₁
          hremFresh hd₂
        refine ⟨_, .loc H.size, H₂, .loc H.size :: owned₁, rfl, hev, ?_, hrpHold.of_holdRoots,
          (hpriv₁.trans hpriv₂).mono (fun _ h => Or.inl h)⟩
        have hvU : UniqVal F.ctors H₂ external ((.loc H.size :: owned₁) ++ slotVals)
            (.loc H.size) strictCtor0 := by
          refine ⟨arrBody (u :: us), ?_, hfreshExt, hedge₂, ?_⟩
          · rw [hcell₂, hH₁]; exact reusedHeap_new H l _
          · simp only [List.cons_append, refsIn_append, refsIn, ↓reduceIte]; omega
        refine bind_fresh_arr_dun pre₂ hx hden₂ (balance_unhold hb₂) _ (fun _ => hvU)
          (fun k hk hEq => ?_) (fun hdn => ⟨(hfdOf hdn).1, ?_⟩)
        · cases hEq
          exact absurd (hlocLt _ (pre₁.localPriv_releaseIf pre₂ (hpriv₁.trans hpriv₂) hk)) (Nat.lt_irrefl _)
        · -- in place: `set`, `push` or `pop`, whose claim is that the consumed values are deeply
          -- unique
          have hconsD : ∀ v, v ∈ consumedVals (arrSig op).args vs →
              DeepUniqVal F.ctors H external (owned ++ slotVals) v strictCtor0 := by
            have hsem := (hfdOf hdn).2
            cases op <;> first
              | exact fun v hv => (FreshDunSem.consumed hsem v hv).1
              | simp [inPlace] at hin
          exact DunVal.of_balance (balance_unhold hb₂) (inPlace_dun_result hin ht hrc hd₂ hbal₀
            hs₁ hfreshExt hfreshEdge hfreshOwned hconsD hvU)

/-- **One binding that calls nothing, against the source's step**: `rhs_step_scalar` for every
right-hand side but an array primitive, `arr_step` for one. -/
theorem rhs_step {H : Heap} {F : Fir.Program} (pins : BoolPinsOk F)
    (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {x : Var} {r : Fir.Rhs} (hx : x ∉ live) (hn : ∀ f args, r ≠ .call f args)
    {Γ' : Ctx} (hc : bindStep Γ x r borrows uniqs F.ctors = .ok Γ')
    {w : Fir.Val} (hw : Fir.evalRhs F ρf r = .ok w) :
    ∃ v H' owned', evalRhs { ctors := F.ctors, known := F.known } ρo H r = .ok (v, H') ∧
      OwnedState functions H' external (live ++ [x]) Γ' (ρf.insert x w) (ρo.insert x v) owned'
        lex Δ Jf Jo borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns ∧
      ReachablePreserved H H' external ∧ PrivPreserved H H' priv := by
  cases ha : r.isArrPrim with
  | false => exact rhs_step_scalar pins st hx hn ha hc hw
  | true =>
    obtain ⟨op, args, rfl⟩ := Fir.Rhs.isArrPrim_eq_true ha
    rcases arr_step_base st hx (.inl rfl) (bindStep_prim hc) with hs | ⟨ht, _⟩ |
        ⟨w', v, H', owned', hw', hev, st', hrp, hpv⟩
    · rw [hs] at hw; cases hw
    · rw [ht] at hw; cases hw
    · rw [hw'] at hw; cases hw
      exact ⟨v, H', owned', hev, st', hrp, hpv⟩

/-! ## A scalar primitive in the big-`Nat` mode (`evalPrim`) against the source

Ported from the earlier swarm's `b22f81c92b` (`natArgsIn_den`, `scalarImmResult_of_nat`,
`evalPrim_sound`, `lamSig_pureSound`'s big-mode form, `scalar_prim_step`), at `Heap true` and the
checker's `natCells := true`; the default mode keeps `rhs_step_scalar`'s primitive case. -/

/-- Every operand as a natural, as its denotation reads (`Fir.natArgs`), in either mode. -/
theorem natArgsIn_den {H : Heap nc} : ∀ {vs : List RVal} {ws : List Fir.Val},
    Sem.Forall2 (Proof.Den H) vs ws → natArgsIn H vs = Fir.natArgs ws
  | _, _, .nil => by simp [natArgsIn, Fir.natArgs]
  | v :: vs, w :: ws, .cons hd hvs => by
    have hn := Proof.natIn_den hd
    have ih := natArgsIn_den hvs
    cases w with
    | lit l =>
      rcases l with n | s
      · cases h : Fir.natArgs ws <;> simp [natArgsIn, hn, ih, h, Fir.natArgs, Fir.Val.asNat]
      · simp [natArgsIn, hn, Fir.natArgs, Fir.Val.asNat]
    | ctor c fs => simp [natArgsIn, hn, Fir.natArgs, Fir.Val.asNat]
    | erased => simp [natArgsIn, hn, Fir.natArgs, Fir.Val.asNat]

/-- A primitive with a `Nat` result that is not a word operation is `Nat`-valued (`lamSig` gives
it an owned result in the big-`Nat` mode). -/
theorem scalarImmResult_of_nat {op : Lam.Prim} {ns : List Nat} {n : Nat}
    (hs : op.sem ns = some (.nat n)) (hw : op.isWord = false) : scalarImmResult op = false := by
  cases op <;> simp only [scalarImmResult]
  all_goals first
    | (simp [Lam.Prim.isWord] at hw; done)
    | (rcases ns with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩ <;>
        simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] at hs)

/-- **What a scalar primitive does in the big-`Nat` mode**, against the source's result: the same
value, either an immediate in the same heap (a `Bool`, a word, a natural below `natCellMin`), or,
for a `Nat`-valued primitive whose result is at or above it, a fresh natural's leaf cell. -/
theorem evalPrim_sound {F : Fir.Program} {H : Heap nc} {op : Lam.Prim} {vs : List RVal}
    {ws : List Fir.Val} {w : Fir.Val}
    (hpins : BoolPinsOk F) (hargs : Sem.Forall2 (Proof.Den H) vs ws) (hp : op.isArr = false)
    (hresult : Fir.primResult F op ws = .ok w) :
    (∃ v, evalPrim { ctors := F.ctors, known := F.known } H op vs = .ok (v, H) ∧
        Proof.Den H v w ∧ ImmUniq F.ctors v) ∨
    (∃ n, w = .lit (.nat n) ∧ natCellMin ≤ n ∧ scalarImmResult op = false ∧
        evalPrim { ctors := F.ctors, known := F.known } H op vs = .ok (H.alloc .rc (natBody n))) := by
  unfold Fir.primResult at hresult
  rw [Fir.arrResult_of_not_arr hp] at hresult
  unfold evalPrim
  rw [natArgsIn_den hargs]
  cases hn : Fir.natArgs ws with
  | none => simp [hn] at hresult
  | some ns =>
    simp only [hn] at hresult ⊢
    cases hs : op.sem ns with
    | none => simp [hs] at hresult
    | some pr =>
      cases pr with
      | nat n =>
        simp only [hs, Result.ok.injEq] at hresult
        subst w
        cases hw : scalarImmResult op with
        | true =>
          exact .inl ⟨.lit (.nat n), by simp, Proof.den_lit H _, ⟨(fun _ h => by cases h), trivial⟩⟩
        | false =>
          by_cases hlt : n < natCellMin
          · refine .inl ⟨.lit (.nat n), ?_, Proof.den_lit H _, ⟨(fun _ h => by cases h), trivial⟩⟩
            simp [placeNat, hlt]
          · refine .inr ⟨n, rfl, by omega, rfl, ?_⟩
            simp [placeNat, hlt]
      | bool b =>
        simp only [hs] at hresult ⊢
        cases hpin : (if b then F.known.boolTrue else F.known.boolFalse) with
        | none => simp [Fir.boolVal, hpin, Result.ofOption] at hresult
        | some key =>
          simp only [Fir.boolVal, hpin, Fir.Program.ctorInfo?] at hresult
          cases hi : Fir.CtorInfo.ofKey F.ctors key with
          | none => simp [hi, Result.ofOption] at hresult
          | some info =>
            have ha := hpins b key info hpin hi
            have hfieldless : info.fieldless = true := by simp [Fir.CtorInfo.fieldless, ha]
            simp only [hi, Option.map_some, Result.ofOption, Result.ok.injEq] at hresult
            subst w
            refine .inl ⟨.ctor0 info, by simp [ctor0Of, hi, hfieldless, Result.ofOption, Result.map],
              Proof.den_ctor0 H _, ⟨(fun _ h => by cases h), fun _ info' hi' => ?_⟩⟩
            have hk : info.key = key := by
              unfold Fir.CtorInfo.ofKey at hi
              cases hf : F.ctors.find? (·.key == key) with
              | none => simp [hf] at hi
              | some r =>
                simp only [hf, Option.map_some, Option.some.injEq] at hi
                subst hi; rfl
            rw [hk] at hi'
            rw [hi] at hi'
            cases hi'; exact ha

/-- **A scalar primitive meets its big-mode signature where its result is an immediate**
(`evalPrim_sound`'s first case): `lamSig … true` marks no argument an immediate and consumes none,
so only the result is owed. -/
theorem lamSig_pureSound_big {ctors : List Lam.CtorInfo} {op : Lam.Prim} {arity : Nat}
    {vs : List RVal} {v : RVal} (himm : ImmUniq ctors v) :
    (lamSig op arity true).PureSound ctors vs v where
  immArgs i _ hi _ := by
    have hm : ArgUse.imm ∈ (lamSig op arity true).args := List.mem_of_getElem? hi
    simp [lamSig, PrimSig.natCell] at hm
  consumed i _ hi _ := by
    have hm : ArgUse.consume ∈ (lamSig op arity true).args := List.mem_of_getElem? hi
    simp [lamSig, PrimSig.natCell] at hm
  result := himm

/-- **A fresh natural's leaf cell bound as an owned, statically unique value**: the big-`Nat`
mode's `Nat`-valued result at or above `natCellMin`, nothing taken and nothing released. -/
theorem bind_natCell {H : Heap true} {F : Fir.Program}
    (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {x : Var} (hx : x ∉ live) {n : Nat} (hge : natCellMin ≤ n) :
    OwnedState functions (H.alloc .rc (natBody n)).2 external (live ++ [x]) (Γ.addUniqOwn x)
        (ρf.insert x (.lit (.nat n))) (ρo.insert x (H.alloc .rc (natBody n)).1)
        ((H.alloc .rc (natBody n)).1 :: owned)
        lex Δ Jf Jo borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns ∧
      ReachablePreserved H (H.alloc .rc (natBody n)).2 external ∧
      PrivPreserved H (H.alloc .rc (natBody n)).2 priv := by
  have hx' := Proof.Ext.alloc .rc H (natBody n)
  have hreach := ReachablePreserved.alloc H external (natBody n)
  have hden : Proof.Den (H.alloc .rc (natBody n)).2 (H.alloc .rc (natBody n)).1 (.lit (.nat n)) := by
    rw [Proof.alloc_fst]
    exact Proof.den_natCellN (Proof.alloc_cell .rc H (natBody n)) (natCell?_natBody hge)
  have hfields0 : ∀ l, refsIn l (natBody n).fields = 0 := by intro l; simp [natBody, refsIn]
  have hprivLoc : PrivPreserved H (H.alloc .rc (natBody n)).2 st.pre.localPriv :=
    PrivPreserved.alloc st.pre.localPriv_closed (fun l _ => hfields0 l)
  have pre₂ := st.pre.transport (fun _ _ h => Proof.Den.ext hx' h) (fun v hv => hv.alloc _)
    hreach (fun _ _ _ _ _ _ hac => asCtor_alloc hac) hprivLoc
  have h0 : Balance H (holdRoots external (owned ++ slotVals)) (natBody n).fields := by
    apply balance_hold.mp
    refine SameRefs.balance ?_ st.counts
    intro k; simp only [refsIn_append, hfields0 k, Nat.zero_add]
  have hbal' : Balance (H.alloc .rc (natBody n)).2 external
      (((H.alloc .rc (natBody n)).1 :: owned) ++ slotVals) := by
    refine SameRefs.balance ?_ (balance_resume (balance_alloc h0))
    intro k; simp only [List.cons_append, refsIn_append, refsIn]; omega
  have hfresh0 := st.counts H.size
  rw [dynCount_fresh] at hfresh0
  have hfreshExt : external H.size = 0 := by omega
  have hfreshOwned : refsIn H.size (owned ++ slotVals) = 0 := by omega
  have hfreshEdge : edgeCount H H.size = 0 := by omega
  have hvU : UniqVal F.ctors (H.alloc .rc (natBody n)).2 external
      (((H.alloc .rc (natBody n)).1 :: owned) ++ slotVals) (H.alloc .rc (natBody n)).1
      strictCtor0 := by
    show ∃ b', (H.alloc .rc (natBody n)).2.cell? H.size = some (.live 1 .dyn b') ∧
      external H.size = 0 ∧ edgeCount (H.alloc .rc (natBody n)).2 H.size = 0 ∧
      refsIn H.size ((.loc H.size :: owned) ++ slotVals) = 1
    refine ⟨natBody n, ?_, hfreshExt, ?_, ?_⟩
    · simpa [AllocPol.mode] using Proof.alloc_cell .rc H (natBody n)
    · simp only [edgeCount_alloc, hfields0]; omega
    · simp only [List.cons_append, refsIn, ↓reduceIte]; omega
  have hpvNew : ∀ l, pre₂.localPriv l → (H.alloc .rc (natBody n)).1 ≠ .loc l := by
    intro l hl hEq
    have hlt : l < H.size :=
      (st.pre.localPriv_closed.1 _ (st.pre.localPrivK_of_privPreserved pre₂ hprivLoc hl))
    simp only [Heap.alloc, Heap.size] at hEq hlt
    cases hEq; omega
  exact ⟨pre₂.bindUniqOwned hx hden hbal' hvU hpvNew, hreach,
    hprivLoc.mono (fun _ h => Or.inl h)⟩

/-- `bind_natCell` with the result owned with one token and no unique claim. -/
theorem bind_natCell_owned {H : Heap true} {F : Fir.Program}
    (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {x : Var} (hx : x ∉ live) {n : Nat} (hge : natCellMin ≤ n) :
    OwnedState functions (H.alloc .rc (natBody n)).2 external (live ++ [x]) (Γ.addOwn x 1)
        (ρf.insert x (.lit (.nat n))) (ρo.insert x (H.alloc .rc (natBody n)).1)
        ((H.alloc .rc (natBody n)).1 :: owned)
        lex Δ Jf Jo borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns ∧
      ReachablePreserved H (H.alloc .rc (natBody n)).2 external ∧
      PrivPreserved H (H.alloc .rc (natBody n)).2 priv := by
  have hx' := Proof.Ext.alloc .rc H (natBody n)
  have hreach := ReachablePreserved.alloc H external (natBody n)
  have hden : Proof.Den (H.alloc .rc (natBody n)).2 (H.alloc .rc (natBody n)).1 (.lit (.nat n)) := by
    rw [Proof.alloc_fst]
    exact Proof.den_natCellN (Proof.alloc_cell .rc H (natBody n)) (natCell?_natBody hge)
  have hfields0 : ∀ l, refsIn l (natBody n).fields = 0 := by intro l; simp [natBody, refsIn]
  have hprivLoc : PrivPreserved H (H.alloc .rc (natBody n)).2 st.pre.localPriv :=
    PrivPreserved.alloc st.pre.localPriv_closed (fun l _ => hfields0 l)
  have pre₂ := st.pre.transport (fun _ _ h => Proof.Den.ext hx' h) (fun v hv => hv.alloc _)
    hreach (fun _ _ _ _ _ _ hac => asCtor_alloc hac) hprivLoc
  have h0 : Balance H (holdRoots external (owned ++ slotVals)) (natBody n).fields := by
    apply balance_hold.mp
    refine SameRefs.balance ?_ st.counts
    intro k; simp only [refsIn_append, hfields0 k, Nat.zero_add]
  have hbal' : Balance (H.alloc .rc (natBody n)).2 external
      (((H.alloc .rc (natBody n)).1 :: owned) ++ slotVals) := by
    refine SameRefs.balance ?_ (balance_resume (balance_alloc h0))
    intro k; simp only [List.cons_append, refsIn_append, refsIn]; omega
  have hpvNew : ∀ l, pre₂.localPriv l → (H.alloc .rc (natBody n)).1 ≠ .loc l := by
    intro l hl hEq
    have hlt : l < H.size :=
      (st.pre.localPriv_closed.1 _ (st.pre.localPrivK_of_privPreserved pre₂ hprivLoc hl))
    simp only [Heap.alloc, Heap.size] at hEq hlt
    cases hEq; omega
  exact ⟨pre₂.bindOwned hx hden hbal' hpvNew, hreach, hprivLoc.mono (fun _ h => Or.inl h)⟩

/-- **A scalar primitive in the big-`Nat` mode, against the source's step, with its roots and
heap**: under `lamSig … true` the result is an immediate in the same heap (`prim_step_pure`), or a
fresh natural's leaf cell (`evalPrim_sound`) appended to the heap, bound as an owned, statically
unique value. The operands are only read: the owned roots after the step hold the references of
those before and of the result. -/
theorem scalar_prim_step_refs {H : Heap true} {F : Fir.Program} (pins : BoolPinsOk F)
    (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun
      jDuns)
    {x : Var} (hx : x ∉ live) {op : Lam.Prim} {args : List Arg} (hpa : op.isArr = false)
    {Γ' : Ctx} (hc : primStep Γ (lamSig op args.length true) x args = .ok Γ')
    {w : Fir.Val} (hw : Fir.evalRhs F ρf (.prim op args) = .ok w) :
    ∃ v H' owned',
      evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim op args) = .ok (v, H') ∧
      OwnedState functions H' external (live ++ [x]) Γ' (ρf.insert x w) (ρo.insert x v) owned'
        lex Δ Jf Jo borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0
        duns retDun jDuns ∧
      ReachablePreserved H H' external ∧ PrivPreserved H H' priv ∧
      SameRefs owned' (v :: owned) ∧
      (H' = H ∨ ∃ n, H' = (H.alloc .rc (natBody n)).2 ∧ v = .loc H.size) := by
  obtain ⟨Γ₁, hneed, htake, _, hΓ'⟩ := primStep_ok hc
  obtain ⟨vs, ws, hvs, hws, hds⟩ := needArgs_sem st.den (Ctx.needArgs_avail hneed)
  simp only [Fir.evalRhs, hws] at hw
  have hev : ∀ p, evalPrim { ctors := F.ctors, known := F.known } H op vs = .ok p →
      evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim op args) = .ok p := by
    intro p hp
    rw [evalRhs_prim_true _ _ _ hpa, hvs]
    exact hp
  rcases evalPrim_sound pins hds hpa hw with ⟨v, hres, hden, himm⟩ | ⟨n, rfl, hge, hsi, hres⟩
  · obtain ⟨owned', st', hsame⟩ := prim_step_pure st hx hc hvs hden (lamSig_pureSound_big himm)
    refine ⟨v, H, owned', hev _ hres, st', ReachablePreserved.refl H external,
      PrivPreserved.refl, fun l => ?_, .inl rfl⟩
    have h0 : refsIn l [v] = 0 := by
      cases v with
      | loc k => exact absurd rfl (himm.1 k)
      | _ => simp [refsIn]
    rw [show v :: owned = [v] ++ owned from rfl, refsIn_append, h0, ← hsame l]
    omega
  · have hsig : lamSig op args.length true = PrimSig.natCell args.length false := by
      simp [lamSig, hsi]
    rw [hsig] at htake hΓ'
    rw [takeConsumed_noConsume Γ args (fun u hu => by
      simp only [PrimSig.natCell] at hu
      rw [List.eq_of_mem_replicate hu]; exact fun h => by cases h)] at htake
    cases htake
    have hΓ : Γ' = Γ.addUniqOwn x := by
      rw [hΓ']
      simp only [PrimSig.natCell, Bool.false_eq_true, ↓reduceIte]
      rw [markImm_noImm Γ args (by simp)]
      rfl
    subst hΓ
    obtain ⟨st', hreach, hpriv⟩ := bind_natCell st hx hge
    exact ⟨_, _, _, hev _ hres, st', hreach, hpriv, fun _ => rfl, .inr ⟨n, rfl, rfl⟩⟩

/-- **A scalar primitive in the big-`Nat` mode, against the source's step**: under
`lamSig … true` the result is an immediate in the same heap (`prim_step_pure`), or a fresh
natural's leaf cell (`evalPrim_sound`), bound as an owned, statically unique value. The operands
are only read. -/
theorem scalar_prim_step {H : Heap true} {F : Fir.Program} (pins : BoolPinsOk F)
    (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {x : Var} (hx : x ∉ live) {op : Lam.Prim} {args : List Arg} (hpa : op.isArr = false)
    {Γ' : Ctx} (hc : primStep Γ (lamSig op args.length true) x args = .ok Γ')
    {w : Fir.Val} (hw : Fir.evalRhs F ρf (.prim op args) = .ok w) :
    ∃ v H' owned', evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim op args) = .ok (v, H') ∧
      OwnedState functions H' external (live ++ [x]) Γ' (ρf.insert x w) (ρo.insert x v) owned'
        lex Δ Jf Jo borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns ∧
      ReachablePreserved H H' external ∧ PrivPreserved H H' priv := by
  obtain ⟨v, H', owned', hev, st', hreach, hpriv, -, -⟩ :=
    scalar_prim_step_refs pins st hx hpa hc hw
  exact ⟨v, H', owned', hev, st', hreach, hpriv⟩

/-- The checker's step under `succSig`: the scrutinee available, the result owned with one token,
every non-immediate deeply unique variable unmarked. -/
theorem primStep_succSig {Γ Γ' : Ctx} {x y : Var} (hc : primStep Γ succSig x [.var y] = .ok Γ') :
    Γ.avail y = true ∧ Γ' = (Γ.cutDunIf true).addOwn x 1 := by
  obtain ⟨Γ₁, hneed, htake, _, hΓ'⟩ := primStep_ok hc
  rw [takeConsumed_noConsume Γ [.var y] (fun u hu => by
    simp only [succSig, List.mem_singleton] at hu
    rw [hu]; exact fun h => by cases h)] at htake
  cases htake
  refine ⟨Ctx.needArgs_avail hneed y List.mem_cons_self, ?_⟩
  rw [hΓ', Ctx.resultDun_of_ne (by simp [succSig]), Ctx.markDun_false]
  simp only [succSig, Bool.false_eq_true, ↓reduceIte]
  rw [markImm_noImm Γ _ (by simp)]
  rfl

/-- **The field of a `Nat.succ` in the big-`Nat` mode, against the source's step**: the checker's
step under `succSig` (the scrutinee read, the result owned with one token, every non-immediate
deeply unique variable unmarked). A natural that is not zero gives its predecessor placed by
`placeNat` (`evalPrim natPred`): an immediate in the same heap, or a fresh natural's leaf cell; a
constructor cell under the key gives its field with one more reference (`succField`). The owned
roots after the step hold the references of those before and of the result. -/
theorem succ_proj_step_refs {H : Heap true} {F : Fir.Program} (pins : BoolPinsOk F)
    (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {x y : Var} (hx : x ∉ live) {c : Key.CtorKey} (hs : F.known.natSucc = some c)
    {Γ' : Ctx} (hc : primStep Γ succSig x [.var y] = .ok Γ')
    {w : Fir.Val} (hw : Fir.evalRhs F ρf (.proj y c 0) = .ok w) :
    ∃ v H' owned', evalRhs { ctors := F.ctors, known := F.known } ρo H (.proj y c 0) = .ok (v, H') ∧
      OwnedState functions H' external (live ++ [x]) Γ' (ρf.insert x w) (ρo.insert x v) owned'
        lex Δ Jf Jo borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns ∧
      ReachablePreserved H H' external ∧ PrivPreserved H H' priv ∧
      SameRefs owned' (v :: owned) := by
  obtain ⟨hy, hΓ⟩ := primStep_succSig hc
  obtain ⟨vy, wy, hvy, hwy, hdy⟩ := st.den y hy
  have hT : ({ ctors := F.ctors, known := F.known } : Own.Tables).known.natSucc = some c := hs
  simp only [Fir.evalRhs, hwy] at hw
  have hnat := Proof.natIn_den hdy
  cases hn : vy.natIn H with
  | some n =>
    rw [hn] at hnat
    have hwy' : wy = .lit (.nat n) := by
      cases wy with
      | lit l =>
        cases l with
        | nat k => simp only [Fir.Val.asNat, Option.some.injEq] at hnat; rw [hnat]
        | str _ => simp [Fir.Val.asNat] at hnat
      | _ => simp [Fir.Val.asNat] at hnat
    subst hwy'
    cases n with
    | zero =>
      exfalso
      cases hz : F.known.natZero with
      | none => simp [Fir.Val.asCtor, hz] at hw
      | some z =>
        simp only [Fir.Val.asCtor, hz, Option.map_some] at hw
        split at hw
        · simp [Result.ofOption] at hw
        · cases hw
    | succ m =>
      simp only [Fir.Val.asCtor, hs, Option.map_some, ↓reduceIte, List.getElem?_cons_zero,
        Result.ofOption, Result.ok.injEq] at hw
      subst hw
      have hev : evalRhs { ctors := F.ctors, known := F.known } ρo H (.proj y c 0) =
          evalPrim { ctors := F.ctors, known := F.known } H .natPred [vy] := by
        rw [evalRhs_proj_succ _ _ _ hT]; simp only [hvy, hn]
      have hres : Fir.primResult F .natPred [.lit (.nat (m + 1))] = .ok (.lit (.nat m)) := by
        simp [Fir.primResult, Fir.natArgs, Lam.Prim.sem, Src.PrimOp.eval2]
      have hds : Sem.Forall2 (Proof.Den H) [vy] [.lit (.nat (m + 1))] := .cons hdy .nil
      have hvs : Own.evalArgs ρo [.var y] = some [vy] := by simp [Own.evalArgs, Own.evalArg, hvy]
      rcases evalPrim_sound pins hds rfl hres with ⟨v, hpr, hden, himm⟩ |
          ⟨k, hk, hge, _, hpr⟩
      · have sound : succSig.PureSound F.ctors [vy] v :=
          ⟨fun _ _ hi _ => by
             have := List.mem_of_getElem? hi; simp [succSig] at this,
           fun _ _ hi _ => by
             have := List.mem_of_getElem? hi; simp [succSig] at this,
           himm⟩
        obtain ⟨owned', st', hsame⟩ := prim_step_pure st hx hc hvs hden sound
        refine ⟨v, H, owned', hev.trans hpr, st', ReachablePreserved.refl H external,
          PrivPreserved.refl, fun l => ?_⟩
        have h0 : refsIn l [v] = 0 := by
          cases v with
          | loc k => exact absurd rfl (himm.1 k)
          | _ => simp [refsIn]
        rw [show v :: owned = [v] ++ owned from rfl, refsIn_append, h0, ← hsame l]
        omega
      · cases hk
        rw [hΓ]
        obtain ⟨st', hreach, hpriv⟩ :=
          bind_natCell_owned ((st.pre.cutDunIf true).toState st.counts) hx hge
        exact ⟨_, _, _, hev.trans hpr, st', hreach, hpriv, SameRefs.refl _⟩
  | none =>
    have hev0 : evalRhs { ctors := F.ctors, known := F.known } ρo H (.proj y c 0) =
        succField { ctors := F.ctors, known := F.known } ρo H y c := by
      rw [evalRhs_proj_succ _ _ _ hT]; simp only [hvy, hn]
    cases hcw : wy.asCtor F.known with
    | none => rw [hcw] at hw; cases hw
    | some p =>
      obtain ⟨key', fields⟩ := p
      rw [hcw] at hw
      by_cases hk : key' = c
      · subst hk
        simp only [↓reduceIte] at hw
        have hi : fields[0]? = some w := Result.ofOption_ok hw
        obtain ⟨vs, hview, hfields⟩ := (Values.asCtor_den F.known hdy).1 key' fields hcw
        obtain ⟨f, hget, hf⟩ := hfields.get' hi
        have hm : f ∈ vs := List.mem_of_getElem? hget
        have hvNP : ∀ l, priv l → f ≠ .loc l :=
          asCtor_field_noPriv st.privClosed hview hm (fun l hl h => st.privNoVar l hl y hy (h ▸ hvy))
        have hbv : BorrowVal H f := BorrowVal.asCtor_field hview hm
        obtain ⟨H', hinc, hb', hvals⟩ := inc_root st.counts (hbv.canDup st.counts)
        have pre₀ := st.pre.cutDunIf true
        have hnoDun : ∀ z, (Γ.cutDunIf true).isDun z = true →
            (Γ.cutDunIf true).isImm z = false → False := by
          intro z hz hi
          have himm : Γ.isImm z = true := (Ctx.isDun_cutDunIf.1 hz).1 rfl
          change Γ.isImm z = false at hi
          rw [himm] at hi; cases hi
        have hneLoc : ∀ l, pre₀.localPriv l → f ≠ .loc l :=
          pre₀.localPrivK_avoid_of_borrow (fun z _ hz hi => hnoDun z hz hi) hbv hvNP
        have hreach : ReachablePreserved H H' external := ReachablePreserved.inc hinc
        have hprivBase : PrivPreserved H H' priv := PrivPreserved.inc st.privClosed hvNP hinc
        have hprivLoc : PrivPreserved H H' pre₀.localPriv :=
          PrivPreserved.inc pre₀.localPriv_closed hneLoc hinc
        have pre := pre₀.transport (H' := H')
          (fun u w' h => by change H'.value? u = some w'; rw [← hvals u]; exact h)
          (fun u hu => hu.inc hinc) hreach (fun _ _ _ _ _ _ hac => asCtor_inc hinc hac) hprivLoc
        have hdf : Proof.Den H' f w := by change H'.value? f = some w; rw [← hvals f]; exact hf
        have hpv : ∀ l, pre.localPriv l → f ≠ .loc l := by
          intro l hl
          rcases hl with h | h | h | ⟨z, _, _, hz, hi, _⟩
          · exact hneLoc l (Or.inl h)
          · exact hneLoc l (Or.inr (Or.inl h))
          · exact hneLoc l (Or.inr (Or.inr (Or.inl h)))
          · exact (hnoDun z hz hi).elim
        have hev : evalRhs { ctors := F.ctors, known := F.known } ρo H (.proj y key' 0) =
            .ok (f, H') := by
          rw [hev0]
          simp [succField, Own.evalRhs, hvy, hview, hget, Result.ofOption, Result.map, hinc]
        rw [hΓ]
        exact ⟨f, H', f :: owned, hev, pre.bindOwned hx hdf hb' hpv, hreach, hprivBase,
          SameRefs.refl _⟩
      · simp only [hk, ↓reduceIte] at hw; cases hw

/-- **The field of a `Nat.succ` in the big-`Nat` mode, against the source's step**: the checker's
step under `succSig` (the scrutinee read, the result owned with one token, every non-immediate
deeply unique variable unmarked). A natural that is not zero gives its predecessor placed by
`placeNat` (`evalPrim natPred`): an immediate in the same heap, or a fresh natural's leaf cell; a
constructor cell under the key gives its field with one more reference (`succField`). -/
theorem succ_proj_step {H : Heap true} {F : Fir.Program} (pins : BoolPinsOk F)
    (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {x y : Var} (hx : x ∉ live) {c : Key.CtorKey} (hs : F.known.natSucc = some c)
    {Γ' : Ctx} (hc : primStep Γ succSig x [.var y] = .ok Γ')
    {w : Fir.Val} (hw : Fir.evalRhs F ρf (.proj y c 0) = .ok w) :
    ∃ v H' owned', evalRhs { ctors := F.ctors, known := F.known } ρo H (.proj y c 0) = .ok (v, H') ∧
      OwnedState functions H' external (live ++ [x]) Γ' (ρf.insert x w) (ρo.insert x v) owned'
        lex Δ Jf Jo borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns ∧
      ReachablePreserved H H' external ∧ PrivPreserved H H' priv := by
  obtain ⟨v, H', owned', hev, st', hreach, hpriv, -⟩ := succ_proj_step_refs pins st hx hs hc hw
  exact ⟨v, H', owned', hev, st', hreach, hpriv⟩

/-- **`ofLimbs` in the big-`Nat` mode, against the source's step**: the source is stuck, or both
trap, or both return the natural: below `natCellMin` an immediate in the same heap, otherwise a
fresh leaf cell (`placeNat`, as `evalPrim_sound`'s allocation case), bound as an owned, statically
unique value. -/
theorem ofLimbs_step_true {H : Heap true} {F : Fir.Program}
    (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {x : Var} (hx : x ∉ live) {args : List Arg} {Γ' : Ctx}
    (hc : primStep Γ (primSig F.ctors (.arr .ofLimbs) args.length true) x args = .ok Γ') :
    Fir.evalRhs F ρf (.prim (.arr .ofLimbs) args) = .stuck ∨
    (Fir.evalRhs F ρf (.prim (.arr .ofLimbs) args) = .trap ∧
      evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr .ofLimbs) args) = .trap) ∨
    ∃ w v H' owned', Fir.evalRhs F ρf (.prim (.arr .ofLimbs) args) = .ok w ∧
      evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr .ofLimbs) args) =
        .ok (v, H') ∧
      OwnedState functions H' external (live ++ [x]) Γ' (ρf.insert x w) (ρo.insert x v) owned'
        lex Δ Jf Jo borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns ∧
      ReachablePreserved H H' external ∧ PrivPreserved H H' priv := by
  obtain ⟨Γ₁, hneed, htake, _, hΓ'⟩ := primStep_ok hc
  obtain ⟨vs, ws, hvs, hws, hds⟩ := needArgs_sem st.den (Ctx.needArgs_avail hneed)
  let lc := Fir.listCtors F.ctors F.known
  have hfir : Fir.evalRhs F ρf (.prim (.arr .ofLimbs) args) =
      Src.ArrOp.eval (Fir.modelOf lc) .ofLimbs ws := by
    simp only [Fir.evalRhs, hws]; exact Fir.primResult_arr F .ofLimbs ws
  have hown : evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr .ofLimbs) args) =
      evalArr H .ofLimbs vs lc := by
    rw [evalRhs_arr, hvs]; rfl
  rw [hfir, hown]
  have hR := Src.ArrOp.eval_refines
    (Own.Proof.modelRel_pden (lc := lc) (fun n c h => let s := Fir.listCtors_spec h; ⟨s.2.2.1, s.2.2.2.1⟩) H)
    .ofLimbs (Own.Proof.forall2_val_of_dens (lc := lc) hds)
  generalize Src.ArrOp.eval (Fir.modelOf lc) .ofLimbs ws = s at hR ⊢
  generalize ht : Src.ArrOp.eval (Own.pmodel H lc) .ofLimbs (vs.map .val) = t at hR
  cases hR with
  | stuck => exact Or.inl rfl
  | trap => exact Or.inr (Or.inl ⟨rfl, by rw [evalArr_of_trap ht]⟩)
  | timeout => exact absurd ht (Src.ArrOp.eval_ne_timeout _ .ofLimbs _)
  | resource f => exact absurd ht (Src.ArrOp.eval_ne_resource _ .ofLimbs _ f)
  | @ok wf pv hp =>
  refine Or.inr (Or.inr ?_)
  change Own.Proof.PDen lc H pv wf at hp
  cases pv with
  | list ps =>
    obtain ⟨hop, _⟩ := eval_list_vals ht
    cases hop
  | arr ps =>
    obtain ⟨_, h⟩ := eval_ofLimbs_val ht
    cases h
  | val u =>
  obtain ⟨hnil, hu⟩ : ResultOrigin H lc .ofLimbs vs (.val u) := eval_origin ht
  obtain ⟨n, rfl⟩ : ∃ n, u = .lit (.nat n) := by
    rcases hu with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hn⟩
    · cases h
    · cases h
    · cases h
    · exact hn
  have hd : Proof.Den H (.lit (.nat n)) wf := by cases hp with | val h => exact h
  have hwf : wf = .lit (.nat n) := (Option.some.inj ((Proof.den_lit H _).symm.trans hd)).symm
  subst hwf
  have hev : evalArr H .ofLimbs vs lc = .ok (placeNat H n) := by
    rw [evalArr_val ht, hnil]; simp [Rc.dropAll, Result.ofOption, placeVal]
  rw [hev]
  by_cases hlt : n < natCellMin
  · have sound : (primSig F.ctors (.arr .ofLimbs) args.length true).PureSound F.ctors vs
        (.lit (.nat n)) :=
      ⟨fun _ _ hi _ => by
         have := List.mem_of_getElem? hi; simp [primSig_ofLimbs] at this,
       fun _ _ hi _ => by
         have := List.mem_of_getElem? hi; simp [primSig_ofLimbs] at this,
       ⟨(fun _ h => by cases h), trivial⟩⟩
    obtain ⟨owned', st', _⟩ := prim_step_pure st hx hc hvs hd sound
    exact ⟨_, _, H, owned', rfl, by simp [placeNat, hlt], st', ReachablePreserved.refl H external,
      PrivPreserved.refl⟩
  · rw [primSig_ofLimbs] at htake hΓ'
    rw [takeConsumed_noConsume Γ args (by simp)] at htake
    cases htake
    have hΓ : Γ' = Γ.addUniqOwn x := by
      rw [hΓ']
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [markImm_noImm Γ args (by simp)]
      rfl
    subst hΓ
    obtain ⟨st', hreach, hpriv⟩ := bind_natCell st hx (Nat.le_of_not_lt hlt)
    exact ⟨_, _, _, _, rfl, by simp [placeNat, hlt], st', hreach, hpriv⟩

/-- **An array primitive under its signature, against the source's step**, in either mode
(`arr_step_base`, and `ofLimbs_step_true` for the big-`Nat` mode's `ofLimbs`). The source is
stuck; or both trap (an index out of range); or both return, and the state after the binding
holds. -/
theorem arr_step {F : Fir.Program} {H : Heap nc}
    (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {x : Var} (hx : x ∉ live) {op : Src.ArrOp} {args : List Arg} {Γ' : Ctx}
    (hc : primStep Γ (primSig F.ctors (.arr op) args.length nc) x args = .ok Γ') :
    Fir.evalRhs F ρf (.prim (.arr op) args) = .stuck ∨
    (Fir.evalRhs F ρf (.prim (.arr op) args) = .trap ∧
      evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr op) args) = .trap) ∨
    ∃ w v H' owned', Fir.evalRhs F ρf (.prim (.arr op) args) = .ok w ∧
      evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr op) args) = .ok (v, H') ∧
      OwnedState functions H' external (live ++ [x]) Γ' (ρf.insert x w) (ρo.insert x v) owned'
        lex Δ Jf Jo borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns ∧
      ReachablePreserved H H' external ∧ PrivPreserved H H' priv := by
  by_cases hbase : nc = false ∨ op ≠ .ofLimbs
  · exact arr_step_base st hx hbase hc
  · have hnc : nc = true := by
      have h : ¬nc = false := fun h => hbase (Or.inl h)
      simpa using h
    have hop : op = .ofLimbs := Classical.byContradiction fun h => hbase (Or.inr h)
    subst hnc hop
    exact ofLimbs_step_true st hx hc

/-- **A binding that calls nothing, against the source's step, in either mode**, under the
checker's step `bindStepN`: in the default mode `rhs_step`; in the big-`Nat` mode the field of a
`Nat.succ` by `succ_proj_step`, an array primitive by `arr_step`, a scalar primitive by
`scalar_prim_step`, any other right-hand side by `rhs_step_nonprimN` (a constructor allocation has
no scalar field, `hns`, from the scope check `rhsIn`). -/
theorem rhs_stepN {F : Fir.Program} (pins : BoolPinsOk F)
    (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {x : Var} {r : Fir.Rhs} (hx : x ∉ live) (hn : ∀ f args, r ≠ .call f args)
    (hns : ∀ c args, r = .ctor c args → nc = true → c.nscalar = 0)
    {Γ' : Ctx} (hc : bindStepN Γ x r borrows uniqs F.ctors nc .leaf F.known.natSucc = .ok Γ')
    {w : Fir.Val} (hw : Fir.evalRhs F ρf r = .ok w) :
    ∃ v H' owned', evalRhs { ctors := F.ctors, known := F.known } ρo H r = .ok (v, H') ∧
      OwnedState functions H' external (live ++ [x]) Γ' (ρf.insert x w) (ρo.insert x v) owned'
        lex Δ Jf Jo borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun jDuns ∧
      ReachablePreserved H H' external ∧ PrivPreserved H H' priv := by
  obtain ⟨y, hsp⟩ | hsp : (∃ y, succProj nc F.known.natSucc r = some y) ∨
      succProj nc F.known.natSucc r = none := by
    cases succProj nc F.known.natSucc r <;> simp
  · obtain ⟨c, rfl, hs, rfl⟩ := succProj_some hsp
    simp only [bindStepN, hsp] at hc
    exact succ_proj_step pins st hx hs hc hw
  rw [bindStepN_of_none hsp] at hc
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
  cases nc with
  | false => exact rhs_step pins st hx hn hc hw
  | true =>
    cases ha : r.isArrPrim with
    | true =>
      obtain ⟨op, args, rfl⟩ := Fir.Rhs.isArrPrim_eq_true ha
      rcases arr_step st hx (bindStep_prim hc) with hs | ⟨ht, _⟩ |
          ⟨w', v, H', owned', hw', hev, st', hrp, hpv⟩
      · rw [hs] at hw; cases hw
      · rw [ht] at hw; cases hw
      · rw [hw'] at hw; cases hw
        exact ⟨v, H', owned', hev, st', hrp, hpv⟩
    | false =>
      by_cases hpr : ∃ op args, r = .prim op args
      · obtain ⟨op, args, rfl⟩ := hpr
        have hpa : op.isArr = false := ha
        exact scalar_prim_step pins st hx hpa (bindStep_prim_scalar hpa hc) hw
      · exact rhs_step_nonprimN pins st hx hn (fun op args h => hpr ⟨op, args, h⟩) hns hsp' hc hw

end

end IxCC.Own.Plain
