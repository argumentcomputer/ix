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
  {slots : Src.NatMap RVal} {slotVals : List RVal} {jUniqs : JUniq} {strictCtor0 : Bool} {duns : DunSigs} {retDun : Bool}

/-- Once `dun` is cut to its immediates, a borrowed value avoiding `priv` avoids everything
private: no deeply unique subtree is left in `localPriv`. -/
theorem OwnedPre.cut_avoid_of_borrow {c : Bool}
    (pre : OwnedPre functions H external live (Γ.cutDunIf c) ρf ρo owned lex Δ
      Jf Jo borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun)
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
      Jf Jo borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun)
    {H' : Heap nc} {owned' : List RVal} {rel : Bool}
    (pre' : OwnedPre functions H' external live (if rel then Γ.release else Γ) ρf ρo owned' lex Δ
      Jf Jo borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun)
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
      borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun)
    {consumed rest : List RVal} {rel : Bool} (hrel : consumed ≠ [] → rel = true)
    (hb : Balance H external (consumed ++ rest))
    (hrest : ∀ k, refsIn k (owned ++ slotVals) ≤ refsIn k rest)
    (hloc : ∀ l, pre.localPriv l → refsIn l consumed = 0) :
    ∃ H', Rc.dropAll H consumed = some H' ∧
      OwnedPre functions H' external live (if rel then Γ.release else Γ) ρf ρo owned lex Δ Jf Jo
        borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun ∧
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

theorem uniqueIf_fresh {s : PrimSig} {ok : Bool} (h : s.result = .fresh true) :
    (s.uniqueIf ok).result = .fresh ok := by
  simp [PrimSig.uniqueIf, h]

section
variable {functions : Signatures} {H : Heap nc} {external : Nat → Nat} {live : List Var}
  {Γ : Ctx} {ρf : Fir.Env} {ρo : Own.Env} {owned : List RVal} {lex : Joins} {Δ : JCtx}
  {Jf : List Fir.JEntry} {Jo : List JEntry} {borrows : BorrowSigs} {uniqs : UniqSigs}
  {retUniq : Bool} {priv : Nat → Prop} {slots : Src.NatMap RVal} {slotVals : List RVal} {jUniqs : JUniq} {strictCtor0 : Bool} {duns : DunSigs} {retDun : Bool}

/-- Binding a fresh array: owned, statically unique when the signature claims it. -/
theorem bind_fresh_arr {F : Fir.Program} {Γ₁ : Ctx} {owned₁ : List RVal}
    (pre : OwnedPre functions H external live Γ₁ ρf ρo owned₁ lex Δ Jf Jo
      borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun)
    {x : Var} (hx : x ∉ live) {v : RVal} {w : Fir.Val} (hd : Proof.Den H v w)
    (hb : Balance H external ((v :: owned₁) ++ slotVals)) (ok : Bool)
    (hvU : ok = true → UniqVal F.ctors H external ((v :: owned₁) ++ slotVals) v strictCtor0)
    (hpv : ∀ l, pre.localPriv l → v ≠ .loc l) :
    OwnedState functions H external (live ++ [x]) (bindResult Γ₁ x (.fresh ok)) (ρf.insert x w)
      (ρo.insert x v) (v :: owned₁) lex Δ Jf Jo borrows uniqs retUniq F.ctors F.known priv
      slots slotVals jUniqs strictCtor0 duns retDun := by
  cases ok with
  | true => exact pre.bindUniqOwned hx hd hb (hvU rfl) hpv
  | false => exact pre.bindOwned hx hd hb hpv

/-- **An array primitive under its signature, against the source's step**, outside the
big-`Nat` mode's `ofLimbs` (`arr_step` adds that case). The source is stuck; or both trap (an
index out of range); or both return, and the state after the binding holds. -/
theorem arr_step_base {F : Fir.Program}
    (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun)
    {x : Var} (hx : x ∉ live) {op : Src.ArrOp} (hbase : nc = false ∨ op ≠ .ofLimbs)
    {args : List Arg} {Γ' : Ctx}
    (hc : primStep Γ (primSig F.ctors (.arr op) args.length nc) x args = .ok Γ') :
    Fir.evalRhs F ρf (.prim (.arr op) args) = .stuck ∨
    (Fir.evalRhs F ρf (.prim (.arr op) args) = .trap ∧
      evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr op) args) = .trap) ∨
    ∃ w v H' owned', Fir.evalRhs F ρf (.prim (.arr op) args) = .ok w ∧
      evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr op) args) = .ok (v, H') ∧
      OwnedState functions H' external (live ++ [x]) Γ' (ρf.insert x w) (ρo.insert x v) owned'
        lex Δ Jf Jo borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun ∧
      ReachablePreserved H H' external ∧ PrivPreserved H H' priv := by
  obtain ⟨Γ₁, hneed, htake, _, hΓ'⟩ := primStep_ok hc
  have hav := Ctx.needArgs_avail hneed
  obtain ⟨vs, ws, hvs, hws, hds⟩ := needArgs_sem st.den hav
  let lc := Fir.listCtors F.ctors F.known
  have hfir : Fir.evalRhs F ρf (.prim (.arr op) args) = op.eval (Fir.modelOf lc) ws := by
    simp only [Fir.evalRhs, hws]; exact Fir.primResult_arr F op ws
  have hown : evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr op) args) =
      evalArr H op vs lc := by
    rw [evalRhs_arr_base _ _ _ hbase, hvs]; rfl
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
      rw [evalArr_val ht, hnil]; simp [Rc.dropAll, Result.ofOption]
    rcases hu with ⟨rfl, n, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, a, ha, fs, hfs, hmem⟩ | ⟨rfl, n, rfl⟩
    · -- `size`: an immediate
      have sound : (primSig F.ctors (.arr .size) args.length nc).PureSound F.ctors vs
          (.lit (.nat n)) :=
        ⟨fun _ _ hi _ => absurd (List.mem_of_getElem? hi) (arrSig_no_imm .size),
         fun _ _ hi _ => by
           have := List.mem_of_getElem? hi; simp [primSig, arrSig, PrimSig.uniqueIf, PrimSig.natResultIf] at this,
         ⟨(fun _ h => by cases h), trivial⟩⟩
      obtain ⟨owned', st', _⟩ := prim_step_pure st hx hc hvs hd sound
      exact ⟨wf, _, H, owned', rfl, hev, st', ReachablePreserved.refl H external,
        PrivPreserved.refl⟩
    · -- `toList` (unpinned): `□`
      have sound : (primSig F.ctors (.arr .toList) args.length nc).PureSound F.ctors vs .erased :=
        ⟨fun _ _ hi _ => absurd (List.mem_of_getElem? hi) (arrSig_no_imm .toList),
         fun _ _ hi _ => by
           have := List.mem_of_getElem? hi; simp [primSig, arrSig, PrimSig.uniqueIf, PrimSig.natResultIf] at this,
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
           have := List.mem_of_getElem? hi; simp [primSig, arrSig, PrimSig.uniqueIf, PrimSig.natResultIf] at this,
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
        rw [hΓ', primSig_arr _ _ hbase]; rfl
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
    rw [primSig_arr _ _ hbase, uniqueIf_fresh hres] at hΓ'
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
      exact bind_fresh_arr pre₂ hx (Proof.den_ctor0 H' _)
        ((SameRefs.imm_cons (fun _ h => by cases h) _).symm.balance hb') _
        (fun hok _ => ctor0Valid_ok hok) (fun _ _ h => by cases h)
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
        refine bind_fresh_arr pre₃ hx hden₃ hb₃ _ (fun _ => ?_) (fun l hl hEq => ?_)
        · rw [hm]
          refine ⟨arrBody (u :: us), hcell₃.trans hcell₂, hfreshExt, hedge₃, ?_⟩
          simp only [List.cons_append, refsIn_append, refsIn, ↓reduceIte]; omega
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
            borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun := by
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
        refine bind_fresh_arr pre₂ hx hden₂ (balance_unhold hb₂) _ (fun _ => ?_)
          (fun k hk hEq => ?_)
        · refine ⟨arrBody (u :: us), ?_, hfreshExt, hedge₂, ?_⟩
          · rw [hcell₂, hH₁]; exact reusedHeap_new H l _
          · simp only [List.cons_append, refsIn_append, refsIn, ↓reduceIte]; omega
        · cases hEq
          exact absurd (hlocLt _ (pre₁.localPriv_releaseIf pre₂ (hpriv₁.trans hpriv₂) hk)) (Nat.lt_irrefl _)

/-- **One binding that calls nothing, against the source's step**: `rhs_step_scalar` for every
right-hand side but an array primitive, `arr_step` for one. -/
theorem rhs_step {H : Heap} {F : Fir.Program} (pins : BoolPinsOk F)
    (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun)
    {x : Var} {r : Fir.Rhs} (hx : x ∉ live) (hn : ∀ f args, r ≠ .call f args)
    {Γ' : Ctx} (hc : bindStep Γ x r borrows uniqs F.ctors = .ok Γ')
    {w : Fir.Val} (hw : Fir.evalRhs F ρf r = .ok w) :
    ∃ v H' owned', evalRhs { ctors := F.ctors, known := F.known } ρo H r = .ok (v, H') ∧
      OwnedState functions H' external (live ++ [x]) Γ' (ρf.insert x w) (ρo.insert x v) owned'
        lex Δ Jf Jo borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun ∧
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
        cases hw : op.isWord with
        | true =>
          exact .inl ⟨.lit (.nat n), by simp, Proof.den_lit H _, ⟨(fun _ h => by cases h), trivial⟩⟩
        | false =>
          by_cases hlt : n < natCellMin
          · refine .inl ⟨.lit (.nat n), ?_, Proof.den_lit H _, ⟨(fun _ h => by cases h), trivial⟩⟩
            simp [placeNat, hlt]
          · refine .inr ⟨n, rfl, by omega, scalarImmResult_of_nat hs hw, ?_⟩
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
    simp [lamSig, PrimSig.bigNat] at hm
  consumed i _ hi _ := by
    have hm : ArgUse.consume ∈ (lamSig op arity true).args := List.mem_of_getElem? hi
    simp [lamSig, PrimSig.bigNat] at hm
  result := himm

/-- **A fresh natural's leaf cell bound as an owned, statically unique value**: the big-`Nat`
mode's `Nat`-valued result at or above `natCellMin`, nothing taken and nothing released. -/
theorem bind_natCell {H : Heap true} {F : Fir.Program}
    (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun)
    {x : Var} (hx : x ∉ live) {n : Nat} (hge : natCellMin ≤ n) :
    OwnedState functions (H.alloc .rc (natBody n)).2 external (live ++ [x]) (Γ.addUniqOwn x)
        (ρf.insert x (.lit (.nat n))) (ρo.insert x (H.alloc .rc (natBody n)).1)
        ((H.alloc .rc (natBody n)).1 :: owned)
        lex Δ Jf Jo borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun ∧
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

/-- **A scalar primitive in the big-`Nat` mode, against the source's step**: under
`lamSig … true` the result is an immediate in the same heap (`prim_step_pure`), or a fresh
natural's leaf cell (`evalPrim_sound`), bound as an owned, statically unique value. The operands
are only read. -/
theorem scalar_prim_step {H : Heap true} {F : Fir.Program} (pins : BoolPinsOk F)
    (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun)
    {x : Var} (hx : x ∉ live) {op : Lam.Prim} {args : List Arg} (hpa : op.isArr = false)
    {Γ' : Ctx} (hc : primStep Γ (lamSig op args.length true) x args = .ok Γ')
    {w : Fir.Val} (hw : Fir.evalRhs F ρf (.prim op args) = .ok w) :
    ∃ v H' owned', evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim op args) = .ok (v, H') ∧
      OwnedState functions H' external (live ++ [x]) Γ' (ρf.insert x w) (ρo.insert x v) owned'
        lex Δ Jf Jo borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun ∧
      ReachablePreserved H H' external ∧ PrivPreserved H H' priv := by
  obtain ⟨Γ₁, hneed, htake, _, hΓ'⟩ := primStep_ok hc
  obtain ⟨vs, ws, hvs, hws, hds⟩ := needArgs_sem st.den (Ctx.needArgs_avail hneed)
  simp only [Fir.evalRhs, hws] at hw
  have hev : ∀ p, evalPrim { ctors := F.ctors, known := F.known } H op vs = .ok p →
      evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim op args) = .ok p := by
    intro p hp
    rw [evalRhs_prim_true _ _ _ hpa, hvs]
    exact hp
  rcases evalPrim_sound pins hds hpa hw with ⟨v, hres, hden, himm⟩ | ⟨n, rfl, hge, hsi, hres⟩
  · obtain ⟨owned', st', _⟩ := prim_step_pure st hx hc hvs hden (lamSig_pureSound_big himm)
    exact ⟨v, H, owned', hev _ hres, st', ReachablePreserved.refl H external,
      PrivPreserved.refl⟩
  · -- a fresh natural's leaf cell: nothing taken, nothing marked, no release
    have hsig : lamSig op args.length true = PrimSig.bigNat args.length false := by
      simp [lamSig, hsi]
    rw [hsig] at htake hΓ'
    rw [takeConsumed_noConsume Γ args (fun u hu => by
      simp only [PrimSig.bigNat] at hu
      rw [List.eq_of_mem_replicate hu]; exact fun h => by cases h)] at htake
    cases htake
    have hΓ : Γ' = Γ.addUniqOwn x := by
      rw [hΓ']
      simp only [PrimSig.bigNat, Bool.false_eq_true, ↓reduceIte]
      rw [markImm_noImm Γ args (by simp)]
      rfl
    subst hΓ
    obtain ⟨st', hreach, hpriv⟩ := bind_natCell st hx hge
    exact ⟨_, _, _, hev _ hres, st', hreach, hpriv⟩

/-- **`ofLimbs` in the big-`Nat` mode, against the source's step**: the source is stuck, or both
trap, or both return the natural: below `natCellMin` an immediate in the same heap, otherwise a
fresh leaf cell (`placeNat`, as `evalPrim_sound`'s allocation case), bound as an owned, statically
unique value. -/
theorem ofLimbs_step_true {H : Heap true} {F : Fir.Program}
    (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun)
    {x : Var} (hx : x ∉ live) {args : List Arg} {Γ' : Ctx}
    (hc : primStep Γ (primSig F.ctors (.arr .ofLimbs) args.length true) x args = .ok Γ') :
    Fir.evalRhs F ρf (.prim (.arr .ofLimbs) args) = .stuck ∨
    (Fir.evalRhs F ρf (.prim (.arr .ofLimbs) args) = .trap ∧
      evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr .ofLimbs) args) = .trap) ∨
    ∃ w v H' owned', Fir.evalRhs F ρf (.prim (.arr .ofLimbs) args) = .ok w ∧
      evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr .ofLimbs) args) =
        .ok (v, H') ∧
      OwnedState functions H' external (live ++ [x]) Γ' (ρf.insert x w) (ρo.insert x v) owned'
        lex Δ Jf Jo borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun ∧
      ReachablePreserved H H' external ∧ PrivPreserved H H' priv := by
  obtain ⟨Γ₁, hneed, htake, _, hΓ'⟩ := primStep_ok hc
  obtain ⟨vs, ws, hvs, hws, hds⟩ := needArgs_sem st.den (Ctx.needArgs_avail hneed)
  let lc := Fir.listCtors F.ctors F.known
  have hfir : Fir.evalRhs F ρf (.prim (.arr .ofLimbs) args) =
      Src.ArrOp.eval (Fir.modelOf lc) .ofLimbs ws := by
    simp only [Fir.evalRhs, hws]; exact Fir.primResult_arr F .ofLimbs ws
  have hown : evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr .ofLimbs) args) =
      evalArrN H .ofLimbs vs lc := by
    rw [evalRhs_arrN, hvs]; rfl
  rw [hfir, hown, evalArrN_ofLimbs_true]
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
  have hd : Proof.Den H (.lit (.nat n)) wf := by cases hp with | val h => exact h
  have hwf : wf = .lit (.nat n) := (Option.some.inj ((Proof.den_lit H _).symm.trans hd)).symm
  subst hwf
  have hev : evalArr H .ofLimbs vs lc = .ok (.lit (.nat n), H) := by
    rw [evalArr_val ht, hnil]; simp [Rc.dropAll, Result.ofOption]
  rw [hev]
  by_cases hlt : n < natCellMin
  · have sound : (primSig F.ctors (.arr .ofLimbs) args.length true).PureSound F.ctors vs
        (.lit (.nat n)) :=
      ⟨fun _ _ hi _ => by
         have := List.mem_of_getElem? hi; simp [primSig_ofLimbs_true] at this,
       fun _ _ hi _ => by
         have := List.mem_of_getElem? hi; simp [primSig_ofLimbs_true] at this,
       ⟨(fun _ h => by cases h), trivial⟩⟩
    obtain ⟨owned', st', _⟩ := prim_step_pure st hx hc hvs hd sound
    exact ⟨_, _, H, owned', rfl, by simp [placeNat, hlt], st', ReachablePreserved.refl H external,
      PrivPreserved.refl⟩
  · rw [primSig_ofLimbs_true] at htake hΓ'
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
      borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun)
    {x : Var} (hx : x ∉ live) {op : Src.ArrOp} {args : List Arg} {Γ' : Ctx}
    (hc : primStep Γ (primSig F.ctors (.arr op) args.length nc) x args = .ok Γ') :
    Fir.evalRhs F ρf (.prim (.arr op) args) = .stuck ∨
    (Fir.evalRhs F ρf (.prim (.arr op) args) = .trap ∧
      evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr op) args) = .trap) ∨
    ∃ w v H' owned', Fir.evalRhs F ρf (.prim (.arr op) args) = .ok w ∧
      evalRhs { ctors := F.ctors, known := F.known } ρo H (.prim (.arr op) args) = .ok (v, H') ∧
      OwnedState functions H' external (live ++ [x]) Γ' (ρf.insert x w) (ρo.insert x v) owned'
        lex Δ Jf Jo borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun ∧
      ReachablePreserved H H' external ∧ PrivPreserved H H' priv := by
  by_cases hbase : nc = false ∨ op ≠ .ofLimbs
  · exact arr_step_base st hx hbase hc
  · have hnc : nc = true := by
      have h : ¬nc = false := fun h => hbase (Or.inl h)
      simpa using h
    have hop : op = .ofLimbs := Classical.byContradiction fun h => hbase (Or.inr h)
    subst hnc hop
    exact ofLimbs_step_true st hx hc

/-- **A binding that calls nothing, against the source's step, in either mode**: in the default
mode `rhs_step`; in the big-`Nat` mode an array primitive by `arr_step`, a scalar primitive by
`scalar_prim_step`, any other right-hand side by `rhs_step_nonprimN` (a constructor allocation has
no scalar field, `hns`, from the scope check `rhsIn`). -/
theorem rhs_stepN {F : Fir.Program} (pins : BoolPinsOk F)
    (st : OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun)
    {x : Var} {r : Fir.Rhs} (hx : x ∉ live) (hn : ∀ f args, r ≠ .call f args)
    (hns : ∀ c args, r = .ctor c args → nc = true → c.nscalar = 0)
    {Γ' : Ctx} (hc : bindStep Γ x r borrows uniqs F.ctors (natCells := nc) = .ok Γ')
    {w : Fir.Val} (hw : Fir.evalRhs F ρf r = .ok w) :
    ∃ v H' owned', evalRhs { ctors := F.ctors, known := F.known } ρo H r = .ok (v, H') ∧
      OwnedState functions H' external (live ++ [x]) Γ' (ρf.insert x w) (ρo.insert x v) owned'
        lex Δ Jf Jo borrows uniqs retUniq F.ctors F.known priv slots slotVals jUniqs strictCtor0 duns retDun ∧
      ReachablePreserved H H' external ∧ PrivPreserved H H' priv := by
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
      · exact rhs_step_nonprimN pins st hx hn (fun op args h => hpr ⟨op, args, h⟩) hns hc hw

end

end IxCC.Own.Plain
