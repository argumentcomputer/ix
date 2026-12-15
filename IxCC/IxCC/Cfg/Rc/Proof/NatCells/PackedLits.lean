import IxCC.Cfg.Rc.Proof.NatCells.WordLits
import IxCC.Cfg.Rc.Proof.NatCells.PackedStores
import IxCC.Cfg.Rc.Proof.NatCtorFree
import IxCC.Cfg.Rc.Proof.Array.CellsValue

/-! # Literal elements of packed arrays in the big-`Nat` model

A packed array holds raw words, so in the cells route each of its elements must be a value the model
holds as a literal: a natural from `Own.natCellMin = 2 ^ 63` on is a leaf cell, which a raw word
cannot carry. The model heap records only an array's length (`Fir.arrInfo`), not its element kind,
so this is not an invariant of the model alone. It is a clause of the cells heap relation, whose
machine header gives each array's kind: `PackedLits kind H`, every live cell of packed kind of width
`w` holds literals below `2 ^ w.bits`.

* Where elements come from (`ElemSource`, `eval_arr_mem`): a stored operand (`storedArgs`), an
  element of an operand array, an element of an operand `List` (`ofList`), or a limb of `toLimbs`.
  `ElemSource.lit` bounds an element from bounds on those.
* Which cells an operation leaves (`NewBodies`): `evalArr_new` (a kept body, or an `ArrNew` body:
  the built array, a natural's leaf cell, a `List.cons` cell) and `evalEnsureUnique_new` (a kept
  body, or a copy of the source cell's body). `PackedLits.step` carries the clause across them.
* Reads: `evalArr_get_lit`, `PackedLits.asArr`; `packedGetWord_of` discharges
  `WordLits.PackedGetWord`.
* Stores: `packedStores_cfg` carries `WordDefs.checkPackedStores` from the source to every
  array-operation instruction of the gated Cfg program; `packedValue_word` and `litBelow_of_cert`
  turn `packedStoreOk`'s and `Raw.arrPrimConsistent`'s certified bounds into literal bounds. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.NatCells.PackedLits

open IxCC.Own (RVal Heap Body PVal)
open IxCC.Own.Plain
open IxCC.Sem (Result)
open WordLits (IsWord)

/-- `v` is a literal natural below `B`. -/
def LitBelow (B : Nat) (v : RVal) : Prop := ∃ n, n < B ∧ v = .lit (.nat n)

theorem isWord_iff {v : RVal} : IsWord v ↔ LitBelow (2 ^ 64) v := Iff.rfl

theorem LitBelow.mono {B B' : Nat} {v : RVal} (h : B ≤ B') (hv : LitBelow B v) :
    LitBelow B' v := by
  obtain ⟨n, hn, rfl⟩ := hv
  exact ⟨n, Nat.lt_of_lt_of_le hn h, rfl⟩

theorem eval_get {H : Heap true} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {args : List PVal}
    {p : PVal} (he : Src.ArrOp.eval (Own.pmodel H lc) .get args = .ok p) :
    ∃ a i qs, args = [a, i] ∧ PVal.asArr H a = some qs ∧ p ∈ qs := by
  match args, he with
  | [a, i], he =>
    simp only [Src.ArrOp.eval] at he
    split at he
    · next qs n hq _ =>
      split at he
      · next x hx =>
        cases he
        exact ⟨a, i, qs, rfl, hq, List.mem_of_getElem? hx⟩
      · cases he
    · cases he
  | [], he | [_], he | _ :: _ :: _ :: _, he => simp [Src.ArrOp.eval] at he

/-! ## Where an array operation's elements come from -/

/-- The value operands an operation stores as elements: the element of `replicate`, `set` and
`push`. Indices, counts and offsets are never stored. -/
def storedArgs : Src.ArrOp → List RVal → List RVal
  | .replicate, [_, v] | .set, [_, _, v] | .push, [_, v] => [v]
  | _, _ => []

/-- Where an element `u` of an array that `op` builds from operands `vs` in heap `H` comes from: a
stored operand, an element of an operand array, an element of an operand `List` (`ofList`), or a
limb of `toLimbs`, a literal below `2 ^ 64`. -/
def ElemSource (H : Heap true) (lc : Option (Fir.CtorInfo × Fir.CtorInfo)) (op : Src.ArrOp)
    (vs : List RVal) (u : RVal) : Prop :=
  u ∈ storedArgs op vs ∨
    (∃ a ∈ vs, ∃ xs, RVal.asArr H a = some xs ∧ u ∈ xs) ∨
    (∃ l ∈ vs, ∃ nilC consC xs, lc = some (nilC, consC) ∧ RVal.asList nilC consC H l = some xs ∧
      u ∈ xs) ∨
    (op = .toLimbs ∧ IsWord u)

/-- An element source is a literal below `B` when every stored operand, every element of an
operand array and of an operand `List` is, and `toLimbs`'s limbs fit (`2 ^ 64 ≤ B`). -/
theorem ElemSource.lit {H : Heap true} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    {op : Src.ArrOp} {vs : List RVal} {u : RVal} {B : Nat} (h : ElemSource H lc op vs u)
    (hstored : ∀ v ∈ storedArgs op vs, LitBelow B v)
    (harr : ∀ a ∈ vs, ∀ xs, RVal.asArr H a = some xs → ∀ x ∈ xs, LitBelow B x)
    (hlist : ∀ l ∈ vs, ∀ nilC consC xs, lc = some (nilC, consC) →
      RVal.asList nilC consC H l = some xs → ∀ x ∈ xs, LitBelow B x)
    (hlimbs : op = .toLimbs → 2 ^ 64 ≤ B) : LitBelow B u := by
  rcases h with h | ⟨a, ha, xs, hxs, hu⟩ | ⟨l, hl, nilC, consC, xs, hlc, hxs, hu⟩ | ⟨hop, hw⟩
  · exact hstored u h
  · exact harr a ha xs hxs u hu
  · exact hlist l hl nilC consC xs hlc hxs u hu
  · exact LitBelow.mono (hlimbs hop) hw

theorem val_mem_map {vs : List RVal} {v : RVal} (h : PVal.val v ∈ vs.map PVal.val) : v ∈ vs := by
  obtain ⟨w, hw, e⟩ := List.mem_map.mp h
  cases e
  exact hw

theorem asArr_mem {H : Heap true} {vs : List RVal} {a : RVal} {qs : List PVal} {u : RVal}
    (ha : a ∈ vs) (hq : PVal.asArr H (.val a) = some qs) (hu : PVal.val u ∈ qs) :
    ∃ a ∈ vs, ∃ xs, RVal.asArr H a = some xs ∧ u ∈ xs := by
  simp only [PVal.asArr, Option.map_eq_some_iff] at hq
  obtain ⟨xs, hxs, rfl⟩ := hq
  exact ⟨a, ha, xs, hxs, val_mem_map hu⟩

theorem asList_mem {H : Heap true} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {vs : List RVal}
    {l : RVal} {qs : List PVal} {u : RVal} (hl : l ∈ vs)
    (hq : (Own.pmodel H lc).asList (.val l) = some qs) (hu : PVal.val u ∈ qs) :
    ∃ l ∈ vs, ∃ nilC consC xs, lc = some (nilC, consC) ∧ RVal.asList nilC consC H l = some xs ∧
      u ∈ xs := by
  cases lc with
  | none => simp [Own.pmodel] at hq
  | some p =>
    obtain ⟨nilC, consC⟩ := p
    simp only [Own.pmodel, PVal.asList, Option.map_eq_some_iff] at hq
    obtain ⟨xs, hxs, rfl⟩ := hq
    exact ⟨l, hl, nilC, consC, xs, rfl, hxs, val_mem_map hu⟩

/-- **Every element of an array an operation builds has an `ElemSource`.** -/
theorem eval_arr_mem {H : Heap true} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    {op : Src.ArrOp} {vs : List RVal} {ps : List PVal}
    (he : Src.ArrOp.eval (Own.pmodel H lc) op (vs.map .val) = .ok (.arr ps)) {u : RVal}
    (hu : PVal.val u ∈ ps) : ElemSource H lc op vs u := by
  cases op <;> rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, rest⟩⟩⟩⟩⟩⟩ <;>
    try (simp [Src.ArrOp.eval] at he; done)
  all_goals simp only [List.map, Src.ArrOp.eval] at he
  case empty.cons.nil =>
    split at he
    · simp only [Own.pmodel, Result.ok.injEq, PVal.arr.injEq] at he
      subst he
      simp at hu
    · cases he
  case replicate.cons.cons.nil =>
    split at he
    · simp only [Own.pmodel, Result.ok.injEq, PVal.arr.injEq] at he
      subst he
      cases List.eq_of_mem_replicate hu
      exact Or.inl (by simp [storedArgs])
    · cases he
  case size.cons.nil =>
    split at he
    · simp [Own.pmodel] at he
    · cases he
  case get.cons.cons.nil =>
    split at he
    · next qs n hq _ =>
      split at he
      · next x hx =>
        simp only [Result.ok.injEq] at he
        subst he
        simp only [Own.pmodel, PVal.asArr, Option.map_eq_some_iff] at hq
        obtain ⟨xs, _, rfl⟩ := hq
        have := List.mem_of_getElem? hx
        simp at this
      · cases he
    · cases he
  case set.cons.cons.cons.nil =>
    split at he
    · next qs n hq _ =>
      split at he
      · simp only [Own.pmodel, Result.ok.injEq, PVal.arr.injEq] at he
        subst he
        rcases List.mem_or_eq_of_mem_set hu with h | h
        · exact Or.inr (Or.inl (asArr_mem (by simp) hq h))
        · cases h
          exact Or.inl (by simp [storedArgs])
      · cases he
    · cases he
  case push.cons.cons.nil =>
    split at he
    · next qs hq =>
      simp only [Own.pmodel, Result.ok.injEq, PVal.arr.injEq] at he
      subst he
      rcases List.mem_append.mp hu with h | h
      · exact Or.inr (Or.inl (asArr_mem (by simp) hq h))
      · simp only [List.mem_singleton, PVal.val.injEq] at h
        subst h
        exact Or.inl (by simp [storedArgs])
    · cases he
  case pop.cons.nil =>
    split at he
    · next qs hq =>
      simp only [Own.pmodel, Result.ok.injEq, PVal.arr.injEq] at he
      subst he
      exact Or.inr (Or.inl (asArr_mem (by simp) hq (List.dropLast_subset _ hu)))
    · cases he
  case append.cons.cons.nil =>
    split at he
    · next qs rs hq hr =>
      simp only [Own.pmodel, Result.ok.injEq, PVal.arr.injEq] at he
      subst he
      rcases List.mem_append.mp hu with h | h
      · exact Or.inr (Or.inl (asArr_mem (by simp) hq h))
      · exact Or.inr (Or.inl (asArr_mem (by simp) hr h))
    · cases he
  case extract.cons.cons.cons.nil =>
    split at he
    · next qs s t hq _ _ =>
      simp only [Own.pmodel, Result.ok.injEq, PVal.arr.injEq] at he
      subst he
      simp only [Src.ArraySpec.extractList] at hu
      exact Or.inr (Or.inl (asArr_mem (by simp) hq
        (List.mem_of_mem_drop (List.mem_of_mem_take hu))))
    · cases he
  case copySlice.cons.cons.cons.cons.cons.nil =>
    split at he
    · next qs so rs dOff len hq _ hr _ _ =>
      simp only [Own.pmodel, Result.ok.injEq, PVal.arr.injEq] at he
      subst he
      simp only [Src.ArraySpec.copySliceList, Src.ArraySpec.extractList, List.mem_append] at hu
      rcases hu with (h | h) | h
      · exact Or.inr (Or.inl (asArr_mem (by simp) hr
          (List.mem_of_mem_drop (List.mem_of_mem_take h))))
      · exact Or.inr (Or.inl (asArr_mem (by simp) hq
          (List.mem_of_mem_drop (List.mem_of_mem_take h))))
      · exact Or.inr (Or.inl (asArr_mem (by simp) hr
          (List.mem_of_mem_drop (List.mem_of_mem_take h))))
    · cases he
  case ofList.cons.nil =>
    split at he
    · next qs hq =>
      simp only [Own.pmodel, Result.ok.injEq, PVal.arr.injEq] at he
      subst he
      exact Or.inr (Or.inr (Or.inl (asList_mem (by simp) hq hu)))
    · cases he
  case toList.cons.nil =>
    split at he
    · cases lc <;> simp [Own.pmodel] at he
    · cases he
  case toLimbs.cons.nil =>
    split at he
    · next n _ =>
      simp only [Own.pmodel, Result.ok.injEq, PVal.arr.injEq] at he
      subst he
      obtain ⟨k, hk, e⟩ := List.mem_map.mp hu
      cases e
      exact Or.inr (Or.inr (Or.inr ⟨rfl, k, (NatRep.canonical_limbsOf n).1 k hk, rfl⟩))
    · cases he
  case ofLimbs.cons.nil =>
    split at he
    · split at he
      · simp [Own.pmodel] at he
      · cases he
    · cases he

/-! ## The cells an array operation leaves -/

/-- Every live cell of `H'` is live in `H` at the same location with the same body, or holds a
body satisfying `Q`. -/
def NewBodies (H H' : Heap true) (Q : Body → Prop) : Prop :=
  ∀ ℓ rc m b, H'.cell? ℓ = some (.live rc m b) → (∃ rc₀ m₀, H.cell? ℓ = some (.live rc₀ m₀ b)) ∨ Q b

theorem NewBodies.of_kept {H H' : Heap true} {Q : Body → Prop} (h : BodiesKept H H') :
    NewBodies H H' Q :=
  fun ℓ rc m b hc => Or.inl (h ℓ rc m b hc)

theorem NewBodies.refl (H : Heap true) (Q : Body → Prop) : NewBodies H H Q :=
  .of_kept (.refl H)

theorem NewBodies.trans {H₁ H₂ H₃ : Heap true} {Q : Body → Prop} (h₁ : NewBodies H₁ H₂ Q)
    (h₂ : NewBodies H₂ H₃ Q) : NewBodies H₁ H₃ Q := by
  intro ℓ rc m b hc
  rcases h₂ ℓ rc m b hc with ⟨rc₂, m₂, h⟩ | h
  · exact h₁ ℓ rc₂ m₂ b h
  · exact Or.inr h

theorem NewBodies.alloc (H : Heap true) {Q : Body → Prop} {b : Body} (hb : Q b)
    (pol : Own.AllocPol) : NewBodies H (H.alloc pol b).2 Q := by
  intro ℓ rc m b' hc
  simp only [Heap.alloc, Heap.cell?] at hc
  rcases Nat.lt_trichotomy ℓ H.cells.size with hl | rfl | hl
  · rw [Array.getElem?_push_lt hl] at hc
    refine Or.inl ⟨rc, m, ?_⟩
    simp only [Heap.cell?]
    rw [Array.getElem?_eq_getElem hl]
    exact hc
  · rw [Array.getElem?_push_size] at hc
    simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
    obtain ⟨_, _, rfl⟩ := hc
    exact Or.inr hb
  · have hn' : (H.cells.push (.live 1 pol.mode b)).size ≤ ℓ := by
      rw [Array.size_push]; omega
    rw [Array.getElem?_eq_none hn'] at hc
    cases hc

theorem NewBodies.reuseCell {H H' : Heap true} {Q : Body → Prop} {l : Nat} {b : Body} {r : RVal}
    (hb : Q b) (hr : Own.Rc.reuseCell H l b = some (r, H')) : NewBodies H H' Q := by
  unfold Own.Rc.reuseCell at hr
  split at hr
  · next hc =>
    have e : H' = (Heap.alloc .rc (Own.Rc.setCell H l .dead) b).2 := by
      simp only [Option.some.injEq] at hr; rw [hr]
    rw [e]
    exact (NewBodies.of_kept (setDead_kept (Own.Proof.cell?_some hc))).trans (.alloc _ hb .rc)
  · cases hr

private theorem ofOption_map_ok {o : Option (Heap true)} {a v : RVal} {H' : Heap true}
    (h : Result.ofOption (o.map (a, ·)) = .ok (v, H')) : o = some H' := by
  cases o <;> simp_all [Result.ofOption]

private theorem snd_of_eq {α β : Type} {p : α × β} {a : α} {b : β} (h : p = (a, b)) :
    b = p.2 := by
  rw [h]

theorem pvals_mem : ∀ {ps : List PVal} {us : List RVal}, pvals ps = some us →
    ∀ u ∈ us, PVal.val u ∈ ps
  | [], us, h => by simp only [pvals, Option.some.injEq] at h; subst h; simp
  | .val v :: ps, us, h => by
    simp only [pvals, Option.map_eq_some_iff] at h
    obtain ⟨us', h', rfl⟩ := h
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (pvals_mem h' u hu)
  | .arr _ :: _, _, h => by simp [pvals] at h
  | .list _ :: _, _, h => by simp [pvals] at h

/-- The bodies `evalArr` may add, for operation `op` on operands `vs` in heap `H`: an array cell
whose elements have an `ElemSource`, a natural's leaf cell (`ofLimbs`), or a `List.cons` cell
(`toList`). -/
def ArrNew (H : Heap true) (lc : Option (Fir.CtorInfo × Fir.CtorInfo)) (op : Src.ArrOp)
    (vs : List RVal) (b : Body) : Prop :=
  (∃ us, b = arrBody us ∧ ∀ u ∈ us, ElemSource H lc op vs u) ∨ (∃ n, b = Own.natBody n) ∨
    (∃ nilC consC, lc = some (nilC, consC) ∧ b.ctor = consC)

theorem placeNat_new {H : Heap true} {Q : Body → Prop} (hn : ∀ n, Q (Own.natBody n)) (n : Nat) :
    NewBodies H (placeNat H n).2 Q := by
  unfold IxCC.Own.Plain.placeNat
  by_cases h : n < Own.natCellMin
  · simp only [h, ↓reduceIte]
    exact .refl _ _
  · simp only [h, ↓reduceIte]
    exact .alloc _ (hn _) .rc

theorem placeVal_new {H : Heap true} {Q : Body → Prop} (hn : ∀ n, Q (Own.natBody n))
    (op : Src.ArrOp) (u : RVal) : NewBodies H (placeVal op u H).2 Q := by
  unfold placeVal
  split
  · exact placeNat_new hn _
  · exact .refl _ _

theorem allocListStep_new {consC : Fir.CtorInfo} {Q : Body → Prop}
    (hq : ∀ b : Body, b.ctor = consC → Q b) :
    ∀ {H H' : Heap true} {acc r : RVal} {xs : List RVal},
      allocListStep consC H acc xs = some (r, H') → NewBodies H H' Q
  | _, _, _, _, [], he => by
    simp only [allocListStep, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨_, rfl⟩ := he
    exact .refl _ _
  | H, _, _, _, x :: xs, he => by
    simp only [allocListStep] at he
    cases hi : Own.Rc.inc H x 1 with
    | none => simp [hi] at he
    | some H₁ =>
      simp only [hi] at he
      exact ((NewBodies.of_kept (changeCount_kept hi)).trans (.alloc _ (hq _ rfl) .rc)).trans
        (allocListStep_new hq he)

/-- **The cells an array operation leaves**: every live cell after `evalArr` is live before with
the same body, or a new body of `ArrNew`. -/
theorem evalArr_new {H H' : Heap true} {op : Src.ArrOp} {vs : List RVal}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {r : RVal}
    (he : evalArr H op vs lc = .ok (r, H')) : NewBodies H H' (ArrNew H lc op vs) := by
  unfold evalArr at he
  split at he
  · cases hd : Own.Rc.dropAll H (consumedVals (arrSig op).args vs) with
    | none => simp [hd, Result.ofOption] at he
    | some H₁ =>
      simp only [hd, Option.map_some, Result.ofOption, Result.ok.injEq] at he
      rw [snd_of_eq he]
      exact (NewBodies.of_kept (dropAll_kept _ _ hd)).trans
        (placeVal_new (fun n => Or.inr (Or.inl ⟨n, rfl⟩)) op _)
  · next ps hps =>
    split at he
    · next us hus =>
      have hq : ArrNew H lc op vs (arrBody us) :=
        Or.inl ⟨us, rfl, fun u hu => eval_arr_mem hps (pvals_mem hus u hu)⟩
      unfold placeArr at he
      split at he
      · exact .of_kept (dropAll_kept _ _ (ofOption_map_ok he))
      · split at he
        · unfold placeInPlace at he
          split at he
          · next hr =>
            exact (NewBodies.reuseCell hq hr).trans
              (.of_kept (dropAll_kept _ _ (ofOption_map_ok he)))
          · cases he
        · unfold placeCopy at he
          split at he
          · next hi =>
            exact ((NewBodies.of_kept (incList_kept hi)).trans (.alloc _ hq .rc)).trans
              (.of_kept (dropAll_kept _ _ (ofOption_map_ok he)))
          · cases he
    · cases he
  · next ps hps =>
    rcases lc with _ | ⟨nilC, consC⟩
    · simp only at he
      cases he
    · cases hp : pvals ps with
      | none => simp only [hp] at he; cases he
      | some us =>
        simp only [hp] at he
        cases hal : allocList nilC consC H us with
        | none => simp only [hal] at he; cases he
        | some p =>
          simp only [hal] at he
          exact (allocListStep_new (fun b hb => Or.inr (Or.inr ⟨nilC, consC, rfl, hb⟩)) hal).trans
            (.of_kept (dropAll_kept _ _ (ofOption_map_ok he)))
  · cases he
  · cases he
  · cases he
  · cases he

/-- **A `get` from an array whose elements are literals below `B` is one.** -/
theorem evalArr_get_lit {H H' : Heap true} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    {a v : RVal} {is : List RVal} {B : Nat}
    (ha : ∀ xs, RVal.asArr H a = some xs → ∀ x ∈ xs, LitBelow B x)
    (he : evalArr H .get (a :: is) lc = .ok (v, H')) : LitBelow B v := by
  unfold evalArr at he
  split at he
  · next u hu =>
    obtain ⟨a', i, qs, hargs, hq, hm⟩ := eval_get hu
    simp only [List.map_cons, List.cons.injEq] at hargs
    obtain ⟨rfl, _⟩ := hargs
    simp only [PVal.asArr, Option.map_eq_some_iff] at hq
    obtain ⟨xs, hxs, rfl⟩ := hq
    cases hd : Own.Rc.dropAll H (consumedVals (arrSig .get).args (a :: is)) with
    | none => simp [hd, Result.ofOption] at he
    | some H₁ =>
      simp only [hd, Option.map_some, Result.ofOption, Result.ok.injEq] at he
      rw [placeVal_of_ne (by decide)] at he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, _⟩ := he
      exact ha xs hxs u (val_mem_map hm)
  · next ps hps =>
    obtain ⟨a', i, qs, hargs, hq, hm⟩ := eval_get hps
    simp only [List.map_cons, List.cons.injEq] at hargs
    obtain ⟨rfl, _⟩ := hargs
    simp only [PVal.asArr, Option.map_eq_some_iff] at hq
    obtain ⟨xs, _, rfl⟩ := hq
    simp at hm
  · next ps hps =>
    obtain ⟨a', i, qs, hargs, hq, hm⟩ := eval_get hps
    simp only [List.map_cons, List.cons.injEq] at hargs
    obtain ⟨rfl, _⟩ := hargs
    simp only [PVal.asArr, Option.map_eq_some_iff] at hq
    obtain ⟨xs, _, rfl⟩ := hq
    simp at hm
  · cases he
  · cases he
  · cases he
  · cases he

theorem evalClone_new {H H' : Heap true} {l : Nat} {b : Body} {v : RVal} {Q : Body → Prop}
    (hb : Q b) (he : evalClone H l b = .ok (v, H')) : NewBodies H H' Q := by
  rw [evalClone_eq] at he
  cases hi : incList H b.fields with
  | none => simp [hi] at he
  | some H₁ =>
    simp only [hi] at he
    cases hd : Own.Rc.dropAll (H₁.alloc .rc b).2 [.loc l] with
    | none => simp [hd, Result.ofOption] at he
    | some H₃ =>
      simp only [hd, Option.map_some, Result.ofOption, Result.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ((NewBodies.of_kept (incList_kept hi)).trans (.alloc _ hb .rc)).trans
        (.of_kept (dropAll_kept _ _ hd))

/-- **The cells `ensureUnique` leaves**: every live cell after it is live before with the same
body, or a copy of the body of the cell `src` names. -/
theorem evalEnsureUnique_new {ρ : Own.Env} {H H' : Heap true} {src : Fir.Var} {v : RVal}
    (he : evalEnsureUnique ρ H src = .ok (v, H')) :
    NewBodies H H' fun b =>
      ∃ l rc m, ρ.get? src = some (.loc l) ∧ H.cell? l = some (.live rc m b) := by
  unfold evalEnsureUnique at he
  split at he
  · cases he
  · next l hl =>
    split at he
    · simp only [Result.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨_, rfl⟩ := he
      exact .refl _ _
    · next hc => exact evalClone_new ⟨l, _, _, hl, hc⟩ he
    · cases he
  · simp only [Result.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨_, rfl⟩ := he
    exact .refl _ _

/-! ## The PackedLits clause -/

/-- The bound of a packed element of width `w`. -/
def widthBound (w : X86.Width) : Nat := 2 ^ w.bits

theorem widthBound_le (w : X86.Width) : widthBound w ≤ 2 ^ 64 :=
  Nat.pow_le_pow_right (by decide) (by cases w <;> decide)

/-- Every field of `b` is a literal below `B`. -/
def BodyLits (B : Nat) (b : Body) : Prop := ∀ x ∈ b.fields, LitBelow B x

theorem bodyLits_arrBody {B : Nat} {us : List RVal} (h : ∀ u ∈ us, LitBelow B u) :
    BodyLits B (arrBody us) := h

/-- **The PackedLits clause** of a heap relation whose machine header gives the element kind
`kind ℓ` of the array cell at each location `ℓ`: a live cell of packed kind of width `w` holds
literals below `2 ^ w.bits`. -/
def PackedLits (kind : Nat → Option Rt.Rc.Array.ElemKind) (H : Heap true) : Prop :=
  ∀ ℓ w rc m b, kind ℓ = some (.packed w) → H.cell? ℓ = some (.live rc m b) →
    BodyLits (widthBound w) b

/-- `PackedLits` across a step whose new bodies satisfy `Q` (`NewBodies`): a surviving cell keeps
its kind, and a new cell of packed kind holds literals. -/
theorem PackedLits.step {kind kind' : Nat → Option Rt.Rc.Array.ElemKind} {H H' : Heap true}
    {Q : Body → Prop} (h : PackedLits kind H) (hn : NewBodies H H' Q)
    (hkind : ∀ ℓ w rc₀ m₀ b, kind' ℓ = some (.packed w) → H.cell? ℓ = some (.live rc₀ m₀ b) →
      kind ℓ = some (.packed w))
    (hnew : ∀ ℓ w rc m b, kind' ℓ = some (.packed w) → H'.cell? ℓ = some (.live rc m b) → Q b →
      BodyLits (widthBound w) b) :
    PackedLits kind' H' := by
  intro ℓ w rc m b hk hc
  rcases hn ℓ rc m b hc with ⟨rc₀, m₀, h₀⟩ | hq
  · exact h ℓ w rc₀ m₀ b (hkind ℓ w rc₀ m₀ b hk h₀) h₀
  · exact hnew ℓ w rc m b hk hc hq

/-- The elements of an array value in a `PackedLits` heap whose locations have packed kind of width
`w` are literals below `2 ^ w.bits`. -/
theorem PackedLits.asArr {kind : Nat → Option Rt.Rc.Array.ElemKind} {H : Heap true}
    (h : PackedLits kind H) {a : RVal} {w : X86.Width}
    (hk : ∀ ℓ, a = .loc ℓ → kind ℓ = some (.packed w)) :
    ∀ xs, RVal.asArr H a = some xs → ∀ x ∈ xs, LitBelow (widthBound w) x := by
  intro xs hxs x hx
  cases a with
  | loc ℓ =>
    rw [RVal.asArr_loc] at hxs
    cases hc : H.cell? ℓ with
    | none => simp [hc] at hxs
    | some c =>
      cases c with
      | dead => simp [hc] at hxs
      | live rc m b =>
        simp only [hc] at hxs
        split at hxs
        · cases hxs
          exact h ℓ w rc m b (hk ℓ rfl) hc x hx
        · cases hxs
  | ctor0 c =>
    simp only [RVal.asArr] at hxs
    split at hxs
    · cases hxs
      cases hx
    · cases hxs
  | lit _ => simp [RVal.asArr] at hxs
  | erased => simp [RVal.asArr] at hxs

/-- **`PackedGetWord` from `PackedLits`**: when the array operand of every `get` bound to a
word-defined register is a location of packed kind, the value read is a word. -/
theorem packedGetWord_of {P : Program} {L : Raw.ArrLayout} {W : WordDefs.WordDefs} {fr : Frame}
    {stk : List (Frame × Fir.Var)} {H : Heap true} {kind : Nat → Option Rt.Rc.Array.ElemKind}
    (hp : PackedLits kind H)
    (hk : ∀ x a is rest, fr.rest = .bind x (.fir (.prim (.arr .get) (a :: is))) :: rest →
      W.mem fr.fn x = true → (L.argArrKind fr.fn a).isBoxed = false →
      ∀ va, Own.evalArg fr.env a = some va → ∃ w, ∀ ℓ, va = .loc ℓ → kind ℓ = some (.packed w)) :
    WordLits.PackedGetWord P L W (.run fr stk H) := by
  intro x a is rest vs v H' hrest hx hb hvs he
  simp only [Own.evalArgs] at hvs
  split at hvs
  · next va vs' hva _ =>
    simp only [Option.some.injEq] at hvs
    subst hvs
    obtain ⟨w, hw⟩ := hk x a is rest hrest hx hb va hva
    exact (evalArr_get_lit (hp.asArr hw) he).mono (widthBound_le w)
  · cases hvs

/-! ## Values the gates certify -/

/-- **A value certified below `B ≤ 2 ^ 63` is a literal below `B`** in the big-`Nat` model: a
natural from `Own.natCellMin = 2 ^ 63` on is a leaf cell. -/
theorem litBelow_of_cert {cert : Fir.Shape.ShapeCert} {H : Heap true} {v : RVal} {w : Fir.Val}
    {σ : IxCC.Shape.Shape} {B : Nat} (hden : Own.Proof.Den H v w)
    (hv : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ w) (hle : σ.le (.natLt B) = true)
    (hB : B ≤ Own.natCellMin) : LitBelow B v := by
  obtain ⟨n, hn, _, h | ⟨hc, _⟩⟩ := Proof.Array.Cells.ValOk_of_den_natLt_cells hden hv hle
  · exact ⟨n, hn, h⟩
  · exact absurd (Nat.lt_of_lt_of_le hn hB) (Nat.not_lt.mpr hc)

/-- **A value `packedValueOk` admits is a word**: a word source is one
(`WordLits.wordArg_word` under `WordLits.FrameWL`), and a value certified below `2 ^ 63` is a
literal (`litBelow_of_cert`). -/
theorem packedValue_word {fs : Fir.Shape.FunShapes} {W : WordDefs.WordDefs} {f : Fir.FunId}
    {a : Fir.Arg} {v : RVal} (hok : WordDefs.packedValueOk fs W f a = true)
    (hword : WordDefs.wordArg W f a = true → IsWord v)
    (hcert : (Fir.Shape.argShape fs a).le (.natLt (2 ^ 63)) = true → LitBelow (2 ^ 63) v) :
    IsWord v := by
  simp only [WordDefs.packedValueOk, Bool.or_eq_true] at hok
  rcases hok with h | h
  · exact hword h
  · exact (hcert h).mono (Nat.pow_le_pow_right (by decide) (by decide))

/-! ## From the Fir check to the Cfg instructions -/

/-- An instruction binding an array operation passes `WordDefs.packedStoreOk` in `f`. -/
def StoreInstr (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs.WordDefs) (f : Fir.FunId)
    (i : Instr) : Prop :=
  ∀ x op as, i = .bind x (.fir (.prim (.arr op) as)) →
    WordDefs.packedStoreOk F L W f x op as = true

section skeleton
variable {F : Fir.Program} {L : Raw.ArrLayout} {W : WordDefs.WordDefs} {f : Fir.FunId}
  {limit : Nat} {ctors : List Lam.CtorInfo}

theorem markerInstr_store {x : Nat} (a : Own.Plain.Action) :
    StoreInstr F L W f (.bind x (markerRhs limit a)) := by
  intro _ _ _ e
  cases a <;> simp [markerRhs] at e

theorem callInstr_store {x g : Nat} {args : List Fir.Arg} :
    StoreInstr F L W f (.bind x (.fir (.call g args))) := by
  intro _ _ _ e
  simp at e

theorem immInstr_store {x : Nat} {r : Fir.Rhs} (h : WordDefs.StoreOk F L W f x r) :
    StoreInstr F L W f (.bind x (Own.immRhs r)) := by
  intro x' op as e
  simp only [Instr.bind.injEq] at e
  obtain ⟨rfl, e⟩ := e
  have hr : r = .prim (.arr op) as := by
    cases r <;> first
      | (simp [Own.immRhs] at e; done)
      | (simp only [Own.immRhs, Own.Rhs.fir.injEq] at e; exact e)
  subst hr
  exact h

mutual
theorem skeleton_store : ∀ (first : Nat) (c : Own.Plain.Code) (sb : Nat),
    WordDefs.PackedStoresOk F L W f (Own.Plain.eraseCode c) →
    BindsOk (StoreInstr F L W f) (skeleton limit first c ctors sb)
  | first, .act a k, sb, h => by
    simp only [Own.Plain.eraseCode] at h
    simp only [skeleton, BindsOk]
    exact ⟨markerInstr_store a, skeleton_store _ k sb h⟩
  | first, .bind x r k, sb, h => by
    simp only [Own.Plain.eraseCode] at h
    cases h with
    | bind hs hk =>
      simp only [skeleton, BindsOk]
      exact ⟨immInstr_store hs, skeleton_store _ k sb hk⟩
  | first, .reset s x ctor fields uniq k, sb, h => by
    simp only [Own.Plain.eraseCode] at h
    simp only [skeleton, BindsOk]
    exact ⟨callInstr_store, skeleton_store _ k sb h⟩
  | first, .reuse x s ctor args uniq k, sb, h => by
    simp only [Own.Plain.eraseCode] at h
    cases h with
    | bind _ hk =>
      simp only [skeleton, BindsOk]
      exact ⟨callInstr_store, skeleton_store _ k sb hk⟩
  | first, .dropSlot s k, sb, h => by
    simp only [Own.Plain.eraseCode] at h
    simp only [skeleton, BindsOk]
    exact ⟨markerInstr_store _, skeleton_store _ k sb h⟩
  | first, .ensureUnique dst src k, sb, h => by
    simp only [Own.Plain.eraseCode] at h
    cases h with
    | bind _ hk =>
      simp only [skeleton, BindsOk]
      exact ⟨callInstr_store, skeleton_store _ k sb hk⟩
  | first, .jp j ps captured rec b k, sb, h => by
    simp only [Own.Plain.eraseCode] at h
    cases h with
    | jp hb hk =>
      simp only [skeleton, BindsOk]
      exact ⟨skeleton_store _ b sb hb, skeleton_store _ k sb hk⟩
  | first, .case x alts d, sb, h => by
    simp only [Own.Plain.eraseCode] at h
    cases h with
    | case ha hd =>
      simp only [skeleton, BindsOk]
      exact ⟨skeletonAlts_store _ alts sb ha, skeletonOpt_store _ d sb hd⟩
  | _, .jmp _ _, _, _ => by simp only [skeleton, BindsOk]
  | _, .ret _, _, _ => by simp only [skeleton, BindsOk]
  | _, .tcall _ _, _, _ => by simp only [skeleton, BindsOk]
  | _, .trap, _, _ => by simp only [skeleton, BindsOk]

theorem skeletonAlts_store : ∀ (first : Nat) (alts : List Own.Plain.Alt) (sb : Nat),
    (∀ a ∈ Own.Plain.eraseAlts alts, WordDefs.PackedStoresOk F L W f a.body) →
    AltsOk (StoreInstr F L W f) (skeletonAlts limit first alts ctors sb)
  | _, [], _, _ => by simp only [skeletonAlts, AltsOk]
  | first, .mk key b :: rest, sb, h => by
    simp only [Own.Plain.eraseAlts] at h
    simp only [skeletonAlts, AltsOk]
    exact ⟨skeleton_store _ b sb (h _ List.mem_cons_self),
      skeletonAlts_store _ rest sb fun a ha => h a (List.mem_cons_of_mem _ ha)⟩

theorem skeletonOpt_store : ∀ (first : Nat) (d : Option Own.Plain.Code) (sb : Nat),
    (∀ c, Own.Plain.eraseOpt d = some c → WordDefs.PackedStoresOk F L W f c) →
    OptOk (StoreInstr F L W f) (skeletonOpt limit first d ctors sb)
  | _, none, _, _ => by simp only [skeletonOpt, OptOk]
  | first, some c, sb, h => by
    simp only [skeletonOpt, OptOk]
    exact skeleton_store _ c sb (h _ rfl)
end

end skeleton

/-- **The packed-store check reaches the gated Cfg program**: under the big-`Nat` scoped gate, a
`WordDefs.checkPackedStores` pass on the source makes every array-operation instruction of every
function of `P` pass `WordDefs.packedStoreOk`. The gate's ownership check erases each Own body to
its source body (`eraseCode`), and `generate` lowers that Own body's skeleton, whose
array-operation bindings are the source's. -/
theorem packedStores_cfg {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {L : Raw.ArrLayout}
    {W : WordDefs.WordDefs} (h : checkScopedProgramN true F bodies P borrows uniqs = true)
    (hs : WordDefs.checkPackedStores F L W = true) :
    ∀ f fd, P.base.fun? f = some fd → ∀ b ∈ fd.blocks, ∀ i ∈ b.body, StoreInstr F L W f i := by
  have hgen := checkScopedProgramN_generate h
  have hbodies :=
    (checkOwnedJ_parts (checkProgramN_parts (checkScopedProgramN_parts h).1).1).2.2.1
  intro f cfd hf b hb i hi
  have hlt : f < F.size := by
    rcases Nat.lt_or_ge f F.size with hlt | hge
    · exact hlt
    · rw [(generate_reserved_absent hgen hge).1] at hf; cases hf
  obtain ⟨fd', _, hf', _, source, body, hsrc, hbody, rfl, _, _⟩ := generate_entry hgen hlt
  rw [hf] at hf'
  cases hf'
  obtain ⟨body', hb', herase, _⟩ := hbodies f source hlt hsrc
  rw [hbody] at hb'
  cases hb'
  have hps := WordDefs.checkPackedStores_sound hs f source hsrc
  rw [← herase] at hps
  exact function_ok f _ (skeleton_store _ body _ hps) b hb i hi

end IxCC.Cfg.Rc.NatCells.PackedLits
