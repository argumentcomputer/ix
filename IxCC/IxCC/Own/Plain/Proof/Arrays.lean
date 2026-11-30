import IxCC.Own.Plain.Proof.ShapeOps
import IxCC.Sem.ValModel

/-! # Array primitives under reference counting: what a run is made of

Facts about `Own.Plain.evalArr` that need no ownership invariant: where the values a primitive
computes come from (`eval_origin`: an element of a computed array is an argument the primitive
consumes or an element of an argument array; a computed value is an immediate or `get`'s
element of its array), the run's pieces (`evalArr_val`, `evalArr_arr`, `placeArr_inPlace`,
`placeArr_copy`), the outcomes (`evalArr_outcome`: a value, a trap, or stuck; never a timeout
or a resource failure), and the heap shape it keeps (`evalArr_shape`, the array case of
`rhs_shape`). -/

set_option autoImplicit false

namespace IxCC.Own.Plain

open Rc
open IxCC.Sem (Result)

theorem pmodel_asArr_val {H : Heap} {a : RVal} {xs : List PVal}
    (h : (Own.pmodel H).asArr (.val a) = some xs) :
    ∃ fs, a.asArr H = some fs ∧ xs = fs.map .val := by
  simp only [Own.pmodel, Own.PVal.asArr, Option.map_eq_some_iff] at h
  obtain ⟨fs, hfs, rfl⟩ := h
  exact ⟨fs, hfs, rfl⟩

theorem pvals_eq : ∀ {ps : List PVal} {us : List RVal}, pvals ps = some us → ps = us.map .val
  | [], us, h => by simp only [pvals, Option.some.injEq] at h; subst h; rfl
  | .val v :: ps, us, h => by
    simp only [pvals, Option.map_eq_some_iff] at h
    obtain ⟨us', h', rfl⟩ := h
    rw [pvals_eq h']; rfl
  | .arr _ :: _, _, h => by simp [pvals] at h

theorem pvals_map (us : List RVal) : pvals (us.map .val) = some us := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [pvals, ih]

theorem pvals_of_vals : ∀ {ps : List PVal}, (∀ x, x ∈ ps → ∃ u, x = .val u) →
    ∃ us : List RVal, ps = us.map .val
  | [], _ => ⟨[], rfl⟩
  | x :: ps, h => by
    obtain ⟨u, rfl⟩ := h x List.mem_cons_self
    obtain ⟨us, rfl⟩ := pvals_of_vals (ps := ps) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact ⟨u :: us, rfl⟩

theorem mem_consumedVals : ∀ {uses : List ArgUse} {vs : List RVal} {u : RVal},
    u ∈ consumedVals uses vs → u ∈ vs
  | .consume :: us, v :: vs, u, h => by
    simp only [consumedVals, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_consumedVals h)
  | .read :: us, _ :: vs, _, h =>
    List.mem_cons_of_mem _ (mem_consumedVals (uses := us) (by simpa [consumedVals] using h))
  | .imm :: us, _ :: vs, _, h =>
    List.mem_cons_of_mem _ (mem_consumedVals (uses := us) (by simpa [consumedVals] using h))
  | [], _, _, h => by simp [consumedVals] at h
  | _ :: _, [], _, h => by simp [consumedVals] at h

/-- Where an element of an array a primitive builds comes from: an argument it consumes, or an
element of an argument array. -/
def ElemOrigin (H : Heap) (op : Src.ArrOp) (vs : List RVal) (u : RVal) : Prop :=
  u ∈ consumedVals (arrSig op).args vs ∨ (∃ a, a ∈ vs ∧ ∃ fs, a.asArr H = some fs ∧ u ∈ fs) ∨
    ∃ n, u = .lit (.nat n)

/-- What an array primitive computes: a value (`size`'s `Nat`, `toList`'s `□` or `get`'s element
of its array, the primitive consuming nothing; or `ofLimbs`'s `Nat`, its array consumed) or an array
(the signature's result is a fresh unique cell) of argument values the primitive consumes,
elements of argument arrays and literals (`toLimbs`'s limbs). -/
def ResultOrigin (H : Heap) (op : Src.ArrOp) (vs : List RVal) : PVal → Prop
  | .val u =>
      (consumedVals (arrSig op).args vs = [] ∧
        ((op = .size ∧ ∃ n, u = .lit (.nat n)) ∨ (op = .toList ∧ u = .erased) ∨
         (op = .get ∧ ∃ a, a ∈ vs ∧ ∃ fs, a.asArr H = some fs ∧ u ∈ fs))) ∨
      (op = .ofLimbs ∧ ∃ n, u = .lit (.nat n))
  | .arr ps => (arrSig op).result = .fresh true ∧
      ∀ x, x ∈ ps → ∃ u, x = .val u ∧ ElemOrigin H op vs u

private theorem fromArr {H : Heap} {op : Src.ArrOp} {vs : List RVal} {a : RVal} (ha : a ∈ vs)
    {xs : List PVal} (hxs : (Own.pmodel H).asArr (.val a) = some xs) {x : PVal} (hx : x ∈ xs) :
    ∃ u, x = .val u ∧ ElemOrigin H op vs u := by
  obtain ⟨fs, hfs, rfl⟩ := pmodel_asArr_val hxs
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  exact ⟨u, rfl, Or.inr (Or.inl ⟨a, ha, fs, hfs, hu⟩)⟩

private theorem fromArrElem {H : Heap} {a : RVal} {xs : List PVal}
    (hxs : (Own.pmodel H).asArr (.val a) = some xs) {x : PVal} (hx : x ∈ xs) :
    ∃ u, x = .val u ∧ ∃ fs, a.asArr H = some fs ∧ u ∈ fs := by
  obtain ⟨fs, hfs, rfl⟩ := pmodel_asArr_val hxs
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  exact ⟨u, rfl, fs, hfs, hu⟩

/-- **Where a computed value comes from** (by the operation's definition). -/
theorem eval_origin {H : Heap} {op : Src.ArrOp} {vs : List RVal} {p : PVal}
    (h : op.eval (Own.pmodel H) (vs.map .val) = .ok p) : ResultOrigin H op vs p := by
  cases op with
  | empty =>
    match vs, h with
    | [c], h =>
      simp only [List.map, Src.ArrOp.eval] at h
      split at h
      · simp only [Result.ok.injEq] at h; subst h
        refine And.intro rfl (fun x hx => ?_); simp at hx
      · cases h
    | [], h | _ :: _ :: _, h => simp [Src.ArrOp.eval] at h
  | replicate =>
    match vs, h with
    | [n, v], h =>
      simp only [List.map, Src.ArrOp.eval] at h
      split at h
      · simp only [Result.ok.injEq] at h; subst h
        refine And.intro rfl (fun x hx => ?_)
        have := List.eq_of_mem_replicate hx; subst this
        exact ⟨v, rfl, Or.inl (by simp [consumedVals, arrSig])⟩
      · cases h
    | [], h | [_], h | _ :: _ :: _ :: _, h => simp [Src.ArrOp.eval] at h
  | size =>
    match vs, h with
    | [a], h =>
      simp only [List.map, Src.ArrOp.eval] at h
      split at h
      · simp only [Result.ok.injEq] at h; subst h
        exact Or.inl ⟨by simp [consumedVals, arrSig], Or.inl ⟨rfl, _, rfl⟩⟩
      · cases h
    | [], h | _ :: _ :: _, h => simp [Src.ArrOp.eval] at h
  | get =>
    match vs, h with
    | [a, i], h =>
      simp only [List.map, Src.ArrOp.eval] at h
      split at h
      · next xs n hxs _ =>
        split at h
        · next x hx =>
          simp only [Result.ok.injEq] at h; subst h
          obtain ⟨u, rfl, fs, hfs, hu⟩ := fromArrElem hxs (List.mem_of_getElem? hx)
          exact Or.inl ⟨by simp [consumedVals, arrSig],
            Or.inr (Or.inr ⟨rfl, a, by simp, fs, hfs, hu⟩)⟩
        · cases h
      · cases h
    | [], h | [_], h | _ :: _ :: _ :: _, h => simp [Src.ArrOp.eval] at h
  | set =>
    match vs, h with
    | [a, i, v], h =>
      simp only [List.map, Src.ArrOp.eval] at h
      split at h
      · next xs n hxs _ =>
        split at h
        · simp only [Result.ok.injEq] at h; subst h
          refine And.intro rfl (fun x hx => ?_)
          rcases List.mem_or_eq_of_mem_set hx with hx | rfl
          · exact fromArr (by simp) hxs hx
          · exact ⟨v, rfl, Or.inl (by simp [consumedVals, arrSig])⟩
        · cases h
      · cases h
    | [], h | [_], h | [_, _], h | _ :: _ :: _ :: _ :: _, h => simp [Src.ArrOp.eval] at h
  | push =>
    match vs, h with
    | [a, v], h =>
      simp only [List.map, Src.ArrOp.eval] at h
      split at h
      · next xs hxs =>
        simp only [Result.ok.injEq] at h; subst h
        refine And.intro rfl (fun x hx => ?_)
        rcases List.mem_append.mp hx with hx | hx
        · exact fromArr (by simp) hxs hx
        · simp only [List.mem_singleton] at hx; subst hx
          exact ⟨v, rfl, Or.inl (by simp [consumedVals, arrSig])⟩
      · cases h
    | [], h | [_], h | _ :: _ :: _ :: _, h => simp [Src.ArrOp.eval] at h
  | pop =>
    match vs, h with
    | [a], h =>
      simp only [List.map, Src.ArrOp.eval] at h
      split at h
      · next xs hxs =>
        simp only [Result.ok.injEq] at h; subst h
        refine And.intro rfl (fun x hx => ?_)
        exact fromArr (by simp) hxs (List.dropLast_subset _ hx)
      · cases h
    | [], h | _ :: _ :: _, h => simp [Src.ArrOp.eval] at h
  | append =>
    match vs, h with
    | [a, b], h =>
      simp only [List.map, Src.ArrOp.eval] at h
      split at h
      · next xs ys hxs hys =>
        simp only [Result.ok.injEq] at h; subst h
        refine And.intro rfl (fun x hx => ?_)
        rcases List.mem_append.mp hx with hx | hx
        · exact fromArr (by simp) hxs hx
        · exact fromArr (by simp) hys hx
      · cases h
    | [], h | [_], h | _ :: _ :: _ :: _, h => simp [Src.ArrOp.eval] at h
  | extract =>
    match vs, h with
    | [a, s, t], h =>
      simp only [List.map, Src.ArrOp.eval] at h
      split at h
      · next xs _ _ hxs _ _ =>
        simp only [Result.ok.injEq] at h; subst h
        refine And.intro rfl (fun x hx => ?_)
        simp only [Src.ArraySpec.extractList] at hx
        exact fromArr (by simp) hxs (List.mem_of_mem_drop (List.mem_of_mem_take hx))
      · cases h
    | [], h | [_], h | [_, _], h | _ :: _ :: _ :: _ :: _, h => simp [Src.ArrOp.eval] at h
  | copySlice =>
    match vs, h with
    | [src, so, dst, d, n], h =>
      simp only [List.map, Src.ArrOp.eval] at h
      split at h
      · next xs _ ys _ _ hxs _ hys _ _ =>
        simp only [Result.ok.injEq] at h; subst h
        refine And.intro rfl (fun x hx => ?_)
        simp only [Src.ArraySpec.copySliceList, Src.ArraySpec.extractList,
          List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · exact fromArr (by simp) hys (List.mem_of_mem_drop (List.mem_of_mem_take hx))
        · exact fromArr (by simp) hxs (List.mem_of_mem_drop (List.mem_of_mem_take hx))
        · exact fromArr (by simp) hys (List.mem_of_mem_drop (List.mem_of_mem_take hx))
      · cases h
    | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h
    | _ :: _ :: _ :: _ :: _ :: _ :: _, h => simp [Src.ArrOp.eval] at h
  | ofList =>
    match vs, h with
    | [l], h => simp [Src.ArrOp.eval, Own.pmodel] at h
    | [], h | _ :: _ :: _, h => simp [Src.ArrOp.eval] at h
  | toList =>
    match vs, h with
    | [a], h =>
      simp only [List.map, Src.ArrOp.eval] at h
      split at h
      · simp only [Result.ok.injEq, Own.pmodel] at h; subst h
        exact Or.inl ⟨by simp [consumedVals, arrSig], Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · cases h
    | [], h | _ :: _ :: _, h => simp [Src.ArrOp.eval] at h
  | toLimbs =>
    match vs, h with
    | [a], h =>
      simp only [List.map, Src.ArrOp.eval] at h
      split at h
      · simp only [Result.ok.injEq] at h; subst h
        refine And.intro rfl (fun x hx => ?_)
        obtain ⟨l, -, rfl⟩ := List.mem_map.mp hx
        exact ⟨.lit (.nat l), rfl, Or.inr (Or.inr ⟨l, rfl⟩)⟩
      · cases h
    | [], h | _ :: _ :: _, h => simp [Src.ArrOp.eval] at h
  | ofLimbs =>
    match vs, h with
    | [a], h =>
      simp only [List.map, Src.ArrOp.eval] at h
      split at h
      · split at h
        · simp only [Result.ok.injEq] at h; subst h
          exact Or.inr ⟨rfl, _, rfl⟩
        · cases h
      · cases h
    | [], h | _ :: _ :: _, h => simp [Src.ArrOp.eval] at h

/-- A computed array holds values: its elements as heap values, with their origin. -/
theorem eval_arr_vals {H : Heap} {op : Src.ArrOp} {vs : List RVal} {ps : List PVal}
    (h : op.eval (Own.pmodel H) (vs.map .val) = .ok (.arr ps)) :
    ∃ us : List RVal, ps = us.map .val ∧ ∀ u, u ∈ us → ElemOrigin H op vs u := by
  obtain ⟨_, ho⟩ : ResultOrigin H op vs (.arr ps) := eval_origin h
  obtain ⟨us, rfl⟩ := pvals_of_vals (fun x hx => by
    obtain ⟨u, hu, _⟩ := ho x hx
    exact ⟨u, hu⟩)
  refine ⟨us, rfl, fun u hu => ?_⟩
  obtain ⟨u', hu', ho'⟩ := ho (.val u) (List.mem_map_of_mem hu)
  cases hu'
  exact ho'

/-! ## The run, piece by piece -/

theorem evalArr_val {H : Heap} {op : Src.ArrOp} {vs : List RVal} {u : RVal}
    (he : op.eval (Own.pmodel H) (vs.map .val) = .ok (.val u)) :
    evalArr H op vs =
      Result.ofOption ((Rc.dropAll H (consumedVals (arrSig op).args vs)).map (placeVal · op u)) := by
  unfold evalArr; rw [he]

theorem evalArr_arr {H : Heap} {op : Src.ArrOp} {vs us : List RVal}
    (he : op.eval (Own.pmodel H) (vs.map .val) = .ok (.arr (us.map .val))) :
    evalArr H op vs = placeArr H op vs us := by
  unfold evalArr; rw [he]; simp only [pvals_map]

/-- A trap of the operation is a trap of the primitive. -/
theorem evalArr_of_trap {H : Heap} {op : Src.ArrOp} {vs : List RVal}
    (h : op.eval (Own.pmodel H) (vs.map .val) = .trap) : evalArr H op vs = .trap := by
  unfold evalArr; rw [h]

theorem placeArr_nil (H : Heap) (op : Src.ArrOp) (vs : List RVal) :
    placeArr H op vs [] =
      Result.ofOption ((Rc.dropAll H (consumedVals (arrSig op).args vs)).map
        (.ctor0 (Fir.arrInfo 0), ·)) := rfl

theorem placeArr_inPlace {H : Heap} {op : Src.ArrOp} {vs : List RVal} {u : RVal}
    {us removed : List RVal} {l : Nat} (hin : inPlace H op vs = some (l, removed)) :
    placeArr H op vs (u :: us) = placeInPlace H (u :: us) l removed := by
  simp only [placeArr, hin]

theorem placeArr_copy {H : Heap} {op : Src.ArrOp} {vs : List RVal} {u : RVal}
    {us : List RVal} (hin : inPlace H op vs = none) :
    placeArr H op vs (u :: us) = placeCopy H op vs (u :: us) := by
  simp only [placeArr, hin]

/-! ## Outcomes -/

theorem ofOption_outcome {α : Type} (o : Option α) :
    Result.ofOption o = .stuck ∨ ∃ a, Result.ofOption o = .ok a := by
  cases o with
  | none => exact Or.inl rfl
  | some a => exact Or.inr ⟨a, rfl⟩

theorem placeInPlace_outcome (H : Heap) (us : List RVal) (l : Nat) (removed : List RVal) :
    placeInPlace H us l removed = .stuck ∨ ∃ p, placeInPlace H us l removed = .ok p := by
  unfold placeInPlace
  cases Rc.reuseCell H l (arrBody us) with
  | none => exact Or.inl rfl
  | some pr =>
    obtain ⟨r, H₁⟩ := pr
    exact ofOption_outcome _

theorem placeCopy_outcome (H : Heap) (op : Src.ArrOp) (vs us : List RVal) :
    placeCopy H op vs us = .stuck ∨ ∃ p, placeCopy H op vs us = .ok p := by
  unfold placeCopy
  cases incList H us with
  | none => exact Or.inl rfl
  | some H₁ => exact ofOption_outcome _

theorem placeArr_outcome (H : Heap) (op : Src.ArrOp) (vs us : List RVal) :
    placeArr H op vs us = .stuck ∨ ∃ p, placeArr H op vs us = .ok p := by
  cases us with
  | nil => exact ofOption_outcome _
  | cons u us =>
    cases hin : inPlace H op vs with
    | none => rw [placeArr_copy hin]; exact placeCopy_outcome H op vs _
    | some pr =>
      obtain ⟨l, removed⟩ := pr
      rw [placeArr_inPlace hin]; exact placeInPlace_outcome H _ l removed

/-- **An array primitive returns a value, traps, or is stuck.** -/
theorem evalArr_outcome (H : Heap) (op : Src.ArrOp) (vs : List RVal) :
    evalArr H op vs = .stuck ∨ evalArr H op vs = .trap ∨ ∃ p, evalArr H op vs = .ok p := by
  rcases Src.ArrOp.eval_cases (Own.pmodel H) op (vs.map .val) with ⟨p, hp⟩ | hp | hp
  · cases p with
    | val u =>
      rw [evalArr_val hp]
      rcases ofOption_outcome
          ((Rc.dropAll H (consumedVals (arrSig op).args vs)).map (placeVal · op u))
        with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    | arr ps =>
      obtain ⟨us, rfl, _⟩ := eval_arr_vals hp
      rw [evalArr_arr hp]
      rcases placeArr_outcome H op vs us with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl (evalArr_of_trap hp))
  · exact Or.inl (by unfold evalArr; rw [hp])

/-! ## Heap shape -/

theorem asArr_bounded {H : Heap} (hh : HeapOk H) {a : RVal} {fs : List RVal}
    (h : a.asArr H = some fs) : ValuesBounded H.size fs := by
  cases a with
  | loc l =>
    simp only [RVal.asArr] at h
    split at h
    · next rc m b hc =>
      split at h
      · simp only [Option.some.injEq] at h; subst h
        intro v hv
        cases v with
        | loc k => exact Nat.lt_trans ((hh l rc m b hc).2.2.2.2 k hv) (Proof.cell?_some hc)
        | _ => trivial
      · cases h
    · cases h
  | ctor0 c =>
    simp only [RVal.asArr] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; intro v hv; cases hv
    · cases h
  | lit _ | erased => simp [RVal.asArr] at h

theorem elemOrigin_bounded {H : Heap} (hh : HeapOk H) {op : Src.ArrOp} {vs : List RVal}
    (hvs : ValuesBounded H.size vs) {u : RVal} (h : ElemOrigin H op vs u) : Bounded H.size u := by
  rcases h with hc | ⟨a, _, fs, hfs, hu⟩ | ⟨_, rfl⟩
  · exact hvs u (mem_consumedVals hc)
  · exact asArr_bounded hh hfs u hu
  · trivial

theorem arrInfo_arity (n : Nat) : (Fir.arrInfo n).arity = n := by
  simp [Fir.CtorInfo.arity, Fir.arrInfo]

theorem arrBody_ok {n : Nat} {u : RVal} {us : List RVal} (hus : ValuesBounded n (u :: us)) :
    BodyOk n (arrBody (u :: us)) :=
  ⟨by simp [arrBody, arrInfo_arity], by simp [arrBody, arrInfo_arity],
    fun k hk => hus (.loc k) hk⟩

/-- A natural placed by `placeNat` keeps the heap's shape: a literal, or a fresh leaf cell of one
literal field. -/
theorem placeNat_shape {H H' : Heap} {n : Nat} {v : RVal} (hh : HeapOk H)
    (hop : placeNat H n = (v, H')) : HeapOk H' ∧ H.size ≤ H'.size ∧ Bounded H'.size v := by
  unfold placeNat at hop
  by_cases hlt : n < natCellMin
  · simp only [hlt, ↓reduceIte, Prod.mk.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    exact ⟨hh, Nat.le_refl _, trivial⟩
  · simp only [hlt, ↓reduceIte] at hop
    have hbody : BodyOk H.size (natBody n) :=
      ⟨rfl, by simp [natBody, natInfo, Fir.CtorInfo.arity], fun l hm => by simp [natBody] at hm⟩
    have hshape := heapOk_alloc hh hbody
    cases hop
    exact ⟨hshape, by simp [Heap.size], by simp [Heap.size, Bounded]⟩

/-- **The heap shape an array primitive keeps**: the array case of `rhs_shape`. -/
theorem evalArr_shape {H H' : Heap} {op : Src.ArrOp} {vs : List RVal} {v : RVal}
    (hh : HeapOk H) (hvs : ValuesBounded H.size vs) (hop : evalArr H op vs = .ok (v, H')) :
    HeapOk H' ∧ H.size ≤ H'.size ∧ Bounded H'.size v := by
  rcases Src.ArrOp.eval_cases (Own.pmodel H) op (vs.map .val) with ⟨p, he⟩ | he | he
  · cases p with
    | val u =>
      rw [evalArr_val he] at hop
      rcases (eval_origin he : ResultOrigin H op vs (.val u)) with ⟨hnil, hu⟩ | ⟨rfl, n, rfl⟩
      · rw [hnil] at hop
        have hd : Rc.dropAll H [] = some H := by simp [Rc.dropAll]
        simp only [hd, Option.map_some, Result.ofOption, Result.ok.injEq] at hop
        rcases hu with ⟨rfl, n, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, a, _, fs, hfs, hmem⟩
        · simp only [placeVal, Prod.mk.injEq] at hop
          obtain ⟨rfl, rfl⟩ := hop
          exact ⟨hh, Nat.le_refl _, trivial⟩
        · simp only [placeVal, Prod.mk.injEq] at hop
          obtain ⟨rfl, rfl⟩ := hop
          exact ⟨hh, Nat.le_refl _, trivial⟩
        · simp only [placeVal, Prod.mk.injEq] at hop
          obtain ⟨rfl, rfl⟩ := hop
          exact ⟨hh, Nat.le_refl _, asArr_bounded hh hfs _ hmem⟩
      · -- `ofLimbs`: its array released, then the natural placed
        cases hd : Rc.dropAll H (consumedVals (arrSig .ofLimbs).args vs) with
        | none => simp [hd, Result.ofOption] at hop
        | some H₁ =>
          simp only [hd, Option.map_some, Result.ofOption, Result.ok.injEq, placeVal] at hop
          obtain ⟨hok, hsz⟩ := dropAll_shape H _ hh hd
          obtain ⟨hok', hle, hb⟩ := placeNat_shape hok hop
          exact ⟨hok', by omega, hb⟩
    | arr ps =>
      obtain ⟨us, rfl, hor⟩ := eval_arr_vals he
      rw [evalArr_arr he] at hop
      have hus : ValuesBounded H.size us := fun u hu => elemOrigin_bounded hh hvs (hor u hu)
      cases us with
      | nil =>
        rw [placeArr_nil] at hop
        cases hd : Rc.dropAll H (consumedVals (arrSig op).args vs) with
        | none => simp [hd, Result.ofOption] at hop
        | some H₁ =>
          simp only [hd, Option.map_some, Result.ofOption, Result.ok.injEq, Prod.mk.injEq] at hop
          obtain ⟨rfl, rfl⟩ := hop
          obtain ⟨hok, hsz⟩ := dropAll_shape H _ hh hd
          exact ⟨hok, Nat.le_of_eq hsz.symm, trivial⟩
      | cons u us =>
        cases hin : inPlace H op vs with
        | some pr =>
          obtain ⟨l, removed⟩ := pr
          rw [placeArr_inPlace hin] at hop
          unfold placeInPlace at hop
          cases hr : Rc.reuseCell H l (arrBody (u :: us)) with
          | none => simp [hr] at hop
          | some pr =>
            obtain ⟨r, H₁⟩ := pr
            simp only [hr] at hop
            cases hd : Rc.dropAll H₁ removed with
            | none => simp [hd, Result.ofOption] at hop
            | some H₂ =>
              simp only [hd, Option.map_some, Result.ofOption, Result.ok.injEq,
                Prod.mk.injEq] at hop
              obtain ⟨rfl, rfl⟩ := hop
              obtain ⟨hok₁, hsz₁, hb₁⟩ := reuseCell_shape hh (arrBody_ok hus) hr
              obtain ⟨hok₂, hsz₂⟩ := dropAll_shape H₁ removed hok₁ hd
              exact ⟨hok₂, by omega, by rw [hsz₂]; exact hb₁⟩
        | none =>
          rw [placeArr_copy hin] at hop
          unfold placeCopy at hop
          cases hi : incList H (u :: us) with
          | none => simp [hi] at hop
          | some H₁ =>
            simp only [hi] at hop
            obtain ⟨hok₁, hsz₁⟩ := incList_shape hh hi
            have hok₂ := heapOk_alloc hok₁
              (arrBody_ok (fun w hw => (hus w hw).mono (Nat.le_of_eq hsz₁.symm)))
            cases hd : Rc.dropAll (H₁.alloc .rc (arrBody (u :: us))).2
                (consumedVals (arrSig op).args vs) with
            | none => simp [hd, Result.ofOption] at hop
            | some H₃ =>
              simp only [hd, Option.map_some, Result.ofOption, Result.ok.injEq,
                Prod.mk.injEq] at hop
              obtain ⟨rfl, rfl⟩ := hop
              obtain ⟨hok₃, hsz₃⟩ := dropAll_shape _ _ hok₂ hd
              have hsz₂ := Proof.alloc_size .rc H₁ (arrBody (u :: us))
              refine ⟨hok₃, by omega, ?_⟩
              rw [hsz₃]
              simp [Heap.alloc, Heap.size, Bounded]
  · rw [evalArr_of_trap he] at hop; cases hop
  · unfold evalArr at hop; rw [he] at hop; cases hop

end IxCC.Own.Plain
