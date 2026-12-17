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

variable {nc : Bool}

open Rc
open IxCC.Sem (Result)

theorem pmodel_asArr_val {H : Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {a : RVal}
    {xs : List PVal} (h : (Own.pmodel H lc).asArr (.val a) = some xs) :
    ∃ fs, a.asArr H = some fs ∧ xs = fs.map .val := by
  simp only [Own.pmodel, Own.PVal.asArr, Option.map_eq_some_iff] at h
  obtain ⟨fs, hfs, rfl⟩ := h
  exact ⟨fs, hfs, rfl⟩

theorem pmodel_asList_val {H : Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {l : RVal}
    {xs : List PVal} (h : (Own.pmodel H lc).asList (.val l) = some xs) :
    ∃ nilC consC fs, lc = some (nilC, consC) ∧ l.asList nilC consC H = some fs ∧
      xs = fs.map .val := by
  cases hlc : lc with
  | none => simp [Own.pmodel, hlc] at h
  | some nc =>
    obtain ⟨nilC, consC⟩ := nc
    simp only [Own.pmodel, hlc, Own.PVal.asList, Option.map_eq_some_iff] at h
    obtain ⟨fs, hfs, rfl⟩ := h
    exact ⟨nilC, consC, fs, rfl, hfs, rfl⟩

theorem pvals_eq : ∀ {ps : List PVal} {us : List RVal}, pvals ps = some us → ps = us.map .val
  | [], us, h => by simp only [pvals, Option.some.injEq] at h; subst h; rfl
  | .val v :: ps, us, h => by
    simp only [pvals, Option.map_eq_some_iff] at h
    obtain ⟨us', h', rfl⟩ := h
    rw [pvals_eq h']; rfl
  | .arr _ :: _, _, h => by simp [pvals] at h
  | .list _ :: _, _, h => by simp [pvals] at h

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

/-- Where an element of an array or list a primitive builds comes from: an argument it consumes,
an element of an argument array, an element of a pinned argument boxed list, or a `Nat` literal
(`toLimbs`'s limbs). An argument array or list the element comes from is consumed unless the
signature says the result may share a read argument's cells (`shareRead`). -/
def ElemOrigin (H : Heap nc) (lc : Option (Fir.CtorInfo × Fir.CtorInfo)) (op : Src.ArrOp)
    (vs : List RVal) (u : RVal) : Prop :=
  u ∈ consumedVals (arrSig op).args vs ∨
  (∃ a, a ∈ vs ∧ (a ∈ consumedVals (arrSig op).args vs ∨ (arrSig op).shareRead = true) ∧
    ∃ fs, a.asArr H = some fs ∧ u ∈ fs) ∨
  (∃ nilC consC, lc = some (nilC, consC) ∧ ∃ l, l ∈ vs ∧
    (l ∈ consumedVals (arrSig op).args vs ∨ (arrSig op).shareRead = true) ∧
    ∃ fs, l.asList nilC consC H = some fs ∧ u ∈ fs) ∨
  (∃ n, u = .lit (.nat n))

/-- What an array primitive computes: a value (the primitive consumes nothing, and the value is
`size`'s `Nat`, `toList`'s `□` when unpinned, `get`'s element of its array, or `ofLimbs`'s
`Nat`), an array (the signature's result is a fresh unique cell), or a pinned boxed `List`
(`toList` when `lc` is pinned). -/
def ResultOrigin (H : Heap nc) (lc : Option (Fir.CtorInfo × Fir.CtorInfo)) (op : Src.ArrOp)
    (vs : List RVal) : PVal → Prop
  | .val u => consumedVals (arrSig op).args vs = [] ∧
      ((op = .size ∧ ∃ n, u = .lit (.nat n)) ∨ (op = .toList ∧ lc = none ∧ u = .erased) ∨
       (op = .get ∧ ∃ a, a ∈ vs ∧ ∃ fs, a.asArr H = some fs ∧ u ∈ fs) ∨
       (op = .ofLimbs ∧ ∃ n, u = .lit (.nat n)))
  | .arr ps => (arrSig op).result = .fresh true ∧
      ∀ x, x ∈ ps → ∃ u, x = .val u ∧ ElemOrigin H lc op vs u
  | .list ps => op = .toList ∧ lc.isSome = true ∧ consumedVals (arrSig op).args vs = [] ∧
      (arrSig op).result = .fresh false ∧
      ∀ x, x ∈ ps → ∃ u, x = .val u ∧ ElemOrigin H lc op vs u

private theorem fromArr {H : Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {op : Src.ArrOp}
    {vs : List RVal} {a : RVal} (ha : a ∈ vs)
    (hsrc : a ∈ consumedVals (arrSig op).args vs ∨ (arrSig op).shareRead = true)
    {xs : List PVal} (hxs : (Own.pmodel H lc).asArr (.val a) = some xs) {x : PVal} (hx : x ∈ xs) :
    ∃ u, x = .val u ∧ ElemOrigin H lc op vs u := by
  obtain ⟨fs, hfs, rfl⟩ := pmodel_asArr_val hxs
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  exact ⟨u, rfl, Or.inr (Or.inl ⟨a, ha, hsrc, fs, hfs, hu⟩)⟩

private theorem fromList {H : Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {op : Src.ArrOp}
    {vs : List RVal} {l : RVal} (hl : l ∈ vs)
    (hsrc : l ∈ consumedVals (arrSig op).args vs ∨ (arrSig op).shareRead = true)
    {xs : List PVal} (hxs : (Own.pmodel H lc).asList (.val l) = some xs) {x : PVal} (hx : x ∈ xs) :
    ∃ u, x = .val u ∧ ElemOrigin H lc op vs u := by
  obtain ⟨nilC, consC, fs, hlc, hfs, rfl⟩ := pmodel_asList_val hxs
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  exact ⟨u, rfl, Or.inr (Or.inr (Or.inl ⟨nilC, consC, hlc, l, hl, hsrc, fs, hfs, hu⟩))⟩

/-- **Where a computed value comes from** (by the operation's definition). -/
theorem eval_origin {H : Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {op : Src.ArrOp}
    {vs : List RVal} {p : PVal}
    (h : op.eval (Own.pmodel H lc) (vs.map .val) = .ok p) : ResultOrigin H lc op vs p := by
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
        exact ⟨by simp [consumedVals, arrSig], Or.inl ⟨rfl, _, rfl⟩⟩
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
          obtain ⟨fs, hfs, rfl⟩ := pmodel_asArr_val hxs
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hx)
          exact ⟨by simp [consumedVals, arrSig], Or.inr (Or.inr (Or.inl ⟨rfl, a, by simp, fs, hfs, hu⟩))⟩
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
          · exact fromArr (by simp) (by simp [consumedVals, arrSig]) hxs hx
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
        · exact fromArr (by simp) (by simp [consumedVals, arrSig]) hxs hx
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
        exact fromArr (by simp) (by simp [consumedVals, arrSig]) hxs (List.dropLast_subset _ hx)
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
        · exact fromArr (by simp) (by simp [consumedVals, arrSig]) hxs hx
        · exact fromArr (by simp) (by simp [consumedVals, arrSig]) hys hx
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
        exact fromArr (by simp) (Or.inr rfl) hxs (List.mem_of_mem_drop (List.mem_of_mem_take hx))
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
        · exact fromArr (by simp) (Or.inr rfl) hys (List.mem_of_mem_drop (List.mem_of_mem_take hx))
        · exact fromArr (by simp) (Or.inr rfl) hxs (List.mem_of_mem_drop (List.mem_of_mem_take hx))
        · exact fromArr (by simp) (Or.inr rfl) hys (List.mem_of_mem_drop (List.mem_of_mem_take hx))
      · cases h
    | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h
    | _ :: _ :: _ :: _ :: _ :: _ :: _, h => simp [Src.ArrOp.eval] at h
  | ofList =>
    match vs, h with
    | [l], h =>
      simp only [List.map, Src.ArrOp.eval] at h
      split at h
      · next xs hxs =>
        simp only [Result.ok.injEq] at h; subst h
        exact And.intro rfl (fun x hx => fromList (by simp) (Or.inr rfl) hxs hx)
      · cases h
    | [], h | _ :: _ :: _, h => simp [Src.ArrOp.eval] at h
  | toList =>
    match vs, h with
    | [a], h =>
      simp only [List.map, Src.ArrOp.eval] at h
      split at h
      · next xs hxs =>
        cases hlc : lc with
        | none =>
          simp only [Result.ok.injEq, Own.pmodel, hlc] at h; subst h
          exact ⟨by simp [consumedVals, arrSig], Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
        | some nc =>
          subst hlc
          simp only [Result.ok.injEq, Own.pmodel] at h; subst h
          exact ⟨rfl, rfl, by simp [consumedVals, arrSig], rfl, fun x hx =>
            fromArr (by simp) (Or.inr rfl) hxs hx⟩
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
        exact ⟨.lit (.nat l), rfl, Or.inr (Or.inr (Or.inr ⟨l, rfl⟩))⟩
      · cases h
    | [], h | _ :: _ :: _, h => simp [Src.ArrOp.eval] at h
  | ofLimbs =>
    match vs, h with
    | [a], h =>
      simp only [List.map, Src.ArrOp.eval] at h
      split at h
      · split at h
        · simp only [Result.ok.injEq] at h; subst h
          exact ⟨by simp [consumedVals, arrSig], Or.inr (Or.inr (Or.inr ⟨rfl, _, rfl⟩))⟩
        · cases h
      · cases h
    | [], h | _ :: _ :: _, h => simp [Src.ArrOp.eval] at h

/-- `ofLimbs` computes a value, never an array or a list. -/
theorem eval_ofLimbs_val {H : Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    {vs : List RVal} {p : PVal}
    (h : Src.ArrOp.ofLimbs.eval (Own.pmodel H lc) (vs.map .val) = .ok p) : ∃ u, p = .val u :=
  match vs, h with
  | [_], h => by
    simp only [List.map, Src.ArrOp.eval] at h
    split at h
    · split at h
      · simp only [Result.ok.injEq] at h; exact ⟨_, h.symm⟩
      · cases h
    · cases h
  | [], h | _ :: _ :: _, h => by simp [Src.ArrOp.eval] at h

/-- A computed array holds values: its elements as heap values, with their origin. -/
theorem eval_arr_vals {H : Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {op : Src.ArrOp}
    {vs : List RVal} {ps : List PVal}
    (h : op.eval (Own.pmodel H lc) (vs.map .val) = .ok (.arr ps)) :
    ∃ us : List RVal, ps = us.map .val ∧ ∀ u, u ∈ us → ElemOrigin H lc op vs u := by
  obtain ⟨_, ho⟩ : ResultOrigin H lc op vs (.arr ps) := eval_origin h
  obtain ⟨us, rfl⟩ := pvals_of_vals (fun x hx => by
    obtain ⟨u, hu, _⟩ := ho x hx
    exact ⟨u, hu⟩)
  refine ⟨us, rfl, fun u hu => ?_⟩
  obtain ⟨u', hu', ho'⟩ := ho (.val u) (List.mem_map_of_mem hu)
  cases hu'
  exact ho'

/-- A computed list holds values: its elements as heap values, with their origin. -/
theorem eval_list_vals {H : Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {op : Src.ArrOp}
    {vs : List RVal} {ps : List PVal}
    (h : op.eval (Own.pmodel H lc) (vs.map .val) = .ok (.list ps)) :
    op = .toList ∧ lc.isSome = true ∧
      ∃ us : List RVal, ps = us.map .val ∧ ∀ u, u ∈ us → ElemOrigin H lc op vs u := by
  obtain ⟨hop, hlc, _, _, ho⟩ : ResultOrigin H lc op vs (.list ps) := eval_origin h
  obtain ⟨us, rfl⟩ := pvals_of_vals (fun x hx => by
    obtain ⟨u, hu, _⟩ := ho x hx
    exact ⟨u, hu⟩)
  refine ⟨hop, hlc, us, rfl, fun u hu => ?_⟩
  obtain ⟨u', hu', ho'⟩ := ho (.val u) (List.mem_map_of_mem hu)
  cases hu'
  exact ho'

/-! ## The run, piece by piece -/

theorem evalArr_val {H : Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {op : Src.ArrOp}
    {vs : List RVal} {u : RVal}
    (he : op.eval (Own.pmodel H lc) (vs.map .val) = .ok (.val u)) :
    evalArr H op vs lc =
      Result.ofOption ((Rc.dropAll H (consumedVals (arrSig op).args vs)).map (placeVal op u)) := by
  unfold evalArr; rw [he]

/-- Outside the big-`Nat` mode's `ofLimbs`, a scalar result is returned as computed. -/
theorem evalArr_val_base {H : Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {op : Src.ArrOp}
    (hbase : nc = false ∨ op ≠ .ofLimbs) {vs : List RVal} {u : RVal}
    (he : op.eval (Own.pmodel H lc) (vs.map .val) = .ok (.val u)) :
    evalArr H op vs lc =
      Result.ofOption ((Rc.dropAll H (consumedVals (arrSig op).args vs)).map (u, ·)) := by
  rw [evalArr_val he]
  simp only [placeVal_base hbase]

theorem evalArr_arr {H : Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {op : Src.ArrOp}
    {vs us : List RVal}
    (he : op.eval (Own.pmodel H lc) (vs.map .val) = .ok (.arr (us.map .val))) :
    evalArr H op vs lc = placeArr H op vs us := by
  unfold evalArr; rw [he]; simp only [pvals_map]

theorem evalArr_list {H : Heap nc} {nilC consC : Fir.CtorInfo} {op : Src.ArrOp}
    {vs us : List RVal}
    (he : op.eval (Own.pmodel H (some (nilC, consC))) (vs.map .val) = .ok (.list (us.map .val))) :
    evalArr H op vs (some (nilC, consC)) =
      match allocList nilC consC H us with
      | some (r, H₁) =>
        Result.ofOption ((Rc.dropAll H₁ (consumedVals (arrSig op).args vs)).map (r, ·))
      | none => .stuck := by
  unfold evalArr; rw [he]; simp only [pvals_map]
  cases allocList nilC consC H us <;> rfl

/-- A trap of the operation is a trap of the primitive. -/
theorem evalArr_of_trap {H : Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {op : Src.ArrOp}
    {vs : List RVal}
    (h : op.eval (Own.pmodel H lc) (vs.map .val) = .trap) : evalArr H op vs lc = .trap := by
  unfold evalArr; rw [h]

theorem placeArr_nil (H : Heap nc) (op : Src.ArrOp) (vs : List RVal) :
    placeArr H op vs [] =
      Result.ofOption ((Rc.dropAll H (consumedVals (arrSig op).args vs)).map
        (.ctor0 (Fir.arrInfo 0), ·)) := rfl

theorem placeArr_inPlace {H : Heap nc} {op : Src.ArrOp} {vs : List RVal} {u : RVal}
    {us removed : List RVal} {l : Nat} (hin : inPlace H op vs = some (l, removed)) :
    placeArr H op vs (u :: us) = placeInPlace H (u :: us) l removed := by
  simp only [placeArr, hin]

theorem placeArr_copy {H : Heap nc} {op : Src.ArrOp} {vs : List RVal} {u : RVal}
    {us : List RVal} (hin : inPlace H op vs = none) :
    placeArr H op vs (u :: us) = placeCopy H op vs (u :: us) := by
  simp only [placeArr, hin]

/-! ## Outcomes -/

theorem ofOption_outcome {α : Type} (o : Option α) :
    Result.ofOption o = .stuck ∨ ∃ a, Result.ofOption o = .ok a := by
  cases o with
  | none => exact Or.inl rfl
  | some a => exact Or.inr ⟨a, rfl⟩

theorem placeInPlace_outcome (H : Heap nc) (us : List RVal) (l : Nat) (removed : List RVal) :
    placeInPlace H us l removed = .stuck ∨ ∃ p, placeInPlace H us l removed = .ok p := by
  unfold placeInPlace
  cases Rc.reuseCell H l (arrBody us) with
  | none => exact Or.inl rfl
  | some pr =>
    obtain ⟨r, H₁⟩ := pr
    exact ofOption_outcome _

theorem placeCopy_outcome (H : Heap nc) (op : Src.ArrOp) (vs us : List RVal) :
    placeCopy H op vs us = .stuck ∨ ∃ p, placeCopy H op vs us = .ok p := by
  unfold placeCopy
  cases incList H us with
  | none => exact Or.inl rfl
  | some H₁ => exact ofOption_outcome _

theorem placeArr_outcome (H : Heap nc) (op : Src.ArrOp) (vs us : List RVal) :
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
theorem evalArr_outcome (H : Heap nc) (op : Src.ArrOp) (vs : List RVal)
    (lc : Option (Fir.CtorInfo × Fir.CtorInfo) := none) :
    evalArr H op vs lc = .stuck ∨ evalArr H op vs lc = .trap ∨ ∃ p, evalArr H op vs lc = .ok p := by
  rcases Src.ArrOp.eval_cases (Own.pmodel H lc) op (vs.map .val) with ⟨p, hp⟩ | hp | hp
  · cases p with
    | val u =>
      rw [evalArr_val hp]
      rcases ofOption_outcome
          ((Rc.dropAll H (consumedVals (arrSig op).args vs)).map (placeVal op u))
        with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    | arr ps =>
      obtain ⟨us, rfl, _⟩ := eval_arr_vals hp
      rw [evalArr_arr hp]
      rcases placeArr_outcome H op vs us with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    | list ps =>
      obtain ⟨_, hlc, us, rfl, _⟩ := eval_list_vals hp
      cases hEq : lc with
      | none => simp [hEq] at hlc
      | some nc =>
        obtain ⟨nilC, consC⟩ := nc
        subst hEq
        rw [evalArr_list hp]
        cases hal : allocList nilC consC H us with
        | none => exact Or.inl rfl
        | some pr =>
          rcases ofOption_outcome ((Rc.dropAll pr.2 (consumedVals (arrSig op).args vs)).map (pr.1, ·))
            with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl (evalArr_of_trap hp))
  · exact Or.inl (by unfold evalArr; rw [hp])

/-! ## Heap shape -/

theorem asArr_bounded {H : Heap nc} (hh : HeapOk H) {a : RVal} {fs : List RVal}
    (h : a.asArr H = some fs) : ValuesBounded H.size fs := by
  cases a with
  | loc l =>
    rw [RVal.asArr_loc] at h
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

theorem asListAux_bounded {H : Heap nc} (hh : HeapOk H) {nilC consC : Fir.CtorInfo} :
    ∀ (fuel : Nat) {v : RVal} {fs : List RVal},
      RVal.asListAux nilC consC H fuel v = some fs → ValuesBounded H.size fs
  | _, .ctor0 c, fs, h => by
    simp only [RVal.asListAux] at h
    split at h
    · cases h; intro _ hv; cases hv
    · cases h
  | _, .lit _, _, h => by simp [RVal.asListAux] at h
  | _, .erased, _, h => by simp [RVal.asListAux] at h
  | 0, .loc _, _, h => by simp [RVal.asListAux] at h
  | fuel + 1, .loc l, fs, h => by
    simp only [RVal.asListAux] at h
    cases hc : H.cell? l with
    | none => simp [hc] at h
    | some cell =>
      cases cell with
      | dead => simp [hc] at h
      | live rc m b =>
        simp only [hc] at h
        split at h
        · cases h; intro _ hv; cases hv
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
                  have ih := asListAux_bounded hh fuel hfs'
                  intro u hu
                  rcases List.mem_cons.mp hu with rfl | hu'
                  · cases u with
                    | loc k =>
                      exact Nat.lt_trans ((hh l rc m b hc).2.2.2.2 k (by simp [hbf]))
                        (Proof.cell?_some hc)
                    | _ => trivial
                  · exact ih u hu'
          · cases h

theorem asList_bounded {H : Heap nc} (hh : HeapOk H) {nilC consC : Fir.CtorInfo} {l : RVal}
    {fs : List RVal} (h : l.asList nilC consC H = some fs) : ValuesBounded H.size fs :=
  asListAux_bounded hh (H.size + 1) h

theorem elemOrigin_bounded {H : Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} (hh : HeapOk H)
    {op : Src.ArrOp} {vs : List RVal} (hvs : ValuesBounded H.size vs) {u : RVal}
    (h : ElemOrigin H lc op vs u) : Bounded H.size u := by
  rcases h with hc | ⟨a, _, _, fs, hfs, hu⟩ | ⟨_, _, _, l, _, _, fs, hfs, hu⟩ | ⟨n, rfl⟩
  · exact hvs u (mem_consumedVals hc)
  · exact asArr_bounded hh hfs u hu
  · exact asList_bounded hh hfs u hu
  · trivial

theorem allocListStep_shape {consC : Fir.CtorInfo} (haC : consC.arity = 2) :
    ∀ {xs : List RVal} {H H' : Heap nc} {acc r : RVal},
      HeapOk H → Bounded H.size acc → ValuesBounded H.size xs →
      allocListStep consC H acc xs = some (r, H') →
      HeapOk H' ∧ H.size + xs.length = H'.size ∧ Bounded H'.size r
  | [], H, H', acc, r, hh, hacc, _, h => by
    simp only [allocListStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hh, by simp, hacc⟩
  | x :: xs, H, H', acc, r, hh, hacc, hxs, h => by
    simp only [allocListStep, bind, Option.bind] at h
    cases hi : Rc.inc H x 1 with
    | none => simp [hi] at h
    | some H₁ =>
      simp only [hi] at h
      have hok₁ : HeapOk H₁ := changeCount_heapOk hh hi
      have hsz₁ : H₁.size = H.size := (changeCount_sameBodies hi).1.symm
      have hxBnd : Bounded H₁.size x := by rw [hsz₁]; exact hxs x List.mem_cons_self
      have haccBnd : Bounded H₁.size acc := by rw [hsz₁]; exact hacc
      have hbody : BodyOk H₁.size { ctor := consC, fields := [x, acc] } := by
        refine ⟨by simp [haC], by simp [haC], fun k hk => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with heq | heq
        · simpa [← heq, Bounded] using hxBnd
        · simpa [← heq, Bounded] using haccBnd
      have hok₂ : HeapOk (H₁.alloc .rc { ctor := consC, fields := [x, acc] }).2 :=
        heapOk_alloc hok₁ hbody
      have hsz₂ : (H₁.alloc .rc { ctor := consC, fields := [x, acc] }).2.size = H.size + 1 := by
        rw [Proof.alloc_size, hsz₁]
      have hlocBnd : Bounded (H₁.alloc .rc { ctor := consC, fields := [x, acc] }).2.size
          (H₁.alloc .rc { ctor := consC, fields := [x, acc] }).1 := by
        simp [Heap.alloc, Heap.size, Bounded]
      have hxsBnd : ValuesBounded (H₁.alloc .rc { ctor := consC, fields := [x, acc] }).2.size xs :=
        fun u hu => (hxs u (List.mem_cons_of_mem _ hu)).mono (by omega)
      obtain ⟨hok', hsz', hrBnd⟩ := allocListStep_shape haC hok₂ hlocBnd hxsBnd h
      exact ⟨hok', by simp only [List.length_cons]; omega, hrBnd⟩

theorem arrInfo_arity (n : Nat) : (Fir.arrInfo n).arity = n := by
  simp [Fir.CtorInfo.arity, Fir.arrInfo]

theorem arrBody_ok {n : Nat} {u : RVal} {us : List RVal} (hus : ValuesBounded n (u :: us)) :
    BodyOk n (arrBody (u :: us)) :=
  ⟨by simp [arrBody, arrInfo_arity], by simp [arrBody, arrInfo_arity],
    fun k hk => hus (.loc k) hk⟩

/-- The heap shape a scalar result's placement keeps: the heap itself, or for the big-`Nat` mode's
`ofLimbs` a fresh leaf cell. -/
theorem placeVal_shape {H : Heap nc} (op : Src.ArrOp) {u : RVal} (hh : HeapOk H)
    (hu : Bounded H.size u) :
    HeapOk (placeVal op u H).2 ∧ H.size ≤ (placeVal op u H).2.size ∧
      Bounded (placeVal op u H).2.size (placeVal op u H).1 := by
  unfold placeVal
  split
  · rename_i n
    cases nc
    · exact ⟨hh, Nat.le_refl _, hu⟩
    · simp only [↓reduceIte, placeNat]
      by_cases hlt : n < natCellMin
      · simp only [hlt, ↓reduceIte]
        exact ⟨hh, Nat.le_refl _, trivial⟩
      · simp only [hlt, ↓reduceIte]
        have hbody : BodyOk H.size (natBody n) :=
          ⟨by simp [natBody, natInfo, Fir.CtorInfo.arity],
            by simp [natBody, natInfo, Fir.CtorInfo.arity],
            fun l hl => by simp [natBody] at hl⟩
        refine ⟨heapOk_alloc hh hbody, ?_, by simp [Heap.alloc, Heap.size, Bounded]⟩
        rw [Proof.alloc_size]; exact Nat.le_succ _
  · exact ⟨hh, Nat.le_refl _, hu⟩

/-- **The heap shape an array primitive keeps**: the array case of `rhs_shape`. -/
theorem evalArr_shape {H H' : Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (hlc : ∀ nilC consC, lc = some (nilC, consC) → consC.arity = 2)
    {op : Src.ArrOp} {vs : List RVal} {v : RVal}
    (hh : HeapOk H) (hvs : ValuesBounded H.size vs) (hop : evalArr H op vs lc = .ok (v, H')) :
    HeapOk H' ∧ H.size ≤ H'.size ∧ Bounded H'.size v := by
  rcases Src.ArrOp.eval_cases (Own.pmodel H lc) op (vs.map .val) with ⟨p, he⟩ | he | he
  · cases p with
    | val u =>
      obtain ⟨hnil, hu⟩ : ResultOrigin H lc op vs (.val u) := eval_origin he
      rw [evalArr_val he, hnil] at hop
      have hd : Rc.dropAll H [] = some H := by simp [Rc.dropAll]
      simp only [hd, Option.map_some, Result.ofOption, Result.ok.injEq] at hop
      have hub : Bounded H.size u := by
        rcases hu with ⟨_, n, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, a, _, fs, hfs, hmem⟩ | ⟨_, n, rfl⟩
        · trivial
        · trivial
        · exact asArr_bounded hh hfs u hmem
        · trivial
      have hpl := placeVal_shape op hh hub
      rw [hop] at hpl
      exact hpl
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
    | list ps =>
      obtain ⟨hopEq, hlcSome, us, rfl, hor⟩ := eval_list_vals he
      have hnil : consumedVals (arrSig op).args vs = [] := (eval_origin he).2.2.1
      cases hEq : lc with
      | none => simp [hEq] at hlcSome
      | some nc =>
        obtain ⟨nilC, consC⟩ := nc
        subst hEq; subst hopEq
        rw [evalArr_list he, hnil] at hop
        have hus : ValuesBounded H.size us.reverse := fun u hu =>
          elemOrigin_bounded hh hvs (hor u (List.mem_reverse.mp hu))
        cases hal : allocList nilC consC H us with
        | none => simp [hal] at hop
        | some pr =>
          obtain ⟨r, H₁⟩ := pr
          simp only [hal, Rc.dropAll, Option.map_some, Result.ofOption,
            Result.ok.injEq, Prod.mk.injEq] at hop
          obtain ⟨rfl, rfl⟩ := hop
          obtain ⟨hok₁, hsz₁, hrBnd⟩ :=
            allocListStep_shape (hlc nilC consC rfl) hh (acc := .ctor0 nilC) trivial hus hal
          exact ⟨hok₁, by omega, hrBnd⟩
  · rw [evalArr_of_trap he] at hop; cases hop
  · unfold evalArr at hop; rw [he] at hop; cases hop

end IxCC.Own.Plain
