import IxCC.Cfg.Rc.Proof.Array.CellsHeapSteps
import IxCC.Own.Plain.Proof.NewArrAtResult
import IxCC.Cfg.Rc.Proof.Array.BasicSteps

/-! # The packed-literal clause after an array primitive (`IxCC.Cfg.Rc.Proof.Array.Cells`)

A new live array cell after `Own.Plain.evalArr` sits at the result (`evalArr_newArr_eq_loc`), and
the operations that return no array (`empty`, `size`, `get`, `toList`, `ofLimbs`) add no array cell
(`evalArr_noNewArr`). So the wrapper's result kind (`ArrResKindOk`) is the kind recorded for every
new array cell (`evalArr_newArr_kind`), and `PackedLitsAt` carries across the operation once the
element gates hold at the operation's packed width (`PackedLitsAt.of_arrPrim`).

`arrPrim_litGates` builds all four gates of `ArrLitGates` for the array-returning operations from
the stored-operand gate (`arrPrim_storedLits`), the allocator invariant and `ArrInputsKindOk`, the
disjointness of naturals, arrays and lists, and the static route of `toLimbs`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc
open IxCC.Rt.Rc.Procs (AddressMap Slot)
open IxCC.Rt.Rc.Array (UnifiedAllocatorReady LiveArrKind ArrKindsPreserved ArrResKindOk ElemKind
  ArrInputsKindOk routeArrOp)
open IxCC.Cfg.Rc.NatCells.PackedLits (widthBound LitBelow storedArgs)
open IxCC.Own.Plain (NewArrsAt)
open IxCC.Lir (Word)
open IxCC.X86 (Memory)

/-- The stored element's position among an array operation's operands (`replicate`, `set`,
`push`). -/
def arrElemPos : Src.ArrOp → Option Nat
  | .replicate => some 1
  | .set => some 2
  | .push => some 1
  | _ => none

/-- The pinned `List.cons` constructor is no array constructor of any length. -/
theorem listCtors_hcons (ctors : List Lam.CtorInfo) (known : Lam.Known) :
    ∀ nilC consC, Fir.listCtors ctors known = some (nilC, consC) → ∀ k, consC ≠ Fir.arrInfo k :=
  fun _ _ h k e => (Fir.listCtors_spec h).2.2.2.1 (by rw [e]; rfl)

/-- The operations whose result is no array. -/
def ArrNoArrResult (op : Src.ArrOp) : Prop :=
  op = .empty ∨ op = .size ∨ op = .get ∨ op = .toList ∨ op = .ofLimbs

/-- An operation returning no array computes no nonempty array value. -/
theorem eval_noArrResult {H : Own.Heap true} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    {op : Src.ArrOp} {vs : List Own.RVal} {ps : List Own.PVal} {us : List Own.RVal}
    (hop : ArrNoArrResult op)
    (he : Src.ArrOp.eval (Own.pmodel H lc) op (vs.map .val) = .ok (.arr ps))
    (hus : Own.Plain.pvals ps = some us) : us = [] := by
  rcases hop with rfl | rfl | rfl | rfl | rfl
  · rcases vs with _ | ⟨c, _ | ⟨_, _⟩⟩ <;> simp only [List.map, Src.ArrOp.eval] at he <;>
      try (cases he; done)
    split at he
    · simp only [Own.pmodel, Sem.Result.ok.injEq, Own.PVal.arr.injEq] at he
      subst he
      simpa [Own.Plain.pvals] using hus.symm
    · cases he
  · rcases vs with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp only [List.map, Src.ArrOp.eval] at he <;>
      try (cases he; done)
    split at he
    · simp [Own.pmodel] at he
    · cases he
  · obtain ⟨a, i, qs, hargs, hq, hmem⟩ := NatCells.PackedLits.eval_get he
    have ha : a ∈ vs.map Own.PVal.val := by rw [hargs]; simp
    obtain ⟨a', -, rfl⟩ := List.mem_map.mp ha
    simp only [Own.PVal.asArr, Option.map_eq_some_iff] at hq
    obtain ⟨xs, -, rfl⟩ := hq
    simp at hmem
  · rcases vs with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp only [List.map, Src.ArrOp.eval] at he <;>
      try (cases he; done)
    split at he
    · rcases lc with _ | _ <;> simp [Own.pmodel] at he
    · cases he
  · rcases vs with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp only [List.map, Src.ArrOp.eval] at he <;>
      try (cases he; done)
    split at he
    · split at he
      · simp [Own.pmodel] at he
      · cases he
    · cases he

/-- **An operation returning no array adds no array cell.** -/
theorem evalArr_noNewArr {H H' : Own.Heap true} {op : Src.ArrOp} {vs : List Own.RVal}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {r : Own.RVal}
    (hlc : ∀ nilC consC, lc = some (nilC, consC) → consC ≠ Fir.arrInfo 2)
    (hop : ArrNoArrResult op) (he : Own.Plain.evalArr H op vs lc = .ok (r, H')) :
    NewArrsAt H H' (fun _ => False) := by
  unfold Own.Plain.evalArr at he
  split at he
  · cases hd : Own.Rc.dropAll H (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) with
    | none => simp [hd, Sem.Result.ofOption] at he
    | some H₁ =>
      simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq] at he
      have e := (congrArg Prod.snd he).symm
      simp only at e
      subst e
      exact (NewArrsAt.of_kept (Own.Plain.dropAll_kept _ _ hd)).trans (.placeVal op _ H₁ _)
  · next ps hps =>
    split at he
    · next us hus =>
      have hnil := eval_noArrResult hop hps hus
      subst hnil
      unfold Own.Plain.placeArr at he
      simp only at he
      cases hd : Own.Rc.dropAll H (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) with
      | none => simp [hd, Sem.Result.ofOption] at he
      | some H₁ =>
        simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
          Prod.mk.injEq] at he
        obtain ⟨-, rfl⟩ := he
        exact .of_kept (Own.Plain.dropAll_kept _ _ hd)
    · cases he
  · rcases lc with _ | ⟨nilC, consC⟩
    · simp only at he
      cases he
    · next ps _ =>
      cases hp : Own.Plain.pvals ps with
      | none => simp only [hp] at he; cases he
      | some us =>
        simp only [hp] at he
        cases hal : Own.Plain.allocList nilC consC H us with
        | none => simp only [hal] at he; cases he
        | some p =>
          simp only [hal] at he
          cases hd : Own.Rc.dropAll p.2 (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs)
            with
          | none => simp [hd, Sem.Result.ofOption] at he
          | some H₁ =>
            simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
              Prod.mk.injEq] at he
            obtain ⟨-, rfl⟩ := he
            exact (NewArrsAt.allocListStep (hlc nilC consC rfl) _ hal).trans
              (.of_kept (Own.Plain.dropAll_kept _ _ hd))
  · cases he
  · cases he
  · cases he
  · cases he

/-- **A new array cell after an array primitive records the wrapper's result kind.** -/
theorem evalArr_newArr_kind {H H' : Own.Heap true} {op : Src.ArrOp} {vs : List Own.RVal}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {r : Own.RVal} {k : ElemKind}
    {addresses : AddressMap} {mem : Memory} {ℓ rc : Nat} {m : Own.OMode} {us : List Own.RVal}
    (hlc : ∀ nilC consC, lc = some (nilC, consC) → consC ≠ Fir.arrInfo 2)
    (he : Own.Plain.evalArr H op vs lc = .ok (r, H'))
    (hres : ArrResKindOk op k addresses mem r)
    (hc : H'.cell? ℓ = some (.live rc m (Own.Plain.arrBody us)))
    (hnew : ∀ rc₀ m₀, H.cell? ℓ ≠ some (.live rc₀ m₀ (Own.Plain.arrBody us))) :
    LiveArrKind addresses mem ℓ k := by
  have hr := Own.Plain.evalArr_newArr_eq_loc hlc he hc hnew
  subst hr
  by_cases hop : ArrNoArrResult op
  · exact (evalArr_noNewArr hlc hop he ℓ rc m us hc hnew).elim
  · simp only [ArrNoArrResult, not_or] at hop
    obtain ⟨h1, h2, h3, h4, h5⟩ := hop
    cases op <;> first
      | exact hres
      | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4
      | exact absurd rfl h5

/-- **The packed-literal clause across an array primitive** of kind `k`: when the wrapper's
result records `k` (`ArrResKindOk`) and, for a packed `k` of width `w`, the element gates hold at
`2 ^ w.bits` (needed only for an operation that returns an array). -/
theorem PackedLitsAt.of_arrPrim {H H' : Own.Heap true} {addresses addresses' : AddressMap}
    {mem mem' : Memory} {ext : Nat → Nat} {ctx base bump limit : Word} {slots : List Slot}
    {lists : Nat → List Word} {op : Src.ArrOp} {vs : List Own.RVal}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {r : Own.RVal} {k : ElemKind}
    (he : Own.Plain.evalArr H op vs lc = .ok (r, H'))
    (hp : PackedLitsAt H addresses mem)
    (ready : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists)
    (hk : ArrKindsPreserved H H' addresses addresses' mem mem')
    (hcons : ∀ nilC consC, lc = some (nilC, consC) → ∀ k, consC ≠ Fir.arrInfo k)
    (hres : ArrResKindOk op k addresses' mem' r)
    (hgates : ∀ w, k = .packed w → ¬ ArrNoArrResult op →
      ArrLitGates H lc op vs (widthBound w)) :
    PackedLitsAt H' addresses' mem' := by
  refine PackedLitsAt.of_evalArr he hp ready hk hcons ?_
  intro ℓ w rc m us hc hkind hnew
  have hk' := evalArr_newArr_kind (fun nilC consC h => hcons nilC consC h 2) he hres hc hnew
  by_cases hop : ArrNoArrResult op
  · exact (evalArr_noNewArr (fun nilC consC h => hcons nilC consC h 2) hop he ℓ rc m us hc
      hnew).elim
  · exact hgates w (LiveArrKind.unique hk' hkind) hop

/-- **The `stored` gate**: the stored element of `replicate`/`set`/`push` into a packed array of
width `w` is a literal below `2 ^ w.bits`, from the raw fit of the operands at the operation's
widths (`arr_prim_fitArgsN`) and, at `.w64`, the stored element's fit (`arrPrim_elemFit`). -/
theorem arrPrim_storedLits {H : Own.Heap true} {w : X86.Width} {op : Src.ArrOp}
    {vs : List Own.RVal}
    (hraw : ∀ i sw v, (arrExpectedParamWidths (.packed w) op).getD i none = some sw →
      vs[i]? = some v → ∃ n, v.natIn H = some n ∧ (sw ≠ .w64 → v = .lit (.nat n) ∧ n < sw.size))
    (helem : ∀ i v, (arrExpectedParamWidths (.packed w) op).getD i none = some .w64 →
      arrElemPos op = some i → vs[i]? = some v → ∃ n, v = .lit (.nat n) ∧ n < 2 ^ 64) :
    ∀ v ∈ storedArgs op vs, LitBelow (widthBound w) v := by
  intro v hv
  have key : ∀ i, arrElemPos op = some i → vs[i]? = some v →
      (arrExpectedParamWidths (.packed w) op).getD i none =
        some (ArrayNative.x86ToSrcWidth w) → LitBelow (widthBound w) v := by
    intro i hpos hvi hsw
    cases w with
    | w64 =>
      obtain ⟨n, rfl, hn⟩ := helem i v hsw hpos hvi
      exact ⟨n, hn, rfl⟩
    | w8 | w16 | w32 =>
      obtain ⟨n, -, hl⟩ := hraw i _ v hsw hvi
      obtain ⟨rfl, hn⟩ := hl (by simp [ArrayNative.x86ToSrcWidth])
      exact ⟨n, by simpa [widthBound, Src.Width.size, ArrayNative.x86ToSrcWidth, Src.Width.bits,
        X86.Width.bits] using hn, rfl⟩
  cases op <;> rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;>
    simp only [storedArgs, List.mem_cons, List.not_mem_nil, or_false] at hv <;>
    first | exact hv.elim | (subst hv; exact key _ rfl rfl rfl)

/-! ## Disjointness of naturals, arrays and lists, and the remaining gates -/

/-- A natural (literal or leaf cell) is not an array. -/
theorem asArr_none_of_natIn {H : Own.Heap true} {v : Own.RVal} {n : Nat}
    (h : v.natIn H = some n) : v.asArr H = none := by
  cases v with
  | lit _ | erased => rfl
  | ctor0 _ => simp [Own.RVal.natIn] at h
  | loc ℓ =>
    rw [Own.RVal.asArr_loc]
    cases hc : H.cell? ℓ with
    | none => simp [Own.RVal.natIn, hc] at h
    | some c =>
      cases c with
      | dead => simp [Own.RVal.natIn, hc] at h
      | live rc m b =>
        simp only [Own.RVal.natIn, hc] at h
        simp [Own.natCellAt, h]

/-- A natural (literal or leaf cell) is not a `List` when neither list constructor has key
`.arr`. -/
theorem asList_none_of_natIn {H : Own.Heap true} {nilC consC : Fir.CtorInfo}
    (hnil : nilC.key ≠ .arr) (hcons : consC.key ≠ .arr) {v : Own.RVal} {n : Nat}
    (h : v.natIn H = some n) : v.asList nilC consC H = none := by
  cases v with
  | lit _ | erased => rfl
  | ctor0 _ => simp [Own.RVal.natIn] at h
  | loc ℓ =>
    simp only [Own.RVal.asList, Own.RVal.asListAux]
    cases hc : H.cell? ℓ with
    | none => simp [Own.RVal.natIn, hc] at h
    | some c =>
      cases c with
      | dead => simp [Own.RVal.natIn, hc] at h
      | live rc m b =>
        simp only [Own.RVal.natIn, hc] at h
        have hctor : b.ctor = Own.natInfo := by
          rcases b with ⟨ct, fs⟩
          cases fs with
          | nil => simp [Own.natCell?] at h
          | cons f0 fs' =>
            cases f0 with
            | lit l =>
              cases l with
              | nat m' =>
                cases fs' with
                | nil =>
                  simp only [Own.natCell?] at h
                  split at h
                  · next hcond => exact hcond.1
                  · cases h
                | cons _ _ => simp [Own.natCell?] at h
              | str _ => simp [Own.natCell?] at h
            | _ => simp [Own.natCell?] at h
        have hne1 : b.ctor ≠ nilC := fun e => hnil (by rw [← e, hctor]; rfl)
        have hne2 : b.ctor ≠ consC := fun e => hcons (by rw [← e, hctor]; rfl)
        simp [hne1, hne2]

/-- An array value is not a `List` when neither list constructor has key `.arr`. -/
theorem asArr_asList_false {H : Own.Heap true} {nilC consC : Fir.CtorInfo}
    (hnil : nilC.key ≠ .arr) (hcons : consC.key ≠ .arr) {v : Own.RVal} {xs ys : List Own.RVal}
    (ha : v.asArr H = some xs) (hl : v.asList nilC consC H = some ys) : False := by
  cases v with
  | lit _ | erased => simp [Own.RVal.asArr] at ha
  | ctor0 c =>
    simp only [Own.RVal.asArr] at ha
    simp only [Own.RVal.asList, Own.RVal.asListAux] at hl
    split at ha
    · split at hl
      · next hkey hc => exact hnil (hc ▸ hkey)
      · cases hl
    · cases ha
  | loc ℓ =>
    rw [Own.RVal.asArr_loc] at ha
    simp only [Own.RVal.asList, Own.RVal.asListAux] at hl
    cases hc : H.cell? ℓ with
    | none => simp [hc] at ha
    | some c =>
      cases c with
      | dead => simp [hc] at ha
      | live rc m b =>
        simp only [hc] at ha hl
        split at ha
        · next hkey =>
          by_cases h1 : b.ctor = nilC
          · exact hnil (h1 ▸ hkey.1)
          · by_cases h2 : b.ctor = consC
            · exact hcons (h2 ▸ hkey.1)
            · simp [h1, h2] at hl
        · cases ha

/-- A live non-leaf cell with key `.arr` under `UnifiedAllocatorReady` holds an array body. -/
theorem arrBody_of_ready {H : Own.Heap true} {addresses : AddressMap} {mem : Memory}
    {ext : Nat → Nat} {ctx base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (ready : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists)
    {ℓ rc : Nat} {m : Own.OMode} {b : Own.Body}
    (hc : H.cell? ℓ = some (.live rc m b)) (hkey : b.ctor.key = .arr)
    (hnn : Own.natCell? m b = none) : b.ctor = Fir.arrInfo b.fields.length := by
  obtain ⟨_, _, -, -, _, hlc⟩ := ready.idle.live_slot hc
  cases hlc with
  | ctor hk' _ _ => exact absurd hkey hk'
  | arr hctor _ _ _ _ _ _ _ => exact hctor
  | nat _ hbody _ _ hcell _ =>
    subst hbody
    simp [Own.natCell?, Own.natBody, Own.natInfo, hcell.ge] at hnn

/-- A successful `Own.Plain.evalArr` comes from a successful `Src.ArrOp.eval`. -/
theorem evalArr_ok_opEval {H H' : Own.Heap true} {op : Src.ArrOp} {vs : List Own.RVal}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {r : Own.RVal}
    (he : Own.Plain.evalArr H op vs lc = .ok (r, H')) :
    ∃ pv, Src.ArrOp.eval (Own.pmodel H lc) op (vs.map .val) = .ok pv := by
  unfold Own.Plain.evalArr at he
  cases hop : Src.ArrOp.eval (Own.pmodel H lc) op (vs.map .val) with
  | ok pv => exact ⟨pv, rfl⟩
  | trap | stuck | timeout | resource _ => simp [hop] at he

private theorem pval_asArr_some {H : Own.Heap true} {v : Own.RVal} {ps : List Own.PVal}
    (h : Own.PVal.asArr H (.val v) = some ps) : ∃ xs, v.asArr H = some xs := by
  simp only [Own.PVal.asArr, Option.map_eq_some_iff] at h
  obtain ⟨xs, hxs, -⟩ := h
  exact ⟨xs, hxs⟩

private theorem pval_asNat_some {H : Own.Heap true} {v : Own.RVal} {n : Nat}
    (h : Own.PVal.asNat H (.val v) = some n) : v.natIn H = some n := by
  rwa [← Own.PVal.asNat_val]

private theorem litBelow_asArr_none {H : Own.Heap true} {B : Nat} {v : Own.RVal}
    (h : LitBelow B v) : v.asArr H = none := by
  obtain ⟨_, _, rfl⟩ := h
  rfl

private theorem litBelow_asList_none {H : Own.Heap true} {nilC consC : Fir.CtorInfo} {B : Nat}
    {v : Own.RVal} (h : LitBelow B v) : v.asList nilC consC H = none := by
  obtain ⟨_, _, rfl⟩ := h
  rfl

/-- **All four gates of `ArrLitGates`** for an array-returning operation at packed width `w`,
from the stored-operand gate (`hstored`), `PackedLitsAt`, `UnifiedAllocatorReady`,
`ArrInputsKindOk`, the static route (`hsup`), and the pinned list constructors' keys (`hkeys`). -/
theorem arrPrim_litGates {H H' : Own.Heap true} {addresses : AddressMap} {mem : Memory}
    {ext : Nat → Nat} {ctx base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {w : X86.Width} {op : Src.ArrOp}
    {vs : List Own.RVal} {r : Own.RVal}
    (he : Own.Plain.evalArr H op vs lc = .ok (r, H'))
    (hp : PackedLitsAt H addresses mem)
    (ready : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists)
    (hkIn : ArrInputsKindOk H lc addresses mem (.packed w) op vs)
    (hstored : ∀ v ∈ storedArgs op vs, LitBelow (widthBound w) v)
    (hsup : op ≠ .ofLimbs → routeArrOp (.packed w) op = true)
    (hkeys : ∀ nilC consC, lc = some (nilC, consC) → nilC.key ≠ .arr ∧ consC.key ≠ .arr)
    (hno : ¬ ArrNoArrResult op) :
    ArrLitGates H lc op vs (widthBound w) := by
  obtain ⟨pv, hop⟩ := evalArr_ok_opEval he
  have hbody : ∀ a ℓ rc m (b : Own.Body), a = Own.RVal.loc ℓ → H.cell? ℓ = some (.live rc m b) →
      b.ctor.key = .arr → Own.natCell? m b = none → b.ctor = Fir.arrInfo b.fields.length :=
    fun _ _ _ _ _ _ hc hk hnn => arrBody_of_ready ready hc hk hnn
  have hnotArr : ∀ (a : Own.RVal) (n : Nat), a.natIn H = some n →
      ∀ xs, a.asArr H = some xs → ∀ x ∈ xs, LitBelow (widthBound w) x := by
    intro a n hn xs hxs
    rw [asArr_none_of_natIn hn] at hxs
    cases hxs
  have hnotListNat : ∀ (a : Own.RVal) (n : Nat), a.natIn H = some n →
      ∀ nilC consC xs, lc = some (nilC, consC) → a.asList nilC consC H = some xs →
        ∀ x ∈ xs, LitBelow (widthBound w) x := by
    intro a n hn nilC consC xs hlc hxs
    have hk := hkeys nilC consC hlc
    rw [asList_none_of_natIn hk.1 hk.2 hn] at hxs
    cases hxs
  have hnotListArr : ∀ (a : Own.RVal) (ys : List Own.RVal), a.asArr H = some ys →
      ∀ nilC consC xs, lc = some (nilC, consC) → a.asList nilC consC H = some xs →
        ∀ x ∈ xs, LitBelow (widthBound w) x := by
    intro a ys hys nilC consC xs hlc hxs
    have hk := hkeys nilC consC hlc
    exact (asArr_asList_false hk.1 hk.2 hys hxs).elim
  have hnotArrLit : ∀ (a : Own.RVal), LitBelow (widthBound w) a →
      ∀ xs, a.asArr H = some xs → ∀ x ∈ xs, LitBelow (widthBound w) x := by
    intro a hl xs hxs
    rw [litBelow_asArr_none hl] at hxs
    cases hxs
  have hnotListLit : ∀ (a : Own.RVal), LitBelow (widthBound w) a →
      ∀ nilC consC xs, lc = some (nilC, consC) → a.asList nilC consC H = some xs →
        ∀ x ∈ xs, LitBelow (widthBound w) x := by
    intro a hl nilC consC xs _ hxs
    rw [litBelow_asList_none hl] at hxs
    cases hxs
  refine ⟨hstored, ?_, ?_, ?_⟩
  · -- `arr` gate
    intro a ha xs hxs x hx
    cases op with
    | empty => exact absurd (.inl rfl) hno
    | size => exact absurd (.inr (.inl rfl)) hno
    | get => exact absurd (.inr (.inr (.inl rfl))) hno
    | toList => exact absurd (.inr (.inr (.inr (.inl rfl)))) hno
    | ofLimbs => exact absurd (.inr (.inr (.inr (.inr rfl)))) hno
    | replicate =>
      rcases vs with _ | ⟨n, _ | ⟨v, _ | ⟨_, _⟩⟩⟩ <;> simp only [List.map, Src.ArrOp.eval] at hop
      all_goals try (cases hop; done)
      split at hop
      · next m hm =>
        have hn := pval_asNat_some hm
        have hv : LitBelow (widthBound w) v := hstored v (by simp [storedArgs])
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hnotArr _ _ hn xs hxs x hx
        · exact hnotArrLit _ hv xs hxs x hx
      · cases hop
    | set =>
      rcases vs with _ | ⟨arr, _ | ⟨idx, _ | ⟨v, _ | ⟨_, _⟩⟩⟩⟩ <;>
        simp only [List.map, Src.ArrOp.eval] at hop
      all_goals try (cases hop; done)
      split at hop
      · next qs m _ hm =>
        have hn := pval_asNat_some hm
        have hv : LitBelow (widthBound w) v := hstored v (by simp [storedArgs])
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact hp.asArr hkIn (hbody a) xs hxs x hx
        · exact hnotArr _ _ hn xs hxs x hx
        · exact hnotArrLit _ hv xs hxs x hx
      · cases hop
    | push =>
      rcases vs with _ | ⟨arr, _ | ⟨v, _ | ⟨_, _⟩⟩⟩ <;> simp only [List.map, Src.ArrOp.eval] at hop
      all_goals try (cases hop; done)
      have hv : LitBelow (widthBound w) v := hstored v (by simp [storedArgs])
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hp.asArr hkIn (hbody a) xs hxs x hx
      · exact hnotArrLit _ hv xs hxs x hx
    | pop =>
      rcases vs with _ | ⟨arr, _ | ⟨_, _⟩⟩ <;> simp only [List.map, Src.ArrOp.eval] at hop
      all_goals try (cases hop; done)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      exact hp.asArr hkIn (hbody a) xs hxs x hx
    | append =>
      rcases vs with _ | ⟨arr1, _ | ⟨arr2, _ | ⟨_, _⟩⟩⟩ <;>
        simp only [List.map, Src.ArrOp.eval] at hop
      all_goals try (cases hop; done)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hp.asArr hkIn.1 (hbody a) xs hxs x hx
      · exact hp.asArr hkIn.2 (hbody a) xs hxs x hx
    | extract =>
      rcases vs with _ | ⟨arr, _ | ⟨s, _ | ⟨e, _ | ⟨_, _⟩⟩⟩⟩ <;>
        simp only [List.map, Src.ArrOp.eval] at hop
      all_goals try (cases hop; done)
      split at hop
      · next _ ms me _ hms hme =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact hp.asArr hkIn (hbody a) xs hxs x hx
        · exact hnotArr _ _ (pval_asNat_some hms) xs hxs x hx
        · exact hnotArr _ _ (pval_asNat_some hme) xs hxs x hx
      · cases hop
    | copySlice =>
      rcases vs with _ | ⟨sA, _ | ⟨sO, _ | ⟨dA, _ | ⟨dO, _ | ⟨ln, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
        simp only [List.map, Src.ArrOp.eval] at hop
      all_goals try (cases hop; done)
      split at hop
      · next _ mso _ mdo mln _ hso _ hdo hln =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl
        · exact hp.asArr hkIn.1 (hbody a) xs hxs x hx
        · exact hnotArr _ _ (pval_asNat_some hso) xs hxs x hx
        · exact hp.asArr hkIn.2 (hbody a) xs hxs x hx
        · exact hnotArr _ _ (pval_asNat_some hdo) xs hxs x hx
        · exact hnotArr _ _ (pval_asNat_some hln) xs hxs x hx
      · cases hop
    | ofList =>
      rcases vs with _ | ⟨vL, _ | ⟨_, _⟩⟩ <;> simp only [List.map, Src.ArrOp.eval] at hop
      all_goals try (cases hop; done)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      split at hop
      · next ps hps =>
        cases hlc : lc with
        | none => simp [Own.pmodel, hlc] at hps
        | some p =>
          obtain ⟨nilC, consC⟩ := p
          simp only [Own.pmodel, hlc, Own.PVal.asList, Option.map_eq_some_iff] at hps
          obtain ⟨ys, hys, -⟩ := hps
          have hk := hkeys nilC consC hlc
          exact (asArr_asList_false hk.1 hk.2 hxs hys).elim
      · cases hop
    | toLimbs =>
      rcases vs with _ | ⟨n, _ | ⟨_, _⟩⟩ <;> simp only [List.map, Src.ArrOp.eval] at hop
      all_goals try (cases hop; done)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      split at hop
      · next m hm => exact hnotArr _ _ (pval_asNat_some hm) xs hxs x hx
      · cases hop
  · -- `list` gate
    intro l hl nilC consC xs hlc hxs x hx
    cases op with
    | empty => exact absurd (.inl rfl) hno
    | size => exact absurd (.inr (.inl rfl)) hno
    | get => exact absurd (.inr (.inr (.inl rfl))) hno
    | toList => exact absurd (.inr (.inr (.inr (.inl rfl)))) hno
    | ofLimbs => exact absurd (.inr (.inr (.inr (.inr rfl)))) hno
    | replicate =>
      rcases vs with _ | ⟨n, _ | ⟨v, _ | ⟨_, _⟩⟩⟩ <;> simp only [List.map, Src.ArrOp.eval] at hop
      all_goals try (cases hop; done)
      split at hop
      · next m hm =>
        have hv : LitBelow (widthBound w) v := hstored v (by simp [storedArgs])
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact hnotListNat _ _ (pval_asNat_some hm) nilC consC xs hlc hxs x hx
        · exact hnotListLit _ hv nilC consC xs hlc hxs x hx
      · cases hop
    | set =>
      rcases vs with _ | ⟨arr, _ | ⟨idx, _ | ⟨v, _ | ⟨_, _⟩⟩⟩⟩ <;>
        simp only [List.map, Src.ArrOp.eval] at hop
      all_goals try (cases hop; done)
      split at hop
      · next qs m hq hm =>
        obtain ⟨ys, hys⟩ := pval_asArr_some hq
        have hv : LitBelow (widthBound w) v := hstored v (by simp [storedArgs])
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · exact hnotListArr _ ys hys nilC consC xs hlc hxs x hx
        · exact hnotListNat _ _ (pval_asNat_some hm) nilC consC xs hlc hxs x hx
        · exact hnotListLit _ hv nilC consC xs hlc hxs x hx
      · cases hop
    | push =>
      rcases vs with _ | ⟨arr, _ | ⟨v, _ | ⟨_, _⟩⟩⟩ <;> simp only [List.map, Src.ArrOp.eval] at hop
      all_goals try (cases hop; done)
      split at hop
      · next qs hq =>
        obtain ⟨ys, hys⟩ := pval_asArr_some hq
        have hv : LitBelow (widthBound w) v := hstored v (by simp [storedArgs])
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact hnotListArr _ ys hys nilC consC xs hlc hxs x hx
        · exact hnotListLit _ hv nilC consC xs hlc hxs x hx
      · cases hop
    | pop =>
      rcases vs with _ | ⟨arr, _ | ⟨_, _⟩⟩ <;> simp only [List.map, Src.ArrOp.eval] at hop
      all_goals try (cases hop; done)
      split at hop
      · next qs hq =>
        obtain ⟨ys, hys⟩ := pval_asArr_some hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl
        exact hnotListArr _ ys hys nilC consC xs hlc hxs x hx
      · cases hop
    | append =>
      rcases vs with _ | ⟨arr1, _ | ⟨arr2, _ | ⟨_, _⟩⟩⟩ <;>
        simp only [List.map, Src.ArrOp.eval] at hop
      all_goals try (cases hop; done)
      split at hop
      · next qs1 qs2 hq1 hq2 =>
        obtain ⟨ys1, hys1⟩ := pval_asArr_some hq1
        obtain ⟨ys2, hys2⟩ := pval_asArr_some hq2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact hnotListArr _ ys1 hys1 nilC consC xs hlc hxs x hx
        · exact hnotListArr _ ys2 hys2 nilC consC xs hlc hxs x hx
      · cases hop
    | extract =>
      rcases vs with _ | ⟨arr, _ | ⟨s, _ | ⟨e, _ | ⟨_, _⟩⟩⟩⟩ <;>
        simp only [List.map, Src.ArrOp.eval] at hop
      all_goals try (cases hop; done)
      split at hop
      · next qs ms me hq hms hme =>
        obtain ⟨ys, hys⟩ := pval_asArr_some hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · exact hnotListArr _ ys hys nilC consC xs hlc hxs x hx
        · exact hnotListNat _ _ (pval_asNat_some hms) nilC consC xs hlc hxs x hx
        · exact hnotListNat _ _ (pval_asNat_some hme) nilC consC xs hlc hxs x hx
      · cases hop
    | copySlice =>
      rcases vs with _ | ⟨sA, _ | ⟨sO, _ | ⟨dA, _ | ⟨dO, _ | ⟨ln, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
        simp only [List.map, Src.ArrOp.eval] at hop
      all_goals try (cases hop; done)
      split at hop
      · next qs1 mso qs2 mdo mln hq1 hso hq2 hdo hln =>
        obtain ⟨ys1, hys1⟩ := pval_asArr_some hq1
        obtain ⟨ys2, hys2⟩ := pval_asArr_some hq2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl
        · exact hnotListArr _ ys1 hys1 nilC consC xs hlc hxs x hx
        · exact hnotListNat _ _ (pval_asNat_some hso) nilC consC xs hlc hxs x hx
        · exact hnotListArr _ ys2 hys2 nilC consC xs hlc hxs x hx
        · exact hnotListNat _ _ (pval_asNat_some hdo) nilC consC xs hlc hxs x hx
        · exact hnotListNat _ _ (pval_asNat_some hln) nilC consC xs hlc hxs x hx
      · cases hop
    | ofList =>
      rcases vs with _ | ⟨vL, _ | ⟨_, _⟩⟩ <;> simp only [List.map, Src.ArrOp.eval] at hop
      all_goals try (cases hop; done)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl
      have hpm : (Own.pmodel H lc).asList (.val l) = some (xs.map .val) := by
        simp [Own.pmodel, hlc, Own.PVal.asList, hxs]
      obtain ⟨n, rfl, hn⟩ := hkIn w rfl xs hpm x hx
      exact ⟨n, hn, rfl⟩
    | toLimbs =>
      rcases vs with _ | ⟨n, _ | ⟨_, _⟩⟩ <;> simp only [List.map, Src.ArrOp.eval] at hop
      all_goals try (cases hop; done)
      split at hop
      · next m hm =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl
        exact hnotListNat _ _ (pval_asNat_some hm) nilC consC xs hlc hxs x hx
      · cases hop
  · -- `limbs` gate
    intro htl
    subst htl
    have hr := hsup (by decide)
    cases w with
    | w64 => exact Nat.le_refl _
    | w8 | w16 | w32 => simp [routeArrOp, Rt.Rc.Array.supportedArrOp] at hr

end IxCC.Cfg.Rc.Proof.Array.Cells
