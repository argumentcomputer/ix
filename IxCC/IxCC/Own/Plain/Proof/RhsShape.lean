import IxCC.Own.Plain.Proof.Arrays

set_option autoImplicit false
namespace IxCC.Own.Plain
open Rc
open IxCC.Sem (Result)

theorem asCtor_bounded {H : Heap} (hh : HeapOk H) (K : Lam.Known)
    {v : RVal} {key : Key.CtorKey} {fields : List RVal}
    (hc : v.asCtor K H = some (key, fields)) : ValuesBounded H.size fields := by
  cases v with
  | loc l =>
    obtain ⟨rc, mode, body, lookup, ⟨n, _, hpeel⟩ | ⟨_, _, hbf⟩⟩ := Proof.asCtor_loc_inv hc
    · intro v hv
      obtain ⟨k, rfl⟩ := Proof.natPeel_fields hpeel v hv
      trivial
    · subst hbf
      intro v hv
      cases v with
      | loc k => exact Nat.lt_trans ((hh l rc mode body lookup).2.2.2.2 k hv) (Proof.cell?_some lookup)
      | _ => trivial
  | ctor0 c =>
    simp only [RVal.asCtor, Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    simp [ValuesBounded]
  | erased => cases hc
  | lit l =>
    cases l with
    | str s => cases hc
    | nat n =>
      cases n with
      | zero => cases hz : K.natZero <;> simp_all [RVal.asCtor, ValuesBounded]
      | succ n =>
        cases hs : K.natSucc <;> simp_all [RVal.asCtor, ValuesBounded, Bounded]
        rw [← hc.2]
        simp

theorem prim_bounded (T : Own.Tables) (n : Nat) {op : Lam.Prim} {args : List RVal} {v : RVal}
    (hop : Own.primResult T op args = .ok v) : Bounded n v := by
  cases hn : Own.natArgs args with
  | none => simp [Own.primResult, hn] at hop
  | some ns =>
    cases hp : op.sem ns with
    | none => simp [Own.primResult, hn, hp] at hop
    | some result =>
      cases result with
      | nat value => simp [Own.primResult, hn, hp] at hop; subst v; trivial
      | bool b =>
        cases hk : (if b then T.known.boolTrue else T.known.boolFalse) with
        | none => simp [Own.primResult, hn, hp, hk] at hop
        | some key =>
          cases hi : Fir.CtorInfo.ofKey T.ctors key with
          | none => simp [Own.primResult, hn, hp, hk, Own.ctor0Of, hi, Result.ofOption] at hop
          | some info =>
            cases hz : info.fieldless <;>
              simp [Own.primResult, hn, hp, hk, Own.ctor0Of, hi, hz, Result.ofOption] at hop
            subst v
            trivial

/-- A scalar primitive keeps the heap's shape: an immediate in the same heap, or a fresh natural's
leaf cell (one literal field). -/
theorem evalPrim_shape {T : Own.Tables} {H H' : Heap} {op : Lam.Prim} {vs : List RVal} {v : RVal}
    (hh : HeapOk H) (hop : evalPrim T H op vs = .ok (v, H')) :
    HeapOk H' ∧ H.size ≤ H'.size ∧ Bounded H'.size v := by
  unfold evalPrim at hop
  cases hn : natArgsIn H vs with
  | none => simp [hn] at hop
  | some ns =>
    simp only [hn] at hop
    cases hs : op.sem ns with
    | none => simp [hs] at hop
    | some pr =>
      cases pr with
      | nat n =>
        simp only [hs] at hop
        cases hw : op.isWord with
        | true =>
          simp only [hw, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hop
          rcases hop with ⟨rfl, rfl⟩
          exact ⟨hh, Nat.le_refl _, trivial⟩
        | false =>
          simp only [hw, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, placeNat] at hop
          by_cases hlt : n < natCellMin
          · simp only [hlt, ↓reduceIte, Prod.mk.injEq] at hop
            rcases hop with ⟨rfl, rfl⟩
            exact ⟨hh, Nat.le_refl _, trivial⟩
          · simp only [hlt, ↓reduceIte] at hop
            have hbody : BodyOk H.size (natBody n) :=
              ⟨rfl, by simp [natBody, natInfo, Fir.CtorInfo.arity], fun l hm => by simp [natBody] at hm⟩
            have hshape := heapOk_alloc hh hbody
            cases hop
            exact ⟨hshape, by simp [Heap.alloc, Heap.size], by simp [Heap.alloc, Heap.size, Bounded]⟩
      | bool b =>
        simp only [hs] at hop
        cases hk : (if b then T.known.boolTrue else T.known.boolFalse) with
        | none => simp [hk] at hop
        | some c =>
          cases hc : Own.ctor0Of T c with
          | none => simp [hk, hc, Result.ofOption, Result.map, Result.bind] at hop
          | some u =>
            simp only [hk, hc, Result.ofOption, Result.map, Result.ok.injEq, Prod.mk.injEq] at hop
            rcases hop with ⟨rfl, rfl⟩
            refine ⟨hh, Nat.le_refl _, ?_⟩
            unfold Own.ctor0Of at hc
            split at hc
            · split at hc
              · cases hc; trivial
              · cases hc
            · cases hc

theorem rhs_shape {H H' : Heap} {ρ : Own.Env} {T : Own.Tables} {rhs : Fir.Rhs} {v : RVal}
    (hh : HeapOk H) (henv : EnvBounded H.size ρ) (hop : evalRhs T ρ H rhs = .ok (v, H')) :
    HeapOk H' ∧ H.size ≤ H'.size ∧ Bounded H'.size v := by
  cases rhs with
  | arg a =>
    cases ha : Own.evalArg ρ a with
    | none => simp [evalRhs, Own.evalRhs, ha] at hop
    | some w =>
      simp only [evalRhs, Own.evalRhs, ha, Result.ok.injEq, Prod.mk.injEq] at hop
      rcases hop with ⟨rfl, rfl⟩
      exact ⟨hh, Nat.le_refl _, henv.arg ha⟩
  | ctor c args =>
    cases ha : Own.evalArgs ρ args with
    | none => simp [evalRhs, Own.evalRhs, ha] at hop
    | some fields =>
      by_cases hl : fields.length = c.arity
      · cases hz : c.fieldless with
        | true =>
          simp only [evalRhs, Own.evalRhs, ha, hl, hz, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hop
          rcases hop with ⟨rfl, rfl⟩
          exact ⟨hh, Nat.le_refl _, trivial⟩
        | false =>
          simp only [evalRhs, Own.evalRhs, ha, hl, hz, ↓reduceIte, Bool.false_eq_true,
            Result.ok.injEq] at hop
          have hp : 0 < c.arity := by simp only [Fir.CtorInfo.fieldless, beq_eq_false_iff_ne] at hz; omega
          have hbody : BodyOk H.size { ctor := c, fields } :=
            ⟨hl, hp, fun l hmem => henv.args args ha (.loc l) hmem⟩
          have hshape := heapOk_alloc hh hbody
          have hsize := Proof.alloc_size .rc H { ctor := c, fields }
          cases hop
          exact ⟨hshape, by simp [Heap.size], by simpa [Heap.alloc, Heap.size, Bounded]⟩
      · simp [evalRhs, Own.evalRhs, ha, hl] at hop
  | prim op args =>
    cases hpa : op.isArr with
    | true =>
      obtain ⟨a, rfl⟩ := Lam.Prim.isArr_eq_true hpa
      rw [evalRhs_arr] at hop
      cases ha : Own.evalArgs ρ args with
      | none => simp [ha, Result.ofOption, Result.bind] at hop
      | some values =>
        simp only [ha, Result.ofOption, Result.bind_ok] at hop
        exact evalArr_shape hh (henv.args args ha) hop
    | false =>
    rw [evalRhs_prim T ρ H hpa] at hop
    cases ha : Own.evalArgs ρ args with
    | none => simp [ha, Result.ofOption, Result.bind] at hop
    | some values =>
      simp only [ha, Result.ofOption, Result.bind_ok] at hop
      exact evalPrim_shape hh hop
  | proj x key i =>
    cases hx : ρ.get? x with
    | none => simp [evalRhs, Own.evalRhs, hx] at hop
    | some value =>
      cases hc : value.asCtor T.known H with
      | none => simp [evalRhs, Own.evalRhs, hx, hc] at hop
      | some pair =>
        obtain ⟨key', fields⟩ := pair
        by_cases hk : key' = key
        · cases hf : fields[i]? with
          | none => simp [evalRhs, Own.evalRhs, hx, hc, hk, hf, Result.ofOption, Result.map, Result.bind] at hop
          | some field =>
            simp only [evalRhs, Own.evalRhs, hx, hc, hk, ↓reduceIte, hf, Result.ofOption,
              Result.map, Result.bind, Result.ok.injEq, Prod.mk.injEq] at hop
            rcases hop with ⟨rfl, rfl⟩
            exact ⟨hh, Nat.le_refl _, asCtor_bounded hh T.known hc field (List.mem_of_getElem? hf)⟩
        · simp [evalRhs, Own.evalRhs, hx, hc, hk] at hop
  | call f args => simp [evalRhs, Own.evalRhs] at hop

end IxCC.Own.Plain
