import IxCC.Cfg.Rc.Proof.Physical.Bridge.NoNatCell
import IxCC.Cfg.Rc.Semantics
import IxCC.Own.Plain.Proof.Owned.Rhs

/-! # The scalar primitive in the big-`Nat` mode, with no natural's cell (lane N, R-2b-1)

In the big mode a scalar primitive is `Own.Plain.evalPrim`: below `Own.natCellMin` (or for a word,
or a `Bool`) its result is the literal the default mode computes and the heap is unchanged, so
`NoNatCell` is kept; at or above it the model places a fresh natural's cell (`placeNat`) while the
machine's tagged primitive stops with `natOverflow` at `2^63`, a target resource failure, which
every simulation admits (`Sem.Result.Refines.resource`). On a heap with no natural's cell every
operand is read as the literal it is (`Own.NoNatCell.natArgsIn_eq`), so the source's arguments, the
default mode's `Own.primResult` and the big mode's `evalPrim` agree (`evalPrim_of_primResult`), and
`Cfg.Rc.step` in the big mode makes the corresponding step (`step_prim_true`). The default mode's
lemmas that read a primitive's operands (`Values.natArgs_den`, `primResult_immUniq`,
`primResult_args_immUniq`) hold in either mode on such a heap (`…N`), from the heap's default
reading (`Own.Heap.toDefault`). -/

set_option autoImplicit false

namespace IxCC.Own

variable {nc : Bool}

/-- On a heap with no natural's cell the operands read as naturals are the literal ones. -/
theorem NoNatCell.natArgsIn_eq {H : Heap nc} (hno : NoNatCell H) :
    ∀ vs : List RVal, Own.Plain.natArgsIn H vs = Own.natArgs vs
  | [] => rfl
  | v :: vs => by
    have ih := hno.natArgsIn_eq vs
    cases v with
    | lit l =>
      cases l with
      | nat n =>
        cases hv : Own.natArgs vs <;> simp [Own.Plain.natArgsIn, RVal.natIn, ih, hv, Own.natArgs]
      | str s => cases nc <;> simp [Own.Plain.natArgsIn, RVal.natIn, Own.natArgs]
    | loc ℓ =>
      have hn : RVal.natIn H (.loc ℓ) = none := by
        cases h : RVal.natIn H (.loc ℓ) with
        | none => rfl
        | some n => cases hno.natIn_lit h
      simp [Own.Plain.natArgsIn, hn, Own.natArgs]
    | ctor0 _ => cases nc <;> simp [Own.Plain.natArgsIn, RVal.natIn, Own.natArgs]
    | erased => cases nc <;> simp [Own.Plain.natArgsIn, RVal.natIn, Own.natArgs]

end IxCC.Own

namespace IxCC.Own.Plain

variable {nc : Bool}

/-- `Values.natArgs_den` in either mode, on a heap with no natural's cell. -/
theorem natArgs_denN {H : Heap nc} (hno : NoNatCell H) {vs : List RVal} {ws : List Fir.Val}
    (h : Sem.Forall2 (Proof.Den H) vs ws) : Own.natArgs vs = Fir.natArgs ws :=
  Values.natArgs_den (hno.dens_iff.mp h)

/-- `primResult_immUniq` in either mode, on a heap with no natural's cell. -/
theorem primResult_immUniqN {F : Fir.Program} {H : Heap nc} (hno : NoNatCell H)
    {op : Lam.Prim} {vs : List RVal} {ws : List Fir.Val} {w : Fir.Val}
    (hpins : BoolPinsOk F) (hargs : Sem.Forall2 (Proof.Den H) vs ws)
    (hp : op.isArr = false) (hresult : Fir.primResult F op ws = .ok w) :
    ∃ v, Own.primResult { ctors := F.ctors, known := F.known } op vs = .ok v ∧
      Proof.Den H v w ∧ ImmUniq F.ctors v := by
  obtain ⟨v, hr, hd, hi⟩ := primResult_immUniq hpins (hno.dens_iff.mp hargs) hp hresult
  exact ⟨v, hr, hno.den_iff.mpr hd, hi⟩

/-- `primResult_args_immUniq` in either mode, on a heap with no natural's cell. -/
theorem primResult_args_immUniqN {F : Fir.Program} {H : Heap nc} (hno : NoNatCell H)
    {op : Lam.Prim} {vs : List RVal} {ws : List Fir.Val} {w : Fir.Val}
    (hargs : Sem.Forall2 (Proof.Den H) vs ws) (hp : op.isArr = false)
    (hresult : Fir.primResult F op ws = .ok w) :
    ∀ v ∈ vs, ImmUniq F.ctors v :=
  primResult_args_immUniq (hno.dens_iff.mp hargs) hp hresult

/-- **The big mode's scalar primitive on a heap with no natural's cell**: where the default mode's
`Own.primResult` gives `v`, `evalPrim` gives `v` in the same heap, unless `v` is a natural at or
above `Own.natCellMin` of a non-word primitive, which `evalPrim` places in a fresh cell. -/
theorem evalPrim_of_primResult {T : Own.Tables} {H : Heap nc} (hno : NoNatCell H)
    {op : Lam.Prim} {vs : List RVal} {v : RVal} (hr : Own.primResult T op vs = .ok v) :
    (evalPrim T H op vs = .ok (v, H) ∧
        ∀ n, v = .lit (.nat n) → n < natCellMin ∨ op.isWord = true) ∨
      (∃ n, v = .lit (.nat n) ∧ natCellMin ≤ n ∧ op.isWord = false ∧
        evalPrim T H op vs = .ok (H.alloc .rc (natBody n))) := by
  unfold Own.primResult at hr
  unfold evalPrim
  rw [hno.natArgsIn_eq]
  cases hn : Own.natArgs vs with
  | none => simp [hn] at hr
  | some ns =>
    simp only [hn] at hr ⊢
    cases hs : op.sem ns with
    | none => simp [hs] at hr
    | some pr =>
      cases pr with
      | nat n =>
        simp only [hs, Sem.Result.ok.injEq] at hr ⊢
        subst v
        cases hw : op.isWord with
        | true => exact .inl ⟨by simp [hw], fun _ _ => .inr rfl⟩
        | false =>
          by_cases hlt : n < natCellMin
          · refine .inl ⟨by simp [hw, placeNat, hlt], fun m hm => ?_⟩
            cases hm; exact .inl hlt
          · exact .inr ⟨n, rfl, by omega, rfl, by simp [hw, placeNat, hlt]⟩
      | bool b =>
        simp only [hs] at hr ⊢
        cases hc : (if b then T.known.boolTrue else T.known.boolFalse) with
        | none => simp [hc] at hr
        | some c =>
          simp only [hc] at hr ⊢
          refine .inl ⟨by rw [hr]; rfl, fun n hv => ?_⟩
          subst hv
          unfold Own.ctor0Of at hr
          cases ho : Fir.CtorInfo.ofKey T.ctors c with
          | none => simp [ho, Sem.Result.ofOption] at hr
          | some info =>
            simp only [ho] at hr
            split at hr <;> simp [Sem.Result.ofOption] at hr

/-- Below `Own.natCellMin` the big mode's scalar primitive keeps the heap, so it keeps
`NoNatCell`. -/
theorem evalPrim_keeps_noNatCell {T : Own.Tables} {H H' : Heap nc} (hno : NoNatCell H)
    {op : Lam.Prim} {vs : List RVal} {v : RVal} (hr : Own.primResult T op vs = .ok v)
    (small : ∀ n, v = .lit (.nat n) → n < natCellMin ∨ op.isWord = true)
    (he : evalPrim T H op vs = .ok (v, H')) : H' = H ∧ NoNatCell H' := by
  rcases evalPrim_of_primResult hno hr with ⟨he', _⟩ | ⟨n, rfl, hge, hw, _⟩
  · rw [he'] at he
    cases he
    exact ⟨rfl, hno⟩
  · rcases small n rfl with hlt | hw'
    · exact absurd hge (Nat.not_le.mpr hlt)
    · rw [hw] at hw'; cases hw'

end IxCC.Own.Plain

namespace IxCC.Cfg.Rc

open IxCC.Own (RVal Heap)

/-- **`Cfg.Rc.step` in the big mode at a scalar primitive**: `Own.Plain.evalPrim`'s result is
bound and its heap kept. -/
theorem step_prim_true {P : Program} {fr : Frame} {stk : List (Frame × Fir.Var)} {H H' : Heap true}
    {x : Fir.Var} {op : Lam.Prim} {args : List Fir.Arg} {rest : List Instr}
    {vs : List RVal} {v : RVal}
    (hr : fr.rest = .bind x (.fir (.prim op args)) :: rest) (harr : op.isArr = false)
    (hargs : Own.evalArgs fr.env args = some vs)
    (he : Own.Plain.evalPrim P.base.tables H op vs = .ok (v, H')) :
    step P (.run fr stk H) = .next (.run { fr with rest, env := fr.env.insert x v } stk H') false := by
  cases op with
  | arr _ => simp [Lam.Prim.isArr] at harr
  | _ => simp only [step, hr, reserved, isReuseOp, isEnsureUniqOp, Bool.false_eq_true, ↓reduceIte,
      hargs, he]

/-- **The big mode's scalar step on a heap with no natural's cell, below `Own.natCellMin`**: the
default mode's result in the same heap, which keeps `NoNatCell`. -/
theorem step_prim_true_small {P : Program} {fr : Frame} {stk : List (Frame × Fir.Var)} {H : Heap true}
    (hno : Own.NoNatCell H) {x : Fir.Var} {op : Lam.Prim} {args : List Fir.Arg}
    {rest : List Instr} {vs : List RVal} {v : RVal}
    (hr : fr.rest = .bind x (.fir (.prim op args)) :: rest) (harr : op.isArr = false)
    (hargs : Own.evalArgs fr.env args = some vs)
    (hres : Own.primResult P.base.tables op vs = .ok v)
    (small : ∀ n, v = .lit (.nat n) → n < Own.natCellMin ∨ op.isWord = true) :
    step P (.run fr stk H) = .next (.run { fr with rest, env := fr.env.insert x v } stk H) false := by
  rcases Own.Plain.evalPrim_of_primResult hno hres with ⟨he, _⟩ | ⟨n, rfl, hge, hw, _⟩
  · exact step_prim_true hr harr hargs he
  · rcases small n rfl with hlt | hw'
    · exact absurd hge (Nat.not_le.mpr hlt)
    · rw [hw] at hw'; cases hw'

/-- **The big mode's scalar step at or above `Own.natCellMin`**: the model places the natural's
cell, the only step that breaks `NoNatCell`; the machine has stopped with `natOverflow` there. -/
theorem step_prim_true_big {P : Program} {fr : Frame} {stk : List (Frame × Fir.Var)} {H : Heap true}
    (hno : Own.NoNatCell H) {x : Fir.Var} {op : Lam.Prim} {args : List Fir.Arg}
    {rest : List Instr} {vs : List RVal} {n : Nat}
    (hr : fr.rest = .bind x (.fir (.prim op args)) :: rest) (harr : op.isArr = false)
    (hargs : Own.evalArgs fr.env args = some vs)
    (hres : Own.primResult P.base.tables op vs = .ok (.lit (.nat n)))
    (hge : Own.natCellMin ≤ n) (hw : op.isWord = false) :
    step P (.run fr stk H) =
      .next (.run { fr with rest, env := fr.env.insert x (H.alloc .rc (Own.natBody n)).1 } stk
        (H.alloc .rc (Own.natBody n)).2) false := by
  rcases Own.Plain.evalPrim_of_primResult hno hres with ⟨_, small⟩ | ⟨m, hm, _, _, he⟩
  · rcases small n rfl with hlt | hw'
    · exact absurd hge (Nat.not_le.mpr hlt)
    · rw [hw] at hw'; cases hw'
  · cases hm
    exact step_prim_true hr harr hargs he

end IxCC.Cfg.Rc
