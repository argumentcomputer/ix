import IxCC.Own.Plain.Proof.Arrays

set_option autoImplicit false
namespace IxCC.Own.Plain

variable {nc : Bool}
open Rc
open IxCC.Sem (Result)

theorem asCtor_bounded {H : Heap nc} (hh : HeapOk H) (K : Lam.Known)
    {v : RVal} {key : Key.CtorKey} {fields : List RVal}
    (hc : v.asCtor K H = some (key, fields)) : ValuesBounded H.size fields := by
  cases v with
  | loc l =>
    obtain ⟨rc, mode, body, lookup, ⟨n, _, hc'⟩ | ⟨_, _, hbf⟩⟩ := Proof.asCtor_loc_inv hc
    · intro v hv
      obtain ⟨k, rfl⟩ := Proof.asCtor_lit_fields hc' v hv
      trivial
    · rw [← hbf]
      intro v hv
      cases v with
      | loc k => exact Nat.lt_trans ((hh l rc mode body lookup).2.2.2.2 k hv) (Proof.cell?_some lookup)
      | _ => trivial
  | ctor0 c =>
    simp only [RVal.asCtor, Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    simp [ValuesBounded]
  | erased => simp [RVal.asCtor] at hc
  | lit l =>
    cases l with
    | str s => simp [RVal.asCtor] at hc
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

/-- The shape of a scalar primitive's result in either mode (`evalPrim`): the heap unchanged and
an immediate, or a fresh natural's leaf cell (whose body, one literal under `natInfo`, has the
arity of its constructor). -/
theorem evalPrim_shape {H H' : Heap nc} {T : Own.Tables} {op : Lam.Prim} {vs : List RVal}
    {v : RVal} (hh : HeapOk H) (hop : evalPrim T H op vs = .ok (v, H')) :
    HeapOk H' ∧ H.size ≤ H'.size ∧ Bounded H'.size v := by
  unfold evalPrim at hop
  cases hn : natArgsIn H vs with
  | none => simp [hn] at hop
  | some ns =>
    simp only [hn] at hop
    cases hs : op.sem ns with
    | none => simp [hs] at hop
    | some r =>
      cases r with
      | nat n =>
        simp only [hs] at hop
        by_cases hw : scalarImmResult op = true
        · simp only [hw, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hop
          obtain ⟨h1, h2⟩ := hop; subst h1; subst h2
          exact ⟨hh, Nat.le_refl _, trivial⟩
        · simp only [hw, Bool.false_eq_true, ↓reduceIte, placeNat, Result.ok.injEq] at hop
          by_cases hlt : n < natCellMin
          · simp only [hlt, ↓reduceIte, Prod.mk.injEq] at hop
            obtain ⟨h1, h2⟩ := hop; subst h1; subst h2
            exact ⟨hh, Nat.le_refl _, trivial⟩
          · simp only [hlt, ↓reduceIte] at hop
            have hbody : BodyOk H.size (natBody n) :=
              ⟨by simp [natBody, natInfo, Fir.CtorInfo.arity],
                by simp [natBody, natInfo, Fir.CtorInfo.arity],
                fun l hl => by simp [natBody] at hl⟩
            cases hop
            exact ⟨heapOk_alloc hh hbody, by simp [Heap.size],
              by simp [Heap.size, Bounded]⟩
      | bool b =>
        simp only [hs] at hop
        cases hk : (if b then T.known.boolTrue else T.known.boolFalse) with
        | none => simp [hk] at hop
        | some key =>
          cases hi : Fir.CtorInfo.ofKey T.ctors key with
          | none => simp [hk, Own.ctor0Of, hi, Result.ofOption, Result.map, Result.bind] at hop
          | some info =>
            cases hz : info.fieldless <;>
              simp [hk, Own.ctor0Of, hi, hz, Result.ofOption, Result.map, Result.bind] at hop
            obtain ⟨h1, h2⟩ := hop; subst h1; subst h2
            exact ⟨hh, Nat.le_refl _, trivial⟩

/-- **A `Nat`-valued scalar primitive returns no literal from `natCellMin` on**, in either mode:
its result at or above `natCellMin` is a fresh natural's leaf cell (`placeNat`). So a literal at
or above `natCellMin` that a scalar primitive returns is a word (`scalarImmResult`). -/
theorem evalPrim_natValued_lit {H H' : Heap nc} {T : Own.Tables} {op : Lam.Prim}
    {vs : List RVal} {n : Nat} (hv : scalarImmResult op = false)
    (hop : evalPrim T H op vs = .ok (.lit (.nat n), H')) : n < natCellMin := by
  unfold evalPrim at hop
  cases hn : natArgsIn H vs with
  | none => simp [hn] at hop
  | some ns =>
    simp only [hn] at hop
    cases hs : op.sem ns with
    | none => simp [hs] at hop
    | some r =>
      cases r with
      | nat m =>
        simp only [hs, hv, Bool.false_eq_true, ↓reduceIte, placeNat] at hop
        by_cases hlt : m < natCellMin
        · simp only [hlt, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, RVal.lit.injEq,
            Lam.Lit.nat.injEq] at hop
          obtain ⟨rfl, _⟩ := hop
          exact hlt
        · simp [hlt, Heap.alloc] at hop
      | bool b =>
        simp only [hs] at hop
        cases hk : (if b then T.known.boolTrue else T.known.boolFalse) with
        | none => simp [hk] at hop
        | some key =>
          cases hi : Fir.CtorInfo.ofKey T.ctors key with
          | none => simp [hk, Own.ctor0Of, hi, Result.ofOption, Result.map, Result.bind] at hop
          | some info =>
            cases hz : info.fieldless <;>
              simp [hk, Own.ctor0Of, hi, hz, Result.ofOption, Result.map, Result.bind] at hop

theorem rhs_shape {H H' : Heap nc} {ρ : Own.Env} {T : Own.Tables} {rhs : Fir.Rhs} {v : RVal}
    (hh : HeapOk H) (henv : EnvBounded H.size ρ) (hop : evalRhs T ρ H rhs = .ok (v, H')) :
    HeapOk H' ∧ H.size ≤ H'.size ∧ Bounded H'.size v := by
  cases rhs with
  | arg a =>
    rw [evalRhs_of_not_prim T ρ H (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)] at hop
    cases ha : Own.evalArg ρ a with
    | none => simp [Own.evalRhs, ha] at hop
    | some w =>
      simp only [Own.evalRhs, ha, Result.ok.injEq, Prod.mk.injEq] at hop
      rcases hop with ⟨rfl, rfl⟩
      exact ⟨hh, Nat.le_refl _, henv.arg ha⟩
  | ctor c args =>
    rw [evalRhs_of_not_prim T ρ H (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)] at hop
    cases ha : Own.evalArgs ρ args with
    | none => simp [Own.evalRhs, ha] at hop
    | some fields =>
      by_cases hl : fields.length = c.arity
      · cases hz : c.fieldless with
        | true =>
          simp only [Own.evalRhs, ha, hl, hz, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hop
          rcases hop with ⟨rfl, rfl⟩
          exact ⟨hh, Nat.le_refl _, trivial⟩
        | false =>
          simp only [Own.evalRhs, ha, hl, hz, ↓reduceIte, Bool.false_eq_true,
            Result.ok.injEq] at hop
          have hp : 0 < c.arity := by simp only [Fir.CtorInfo.fieldless, beq_eq_false_iff_ne] at hz; omega
          have hbody : BodyOk H.size { ctor := c, fields } :=
            ⟨hl, hp, fun l hmem => henv.args args ha (.loc l) hmem⟩
          have hshape := heapOk_alloc hh hbody
          have hsize := Proof.alloc_size .rc H { ctor := c, fields }
          cases hop
          exact ⟨hshape, by simp [Heap.size], by simp [Heap.size, Bounded]⟩
      · simp [Own.evalRhs, ha, hl] at hop
  | prim op args =>
    cases hpa : op.isArr with
    | true =>
      obtain ⟨a, rfl⟩ := Lam.Prim.isArr_eq_true hpa
      rw [evalRhs_arr] at hop
      cases ha : Own.evalArgs ρ args with
      | none => simp [ha, Result.ofOption, Result.bind] at hop
      | some values =>
        simp only [ha, Result.ofOption, Result.bind_ok] at hop
        exact evalArr_shape (fun _ _ h => (Fir.listCtors_spec h).2.1) hh (henv.args args ha) hop
    | false =>
    cases nc with
    | false =>
      rw [evalRhs_of_not_arr T ρ H (r := .prim op args) hpa] at hop
      cases ha : Own.evalArgs ρ args with
      | none => simp [Own.evalRhs, ha] at hop
      | some values =>
        cases hp : Own.primResult T op values with
        | ok w =>
          simp only [Own.evalRhs, ha, hp, Result.map, Result.bind,
            Result.ok.injEq, Prod.mk.injEq] at hop
          rcases hop with ⟨rfl, rfl⟩
          exact ⟨hh, Nat.le_refl _, prim_bounded T H.size hp⟩
        | timeout | resource _ | trap | stuck =>
          simp [Own.evalRhs, ha, hp, Result.map, Result.bind] at hop
    | true =>
      rw [evalRhs_prim_true T ρ H hpa] at hop
      cases ha : Own.evalArgs ρ args with
      | none => simp [ha, Result.ofOption, Result.bind] at hop
      | some values =>
        simp only [ha, Result.ofOption, Result.bind_ok] at hop
        exact evalPrim_shape hh hop
  | proj x key i =>
    by_cases hs : nc = true ∧ (T.known.natSucc == some key && i == 0) = true
    · obtain ⟨rfl, hs⟩ := hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨hs, rfl⟩ := hs
      rw [evalRhs_proj_succ T ρ H hs] at hop
      cases hx : ρ.get? x with
      | none => simp [hx] at hop
      | some value =>
        simp only [hx] at hop
        cases hn : value.natIn H with
        | none =>
          simp only [hn, succField] at hop
          cases hc : value.asCtor T.known H with
          | none => simp [Own.evalRhs, hx, hc] at hop
          | some pair =>
            obtain ⟨key', fields⟩ := pair
            by_cases hk : key' = key
            · subst hk
              cases hf : fields[0]? with
              | none => simp [Own.evalRhs, hx, hc, hf, Result.ofOption, Result.map, Result.bind] at hop
              | some field =>
                simp only [Own.evalRhs, hx, hc, ↓reduceIte, hf, Result.ofOption, Result.map,
                  Result.bind_ok] at hop
                cases hi : Rc.inc H field 1 with
                | none => simp [hi] at hop
                | some H₂ =>
                  simp only [hi, Result.ok.injEq, Prod.mk.injEq] at hop
                  obtain ⟨rfl, rfl⟩ := hop
                  have hsz : H.size = H₂.size := (changeCount_sameBodies hi).1
                  refine ⟨changeCount_heapOk hh hi, Nat.le_of_eq hsz, ?_⟩
                  rw [← hsz]
                  exact asCtor_bounded hh T.known hc field (List.mem_of_getElem? hf)
            · simp [Own.evalRhs, hx, hc, hk] at hop
        | some n =>
          cases n with
          | zero => simp [hn] at hop
          | succ n =>
            simp only [hn] at hop
            exact evalPrim_shape hh hop
    rw [evalRhs_proj_of_not_succ T ρ H (by
      cases nc with
      | false => exact .inl rfl
      | true => exact .inr (by simpa using hs))] at hop
    cases hx : ρ.get? x with
    | none => simp [Own.evalRhs, hx] at hop
    | some value =>
      cases hc : value.asCtor T.known H with
      | none => simp [Own.evalRhs, hx, hc] at hop
      | some pair =>
        obtain ⟨key', fields⟩ := pair
        by_cases hk : key' = key
        · cases hf : fields[i]? with
          | none => simp [Own.evalRhs, hx, hc, hk, hf, Result.ofOption, Result.map, Result.bind] at hop
          | some field =>
            simp only [Own.evalRhs, hx, hc, hk, ↓reduceIte, hf, Result.ofOption,
              Result.map, Result.bind, Result.ok.injEq, Prod.mk.injEq] at hop
            rcases hop with ⟨rfl, rfl⟩
            exact ⟨hh, Nat.le_refl _, asCtor_bounded hh T.known hc field (List.mem_of_getElem? hf)⟩
        · simp [Own.evalRhs, hx, hc, hk] at hop
  | call f args =>
    rw [evalRhs_of_not_prim T ρ H (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)] at hop
    simp [Own.evalRhs] at hop

private theorem evalEnsureUnique_clone_eq {ρ : Own.Env} {H : Heap nc}
    {src l rc : Nat} {m : OMode} {b : Body} (hget : ρ.get? src = some (.loc l))
    (hcl : H.cell? l = some (.live rc m b)) (hnu : ¬(rc = 1 ∧ m = .dyn)) :
    evalEnsureUnique ρ H src =
      match incList H b.fields with
      | some H₁ =>
        let (r, H₂) := H₁.alloc .rc b
        Result.ofOption ((Rc.dropAll H₂ [.loc l]).map (r, ·))
      | none => .stuck := by
  cases rc with
  | zero => simp only [evalEnsureUnique, evalClone_eq, hget, hcl]; cases incList H b.fields <;> rfl
  | succ rc' =>
    cases rc' with
    | zero =>
      cases m with
      | dyn => exact absurd ⟨rfl, rfl⟩ hnu
      | static => simp only [evalEnsureUnique, evalClone_eq, hget, hcl]; cases incList H b.fields <;> rfl
    | succ _ => simp only [evalEnsureUnique, evalClone_eq, hget, hcl]; cases incList H b.fields <;> rfl

theorem evalEnsureUnique_shape {H H' : Heap nc} {ρ : Own.Env}
    {src : Fir.Var} {v : RVal} (hh : HeapOk H) (henv : EnvBounded H.size ρ)
    (hop : evalEnsureUnique ρ H src = .ok (v, H')) :
    HeapOk H' ∧ H.size ≤ H'.size ∧ Bounded H'.size v := by
  cases hget : ρ.get? src with
  | none => simp [evalEnsureUnique, hget] at hop
  | some u =>
    have hbu : Bounded H.size u := henv src u hget
    cases u with
    | lit _ | ctor0 _ | erased =>
      simp only [evalEnsureUnique, hget, Result.ok.injEq, Prod.mk.injEq] at hop
      obtain ⟨rfl, rfl⟩ := hop
      exact ⟨hh, Nat.le_refl _, hbu⟩
    | loc l =>
      cases hcl : H.cell? l with
      | none => simp [evalEnsureUnique, hget, hcl] at hop
      | some cell =>
        cases cell with
        | dead => simp [evalEnsureUnique, hget, hcl] at hop
        | live rc m b =>
          by_cases hu : rc = 1 ∧ m = .dyn
          · obtain ⟨rfl, rfl⟩ := hu
            simp only [evalEnsureUnique, hget, hcl, Result.ok.injEq, Prod.mk.injEq] at hop
            obtain ⟨rfl, rfl⟩ := hop
            exact ⟨hh, Nat.le_refl _, hbu⟩
          · rw [evalEnsureUnique_clone_eq hget hcl hu] at hop
            cases hinc : incList H b.fields with
            | none => simp [hinc] at hop
            | some H₁ =>
              simp only [hinc] at hop
              obtain ⟨hh₁, hsz₁⟩ := incList_shape hh hinc
              have hlt : l < H.size := Proof.cell?_some hcl
              have hcellOk := hh l rc m b hcl
              have hbodyOk : BodyOk H₁.size b :=
                ⟨hcellOk.2.2.1, hcellOk.2.2.2.1, fun k hk => by
                  have hkl := hcellOk.2.2.2.2 k hk
                  omega⟩
              have hh₂ : HeapOk (H₁.alloc .rc b).2 := heapOk_alloc hh₁ hbodyOk
              have hsz₂ : (H₁.alloc .rc b).2.size = H₁.size + 1 := Proof.alloc_size .rc H₁ b
              cases hdrop : Rc.dropAll (H₁.alloc .rc b).2 [.loc l] with
              | none => simp [hdrop, Result.ofOption] at hop
              | some H₃ =>
                simp only [hdrop, Option.map_some, Result.ofOption, Result.ok.injEq, Prod.mk.injEq] at hop
                obtain ⟨rfl, rfl⟩ := hop
                obtain ⟨hh₃, hsz₃⟩ := dropAll_shape (H₁.alloc .rc b).2 [.loc l] hh₂ hdrop
                have hloc : (H₁.alloc .rc b).1 = .loc H₁.size := Proof.alloc_fst .rc H₁ b
                refine ⟨hh₃, by omega, ?_⟩
                rw [hloc]; change H₁.size < H₃.size; omega

/-- **No `Nat.succ` constructor cell** in the big-`Nat` mode: every live cell that is not a natural
cell (`natCell?`) has a key other than `Nat.succ`'s. A natural is then a literal or a natural cell,
and a field-less `ctor0` under that key has no field to project. -/
def NatCtorFree (K : Lam.Known) (H : Heap true) : Prop :=
  ∀ ℓ rc m b, H.cell? ℓ = some (.live rc m b) → natCell? m b = none → K.natSucc ≠ some b.ctor.key

/-- Under `NatCtorFree`, the projection of `Nat.succ`'s field from a value that is not a natural
(`succField`, the third branch of `evalRhs`'s projection in the big-`Nat` mode) never succeeds. -/
theorem succField_not_ok {T : Own.Tables} {ρ : Own.Env} {H : Heap true} {y : Fir.Var}
    {c : Key.CtorKey} {v : RVal} (free : NatCtorFree T.known H) (hs : T.known.natSucc = some c)
    (hy : ρ.get? y = some v) (hn : v.natIn H = none) (r : RVal × Heap true) :
    succField T ρ H y c ≠ .ok r := by
  intro h
  unfold succField at h
  simp only [Own.evalRhs, hy] at h
  cases v with
  | loc ℓ =>
    cases hcell : H.cell? ℓ with
    | none => simp [RVal.asCtor, hcell] at h
    | some cell =>
      cases cell with
      | dead => simp [RVal.asCtor, hcell] at h
      | live rc m b =>
        have hnc : natCell? m b = none := by simpa [RVal.natIn, hcell] using hn
        have hk := free ℓ rc m b hcell hnc
        simp only [RVal.asCtor, hcell, hnc] at h
        by_cases he : b.ctor.key = c
        · exact hk (he ▸ hs)
        · simp [he] at h
  | ctor0 c' =>
    by_cases hk : c'.key = c <;> simp [RVal.asCtor, hk, Result.ofOption, Result.map, Result.bind] at h
  | erased => simp [RVal.asCtor] at h
  | lit l =>
    cases l with
    | nat n => simp [RVal.natIn] at hn
    | str s => simp [RVal.asCtor] at h

end IxCC.Own.Plain
