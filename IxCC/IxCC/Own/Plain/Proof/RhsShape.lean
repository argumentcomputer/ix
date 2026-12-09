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
        by_cases hw : op.isWord = true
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

/-- The shape of an array primitive's result in either mode (`evalArrN`): `evalArr`'s, and for the
big-`Nat` mode's `ofLimbs` its natural placed by `placeNat`. -/
theorem evalArrN_shape {H H' : Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (hlc : ∀ nilC consC, lc = some (nilC, consC) → consC.arity = 2)
    {op : Src.ArrOp} {vs : List RVal} {v : RVal}
    (hh : HeapOk H) (hvs : ValuesBounded H.size vs) (hop : evalArrN H op vs lc = .ok (v, H')) :
    HeapOk H' ∧ H.size ≤ H'.size ∧ Bounded H'.size v := by
  by_cases hbase : nc = false ∨ op ≠ .ofLimbs
  · rw [evalArrN_base hbase] at hop
    exact evalArr_shape hlc hh hvs hop
  have hnc : nc = true := by
    have h : ¬nc = false := fun h => hbase (Or.inl h)
    simpa using h
  have hop' : op = .ofLimbs := Classical.byContradiction fun h => hbase (Or.inr h)
  subst hnc hop'
  rw [evalArrN_ofLimbs_true] at hop
  split at hop
  · rename_i n H₁ he
    obtain ⟨hh₁, hle₁, _⟩ := evalArr_shape hlc hh hvs he
    simp only [placeNat, Result.ok.injEq] at hop
    by_cases hlt : n < natCellMin
    · simp only [hlt, ↓reduceIte, Prod.mk.injEq] at hop
      obtain ⟨h1, h2⟩ := hop; subst h1; subst h2
      exact ⟨hh₁, hle₁, trivial⟩
    · simp only [hlt, ↓reduceIte] at hop
      have hbody : BodyOk H₁.size (natBody n) :=
        ⟨by simp [natBody, natInfo, Fir.CtorInfo.arity],
          by simp [natBody, natInfo, Fir.CtorInfo.arity],
          fun l hl => by simp [natBody] at hl⟩
      cases hop
      exact ⟨heapOk_alloc hh₁ hbody, by simp [Heap.size] at hle₁ ⊢; omega,
        by simp [Heap.size, Bounded]⟩
  · exact evalArr_shape hlc hh hvs hop

theorem rhs_shape {H H' : Heap nc} {ρ : Own.Env} {T : Own.Tables} {rhs : Fir.Rhs} {v : RVal}
    (hh : HeapOk H) (henv : EnvBounded H.size ρ) (hop : evalRhs T ρ H rhs = .ok (v, H')) :
    HeapOk H' ∧ H.size ≤ H'.size ∧ Bounded H'.size v := by
  cases rhs with
  | arg a =>
    rw [evalRhs_of_not_prim T ρ H (fun _ _ h => by cases h)] at hop
    cases ha : Own.evalArg ρ a with
    | none => simp [Own.evalRhs, ha] at hop
    | some w =>
      simp only [Own.evalRhs, ha, Result.ok.injEq, Prod.mk.injEq] at hop
      rcases hop with ⟨rfl, rfl⟩
      exact ⟨hh, Nat.le_refl _, henv.arg ha⟩
  | ctor c args =>
    rw [evalRhs_of_not_prim T ρ H (fun _ _ h => by cases h)] at hop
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
      rw [evalRhs_arrN] at hop
      cases ha : Own.evalArgs ρ args with
      | none => simp [ha, Result.ofOption, Result.bind] at hop
      | some values =>
        simp only [ha, Result.ofOption, Result.bind_ok] at hop
        exact evalArrN_shape (fun _ _ h => (Fir.listCtors_spec h).2.1) hh (henv.args args ha) hop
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
    rw [evalRhs_of_not_prim T ρ H (fun _ _ h => by cases h)] at hop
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
    rw [evalRhs_of_not_prim T ρ H (fun _ _ h => by cases h)] at hop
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

end IxCC.Own.Plain
