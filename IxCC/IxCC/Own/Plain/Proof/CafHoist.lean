import IxCC.Own.Plain.CafHoist
import IxCC.Own.Plain.Proof.Sink

/-! # Soundness of Zero-Arity Pure CAF Hoisting (`IxCC.Own.Plain.Proof.CafHoist`)

Proves that `Own.Plain.CafHoist.run : Fir.Program → Fir.Program` preserves `size`,
`exports`, `ctors`, `known`, and exact `Fir.eval` semantics (`CafHoist.run_sim :
Sim Eq (fun k => k + 1) (firRun P i) (firRun (run P) i)`), with zero `sorry`
and zero new axioms. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.CafHoist

open IxCC.Fir
open IxCC.Sem (Result Sim Forall2 Lang)

private theorem nm_get?_insert_self {α : Type} (m : Src.NatMap α) (k : Nat) (x : α) :
    (m.insert k x).get? k = some x :=
  Src.NatMap.get?_insert_self m k x

private theorem nm_get?_insert_ne {α : Type} {m : Src.NatMap α} {k k' : Nat} {x : α}
    (h : k' ≠ k) : (m.insert k x).get? k' = m.get? k' :=
  Src.NatMap.get?_insert_ne m x h

private theorem nm_get?_erase_self {α : Type} (m : Src.NatMap α) (k : Nat) :
    (m.erase k).get? k = none := by
  unfold Src.NatMap.erase
  rw [Src.NatMap.get?_setF _ _ _ _ _ (Nat.lt_succ_self k)]
  simp

private theorem nm_get?_erase_ne {α : Type} {m : Src.NatMap α} {k k' : Nat}
    (h : k' ≠ k) : (m.erase k).get? k' = m.get? k' := by
  unfold Src.NatMap.erase
  rw [Src.NatMap.get?_setF _ _ _ _ _ (Nat.lt_succ_self k)]
  simp [h]

/-! ## Structural metadata preservation -/

theorem mapWithKeyAux_get? {α β : Type} (f : Nat → α → β) :
    ∀ (m : Src.NatMap α) (k w n : Nat),
      (mapWithKeyAux f k w m).get? n = (m.get? n).map (f (k + w * n))
  | .leaf, _, _, _ => rfl
  | .node v z o, k, w, n => by
    cases n with
    | zero => simp [mapWithKeyAux, Src.NatMap.get?]
    | succ n' =>
      by_cases he : (n' + 1) % 2 = 0
      · simp only [mapWithKeyAux, Src.NatMap.get?, Nat.add_eq_zero_iff, Nat.one_ne_zero,
          and_false, ↓reduceIte, beq_iff_eq, he]
        rw [mapWithKeyAux_get? f z k (2 * w) ((n' + 1) / 2)]
        have hdiv : 2 * ((n' + 1) / 2) = n' + 1 := by omega
        have hmul : 2 * w * ((n' + 1) / 2) = w * (n' + 1) := by
          calc 2 * w * ((n' + 1) / 2) = w * (2 * ((n' + 1) / 2)) := by
                rw [Nat.mul_comm 2 w, Nat.mul_assoc]
            _ = w * (n' + 1) := by rw [hdiv]
        rw [hmul]
      · simp only [mapWithKeyAux, Src.NatMap.get?, Nat.add_eq_zero_iff, Nat.one_ne_zero,
          and_false, ↓reduceIte, beq_iff_eq, he]
        rw [mapWithKeyAux_get? f o (k + w) (2 * w) ((n' + 1) / 2)]
        have hdiv : 2 * ((n' + 1) / 2) + 1 = n' + 1 := by omega
        have hmul : k + w + 2 * w * ((n' + 1) / 2) = k + w * (n' + 1) := by
          calc k + w + 2 * w * ((n' + 1) / 2)
              = k + (w * (2 * ((n' + 1) / 2)) + w) := by
                rw [Nat.mul_comm 2 w, Nat.mul_assoc]; omega
            _ = k + w * (2 * ((n' + 1) / 2) + 1) := by rw [Nat.mul_succ]
            _ = k + w * (n' + 1) := by rw [hdiv]
        rw [hmul]

theorem applyPlan_size (P : Program) (plan : Plan) : (applyPlan P plan).size = P.size := rfl
theorem applyPlan_exports (P : Program) (plan : Plan) : (applyPlan P plan).exports = P.exports := rfl
theorem applyPlan_ctors (P : Program) (plan : Plan) : (applyPlan P plan).ctors = P.ctors := rfl
theorem applyPlan_known (P : Program) (plan : Plan) : (applyPlan P plan).known = P.known := rfl

theorem applyPlan_fun? (P : Program) (plan : Plan) (f : FunId) :
    (applyPlan P plan).fun? f = (P.fun? f).map (transformFun P plan f) := by
  unfold applyPlan Program.fun?
  simpa using mapWithKeyAux_get? (transformFun P plan) P.funs 0 1 f

theorem run_size (P : Program) : (run P).size = P.size := by
  unfold run; cases buildPlan P <;> rfl

theorem run_exports (P : Program) : (run P).exports = P.exports := by
  unfold run; cases buildPlan P <;> rfl

theorem run_ctors (P : Program) : (run P).ctors = P.ctors := by
  unfold run; cases buildPlan P <;> rfl

theorem run_known (P : Program) : (run P).known = P.known := by
  unfold run; cases buildPlan P <;> rfl

theorem applyPlan_evalRhs (P : Program) (plan : Plan) (ρ : Env) (r : Rhs) :
    evalRhs (applyPlan P plan) ρ r = evalRhs P ρ r := by
  cases r <;> rfl

/-! ## Helper lemmas on `indexOf`, `freshBase`, `maxCodeVar`, and environments -/

private theorem indexOf_some {x : FunId} :
    ∀ {xs : List FunId} {i : Nat}, indexOf x xs = some i → xs[i]? = some x
  | [], _, h => by simp [indexOf] at h
  | y :: ys, i, h => by
    simp only [indexOf] at h
    split at h
    · next heq =>
      simp only [beq_iff_eq] at heq; subst heq
      cases h; rfl
    · cases hi : indexOf x ys with
      | none => simp [hi] at h
      | some j =>
        simp only [hi, Option.map_some, Option.some.injEq] at h
        subst h
        exact indexOf_some (xs := ys) hi

private theorem indexOf_mem {x : FunId} :
    ∀ {xs : List FunId}, xs.contains x = true → ∃ i, indexOf x xs = some i ∧ xs[i]? = some x
  | [] => by intro h; simp at h
  | y :: ys => by
    intro h
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at h
    by_cases hxy : y = x
    · subst hxy; exact ⟨0, by simp [indexOf], rfl⟩
    · have hmem : ys.contains x = true := by
        rcases h with rfl | hm
        · exact absurd rfl hxy
        · exact hm
      obtain ⟨j, hj, hget⟩ := indexOf_mem hmem
      refine ⟨j + 1, ?_, hget⟩
      simp [indexOf, hxy, hj]

private theorem indexOf_lt {x : FunId} {xs : List FunId} {i : Nat}
    (h : indexOf x xs = some i) : i < xs.length := by
  have hget := indexOf_some h
  exact Nat.lt_of_not_le fun hge => by
    rw [List.getElem?_eq_none hge] at hget
    cases hget

private theorem arg_eval_lt {a : Arg} {ρ₁ ρ₂ : Env} {base : Nat}
    (hag : ∀ x < base, ρ₁.get? x = ρ₂.get? x) (hmax : maxArgVar a < base) :
    a.eval ρ₁ = a.eval ρ₂ := by
  cases a with
  | var x => exact hag x hmax
  | lit _ | erased => rfl

private theorem evalArgs_lt {as : List Arg} {ρ₁ ρ₂ : Env} {base : Nat}
    (hag : ∀ x < base, ρ₁.get? x = ρ₂.get? x) (hmax : maxArgsVar as < base) :
    evalArgs ρ₁ as = evalArgs ρ₂ as := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    simp only [maxArgsVar] at hmax
    simp only [evalArgs, arg_eval_lt (a := a) hag (by omega), ih (by omega)]

private theorem evalArgs_append {ρ : Env} :
    ∀ {as₁ as₂ : List Arg} {vs₁ vs₂ : List Val},
      evalArgs ρ as₁ = some vs₁ → evalArgs ρ as₂ = some vs₂ →
      evalArgs ρ (as₁ ++ as₂) = some (vs₁ ++ vs₂)
  | [], _, _, _, h1, h2 => by
    simp [evalArgs] at h1; subst h1; simpa using h2
  | a :: as₁, as₂, vs₁, vs₂, h1, h2 => by
    simp only [evalArgs] at h1
    cases ha : a.eval ρ with
    | none => simp [ha] at h1
    | some v =>
      cases hrest : evalArgs ρ as₁ with
      | none => simp [ha, hrest] at h1
      | some vr =>
        simp only [ha, hrest, Option.some.injEq] at h1
        subst h1
        simp only [List.cons_append, evalArgs, ha, evalArgs_append hrest h2]

private theorem evalRhs_lt {Q : Program} {r : Rhs} {ρ₁ ρ₂ : Env} {base : Nat}
    (hag : ∀ x < base, ρ₁.get? x = ρ₂.get? x) (hmax : maxRhsVar r < base) :
    evalRhs Q ρ₁ r = evalRhs Q ρ₂ r := by
  cases r with
  | arg a => simp [evalRhs, arg_eval_lt hag hmax]
  | ctor c as => simp [evalRhs, evalArgs_lt hag hmax]
  | proj x c i => simp [evalRhs, hag x hmax]
  | prim op as => simp [evalRhs, evalArgs_lt hag hmax]
  | call _ _ => rfl

private theorem foldl_max_ge : ∀ (xs : List Nat) (acc : Nat), acc ≤ xs.foldl max acc
  | [], _ => Nat.le_refl _
  | x :: xs, acc => Nat.le_trans (Nat.le_max_left _ _) (foldl_max_ge xs (max acc x))

private theorem foldl_max_mem : ∀ {xs : List Nat} {acc x : Nat},
    x ∈ xs → x ≤ xs.foldl max acc
  | [], _, _, h => nomatch h
  | y :: ys, acc, x, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge ys _)
    · exact foldl_max_mem (xs := ys) hm

private theorem foldl_max_params_mem : ∀ {ps : List (Var × Rep)} {acc x : Nat} {r : Rep},
    (x, r) ∈ ps → x ≤ ps.foldl (fun m (y, _) => max m y) acc
  | [], _, _, _, h => nomatch h
  | (y, ry) :: ys, acc, x, r, h => by
    have hge : ∀ (zs : List (Var × Rep)) (a : Nat), a ≤ zs.foldl (fun m (z, _) => max m z) a := by
      intro zs; induction zs with
      | nil => intro a; exact Nat.le_refl a
      | cons z zs ih => intro a; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
    rcases List.mem_cons.mp h with heq | hm
    · cases heq; exact Nat.le_trans (Nat.le_max_right _ _) (hge ys _)
    · exact foldl_max_params_mem (ps := ys) hm

private theorem freshBase_gt_body (fd : Fun) : maxCodeVar fd.body < freshBase fd := by
  unfold freshBase; dsimp only; omega

private theorem bindAll_agree_lt {ρ₁ ρ₂ : Env} {base : Nat}
    (hag : ∀ x < base, ρ₁.get? x = ρ₂.get? x) :
    ∀ {ps : List Nat} {vs : List Val},
      ∀ x < base, (bindAll ρ₁ ps vs).get? x = (bindAll ρ₂ ps vs).get? x
  | [], _, x, hx => hag x hx
  | _ :: _, [], x, hx => hag x hx
  | p :: ps, v :: vs, x, hx => by
    apply bindAll_agree_lt (ρ₁ := ρ₁.insert p v) (ρ₂ := ρ₂.insert p v)
    · intro y hy
      by_cases hpy : y = p
      · subst hpy; simp [nm_get?_insert_self]
      · simp [nm_get?_insert_ne hpy, hag y hy]
    · exact hx

private theorem bindAll_preserve_ge {ρ : Env} {base : Nat} :
    ∀ {ps : List Nat} {vs : List Val},
      (∀ p ∈ ps, p < base) → ∀ x, base ≤ x → (bindAll ρ ps vs).get? x = ρ.get? x
  | [], _, _, x, _ => rfl
  | _ :: _, [], _, x, _ => rfl
  | p :: ps, v :: vs, hlt, x, hx => by
    have hp : p < base := hlt p (List.mem_cons_self ..)
    have hne : x ≠ p := by omega
    rw [bindAll, bindAll_preserve_ge (fun q hq => hlt q (List.mem_cons_of_mem _ hq)) x hx,
      nm_get?_insert_ne hne]

private theorem bindAll_preserve_lt {ρ : Env} {base : Nat} :
    ∀ {ps : List Nat} {vs : List Val},
      (∀ p ∈ ps, base ≤ p) → ∀ x < base, (bindAll ρ ps vs).get? x = ρ.get? x
  | [], _, _, x, _ => rfl
  | _ :: _, [], _, x, _ => rfl
  | p :: ps, v :: vs, hge, x, hx => by
    have hp : base ≤ p := hge p (List.mem_cons_self ..)
    have hne : x ≠ p := by omega
    rw [bindAll, bindAll_preserve_lt (fun q hq => hge q (List.mem_cons_of_mem _ hq)) x hx,
      nm_get?_insert_ne hne]

private theorem bindAll_append {ρ : Env} :
    ∀ {ps₁ ps₂ : List Var} {vs₁ vs₂ : List Val},
      ps₁.length = vs₁.length →
      bindAll ρ (ps₁ ++ ps₂) (vs₁ ++ vs₂) = bindAll (bindAll ρ ps₁ vs₁) ps₂ vs₂
  | [], _, [], _, _ => rfl
  | _ :: _, _, [], _, h => by simp at h
  | [], _, _ :: _, _, h => by simp at h
  | p :: ps₁, ps₂, v :: vs₁, vs₂, h => by
    simp only [List.cons_append, bindAll]
    exact bindAll_append (by simpa using h)

private theorem bindAll_preserve_neq {ρ : Env} {target : Nat} {val : Val} :
    ∀ (ks : List Var) (ws : List Val),
      ρ.get? target = some val →
      (∀ k ∈ ks, target ≠ k) →
      (bindAll ρ ks ws).get? target = some val
  | [], _, h, _ => h
  | _ :: _, [], h, _ => h
  | k :: ks, w :: ws, h, hne =>
    bindAll_preserve_neq ks ws
      (by rw [nm_get?_insert_ne (hne k (List.mem_cons_self ..)), h])
      (fun q hq => hne q (List.mem_cons_of_mem _ hq))

private theorem bindAll_range_get? (base : Nat) :
    ∀ (off : Nat) (ρ : Env) (vs : List Val) (i : Nat) (v : Val),
      vs[i]? = some v →
      (bindAll ρ ((List.range vs.length).map (fun j => base + off + j)) vs).get? (base + off + i) = some v
  | off, ρ, [], i, v, hi => by simp at hi
  | off, ρ, u :: us, i, v, hi => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [bindAll, Nat.add_zero]
    have hmap : ((List.range us.length).map ((fun j => base + off + j) ∘ Nat.succ)) =
        (List.range us.length).map (fun j => base + (off + 1) + j) := by
      apply List.map_congr_left
      intro j _; simp [Function.comp]; omega
    rw [hmap]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rw [Nat.add_zero]
      exact bindAll_preserve_neq _ us (nm_get?_insert_self ..) (fun k hk => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hk; omega)
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hi
      have hidx : base + off + (i' + 1) = base + (off + 1) + i' := by omega
      rw [hidx]
      exact bindAll_range_get? base (off + 1) (ρ.insert (base + off) u) us i' v hi

/-! ## Pure CAF totality and determinism (`isPureCaf_eval`) -/

private theorem argDefined_eval {defined : Src.NatSet} {ρ : Env}
    (hdef : ∀ x, defined.contains x = true → ∃ v, ρ.get? x = some v)
    {a : Arg} (ha : argDefined defined a = true) : ∃ v, a.eval ρ = some v := by
  cases a with
  | var x => exact hdef x ha
  | lit l => exact ⟨.lit l, rfl⟩
  | erased => exact ⟨.erased, rfl⟩

private theorem argsDefined_eval {defined : Src.NatSet} {ρ : Env}
    (hdef : ∀ x, defined.contains x = true → ∃ v, ρ.get? x = some v) :
    ∀ {as : List Arg}, argsDefined defined as = true →
      ∃ vs, evalArgs ρ as = some vs ∧ vs.length = as.length
  | [], _ => ⟨[], rfl, rfl⟩
  | a :: as, h => by
    simp only [argsDefined, Bool.and_eq_true] at h
    obtain ⟨v, hv⟩ := argDefined_eval hdef h.1
    obtain ⟨vs, hvs, hlen⟩ := argsDefined_eval hdef h.2
    exact ⟨v :: vs, by simp [evalArgs, hv, hvs], by simp [hlen]⟩

private theorem isPureCafCode_eval (P : Program) :
    ∀ (c : Code) (defined isList : Src.NatSet) (allocs : Bool) (ρ : Env),
      isPureCafCode (listCtors P.ctors P.known) defined isList allocs c = true →
      (∀ x, defined.contains x = true → ∃ v, ρ.get? x = some v) →
      (∀ x, isList.contains x = true →
        ∃ nilC consC w vs, listCtors P.ctors P.known = some (nilC, consC) ∧
          ρ.get? x = some w ∧ Val.asList nilC consC w = some vs) →
      ∃ v, ∀ k J, eval P k ρ J c = .ok v
  | .bind x (.arg a) body, defined, isList, allocs, ρ, hok, hdef, hlist => by
    simp only [isPureCafCode, Bool.and_eq_true] at hok
    obtain ⟨ha, hbody⟩ := hok
    obtain ⟨v, hv⟩ := argDefined_eval hdef ha
    have hdef' : ∀ y, (defined.insert x).contains y = true → ∃ w, (ρ.insert x v).get? y = some w := by
      intro y hy
      by_cases hyx : y = x
      · subst hyx; exact ⟨v, nm_get?_insert_self ρ y v⟩
      · have hmem : defined.contains y = true := by
          simpa [Src.NatMap.contains, Src.NatSet.insert, nm_get?_insert_ne hyx] using hy
        obtain ⟨w, hw⟩ := hdef y hmem
        exact ⟨w, by rw [nm_get?_insert_ne hyx, hw]⟩
    have hlist' : ∀ y,
        (match a with
         | .var z => if isList.contains z then isList.insert x else isList.erase x
         | _ => isList.erase x).contains y = true →
        ∃ nilC consC w vs, listCtors P.ctors P.known = some (nilC, consC) ∧
          (ρ.insert x v).get? y = some w ∧ Val.asList nilC consC w = some vs := by
      intro y hy
      cases a with
      | var z =>
        dsimp only at hy
        split at hy
        · next hz =>
          by_cases hyx : y = x
          · subst hyx
            obtain ⟨nilC, consC, w, vs, hlc, hw, hasl⟩ := hlist z hz
            simp only [Arg.eval] at hv
            rw [hw] at hv; cases hv
            exact ⟨nilC, consC, v, vs, hlc, nm_get?_insert_self .., hasl⟩
          · have hmem : isList.contains y = true := by
              simpa [Src.NatMap.contains, Src.NatSet.insert, nm_get?_insert_ne hyx] using hy
            obtain ⟨nilC, consC, w, vs, hlc, hw, hasl⟩ := hlist y hmem
            exact ⟨nilC, consC, w, vs, hlc, by rw [nm_get?_insert_ne hyx, hw], hasl⟩
        · by_cases hyx : y = x
          · subst hyx; simp [Src.NatMap.contains, Src.NatSet.insert, nm_get?_erase_self] at hy
          · have hmem : isList.contains y = true := by
              simpa [Src.NatMap.contains, Src.NatSet.insert, nm_get?_erase_ne hyx] using hy
            obtain ⟨nilC, consC, w, vs, hlc, hw, hasl⟩ := hlist y hmem
            exact ⟨nilC, consC, w, vs, hlc, by rw [nm_get?_insert_ne hyx, hw], hasl⟩
      | lit _ | erased =>
        by_cases hyx : y = x
        · subst hyx; simp [Src.NatMap.contains, Src.NatSet.insert, nm_get?_erase_self] at hy
        · have hmem : isList.contains y = true := by
            simpa [Src.NatMap.contains, Src.NatSet.insert, nm_get?_erase_ne hyx] using hy
          obtain ⟨nilC, consC, w, vs, hlc, hw, hasl⟩ := hlist y hmem
          exact ⟨nilC, consC, w, vs, hlc, by rw [nm_get?_insert_ne hyx, hw], hasl⟩
    obtain ⟨res, hres⟩ := isPureCafCode_eval P body _ _ allocs (ρ.insert x v) hbody hdef' hlist'
    refine ⟨res, fun k J => ?_⟩
    simp only [eval, evalRhs, hv, Result.ofOption, Result.bind_ok]
    exact hres k J
  | .bind x (.ctor c args) body, defined, isList, allocs, ρ, hok, hdef, hlist => by
    unfold isPureCafCode at hok
    have h1 := (Bool.and_eq_true _ _).mp hok
    have h2 := (Bool.and_eq_true _ _).mp h1.1
    have hlen : args.length = c.arity := beq_iff_eq.mp h2.1
    have hargs : argsDefined defined args = true := h2.2
    have hbody := h1.2
    obtain ⟨vs, hvs, hvlen⟩ := argsDefined_eval hdef hargs
    have hdef' : ∀ y, (defined.insert x).contains y = true →
        ∃ w, (ρ.insert x (.ctor c vs)).get? y = some w := by
      intro y hy
      by_cases hyx : y = x
      · subst hyx; exact ⟨.ctor c vs, nm_get?_insert_self ..⟩
      · have hmem : defined.contains y = true := by
          simpa [Src.NatMap.contains, Src.NatSet.insert, nm_get?_insert_ne hyx] using hy
        obtain ⟨w, hw⟩ := hdef y hmem
        exact ⟨w, by rw [nm_get?_insert_ne hyx, hw]⟩
    have hlist' : ∀ y,
        (match (generalizing := false) listCtors P.ctors P.known with
         | some (nilC, consC) =>
           if c == nilC && args.isEmpty then isList.insert x
           else
             match (generalizing := false) args with
             | [_, .var tl] =>
               if c == consC && isList.contains tl then isList.insert x
               else isList.erase x
             | _ => isList.erase x
         | none => isList.erase x).contains y = true →
        ∃ nilC consC w xs, listCtors P.ctors P.known = some (nilC, consC) ∧
          (ρ.insert x (.ctor c vs)).get? y = some w ∧ Val.asList nilC consC w = some xs := by
      intro y hy
      cases hlc : listCtors P.ctors P.known with
      | none =>
        simp only [hlc] at hy
        by_cases hyx : y = x
        · subst hyx; simp [Src.NatMap.contains, nm_get?_erase_self] at hy
        · have hmem : isList.contains y = true := by
            simpa [Src.NatMap.contains, nm_get?_erase_ne hyx] using hy
          obtain ⟨nilC, consC, _, _, hlc', _, _⟩ := hlist y hmem
          rw [hlc] at hlc'; cases hlc'
      | some p =>
        obtain ⟨nilC, consC⟩ := p
        simp only [hlc] at hy
        by_cases hnil : c == nilC && args.isEmpty
        · simp only [hnil, ↓reduceIte] at hy
          simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hnil
          obtain ⟨rfl, rfl⟩ := hnil
          by_cases hyx : y = x
          · subst hyx
            simp [evalArgs] at hvs; subst hvs
            exact ⟨c, consC, .ctor c [], [], rfl, nm_get?_insert_self ..,
              by simp [Val.asList]⟩
          · have hmem : isList.contains y = true := by
              simpa [Src.NatMap.contains, Src.NatSet.insert, nm_get?_insert_ne hyx] using hy
            obtain ⟨nilC', consC', w, xs, hlc', hw, hasl⟩ := hlist y hmem
            rw [hlc] at hlc'
            exact ⟨nilC', consC', w, xs, hlc', by rw [nm_get?_insert_ne hyx, hw], hasl⟩
        · simp only [hnil, ↓reduceIte] at hy
          have hfallback : (isList.erase x).contains y = true →
              ∃ nilC' consC' w xs, some (nilC, consC) = some (nilC', consC') ∧
                (ρ.insert x (.ctor c vs)).get? y = some w ∧ Val.asList nilC' consC' w = some xs := by
            intro hy'
            by_cases hyx : y = x
            · subst hyx; simp [Src.NatMap.contains, nm_get?_erase_self] at hy'
            · have hmem : isList.contains y = true := by
                simpa [Src.NatMap.contains, nm_get?_erase_ne hyx] using hy'
              obtain ⟨nilC', consC', w, xs, hlc', hw, hasl⟩ := hlist y hmem
              rw [hlc] at hlc'
              exact ⟨nilC', consC', w, xs, hlc', by rw [nm_get?_insert_ne hyx, hw], hasl⟩
          cases hargs1 : args with
          | nil => rw [hargs1] at hy; exact hfallback (by simpa using hy)
          | cons hd rest1 =>
            cases rest1 with
            | nil => rw [hargs1] at hy; exact hfallback (by simpa using hy)
            | cons a2 rest2 =>
              cases rest2 with
              | cons _ _ => rw [hargs1] at hy; exact hfallback (by simpa using hy)
              | nil =>
                cases a2 with
                | lit _ => rw [hargs1] at hy; exact hfallback (by simpa using hy)
                | erased => rw [hargs1] at hy; exact hfallback (by simpa using hy)
                | var tl =>
                  rw [hargs1] at hy hvs
                  dsimp only at hy
                  by_cases hcons : c == consC && isList.contains tl
                  · simp only [hcons, ↓reduceIte] at hy
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcons
                    obtain ⟨rfl, htl⟩ := hcons
                    by_cases hyx : y = x
                    · subst hyx
                      obtain ⟨nilC', consC', wtl, vrest, hlc', hwtl, hasl⟩ := hlist tl htl
                      rw [hlc] at hlc'; cases hlc'
                      cases hhd : hd.eval ρ with
                      | none => simp only [evalArgs, hhd] at hvs; cases hvs
                      | some whd =>
                        simp only [evalArgs, hhd] at hvs
                        simp only [Arg.eval, hwtl, Option.some.injEq] at hvs
                        subst hvs
                        exact ⟨nilC, c, .ctor c [whd, wtl], whd :: vrest, rfl,
                          nm_get?_insert_self .., by simp [Val.asList, hasl]⟩
                    · have hmem : isList.contains y = true := by
                        simpa [Src.NatMap.contains, Src.NatSet.insert, nm_get?_insert_ne hyx] using hy
                      obtain ⟨nilC', consC', w, xs, hlc', hw, hasl⟩ := hlist y hmem
                      rw [hlc] at hlc'
                      exact ⟨nilC', consC', w, xs, hlc', by rw [nm_get?_insert_ne hyx, hw], hasl⟩
                  · simp only [hcons, ↓reduceIte] at hy
                    exact hfallback hy
    obtain ⟨res, hres⟩ := isPureCafCode_eval P body _ _ _ (ρ.insert x (.ctor c vs)) hbody hdef' hlist'
    refine ⟨res, fun k J => ?_⟩
    simp only [eval, evalRhs, hvs, hvlen, hlen, ↓reduceIte]
    exact hres k J
  | .bind x (.prim (.arr .ofList) [.var xs]) body, defined, isList, allocs, ρ, hok, hdef, hlist => by
    simp only [isPureCafCode, Bool.and_eq_true] at hok
    obtain ⟨⟨_, hxs⟩, hbody⟩ := hok
    obtain ⟨nilC, consC, wxs, elems, hlc, hwxs, hasl⟩ := hlist xs hxs
    let arrVal := Val.ctor (arrInfo elems.length) elems
    have hdef' : ∀ y, (defined.insert x).contains y = true →
        ∃ w, (ρ.insert x arrVal).get? y = some w := by
      intro y hy
      by_cases hyx : y = x
      · subst hyx; exact ⟨arrVal, nm_get?_insert_self ..⟩
      · have hmem : defined.contains y = true := by
          simpa [Src.NatMap.contains, Src.NatSet.insert, nm_get?_insert_ne hyx] using hy
        obtain ⟨w, hw⟩ := hdef y hmem
        exact ⟨w, by rw [nm_get?_insert_ne hyx, hw]⟩
    have hlist' : ∀ y, (isList.erase x).contains y = true →
        ∃ nilC' consC' w vs, listCtors P.ctors P.known = some (nilC', consC') ∧
          (ρ.insert x arrVal).get? y = some w ∧ Val.asList nilC' consC' w = some vs := by
      intro y hy
      by_cases hyx : y = x
      · subst hyx; simp [Src.NatMap.contains, nm_get?_erase_self] at hy
      · have hmem : isList.contains y = true := by
          simpa [Src.NatMap.contains, nm_get?_erase_ne hyx] using hy
        obtain ⟨nilC', consC', w, vs, hlc', hw, hasl'⟩ := hlist y hmem
        exact ⟨nilC', consC', w, vs, hlc', by rw [nm_get?_insert_ne hyx, hw], hasl'⟩
    obtain ⟨res, hres⟩ := isPureCafCode_eval P body _ _ true (ρ.insert x arrVal) hbody hdef' hlist'
    refine ⟨res, fun k J => ?_⟩
    simp only [eval]
    have hprim : evalRhs P ρ (.prim (.arr .ofList) [.var xs]) = .ok arrVal := by
      simp [evalRhs, evalArgs, Arg.eval, hwxs, primResult_arr, Src.ArrOp.eval, modelOf, hlc, hasl, arrVal]
    rw [hprim]
    exact hres k J
  | .ret a, defined, _, _, ρ, hok, hdef, _ => by
    simp only [isPureCafCode, Bool.and_eq_true] at hok
    obtain ⟨v, hv⟩ := argDefined_eval hdef hok.2
    exact ⟨v, fun k J => by rw [eval]; simp [hv, Result.ofOption]⟩
  | .bind _ (.proj ..) _, _, _, _, _, hok, _, _
  | .bind _ (.call ..) _, _, _, _, _, hok, _, _
  | .bind _ (.prim (.arr .empty) _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim (.arr .replicate) _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim (.arr .size) _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim (.arr .get) _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim (.arr .set) _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim (.arr .push) _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim (.arr .pop) _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim (.arr .append) _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim (.arr .extract) _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim (.arr .copySlice) _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim (.arr .toList) _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim (.arr .toLimbs) _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim (.arr .ofLimbs) _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim (.arr .ofList) []) _, _, _, _, _, hok, _, _
  | .bind _ (.prim (.arr .ofList) [.lit _]) _, _, _, _, _, hok, _, _
  | .bind _ (.prim (.arr .ofList) [.erased]) _, _, _, _, _, hok, _, _
  | .bind _ (.prim (.arr .ofList) (_ :: _ :: _)) _, _, _, _, _, hok, _, _
  | .bind _ (.prim .natAdd _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim .natSub _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim .natMul _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim .natDiv _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim .natMod _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim .natPow _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim .natGcd _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim .natLand _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim .natLor _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim .natXor _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim .natShl _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim .natShr _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim .natBeq _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim .natBle _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim .natBlt _) _, _, _, _, _, hok, _, _
  | .bind _ (.prim (.word _ _) _) _, _, _, _, _, hok, _, _
  | .jp .., _, _, _, _, hok, _, _
  | .jmp .., _, _, _, _, hok, _, _
  | .case .., _, _, _, _, hok, _, _
  | .tcall .., _, _, _, _, hok, _, _
  | .trap, _, _, _, _, hok, _, _ => by simp [isPureCafCode] at hok

private theorem isPureCafCode_eval_applyPlan (P : Program) (plan : Plan) (k : Nat) :
    ∀ (c : Code) (defined isList : Src.NatSet) (allocs : Bool) (ρ : Env),
      isPureCafCode (listCtors P.ctors P.known) defined isList allocs c = true →
      eval (applyPlan P plan) k ρ [] c = eval P k ρ [] c
  | .bind x (.arg a) body, _, _, _, ρ, hc => by
    simp only [isPureCafCode, Bool.and_eq_true] at hc
    simp only [eval, applyPlan_evalRhs]
    cases evalRhs P ρ (.arg a) with
    | ok w => exact isPureCafCode_eval_applyPlan P plan k body _ _ _ _ hc.2
    | _ => rfl
  | .bind x (.ctor c args) body, _, _, _, ρ, hc => by
    simp only [isPureCafCode, Bool.and_eq_true] at hc
    simp only [eval, applyPlan_evalRhs]
    cases evalRhs P ρ (.ctor c args) with
    | ok w => exact isPureCafCode_eval_applyPlan P plan k body _ _ _ _ hc.2
    | _ => rfl
  | .bind x (.prim (.arr .ofList) [.var xs]) body, _, _, _, ρ, hc => by
    simp only [isPureCafCode, Bool.and_eq_true] at hc
    simp only [eval, applyPlan_evalRhs]
    cases evalRhs P ρ (.prim (.arr .ofList) [.var xs]) with
    | ok w => exact isPureCafCode_eval_applyPlan P plan k body _ _ _ _ hc.2
    | _ => rfl
  | .ret a, _, _, _, _, _ => by simp only [eval]
  | .bind _ (.proj _ _ _) _, _, _, _, _, hc
  | .bind _ (.call _ _) _, _, _, _, _, hc
  | .bind _ (.prim (.arr .empty) _) _, _, _, _, _, hc
  | .bind _ (.prim (.arr .replicate) _) _, _, _, _, _, hc
  | .bind _ (.prim (.arr .size) _) _, _, _, _, _, hc
  | .bind _ (.prim (.arr .get) _) _, _, _, _, _, hc
  | .bind _ (.prim (.arr .set) _) _, _, _, _, _, hc
  | .bind _ (.prim (.arr .push) _) _, _, _, _, _, hc
  | .bind _ (.prim (.arr .pop) _) _, _, _, _, _, hc
  | .bind _ (.prim (.arr .append) _) _, _, _, _, _, hc
  | .bind _ (.prim (.arr .extract) _) _, _, _, _, _, hc
  | .bind _ (.prim (.arr .copySlice) _) _, _, _, _, _, hc
  | .bind _ (.prim (.arr .toList) _) _, _, _, _, _, hc
  | .bind _ (.prim (.arr .toLimbs) _) _, _, _, _, _, hc
  | .bind _ (.prim (.arr .ofLimbs) _) _, _, _, _, _, hc
  | .bind _ (.prim (.arr .ofList) []) _, _, _, _, _, hc
  | .bind _ (.prim (.arr .ofList) [.lit _]) _, _, _, _, _, hc
  | .bind _ (.prim (.arr .ofList) [.erased]) _, _, _, _, _, hc
  | .bind _ (.prim (.arr .ofList) (_ :: _ :: _)) _, _, _, _, _, hc
  | .bind _ (.prim .natAdd _) _, _, _, _, _, hc
  | .bind _ (.prim .natSub _) _, _, _, _, _, hc
  | .bind _ (.prim .natMul _) _, _, _, _, _, hc
  | .bind _ (.prim .natDiv _) _, _, _, _, _, hc
  | .bind _ (.prim .natMod _) _, _, _, _, _, hc
  | .bind _ (.prim .natPow _) _, _, _, _, _, hc
  | .bind _ (.prim .natGcd _) _, _, _, _, _, hc
  | .bind _ (.prim .natLand _) _, _, _, _, _, hc
  | .bind _ (.prim .natLor _) _, _, _, _, _, hc
  | .bind _ (.prim .natXor _) _, _, _, _, _, hc
  | .bind _ (.prim .natShl _) _, _, _, _, _, hc
  | .bind _ (.prim .natShr _) _, _, _, _, _, hc
  | .bind _ (.prim .natBeq _) _, _, _, _, _, hc
  | .bind _ (.prim .natBle _) _, _, _, _, _, hc
  | .bind _ (.prim .natBlt _) _, _, _, _, _, hc
  | .bind _ (.prim (.word _ _) _) _, _, _, _, _, hc
  | .jp .., _, _, _, _, hc
  | .jmp .., _, _, _, _, hc
  | .case .., _, _, _, _, hc
  | .tcall .., _, _, _, _, hc
  | .trap, _, _, _, _, hc => by simp [isPureCafCode] at hc

private theorem isPureCaf_eval {P : Program} {g : FunId} (h : isPureCaf P g = true) :
    ∃ v, (∀ k, evalCall P (k + 1) g [] = .ok v) ∧
      (∀ plan, (match plan with | .direct cs _ | .bundled cs _ _ _ _ => cs.contains g = true) →
        ∀ k, evalCall (applyPlan P plan) (k + 1) g [] = .ok v) := by
  unfold isPureCaf at h
  simp only [Bool.and_eq_true] at h
  cases hfg : P.fun? g with
  | none => rw [hfg] at h; simp at h
  | some fd =>
    rw [hfg] at h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨_, hps, hbody⟩ := h
    obtain ⟨v, hv⟩ := isPureCafCode_eval P fd.body .leaf .leaf false .leaf hbody
      (fun _ hx => by simp [Src.NatMap.contains, Src.NatMap.get?] at hx)
      (fun _ hx => by simp [Src.NatMap.contains, Src.NatMap.get?] at hx)
    refine ⟨v, fun k => ?_, fun plan hcs k => ?_⟩
    · simp only [evalCall, hfg, hps, List.length_nil, ↓reduceIte, List.map_nil, bindAll]
      exact hv k []
    · have htf : transformFun P plan g fd = fd := by
        cases plan with
        | direct cs need => simp [transformFun, hcs]
        | bundled cs allCafs c2 tree usesCaf => simp [transformFun, hcs]
      have hfg' : (applyPlan P plan).fun? g = some fd := by
        rw [applyPlan_fun?, hfg, Option.map_some, htf]
      simp only [evalCall, hfg', hps, List.length_nil, ↓reduceIte, List.map_nil, bindAll]
      rw [isPureCafCode_eval_applyPlan P plan k fd.body .leaf .leaf false .leaf hbody]
      exact hv k []

private noncomputable def cafVal (P : Program) (g : FunId) : Val :=
  if h : isPureCaf P g = true then Classical.choose (isPureCaf_eval h) else .erased

private theorem cafVal_spec {P : Program} {g : FunId} (h : isPureCaf P g = true) :
    (∀ k, evalCall P (k + 1) g [] = .ok (cafVal P g)) ∧
    (∀ plan, (match plan with | .direct cs _ | .bundled cs _ _ _ _ => cs.contains g = true) →
      ∀ k, evalCall (applyPlan P plan) (k + 1) g [] = .ok (cafVal P g)) := by
  unfold cafVal
  rw [dif_pos h]
  exact Classical.choose_spec (isPureCaf_eval h)

private theorem isPureCaf_evalCall_zero {P : Program} {g : FunId} (h : isPureCaf P g = true) :
    evalCall P 0 g [] = .timeout ∧
    (∀ plan, (match plan with | .direct cs _ | .bundled cs _ _ _ _ => cs.contains g = true) →
      evalCall (applyPlan P plan) 0 g [] = .timeout) := by
  unfold isPureCaf at h
  simp only [Bool.and_eq_true] at h
  cases hfg : P.fun? g with
  | none => rw [hfg] at h; simp at h
  | some fd =>
    rw [hfg] at h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨_, hps, _⟩ := h
    refine ⟨by simp [evalCall, hfg, hps], fun plan hcs => ?_⟩
    have htf : transformFun P plan g fd = fd := by
      cases plan with
      | direct _ _ => simp [transformFun, hcs]
      | bundled _ _ _ _ _ => simp [transformFun, hcs]
    have hfg' : (applyPlan P plan).fun? g = some fd := by
      rw [applyPlan_fun?, hfg, Option.map_some, htf]
    simp [evalCall, hfg', hps]

/-! ## `prependCafCalls`, `buildTreeCode`, and `emitProjPath` evaluation lemmas -/

private theorem prependCafCalls_eval (P : Program) (plan : Plan) (base : Nat) :
    ∀ (off : Nat) (cs : List FunId) (ρ : Env) (k : Nat) (J : List JEntry) (body : Code),
      (∀ c ∈ cs, (match plan with | .direct s _ | .bundled s _ _ _ _ => s.contains c = true) ∧
        isPureCaf P c = true) →
      eval (applyPlan P plan) (k + 1) ρ J (prependCafCalls base off cs body) =
        eval (applyPlan P plan) (k + 1)
          (bindAll ρ ((List.range cs.length).map (fun j => base + off + j)) (cs.map (cafVal P))) J body
  | off, [], ρ, k, J, body, _ => rfl
  | off, c :: cs, ρ, k, J, body, hall => by
    have ⟨hinc, hpure⟩ := hall c (List.mem_cons_self ..)
    have hcall := (cafVal_spec hpure).2 plan hinc k
    rw [prependCafCalls, eval]
    simp only [evalArgs, hcall]
    rw [prependCafCalls_eval P plan base (off + 1) cs
      (ρ.insert (base + off) (cafVal P c)) k J body (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons, bindAll]
    simp only [Nat.add_zero]
    have hmap : ((List.range cs.length).map ((fun j => base + off + j) ∘ Nat.succ)) =
        (List.range cs.length).map (fun j => base + (off + 1) + j) := by
      apply List.map_congr_left
      intro j _; simp only [Function.comp_apply, Nat.succ_eq_add_one]; omega
    rw [hmap]

private noncomputable def treeVal (P : Program) (c2 : CtorInfo) : CafTree → Val
  | .leaf g => cafVal P g
  | .node l r => .ctor c2 [treeVal P c2 l, treeVal P c2 r]

private theorem buildTreeCode_eval (P : Program) (plan : Plan) (c2 : CtorInfo)
    (hc2 : c2.arity = 2) (allCafs : List FunId) (varOf : FunId → Nat) (base : Nat) :
    ∀ (t : CafTree) (next : Nat) (ρ : Env) (k : Nat) (J : List JEntry)
      (cont : Nat → Nat → Code),
      base ≤ next →
      (∀ g ∈ allCafs, base ≤ varOf g ∧ varOf g < next ∧ ρ.get? (varOf g) = some (cafVal P g)) →
      cafTreeLeavesIn allCafs t = true →
      ∃ ρ' rv,
        base ≤ rv ∧
        rv < next + cafTreeNodes t ∧
        (∀ x < next, ρ'.get? x = ρ.get? x) ∧
        ρ'.get? rv = some (treeVal P c2 t) ∧
        eval (applyPlan P plan) k ρ J (buildTreeCode c2 varOf t next cont) =
          eval (applyPlan P plan) k ρ' J (cont rv (next + cafTreeNodes t))
  | .leaf g, next, ρ, k, J, cont, _, hvars, hleaf => by
    simp only [cafTreeLeavesIn, List.contains_eq_mem, decide_eq_true_eq] at hleaf
    have ⟨hge, hlt, hget⟩ := hvars g hleaf
    exact ⟨ρ, varOf g, hge, by simp [cafTreeNodes]; omega, fun _ _ => rfl, hget, rfl⟩
  | .node l r, next, ρ, k, J, cont, hbase, hvars, hleaf => by
    simp only [cafTreeLeavesIn, Bool.and_eq_true] at hleaf
    obtain ⟨ρ1, vl, _, hvl_lt, hρ1_ag, hρ1_vl, hevalL⟩ :=
      buildTreeCode_eval P plan c2 hc2 allCafs varOf base l next ρ k J
        (fun vl next1 => buildTreeCode c2 varOf r next1 fun vr next2 =>
          .bind next2 (.ctor c2 [.var vl, .var vr]) (cont next2 (next2 + 1)))
        hbase hvars hleaf.1
    have hvarsR : ∀ g ∈ allCafs,
        base ≤ varOf g ∧ varOf g < next + cafTreeNodes l ∧ ρ1.get? (varOf g) = some (cafVal P g) := by
      intro g hg
      have ⟨hge, hlt, hget⟩ := hvars g hg
      exact ⟨hge, by omega, by rw [hρ1_ag _ hlt, hget]⟩
    obtain ⟨ρ2, vr, _, hvr_lt, hρ2_ag, hρ2_vr, hevalR⟩ :=
      buildTreeCode_eval P plan c2 hc2 allCafs varOf base r (next + cafTreeNodes l) ρ1 k J
        (fun vr next2 => .bind next2 (.ctor c2 [.var vl, .var vr]) (cont next2 (next2 + 1)))
        (by omega) hvarsR hleaf.2
    let next2 := next + cafTreeNodes l + cafTreeNodes r
    let vnode := Val.ctor c2 [treeVal P c2 l, treeVal P c2 r]
    have hρ2_vl : ρ2.get? vl = some (treeVal P c2 l) := by
      rw [hρ2_ag vl hvl_lt, hρ1_vl]
    have hstep : eval (applyPlan P plan) k ρ2 J
        (.bind next2 (.ctor c2 [.var vl, .var vr]) (cont next2 (next2 + 1))) =
        eval (applyPlan P plan) k (ρ2.insert next2 vnode) J (cont next2 (next2 + 1)) := by
      simp only [eval, evalRhs, evalArgs, Arg.eval, hρ2_vl, hρ2_vr, hc2, vnode, List.length_cons,
        List.length_nil, ↓reduceIte]
    have hnodes : next + cafTreeNodes (.node l r) = next2 + 1 := by
      simp only [cafTreeNodes, next2]; omega
    refine ⟨ρ2.insert next2 vnode, next2, by omega, by rw [hnodes]; omega, ?_,
      nm_get?_insert_self .., ?_⟩
    · intro x hx
      have hne : x ≠ next2 := by omega
      rw [nm_get?_insert_ne hne, hρ2_ag x (by omega), hρ1_ag x hx]
    · rw [buildTreeCode, hevalL, hevalR, hstep, hnodes]

private theorem emitProjPath_eval (P : Program) (plan : Plan) (c2 : CtorInfo) :
    ∀ (t : CafTree) (g : FunId) (path : List Bool) (dst cur next : Nat) (ρ : Env)
      (k : Nat) (J : List JEntry) (body : Code),
      cafTreePath g t = some path →
      ρ.get? cur = some (treeVal P c2 t) →
      cur < next →
      ∃ ρ',
        (∀ x < next, x ≠ dst → ρ'.get? x = ρ.get? x) ∧
        ρ'.get? dst = some (cafVal P g) ∧
        eval (applyPlan P plan) k ρ J (emitProjPath c2 dst cur path next body) =
          eval (applyPlan P plan) k ρ' J body
  | .leaf h, g, path, dst, cur, next, ρ, k, J, body, hpath, hcur, _ => by
    simp only [cafTreePath] at hpath
    split at hpath
    · next heq =>
      simp only [beq_iff_eq] at heq; subst heq
      cases hpath
      refine ⟨ρ.insert dst (cafVal P h), ?_, nm_get?_insert_self .., ?_⟩
      · intro x _ hne; exact nm_get?_insert_ne hne
      · simp only [emitProjPath, eval, evalRhs, Arg.eval, hcur, treeVal, Result.ofOption,
          Result.bind_ok]
    · cases hpath
  | .node l r, g, path, dst, cur, next, ρ, k, J, body, hpath, hcur, hlt => by
    simp only [cafTreePath] at hpath
    cases hl : cafTreePath g l with
    | some pl =>
      rw [hl] at hpath; cases hpath
      cases pl with
      | nil =>
        have hleaf : ∃ h', l = .leaf h' ∧ h' = g := by
          cases l with
          | leaf h' =>
            simp only [cafTreePath] at hl
            split at hl
            · next heq => simp only [beq_iff_eq] at heq; exact ⟨h', rfl, heq⟩
            · cases hl
          | node l1 l2 =>
            simp only [cafTreePath] at hl
            cases hl1 : cafTreePath g l1 with
            | some _ => simp [hl1] at hl
            | none =>
              rw [hl1] at hl
              cases hl2 : cafTreePath g l2 <;> simp [hl2] at hl
        obtain ⟨h', rfl, rfl⟩ := hleaf
        refine ⟨ρ.insert dst (cafVal P h'), ?_, nm_get?_insert_self .., ?_⟩
        · intro x _ hne; exact nm_get?_insert_ne hne
        · simp only [emitProjPath, eval, evalRhs, hcur, treeVal, Val.asCtor, Result.ofOption,
            Result.bind_ok, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, List.getElem?_cons_zero]
      | cons d rest =>
        have hstep : eval (applyPlan P plan) k ρ J
            (.bind next (.proj cur c2.key 0) (emitProjPath c2 dst next (d :: rest) (next + 1) body)) =
            eval (applyPlan P plan) k (ρ.insert next (treeVal P c2 l)) J
              (emitProjPath c2 dst next (d :: rest) (next + 1) body) := by
          simp only [eval, evalRhs, hcur, treeVal, Val.asCtor, Result.ofOption, Result.bind_ok,
            beq_self_eq_true, ↓reduceIte, List.getElem?_cons_zero]
        obtain ⟨ρ', hag, hdst', hev⟩ :=
          emitProjPath_eval P plan c2 l g (d :: rest) dst next (next + 1)
            (ρ.insert next (treeVal P c2 l)) k J body hl (nm_get?_insert_self ..) (by omega)
        refine ⟨ρ', ?_, hdst', ?_⟩
        · intro x hx hne
          rw [hag x (by omega) hne, nm_get?_insert_ne (by omega)]
        · simp only [emitProjPath, Bool.false_eq_true, ↓reduceIte]; exact hstep.trans hev
    | none =>
      rw [hl] at hpath
      cases hr : cafTreePath g r with
      | none => rw [hr] at hpath; cases hpath
      | some pr =>
        rw [hr] at hpath; cases hpath
        cases pr with
        | nil =>
          have hleaf : ∃ h', r = .leaf h' ∧ h' = g := by
            cases r with
            | leaf h' =>
              simp only [cafTreePath] at hr
              split at hr
              · next heq => simp only [beq_iff_eq] at heq; exact ⟨h', rfl, heq⟩
              · cases hr
            | node r1 r2 =>
              simp only [cafTreePath] at hr
              cases hr1 : cafTreePath g r1 with
              | some _ => simp [hr1] at hr
              | none =>
                rw [hr1] at hr
                cases hr2 : cafTreePath g r2 <;> simp [hr2] at hr
          obtain ⟨h', rfl, rfl⟩ := hleaf
          refine ⟨ρ.insert dst (cafVal P h'), ?_, nm_get?_insert_self .., ?_⟩
          · intro x _ hne; exact nm_get?_insert_ne hne
          · simp only [emitProjPath, eval, evalRhs, hcur, treeVal, Val.asCtor, Result.ofOption,
              Result.bind_ok, ↓reduceIte, beq_self_eq_true, List.getElem?_cons_succ,
              List.getElem?_cons_zero]
        | cons d rest =>
          have hstep : eval (applyPlan P plan) k ρ J
              (.bind next (.proj cur c2.key 1) (emitProjPath c2 dst next (d :: rest) (next + 1) body)) =
              eval (applyPlan P plan) k (ρ.insert next (treeVal P c2 r)) J
                (emitProjPath c2 dst next (d :: rest) (next + 1) body) := by
            simp only [eval, evalRhs, hcur, treeVal, Val.asCtor, Result.ofOption, Result.bind_ok,
              beq_self_eq_true, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
          obtain ⟨ρ', hag, hdst', hev⟩ :=
            emitProjPath_eval P plan c2 r g (d :: rest) dst next (next + 1)
              (ρ.insert next (treeVal P c2 r)) k J body hr (nm_get?_insert_self ..) (by omega)
          refine ⟨ρ', ?_, hdst', ?_⟩
          · intro x hx hne
            rw [hag x (by omega) hne, nm_get?_insert_ne (by omega)]
          · simp only [emitProjPath, ↓reduceIte]; exact hstep.trans hev


/-! ## Unified forward/backward result matching (`MatchRes`) -/

/-- `dir = true` (forward): source `k`, target `k + 1`, non-timeout source matches target.
`dir = false` (backward/divergence): source `k + 1`, target `k`, non-timeout target matches source. -/
private def MatchRes (dir : Bool) (r₁ r₂ : Result Val) : Prop :=
  (if dir then r₁ ≠ .timeout else r₂ ≠ .timeout) → Result.Refines Eq r₁ r₂

private abbrev kP (dir : Bool) (k : Nat) : Nat := if dir then k else k + 1
private abbrev kQ (dir : Bool) (k : Nat) : Nat := if dir then k + 1 else k

private theorem MatchRes.of_refines {dir : Bool} {r₁ r₂ : Result Val}
    (h : Result.Refines Eq r₁ r₂) : MatchRes dir r₁ r₂ :=
  fun _ => h

private theorem MatchRes.refl {dir : Bool} (r : Result Val) : MatchRes dir r r :=
  .of_refines (Result.Refines.refl (fun _ => rfl))

private theorem MatchRes.stuck {dir : Bool} {r₂ : Result Val} : MatchRes dir .stuck r₂ :=
  .of_refines .stuck

private theorem MatchRes.timeout_left {r₂ : Result Val} : MatchRes true .timeout r₂ :=
  fun h => absurd rfl h

private theorem MatchRes.timeout_right {r₁ : Result Val} : MatchRes false r₁ .timeout :=
  fun h => absurd rfl h

private theorem MatchRes.bind {dir : Bool} {r₁ r₂ : Result Val} {f₁ f₂ : Val → Result Val}
    (hr : MatchRes dir r₁ r₂)
    (hf : ∀ v, r₁ = .ok v → r₂ = .ok v → MatchRes dir (f₁ v) (f₂ v)) :
    MatchRes dir
      (match (generalizing := false) r₁ with
       | .ok v => f₁ v
       | .timeout => .timeout
       | .resource r => .resource r
       | .trap => .trap
       | .stuck => .stuck)
      (match (generalizing := false) r₂ with
       | .ok v => f₂ v
       | .timeout => .timeout
       | .resource r => .resource r
       | .trap => .trap
       | .stuck => .stuck) := by
  intro hne
  cases dir with
  | true =>
    simp only [↓reduceIte] at hne
    cases r₁ with
    | timeout => exact absurd rfl hne
    | stuck => exact .stuck
    | trap =>
      have h := hr (by simp)
      cases h with
      | trap => exact .trap
      | resource e => exact .resource e
    | resource e =>
      have h := hr (by simp)
      cases h with
      | resource e' => exact .resource e'
    | ok v =>
      have h := hr (by simp)
      cases h with
      | ok hveq =>
        cases hveq
        exact hf v rfl rfl hne
      | resource e => exact .resource e
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hne
    cases r₂ with
    | timeout => exact absurd rfl hne
    | resource e => exact .resource e
    | stuck =>
      have h := hr (by simp)
      cases h with
      | stuck => exact .stuck
    | trap =>
      have h := hr (by simp)
      cases h with
      | trap => exact .trap
      | stuck => exact .stuck
    | ok w =>
      have h := hr (by simp)
      cases h with
      | ok hveq =>
        cases hveq
        exact hf w rfl rfl hne
      | stuck => exact .stuck

private theorem evalArgs_append_none {ρ : Env} :
    ∀ {as₁ as₂ : List Arg}, evalArgs ρ as₁ = none → evalArgs ρ (as₁ ++ as₂) = none
  | [], _, h => by simp [evalArgs] at h
  | a :: rest, as₂, h => by
    simp only [evalArgs] at h
    cases ha : a.eval ρ with
    | none => simp only [List.cons_append, evalArgs, ha]
    | some v =>
      simp only [ha] at h
      cases hr : evalArgs ρ rest with
      | none => simp only [List.cons_append, evalArgs, ha, evalArgs_append_none (as₁ := rest) hr]
      | some vr => simp [hr] at h

/-! ## Direct-mode simulation -/

private def DirectCallsOk (P : Program) (cafSet : Src.NatSet) (need : Src.NatMap (List FunId))
    (selfNeed : List FunId) (c : Code) : Prop :=
  ∀ g ∈ directCalls c, !P.exports.contains g = true ∧ g < P.size ∧
    (if cafSet.contains g then selfNeed.contains g = true
     else ∀ x ∈ need.getD g [], selfNeed.contains x = true)

private theorem directCallsOk_of_bool {P : Program} {cafSet : Src.NatSet}
    {need : Src.NatMap (List FunId)} {selfNeed : List FunId} {c : Code}
    (h1 : (directCalls c).all (fun g => !P.exports.contains g && g < P.size) = true)
    (h2 : (directCalls c).all (fun g =>
      if cafSet.contains g then selfNeed.contains g
      else (need.getD g []).all (selfNeed.contains ·)) = true) :
    DirectCallsOk P cafSet need selfNeed c := by
  intro g hg
  have ha := List.all_eq_true.mp h1 g hg
  have hb := List.all_eq_true.mp h2 g hg
  simp only [Bool.and_eq_true] at ha
  refine ⟨by simpa using ha.1, of_decide_eq_true ha.2, ?_⟩
  cases hcg : cafSet.contains g with
  | true => simpa [hcg] using hb
  | false =>
    simp only [hcg, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hb ⊢
    exact hb

mutual
private theorem rewriteDirect_nil_id {P : Program} {cafSet : Src.NatSet}
    {need : Src.NatMap (List FunId)} {base : Nat} :
    ∀ (c : Code), DirectCallsOk P cafSet need [] c →
      rewriteDirect cafSet need [] base c = c
  | .bind x (.call g as) k, hc => by
    have hg := hc g (List.mem_cons_self ..)
    cases hcg : cafSet.contains g with
    | true => simp [hcg] at hg
    | false =>
      simp only [hcg, Bool.false_eq_true, ↓reduceIte] at hg
      have hgnil : need.getD g [] = [] := by
        cases hgn : need.getD g [] with
        | nil => rfl
        | cons a rest =>
          have := hg.2.2 a (by rw [hgn]; exact List.mem_cons_self ..)
          simp at this
      simp only [rewriteDirect, hcg, Bool.false_eq_true, ↓reduceIte, hgnil, List.map_nil,
        List.append_nil]
      rw [rewriteDirect_nil_id k (fun g' hg' => hc g' (List.mem_cons_of_mem _ hg'))]
  | .bind x (.arg a) k, hc => by
    simp only [rewriteDirect]; rw [rewriteDirect_nil_id k hc]
  | .bind x (.ctor c as) k, hc => by
    simp only [rewriteDirect]; rw [rewriteDirect_nil_id k hc]
  | .bind x (.proj y c i) k, hc => by
    simp only [rewriteDirect]; rw [rewriteDirect_nil_id k hc]
  | .bind x (.prim op as) k, hc => by
    simp only [rewriteDirect]; rw [rewriteDirect_nil_id k hc]
  | .jp j ps rec b k, hc => by
    simp only [rewriteDirect]
    rw [rewriteDirect_nil_id b (fun g hg => hc g (List.mem_append_left _ hg)),
      rewriteDirect_nil_id k (fun g hg => hc g (List.mem_append_right _ hg))]
  | .jmp j as, _ => rfl
  | .case x alts d, hc => by
    simp only [rewriteDirect]
    rw [rewriteDirectAlts_nil_id alts (fun g hg => hc g (List.mem_append_left _ hg)),
      rewriteDirectOpt_nil_id d (fun g hg => hc g (List.mem_append_right _ hg))]
  | .ret a, _ => rfl
  | .tcall g as, hc => by
    have hg := hc g (List.mem_cons_self ..)
    cases hcg : cafSet.contains g with
    | true => simp [hcg] at hg
    | false =>
      simp only [hcg, Bool.false_eq_true, ↓reduceIte] at hg
      have hgnil : need.getD g [] = [] := by
        cases hgn : need.getD g [] with
        | nil => rfl
        | cons a rest =>
          have := hg.2.2 a (by rw [hgn]; exact List.mem_cons_self ..)
          simp at this
      simp [rewriteDirect, hcg, hgnil]
  | .trap, _ => rfl

private theorem rewriteDirectAlts_nil_id {P : Program} {cafSet : Src.NatSet}
    {need : Src.NatMap (List FunId)} {base : Nat} :
    ∀ (alts : List Alt),
      (∀ g ∈ directCallsAlts alts, !P.exports.contains g = true ∧ g < P.size ∧
        (if cafSet.contains g then ([] : List FunId).contains g = true
         else ∀ x ∈ need.getD g [], ([] : List FunId).contains x = true)) →
      rewriteDirectAlts cafSet need [] base alts = alts
  | [], _ => rfl
  | .mk key b :: rest, hc => by
    simp only [rewriteDirectAlts]
    rw [rewriteDirect_nil_id b (fun g hg => hc g (List.mem_append_left _ hg)),
      rewriteDirectAlts_nil_id rest (fun g hg => hc g (List.mem_append_right _ hg))]

private theorem rewriteDirectOpt_nil_id {P : Program} {cafSet : Src.NatSet}
    {need : Src.NatMap (List FunId)} {base : Nat} :
    ∀ (d : Option Code),
      (∀ g ∈ directCallsOpt d, !P.exports.contains g = true ∧ g < P.size ∧
        (if cafSet.contains g then ([] : List FunId).contains g = true
         else ∀ x ∈ need.getD g [], ([] : List FunId).contains x = true)) →
      rewriteDirectOpt cafSet need [] base d = d
  | none, _ => rfl
  | some c, hc => by simp only [rewriteDirectOpt]; rw [rewriteDirect_nil_id c hc]
end

private structure DirectJRel (P : Program) (cafSet : Src.NatSet) (need : Src.NatMap (List FunId))
    (selfNeed : List FunId) (base : Nat) (e₁ e₂ : JEntry) : Prop where
  id_eq : e₂.id = e₁.id
  charged_eq : e₂.charged = e₁.charged
  params_eq : e₂.params = e₁.params
  isRec_eq : e₂.isRec = e₁.isRec
  body_eq : e₂.body = rewriteDirect cafSet need selfNeed base e₁.body
  max_body : maxCodeVar e₁.body < base
  max_params : ∀ p ∈ e₁.params, p < base
  nullary : cafCallsNullary (cafSet.contains ·) e₁.body = true
  calls_ok : DirectCallsOk P cafSet need selfNeed e₁.body
  env_lt : ∀ x < base, e₁.env.get? x = e₂.env.get? x
  env_cafs : ∀ i c, selfNeed[i]? = some c → e₂.env.get? (base + i) = some (cafVal P c)

private theorem directJRel_after {P : Program} {cafSet : Src.NatSet} {need : Src.NatMap (List FunId)}
    {selfNeed : List FunId} {base : Nat} {e₁ e₂ : JEntry} {J₁ J₂ : List JEntry}
    (he : DirectJRel P cafSet need selfNeed base e₁ e₂)
    (hJ : Forall2 (DirectJRel P cafSet need selfNeed base) J₁ J₂) :
    Forall2 (DirectJRel P cafSet need selfNeed base) (e₁.after J₁) (e₂.after J₂) := by
  unfold JEntry.after
  cases hrec : e₁.isRec with
  | true =>
    have hrec2 : e₂.isRec = true := he.isRec_eq.trans hrec
    simp only [hrec2, ↓reduceIte]
    exact .cons { he with charged_eq := rfl, isRec_eq := by simp [hrec, hrec2] } hJ
  | false =>
    have hrec2 : e₂.isRec = false := he.isRec_eq.trans hrec
    simp only [hrec2, Bool.false_eq_true, ↓reduceIte]
    exact hJ

private theorem directJRel_lookup {P : Program} {cafSet : Src.NatSet} {need : Src.NatMap (List FunId)}
    {selfNeed : List FunId} {base : Nat} (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry},
      Forall2 (DirectJRel P cafSet need selfNeed base) J₁ J₂ →
      match lookupJ j J₁, lookupJ j J₂ with
      | none, none => True
      | some (e₁, r₁), some (e₂, r₂) =>
        DirectJRel P cafSet need selfNeed base e₁ e₂ ∧
          Forall2 (DirectJRel P cafSet need selfNeed base) r₁ r₂
      | _, _ => False
  | [], [], .nil => trivial
  | e₁ :: J₁, e₂ :: J₂, .cons he hJ => by
    simp only [lookupJ, he.id_eq]
    by_cases hid : e₁.id = j
    · simp only [hid, ↓reduceIte]; exact ⟨he, hJ⟩
    · simp only [hid, ↓reduceIte]; exact directJRel_lookup j hJ

private theorem evalExtra_direct {P : Program} {selfNeed : List FunId} {base : Nat} {ρ₂ : Env}
    (hcafs : ∀ i c', selfNeed[i]? = some c' → ρ₂.get? (base + i) = some (cafVal P c')) :
    ∀ (gs : List FunId), (∀ c ∈ gs, selfNeed.contains c = true) →
      evalArgs ρ₂ (gs.map fun c => Arg.var (base + (indexOf c selfNeed).getD 0)) =
        some (gs.map (cafVal P))
  | [], _ => rfl
  | g :: gs, hall => by
    have hg : selfNeed.contains g = true := hall g (List.mem_cons_self ..)
    obtain ⟨idx, hidx, hget⟩ := indexOf_mem hg
    have hval := hcafs idx g hget
    simp only [List.map_cons, evalArgs, Arg.eval, hidx, Option.getD_some, hval,
      evalExtra_direct hcafs gs (fun c hc => hall c (List.mem_cons_of_mem _ hc))]

private theorem eval_direct_code_step (P : Program) (cafSet : Src.NatSet)
    (need : Src.NatMap (List FunId)) (dir : Bool) (k : Nat)
    (hCafPure : ∀ f < P.size, (!cafSet.contains f || isPureCaf P f) = true)
    (hCallEq : ∀ (f : FunId) (vs : List Val),
      f < P.size → !P.exports.contains f = true → !cafSet.contains f = true →
      MatchRes dir (evalCall P (kP dir k) f vs)
        (evalCall (applyPlan P (.direct cafSet need)) (kQ dir k) f
          (vs ++ (need.getD f []).map (cafVal P))))
    (hSmall : ∀ (k0 : Nat), k = k0 + 1 →
      ∀ (selfNeed : List FunId) (base : Nat) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry) (c : Code),
      (∀ c' ∈ selfNeed, cafSet.contains c' = true ∧ c' < P.size) →
      maxCodeVar c < base →
      cafCallsNullary (cafSet.contains ·) c = true →
      DirectCallsOk P cafSet need selfNeed c →
      (∀ x < base, ρ₁.get? x = ρ₂.get? x) →
      (∀ i c', selfNeed[i]? = some c' → ρ₂.get? (base + i) = some (cafVal P c')) →
      Forall2 (DirectJRel P cafSet need selfNeed base) J₁ J₂ →
      MatchRes dir (eval P (kP dir k0) ρ₁ J₁ c)
        (eval (applyPlan P (.direct cafSet need)) (kQ dir k0) ρ₂ J₂
          (rewriteDirect cafSet need selfNeed base c)))
    (selfNeed : List FunId) (base : Nat)
    (hSelf : ∀ c' ∈ selfNeed, cafSet.contains c' = true ∧ c' < P.size) :
    ∀ (m : Nat) (c : Code) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      maxCodeVar c < base →
      cafCallsNullary (cafSet.contains ·) c = true →
      DirectCallsOk P cafSet need selfNeed c →
      (∀ x < base, ρ₁.get? x = ρ₂.get? x) →
      (∀ i c', selfNeed[i]? = some c' → ρ₂.get? (base + i) = some (cafVal P c')) →
      Forall2 (DirectJRel P cafSet need selfNeed base) J₁ J₂ →
      MatchRes dir (eval P (kP dir k) ρ₁ J₁ c)
        (eval (applyPlan P (.direct cafSet need)) (kQ dir k) ρ₂ J₂
          (rewriteDirect cafSet need selfNeed base c)) := by
  intro m
  induction m with
  | zero => intro c _ _ J₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c ρ₁ ρ₂ J₁ J₂ hm hmax hnull hcalls hlt hcafs hJ
    let Q := applyPlan P (.direct cafSet need)
    cases c with
    | bind x r body =>
      cases r with
      | call g as =>
        simp only [maxCodeVar, maxRhsVar] at hmax
        simp only [cafCallsNullary, Bool.and_eq_true] at hnull
        have hg := hcalls g (List.mem_cons_self ..)
        have hkCalls : DirectCallsOk P cafSet need selfNeed body :=
          fun g' hg' => hcalls g' (List.mem_cons_of_mem _ hg')
        cases hcg : cafSet.contains g with
        | true =>
          simp only [hcg, ↓reduceIte] at hg
          obtain ⟨idx, hidx, hget⟩ := indexOf_mem hg.2.2
          have hasNil : as = [] := by
            have := hnull.1; simp [hcg] at this; exact this
          subst hasNil
          have hgpure : isPureCaf P g = true := by
            have := hCafPure g hg.2.1; simp [hcg] at this; exact this
          simp only [rewriteDirect, hcg, ↓reduceIte, hidx]
          simp only [eval, evalArgs, evalRhs, Arg.eval, hcafs idx g hget, Result.ofOption]
          cases hkp : kP dir k with
          | zero =>
            cases dir with
            | true => rw [(isPureCaf_evalCall_zero hgpure).1]; exact MatchRes.timeout_left
            | false => simp [kP] at hkp
          | succ kp0 =>
            rw [(cafVal_spec hgpure).1 kp0]
            dsimp only
            rw [← hkp]
            apply ih body (ρ₁.insert x (cafVal P g)) (ρ₂.insert x (cafVal P g)) J₁ J₂
            · simp [Code.size] at hm; omega
            · omega
            · exact hnull.2
            · exact hkCalls
            · intro y hy
              by_cases hyx : y = x
              · subst hyx; simp [nm_get?_insert_self]
              · simp [nm_get?_insert_ne hyx, hlt y hy]
            · intro i c' hi
              rw [nm_get?_insert_ne (by omega)]; exact hcafs i c' hi
            · exact hJ
        | false =>
          simp only [hcg, Bool.false_eq_true, ↓reduceIte] at hg
          simp only [rewriteDirect, hcg, Bool.false_eq_true, ↓reduceIte]
          rw [eval, eval]
          have hargsEq : evalArgs ρ₂ as = evalArgs ρ₁ as := (evalArgs_lt hlt (by omega)).symm
          cases hvs : evalArgs ρ₁ as with
          | none =>
            rw [hvs] at hargsEq
            rw [evalArgs_append_none hargsEq]
            exact MatchRes.stuck
          | some vs =>
            rw [hvs] at hargsEq
            have hex := evalExtra_direct hcafs (need.getD g []) hg.2.2
            rw [evalArgs_append hargsEq hex]
            apply MatchRes.bind (hCallEq g vs hg.2.1 hg.1 (by simp [hcg]))
            intro v _ _
            apply ih body (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
            · simp [Code.size] at hm; omega
            · omega
            · exact hnull.2
            · exact hkCalls
            · intro y hy
              by_cases hyx : y = x
              · subst hyx; simp [nm_get?_insert_self]
              · simp [nm_get?_insert_ne hyx, hlt y hy]
            · intro i c' hi
              rw [nm_get?_insert_ne (by omega)]; exact hcafs i c' hi
            · exact hJ
      | arg a =>
        simp only [maxCodeVar, maxRhsVar] at hmax
        simp only [cafCallsNullary] at hnull
        simp only [rewriteDirect]
        simp only [eval, applyPlan_evalRhs]
        rw [← evalRhs_lt hlt (by simp [maxRhsVar]; omega)]
        apply MatchRes.bind (MatchRes.refl _)
        intro v _ _
        apply ih body (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
        · simp [Code.size] at hm; omega
        · omega
        · exact hnull
        · exact hcalls
        · intro y hy
          by_cases hyx : y = x
          · subst hyx; simp [nm_get?_insert_self]
          · simp [nm_get?_insert_ne hyx, hlt y hy]
        · intro i c' hi
          rw [nm_get?_insert_ne (by omega)]; exact hcafs i c' hi
        · exact hJ
      | ctor ci as =>
        simp only [maxCodeVar, maxRhsVar] at hmax
        simp only [cafCallsNullary] at hnull
        simp only [rewriteDirect]
        simp only [eval, applyPlan_evalRhs]
        rw [← evalRhs_lt hlt (by simp [maxRhsVar]; omega)]
        apply MatchRes.bind (MatchRes.refl _)
        intro v _ _
        apply ih body (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
        · simp [Code.size] at hm; omega
        · omega
        · exact hnull
        · exact hcalls
        · intro y hy
          by_cases hyx : y = x
          · subst hyx; simp [nm_get?_insert_self]
          · simp [nm_get?_insert_ne hyx, hlt y hy]
        · intro i c' hi
          rw [nm_get?_insert_ne (by omega)]; exact hcafs i c' hi
        · exact hJ
      | proj y ci idx =>
        simp only [maxCodeVar, maxRhsVar] at hmax
        simp only [cafCallsNullary] at hnull
        simp only [rewriteDirect]
        simp only [eval, applyPlan_evalRhs]
        rw [← evalRhs_lt hlt (by simp [maxRhsVar]; omega)]
        apply MatchRes.bind (MatchRes.refl _)
        intro v _ _
        apply ih body (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
        · simp [Code.size] at hm; omega
        · omega
        · exact hnull
        · exact hcalls
        · intro z hz
          by_cases hzx : z = x
          · subst hzx; simp [nm_get?_insert_self]
          · simp [nm_get?_insert_ne hzx, hlt z hz]
        · intro i c' hi
          rw [nm_get?_insert_ne (by omega)]; exact hcafs i c' hi
        · exact hJ
      | prim op as =>
        simp only [maxCodeVar, maxRhsVar] at hmax
        simp only [cafCallsNullary] at hnull
        simp only [rewriteDirect]
        simp only [eval, applyPlan_evalRhs]
        rw [← evalRhs_lt hlt (by simp [maxRhsVar]; omega)]
        apply MatchRes.bind (MatchRes.refl _)
        intro v _ _
        apply ih body (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
        · simp [Code.size] at hm; omega
        · omega
        · exact hnull
        · exact hcalls
        · intro z hz
          by_cases hzx : z = x
          · subst hzx; simp [nm_get?_insert_self]
          · simp [nm_get?_insert_ne hzx, hlt z hz]
        · intro i c' hi
          rw [nm_get?_insert_ne (by omega)]; exact hcafs i c' hi
        · exact hJ
    | jp j ps rec b body =>
      simp only [maxCodeVar] at hmax
      simp only [cafCallsNullary, Bool.and_eq_true] at hnull
      simp only [rewriteDirect]
      rw [eval, eval]
      have hps : ∀ p ∈ ps, p < base := fun p hp => by
        have h1 := foldl_max_mem (xs := ps) (acc := 0) hp
        have h2 : ps.foldl max 0 < base := (Nat.max_lt.mp hmax).1
        exact Nat.lt_of_le_of_lt h1 h2
      have hb_lt : maxCodeVar b < base := (Nat.max_lt.mp (Nat.max_lt.mp hmax).2).1
      have hk_lt : maxCodeVar body < base := (Nat.max_lt.mp (Nat.max_lt.mp hmax).2).2
      have he : DirectJRel P cafSet need selfNeed base
          { id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec }
          { id := j, charged := false, env := ρ₂, params := ps,
            body := rewriteDirect cafSet need selfNeed base b, isRec := rec } :=
        ⟨rfl, rfl, rfl, rfl, rfl, hb_lt, hps, hnull.1,
          fun g hg => hcalls g (List.mem_append_left _ hg), hlt, hcafs⟩
      apply ih body ρ₁ ρ₂ _ _
      · simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega
      · omega
      · exact hnull.2
      · exact fun g hg => hcalls g (List.mem_append_right _ hg)
      · exact hlt
      · exact hcafs
      · exact .cons he hJ
    | jmp j as =>
      simp only [maxCodeVar] at hmax
      simp only [rewriteDirect]
      rw [eval, eval, ← evalArgs_lt hlt hmax]
      have hlu := directJRel_lookup j hJ
      cases hl1 : lookupJ j J₁ with
      | none =>
        rw [hl1] at hlu
        cases hl2 : lookupJ j J₂ with
        | none => exact MatchRes.stuck
        | some _ => rw [hl2] at hlu; exact False.elim hlu
      | some p1 =>
        obtain ⟨e₁, r₁⟩ := p1
        rw [hl1] at hlu
        cases hl2 : lookupJ j J₂ with
        | none => rw [hl2] at hlu; exact False.elim hlu
        | some p2 =>
          obtain ⟨e₂, r₂⟩ := p2
          rw [hl2] at hlu
          obtain ⟨he, hr⟩ := hlu
          cases hvs : evalArgs ρ₁ as with
          | none => exact MatchRes.stuck
          | some vs =>
            simp only [he.params_eq, he.charged_eq]
            by_cases hlen : vs.length = e₁.params.length
            · simp only [hlen, ↓reduceIte]
              have hlt' := bindAll_agree_lt (ps := e₁.params) (vs := vs) he.env_lt
              have hcafs' : ∀ i c', selfNeed[i]? = some c' →
                  (bindAll e₂.env e₁.params vs).get? (base + i) = some (cafVal P c') := by
                intro i c' hi
                rw [bindAll_preserve_ge he.max_params (base + i) (by omega)]
                exact he.env_cafs i c' hi
              rw [he.body_eq]
              cases hch : e₁.charged with
              | true =>
                cases k with
                | zero =>
                  cases dir with
                  | true => simp [kP]; exact MatchRes.timeout_left
                  | false => simp [kQ]; exact MatchRes.timeout_right
                | succ k0 =>
                  cases dir with
                  | true =>
                    simp only [kP, kQ, ↓reduceIte]
                    exact hSmall k0 rfl selfNeed base (bindAll e₁.env e₁.params vs)
                      (bindAll e₂.env e₁.params vs) (e₁.after r₁) (e₂.after r₂) e₁.body
                      hSelf he.max_body he.nullary he.calls_ok hlt' hcafs' (directJRel_after he hr)
                  | false =>
                    simp only [kP, kQ, Bool.false_eq_true, ↓reduceIte]
                    exact hSmall k0 rfl selfNeed base (bindAll e₁.env e₁.params vs)
                      (bindAll e₂.env e₁.params vs) (e₁.after r₁) (e₂.after r₂) e₁.body
                      hSelf he.max_body he.nullary he.calls_ok hlt' hcafs' (directJRel_after he hr)
              | false =>
                have hw := lookupJ_weight j hl1
                have hwa : jweight (e₁.after r₁) = jweight r₁ := e₁.jweight_after r₁
                apply ih e₁.body (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                  (e₁.after r₁) (e₂.after r₂)
                · simp [Code.size, JEntry.weight, hch] at hm hw ⊢; omega
                · exact he.max_body
                · exact he.nullary
                · exact he.calls_ok
                · exact hlt'
                · exact hcafs'
                · exact directJRel_after he hr
            · simp only [hlen, ↓reduceIte]; exact MatchRes.stuck
    | case x alts d =>
      simp only [maxCodeVar] at hmax
      simp only [cafCallsNullary, Bool.and_eq_true] at hnull
      simp only [rewriteDirect]
      rw [eval, eval, ← hlt x (by omega), applyPlan_known]
      cases ρ₁.get? x with
      | none => exact MatchRes.stuck
      | some v =>
        dsimp only
        cases v.asCtor P.known with
        | none => exact MatchRes.stuck
        | some kv =>
          obtain ⟨key, _⟩ := kv
          dsimp only
          have hAlts : ∀ (as' : List Alt),
              maxAltsVar as' < base →
              cafCallsNullaryAlts (cafSet.contains ·) as' = true →
              (∀ g ∈ directCallsAlts as', !P.exports.contains g = true ∧ g < P.size ∧
                (if cafSet.contains g then selfNeed.contains g = true
                 else ∀ x ∈ need.getD g [], selfNeed.contains x = true)) →
              Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              MatchRes dir (evalAlts P (kP dir k) ρ₁ J₁ key as' d)
                (evalAlts Q (kQ dir k) ρ₂ J₂ key (rewriteDirectAlts cafSet need selfNeed base as')
                  (rewriteDirectOpt cafSet need selfNeed base d)) := by
            intro as'; induction as' with
            | nil =>
              intro _ _ _ hsz
              cases d with
              | none => simp [evalAlts, rewriteDirectAlts, rewriteDirectOpt]; exact MatchRes.stuck
              | some dc =>
                simp only [evalAlts, rewriteDirectAlts, rewriteDirectOpt]
                simp only [maxOptVar] at hmax
                apply ih dc ρ₁ ρ₂ J₁ J₂
                · simp [Code.optSize] at hsz; omega
                · omega
                · exact hnull.2
                · exact fun g hg => hcalls g (List.mem_append_right _ hg)
                · exact hlt
                · exact hcafs
                · exact hJ
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro hma hna hca hsz
                simp only [rewriteDirectAlts, evalAlts]
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte]
                  apply ih ab ρ₁ ρ₂ J₁ J₂
                  · simp [Code.altsSize] at hsz; omega
                  · simp [maxAltsVar] at hma; omega
                  · simp [cafCallsNullaryAlts] at hna; exact hna.1
                  · exact fun g hg => hca g (List.mem_append_left _ hg)
                  · exact hlt
                  · exact hcafs
                  · exact hJ
                · simp only [hkeq, ↓reduceIte]
                  apply ihA
                  · simp [maxAltsVar] at hma; omega
                  · simp [cafCallsNullaryAlts] at hna; exact hna.2
                  · exact fun g hg => hca g (List.mem_append_right _ hg)
                  · simp [Code.altsSize] at hsz; omega
          apply hAlts alts (by omega) hnull.1 (fun g hg => hcalls g (List.mem_append_left _ hg))
          simp [Code.size] at hm; omega
    | ret a =>
      simp only [maxCodeVar] at hmax
      simp only [rewriteDirect]
      rw [eval, eval, arg_eval_lt hlt hmax]
      exact MatchRes.refl _
    | tcall g as =>
      simp only [maxCodeVar] at hmax
      simp only [cafCallsNullary] at hnull
      have hg := hcalls g (List.mem_cons_self ..)
      cases hcg : cafSet.contains g with
      | true =>
        simp only [hcg, ↓reduceIte] at hg
        obtain ⟨idx, hidx, hget⟩ := indexOf_mem hg.2.2
        have hasNil : as = [] := by simp [hcg] at hnull; exact hnull
        subst hasNil
        have hgpure : isPureCaf P g = true := by
          have := hCafPure g hg.2.1; simp [hcg] at this; exact this
        simp only [rewriteDirect, hcg, ↓reduceIte, hidx]
        rw [eval, eval]
        simp only [evalArgs, Arg.eval, hcafs idx g hget, Result.ofOption]
        cases hkp : kP dir k with
        | zero =>
          cases dir with
          | true => rw [(isPureCaf_evalCall_zero hgpure).1]; exact MatchRes.timeout_left
          | false => simp [kP] at hkp
        | succ kp0 =>
          rw [(cafVal_spec hgpure).1 kp0]
          exact MatchRes.refl _
      | false =>
        simp only [hcg, Bool.false_eq_true, ↓reduceIte] at hg
        simp only [rewriteDirect, hcg, Bool.false_eq_true, ↓reduceIte]
        rw [eval, eval]
        have hargsEq : evalArgs ρ₂ as = evalArgs ρ₁ as := (evalArgs_lt hlt hmax).symm
        cases hvs : evalArgs ρ₁ as with
        | none =>
          rw [hvs] at hargsEq
          rw [evalArgs_append_none hargsEq]
          exact MatchRes.stuck
        | some vs =>
          rw [hvs] at hargsEq
          have hex := evalExtra_direct hcafs (need.getD g []) hg.2.2
          rw [evalArgs_append hargsEq hex]
          exact hCallEq g vs hg.2.1 hg.1 (by simp [hcg])
    | trap =>
      simp only [rewriteDirect]
      rw [eval, eval]
      exact MatchRes.refl _

private theorem direct_plan_facts {P : Program} {cafSet : Src.NatSet}
    {need : Src.NatMap (List FunId)} (hok : planOk P (.direct cafSet need) = true) :
    (∀ f ∈ P.exports, f < P.size) ∧
    (∀ f < P.size, (!cafSet.contains f || isPureCaf P f) = true) ∧
    (∀ f < P.size, ∀ fd, P.fun? f = some fd →
      cafCallsNullary (cafSet.contains ·) fd.body = true ∧
      (cafSet.contains f = false →
        (∀ c ∈ need.getD f [], cafSet.contains c = true ∧ c < P.size) ∧
        DirectCallsOk P cafSet need (need.getD f []) fd.body)) := by
  simp only [planOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
  obtain ⟨⟨hexp, hpure⟩, hbody⟩ := hok
  refine ⟨hexp, hpure, ?_⟩
  intro f hfl fd hfd
  have hf := hbody f hfl
  rw [hfd] at hf
  simp only [Bool.and_eq_true] at hf
  refine ⟨hf.1.1, ?_⟩
  intro hnc
  have h2 := hf.2
  simp only [hnc, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h2
  refine ⟨h2.1, directCallsOk_of_bool hf.1.2 (List.all_eq_true.mpr h2.2)⟩

private theorem eval_direct_ind (P : Program) (cafSet : Src.NatSet)
    (need : Src.NatMap (List FunId)) (hok : planOk P (.direct cafSet need) = true)
    (dir : Bool) :
    ∀ k : Nat,
      (∀ (f : FunId) (vs : List Val),
        f < P.size → !P.exports.contains f = true → !cafSet.contains f = true →
        MatchRes dir (evalCall P (kP dir k) f vs)
          (evalCall (applyPlan P (.direct cafSet need)) (kQ dir k) f
            (vs ++ (need.getD f []).map (cafVal P)))) ∧
      (∀ (selfNeed : List FunId) (base : Nat) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry) (c : Code),
        (∀ c' ∈ selfNeed, cafSet.contains c' = true ∧ c' < P.size) →
        maxCodeVar c < base →
        cafCallsNullary (cafSet.contains ·) c = true →
        DirectCallsOk P cafSet need selfNeed c →
        (∀ x < base, ρ₁.get? x = ρ₂.get? x) →
        (∀ i c', selfNeed[i]? = some c' → ρ₂.get? (base + i) = some (cafVal P c')) →
        Forall2 (DirectJRel P cafSet need selfNeed base) J₁ J₂ →
        MatchRes dir (eval P (kP dir k) ρ₁ J₁ c)
          (eval (applyPlan P (.direct cafSet need)) (kQ dir k) ρ₂ J₂
            (rewriteDirect cafSet need selfNeed base c))) := by
  have ⟨_, hCafPure, hFunFacts⟩ := direct_plan_facts hok
  intro k
  induction k with
  | zero =>
    have hCall0 : ∀ (f : FunId) (vs : List Val),
        f < P.size → !P.exports.contains f = true → !cafSet.contains f = true →
        MatchRes dir (evalCall P (kP dir 0) f vs)
          (evalCall (applyPlan P (.direct cafSet need)) (kQ dir 0) f
            (vs ++ (need.getD f []).map (cafVal P))) := by
      intro f vs _ hne hnc
      have hcafF : cafSet.contains f = false := by simpa using hnc
      have hexpF : f ∉ P.exports := by simpa using hne
      simp only [evalCall, applyPlan_fun?]
      cases hfd : P.fun? f with
      | none => exact MatchRes.stuck
      | some fd =>
        simp only [Option.map_some]
        have hplen : (transformFun P (.direct cafSet need) f fd).params.length =
            fd.params.length + (need.getD f []).length := by
          unfold transformFun
          simp only [hcafF, Bool.false_eq_true, ↓reduceIte]
          cases hns : need.getD f [] with
          | nil => simp
          | cons _ _ => simp [hexpF]
        rw [hplen, List.length_append, List.length_map]
        by_cases hlen : vs.length = fd.params.length
        · have hlen2 : vs.length + (need.getD f []).length = fd.params.length + (need.getD f []).length := by omega
          simp only [hlen, hlen2, ↓reduceIte]
          cases dir with
          | true => exact MatchRes.timeout_left
          | false => exact MatchRes.timeout_right
        · have hlen2 : ¬(vs.length + (need.getD f []).length = fd.params.length + (need.getD f []).length) := by omega
          simp only [hlen, hlen2, ↓reduceIte]; exact MatchRes.stuck
    refine ⟨hCall0, ?_⟩
    intro selfNeed base ρ₁ ρ₂ J₁ J₂ c hSelf hmax hnull hcalls hlt hcafs hJ
    exact eval_direct_code_step P cafSet need dir 0 hCafPure hCall0
      (fun _ h => nomatch h) selfNeed base hSelf (c.size + jweight J₁) c ρ₁ ρ₂ J₁ J₂
      (Nat.le_refl _) hmax hnull hcalls hlt hcafs hJ
  | succ k0 ih =>
    have hCallS : ∀ (f : FunId) (vs : List Val),
        f < P.size → !P.exports.contains f = true → !cafSet.contains f = true →
        MatchRes dir (evalCall P (kP dir (k0 + 1)) f vs)
          (evalCall (applyPlan P (.direct cafSet need)) (kQ dir (k0 + 1)) f
            (vs ++ (need.getD f []).map (cafVal P))) := by
      intro f vs hfl hne hnc
      have hcafF : cafSet.contains f = false := by simpa using hnc
      have hexpF : f ∉ P.exports := by simpa using hne
      have hkP : kP dir (k0 + 1) = kP dir k0 + 1 := by cases dir <;> rfl
      have hkQ : kQ dir (k0 + 1) = kQ dir k0 + 1 := by cases dir <;> rfl
      rw [hkP, hkQ]
      simp only [evalCall, applyPlan_fun?]
      cases hfd : P.fun? f with
      | none => exact MatchRes.stuck
      | some fd =>
        simp only [Option.map_some]
        have ⟨hnull, hnoncaf⟩ := hFunFacts f hfl fd hfd
        have ⟨hSelf, hCalls⟩ := hnoncaf hcafF
        cases hns : need.getD f [] with
        | nil =>
          have htf : transformFun P (.direct cafSet need) f fd = fd := by
            simp [transformFun, hcafF, hns]
          rw [htf, List.map_nil, List.append_nil]
          by_cases hlen : vs.length = fd.params.length
          · simp only [hlen, ↓reduceIte]
            have hrew : rewriteDirect cafSet need [] (freshBase fd) fd.body = fd.body :=
              rewriteDirect_nil_id fd.body (hns ▸ hCalls)
            have hstep := ih.2 [] (freshBase fd)
              (bindAll .leaf (fd.params.map (·.1)) vs)
              (bindAll .leaf (fd.params.map (·.1)) vs) [] [] fd.body
              (fun _ h => nomatch h) (freshBase_gt_body fd) hnull (hns ▸ hCalls)
              (fun _ _ => rfl) (fun _ _ h => by simp at h) .nil
            rwa [hrew] at hstep
          · simp only [hlen, ↓reduceIte]; exact MatchRes.stuck
        | cons c0 cs =>
          let ns := c0 :: cs
          have htf : transformFun P (.direct cafSet need) f fd =
              { fd with
                params := fd.params ++ (List.range ns.length).map fun i => (freshBase fd + i, Rep.tobj)
                contracts := fd.contracts ++ List.replicate ns.length Ixon.V3.BinderMode.many
                body := rewriteDirect cafSet need ns (freshBase fd) fd.body
                vars := freshBase fd + ns.length } := by
            simp [transformFun, hcafF, hns, hexpF, ns]
          rw [htf]
          simp only [List.length_append, List.length_map, List.length_range]
          by_cases hlen : vs.length = fd.params.length
          · have hlen2 : vs.length + ns.length = fd.params.length + ns.length := by omega
            simp only [hlen, hlen2, ↓reduceIte, List.map_append, List.map_map]
            have hps_map : ((List.range ns.length).map (Prod.fst ∘ fun i => (freshBase fd + i, Rep.tobj))) =
                (List.range ns.length).map (fun i => freshBase fd + 0 + i) := by
              apply List.map_congr_left; intro i _; simp [Function.comp]
            rw [hps_map]
            have hba : bindAll .leaf (fd.params.map (·.1) ++ (List.range ns.length).map (fun i => freshBase fd + 0 + i))
                (vs ++ ns.map (cafVal P)) =
                bindAll (bindAll .leaf (fd.params.map (·.1)) vs)
                  ((List.range ns.length).map (fun i => freshBase fd + 0 + i)) (ns.map (cafVal P)) :=
              bindAll_append (by simp [hlen])
            rw [hba]
            have hlt : ∀ x < freshBase fd,
                (bindAll .leaf (fd.params.map (·.1)) vs).get? x =
                (bindAll (bindAll .leaf (fd.params.map (·.1)) vs)
                  ((List.range ns.length).map (fun i => freshBase fd + 0 + i))
                  (ns.map (cafVal P))).get? x := by
              intro x hx
              symm
              exact bindAll_preserve_lt (fun p hp => by
                simp only [List.mem_map, List.mem_range] at hp
                obtain ⟨i, _, rfl⟩ := hp; omega) x hx
            have hcafs : ∀ i c', ns[i]? = some c' →
                (bindAll (bindAll .leaf (fd.params.map (·.1)) vs)
                  ((List.range ns.length).map (fun i => freshBase fd + 0 + i))
                  (ns.map (cafVal P))).get? (freshBase fd + i) = some (cafVal P c') := by
              intro i c' hi
              have hlen_eq : (ns.map (cafVal P)).length = ns.length := List.length_map ..
              have hget' : (ns.map (cafVal P))[i]? = some (cafVal P c') := by
                simp [List.getElem?_map, hi]
              simpa [hlen_eq] using bindAll_range_get? (freshBase fd) 0
                (bindAll .leaf (fd.params.map (·.1)) vs) (ns.map (cafVal P)) i (cafVal P c') hget'
            simpa [ns] using ih.2 ns (freshBase fd)
              (bindAll .leaf (fd.params.map (·.1)) vs) _ [] [] fd.body
              (by dsimp only [ns]; rwa [← hns]) (freshBase_gt_body fd) hnull
              (by dsimp only [ns]; rwa [← hns]) hlt hcafs .nil
          · have hlen2 : ¬(vs.length + ns.length = fd.params.length + ns.length) := by omega
            simp only [hlen, hlen2, ↓reduceIte]; exact MatchRes.stuck
    refine ⟨hCallS, ?_⟩
    intro selfNeed base ρ₁ ρ₂ J₁ J₂ c hSelf hmax hnull hcalls hlt hcafs hJ
    exact eval_direct_code_step P cafSet need dir (k0 + 1) hCafPure hCallS
      (fun k' hk => by cases hk; exact ih.2)
      selfNeed base hSelf (c.size + jweight J₁) c ρ₁ ρ₂ J₁ J₂
      (Nat.le_refl _) hmax hnull hcalls hlt hcafs hJ

private theorem export_direct_match (P : Program) (cafSet : Src.NatSet)
    (need : Src.NatMap (List FunId)) (hok : planOk P (.direct cafSet need) = true)
    (f : FunId) (hf : f ∈ P.exports) (vs : List Val) (dir : Bool) (k : Nat) :
    MatchRes dir (evalCall P (kP dir k) f vs)
      (evalCall (applyPlan P (.direct cafSet need)) (kQ dir k) f vs) := by
  have ⟨hexp, hCafPure, hFunFacts⟩ := direct_plan_facts hok
  have hfl : f < P.size := hexp f hf
  have hexpT : P.exports.contains f = true := List.contains_iff_mem.mpr hf
  have hcafF : cafSet.contains f = false := by
    cases h : cafSet.contains f with
    | false => rfl
    | true =>
      have hp := hCafPure f hfl
      simp [h, isPureCaf, hf] at hp
  cases k with
  | zero =>
    simp only [evalCall, applyPlan_fun?]
    cases hfd : P.fun? f with
    | none => exact MatchRes.stuck
    | some fd =>
      simp only [Option.map_some]
      have hplen : (transformFun P (.direct cafSet need) f fd).params.length = fd.params.length := by
        unfold transformFun
        simp only [hcafF, Bool.false_eq_true, ↓reduceIte]
        cases need.getD f [] <;> simp [hf]
      rw [hplen]
      by_cases hlen : vs.length = fd.params.length
      · simp only [hlen, ↓reduceIte]
        cases dir with
        | true => exact MatchRes.timeout_left
        | false => exact MatchRes.timeout_right
      · simp only [hlen, ↓reduceIte]; exact MatchRes.stuck
  | succ k0 =>
    have hkP : kP dir (k0 + 1) = kP dir k0 + 1 := by cases dir <;> rfl
    have hkQ : kQ dir (k0 + 1) = kQ dir k0 + 1 := by cases dir <;> rfl
    rw [hkP, hkQ]
    simp only [evalCall, applyPlan_fun?]
    cases hfd : P.fun? f with
    | none => exact MatchRes.stuck
    | some fd =>
      simp only [Option.map_some]
      have ⟨hnull, hnoncaf⟩ := hFunFacts f hfl fd hfd
      have ⟨hSelf, hCalls⟩ := hnoncaf hcafF
      cases hns : need.getD f [] with
      | nil =>
        have htf : transformFun P (.direct cafSet need) f fd = fd := by
          simp [transformFun, hcafF, hns]
        rw [htf]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          have hrew : rewriteDirect cafSet need [] (freshBase fd) fd.body = fd.body :=
            rewriteDirect_nil_id fd.body (hns ▸ hCalls)
          have hstep := (eval_direct_ind P cafSet need hok dir k0).2 [] (freshBase fd)
            (bindAll .leaf (fd.params.map (·.1)) vs)
            (bindAll .leaf (fd.params.map (·.1)) vs) [] [] fd.body
            (fun _ h => nomatch h) (freshBase_gt_body fd) hnull (hns ▸ hCalls)
            (fun _ _ => rfl) (fun _ _ h => by simp at h) .nil
          rwa [hrew] at hstep
        · simp only [hlen, ↓reduceIte]; exact MatchRes.stuck
      | cons c0 cs =>
        let ns := c0 :: cs
        have htf : transformFun P (.direct cafSet need) f fd =
            { fd with
              body := prependCafCalls (freshBase fd) 0 ns (rewriteDirect cafSet need ns (freshBase fd) fd.body)
              vars := freshBase fd + ns.length } := by
          simp [transformFun, hcafF, hns, hf, ns]
        rw [htf]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          cases hkq : kQ dir k0 with
          | zero =>
            cases dir with
            | true => simp [kQ] at hkq
            | false =>
              have ⟨hinc0, hlt0⟩ := hSelf c0 (by rw [hns]; exact List.mem_cons_self ..)
              have hp0 : isPureCaf P c0 = true := by
                have := hCafPure c0 hlt0; simp [hinc0] at this; exact this
              simp only [ns, prependCafCalls, eval, evalArgs]
              rw [(isPureCaf_evalCall_zero hp0).2 (.direct cafSet need) hinc0]
              exact MatchRes.timeout_right
          | succ kq0 =>
            rw [prependCafCalls_eval P (.direct cafSet need) (freshBase fd) 0 ns
              (bindAll .leaf (fd.params.map (·.1)) vs) kq0 [] _ (fun c hc => by
                have ⟨hinc, hclt⟩ := hSelf c (hns ▸ hc)
                have hp := hCafPure c hclt
                simp [hinc] at hp
                exact ⟨hinc, hp⟩)]
            rw [← hkq]
            have hlt : ∀ x < freshBase fd,
                (bindAll .leaf (fd.params.map (·.1)) vs).get? x =
                (bindAll (bindAll .leaf (fd.params.map (·.1)) vs)
                  ((List.range ns.length).map (fun j => freshBase fd + 0 + j))
                  (ns.map (cafVal P))).get? x := by
              intro x hx
              symm
              exact bindAll_preserve_lt (fun p hp => by
                simp only [List.mem_map, List.mem_range] at hp
                obtain ⟨i, _, rfl⟩ := hp; omega) x hx
            have hcafs : ∀ i c', ns[i]? = some c' →
                (bindAll (bindAll .leaf (fd.params.map (·.1)) vs)
                  ((List.range ns.length).map (fun j => freshBase fd + 0 + j))
                  (ns.map (cafVal P))).get? (freshBase fd + i) = some (cafVal P c') := by
              intro i c' hi
              have hlen_eq : (ns.map (cafVal P)).length = ns.length := List.length_map ..
              have hget' : (ns.map (cafVal P))[i]? = some (cafVal P c') := by
                simp [List.getElem?_map, hi]
              simpa [hlen_eq] using bindAll_range_get? (freshBase fd) 0
                (bindAll .leaf (fd.params.map (·.1)) vs) (ns.map (cafVal P)) i (cafVal P c') hget'
            exact (eval_direct_ind P cafSet need hok dir k0).2 ns (freshBase fd)
              (bindAll .leaf (fd.params.map (·.1)) vs) _ [] [] fd.body
              (by dsimp only [ns]; rwa [← hns]) (freshBase_gt_body fd) hnull
              (by dsimp only [ns]; rwa [← hns]) hlt hcafs .nil
        · simp only [hlen, ↓reduceIte]; exact MatchRes.stuck

/-! ## Bundled-mode simulation -/

private def BundledCallsOk (P : Program) (cafSet usesCaf : Src.NatSet) (allCafs : List FunId)
    (selfUses : Bool) (c : Code) : Prop :=
  ∀ g ∈ directCalls c, !P.exports.contains g = true ∧ g < P.size ∧
    (if cafSet.contains g then selfUses = true ∧ allCafs.contains g = true
     else usesCaf.contains g = true → selfUses = true)

private theorem bundledCallsOk_of_bool {P : Program} {cafSet usesCaf : Src.NatSet}
    {allCafs : List FunId} {selfUses : Bool} {c : Code}
    (h1 : (directCalls c).all (fun g => !P.exports.contains g && g < P.size) = true)
    (h2 : (directCalls c).all (fun g =>
      if cafSet.contains g then selfUses && allCafs.contains g
      else !usesCaf.contains g || selfUses) = true) :
    BundledCallsOk P cafSet usesCaf allCafs selfUses c := by
  intro g hg
  have ha := List.all_eq_true.mp h1 g hg
  have hb := List.all_eq_true.mp h2 g hg
  simp only [Bool.and_eq_true] at ha
  refine ⟨by simpa using ha.1, of_decide_eq_true ha.2, ?_⟩
  cases hcg : cafSet.contains g with
  | true =>
    simp only [hcg, ↓reduceIte, Bool.and_eq_true] at hb ⊢
    exact hb
  | false =>
    simp only [hcg, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true'] at hb ⊢
    intro hu
    rcases hb with h | h
    · rw [hu] at h; cases h
    · exact h

mutual
private theorem rewriteBundled_next_le (cafSet usesCaf : Src.NatSet) (c2 : CtorInfo)
    (tree : CafTree) (bundleVar : Nat) :
    ∀ (c : Code) (next : Nat),
      next ≤ (rewriteBundled cafSet usesCaf c2 tree bundleVar c next).2
  | .bind x (.call g as) k, next => by
    have hk := rewriteBundled_next_le cafSet usesCaf c2 tree bundleVar k next
    simp only [rewriteBundled]
    split
    · split
      · dsimp only; omega
      · exact hk
    · exact hk
  | .bind x (.arg _) k, next => rewriteBundled_next_le cafSet usesCaf c2 tree bundleVar k next
  | .bind x (.ctor _ _) k, next => rewriteBundled_next_le cafSet usesCaf c2 tree bundleVar k next
  | .bind x (.proj _ _ _) k, next => rewriteBundled_next_le cafSet usesCaf c2 tree bundleVar k next
  | .bind x (.prim _ _) k, next => rewriteBundled_next_le cafSet usesCaf c2 tree bundleVar k next
  | .jp _ _ _ b k, next => by
    have hb := rewriteBundled_next_le cafSet usesCaf c2 tree bundleVar b next
    have hk := rewriteBundled_next_le cafSet usesCaf c2 tree bundleVar k
      (rewriteBundled cafSet usesCaf c2 tree bundleVar b next).2
    simp only [rewriteBundled]; omega
  | .jmp _ _, next => Nat.le_refl _
  | .case _ alts d, next => by
    have ha := rewriteBundledAlts_next_le cafSet usesCaf c2 tree bundleVar alts next
    have hd := rewriteBundledOpt_next_le cafSet usesCaf c2 tree bundleVar d
      (rewriteBundledAlts cafSet usesCaf c2 tree bundleVar alts next).2
    simp only [rewriteBundled]; omega
  | .ret _, next => Nat.le_refl _
  | .tcall g _, next => by
    simp only [rewriteBundled]
    split
    · split
      · dsimp only; omega
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  | .trap, next => Nat.le_refl _

private theorem rewriteBundledAlts_next_le (cafSet usesCaf : Src.NatSet) (c2 : CtorInfo)
    (tree : CafTree) (bundleVar : Nat) :
    ∀ (alts : List Alt) (next : Nat),
      next ≤ (rewriteBundledAlts cafSet usesCaf c2 tree bundleVar alts next).2
  | [], next => Nat.le_refl _
  | .mk _ b :: rest, next => by
    have hb := rewriteBundled_next_le cafSet usesCaf c2 tree bundleVar b next
    have hr := rewriteBundledAlts_next_le cafSet usesCaf c2 tree bundleVar rest
      (rewriteBundled cafSet usesCaf c2 tree bundleVar b next).2
    simp only [rewriteBundledAlts]; omega

private theorem rewriteBundledOpt_next_le (cafSet usesCaf : Src.NatSet) (c2 : CtorInfo)
    (tree : CafTree) (bundleVar : Nat) :
    ∀ (d : Option Code) (next : Nat),
      next ≤ (rewriteBundledOpt cafSet usesCaf c2 tree bundleVar d next).2
  | none, next => Nat.le_refl _
  | some c, next => rewriteBundled_next_le cafSet usesCaf c2 tree bundleVar c next
end

private theorem eval_unchanged_code_step (P : Program) (plan : Plan)
    (cafSet usesCaf : Src.NatSet) (allCafs : List FunId) (dir : Bool) (k : Nat)
    (hCallUnchanged : ∀ (f : FunId) (vs : List Val),
      f < P.size → !P.exports.contains f = true → !cafSet.contains f = true →
      !usesCaf.contains f = true →
      MatchRes dir (evalCall P (kP dir k) f vs) (evalCall (applyPlan P plan) (kQ dir k) f vs))
    (hSmall : ∀ (k0 : Nat), k = k0 + 1 →
      ∀ (ρ : Env) (J : List JEntry) (c : Code),
      BundledCallsOk P cafSet usesCaf allCafs false c →
      (∀ e ∈ J, BundledCallsOk P cafSet usesCaf allCafs false e.body) →
      MatchRes dir (eval P (kP dir k0) ρ J c) (eval (applyPlan P plan) (kQ dir k0) ρ J c)) :
    ∀ (m : Nat) (c : Code) (ρ : Env) (J : List JEntry),
      c.size + jweight J ≤ m →
      BundledCallsOk P cafSet usesCaf allCafs false c →
      (∀ e ∈ J, BundledCallsOk P cafSet usesCaf allCafs false e.body) →
      MatchRes dir (eval P (kP dir k) ρ J c) (eval (applyPlan P plan) (kQ dir k) ρ J c) := by
  intro m
  induction m with
  | zero => intro c _ J hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c ρ J hm hcalls hJ
    cases c with
    | bind x r body =>
      cases r with
      | call g as =>
        have hg := hcalls g (List.mem_cons_self ..)
        have hnc : cafSet.contains g = false := by
          cases h : cafSet.contains g with
          | false => rfl
          | true => simp [h] at hg
        have hnu : usesCaf.contains g = false := by
          cases h : usesCaf.contains g with
          | false => rfl
          | true => simp [hnc, h] at hg
        rw [eval, eval]
        cases evalArgs ρ as with
        | none => exact MatchRes.stuck
        | some vs =>
          apply MatchRes.bind (hCallUnchanged g vs hg.2.1 hg.1 (by simp [hnc]) (by simp [hnu]))
          intro v _ _
          exact ih body (ρ.insert x v) J (by simp [Code.size] at hm; omega)
            (fun g' hg' => hcalls g' (List.mem_cons_of_mem _ hg')) hJ
      | arg a =>
        simp only [eval, applyPlan_evalRhs]
        apply MatchRes.bind (MatchRes.refl _)
        intro v _ _
        exact ih body (ρ.insert x v) J (by simp [Code.size] at hm; omega) hcalls hJ
      | ctor ci as =>
        simp only [eval, applyPlan_evalRhs]
        apply MatchRes.bind (MatchRes.refl _)
        intro v _ _
        exact ih body (ρ.insert x v) J (by simp [Code.size] at hm; omega) hcalls hJ
      | proj y ci idx =>
        simp only [eval, applyPlan_evalRhs]
        apply MatchRes.bind (MatchRes.refl _)
        intro v _ _
        exact ih body (ρ.insert x v) J (by simp [Code.size] at hm; omega) hcalls hJ
      | prim op as =>
        simp only [eval, applyPlan_evalRhs]
        apply MatchRes.bind (MatchRes.refl _)
        intro v _ _
        exact ih body (ρ.insert x v) J (by simp [Code.size] at hm; omega) hcalls hJ
    | jp j ps rec b body =>
      rw [eval, eval]
      apply ih body ρ ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: J)
      · simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega
      · exact fun g hg => hcalls g (List.mem_append_right _ hg)
      · intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · exact fun g hg => hcalls g (List.mem_append_left _ hg)
        · exact hJ e hmem
    | jmp j as =>
      rw [eval, eval]
      cases hl : lookupJ j J with
      | none => exact MatchRes.stuck
      | some p =>
        obtain ⟨e, r⟩ := p
        have heMem : e ∈ J ∧ ∀ e' ∈ r, e' ∈ J := by
          clear hm hcalls hJ ih hSmall
          induction J with
          | nil => simp [lookupJ] at hl
          | cons hd tl ihL =>
            simp only [lookupJ] at hl
            split at hl
            · cases hl; exact ⟨List.mem_cons_self .., fun _ h => List.mem_cons_of_mem _ h⟩
            · obtain ⟨h1, h2⟩ := ihL hl
              exact ⟨List.mem_cons_of_mem _ h1, fun _ h => List.mem_cons_of_mem _ (h2 _ h)⟩
        have hAfter : ∀ e' ∈ e.after r, BundledCallsOk P cafSet usesCaf allCafs false e'.body := by
          intro e' he'
          unfold JEntry.after at he'
          split at he'
          · rcases List.mem_cons.mp he' with rfl | hm'
            · exact hJ e heMem.1
            · exact hJ e' (heMem.2 e' hm')
          · exact hJ e' (heMem.2 e' he')
        cases evalArgs ρ as with
        | none => exact MatchRes.stuck
        | some vs =>
          by_cases hlen : vs.length = e.params.length
          · simp only [hlen, ↓reduceIte]
            cases hch : e.charged with
            | true =>
              cases k with
              | zero =>
                cases dir with
                | true => simp [kP]; exact MatchRes.timeout_left
                | false => simp [kQ]; exact MatchRes.timeout_right
              | succ k0 =>
                cases dir with
                | true =>
                  simp only [kP, kQ, ↓reduceIte]
                  exact hSmall k0 rfl (bindAll e.env e.params vs) (e.after r) e.body
                    (hJ e heMem.1) hAfter
                | false =>
                  simp only [kP, kQ, Bool.false_eq_true, ↓reduceIte]
                  exact hSmall k0 rfl (bindAll e.env e.params vs) (e.after r) e.body
                    (hJ e heMem.1) hAfter
            | false =>
              have hw := lookupJ_weight j hl
              have hwa : jweight (e.after r) = jweight r := e.jweight_after r
              apply ih e.body (bindAll e.env e.params vs) (e.after r)
              · simp [Code.size, JEntry.weight, hch] at hm hw ⊢; omega
              · exact hJ e heMem.1
              · exact hAfter
          · simp only [hlen, ↓reduceIte]; exact MatchRes.stuck
    | case x alts d =>
      rw [eval, eval, applyPlan_known]
      cases ρ.get? x with
      | none => exact MatchRes.stuck
      | some v =>
        dsimp only
        cases v.asCtor P.known with
        | none => exact MatchRes.stuck
        | some kv =>
          obtain ⟨key, _⟩ := kv
          dsimp only
          have hAlts : ∀ (as' : List Alt),
              (∀ g ∈ directCallsAlts as', !P.exports.contains g = true ∧ g < P.size ∧
                (if cafSet.contains g then false = true ∧ allCafs.contains g = true
                 else usesCaf.contains g = true → false = true)) →
              Code.altsSize as' + Code.optSize d + jweight J ≤ m →
              MatchRes dir (evalAlts P (kP dir k) ρ J key as' d)
                (evalAlts (applyPlan P plan) (kQ dir k) ρ J key as' d) := by
            intro as'; induction as' with
            | nil =>
              intro _ hsz
              cases d with
              | none => simp only [evalAlts]; exact MatchRes.stuck
              | some dc =>
                simp only [evalAlts]
                exact ih dc ρ J (by simp [Code.optSize] at hsz; omega)
                  (fun g hg => hcalls g (List.mem_append_right _ hg)) hJ
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro hca hsz
                simp only [evalAlts]
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte]
                  exact ih ab ρ J (by simp [Code.altsSize] at hsz; omega)
                    (fun g hg => hca g (List.mem_append_left _ hg)) hJ
                · simp only [hkeq, ↓reduceIte]
                  exact ihA (fun g hg => hca g (List.mem_append_right _ hg))
                    (by simp [Code.altsSize] at hsz; omega)
          apply hAlts alts (fun g hg => hcalls g (List.mem_append_left _ hg))
          simp [Code.size] at hm; omega
    | ret a => rw [eval, eval]; exact MatchRes.refl _
    | tcall g as =>
      have hg := hcalls g (List.mem_cons_self ..)
      have hnc : cafSet.contains g = false := by
        cases h : cafSet.contains g with
        | false => rfl
        | true => simp [h] at hg
      have hnu : usesCaf.contains g = false := by
        cases h : usesCaf.contains g with
        | false => rfl
        | true => simp [hnc, h] at hg
      rw [eval, eval]
      cases evalArgs ρ as with
      | none => exact MatchRes.stuck
      | some vs =>
        exact hCallUnchanged g vs hg.2.1 hg.1 (by simp [hnc]) (by simp [hnu])
    | trap => rw [eval, eval]; exact MatchRes.refl _

private structure BundledJRel (P : Program) (cafSet usesCaf : Src.NatSet)
    (allCafs : List FunId) (c2 : CtorInfo) (tree : CafTree) (base bundleVar : Nat)
    (e₁ e₂ : JEntry) : Prop where
  id_eq : e₂.id = e₁.id
  charged_eq : e₂.charged = e₁.charged
  params_eq : e₂.params = e₁.params
  isRec_eq : e₂.isRec = e₁.isRec
  body_eq : ∃ nextJ, bundleVar < nextJ ∧
    e₂.body = (rewriteBundled cafSet usesCaf c2 tree bundleVar e₁.body nextJ).1
  max_body : maxCodeVar e₁.body < base
  max_params : ∀ p ∈ e₁.params, p < base
  nullary : cafCallsNullary (cafSet.contains ·) e₁.body = true
  calls_ok : BundledCallsOk P cafSet usesCaf allCafs true e₁.body
  env_lt : ∀ x < base, e₁.env.get? x = e₂.env.get? x
  env_bundle : e₂.env.get? bundleVar = some (treeVal P c2 tree)

private theorem bundledJRel_after {P : Program} {cafSet usesCaf : Src.NatSet}
    {allCafs : List FunId} {c2 : CtorInfo} {tree : CafTree} {base bundleVar : Nat}
    {e₁ e₂ : JEntry} {J₁ J₂ : List JEntry}
    (he : BundledJRel P cafSet usesCaf allCafs c2 tree base bundleVar e₁ e₂)
    (hJ : Forall2 (BundledJRel P cafSet usesCaf allCafs c2 tree base bundleVar) J₁ J₂) :
    Forall2 (BundledJRel P cafSet usesCaf allCafs c2 tree base bundleVar)
      (e₁.after J₁) (e₂.after J₂) := by
  unfold JEntry.after
  cases hrec : e₁.isRec with
  | true =>
    have hrec2 : e₂.isRec = true := he.isRec_eq.trans hrec
    simp only [hrec2, ↓reduceIte]
    exact .cons { he with charged_eq := rfl, isRec_eq := by simp [hrec, hrec2] } hJ
  | false =>
    have hrec2 : e₂.isRec = false := he.isRec_eq.trans hrec
    simp only [hrec2, Bool.false_eq_true, ↓reduceIte]
    exact hJ

private theorem bundledJRel_lookup {P : Program} {cafSet usesCaf : Src.NatSet}
    {allCafs : List FunId} {c2 : CtorInfo} {tree : CafTree} {base bundleVar : Nat}
    (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry},
      Forall2 (BundledJRel P cafSet usesCaf allCafs c2 tree base bundleVar) J₁ J₂ →
      match lookupJ j J₁, lookupJ j J₂ with
      | none, none => True
      | some (e₁, r₁), some (e₂, r₂) =>
        BundledJRel P cafSet usesCaf allCafs c2 tree base bundleVar e₁ e₂ ∧
          Forall2 (BundledJRel P cafSet usesCaf allCafs c2 tree base bundleVar) r₁ r₂
      | _, _ => False
  | [], [], .nil => trivial
  | e₁ :: J₁, e₂ :: J₂, .cons he hJ => by
    simp only [lookupJ, he.id_eq]
    by_cases hid : e₁.id = j
    · simp only [hid, ↓reduceIte]; exact ⟨he, hJ⟩
    · simp only [hid, ↓reduceIte]; exact bundledJRel_lookup j hJ

private theorem eval_bundled_code_step (P : Program) (cafSet usesCaf : Src.NatSet)
    (allCafs : List FunId) (c2 : CtorInfo) (tree : CafTree) (dir : Bool) (k : Nat)
    (hCafPure : ∀ f < P.size, (!cafSet.contains f || isPureCaf P f) = true)
    (hAllCafs : ∀ c ∈ allCafs, cafSet.contains c = true ∧ c < P.size ∧ (cafTreePath c tree).isSome = true)
    (hCallEq : ∀ (f : FunId) (vs : List Val),
      f < P.size → !P.exports.contains f = true → !cafSet.contains f = true →
      MatchRes dir (evalCall P (kP dir k) f vs)
        (evalCall (applyPlan P (.bundled cafSet allCafs c2 tree usesCaf)) (kQ dir k) f
          (if usesCaf.contains f then vs ++ [treeVal P c2 tree] else vs)))
    (hSmall : ∀ (k0 : Nat), k = k0 + 1 →
      ∀ (base bundleVar next : Nat) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry) (c : Code),
      base ≤ bundleVar → bundleVar < next →
      maxCodeVar c < base →
      cafCallsNullary (cafSet.contains ·) c = true →
      BundledCallsOk P cafSet usesCaf allCafs true c →
      (∀ x < base, ρ₁.get? x = ρ₂.get? x) →
      ρ₂.get? bundleVar = some (treeVal P c2 tree) →
      Forall2 (BundledJRel P cafSet usesCaf allCafs c2 tree base bundleVar) J₁ J₂ →
      MatchRes dir (eval P (kP dir k0) ρ₁ J₁ c)
        (eval (applyPlan P (.bundled cafSet allCafs c2 tree usesCaf)) (kQ dir k0) ρ₂ J₂
          (rewriteBundled cafSet usesCaf c2 tree bundleVar c next).1))
    (base bundleVar : Nat) (hbb : base ≤ bundleVar) :
    ∀ (m : Nat) (c : Code) (next : Nat) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      bundleVar < next →
      maxCodeVar c < base →
      cafCallsNullary (cafSet.contains ·) c = true →
      BundledCallsOk P cafSet usesCaf allCafs true c →
      (∀ x < base, ρ₁.get? x = ρ₂.get? x) →
      ρ₂.get? bundleVar = some (treeVal P c2 tree) →
      Forall2 (BundledJRel P cafSet usesCaf allCafs c2 tree base bundleVar) J₁ J₂ →
      MatchRes dir (eval P (kP dir k) ρ₁ J₁ c)
        (eval (applyPlan P (.bundled cafSet allCafs c2 tree usesCaf)) (kQ dir k) ρ₂ J₂
          (rewriteBundled cafSet usesCaf c2 tree bundleVar c next).1) := by
  intro m
  induction m with
  | zero => intro c _ _ _ J₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c next ρ₁ ρ₂ J₁ J₂ hm hbn hmax hnull hcalls hlt hbun hJ
    let plan := Plan.bundled cafSet allCafs c2 tree usesCaf
    let Q := applyPlan P plan
    cases c with
    | bind x r body =>
      cases r with
      | call g as =>
        simp only [maxCodeVar, maxRhsVar] at hmax
        simp only [cafCallsNullary, Bool.and_eq_true] at hnull
        have hg := hcalls g (List.mem_cons_self ..)
        have hkCalls : BundledCallsOk P cafSet usesCaf allCafs true body :=
          fun g' hg' => hcalls g' (List.mem_cons_of_mem _ hg')
        cases hcg : cafSet.contains g with
        | true =>
          simp only [hcg, ↓reduceIte] at hg
          have hgMem : g ∈ allCafs := List.contains_iff_mem.mp hg.2.2.2
          have ⟨_, _, hpathSome⟩ := hAllCafs g hgMem
          obtain ⟨path, hpath⟩ := Option.isSome_iff_exists.mp hpathSome
          have hasNil : as = [] := by
            have := hnull.1; simp [hcg] at this; exact this
          subst hasNil
          have hgpure : isPureCaf P g = true := by
            have := hCafPure g hg.2.1; simp [hcg] at this; exact this
          have hnext1 : next ≤ (rewriteBundled cafSet usesCaf c2 tree bundleVar body next).2 :=
            rewriteBundled_next_le cafSet usesCaf c2 tree bundleVar body next
          simp only [rewriteBundled, hcg, ↓reduceIte, hpath]
          rw [eval]
          simp only [evalArgs]
          cases hkp : kP dir k with
          | zero =>
            cases dir with
            | true => rw [(isPureCaf_evalCall_zero hgpure).1]; exact MatchRes.timeout_left
            | false => simp [kP] at hkp
          | succ kp0 =>
            rw [(cafVal_spec hgpure).1 kp0]
            dsimp only
            rw [← hkp]
            obtain ⟨ρ', hag', hdst', hev⟩ :=
              emitProjPath_eval P plan c2 tree g path x bundleVar
                (rewriteBundled cafSet usesCaf c2 tree bundleVar body next).2
                ρ₂ (kQ dir k) J₂
                (rewriteBundled cafSet usesCaf c2 tree bundleVar body next).1
                hpath hbun (by omega)
            rw [hev]
            apply ih body next (ρ₁.insert x (cafVal P g)) ρ' J₁ J₂
            · simp [Code.size] at hm; omega
            · exact hbn
            · omega
            · exact hnull.2
            · exact hkCalls
            · intro y hy
              by_cases hyx : y = x
              · subst hyx; rw [nm_get?_insert_self, hdst']
              · rw [nm_get?_insert_ne hyx, hag' y (by omega) hyx, hlt y hy]
            · rw [hag' bundleVar (by omega) (by omega), hbun]
            · exact hJ
        | false =>
          simp only [hcg, Bool.false_eq_true, ↓reduceIte] at hg
          simp only [rewriteBundled, hcg, Bool.false_eq_true, ↓reduceIte]
          rw [eval, eval]
          have hargsEq : evalArgs ρ₂ as = evalArgs ρ₁ as := (evalArgs_lt hlt (by omega)).symm
          cases hvs : evalArgs ρ₁ as with
          | none =>
            rw [hvs] at hargsEq
            cases usesCaf.contains g with
            | false => simp [hargsEq]; exact MatchRes.stuck
            | true => simp [evalArgs_append_none hargsEq]; exact MatchRes.stuck
          | some vs =>
            rw [hvs] at hargsEq
            have hargsQ : evalArgs ρ₂ (if usesCaf.contains g then as ++ [.var bundleVar] else as) =
                some (if usesCaf.contains g then vs ++ [treeVal P c2 tree] else vs) := by
              cases usesCaf.contains g with
              | false => simpa using hargsEq
              | true =>
                simp only [↓reduceIte]
                exact evalArgs_append hargsEq (by simp [evalArgs, Arg.eval, hbun])
            rw [hargsQ]
            apply MatchRes.bind (hCallEq g vs hg.2.1 hg.1 (by simp [hcg]))
            intro v _ _
            apply ih body next (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
            · simp [Code.size] at hm; omega
            · exact hbn
            · omega
            · exact hnull.2
            · exact hkCalls
            · intro y hy
              by_cases hyx : y = x
              · subst hyx; simp [nm_get?_insert_self]
              · simp [nm_get?_insert_ne hyx, hlt y hy]
            · rw [nm_get?_insert_ne (by omega), hbun]
            · exact hJ
      | arg a =>
        simp only [maxCodeVar, maxRhsVar] at hmax
        simp only [cafCallsNullary] at hnull
        simp only [rewriteBundled]
        simp only [eval, applyPlan_evalRhs]
        rw [← evalRhs_lt hlt (by simp [maxRhsVar]; omega)]
        apply MatchRes.bind (MatchRes.refl _)
        intro v _ _
        apply ih body next (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
        · simp [Code.size] at hm; omega
        · exact hbn
        · omega
        · exact hnull
        · exact hcalls
        · intro y hy
          by_cases hyx : y = x
          · subst hyx; simp [nm_get?_insert_self]
          · simp [nm_get?_insert_ne hyx, hlt y hy]
        · rw [nm_get?_insert_ne (by omega), hbun]
        · exact hJ
      | ctor ci as =>
        simp only [maxCodeVar, maxRhsVar] at hmax
        simp only [cafCallsNullary] at hnull
        simp only [rewriteBundled]
        simp only [eval, applyPlan_evalRhs]
        rw [← evalRhs_lt hlt (by simp [maxRhsVar]; omega)]
        apply MatchRes.bind (MatchRes.refl _)
        intro v _ _
        apply ih body next (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
        · simp [Code.size] at hm; omega
        · exact hbn
        · omega
        · exact hnull
        · exact hcalls
        · intro y hy
          by_cases hyx : y = x
          · subst hyx; simp [nm_get?_insert_self]
          · simp [nm_get?_insert_ne hyx, hlt y hy]
        · rw [nm_get?_insert_ne (by omega), hbun]
        · exact hJ
      | proj y ci idx =>
        simp only [maxCodeVar, maxRhsVar] at hmax
        simp only [cafCallsNullary] at hnull
        simp only [rewriteBundled]
        simp only [eval, applyPlan_evalRhs]
        rw [← evalRhs_lt hlt (by simp [maxRhsVar]; omega)]
        apply MatchRes.bind (MatchRes.refl _)
        intro v _ _
        apply ih body next (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
        · simp [Code.size] at hm; omega
        · exact hbn
        · omega
        · exact hnull
        · exact hcalls
        · intro z hz
          by_cases hzx : z = x
          · subst hzx; simp [nm_get?_insert_self]
          · simp [nm_get?_insert_ne hzx, hlt z hz]
        · rw [nm_get?_insert_ne (by omega), hbun]
        · exact hJ
      | prim op as =>
        simp only [maxCodeVar, maxRhsVar] at hmax
        simp only [cafCallsNullary] at hnull
        simp only [rewriteBundled]
        simp only [eval, applyPlan_evalRhs]
        rw [← evalRhs_lt hlt (by simp [maxRhsVar]; omega)]
        apply MatchRes.bind (MatchRes.refl _)
        intro v _ _
        apply ih body next (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
        · simp [Code.size] at hm; omega
        · exact hbn
        · omega
        · exact hnull
        · exact hcalls
        · intro z hz
          by_cases hzx : z = x
          · subst hzx; simp [nm_get?_insert_self]
          · simp [nm_get?_insert_ne hzx, hlt z hz]
        · rw [nm_get?_insert_ne (by omega), hbun]
        · exact hJ
    | jp j ps rec b body =>
      simp only [maxCodeVar] at hmax
      simp only [cafCallsNullary, Bool.and_eq_true] at hnull
      simp only [rewriteBundled]
      rw [eval, eval]
      have hps : ∀ p ∈ ps, p < base := fun p hp => by
        have h1 := foldl_max_mem (xs := ps) (acc := 0) hp
        have h2 : ps.foldl max 0 < base := (Nat.max_lt.mp hmax).1
        exact Nat.lt_of_le_of_lt h1 h2
      have hb_lt : maxCodeVar b < base := (Nat.max_lt.mp (Nat.max_lt.mp hmax).2).1
      have hk_lt : maxCodeVar body < base := (Nat.max_lt.mp (Nat.max_lt.mp hmax).2).2
      have hnb : next ≤ (rewriteBundled cafSet usesCaf c2 tree bundleVar b next).2 :=
        rewriteBundled_next_le cafSet usesCaf c2 tree bundleVar b next
      have he : BundledJRel P cafSet usesCaf allCafs c2 tree base bundleVar
          { id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec }
          { id := j, charged := false, env := ρ₂, params := ps,
            body := (rewriteBundled cafSet usesCaf c2 tree bundleVar b next).1, isRec := rec } :=
        ⟨rfl, rfl, rfl, rfl, ⟨next, hbn, rfl⟩, hb_lt, hps, hnull.1,
          fun g hg => hcalls g (List.mem_append_left _ hg), hlt, hbun⟩
      apply ih body (rewriteBundled cafSet usesCaf c2 tree bundleVar b next).2 ρ₁ ρ₂ _ _
      · simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega
      · omega
      · omega
      · exact hnull.2
      · exact fun g hg => hcalls g (List.mem_append_right _ hg)
      · exact hlt
      · exact hbun
      · exact .cons he hJ
    | jmp j as =>
      simp only [maxCodeVar] at hmax
      simp only [rewriteBundled]
      rw [eval, eval, ← evalArgs_lt hlt hmax]
      have hlu := bundledJRel_lookup j hJ
      cases hl1 : lookupJ j J₁ with
      | none =>
        rw [hl1] at hlu
        cases hl2 : lookupJ j J₂ with
        | none => exact MatchRes.stuck
        | some _ => rw [hl2] at hlu; exact False.elim hlu
      | some p1 =>
        obtain ⟨e₁, r₁⟩ := p1
        rw [hl1] at hlu
        cases hl2 : lookupJ j J₂ with
        | none => rw [hl2] at hlu; exact False.elim hlu
        | some p2 =>
          obtain ⟨e₂, r₂⟩ := p2
          rw [hl2] at hlu
          obtain ⟨he, hr⟩ := hlu
          cases hvs : evalArgs ρ₁ as with
          | none => exact MatchRes.stuck
          | some vs =>
            simp only [he.params_eq, he.charged_eq]
            by_cases hlen : vs.length = e₁.params.length
            · simp only [hlen, ↓reduceIte]
              have hlt' := bindAll_agree_lt (ps := e₁.params) (vs := vs) he.env_lt
              have hbun' : (bindAll e₂.env e₁.params vs).get? bundleVar = some (treeVal P c2 tree) := by
                rw [bindAll_preserve_ge he.max_params bundleVar hbb]
                exact he.env_bundle
              obtain ⟨nextJ, hnextJ, hbodyEq⟩ := he.body_eq
              rw [hbodyEq]
              cases hch : e₁.charged with
              | true =>
                cases k with
                | zero =>
                  cases dir with
                  | true => simp [kP]; exact MatchRes.timeout_left
                  | false => simp [kQ]; exact MatchRes.timeout_right
                | succ k0 =>
                  cases dir with
                  | true =>
                    simp only [kP, kQ, ↓reduceIte]
                    exact hSmall k0 rfl base bundleVar nextJ
                      (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                      (e₁.after r₁) (e₂.after r₂) e₁.body hbb hnextJ
                      he.max_body he.nullary he.calls_ok hlt' hbun' (bundledJRel_after he hr)
                  | false =>
                    simp only [kP, kQ, Bool.false_eq_true, ↓reduceIte]
                    exact hSmall k0 rfl base bundleVar nextJ
                      (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                      (e₁.after r₁) (e₂.after r₂) e₁.body hbb hnextJ
                      he.max_body he.nullary he.calls_ok hlt' hbun' (bundledJRel_after he hr)
              | false =>
                have hw := lookupJ_weight j hl1
                have hwa : jweight (e₁.after r₁) = jweight r₁ := e₁.jweight_after r₁
                apply ih e₁.body nextJ (bindAll e₁.env e₁.params vs)
                  (bindAll e₂.env e₁.params vs) (e₁.after r₁) (e₂.after r₂)
                · simp [Code.size, JEntry.weight, hch] at hm hw ⊢; omega
                · exact hnextJ
                · exact he.max_body
                · exact he.nullary
                · exact he.calls_ok
                · exact hlt'
                · exact hbun'
                · exact bundledJRel_after he hr
            · simp only [hlen, ↓reduceIte]; exact MatchRes.stuck
    | case x alts d =>
      simp only [maxCodeVar] at hmax
      simp only [cafCallsNullary, Bool.and_eq_true] at hnull
      simp only [rewriteBundled]
      rw [eval, eval, ← hlt x (by omega), applyPlan_known]
      cases ρ₁.get? x with
      | none => exact MatchRes.stuck
      | some v =>
        dsimp only
        cases v.asCtor P.known with
        | none => exact MatchRes.stuck
        | some kv =>
          obtain ⟨key, _⟩ := kv
          dsimp only
          have hAlts : ∀ (as' : List Alt) (nx : Nat),
              bundleVar < nx →
              maxAltsVar as' < base →
              cafCallsNullaryAlts (cafSet.contains ·) as' = true →
              (∀ g ∈ directCallsAlts as', !P.exports.contains g = true ∧ g < P.size ∧
                (if cafSet.contains g then true = true ∧ allCafs.contains g = true
                 else usesCaf.contains g = true → true = true)) →
              Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              MatchRes dir (evalAlts P (kP dir k) ρ₁ J₁ key as' d)
                (evalAlts Q (kQ dir k) ρ₂ J₂ key
                  (rewriteBundledAlts cafSet usesCaf c2 tree bundleVar as' nx).1
                  (rewriteBundledOpt cafSet usesCaf c2 tree bundleVar d
                    (rewriteBundledAlts cafSet usesCaf c2 tree bundleVar as' nx).2).1) := by
            intro as'; induction as' with
            | nil =>
              intro nx hnx _ _ _ hsz
              cases d with
              | none => simp [evalAlts, rewriteBundledAlts, rewriteBundledOpt]; exact MatchRes.stuck
              | some dc =>
                simp only [evalAlts, rewriteBundledAlts, rewriteBundledOpt]
                simp only [maxOptVar] at hmax
                apply ih dc nx ρ₁ ρ₂ J₁ J₂
                · simp [Code.optSize] at hsz; omega
                · exact hnx
                · omega
                · exact hnull.2
                · exact fun g hg => hcalls g (List.mem_append_right _ hg)
                · exact hlt
                · exact hbun
                · exact hJ
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro nx hnx hma hna hca hsz
                simp only [rewriteBundledAlts, evalAlts]
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte]
                  apply ih ab nx ρ₁ ρ₂ J₁ J₂
                  · simp [Code.altsSize] at hsz; omega
                  · exact hnx
                  · simp [maxAltsVar] at hma; omega
                  · simp [cafCallsNullaryAlts] at hna; exact hna.1
                  · exact fun g hg => hca g (List.mem_append_left _ hg)
                  · exact hlt
                  · exact hbun
                  · exact hJ
                · simp only [hkeq, ↓reduceIte]
                  have hnb := rewriteBundled_next_le cafSet usesCaf c2 tree bundleVar ab nx
                  apply ihA (rewriteBundled cafSet usesCaf c2 tree bundleVar ab nx).2 (by omega)
                  · simp [maxAltsVar] at hma; omega
                  · simp [cafCallsNullaryAlts] at hna; exact hna.2
                  · exact fun g hg => hca g (List.mem_append_right _ hg)
                  · simp [Code.altsSize] at hsz; omega
          apply hAlts alts next hbn (by omega) hnull.1 (fun g hg => hcalls g (List.mem_append_left _ hg))
          simp [Code.size] at hm; omega
    | ret a =>
      simp only [maxCodeVar] at hmax
      simp only [rewriteBundled]
      rw [eval, eval, arg_eval_lt hlt hmax]
      exact MatchRes.refl _
    | tcall g as =>
      simp only [maxCodeVar] at hmax
      simp only [cafCallsNullary] at hnull
      have hg := hcalls g (List.mem_cons_self ..)
      cases hcg : cafSet.contains g with
      | true =>
        simp only [hcg, ↓reduceIte] at hg
        have hgMem : g ∈ allCafs := List.contains_iff_mem.mp hg.2.2.2
        have ⟨_, _, hpathSome⟩ := hAllCafs g hgMem
        obtain ⟨path, hpath⟩ := Option.isSome_iff_exists.mp hpathSome
        have hasNil : as = [] := by simp [hcg] at hnull; exact hnull
        subst hasNil
        have hgpure : isPureCaf P g = true := by
          have := hCafPure g hg.2.1; simp [hcg] at this; exact this
        simp only [rewriteBundled, hcg, ↓reduceIte, hpath]
        rw [eval]
        simp only [evalArgs]
        cases hkp : kP dir k with
        | zero =>
          cases dir with
          | true => rw [(isPureCaf_evalCall_zero hgpure).1]; exact MatchRes.timeout_left
          | false => simp [kP] at hkp
        | succ kp0 =>
          rw [(cafVal_spec hgpure).1 kp0]
          obtain ⟨ρ', _, hdst', hev⟩ :=
            emitProjPath_eval P plan c2 tree g path next bundleVar (next + 1)
              ρ₂ (kQ dir k) J₂ (.ret (.var next)) hpath hbun (by omega)
          rw [hev, eval]
          simp [Arg.eval, hdst', Result.ofOption]
          exact MatchRes.refl _
      | false =>
        simp only [hcg, Bool.false_eq_true, ↓reduceIte] at hg
        simp only [rewriteBundled, hcg, Bool.false_eq_true, ↓reduceIte]
        rw [eval, eval]
        have hargsEq : evalArgs ρ₂ as = evalArgs ρ₁ as := (evalArgs_lt hlt hmax).symm
        cases hvs : evalArgs ρ₁ as with
        | none =>
          rw [hvs] at hargsEq
          cases usesCaf.contains g with
          | false => simp [hargsEq]; exact MatchRes.stuck
          | true => simp [evalArgs_append_none hargsEq]; exact MatchRes.stuck
        | some vs =>
          rw [hvs] at hargsEq
          have hargsQ : evalArgs ρ₂ (if usesCaf.contains g then as ++ [.var bundleVar] else as) =
              some (if usesCaf.contains g then vs ++ [treeVal P c2 tree] else vs) := by
            cases usesCaf.contains g with
            | false => simpa using hargsEq
            | true =>
              simp only [↓reduceIte]
              exact evalArgs_append hargsEq (by simp [evalArgs, Arg.eval, hbun])
          rw [hargsQ]
          exact hCallEq g vs hg.2.1 hg.1 (by simp [hcg])
    | trap =>
      simp only [rewriteBundled]
      rw [eval, eval]
      exact MatchRes.refl _

private theorem bundled_plan_facts {P : Program} {cafSet usesCaf : Src.NatSet}
    {allCafs : List FunId} {c2 : CtorInfo} {tree : CafTree}
    (hok : planOk P (.bundled cafSet allCafs c2 tree usesCaf) = true) :
    (∀ f ∈ P.exports, f < P.size) ∧
    c2.arity = 2 ∧
    cafTreeLeavesIn allCafs tree = true ∧
    (∀ c ∈ allCafs, cafSet.contains c = true ∧ c < P.size ∧ (cafTreePath c tree).isSome = true) ∧
    (∀ f < P.size, (!cafSet.contains f || isPureCaf P f) = true) ∧
    (∀ f < P.size, ∀ fd, P.fun? f = some fd →
      cafCallsNullary (cafSet.contains ·) fd.body = true ∧
      (cafSet.contains f = false →
        BundledCallsOk P cafSet usesCaf allCafs (usesCaf.contains f) fd.body)) := by
  simp only [planOk, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hexp, hc2⟩, _⟩, _⟩, hleaves⟩, hallCafs⟩, hpure⟩, hbody⟩ := hok
  refine ⟨hexp, hc2, hleaves, ?_, hpure, ?_⟩
  · intro c hc
    have h := hallCafs c hc
    exact ⟨h.1.1, h.1.2, h.2⟩
  · intro f hfl fd hfd
    have hf := hbody f hfl
    rw [hfd] at hf
    simp only [Bool.and_eq_true] at hf
    refine ⟨hf.1.1, ?_⟩
    intro hnc
    have h2 := hf.2
    simp only [hnc, Bool.false_eq_true, ↓reduceIte] at h2
    exact bundledCallsOk_of_bool hf.1.2 h2

private theorem eval_bundled_ind (P : Program) (cafSet usesCaf : Src.NatSet)
    (allCafs : List FunId) (c2 : CtorInfo) (tree : CafTree)
    (hok : planOk P (.bundled cafSet allCafs c2 tree usesCaf) = true) (dir : Bool) :
    ∀ k : Nat,
      (∀ (f : FunId) (vs : List Val),
        f < P.size → !P.exports.contains f = true → !cafSet.contains f = true →
        MatchRes dir (evalCall P (kP dir k) f vs)
          (evalCall (applyPlan P (.bundled cafSet allCafs c2 tree usesCaf)) (kQ dir k) f
            (if usesCaf.contains f then vs ++ [treeVal P c2 tree] else vs))) ∧
      (∀ (ρ : Env) (J : List JEntry) (c : Code),
        BundledCallsOk P cafSet usesCaf allCafs false c →
        (∀ e ∈ J, BundledCallsOk P cafSet usesCaf allCafs false e.body) →
        MatchRes dir (eval P (kP dir k) ρ J c)
          (eval (applyPlan P (.bundled cafSet allCafs c2 tree usesCaf)) (kQ dir k) ρ J c)) ∧
      (∀ (base bundleVar next : Nat) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry) (c : Code),
        base ≤ bundleVar → bundleVar < next →
        maxCodeVar c < base →
        cafCallsNullary (cafSet.contains ·) c = true →
        BundledCallsOk P cafSet usesCaf allCafs true c →
        (∀ x < base, ρ₁.get? x = ρ₂.get? x) →
        ρ₂.get? bundleVar = some (treeVal P c2 tree) →
        Forall2 (BundledJRel P cafSet usesCaf allCafs c2 tree base bundleVar) J₁ J₂ →
        MatchRes dir (eval P (kP dir k) ρ₁ J₁ c)
          (eval (applyPlan P (.bundled cafSet allCafs c2 tree usesCaf)) (kQ dir k) ρ₂ J₂
            (rewriteBundled cafSet usesCaf c2 tree bundleVar c next).1)) := by
  have ⟨_, _, _, hAllCafs, hCafPure, hFunFacts⟩ := bundled_plan_facts hok
  let plan := Plan.bundled cafSet allCafs c2 tree usesCaf
  intro k
  induction k with
  | zero =>
    have hCall0 : ∀ (f : FunId) (vs : List Val),
        f < P.size → !P.exports.contains f = true → !cafSet.contains f = true →
        MatchRes dir (evalCall P (kP dir 0) f vs)
          (evalCall (applyPlan P plan) (kQ dir 0) f
            (if usesCaf.contains f then vs ++ [treeVal P c2 tree] else vs)) := by
      intro f vs _ hne hnc
      have hcafF : cafSet.contains f = false := by simpa using hnc
      have hexpF : f ∉ P.exports := by simpa using hne
      simp only [evalCall, applyPlan_fun?]
      cases hfd : P.fun? f with
      | none => exact MatchRes.stuck
      | some fd =>
        simp only [Option.map_some]
        cases huf : usesCaf.contains f with
        | false =>
          have htf : transformFun P plan f fd = fd := by simp [plan, transformFun, hcafF, huf]
          simp only [htf, Bool.false_eq_true, ↓reduceIte]
          by_cases hlen : vs.length = fd.params.length
          · simp only [hlen, ↓reduceIte]
            cases dir with
            | true => exact MatchRes.timeout_left
            | false => exact MatchRes.timeout_right
          · simp only [hlen, ↓reduceIte]; exact MatchRes.stuck
        | true =>
          have hplen : (transformFun P plan f fd).params.length = fd.params.length + 1 := by
            simp [plan, transformFun, hcafF, huf, hexpF]
          simp only [hplen, ↓reduceIte, List.length_append, List.length_singleton]
          by_cases hlen : vs.length = fd.params.length
          · have hlen2 : vs.length + 1 = fd.params.length + 1 := by omega
            simp only [hlen, hlen2, ↓reduceIte]
            cases dir with
            | true => exact MatchRes.timeout_left
            | false => exact MatchRes.timeout_right
          · have hlen2 : ¬(vs.length + 1 = fd.params.length + 1) := by omega
            simp only [hlen, hlen2, ↓reduceIte]; exact MatchRes.stuck
    have hCallUn0 : ∀ (f : FunId) (vs : List Val),
        f < P.size → !P.exports.contains f = true → !cafSet.contains f = true →
        !usesCaf.contains f = true →
        MatchRes dir (evalCall P (kP dir 0) f vs) (evalCall (applyPlan P plan) (kQ dir 0) f vs) := by
      intro f vs hfl hne hnc hnu
      have huf : usesCaf.contains f = false := by simpa using hnu
      simpa [huf] using hCall0 f vs hfl hne hnc
    refine ⟨hCall0, ?_, ?_⟩
    · intro ρ J c hcalls hJ
      exact eval_unchanged_code_step P plan cafSet usesCaf allCafs dir 0 hCallUn0
        (fun _ h => nomatch h) (c.size + jweight J) c ρ J (Nat.le_refl _) hcalls hJ
    · intro base bundleVar next ρ₁ ρ₂ J₁ J₂ c hbb hbn hmax hnull hcalls hlt hbun hJ
      exact eval_bundled_code_step P cafSet usesCaf allCafs c2 tree dir 0
        hCafPure hAllCafs hCall0 (fun _ h => nomatch h) base bundleVar hbb
        (c.size + jweight J₁) c next ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hbn hmax hnull hcalls hlt hbun hJ
  | succ k0 ih =>
    have hCallS : ∀ (f : FunId) (vs : List Val),
        f < P.size → !P.exports.contains f = true → !cafSet.contains f = true →
        MatchRes dir (evalCall P (kP dir (k0 + 1)) f vs)
          (evalCall (applyPlan P plan) (kQ dir (k0 + 1)) f
            (if usesCaf.contains f then vs ++ [treeVal P c2 tree] else vs)) := by
      intro f vs hfl hne hnc
      have hcafF : cafSet.contains f = false := by simpa using hnc
      have hexpF : f ∉ P.exports := by simpa using hne
      have hkP : kP dir (k0 + 1) = kP dir k0 + 1 := by cases dir <;> rfl
      have hkQ : kQ dir (k0 + 1) = kQ dir k0 + 1 := by cases dir <;> rfl
      rw [hkP, hkQ]
      simp only [evalCall, applyPlan_fun?]
      cases hfd : P.fun? f with
      | none => exact MatchRes.stuck
      | some fd =>
        simp only [Option.map_some]
        have ⟨hnull, hnoncaf⟩ := hFunFacts f hfl fd hfd
        have hCalls := hnoncaf hcafF
        cases huf : usesCaf.contains f with
        | false =>
          have htf : transformFun P plan f fd = fd := by
            simp [plan, transformFun, hcafF, huf]
          simp only [htf, Bool.false_eq_true, ↓reduceIte]
          by_cases hlen : vs.length = fd.params.length
          · simp only [hlen, ↓reduceIte]
            exact ih.2.1 (bindAll .leaf (fd.params.map (·.1)) vs) [] fd.body
              (huf ▸ hCalls) (fun _ h => nomatch h)
          · simp only [hlen, ↓reduceIte]; exact MatchRes.stuck
        | true =>
          let base := freshBase fd
          have htf : transformFun P plan f fd =
              { fd with
                params := fd.params ++ [(base, Rep.tobj)]
                contracts := fd.contracts ++ [Ixon.V3.BinderMode.many]
                body := (rewriteBundled cafSet usesCaf c2 tree base fd.body (base + 1)).1
                vars := (rewriteBundled cafSet usesCaf c2 tree base fd.body (base + 1)).2 } := by
            simp [plan, transformFun, hcafF, huf, hexpF, base]
          simp only [htf, ↓reduceIte, List.length_append, List.length_singleton]
          by_cases hlen : vs.length = fd.params.length
          · have hlen2 : vs.length + 1 = fd.params.length + 1 := by omega
            simp only [hlen, hlen2, ↓reduceIte, List.map_append, List.map_singleton]
            have hba : bindAll .leaf (fd.params.map (·.1) ++ [base]) (vs ++ [treeVal P c2 tree]) =
                (bindAll .leaf (fd.params.map (·.1)) vs).insert base (treeVal P c2 tree) := by
              rw [bindAll_append (by simp [hlen])]; rfl
            rw [hba]
            exact ih.2.2 base base (base + 1)
              (bindAll .leaf (fd.params.map (·.1)) vs)
              ((bindAll .leaf (fd.params.map (·.1)) vs).insert base (treeVal P c2 tree))
              [] [] fd.body (Nat.le_refl _) (by omega) (freshBase_gt_body fd)
              hnull (huf ▸ hCalls)
              (fun x hx => (nm_get?_insert_ne (by omega)).symm)
              (nm_get?_insert_self ..) .nil
          · have hlen2 : ¬(vs.length + 1 = fd.params.length + 1) := by omega
            simp only [hlen, hlen2, ↓reduceIte]; exact MatchRes.stuck
    have hCallUnS : ∀ (f : FunId) (vs : List Val),
        f < P.size → !P.exports.contains f = true → !cafSet.contains f = true →
        !usesCaf.contains f = true →
        MatchRes dir (evalCall P (kP dir (k0 + 1)) f vs)
          (evalCall (applyPlan P plan) (kQ dir (k0 + 1)) f vs) := by
      intro f vs hfl hne hnc hnu
      have huf : usesCaf.contains f = false := by simpa using hnu
      simpa [huf] using hCallS f vs hfl hne hnc
    refine ⟨hCallS, ?_, ?_⟩
    · intro ρ J c hcalls hJ
      exact eval_unchanged_code_step P plan cafSet usesCaf allCafs dir (k0 + 1) hCallUnS
        (fun k' hk => by cases hk; exact ih.2.1)
        (c.size + jweight J) c ρ J (Nat.le_refl _) hcalls hJ
    · intro base bundleVar next ρ₁ ρ₂ J₁ J₂ c hbb hbn hmax hnull hcalls hlt hbun hJ
      exact eval_bundled_code_step P cafSet usesCaf allCafs c2 tree dir (k0 + 1)
        hCafPure hAllCafs hCallS (fun k' hk => by cases hk; exact ih.2.2)
        base bundleVar hbb (c.size + jweight J₁) c next ρ₁ ρ₂ J₁ J₂
        (Nat.le_refl _) hbn hmax hnull hcalls hlt hbun hJ

private theorem export_bundled_match (P : Program) (cafSet usesCaf : Src.NatSet)
    (allCafs : List FunId) (c2 : CtorInfo) (tree : CafTree)
    (hok : planOk P (.bundled cafSet allCafs c2 tree usesCaf) = true)
    (f : FunId) (hf : f ∈ P.exports) (vs : List Val) (dir : Bool) (k : Nat) :
    MatchRes dir (evalCall P (kP dir k) f vs)
      (evalCall (applyPlan P (.bundled cafSet allCafs c2 tree usesCaf)) (kQ dir k) f vs) := by
  have ⟨hexp, hc2, hleaves, hAllCafs, hCafPure, hFunFacts⟩ := bundled_plan_facts hok
  let plan := Plan.bundled cafSet allCafs c2 tree usesCaf
  have hfl : f < P.size := hexp f hf
  have hexpT : P.exports.contains f = true := List.contains_iff_mem.mpr hf
  have hcafF : cafSet.contains f = false := by
    cases h : cafSet.contains f with
    | false => rfl
    | true =>
      have hp := hCafPure f hfl
      simp [h, isPureCaf, hf] at hp
  cases k with
  | zero =>
    simp only [evalCall, applyPlan_fun?]
    cases hfd : P.fun? f with
    | none => exact MatchRes.stuck
    | some fd =>
      simp only [Option.map_some]
      have hplen : (transformFun P plan f fd).params.length = fd.params.length := by
        unfold transformFun
        simp only [plan, hcafF, Bool.false_eq_true, Bool.false_or]
        cases usesCaf.contains f <;> simp [hf]
      rw [hplen]
      by_cases hlen : vs.length = fd.params.length
      · simp only [hlen, ↓reduceIte]
        cases dir with
        | true => exact MatchRes.timeout_left
        | false => exact MatchRes.timeout_right
      · simp only [hlen, ↓reduceIte]; exact MatchRes.stuck
  | succ k0 =>
    have hkP : kP dir (k0 + 1) = kP dir k0 + 1 := by cases dir <;> rfl
    have hkQ : kQ dir (k0 + 1) = kQ dir k0 + 1 := by cases dir <;> rfl
    rw [hkP, hkQ]
    simp only [evalCall, applyPlan_fun?]
    cases hfd : P.fun? f with
    | none => exact MatchRes.stuck
    | some fd =>
      simp only [Option.map_some]
      have ⟨hnull, hnoncaf⟩ := hFunFacts f hfl fd hfd
      have hCalls := hnoncaf hcafF
      cases huf : usesCaf.contains f with
      | false =>
        have htf : transformFun P plan f fd = fd := by
          simp [plan, transformFun, hcafF, huf]
        rw [htf]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          exact (eval_bundled_ind P cafSet usesCaf allCafs c2 tree hok dir k0).2.1
            (bindAll .leaf (fd.params.map (·.1)) vs) [] fd.body
            (huf ▸ hCalls) (fun _ h => nomatch h)
        · simp only [hlen, ↓reduceIte]; exact MatchRes.stuck
      | true =>
        let base := freshBase fd
        let m := allCafs.length
        let varOf (g : FunId) : Nat := base + (indexOf g allCafs).getD 0
        have htf : transformFun P plan f fd =
            { fd with
              body := prependCafCalls base 0 allCafs
                (buildTreeCode c2 varOf tree (base + m) fun rv nt =>
                  (rewriteBundled cafSet usesCaf c2 tree rv fd.body nt).1)
              vars := (rewriteBundled cafSet usesCaf c2 tree
                (if cafTreeNodes tree == 0 then varOf (allCafs.headD 0) else base + m + cafTreeNodes tree - 1)
                fd.body (base + m + cafTreeNodes tree)).2 } := by
          simp [plan, transformFun, hcafF, huf, hf, base, m, varOf]
        rw [htf]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          cases hkq : kQ dir k0 with
          | zero =>
            cases dir with
            | true => simp [kQ] at hkq
            | false =>
              cases hall : allCafs with
              | nil =>
                have hnoEmpty : ∀ t : CafTree, cafTreeLeavesIn [] t = true → False := by
                  intro t; induction t with
                  | leaf _ => intro h; simp [cafTreeLeavesIn] at h
                  | node l _ ihL => intro h; simp only [cafTreeLeavesIn, Bool.and_eq_true] at h; exact ihL h.1
                exact (hnoEmpty tree (hall ▸ hleaves)).elim
              | cons c0 cs =>
                have ⟨hinc0, hlt0, _⟩ := hAllCafs c0 (by rw [hall]; exact List.mem_cons_self ..)
                have hp0 : isPureCaf P c0 = true := by
                  have := hCafPure c0 hlt0; simp [hinc0] at this; exact this
                simp only [prependCafCalls, eval, evalArgs]
                rw [(isPureCaf_evalCall_zero hp0).2 (.bundled cafSet (c0 :: cs) c2 tree usesCaf) hinc0]
                exact MatchRes.timeout_right
          | succ kq0 =>
            let ρ0 := bindAll .leaf (fd.params.map (·.1)) vs
            rw [prependCafCalls_eval P plan base 0 allCafs ρ0 kq0 [] _ (fun c hc => by
              have ⟨hinc, hclt, _⟩ := hAllCafs c hc
              have hp := hCafPure c hclt
              simp [hinc] at hp
              exact ⟨hinc, hp⟩)]
            let ρ1 := bindAll ρ0 ((List.range m).map (fun j => base + 0 + j)) (allCafs.map (cafVal P))
            have hvars : ∀ g ∈ allCafs, base ≤ varOf g ∧ varOf g < base + m ∧
                ρ1.get? (varOf g) = some (cafVal P g) := by
              intro g hg
              obtain ⟨idx, hidx, hget⟩ := indexOf_mem (List.contains_iff_mem.mpr hg)
              have hlt_m : idx < m := indexOf_lt hidx
              have hlen_eq : (allCafs.map (cafVal P)).length = m := List.length_map ..
              have hget' : (allCafs.map (cafVal P))[idx]? = some (cafVal P g) := by
                simp [List.getElem?_map, hget]
              refine ⟨by simp [varOf], by simp [varOf, hidx]; omega, ?_⟩
              simp only [varOf, hidx, Option.getD_some]
              simpa [ρ1, hlen_eq] using
                bindAll_range_get? base 0 ρ0 (allCafs.map (cafVal P)) idx (cafVal P g) hget'
            obtain ⟨ρ2, rv, hrv_ge, hrv_lt, hρ2_ag, hρ2_rv, htree_ev⟩ :=
              buildTreeCode_eval P plan c2 hc2 allCafs varOf base tree (base + m) ρ1
                (kq0 + 1) [] (fun rv nt => (rewriteBundled cafSet usesCaf c2 tree rv fd.body nt).1)
                (by omega) hvars hleaves
            rw [htree_ev, ← hkq]
            have hlt : ∀ x < base, ρ0.get? x = ρ2.get? x := by
              intro x hx
              rw [hρ2_ag x (by omega)]
              symm
              exact bindAll_preserve_lt (fun p hp => by
                simp only [List.mem_map, List.mem_range] at hp
                obtain ⟨i, _, rfl⟩ := hp; omega) x hx
            exact (eval_bundled_ind P cafSet usesCaf allCafs c2 tree hok dir k0).2.2
              base rv (base + m + cafTreeNodes tree) ρ0 ρ2 [] [] fd.body
              hrv_ge hrv_lt (freshBase_gt_body fd) hnull (huf ▸ hCalls) hlt hρ2_rv .nil
        · simp only [hlen, ↓reduceIte]; exact MatchRes.stuck

/-! ## Clocked simulation and language refinement -/

private theorem buildPlan_ok {P : Program} {plan : Plan} (h : buildPlan P = some plan) :
    planOk P plan = true := by
  unfold buildPlan at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · next hok => cases h; exact hok
        · cases h
      · split at h
        · cases h
        · split at h
          · split at h
            · next hok => cases h; exact hok
            · cases h
          · cases h

private theorem transformFun_export_params_length (P : Program) (plan : Plan)
    (f : FunId) (hf : f ∈ P.exports) (fd : Fun) :
    (transformFun P plan f fd).params.length = fd.params.length := by
  have hexp : P.exports.contains f = true := List.contains_iff_mem.mpr hf
  cases plan with
  | direct cafSet need =>
    simp only [transformFun]
    split
    · rfl
    · split
      · rfl
      · simp [hexp]
  | bundled cafSet allCafs c2 tree usesCaf =>
    simp only [transformFun]
    split
    · rfl
    · simp [hexp]

theorem run_export_fun_params (P : Program) {f : FunId} {fd : Fun}
    (hf : f ∈ P.exports) (hfd : P.fun? f = some fd) :
    ∃ fd', (run P).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  unfold run
  cases buildPlan P with
  | none => exact ⟨fd, hfd, rfl⟩
  | some plan =>
    exact ⟨transformFun P plan f fd,
      by rw [applyPlan_fun?, hfd]; rfl,
      transformFun_export_params_length P plan f hf fd⟩

theorem run_export_call_sim (P : Program) (f : FunId) (hf : f ∈ P.exports) (vs : List Val) :
    Sim Eq (fun k => k + 1) (fun k => Fir.run P k f vs) (fun k => Fir.run (run P) k f vs) := by
  unfold run
  cases hbp : buildPlan P with
  | none =>
    exact {
      forward := fun k _ => ⟨k, Result.Refines.refl (fun _ => rfl)⟩
      timeout := fun k ht => by
        left
        by_cases hk : Fir.run P k f vs = .timeout
        · exact hk
        · have heq := Fir.evalCall_mono P f vs (Nat.le_succ k) hk
          exact absurd (heq.symm.trans ht) hk
    }
  | some plan =>
    have hok := buildPlan_ok hbp
    have hMatch : ∀ dir k, MatchRes dir (evalCall P (kP dir k) f vs)
        (evalCall (applyPlan P plan) (kQ dir k) f vs) := by
      intro dir k
      cases plan with
      | direct cafSet need => exact export_direct_match P cafSet need hok f hf vs dir k
      | bundled cafSet allCafs c2 tree usesCaf =>
        exact export_bundled_match P cafSet usesCaf allCafs c2 tree hok f hf vs dir k
    exact {
      forward := fun k hne => ⟨k + 1, hMatch true k hne⟩
      timeout := fun k ht => by
        by_cases hq : evalCall (applyPlan P plan) k f vs = .timeout
        · exact .inl hq
        · have hr := hMatch false k hq
          simp only [kP, kQ, Bool.false_eq_true, ↓reduceIte] at hr
          change evalCall P (k + 1) f vs = .timeout at ht
          rw [ht] at hr
          exact Result.Refines.timeout_iff.mp hr
    }

theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq (fun k => k + 1) (firRun P i) (firRun (run P) i) := by
  obtain ⟨r, ns⟩ := i
  show Sim Eq (fun k => k + 1) (firRun P (r, ns)) (firRun (run P) (r, ns))
  unfold firRun
  rw [run_exports]
  cases hgr : P.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    have hf : f ∈ P.exports := List.mem_of_getElem? hgr
    have hfun : (run P).fun? f = (P.fun? f).map (fun fd =>
        match buildPlan P with | some plan => transformFun P plan f fd | none => fd) := by
      unfold run
      cases buildPlan P with
      | none => simp
      | some plan => exact applyPlan_fun? P plan f
    dsimp only
    rw [hfun]
    cases P.fun? f with
    | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      simp only [Option.map_some]
      have hplen : (match buildPlan P with | some plan => transformFun P plan f fd | none => fd).params.length =
          fd.params.length := by
        cases buildPlan P with
        | none => rfl
        | some plan => exact transformFun_export_params_length P plan f hf fd
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, hplen, he, ↓reduceIte]
        exact run_export_call_sim P f hf (litArgs ns)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, hplen, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]
            exact Sim.okConst rfl
          · simp only [hn, ↓reduceIte]
            exact Sim.laterConst rfl (fun _ h => nomatch h)
        · simp only [Sem.entryRun, hplen, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (run_export_call_sim P f hf (litArgs (ns.take fd.params.length)))
            fun _ _ _ => rfl

theorem run_retained (P : Program) (i : Nat × List Nat) :
    Sem.Behaviour.Refines Eq (Lang.behaviour P i) (Lang.behaviour (run P) i) :=
  (run_sim P i).refines (Lang.mono P i) (Lang.mono (run P) i)

theorem run_refines (P : Program) : Sem.Refines P (run P) :=
  Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i =>
    ⟨fun k => k + 1, (run_sim P i).mono fun _ _ h => by rw [h]; rfl⟩

end IxCC.Own.Plain.CafHoist
