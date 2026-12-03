import IxCC.Own.Plain.UnboxProd
import IxCC.Own.Plain.Proof.Sink
import IxCC.Own.Plain.Proof.CafHoist

/-! # Soundness of Loop-Carried Product Unboxing (`IxCC.Own.Plain.Proof.UnboxProd`)

Proves that `Own.Plain.UnboxProd.run : Fir.Program → Fir.Program` preserves
`exports`, `ctors`, `known`, `P.size ≤ (run P).size`, and exact same-clock `Fir.eval`
semantics (`UnboxProd.run_sim : Sim Eq id (firRun P i) (firRun (run P) i)`), with
zero `sorry` and zero new axioms. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.UnboxProd

open IxCC.Fir
open IxCC.Sem (Result Sim Forall2 Lang)
open IxCC.Own.Plain.Sink (argHas argsHas rhsHas freeInCode freeInAlts freeInOpt)
open IxCC.Own.Plain.CafHoist (freshBase maxArgVar maxArgsVar maxRhsVar maxCodeVar maxAltsVar maxOptVar)

/-! ## Basic `NatMap`, `replaceAt`, and `Result.Refines` helpers -/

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

private theorem natMap_get?_map {α β : Type} (f : α → β) :
    ∀ (m : Src.NatMap α) (k : Nat), (m.map f).get? k = (m.get? k).map f
  | .leaf, _ => rfl
  | .node v z o, k => by
    simp only [Src.NatMap.map, Src.NatMap.get?]
    split
    · rfl
    · split
      · exact natMap_get?_map f z (k / 2)
      · exact natMap_get?_map f o (k / 2)

private theorem refines_match {r₁ r₂ : Result Val} {f₁ f₂ : Val → Result Val}
    (hr : Result.Refines Eq r₁ r₂)
    (hf : ∀ v, r₁ = .ok v → r₂ = .ok v → Result.Refines Eq (f₁ v) (f₂ v)) :
    Result.Refines Eq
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
  cases hr with
  | ok hveq => cases hveq; exact hf _ rfl rfl
  | timeout => exact .timeout
  | trap => exact .trap
  | stuck => exact .stuck
  | resource e => exact .resource e

private theorem replaceAt_length {α : Type} :
    ∀ (idx : Nat) (repl xs : List α), idx < xs.length →
      (replaceAt idx repl xs).length + 1 = xs.length + repl.length
  | _, _, [], h => by simp at h
  | 0, repl, _ :: rest, _ => by simp [replaceAt]; omega
  | n + 1, repl, _ :: rest, h => by
    simp only [replaceAt, List.length_cons] at h ⊢
    have := replaceAt_length n repl rest (by omega)
    omega

private theorem replaceAt_map {α β : Type} (f : α → β) :
    ∀ (idx : Nat) (repl xs : List α),
      (replaceAt idx repl xs).map f = replaceAt idx (repl.map f) (xs.map f)
  | _, _, [] => by simp [replaceAt]
  | 0, repl, _ :: rest => by simp [replaceAt]
  | n + 1, repl, x :: rest => by simp [replaceAt, replaceAt_map f n repl rest]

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

private theorem freshBase_gt_param (fd : Fun) {p : Nat} {r : Rep} (hp : (p, r) ∈ fd.params) :
    p < freshBase fd := by
  unfold freshBase; dsimp only
  have h1 := foldl_max_params_mem (acc := 0) hp
  exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_max_left _ _))
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))

private theorem bindAll_preserve_ge {ρ : Env} {base : Nat} :
    ∀ {ps : List Nat} {vs : List Val},
      (∀ p ∈ ps, p < base) → ∀ x, base ≤ x → (bindAll ρ ps vs).get? x = ρ.get? x
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | p :: ps, v :: vs, hlt, x, hx => by
    have hp : p < base := hlt p (List.mem_cons_self ..)
    rw [bindAll, bindAll_preserve_ge (fun q hq => hlt q (List.mem_cons_of_mem _ hq)) x hx,
      nm_get?_insert_ne (by omega)]

private theorem bindAll_preserve_lt {ρ : Env} {base : Nat} :
    ∀ {ps : List Nat} {vs : List Val},
      (∀ p ∈ ps, base ≤ p) → ∀ x < base, (bindAll ρ ps vs).get? x = ρ.get? x
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | p :: ps, v :: vs, hge, x, hx => by
    have hp : base ≤ p := hge p (List.mem_cons_self ..)
    rw [bindAll, bindAll_preserve_lt (fun q hq => hge q (List.mem_cons_of_mem _ hq)) x hx,
      nm_get?_insert_ne (by omega)]

private theorem bindAll_preserve_neq {ρ : Env} {target : Nat} :
    ∀ (ks : List Nat) (ws : List Val),
      (∀ k ∈ ks, target ≠ k) →
      (bindAll ρ ks ws).get? target = ρ.get? target
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | k :: ks, w :: ws, hne => by
    rw [bindAll, bindAll_preserve_neq ks ws (fun q hq => hne q (List.mem_cons_of_mem _ hq)),
      nm_get?_insert_ne (hne k (List.mem_cons_self ..))]

private theorem bindAll_append {ρ : Env} :
    ∀ {ps₁ ps₂ : List Nat} {vs₁ vs₂ : List Val},
      ps₁.length = vs₁.length →
      bindAll ρ (ps₁ ++ ps₂) (vs₁ ++ vs₂) = bindAll (bindAll ρ ps₁ vs₁) ps₂ vs₂
  | [], _, [], _, _ => rfl
  | _ :: _, _, [], _, h => by simp at h
  | [], _, _ :: _, _, h => by simp at h
  | p :: ps₁, ps₂, v :: vs₁, vs₂, h => by
    simp only [List.cons_append, bindAll]
    exact bindAll_append (by simpa using h)

private theorem bindAll_range_get? (base : Nat) :
    ∀ (off : Nat) (ρ : Env) (vs : List Val) (i : Nat) (v : Val),
      vs[i]? = some v →
      (bindAll ρ ((List.range vs.length).map (fun j => base + off + j)) vs).get? (base + off + i) = some v
  | _, _, [], _, _, hi => by simp at hi
  | off, ρ, u :: us, i, v, hi => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [bindAll, Nat.add_zero]
    have hmap : ((List.range us.length).map ((fun j => base + off + j) ∘ Nat.succ)) =
        (List.range us.length).map (fun j => base + (off + 1) + j) := by
      apply List.map_congr_left
      intro j _; simp only [Function.comp_apply, Nat.succ_eq_add_one]; omega
    rw [hmap]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rw [bindAll_preserve_neq _ us (fun k hk => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hk; omega), Nat.add_zero, nm_get?_insert_self]
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hi
      have hidx : base + off + (i' + 1) = base + (off + 1) + i' := by omega
      rw [hidx]
      exact bindAll_range_get? base (off + 1) (ρ.insert (base + off) u) us i' v hi

/-! ## Metadata preservation -/

theorem addWorkers_size (P : Program) (specs : List Spec) :
    (addWorkers P specs).size = P.size + specs.length := rfl
theorem addWorkers_exports (P : Program) (specs : List Spec) :
    (addWorkers P specs).exports = P.exports := rfl
theorem addWorkers_ctors (P : Program) (specs : List Spec) :
    (addWorkers P specs).ctors = P.ctors := rfl
theorem addWorkers_known (P : Program) (specs : List Spec) :
    (addWorkers P specs).known = P.known := rfl

theorem rewriteProgram_size (Q : Program) (specs : List Spec) :
    (rewriteProgram Q specs).size = Q.size := rfl
theorem rewriteProgram_exports (Q : Program) (specs : List Spec) :
    (rewriteProgram Q specs).exports = Q.exports := rfl
theorem rewriteProgram_ctors (Q : Program) (specs : List Spec) :
    (rewriteProgram Q specs).ctors = Q.ctors := rfl
theorem rewriteProgram_known (Q : Program) (specs : List Spec) :
    (rewriteProgram Q specs).known = Q.known := rfl

theorem rewriteProgram_fun? (Q : Program) (specs : List Spec) (f : FunId) :
    (rewriteProgram Q specs).fun? f =
      (Q.fun? f).map (fun fd => { fd with body := rewriteCalls specs [] fd.body }) :=
  natMap_get?_map _ Q.funs f

theorem step_size_le (P : Program) : P.size ≤ (step P).size := by
  unfold step; dsimp only; split
  · simp [applySpecs, rewriteProgram_size, addWorkers_size]
  · exact Nat.le_refl _

theorem step_exports (P : Program) : (step P).exports = P.exports := by
  unfold step; dsimp only; split <;> rfl

theorem step_ctors (P : Program) : (step P).ctors = P.ctors := by
  unfold step; dsimp only; split <;> rfl

theorem step_known (P : Program) : (step P).known = P.known := by
  unfold step; dsimp only; split <;> rfl

theorem run_size_le (P : Program) : P.size ≤ (run P).size :=
  Nat.le_trans (step_size_le P) (step_size_le (step P))

theorem run_exports (P : Program) : (run P).exports = P.exports := by
  unfold run; rw [step_exports, step_exports]

theorem run_ctors (P : Program) : (run P).ctors = P.ctors := by
  unfold run; rw [step_ctors, step_ctors]

theorem run_known (P : Program) : (run P).known = P.known := by
  unfold run; rw [step_known, step_known]

theorem addWorkers_evalRhs (P : Program) (specs : List Spec) (ρ : Env) (r : Rhs) :
    evalRhs (addWorkers P specs) ρ r = evalRhs P ρ r := by
  cases r <;> rfl

theorem rewriteProgram_evalRhs (Q : Program) (specs : List Spec) (ρ : Env) (r : Rhs) :
    evalRhs (rewriteProgram Q specs) ρ r = evalRhs Q ρ r := by
  cases r <;> rfl

/-! ## `addWorkers` lookup lemmas -/

private theorem allDistinct_cons {x : Nat} {xs : List Nat}
    (h : allDistinct (x :: xs) = true) :
    x ∉ xs ∧ allDistinct xs = true := by
  simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨(fun hm => by rw [List.contains_iff_mem.mpr hm] at h; cases h.1), h.2⟩

private theorem foldl_insert_other (P : Program) :
    ∀ (specs : List Spec) (m : Src.NatMap Fun) (f : FunId),
      (∀ s ∈ specs, s.worker ≠ f) →
      (specs.foldl (fun acc s =>
        match P.fun? s.orig with
        | some fd => acc.insert s.worker (makeWorker s fd)
        | none => acc) m).get? f = m.get? f
  | [], _, _, _ => rfl
  | s :: rest, m, f, hne => by
    simp only [List.foldl_cons]
    rw [foldl_insert_other P rest _ f (fun s' hs' => hne s' (List.mem_cons_of_mem _ hs'))]
    cases P.fun? s.orig with
    | none => rfl
    | some fd => exact nm_get?_insert_ne (hne s (List.mem_cons_self ..)).symm

private theorem foldl_insert_mem (P : Program) :
    ∀ (specs : List Spec) (m : Src.NatMap Fun) (s : Spec) (fd : Fun),
      allDistinct (specs.map (·.worker)) = true →
      s ∈ specs →
      P.fun? s.orig = some fd →
      (specs.foldl (fun acc s' =>
        match P.fun? s'.orig with
        | some fd' => acc.insert s'.worker (makeWorker s' fd')
        | none => acc) m).get? s.worker = some (makeWorker s fd)
  | [], _, _, _, _, hmem, _ => nomatch hmem
  | s0 :: rest, m, s, fd, hnodup, hmem, hfd => by
    have ⟨hnot, hnodup'⟩ := allDistinct_cons hnodup
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [foldl_insert_other P rest _ s.worker (fun s' hs' heq =>
        hnot (List.mem_map.mpr ⟨s', hs', heq⟩))]
      rw [hfd, nm_get?_insert_self]
    · exact foldl_insert_mem P rest _ s fd hnodup' hrest hfd

private theorem addWorkers_fun?_orig {P : Program} {specs : List Spec}
    (hok : specsOk P specs = true) {f : FunId} {fd : Fun} (hfd : P.fun? f = some fd) :
    (addWorkers P specs).fun? f = some fd := by
  simp only [specsOk, Bool.and_eq_true, List.all_eq_true] at hok
  have hnone := hok.1.2
  exact (foldl_insert_other P specs P.funs f (fun s hs heq => by
    have h1 := (hnone s hs).2
    rw [heq, hfd] at h1
    simp at h1)).trans hfd

private theorem addWorkers_fun?_worker {P : Program} {specs : List Spec}
    (hok : specsOk P specs = true) {s : Spec} (hs : s ∈ specs) {fd : Fun}
    (hfd : P.fun? s.orig = some fd) :
    (addWorkers P specs).fun? s.worker = some (makeWorker s fd) := by
  simp only [specsOk, Bool.and_eq_true] at hok
  unfold addWorkers Program.fun?
  exact foldl_insert_mem P specs P.funs s fd hok.1.1.2 hs hfd

/-! ## Part 1: `unpackCode` simulation (`addWorkers`) -/

private structure UnpackEnvRel (p : Nat) (c : CtorInfo) (base : Nat) (ws : List Val)
    (al : Src.NatMap Nat) (pBound : Bool) (ρ₁ ρ₂ : Env) : Prop where
  ws_len : ws.length = c.arity
  p_lt : p < base
  p_val : ρ₁.get? p = some (.ctor c ws)
  p_al : al.get? p = none
  p_bound : pBound = true → ρ₂.get? p = some (.ctor c ws)
  fields : ∀ j < c.arity, ρ₂.get? (base + j) = ws[j]?
  agree_al : ∀ x < base, x ≠ p → ∀ u, al.get? x = some u →
    base ≤ u ∧ u < base + c.arity ∧ ρ₁.get? x = ρ₂.get? u
  agree_id : ∀ x < base, x ≠ p → al.get? x = none → ρ₁.get? x = ρ₂.get? x

private theorem eraseAll_get? {α : Type} :
    ∀ (ps : List Nat) (m : Src.NatMap α) (x : Nat),
      (eraseAll m ps).get? x = if ps.contains x then none else m.get? x
  | [], m, x => by simp [eraseAll]
  | q :: qs, m, x => by
    simp only [eraseAll, List.contains_cons]
    rw [eraseAll_get? qs (m.erase q) x]
    by_cases hq : q = x
    · subst hq
      cases qs.contains q
      · simp [nm_get?_erase_self]
      · simp
    · have hbq : (x == q) = false := beq_false_of_ne (Ne.symm hq)
      simp only [hbq, Bool.false_or]
      cases qs.contains x
      · simp [nm_get?_erase_ne (Ne.symm hq)]
      · rfl

private theorem unpackEnv_arg {p : Nat} {c : CtorInfo} {base : Nat} {ws : List Val}
    {al : Src.NatMap Nat} {pBound : Bool} {ρ₁ ρ₂ : Env}
    (he : UnpackEnvRel p c base ws al pBound ρ₁ ρ₂) {a : Arg}
    (hmax : maxArgVar a < base) (hready : pBound = true ∨ argHas p (substArg al a) = false) :
    (substArg al a).eval ρ₂ = a.eval ρ₁ := by
  cases a with
  | lit _ | erased => rfl
  | var x =>
    simp only [substArg, Arg.eval, Src.NatMap.getD]
    by_cases hxp : x = p
    · subst hxp
      rw [he.p_al]
      simp only [Option.getD_none]
      rcases hready with hpb | hnh
      · rw [he.p_bound hpb, he.p_val]
      · simp [substArg, Src.NatMap.getD, he.p_al, argHas] at hnh
    · cases hal : al.get? x with
      | none => exact (he.agree_id x hmax hxp hal).symm
      | some u => exact (he.agree_al x hmax hxp u hal).2.2.symm

private theorem unpackEnv_args {p : Nat} {c : CtorInfo} {base : Nat} {ws : List Val}
    {al : Src.NatMap Nat} {pBound : Bool} {ρ₁ ρ₂ : Env}
    (he : UnpackEnvRel p c base ws al pBound ρ₁ ρ₂) :
    ∀ {as : List Arg}, maxArgsVar as < base →
      (pBound = true ∨ argsHas p (substArgs al as) = false) →
      evalArgs ρ₂ (substArgs al as) = evalArgs ρ₁ as
  | [], _, _ => rfl
  | a :: rest, hmax, hready => by
    simp only [maxArgsVar] at hmax
    have ha : pBound = true ∨ argHas p (substArg al a) = false := by
      rcases hready with h | h
      · exact .inl h
      · simp only [substArgs, List.map_cons, argsHas, Bool.or_eq_false_iff] at h
        exact .inr h.1
    have hr : pBound = true ∨ argsHas p (substArgs al rest) = false := by
      rcases hready with h | h
      · exact .inl h
      · simp only [substArgs, List.map_cons, argsHas, Bool.or_eq_false_iff] at h
        exact .inr h.2
    have ih := unpackEnv_args he (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmax) hr
    simp only [substArgs] at ih ⊢
    simp only [List.map_cons, evalArgs,
      unpackEnv_arg he (a := a) (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmax) ha, ih]

private theorem unpackEnv_rhs {Q : Program}
    {p : Nat} {c : CtorInfo} {base : Nat} {ws : List Val}
    {al : Src.NatMap Nat} {pBound : Bool} {ρ₁ ρ₂ : Env}
    (he : UnpackEnvRel p c base ws al pBound ρ₁ ρ₂) {r : Rhs}
    (hmax : maxRhsVar r < base) (hready : pBound = true ∨ rhsHas p (substRhs al r) = false) :
    evalRhs Q ρ₂ (substRhs al r) = evalRhs Q ρ₁ r := by
  cases r with
  | arg a =>
    simp only [substRhs, evalRhs]
    rw [unpackEnv_arg he hmax (by simpa [substRhs, rhsHas] using hready)]
  | ctor ci as =>
    simp only [substRhs, evalRhs]
    rw [unpackEnv_args he hmax (by simpa [substRhs, rhsHas] using hready)]
  | proj x ck j =>
    have harg := unpackEnv_arg he (a := .var x) hmax (by
      rcases hready with h | h
      · exact .inl h
      · simp only [substRhs, rhsHas, beq_eq_false_iff_ne] at h
        right; simp [substArg, argHas, h])
    have hxEq : ρ₂.get? (al.getD x x) = ρ₁.get? x := by simpa [substArg, Arg.eval] using harg
    simp only [substRhs, evalRhs, hxEq]
  | prim op as =>
    simp only [substRhs, evalRhs]
    rw [unpackEnv_args he hmax (by simpa [substRhs, rhsHas] using hready)]
  | call _ _ => rfl

private theorem eval_fieldArgs {base : Nat} {ws : List Val} {ρ₂ : Env} :
    ∀ (off : Nat) (n : Nat),
      off + n = ws.length →
      (∀ j < n, ρ₂.get? (base + off + j) = ws[off + j]?) →
      evalArgs ρ₂ ((List.range n).map fun j => Arg.var (base + off + j)) = some (ws.drop off)
  | off, 0, hlen, _ => by
    have hge : ws.length ≤ off := by omega
    simp [evalArgs, List.drop_eq_nil_of_le hge]
  | off, n + 1, hlen, hget => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hmap : ((List.range n).map ((fun j => Arg.var (base + off + j)) ∘ Nat.succ)) =
        (List.range n).map (fun j => Arg.var (base + (off + 1) + j)) := by
      apply List.map_congr_left
      intro j _; simp only [Function.comp_apply, Nat.succ_eq_add_one]
      have hidx : base + off + (j + 1) = base + (off + 1) + j := by omega
      rw [hidx]
    rw [hmap]
    have h0 := hget 0 (Nat.zero_lt_succ n)
    have hlt : off < ws.length := by omega
    have hdrop : ws.drop off = ws[off] :: ws.drop (off + 1) := List.drop_eq_getElem_cons hlt
    have h0' : ρ₂.get? (base + off) = some ws[off] := by
      simpa [Nat.add_zero, List.getElem?_eq_getElem hlt] using h0
    have hrest := eval_fieldArgs (base := base) (ws := ws) (ρ₂ := ρ₂) (off + 1) n (by omega)
      (fun j hj => by
        have := hget (j + 1) (Nat.succ_lt_succ hj)
        have h1 : base + (off + 1) + j = base + off + (j + 1) := by omega
        have h2 : off + 1 + j = off + (j + 1) := by omega
        rw [h1, h2]; exact this)
    simp only [evalArgs, Arg.eval, Nat.add_zero, h0', hrest, hdrop]

private theorem eval_materialize {Q : Program} {p : Nat} {c : CtorInfo} {base : Nat}
    {ws : List Val} {al : Src.NatMap Nat} {pBound : Bool} {ρ₁ ρ₂ : Env}
    (he : UnpackEnvRel p c base ws al pBound ρ₁ ρ₂) (k : Nat) (J : List JEntry) (body : Code) :
    eval Q k ρ₂ J (.bind p (.ctor c (fieldArgs base c.arity)) body) =
      eval Q k (ρ₂.insert p (.ctor c ws)) J body ∧
    UnpackEnvRel p c base ws al true ρ₁ (ρ₂.insert p (.ctor c ws)) := by
  have hfa : evalArgs ρ₂ (fieldArgs base c.arity) = some ws := by
    have hmap : fieldArgs base c.arity = (List.range c.arity).map (fun j => Arg.var (base + 0 + j)) := by
      unfold fieldArgs; apply List.map_congr_left; intro j _; simp
    rw [hmap]
    simpa using eval_fieldArgs (base := base) (ws := ws) (ρ₂ := ρ₂) 0 c.arity
      (by have := he.ws_len; omega)
      (fun j hj => by simpa using he.fields j hj)
  refine ⟨?_, ?_⟩
  · simp only [eval, evalRhs, hfa, he.ws_len, ↓reduceIte]
  · exact {
      ws_len := he.ws_len
      p_lt := he.p_lt
      p_val := he.p_val
      p_al := he.p_al
      p_bound := fun _ => nm_get?_insert_self ..
      fields := fun j hj => by rw [nm_get?_insert_ne (by have := he.p_lt; omega)]; exact he.fields j hj
      agree_al := fun x hxb hxp u hal => by
        have ⟨h1, h2, h3⟩ := he.agree_al x hxb hxp u hal
        exact ⟨h1, h2, by rw [nm_get?_insert_ne (by have := he.p_lt; omega)]; exact h3⟩
      agree_id := fun x hxb hxp hal => by
        rw [nm_get?_insert_ne hxp]; exact he.agree_id x hxb hxp hal
    }

private theorem unpackEnv_insert {p : Nat} {c : CtorInfo} {base : Nat} {ws : List Val}
    {al : Src.NatMap Nat} {pBound : Bool} {ρ₁ ρ₂ : Env}
    (he : UnpackEnvRel p c base ws al pBound ρ₁ ρ₂) {x : Nat} {v : Val}
    (hxb : x < base) (hxp : x ≠ p) :
    UnpackEnvRel p c base ws (al.erase x) pBound (ρ₁.insert x v) (ρ₂.insert x v) :=
  { ws_len := he.ws_len
    p_lt := he.p_lt
    p_val := by rw [nm_get?_insert_ne (Ne.symm hxp)]; exact he.p_val
    p_al := by rw [nm_get?_erase_ne (Ne.symm hxp)]; exact he.p_al
    p_bound := fun hpb => by rw [nm_get?_insert_ne (Ne.symm hxp)]; exact he.p_bound hpb
    fields := fun j hj => by rw [nm_get?_insert_ne (by omega)]; exact he.fields j hj
    agree_al := fun y hyb hyp u hal => by
      by_cases hyx : y = x
      · subst hyx; rw [nm_get?_erase_self] at hal; cases hal
      · rw [nm_get?_erase_ne hyx] at hal
        have ⟨h1, h2, h3⟩ := he.agree_al y hyb hyp u hal
        exact ⟨h1, h2, by rw [nm_get?_insert_ne hyx, nm_get?_insert_ne (by omega)]; exact h3⟩
    agree_id := fun y hyb hyp hal => by
      by_cases hyx : y = x
      · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
      · rw [nm_get?_erase_ne hyx] at hal
        rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
        exact he.agree_id y hyb hyp hal }

private theorem unpackEnv_bindAll {p : Nat} {c : CtorInfo} {base : Nat} {ws : List Val}
    {pBound : Bool} :
    ∀ {ps : List Nat} {vs : List Val} {al : Src.NatMap Nat} {ρ₁ ρ₂ : Env},
      vs.length = ps.length →
      UnpackEnvRel p c base ws al pBound ρ₁ ρ₂ →
      (∀ q ∈ ps, q < base ∧ q ≠ p) →
      UnpackEnvRel p c base ws (eraseAll al ps) pBound (bindAll ρ₁ ps vs) (bindAll ρ₂ ps vs)
  | [], [], _, _, _, _, he, _ => he
  | [], _ :: _, _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _ => by simp at hlen
  | q :: qs, v :: vs, al, _, _, hlen, he, hps => by
    have ⟨hqb, hqp⟩ := hps q (List.mem_cons_self ..)
    exact unpackEnv_bindAll (ps := qs) (al := al.erase q) (by simpa using hlen)
      (unpackEnv_insert he hqb hqp) (fun r hr => hps r (List.mem_cons_of_mem _ hr))

private structure UnpackJRel (p : Nat) (c : CtorInfo) (base : Nat) (ws : List Val)
    (e₁ e₂ : JEntry) : Prop where
  id_eq : e₂.id = e₁.id
  charged_eq : e₂.charged = e₁.charged
  params_eq : e₂.params = e₁.params
  isRec_eq : e₂.isRec = e₁.isRec
  max_body : maxCodeVar e₁.body < base
  max_params : ∀ q ∈ e₁.params, q < base
  not_bound_body : varNotBound p e₁.body = true
  not_bound_params : ∀ q ∈ e₁.params, q ≠ p
  state_eq : ∃ al pBound,
    UnpackEnvRel p c base ws al pBound e₁.env e₂.env ∧
    e₂.body = unpackCode p c base (eraseAll al e₁.params) pBound e₁.body

private theorem unpackJRel_after {p : Nat} {c : CtorInfo} {base : Nat} {ws : List Val}
    {e₁ e₂ : JEntry} {J₁ J₂ : List JEntry}
    (he : UnpackJRel p c base ws e₁ e₂)
    (hJ : Forall2 (UnpackJRel p c base ws) J₁ J₂) :
    Forall2 (UnpackJRel p c base ws) (e₁.after J₁) (e₂.after J₂) := by
  unfold JEntry.after
  cases hrec : e₁.isRec with
  | true =>
    have hrec2 : e₂.isRec = true := he.isRec_eq.trans hrec
    simp only [hrec2, ↓reduceIte]
    exact .cons { he with charged_eq := rfl, isRec_eq := by simp [hrec2] } hJ
  | false =>
    have hrec2 : e₂.isRec = false := he.isRec_eq.trans hrec
    simp only [hrec2, Bool.false_eq_true, ↓reduceIte]
    exact hJ

private theorem unpackJRel_lookup {p : Nat} {c : CtorInfo} {base : Nat} {ws : List Val}
    (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry},
      Forall2 (UnpackJRel p c base ws) J₁ J₂ →
      match lookupJ j J₁, lookupJ j J₂ with
      | none, none => True
      | some (e₁, r₁), some (e₂, r₂) =>
        UnpackJRel p c base ws e₁ e₂ ∧ Forall2 (UnpackJRel p c base ws) r₁ r₂
      | _, _ => False
  | [], [], .nil => trivial
  | e₁ :: J₁, e₂ :: J₂, .cons he hJ => by
    simp only [lookupJ, he.id_eq]
    by_cases hid : e₁.id = j
    · simp only [hid, ↓reduceIte]; exact ⟨he, hJ⟩
    · simp only [hid, ↓reduceIte]; exact unpackJRel_lookup j hJ

private theorem eval_unpackCode_step (Q : Program)
    (p : Nat) (c : CtorInfo) (base : Nat) (ws : List Val) (k : Nat)
    (hSmall : ∀ k0, k = k0 + 1 →
      ∀ (al : Src.NatMap Nat) (pBound : Bool) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry) (code : Code),
      maxCodeVar code < base →
      varNotBound p code = true →
      UnpackEnvRel p c base ws al pBound ρ₁ ρ₂ →
      Forall2 (UnpackJRel p c base ws) J₁ J₂ →
      Result.Refines Eq (eval Q k0 ρ₁ J₁ code)
        (eval Q k0 ρ₂ J₂ (unpackCode p c base al pBound code))) :
    ∀ (m : Nat) (code : Code) (al : Src.NatMap Nat) (pBound : Bool)
      (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
      code.size + jweight J₁ ≤ m →
      maxCodeVar code < base →
      varNotBound p code = true →
      UnpackEnvRel p c base ws al pBound ρ₁ ρ₂ →
      Forall2 (UnpackJRel p c base ws) J₁ J₂ →
      Result.Refines Eq (eval Q k ρ₁ J₁ code)
        (eval Q k ρ₂ J₂ (unpackCode p c base al pBound code)) := by
  intro m
  induction m with
  | zero => intro code _ _ _ _ J₁ _ hm; cases code <;> simp [Code.size] at hm
  | succ m ih =>
    intro code al pBound ρ₁ ρ₂ J₁ J₂ hm hmax hnb he hJ
    cases code with
    | bind x r body =>
      simp only [maxCodeVar] at hmax
      simp only [varNotBound, Bool.and_eq_true, bne_iff_ne] at hnb
      obtain ⟨hxp, hnbBody⟩ := hnb
      have hxb : x < base := (Nat.max_lt.mp (Nat.max_lt.mp hmax).1).1
      have hrmax : maxRhsVar r < base := (Nat.max_lt.mp (Nat.max_lt.mp hmax).1).2
      have hbmax : maxCodeVar body < base := (Nat.max_lt.mp hmax).2
      cases r with
      | proj y ck j =>
        simp only [unpackCode]
        by_cases hdrop : (!pBound && y == p && ck == c.key && j < c.arity) = true
        · simp only [hdrop, ↓reduceIte]
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hdrop
          obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hjlt⟩ := hdrop
          have hjws : j < ws.length := by have := he.ws_len; omega
          have hget : ws[j]? = some (ws[j]'hjws) := List.getElem?_eq_getElem hjws
          have hproj : evalRhs Q ρ₁ (.proj y c.key j) = .ok (ws[j]'hjws) := by
            simp [evalRhs, he.p_val, Val.asCtor, hget, Result.ofOption]
          simp only [eval, hproj]
          have he' : UnpackEnvRel y c base ws (al.insert x (base + j)) false (ρ₁.insert x (ws[j]'hjws)) ρ₂ :=
            { ws_len := he.ws_len, p_lt := he.p_lt
              p_val := by rw [nm_get?_insert_ne (Ne.symm hxp)]; exact he.p_val
              p_al := by rw [nm_get?_insert_ne (Ne.symm hxp)]; exact he.p_al
              p_bound := fun h => by cases h
              fields := he.fields
              agree_al := fun z hzb hzp u hal => by
                by_cases hzx : z = x
                · subst hzx
                  rw [nm_get?_insert_self] at hal; cases hal
                  refine ⟨by omega, by omega, ?_⟩
                  rw [nm_get?_insert_self, he.fields j hjlt, hget]
                · rw [nm_get?_insert_ne hzx] at hal
                  have ⟨h1, h2, h3⟩ := he.agree_al z hzb hzp u hal
                  exact ⟨h1, h2, by rw [nm_get?_insert_ne hzx]; exact h3⟩
              agree_id := fun z hzb hzp hal => by
                by_cases hzx : z = x
                · subst hzx; rw [nm_get?_insert_self] at hal; cases hal
                · rw [nm_get?_insert_ne hzx] at hal
                  rw [nm_get?_insert_ne hzx]; exact he.agree_id z hzb hzp hal }
          exact ih body (al.insert x (base + j)) false (ρ₁.insert x (ws[j]'hjws)) ρ₂ J₁ J₂
            (by simp [Code.size] at hm; omega) hbmax hnbBody he' hJ
        · simp only [hdrop, Bool.false_eq_true, ↓reduceIte]
          by_cases hmat : (!pBound && rhsHas p (substRhs al (.proj y ck j))) = true
          · simp only [hmat, ↓reduceIte]
            have ⟨hstep, heT⟩ := eval_materialize (Q := Q) he k J₂
              (.bind x (substRhs al (.proj y ck j)) (unpackCode p c base (al.erase x) true body))
            rw [hstep]
            have hrEq := unpackEnv_rhs (Q := Q) heT hrmax (.inl rfl)
            simp only [substRhs] at hrEq ⊢
            simp only [eval]
            rw [hrEq]
            apply refines_match (Result.Refines.refl (fun _ => rfl))
            intro v _ _
            exact ih body (al.erase x) true (ρ₁.insert x v) ((ρ₂.insert p (.ctor c ws)).insert x v) J₁ J₂
              (by simp [Code.size] at hm; omega) hbmax hnbBody (unpackEnv_insert heT hxb hxp) hJ
          · simp only [hmat, Bool.false_eq_true, ↓reduceIte]
            have hready : pBound = true ∨ rhsHas p (substRhs al (.proj y ck j)) = false := by
              cases pBound with
              | true => exact .inl rfl
              | false => right; simpa using hmat
            have hrEq := unpackEnv_rhs (Q := Q) he hrmax hready
            simp only [substRhs] at hrEq ⊢
            simp only [eval]
            rw [hrEq]
            apply refines_match (Result.Refines.refl (fun _ => rfl))
            intro v _ _
            exact ih body (al.erase x) pBound (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
              (by simp [Code.size] at hm; omega) hbmax hnbBody (unpackEnv_insert he hxb hxp) hJ
      | call g as =>
        simp only [unpackCode]
        by_cases hmat : (!pBound && rhsHas p (substRhs al (.call g as))) = true
        · simp only [hmat, ↓reduceIte]
          have ⟨hstep, heT⟩ := eval_materialize (Q := Q) he k J₂
            (.bind x (substRhs al (.call g as)) (unpackCode p c base (al.erase x) true body))
          rw [hstep]
          simp only [substRhs, eval]
          rw [unpackEnv_args heT hrmax (.inl rfl)]
          cases evalArgs ρ₁ as with
          | none => exact .stuck
          | some vs =>
            apply refines_match (Result.Refines.refl (fun _ => rfl))
            intro v _ _
            exact ih body (al.erase x) true (ρ₁.insert x v) ((ρ₂.insert p (.ctor c ws)).insert x v) J₁ J₂
              (by simp [Code.size] at hm; omega) hbmax hnbBody (unpackEnv_insert heT hxb hxp) hJ
        · simp only [hmat, Bool.false_eq_true, ↓reduceIte]
          have hready : pBound = true ∨ argsHas p (substArgs al as) = false := by
            cases pBound with
            | true => exact .inl rfl
            | false => right; simpa [substRhs, rhsHas] using hmat
          simp only [substRhs, eval]
          rw [unpackEnv_args he hrmax hready]
          cases evalArgs ρ₁ as with
          | none => exact .stuck
          | some vs =>
            apply refines_match (Result.Refines.refl (fun _ => rfl))
            intro v _ _
            exact ih body (al.erase x) pBound (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
              (by simp [Code.size] at hm; omega) hbmax hnbBody (unpackEnv_insert he hxb hxp) hJ
      | arg a =>
        simp only [unpackCode]
        by_cases hmat : (!pBound && rhsHas p (substRhs al (.arg a))) = true
        · simp only [hmat, ↓reduceIte]
          have ⟨hstep, heT⟩ := eval_materialize (Q := Q) he k J₂
            (.bind x (substRhs al (.arg a)) (unpackCode p c base (al.erase x) true body))
          rw [hstep]
          have hrEq := unpackEnv_rhs (Q := Q) heT hrmax (.inl rfl)
          simp only [substRhs] at hrEq ⊢
          simp only [eval]
          rw [hrEq]
          apply refines_match (Result.Refines.refl (fun _ => rfl))
          intro v _ _
          exact ih body (al.erase x) true (ρ₁.insert x v) ((ρ₂.insert p (.ctor c ws)).insert x v) J₁ J₂
            (by simp [Code.size] at hm; omega) hbmax hnbBody (unpackEnv_insert heT hxb hxp) hJ
        · simp only [hmat, Bool.false_eq_true, ↓reduceIte]
          have hready : pBound = true ∨ rhsHas p (substRhs al (.arg a)) = false := by
            cases pBound with
            | true => exact .inl rfl
            | false => right; simpa using hmat
          have hrEq := unpackEnv_rhs (Q := Q) he hrmax hready
          simp only [substRhs] at hrEq ⊢
          simp only [eval]
          rw [hrEq]
          apply refines_match (Result.Refines.refl (fun _ => rfl))
          intro v _ _
          exact ih body (al.erase x) pBound (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
            (by simp [Code.size] at hm; omega) hbmax hnbBody (unpackEnv_insert he hxb hxp) hJ
      | ctor ci as =>
        simp only [unpackCode]
        by_cases hmat : (!pBound && rhsHas p (substRhs al (.ctor ci as))) = true
        · simp only [hmat, ↓reduceIte]
          have ⟨hstep, heT⟩ := eval_materialize (Q := Q) he k J₂
            (.bind x (substRhs al (.ctor ci as)) (unpackCode p c base (al.erase x) true body))
          rw [hstep]
          have hrEq := unpackEnv_rhs (Q := Q) heT hrmax (.inl rfl)
          simp only [substRhs] at hrEq ⊢
          simp only [eval]
          rw [hrEq]
          apply refines_match (Result.Refines.refl (fun _ => rfl))
          intro v _ _
          exact ih body (al.erase x) true (ρ₁.insert x v) ((ρ₂.insert p (.ctor c ws)).insert x v) J₁ J₂
            (by simp [Code.size] at hm; omega) hbmax hnbBody (unpackEnv_insert heT hxb hxp) hJ
        · simp only [hmat, Bool.false_eq_true, ↓reduceIte]
          have hready : pBound = true ∨ rhsHas p (substRhs al (.ctor ci as)) = false := by
            cases pBound with
            | true => exact .inl rfl
            | false => right; simpa using hmat
          have hrEq := unpackEnv_rhs (Q := Q) he hrmax hready
          simp only [substRhs] at hrEq ⊢
          simp only [eval]
          rw [hrEq]
          apply refines_match (Result.Refines.refl (fun _ => rfl))
          intro v _ _
          exact ih body (al.erase x) pBound (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
            (by simp [Code.size] at hm; omega) hbmax hnbBody (unpackEnv_insert he hxb hxp) hJ
      | prim op as =>
        simp only [unpackCode]
        by_cases hmat : (!pBound && rhsHas p (substRhs al (.prim op as))) = true
        · simp only [hmat, ↓reduceIte]
          have ⟨hstep, heT⟩ := eval_materialize (Q := Q) he k J₂
            (.bind x (substRhs al (.prim op as)) (unpackCode p c base (al.erase x) true body))
          rw [hstep]
          have hrEq := unpackEnv_rhs (Q := Q) heT hrmax (.inl rfl)
          simp only [substRhs] at hrEq ⊢
          simp only [eval]
          rw [hrEq]
          apply refines_match (Result.Refines.refl (fun _ => rfl))
          intro v _ _
          exact ih body (al.erase x) true (ρ₁.insert x v) ((ρ₂.insert p (.ctor c ws)).insert x v) J₁ J₂
            (by simp [Code.size] at hm; omega) hbmax hnbBody (unpackEnv_insert heT hxb hxp) hJ
        · simp only [hmat, Bool.false_eq_true, ↓reduceIte]
          have hready : pBound = true ∨ rhsHas p (substRhs al (.prim op as)) = false := by
            cases pBound with
            | true => exact .inl rfl
            | false => right; simpa using hmat
          have hrEq := unpackEnv_rhs (Q := Q) he hrmax hready
          simp only [substRhs] at hrEq ⊢
          simp only [eval]
          rw [hrEq]
          apply refines_match (Result.Refines.refl (fun _ => rfl))
          intro v _ _
          exact ih body (al.erase x) pBound (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
            (by simp [Code.size] at hm; omega) hbmax hnbBody (unpackEnv_insert he hxb hxp) hJ
    | jp j ps rec b body =>
      simp only [maxCodeVar] at hmax
      simp only [varNotBound, Bool.and_eq_true, Bool.not_eq_true'] at hnb
      obtain ⟨⟨hpNotIn, hnbB⟩, hnbK⟩ := hnb
      have hps : ∀ q ∈ ps, q < base := fun q hq =>
        Nat.lt_of_le_of_lt (foldl_max_mem (xs := ps) (acc := 0) hq) (Nat.max_lt.mp hmax).1
      have hpsNe : ∀ q ∈ ps, q ≠ p := fun q hq heq => by
        subst heq; rw [List.contains_iff_mem.mpr hq] at hpNotIn; cases hpNotIn
      have hb_lt : maxCodeVar b < base := (Nat.max_lt.mp (Nat.max_lt.mp hmax).2).1
      have hk_lt : maxCodeVar body < base := (Nat.max_lt.mp (Nat.max_lt.mp hmax).2).2
      simp only [unpackCode]
      by_cases hmat : (!pBound && freeInCode p b) = true
      · simp only [hmat, ↓reduceIte]
        have ⟨hstep, heT⟩ := eval_materialize (Q := Q) he k J₂
          (.jp j ps rec (unpackCode p c base (eraseAll al ps) true b) (unpackCode p c base al true body))
        rw [hstep]
        simp only [eval]
        have hje : UnpackJRel p c base ws
            { id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec }
            { id := j, charged := false, env := ρ₂.insert p (.ctor c ws), params := ps,
              body := unpackCode p c base (eraseAll al ps) true b, isRec := rec } :=
          ⟨rfl, rfl, rfl, rfl, hb_lt, hps, hnbB, hpsNe, ⟨al, true, heT, rfl⟩⟩
        exact ih body al true ρ₁ (ρ₂.insert p (.ctor c ws)) _ _
          (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega) hk_lt hnbK heT (.cons hje hJ)
      · simp only [hmat, Bool.false_eq_true, ↓reduceIte]
        simp only [eval]
        have hje : UnpackJRel p c base ws
            { id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec }
            { id := j, charged := false, env := ρ₂, params := ps,
              body := unpackCode p c base (eraseAll al ps) pBound b, isRec := rec } :=
          ⟨rfl, rfl, rfl, rfl, hb_lt, hps, hnbB, hpsNe, ⟨al, pBound, he, rfl⟩⟩
        exact ih body al pBound ρ₁ ρ₂ _ _
          (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega) hk_lt hnbK he (.cons hje hJ)
    | jmp j as =>
      simp only [maxCodeVar] at hmax
      simp only [unpackCode]
      have hdo : ∀ (ρ₂' : Env) (pb' : Bool),
          UnpackEnvRel p c base ws al pb' ρ₁ ρ₂' →
          (pb' = true ∨ argsHas p (substArgs al as) = false) →
          Result.Refines Eq (eval Q k ρ₁ J₁ (.jmp j as))
            (eval Q k ρ₂' J₂ (.jmp j (substArgs al as))) := by
        intro ρ₂' pb' he' hready
        simp only [eval]
        rw [unpackEnv_args he' hmax hready]
        have hlu := unpackJRel_lookup j hJ
        cases hl1 : lookupJ j J₁ with
        | none =>
          rw [hl1] at hlu
          cases hl2 : lookupJ j J₂ with
          | none => exact .stuck
          | some _ => rw [hl2] at hlu; exact False.elim hlu
        | some p1 =>
          obtain ⟨e₁, r₁⟩ := p1
          rw [hl1] at hlu
          cases hl2 : lookupJ j J₂ with
          | none => rw [hl2] at hlu; exact False.elim hlu
          | some p2 =>
            obtain ⟨e₂, r₂⟩ := p2
            rw [hl2] at hlu
            obtain ⟨hje, hr⟩ := hlu
            cases evalArgs ρ₁ as with
            | none => exact .stuck
            | some vs =>
              simp only [hje.params_eq, hje.charged_eq]
              by_cases hlen : vs.length = e₁.params.length
              · simp only [hlen, ↓reduceIte]
                obtain ⟨alJ, pbJ, heJ, hbodyEq⟩ := hje.state_eq
                have heBind := unpackEnv_bindAll hlen heJ
                  (fun q hq => ⟨hje.max_params q hq, hje.not_bound_params q hq⟩)
                rw [hbodyEq]
                cases hch : e₁.charged with
                | true =>
                  cases k with
                  | zero => exact .timeout
                  | succ k0 =>
                    exact hSmall k0 rfl (eraseAll alJ e₁.params) pbJ
                      (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                      (e₁.after r₁) (e₂.after r₂) e₁.body hje.max_body hje.not_bound_body
                      heBind (unpackJRel_after hje hr)
                | false =>
                  have hw := lookupJ_weight j hl1
                  have hwa : jweight (e₁.after r₁) = jweight r₁ := e₁.jweight_after r₁
                  exact ih e₁.body (eraseAll alJ e₁.params) pbJ
                    (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                    (e₁.after r₁) (e₂.after r₂)
                    (by simp [Code.size, JEntry.weight, hch] at hm hw ⊢; omega)
                    hje.max_body hje.not_bound_body heBind (unpackJRel_after hje hr)
              · simp only [hlen, ↓reduceIte]; exact .stuck
      by_cases hmat : (!pBound && argsHas p (substArgs al as)) = true
      · simp only [hmat, ↓reduceIte]
        have ⟨hstep, heT⟩ := eval_materialize (Q := Q) he k J₂ (.jmp j (substArgs al as))
        rw [hstep]; exact hdo _ true heT (.inl rfl)
      · simp only [hmat, Bool.false_eq_true, ↓reduceIte]
        have hready : pBound = true ∨ argsHas p (substArgs al as) = false := by
          cases pBound with
          | true => exact .inl rfl
          | false => right; simpa using hmat
        exact hdo ρ₂ pBound he hready
    | case x alts d =>
      simp only [maxCodeVar] at hmax
      simp only [varNotBound, Bool.and_eq_true] at hnb
      simp only [unpackCode]
      have hx_lt : x < base := (Nat.max_lt.mp hmax).1
      have ha_lt : maxAltsVar alts < base := (Nat.max_lt.mp (Nat.max_lt.mp hmax).2).1
      have hd_lt : maxOptVar d < base := (Nat.max_lt.mp (Nat.max_lt.mp hmax).2).2
      have hdo : ∀ (ρ₂' : Env) (pb' : Bool),
          UnpackEnvRel p c base ws al pb' ρ₁ ρ₂' →
          (pb' = true ∨ (al.getD x x == p) = false) →
          Result.Refines Eq (eval Q k ρ₁ J₁ (.case x alts d))
            (eval Q k ρ₂' J₂ (.case (al.getD x x) (unpackAlts p c base al pb' alts)
              (unpackOpt p c base al pb' d))) := by
        intro ρ₂' pb' he' hready
        have hxEq : ρ₂'.get? (al.getD x x) = ρ₁.get? x := by
          have := unpackEnv_arg he' (a := .var x) hx_lt (by
            rcases hready with h | h
            · exact .inl h
            · right; simpa [substArg, argHas] using h)
          simpa [substArg, Arg.eval] using this
        simp only [eval, hxEq]
        cases ρ₁.get? x with
        | none => exact .stuck
        | some v =>
          dsimp only
          cases v.asCtor Q.known with
          | none => exact .stuck
          | some kv =>
            obtain ⟨key, _⟩ := kv
            dsimp only
            have hAlts : ∀ (as' : List Alt),
                maxAltsVar as' < base →
                varNotBoundAlts p as' = true →
                Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
                Result.Refines Eq (evalAlts Q k ρ₁ J₁ key as' d)
                  (evalAlts Q k ρ₂' J₂ key (unpackAlts p c base al pb' as')
                    (unpackOpt p c base al pb' d)) := by
              intro as'; induction as' with
              | nil =>
                intro _ _ hsz
                cases d with
                | none => simp only [evalAlts, unpackAlts, unpackOpt]; exact .stuck
                | some dc =>
                  simp only [evalAlts, unpackAlts, unpackOpt]
                  exact ih dc al pb' ρ₁ ρ₂' J₁ J₂
                    (by simp [Code.optSize] at hsz; omega) hd_lt hnb.2 he' hJ
              | cons alt rest ihA =>
                cases alt with
                | mk ak ab =>
                  intro hma hna hsz
                  simp only [unpackAlts, evalAlts]
                  by_cases hkeq : ak = key
                  · simp only [hkeq, ↓reduceIte]
                    exact ih ab al pb' ρ₁ ρ₂' J₁ J₂
                      (by simp [Code.altsSize] at hsz; omega)
                      (by simp [maxAltsVar] at hma; omega)
                      (by simp [varNotBoundAlts] at hna; exact hna.1) he' hJ
                  · simp only [hkeq, ↓reduceIte]
                    exact ihA (by simp [maxAltsVar] at hma; omega)
                      (by simp [varNotBoundAlts] at hna; exact hna.2)
                      (by simp [Code.altsSize] at hsz; omega)
            exact hAlts alts ha_lt hnb.1 (by simp [Code.size] at hm; omega)
      by_cases hmat : (!pBound && (al.getD x x == p)) = true
      · simp only [hmat, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hmat
        obtain ⟨hpbF, hx'p⟩ := hmat
        have hxp : x = p := by
          by_cases hne : x = p
          · exact hne
          · cases hal : al.get? x with
            | none =>
              have : al.getD x x = x := by simp [Src.NatMap.getD, hal]
              rw [this] at hx'p; exact False.elim (hne hx'p)
            | some u =>
              have : al.getD x x = u := by simp [Src.NatMap.getD, hal]
              rw [this] at hx'p
              have hge := (he.agree_al x hx_lt hne u hal).1
              rw [hx'p] at hge
              exact False.elim (Nat.not_lt_of_ge hge he.p_lt)
        rw [hxp]
        simp only [eval, he.p_val, Val.asCtor]
        have hCaseP : ∀ (as' : List Alt),
            maxAltsVar as' < base →
            varNotBoundAlts p as' = true →
            Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
            Result.Refines Eq (evalAlts Q k ρ₁ J₁ c.key as' d)
              (eval Q k ρ₂ J₂ (unpackCaseP p c base al as' d)) := by
          intro as'; induction as' with
          | nil =>
            intro _ _ hsz
            cases d with
            | none => simp only [evalAlts, unpackCaseP]; exact .stuck
            | some dc =>
              simp only [evalAlts, unpackCaseP]
              exact ih dc al false ρ₁ ρ₂ J₁ J₂
                (by simp [Code.optSize] at hsz; omega) hd_lt hnb.2 (hpbF ▸ he) hJ
          | cons alt rest ihA =>
            cases alt with
            | mk ak ab =>
              intro hma hna hsz
              simp only [evalAlts, unpackCaseP]
              by_cases hkeq : ak = c.key
              · simp only [hkeq, ↓reduceIte]
                exact ih ab al false ρ₁ ρ₂ J₁ J₂
                  (by simp [Code.altsSize] at hsz; omega)
                  (by simp [maxAltsVar] at hma; omega)
                  (by simp [varNotBoundAlts] at hna; exact hna.1) (hpbF ▸ he) hJ
              · simp only [hkeq, ↓reduceIte]
                exact ihA (by simp [maxAltsVar] at hma; omega)
                  (by simp [varNotBoundAlts] at hna; exact hna.2)
                  (by simp [Code.altsSize] at hsz; omega)
        exact hCaseP alts ha_lt hnb.1 (by simp [Code.size] at hm; omega)
      · simp only [hmat, Bool.false_eq_true, ↓reduceIte]
        have hready : pBound = true ∨ (al.getD x x == p) = false := by
          cases pBound with
          | true => exact .inl rfl
          | false => right; simpa using hmat
        exact hdo ρ₂ pBound he hready
    | ret a =>
      simp only [maxCodeVar] at hmax
      simp only [unpackCode]
      by_cases hmat : (!pBound && argHas p (substArg al a)) = true
      · simp only [hmat, ↓reduceIte]
        have ⟨hstep, heT⟩ := eval_materialize (Q := Q) he k J₂ (.ret (substArg al a))
        rw [hstep]
        have haEq := unpackEnv_arg heT hmax (.inl rfl)
        simp only [eval]; rw [haEq]
        exact Result.Refines.refl (fun _ => rfl)
      · simp only [hmat, Bool.false_eq_true, ↓reduceIte]
        have hready : pBound = true ∨ argHas p (substArg al a) = false := by
          cases pBound with
          | true => exact .inl rfl
          | false => right; simpa using hmat
        have haEq := unpackEnv_arg he hmax hready
        simp only [eval]; rw [haEq]
        exact Result.Refines.refl (fun _ => rfl)
    | tcall g as =>
      simp only [maxCodeVar] at hmax
      simp only [unpackCode]
      by_cases hmat : (!pBound && argsHas p (substArgs al as)) = true
      · simp only [hmat, ↓reduceIte]
        have ⟨hstep, heT⟩ := eval_materialize (Q := Q) he k J₂ (.tcall g (substArgs al as))
        rw [hstep]
        have haEq := unpackEnv_args heT hmax (.inl rfl)
        simp only [eval]; rw [haEq]
        cases evalArgs ρ₁ as with
        | none => exact .stuck
        | some vs => exact Result.Refines.refl (fun _ => rfl)
      · simp only [hmat, Bool.false_eq_true, ↓reduceIte]
        have hready : pBound = true ∨ argsHas p (substArgs al as) = false := by
          cases pBound with
          | true => exact .inl rfl
          | false => right; simpa using hmat
        have haEq := unpackEnv_args he hmax hready
        simp only [eval]; rw [haEq]
        cases evalArgs ρ₁ as with
        | none => exact .stuck
        | some vs => exact Result.Refines.refl (fun _ => rfl)
    | trap => simp only [unpackCode, eval]; exact .trap

private theorem bindAll_replaceAt_unpackEnv (base : Nat) (c : CtorInfo) (ws : List Val)
    (hwlen : ws.length = c.arity) :
    ∀ (idx : Nat) (ps : List Nat) (vs : List Val) (p : Nat) (ρ₁ ρ₂ : Env),
      ps.length = vs.length →
      ps[idx]? = some p →
      vs[idx]? = some (.ctor c ws) →
      ps.count p = 1 →
      (∀ q ∈ ps, q < base) →
      (∀ x < base, x ≠ p → ρ₁.get? x = ρ₂.get? x) →
      (∀ j < c.arity, ρ₂.get? (base + j) = none) →
      UnpackEnvRel p c base ws .leaf false
        (bindAll ρ₁ ps vs)
        (bindAll ρ₂ (replaceAt idx ((List.range c.arity).map (base + ·)) ps) (replaceAt idx ws vs))
  | _, [], _, _, _, _, _, hpi, _, _, _, _, _ => by simp at hpi
  | _, _ :: _, [], _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | 0, q :: qs, v :: vs, p, ρ₁, ρ₂, hlen, hpi, hvi, hcnt, hlt, hag, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hpi hvi
    subst hpi; subst hvi
    have hqNotIn : q ∉ qs := by
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hcnt
      exact List.count_eq_zero.mp (by omega)
    have hlt_qs : ∀ r ∈ qs, r < base := fun r hr => hlt r (List.mem_cons_of_mem _ hr)
    have hlen_qs : qs.length = vs.length := by simpa using hlen
    have hp_lt : q < base := hlt q (List.mem_cons_self ..)
    simp only [replaceAt, bindAll]
    have hba : bindAll ρ₂ ((List.range c.arity).map (base + ·) ++ qs) (ws ++ vs) =
        bindAll (bindAll ρ₂ ((List.range c.arity).map (base + ·)) ws) qs vs :=
      bindAll_append (by simp [hwlen])
    rw [hba]
    refine {
      ws_len := hwlen
      p_lt := hp_lt
      p_val := by
        rw [bindAll_preserve_neq qs vs (fun r hr heq => hqNotIn (by subst heq; exact hr)), nm_get?_insert_self]
      p_al := rfl
      p_bound := fun h => by cases h
      fields := fun j hj => by
        rw [bindAll_preserve_ge hlt_qs (base + j) (by omega)]
        have hjws : j < ws.length := by omega
        have hget : ws[j]? = some (ws[j]'hjws) := List.getElem?_eq_getElem hjws
        have hmap : ((List.range c.arity).map (base + ·)) =
            (List.range ws.length).map (fun i => base + 0 + i) := by
          rw [hwlen]; apply List.map_congr_left; intro i _; simp
        rw [hmap, hget]
        simpa [Nat.add_zero] using bindAll_range_get? base 0 ρ₂ ws j (ws[j]'hjws) hget
      agree_al := fun _ _ _ _ hal => by simp [Src.NatMap.get?] at hal
      agree_id := fun x hxb hxp _ => by
        have hpre : ∀ y < base, y ≠ q →
            (ρ₁.insert q (.ctor c ws)).get? y =
            (bindAll ρ₂ ((List.range c.arity).map (base + ·)) ws).get? y := by
          intro y hyb hyp
          rw [nm_get?_insert_ne hyp, bindAll_preserve_lt (fun r hr => by
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr; omega) y hyb]
          exact hag y hyb hyp
        have hstep : ∀ (ks : List Nat) (us : List Val) (e₁ e₂ : Env),
            (∀ r ∈ ks, r < base) →
            (∀ y < base, y ≠ q → e₁.get? y = e₂.get? y) →
            ∀ y < base, y ≠ q → (bindAll e₁ ks us).get? y = (bindAll e₂ ks us).get? y := by
          intro ks; induction ks with
          | nil => intro _ _ _ _ h y hyb hyp; exact h y hyb hyp
          | cons k ks ihK =>
            intro us e₁ e₂ hks h y hyb hyp
            cases us with
            | nil => exact h y hyb hyp
            | cons u us =>
              apply ihK us (e₁.insert k u) (e₂.insert k u)
                (fun r hr => hks r (List.mem_cons_of_mem _ hr))
              · intro z hzb hzp
                by_cases hzk : z = k
                · subst hzk; rw [nm_get?_insert_self, nm_get?_insert_self]
                · rw [nm_get?_insert_ne hzk, nm_get?_insert_ne hzk]; exact h z hzb hzp
              · exact hyb
              · exact hyp
        exact hstep qs vs _ _ hlt_qs hpre x hxb hxp
    }
  | n + 1, q :: qs, v :: vs, p, ρ₁, ρ₂, hlen, hpi, hvi, hcnt, hlt, hag, hnone => by
    simp only [List.getElem?_cons_succ] at hpi hvi
    have hq_lt : q < base := hlt q (List.mem_cons_self ..)
    have hqp : q ≠ p := by
      intro heq; subst heq
      have hmem : q ∈ qs := List.mem_of_getElem? hpi
      have hpos : 0 < qs.count q := List.count_pos_iff.mpr hmem
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hcnt
      omega
    have hcnt' : qs.count p = 1 := by
      simp only [List.count_cons, beq_false_of_ne hqp, Bool.false_eq_true, ↓reduceIte] at hcnt
      omega
    simp only [replaceAt, bindAll]
    exact bindAll_replaceAt_unpackEnv base c ws hwlen n qs vs p (ρ₁.insert q v) (ρ₂.insert q v)
      (by simpa using hlen) hpi hvi hcnt'
      (fun r hr => hlt r (List.mem_cons_of_mem _ hr))
      (fun x hxb hxp => by
        by_cases hxq : x = q
        · subst hxq; rw [nm_get?_insert_self, nm_get?_insert_self]
        · rw [nm_get?_insert_ne hxq, nm_get?_insert_ne hxq]; exact hag x hxb hxp)
      (fun j hj => by rw [nm_get?_insert_ne (by omega)]; exact hnone j hj)

private theorem eval_addWorkers_id (P : Program) (specs : List Spec) (k : Nat)
    (hCall : ∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (addWorkers P specs) k g vs))
    (hSmall : ∀ k0, k = k0 + 1 → ∀ ρ J c,
      Result.Refines Eq (eval P k0 ρ J c) (eval (addWorkers P specs) k0 ρ J c)) :
    ∀ (m : Nat) (c : Code) (ρ : Env) (J : List JEntry),
      c.size + jweight J ≤ m →
      Result.Refines Eq (eval P k ρ J c) (eval (addWorkers P specs) k ρ J c) := by
  intro m; induction m with
  | zero => intro c _ J hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c ρ J hm
    cases c with
    | bind x r body =>
      cases r with
      | call g as =>
        simp only [eval]
        cases evalArgs ρ as with
        | none => exact .stuck
        | some vs =>
          apply refines_match (hCall g vs)
          intro v _ _
          exact ih body (ρ.insert x v) J (by simp [Code.size] at hm; omega)
      | arg a =>
        simp only [eval, addWorkers_evalRhs]
        apply refines_match (Result.Refines.refl (fun _ => rfl))
        intro v _ _; exact ih body (ρ.insert x v) J (by simp [Code.size] at hm; omega)
      | ctor ci as =>
        simp only [eval, addWorkers_evalRhs]
        apply refines_match (Result.Refines.refl (fun _ => rfl))
        intro v _ _; exact ih body (ρ.insert x v) J (by simp [Code.size] at hm; omega)
      | proj y ck i =>
        simp only [eval, addWorkers_evalRhs]
        apply refines_match (Result.Refines.refl (fun _ => rfl))
        intro v _ _; exact ih body (ρ.insert x v) J (by simp [Code.size] at hm; omega)
      | prim op as =>
        simp only [eval, addWorkers_evalRhs]
        apply refines_match (Result.Refines.refl (fun _ => rfl))
        intro v _ _; exact ih body (ρ.insert x v) J (by simp [Code.size] at hm; omega)
    | jp j ps rec b body =>
      simp only [eval]
      exact ih body ρ ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: J)
        (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega)
    | jmp j as =>
      simp only [eval]
      cases hl : lookupJ j J with
      | none => exact .stuck
      | some pair =>
        obtain ⟨e, r⟩ := pair
        cases evalArgs ρ as with
        | none => exact .stuck
        | some vs =>
          by_cases hlen : vs.length = e.params.length
          · simp only [hlen, ↓reduceIte]
            cases hch : e.charged with
            | true =>
              cases k with
              | zero => exact .timeout
              | succ k0 => exact hSmall k0 rfl (bindAll e.env e.params vs) (e.after r) e.body
            | false =>
              have hw := lookupJ_weight j hl
              have hwa : jweight (e.after r) = jweight r := e.jweight_after r
              exact ih e.body (bindAll e.env e.params vs) (e.after r)
                (by simp [Code.size, JEntry.weight, hch] at hm hw ⊢; omega)
          · simp only [hlen, ↓reduceIte]; exact .stuck
    | case x alts d =>
      simp only [eval, addWorkers_known]
      cases ρ.get? x with
      | none => exact .stuck
      | some v =>
        dsimp only
        cases v.asCtor P.known with
        | none => exact .stuck
        | some kv =>
          obtain ⟨key, _⟩ := kv
          dsimp only
          have hAlts : ∀ (as' : List Alt), Code.altsSize as' + Code.optSize d + jweight J ≤ m →
              Result.Refines Eq (evalAlts P k ρ J key as' d)
                (evalAlts (addWorkers P specs) k ρ J key as' d) := by
            intro as'; induction as' with
            | nil =>
              intro hsz; cases d with
              | none => simp only [evalAlts]; exact .stuck
              | some dc => simp only [evalAlts]; exact ih dc ρ J (by simp [Code.optSize] at hsz; omega)
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro hsz; simp only [evalAlts]
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte]; exact ih ab ρ J (by simp [Code.altsSize] at hsz; omega)
                · simp only [hkeq, ↓reduceIte]; exact ihA (by simp [Code.altsSize] at hsz; omega)
          exact hAlts alts (by simp [Code.size] at hm; omega)
    | ret a => simp only [eval]; exact Result.Refines.refl (fun _ => rfl)
    | tcall g as =>
      simp only [eval]
      cases evalArgs ρ as with
      | none => exact .stuck
      | some vs => exact hCall g vs
    | trap => simp only [eval]; exact .trap

private theorem addWorkers_ind (P : Program) (specs : List Spec)
    (hok : specsOk P specs = true) :
    ∀ k : Nat,
      (∀ f vs, Result.Refines Eq (evalCall P k f vs) (evalCall (addWorkers P specs) k f vs)) ∧
      (∀ ρ J c, Result.Refines Eq (eval P k ρ J c) (eval (addWorkers P specs) k ρ J c)) := by
  intro k; induction k with
  | zero =>
    have hCall0 : ∀ f vs, Result.Refines Eq (evalCall P 0 f vs) (evalCall (addWorkers P specs) 0 f vs) := by
      intro f vs
      simp only [evalCall]
      cases hfd : P.fun? f with
      | none => exact .stuck
      | some fd =>
        rw [addWorkers_fun?_orig hok hfd]
        by_cases hlen : vs.length = fd.params.length <;> simp [hlen]
        · exact .timeout
        · exact .stuck
    exact ⟨hCall0, fun ρ J c => eval_addWorkers_id P specs 0 hCall0 (fun _ h => nomatch h)
      (c.size + jweight J) c ρ J (Nat.le_refl _)⟩
  | succ k0 ih =>
    have hCallS : ∀ f vs, Result.Refines Eq (evalCall P (k0 + 1) f vs)
        (evalCall (addWorkers P specs) (k0 + 1) f vs) := by
      intro f vs
      simp only [evalCall]
      cases hfd : P.fun? f with
      | none => exact .stuck
      | some fd =>
        rw [addWorkers_fun?_orig hok hfd]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]; exact ih.2 _ [] fd.body
        · simp only [hlen, ↓reduceIte]; exact .stuck
    exact ⟨hCallS, fun ρ J c => eval_addWorkers_id P specs (k0 + 1) hCallS
      (fun k' hk => by cases hk; exact ih.2) (c.size + jweight J) c ρ J (Nat.le_refl _)⟩

private theorem addWorkers_worker_self_refines (P : Program) (specs : List Spec)
    (hok : specsOk P specs = true) {s : Spec} (hs : s ∈ specs) :
    ∀ (k : Nat) (vs ws : List Val),
      vs[s.idx]? = some (.ctor s.ctor ws) →
      ws.length = s.ctor.arity →
      Result.Refines Eq (evalCall (addWorkers P specs) k s.orig vs)
        (evalCall (addWorkers P specs) k s.worker (replaceAt s.idx ws vs)) := by
  have hokSpec := by
    have h1 := hok
    simp only [specsOk, Bool.and_eq_true, List.all_eq_true] at h1
    exact h1.1.1.1.2 s hs
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hfdOk⟩ := hokSpec
  cases hfd : P.fun? s.orig with
  | none => rw [hfd] at hfdOk; simp at hfdOk
  | some fd =>
    rw [hfd] at hfdOk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfdOk
    obtain ⟨hidxLt, hparamOk⟩ := hfdOk
    cases hpi : fd.params[s.idx]? with
    | none => rw [hpi] at hparamOk; simp at hparamOk
    | some pr =>
      obtain ⟨p, rp⟩ := pr
      rw [hpi] at hparamOk
      simp only [Bool.and_eq_true, beq_iff_eq] at hparamOk
      obtain ⟨hnb, hcnt⟩ := hparamOk
      have hof := addWorkers_fun?_orig hok hfd
      have hwf := addWorkers_fun?_worker hok hs hfd
      have hpEq : ((fd.params[s.idx]?).map (·.1)).getD 0 = p := by simp [hpi]
      intro k vs ws hvi hwlen
      simp only [evalCall, hof, hwf]
      have hrepl_p : (makeWorker s fd).params.length + 1 = fd.params.length + s.ctor.arity := by
        simp only [makeWorker]
        have := replaceAt_length s.idx ((List.range s.ctor.arity).map fun j => (freshBase fd + j, Rep.tobj)) fd.params hidxLt
        simpa using this
      by_cases hlen : vs.length = fd.params.length
      · have hrepl_v : (replaceAt s.idx ws vs).length + 1 = vs.length + ws.length :=
          replaceAt_length s.idx ws vs (by omega)
        have hlen2 : (replaceAt s.idx ws vs).length = (makeWorker s fd).params.length := by omega
        simp only [hlen, hlen2, ↓reduceIte]
        cases k with
        | zero => exact .timeout
        | succ k0 =>
          let Q := addWorkers P specs
          have hUnpack : ∀ (k' : Nat) (al : Src.NatMap Nat) (pBound : Bool)
              (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry) (code : Code),
              maxCodeVar code < freshBase fd →
              varNotBound p code = true →
              UnpackEnvRel p s.ctor (freshBase fd) ws al pBound ρ₁ ρ₂ →
              Forall2 (UnpackJRel p s.ctor (freshBase fd) ws) J₁ J₂ →
              Result.Refines Eq (eval Q k' ρ₁ J₁ code)
                (eval Q k' ρ₂ J₂ (unpackCode p s.ctor (freshBase fd) al pBound code)) := by
            intro k'; induction k' with
            | zero =>
              intro al pb ρ₁ ρ₂ J₁ J₂ code hmax hnbc he hJ
              exact eval_unpackCode_step Q p s.ctor (freshBase fd) ws 0
                (fun _ h => nomatch h)
                (code.size + jweight J₁) code al pb ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hmax hnbc he hJ
            | succ k1 ihK =>
              intro al pb ρ₁ ρ₂ J₁ J₂ code hmax hnbc he hJ
              exact eval_unpackCode_step Q p s.ctor (freshBase fd) ws (k1 + 1)
                (fun k'' hk => by cases hk; exact ihK)
                (code.size + jweight J₁) code al pb ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hmax hnbc he hJ
          have hmapW : (makeWorker s fd).params.map (·.1) =
              replaceAt s.idx ((List.range s.ctor.arity).map (freshBase fd + ·)) (fd.params.map (·.1)) := by
            simp only [makeWorker, replaceAt_map, List.map_map]
            congr 1
          have hbodyW : (makeWorker s fd).body = unpackCode p s.ctor (freshBase fd) .leaf false fd.body := by
            simp only [makeWorker, hpEq]
          rw [hmapW, hbodyW]
          have hhe := bindAll_replaceAt_unpackEnv (freshBase fd) s.ctor ws hwlen s.idx
            (fd.params.map (·.1)) vs p .leaf .leaf (by simp [hlen])
            (by simp [List.getElem?_map, hpi]) hvi hcnt
            (fun q hq => by
              obtain ⟨⟨q', r'⟩, hmem, rfl⟩ := List.mem_map.mp hq
              exact freshBase_gt_param fd hmem)
            (fun _ _ _ => rfl) (fun _ _ => rfl)
          exact hUnpack k0 .leaf false _ _ [] [] fd.body (freshBase_gt_body fd) hnb hhe .nil
      · have hlen2 : ¬((replaceAt s.idx ws vs).length = (makeWorker s fd).params.length) := by
          by_cases hvi_lt : s.idx < vs.length
          · have hrepl_v := replaceAt_length s.idx ws vs hvi_lt; omega
          · rw [List.getElem?_eq_none (Nat.le_of_not_lt hvi_lt)] at hvi; cases hvi
        simp only [hlen, hlen2, ↓reduceIte]
        exact .stuck

/-! ## Part 2: `rewriteCalls` / `rewriteProgram` simulation -/

private def KnownOk (known : List (Nat × CtorInfo × List Arg)) (ρ₁ : Env) : Prop :=
  ∀ z c es, (z, c, es) ∈ known →
    ∃ ws, evalArgs ρ₁ es = some ws ∧ ws.length = c.arity ∧ ρ₁.get? z = some (.ctor c ws)

private theorem lookupKnown_mem {z : Nat} {c : CtorInfo} {es : List Arg} :
    ∀ {known : List (Nat × CtorInfo × List Arg)},
      lookupKnown z known = some (c, es) → (z, c, es) ∈ known
  | [], h => by simp [lookupKnown] at h
  | (w, cw, esw) :: rest, h => by
    simp only [lookupKnown] at h
    by_cases hwz : w = z
    · subst hwz
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact List.mem_cons_self ..
    · simp only [beq_false_of_ne hwz, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (lookupKnown_mem h)

private theorem arg_eval_insert_not_has {a : Arg} {ρ : Env} {x : Nat} {v : Val}
    (h : argHas x a = false) : a.eval (ρ.insert x v) = a.eval ρ := by
  cases a with
  | lit _ | erased => rfl
  | var y =>
    simp only [argHas, beq_eq_false_iff_ne] at h
    exact nm_get?_insert_ne h

private theorem evalArgs_insert_not_has {ρ : Env} {x : Nat} {v : Val} :
    ∀ {as : List Arg}, argsHas x as = false → evalArgs (ρ.insert x v) as = evalArgs ρ as
  | [], _ => rfl
  | a :: rest, h => by
    simp only [argsHas, Bool.or_eq_false_iff] at h
    simp only [evalArgs, arg_eval_insert_not_has h.1, evalArgs_insert_not_has h.2]

private theorem knownOk_kill {known : List (Nat × CtorInfo × List Arg)} {ρ : Env}
    (hk : KnownOk known ρ) (x : Nat) (v : Val) :
    KnownOk (killKnown x known) (ρ.insert x v) := by
  intro z c es hmem
  simp only [killKnown, List.mem_filter, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hmem
  obtain ⟨hin, hzx, hnh⟩ := hmem
  obtain ⟨ws, hev, hlen, hget⟩ := hk z c es hin
  exact ⟨ws, by rw [evalArgs_insert_not_has hnh, hev], hlen, by rw [nm_get?_insert_ne hzx, hget]⟩

private theorem knownOk_killAll :
    ∀ {ps : List Nat} {vs : List Val} {known : List (Nat × CtorInfo × List Arg)} {ρ : Env},
      vs.length = ps.length → KnownOk known ρ →
      KnownOk (killKnownAll ps known) (bindAll ρ ps vs)
  | [], [], _, _, _, hk => hk
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | q :: qs, v :: vs, known, ρ, hlen, hk =>
    knownOk_killAll (ps := qs) (by simpa using hlen) (knownOk_kill hk q v)

private theorem evalArgs_replaceAt {ρ₁ ρ₂ : Env} :
    ∀ {idx : Nat} {as es : List Arg} {vs ws : List Val} {z : Nat} {c : CtorInfo},
      evalArgs ρ₁ as = some vs →
      evalArgs ρ₁ es = some ws →
      as[idx]? = some (.var z) →
      ρ₁.get? z = some (.ctor c ws) →
      (∀ y, argsHas y (replaceAt idx es as) = true → ρ₁.get? y = ρ₂.get? y) →
      evalArgs ρ₂ (replaceAt idx es as) = some (replaceAt idx ws vs) ∧
        vs[idx]? = some (.ctor c ws)
  | _, [], _, _, _, _, _, _, _, has, _, _ => by simp at has
  | _, a :: rest, _, [], _, _, _, hvs, _, _, _, _ => by
    simp only [evalArgs] at hvs
    cases ha : Arg.eval ρ₁ a <;> cases hr : evalArgs ρ₁ rest <;> simp [ha, hr] at hvs
  | 0, a :: rest, es, v :: vs, ws, z, c, hvs, hes, has, hz, hag => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at has
    subst has
    simp only [evalArgs, Arg.eval, hz] at hvs
    cases hrest : evalArgs ρ₁ rest with
    | none => simp [hrest] at hvs
    | some vrest =>
      simp only [hrest, Option.some.injEq, List.cons.injEq] at hvs
      obtain ⟨rfl, rfl⟩ := hvs
      have hargsEq : ∀ {bs : List Arg},
          (∀ y, argsHas y bs = true → ρ₁.get? y = ρ₂.get? y) → evalArgs ρ₂ bs = evalArgs ρ₁ bs := by
        intro bs; induction bs with
        | nil => intro _; rfl
        | cons b br ihB =>
          intro h
          have hb : b.eval ρ₂ = b.eval ρ₁ := by
            cases b with
            | lit _ | erased => rfl
            | var w => exact (h w (by simp [argsHas, argHas])).symm
          have hbr := ihB (fun y hy => h y (by simp [argsHas, hy]))
          simp only [evalArgs, hb, hbr]
      have hconcat : ∀ {bs₁ bs₂ : List Arg} {us₁ us₂ : List Val},
          evalArgs ρ₂ bs₁ = some us₁ → evalArgs ρ₂ bs₂ = some us₂ →
          evalArgs ρ₂ (bs₁ ++ bs₂) = some (us₁ ++ us₂) := by
        intro bs₁; induction bs₁ with
        | nil => intro _ _ _ h1 h2; simp [evalArgs] at h1; subst h1; simpa using h2
        | cons b br ihB =>
          intro bs₂ us₁ us₂ h1 h2
          simp only [evalArgs] at h1
          cases hb : b.eval ρ₂ with
          | none => simp [hb] at h1
          | some u =>
            cases hr : evalArgs ρ₂ br with
            | none => simp [hb, hr] at h1
            | some ur =>
              simp only [hb, hr, Option.some.injEq] at h1; subst h1
              simp only [List.cons_append, evalArgs, hb, ihB hr h2]
      have hargsApp : ∀ {bs₁ bs₂ : List Arg} {y : Nat},
          argsHas y (bs₁ ++ bs₂) = (argsHas y bs₁ || argsHas y bs₂) := by
        intro bs₁; induction bs₁ with
        | nil => intro _ _; rfl
        | cons b br ihB => intro bs₂ y; simp [argsHas, ihB, Bool.or_assoc]
      have hes2 : evalArgs ρ₂ es = some ws := by
        rw [hargsEq (fun y hy => hag y (by simp [replaceAt, hargsApp, hy])), hes]
      have hrest2 : evalArgs ρ₂ rest = some vrest := by
        rw [hargsEq (fun y hy => hag y (by simp [replaceAt, hargsApp, hy])), hrest]
      exact ⟨by simp only [replaceAt]; exact hconcat hes2 hrest2, rfl⟩
  | n + 1, a :: rest, es, v :: vs, ws, z, c, hvs, hes, has, hz, hag => by
    simp only [List.getElem?_cons_succ] at has
    simp only [evalArgs] at hvs
    cases ha : a.eval ρ₁ with
    | none => simp [ha] at hvs
    | some va =>
      cases hrest : evalArgs ρ₁ rest with
      | none => simp [ha, hrest] at hvs
      | some vrest =>
        simp only [ha, hrest, Option.some.injEq, List.cons.injEq] at hvs
        obtain ⟨rfl, rfl⟩ := hvs
        have ha2 : a.eval ρ₂ = some va := by
          cases a with
          | lit _ | erased => exact ha
          | var w =>
            have := hag w (by simp [replaceAt, argsHas, argHas])
            simpa [Arg.eval, this] using ha
        have ⟨hrec, hget⟩ := evalArgs_replaceAt hrest hes has hz
          (fun y hy => hag y (by simp [replaceAt, argsHas, hy]))
        exact ⟨by simp only [replaceAt, evalArgs, ha2, hrec], hget⟩

private theorem arg_eval_agree {a : Arg} {ρ₁ ρ₂ : Env}
    (hag : ∀ y, argHas y a = true → ρ₁.get? y = ρ₂.get? y) :
    a.eval ρ₁ = a.eval ρ₂ := by
  cases a with
  | lit _ | erased => rfl
  | var w => exact hag w (by simp [argHas])

private theorem evalArgs_agree {as : List Arg} {ρ₁ ρ₂ : Env}
    (hag : ∀ y, argsHas y as = true → ρ₁.get? y = ρ₂.get? y) :
    evalArgs ρ₁ as = evalArgs ρ₂ as := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    simp only [evalArgs,
      arg_eval_agree (a := a) (fun y hy => hag y (by simp [argsHas, hy])),
      ih (fun y hy => hag y (by simp [argsHas, hy]))]

private theorem evalRhs_agree {Q : Program} {r : Rhs} {ρ₁ ρ₂ : Env}
    (hag : ∀ y, rhsHas y r = true → ρ₁.get? y = ρ₂.get? y) :
    evalRhs Q ρ₁ r = evalRhs Q ρ₂ r := by
  cases r with
  | arg a => simp [evalRhs, arg_eval_agree (by simpa [rhsHas] using hag)]
  | ctor ci as => simp [evalRhs, evalArgs_agree (by simpa [rhsHas] using hag)]
  | proj x ck j => simp [evalRhs, hag x (by simp [rhsHas])]
  | prim op as => simp [evalRhs, evalArgs_agree (by simpa [rhsHas] using hag)]
  | call _ _ => rfl

private theorem findSpec_mem {specs : List Spec} {g : FunId} {s : Spec}
    (h : findSpec specs g = some s) : s ∈ specs ∧ s.orig = g := by
  unfold findSpec at h
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp only [beq_iff_eq] at h2
  exact ⟨h1, h2⟩

private structure RewriteJRel (specs : List Spec) (e₁ e₂ : JEntry) : Prop where
  id_eq : e₂.id = e₁.id
  charged_eq : e₂.charged = e₁.charged
  params_eq : e₂.params = e₁.params
  isRec_eq : e₂.isRec = e₁.isRec
  known_body : ∃ known,
    KnownOk known e₁.env ∧
    e₂.body = rewriteCalls specs (killKnownAll e₁.params known) e₁.body ∧
    (∀ y, !e₁.params.contains y = true → freeInCode y e₂.body = true →
      e₁.env.get? y = e₂.env.get? y)

private theorem rewriteJRel_after {specs : List Spec} {e₁ e₂ : JEntry} {J₁ J₂ : List JEntry}
    (he : RewriteJRel specs e₁ e₂) (hJ : Forall2 (RewriteJRel specs) J₁ J₂) :
    Forall2 (RewriteJRel specs) (e₁.after J₁) (e₂.after J₂) := by
  unfold JEntry.after
  cases hrec : e₁.isRec with
  | true =>
    have hrec2 : e₂.isRec = true := he.isRec_eq.trans hrec
    simp only [hrec2, ↓reduceIte]
    exact .cons { he with charged_eq := rfl, isRec_eq := by simp [hrec2] } hJ
  | false =>
    have hrec2 : e₂.isRec = false := he.isRec_eq.trans hrec
    simp only [hrec2, Bool.false_eq_true, ↓reduceIte]
    exact hJ

private theorem rewriteJRel_lookup {specs : List Spec} (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry},
      Forall2 (RewriteJRel specs) J₁ J₂ →
      match lookupJ j J₁, lookupJ j J₂ with
      | none, none => True
      | some (e₁, r₁), some (e₂, r₂) =>
        RewriteJRel specs e₁ e₂ ∧ Forall2 (RewriteJRel specs) r₁ r₂
      | _, _ => False
  | [], [], .nil => trivial
  | e₁ :: J₁, e₂ :: J₂, .cons he hJ => by
    simp only [lookupJ, he.id_eq]
    by_cases hid : e₁.id = j
    · simp only [hid, ↓reduceIte]; exact ⟨he, hJ⟩
    · simp only [hid, ↓reduceIte]; exact rewriteJRel_lookup j hJ

private theorem bindAll_agree_free {ps : List Nat} :
    ∀ {vs : List Val} {ρ₁ ρ₂ : Env} {P : Nat → Prop},
      vs.length = ps.length →
      (∀ y, !ps.contains y = true → P y → ρ₁.get? y = ρ₂.get? y) →
      ∀ y, P y → (bindAll ρ₁ ps vs).get? y = (bindAll ρ₂ ps vs).get? y := by
  induction ps with
  | nil =>
    intro vs ρ₁ ρ₂ P hlen hag y hy
    cases vs with
    | nil => exact hag y rfl hy
    | cons _ _ => simp at hlen
  | cons q qs ih =>
    intro vs ρ₁ ρ₂ P hlen hag y hy
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [bindAll]
      apply ih (by simpa using hlen) _ y hy
      intro z hzq hzP
      by_cases hz : z = q
      · subst hz; rw [nm_get?_insert_self, nm_get?_insert_self]
      · rw [nm_get?_insert_ne hz, nm_get?_insert_ne hz]
        apply hag z _ hzP
        simp only [List.contains_cons, Bool.not_eq_true'] at hzq ⊢
        rw [beq_false_of_ne hz, Bool.false_or, hzq]

private theorem eval_rewriteCalls_step (Q : Program) (specs : List Spec) (k : Nat)
    (hCallId : ∀ g vs, Result.Refines Eq (evalCall Q k g vs)
      (evalCall (rewriteProgram Q specs) k g vs))
    (hCallWorker : ∀ s ∈ specs, ∀ vs ws,
      vs[s.idx]? = some (.ctor s.ctor ws) → ws.length = s.ctor.arity →
      Result.Refines Eq (evalCall Q k s.orig vs)
        (evalCall (rewriteProgram Q specs) k s.worker (replaceAt s.idx ws vs)))
    (hSmall : ∀ k0, k = k0 + 1 →
      ∀ (known : List (Nat × CtorInfo × List Arg)) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry) (c : Code),
      KnownOk known ρ₁ →
      (∀ y, freeInCode y (rewriteCalls specs known c) = true → ρ₁.get? y = ρ₂.get? y) →
      Forall2 (RewriteJRel specs) J₁ J₂ →
      Result.Refines Eq (eval Q k0 ρ₁ J₁ c)
        (eval (rewriteProgram Q specs) k0 ρ₂ J₂ (rewriteCalls specs known c))) :
    ∀ (m : Nat) (c : Code) (known : List (Nat × CtorInfo × List Arg))
      (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      KnownOk known ρ₁ →
      (∀ y, freeInCode y (rewriteCalls specs known c) = true → ρ₁.get? y = ρ₂.get? y) →
      Forall2 (RewriteJRel specs) J₁ J₂ →
      Result.Refines Eq (eval Q k ρ₁ J₁ c)
        (eval (rewriteProgram Q specs) k ρ₂ J₂ (rewriteCalls specs known c)) := by
  intro m; induction m with
  | zero => intro c _ _ _ J₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c known ρ₁ ρ₂ J₁ J₂ hm hkn hag hJ
    let R := rewriteProgram Q specs
    cases c with
    | bind x r body =>
      cases r with
      | ctor ci es =>
        simp only [rewriteCalls] at hag ⊢
        let known' := killKnown x known
        let known'' := if es.length == ci.arity && !argsHas x es then (x, ci, es) :: known' else known'
        let k' := rewriteCalls specs known'' body
        have hkStep : ∀ (ws : List Val), evalArgs ρ₁ es = some ws → ws.length = ci.arity →
            KnownOk known'' (ρ₁.insert x (.ctor ci ws)) := by
          intro ws hev hwlen
          dsimp only [known'']
          split
          · next hcond =>
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
            intro z cz esz hmem
            rcases List.mem_cons.mp hmem with heq | htail
            · cases heq
              exact ⟨ws, by rw [evalArgs_insert_not_has hcond.2, hev], hwlen, nm_get?_insert_self ..⟩
            · exact knownOk_kill hkn x (.ctor ci ws) z cz esz htail
          · exact knownOk_kill hkn x (.ctor ci ws)
        by_cases hdrop : (es.length == ci.arity && !freeInCode x k') = true
        · have hdrop' := hdrop
          dsimp only [k', known'', known'] at hdrop'
          simp only [hdrop', ↓reduceIte] at hag ⊢
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hdrop
          simp only [eval, evalRhs]
          cases hev : evalArgs ρ₁ es with
          | none => exact .stuck
          | some ws =>
            dsimp only
            by_cases hwlen : ws.length = ci.arity
            · simp only [hwlen, ↓reduceIte]
              apply ih body known'' (ρ₁.insert x (.ctor ci ws)) ρ₂ J₁ J₂
                (by simp [Code.size] at hm; omega) (hkStep ws hev hwlen) _ hJ
              intro y hy
              have hyx : y ≠ x := fun h => by subst h; rw [hy] at hdrop; cases hdrop.2
              rw [nm_get?_insert_ne hyx]; exact hag y hy
            · simp only [hwlen, ↓reduceIte]; exact .stuck
        · have hdrop' := hdrop
          dsimp only [k', known'', known'] at hdrop'
          simp only [hdrop', Bool.false_eq_true, ↓reduceIte] at hag ⊢
          simp only [eval, rewriteProgram_evalRhs]
          have hargsEq : evalArgs ρ₁ es = evalArgs ρ₂ es := evalArgs_agree fun y hy =>
            hag y (by simp [freeInCode, rhsHas, hy])
          simp only [evalRhs, hargsEq]
          cases hev2 : evalArgs ρ₂ es with
          | none => exact .stuck
          | some ws =>
            dsimp only
            have hev1 : evalArgs ρ₁ es = some ws := hargsEq.trans hev2
            by_cases hwlen : ws.length = ci.arity
            · simp only [hwlen, ↓reduceIte]
              apply ih body known'' (ρ₁.insert x (.ctor ci ws)) (ρ₂.insert x (.ctor ci ws)) J₁ J₂
                (by simp [Code.size] at hm; omega) (hkStep ws hev1 hwlen) _ hJ
              intro y hy
              by_cases hyx : y = x
              · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
              · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
                dsimp only [known'', known'] at hy
                exact hag y (by
                  have hne : (x != y) = true := bne_iff_ne.mpr (Ne.symm hyx)
                  simp only [freeInCode, hne, hy, Bool.and_self, Bool.or_true])
            · simp only [hwlen, ↓reduceIte]; exact .stuck
      | call g as =>
        simp only [rewriteCalls] at hag ⊢
        simp only [eval]
        have hcallRef : ∀ (g' : FunId) (as' : List Arg),
            tryRewriteCall specs known g as = (g', as') →
            (∀ y, argsHas y as' = true → ρ₁.get? y = ρ₂.get? y) →
            Result.Refines Eq
              (match evalArgs ρ₁ as with | some vs => evalCall Q k g vs | none => .stuck)
              (match evalArgs ρ₂ as' with | some vs => evalCall R k g' vs | none => .stuck) := by
          intro g' as' htr hargsAg
          unfold tryRewriteCall at htr
          cases hfs : findSpec specs g with
          | none =>
            rw [hfs] at htr; cases htr
            rw [evalArgs_agree hargsAg]
            cases evalArgs ρ₂ as with | none => exact .stuck | some vs => exact hCallId g vs
          | some s =>
            rw [hfs] at htr; dsimp only at htr
            have ⟨hsMem, hsOrig⟩ := findSpec_mem hfs
            cases hidx : as[s.idx]? with
            | none =>
              rw [hidx] at htr; cases htr
              rw [evalArgs_agree hargsAg]
              cases evalArgs ρ₂ as with | none => exact .stuck | some vs => exact hCallId g vs
            | some arg =>
              rw [hidx] at htr
              cases arg with
              | lit _ | erased =>
                cases htr; rw [evalArgs_agree hargsAg]
                cases evalArgs ρ₂ as with | none => exact .stuck | some vs => exact hCallId g vs
              | var z =>
                dsimp only at htr
                cases hlu : lookupKnown z known with
                | none =>
                  rw [hlu] at htr; cases htr
                  rw [evalArgs_agree hargsAg]
                  cases evalArgs ρ₂ as with | none => exact .stuck | some vs => exact hCallId g vs
                | some pair =>
                  obtain ⟨c', es⟩ := pair
                  rw [hlu] at htr; dsimp only at htr
                  by_cases hmatch : (c' == s.ctor && es.length == s.ctor.arity) = true
                  · simp only [hmatch, ↓reduceIte, Prod.mk.injEq] at htr
                    obtain ⟨rfl, rfl⟩ := htr
                    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
                    obtain ⟨rfl, _⟩ := hmatch
                    obtain ⟨ws, hes, hwlen, hz⟩ := hkn z s.ctor es (lookupKnown_mem hlu)
                    cases hvs1 : evalArgs ρ₁ as with
                    | none => exact .stuck
                    | some vs =>
                      have ⟨hvs2, hvi⟩ := evalArgs_replaceAt hvs1 hes hidx hz hargsAg
                      rw [hvs2, ← hsOrig]
                      exact hCallWorker s hsMem vs ws hvi hwlen
                  · simp only [hmatch, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at htr
                    obtain ⟨rfl, rfl⟩ := htr
                    rw [evalArgs_agree hargsAg]
                    cases evalArgs ρ₂ as with | none => exact .stuck | some vs => exact hCallId g vs
        generalize htr : tryRewriteCall specs known g as = p at hag ⊢
        obtain ⟨g', as'⟩ := p
        have hargsAg : ∀ y, argsHas y as' = true → ρ₁.get? y = ρ₂.get? y :=
          fun y hy => hag y (by simp [freeInCode, rhsHas, hy])
        have href := hcallRef g' as' htr hargsAg
        cases hvs1 : evalArgs ρ₁ as with
        | none => exact .stuck
        | some vs1 =>
          rw [hvs1] at href
          cases hvs2 : evalArgs ρ₂ as' with
          | none =>
            rw [hvs2] at href
            dsimp only at href ⊢
            cases hres1 : evalCall Q k g vs1 with
            | stuck => exact .stuck
            | ok _ | timeout | trap | resource _ => rw [hres1] at href; cases href
          | some vs2 =>
            rw [hvs2] at href
            apply refines_match href
            intro v _ _
            apply ih body (killKnown x known) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
              (by simp [Code.size] at hm; omega) (knownOk_kill hkn x v) _ hJ
            intro y hy
            by_cases hyx : y = x
            · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
            · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
              exact hag y (by simp [freeInCode, hy, bne_iff_ne, Ne.symm hyx])
      | arg a =>
        simp only [rewriteCalls] at hag ⊢
        simp only [eval, rewriteProgram_evalRhs]
        rw [evalRhs_agree (ρ₁ := ρ₁) (ρ₂ := ρ₂) (fun y hy => hag y (by simp [freeInCode, hy]))]
        apply refines_match (Result.Refines.refl (fun _ => rfl))
        intro v _ _
        apply ih body (killKnown x known) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
          (by simp [Code.size] at hm; omega) (knownOk_kill hkn x v) _ hJ
        intro y hy
        by_cases hyx : y = x
        · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
        · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
          exact hag y (by simp [freeInCode, hy, bne_iff_ne, Ne.symm hyx])
      | proj z ck i =>
        simp only [rewriteCalls] at hag ⊢
        simp only [eval, rewriteProgram_evalRhs]
        rw [evalRhs_agree (ρ₁ := ρ₁) (ρ₂ := ρ₂) (fun y hy => hag y (by simp [freeInCode, hy]))]
        apply refines_match (Result.Refines.refl (fun _ => rfl))
        intro v _ _
        apply ih body (killKnown x known) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
          (by simp [Code.size] at hm; omega) (knownOk_kill hkn x v) _ hJ
        intro y hy
        by_cases hyx : y = x
        · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
        · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
          exact hag y (by simp [freeInCode, hy, bne_iff_ne, Ne.symm hyx])
      | prim op as =>
        simp only [rewriteCalls] at hag ⊢
        simp only [eval, rewriteProgram_evalRhs]
        rw [evalRhs_agree (ρ₁ := ρ₁) (ρ₂ := ρ₂) (fun y hy => hag y (by simp [freeInCode, hy]))]
        apply refines_match (Result.Refines.refl (fun _ => rfl))
        intro v _ _
        apply ih body (killKnown x known) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
          (by simp [Code.size] at hm; omega) (knownOk_kill hkn x v) _ hJ
        intro y hy
        by_cases hyx : y = x
        · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
        · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
          exact hag y (by simp [freeInCode, hy, bne_iff_ne, Ne.symm hyx])
    | jp j ps rec b body =>
      simp only [rewriteCalls] at hag ⊢
      simp only [eval]
      have hje : RewriteJRel specs
          { id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec }
          { id := j, charged := false, env := ρ₂, params := ps,
            body := rewriteCalls specs (killKnownAll ps known) b, isRec := rec } :=
        ⟨rfl, rfl, rfl, rfl, ⟨known, hkn, rfl, fun y hnp hy => by
          dsimp only at hnp hy
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.not_eq_true] at hnp
          exact hag y (by simp only [freeInCode, hnp, hy]; rfl)⟩⟩
      exact ih body known ρ₁ ρ₂ _ _
        (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega) hkn
        (fun y hy => hag y (by simp [freeInCode, hy])) (.cons hje hJ)
    | jmp j as =>
      simp only [rewriteCalls] at hag ⊢
      simp only [eval]
      rw [evalArgs_agree (ρ₁ := ρ₁) (ρ₂ := ρ₂) (fun y hy => hag y (by simp [freeInCode, hy]))]
      have hlu := rewriteJRel_lookup j hJ
      cases hl1 : lookupJ j J₁ with
      | none =>
        rw [hl1] at hlu
        cases hl2 : lookupJ j J₂ with
        | none => exact .stuck
        | some _ => rw [hl2] at hlu; exact False.elim hlu
      | some p1 =>
        obtain ⟨e₁, r₁⟩ := p1
        rw [hl1] at hlu
        cases hl2 : lookupJ j J₂ with
        | none => rw [hl2] at hlu; exact False.elim hlu
        | some p2 =>
          obtain ⟨e₂, r₂⟩ := p2
          rw [hl2] at hlu
          obtain ⟨hje, hr⟩ := hlu
          cases evalArgs ρ₂ as with
          | none => exact .stuck
          | some vs =>
            simp only [hje.params_eq, hje.charged_eq]
            by_cases hlen : vs.length = e₁.params.length
            · simp only [hlen, ↓reduceIte]
              obtain ⟨kJ, hkJ, hbodyEq, hagJ⟩ := hje.known_body
              have hkn' := knownOk_killAll hlen hkJ
              have hag' := bindAll_agree_free hlen hagJ
              rw [hbodyEq] at hag' ⊢
              cases hch : e₁.charged with
              | true =>
                cases k with
                | zero => exact .timeout
                | succ k0 =>
                  exact hSmall k0 rfl (killKnownAll e₁.params kJ)
                    (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                    (e₁.after r₁) (e₂.after r₂) e₁.body hkn' hag' (rewriteJRel_after hje hr)
              | false =>
                have hw := lookupJ_weight j hl1
                have hwa : jweight (e₁.after r₁) = jweight r₁ := e₁.jweight_after r₁
                exact ih e₁.body (killKnownAll e₁.params kJ)
                  (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                  (e₁.after r₁) (e₂.after r₂)
                  (by simp [Code.size, JEntry.weight, hch] at hm hw ⊢; omega)
                  hkn' hag' (rewriteJRel_after hje hr)
            · simp only [hlen, ↓reduceIte]; exact .stuck
    | case x alts d =>
      simp only [rewriteCalls] at hag ⊢
      simp only [eval, rewriteProgram_known, hag x (by simp [freeInCode])]
      cases ρ₂.get? x with
      | none => exact .stuck
      | some v =>
        dsimp only
        cases v.asCtor Q.known with
        | none => exact .stuck
        | some kv =>
          obtain ⟨key, _⟩ := kv
          dsimp only
          have hAlts : ∀ (as' : List Alt),
              (∀ y, freeInAlts y (rewriteCallsAlts specs known as') = true → ρ₁.get? y = ρ₂.get? y) →
              Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              Result.Refines Eq (evalAlts Q k ρ₁ J₁ key as' d)
                (evalAlts R k ρ₂ J₂ key (rewriteCallsAlts specs known as') (rewriteCallsOpt specs known d)) := by
            intro as'; induction as' with
            | nil =>
              intro _ hsz
              cases d with
              | none => simp only [evalAlts, rewriteCallsAlts, rewriteCallsOpt]; exact .stuck
              | some dc =>
                simp only [evalAlts, rewriteCallsAlts, rewriteCallsOpt]
                exact ih dc known ρ₁ ρ₂ J₁ J₂ (by simp [Code.optSize] at hsz; omega) hkn
                  (fun y hy => hag y (by simp only [freeInCode, rewriteCallsOpt, freeInOpt, hy, Bool.or_true])) hJ
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro haAg hsz
                simp only [rewriteCallsAlts, evalAlts]
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte]
                  exact ih ab known ρ₁ ρ₂ J₁ J₂ (by simp [Code.altsSize] at hsz; omega) hkn
                    (fun y hy => haAg y (by simp only [rewriteCallsAlts, freeInAlts, hy, Bool.true_or])) hJ
                · simp only [hkeq, ↓reduceIte]
                  exact ihA (fun y hy => haAg y (by simp only [rewriteCallsAlts, freeInAlts, hy, Bool.or_true]))
                    (by simp [Code.altsSize] at hsz; omega)
          exact hAlts alts (fun y hy => hag y (by simp [freeInCode, hy]))
            (by simp [Code.size] at hm; omega)
    | ret a =>
      simp only [rewriteCalls] at hag ⊢
      simp only [eval]
      rw [arg_eval_agree (ρ₁ := ρ₁) (ρ₂ := ρ₂) (fun y hy => hag y (by simp [freeInCode, hy]))]
      exact Result.Refines.refl (fun _ => rfl)
    | tcall g as =>
      simp only [rewriteCalls] at hag ⊢
      simp only [eval]
      generalize htr : tryRewriteCall specs known g as = p at hag ⊢
      obtain ⟨g', as'⟩ := p
      have hargsAg : ∀ y, argsHas y as' = true → ρ₁.get? y = ρ₂.get? y :=
        fun y hy => hag y (by simp [freeInCode, hy])
      unfold tryRewriteCall at htr
      cases hfs : findSpec specs g with
      | none =>
        rw [hfs] at htr; cases htr
        rw [evalArgs_agree hargsAg]
        cases evalArgs ρ₂ as with | none => exact .stuck | some vs => exact hCallId g vs
      | some s =>
        rw [hfs] at htr; dsimp only at htr
        have ⟨hsMem, hsOrig⟩ := findSpec_mem hfs
        cases hidx : as[s.idx]? with
        | none =>
          rw [hidx] at htr; cases htr
          rw [evalArgs_agree hargsAg]
          cases evalArgs ρ₂ as with | none => exact .stuck | some vs => exact hCallId g vs
        | some arg =>
          rw [hidx] at htr
          cases arg with
          | lit _ | erased =>
            cases htr; rw [evalArgs_agree hargsAg]
            cases evalArgs ρ₂ as with | none => exact .stuck | some vs => exact hCallId g vs
          | var z =>
            dsimp only at htr
            cases hlu : lookupKnown z known with
            | none =>
              rw [hlu] at htr; cases htr
              rw [evalArgs_agree hargsAg]
              cases evalArgs ρ₂ as with | none => exact .stuck | some vs => exact hCallId g vs
            | some pair =>
              obtain ⟨c', es⟩ := pair
              rw [hlu] at htr; dsimp only at htr
              by_cases hmatch : (c' == s.ctor && es.length == s.ctor.arity) = true
              · simp only [hmatch, ↓reduceIte, Prod.mk.injEq] at htr
                obtain ⟨rfl, rfl⟩ := htr
                simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
                obtain ⟨rfl, _⟩ := hmatch
                obtain ⟨ws, hes, hwlen, hz⟩ := hkn z s.ctor es (lookupKnown_mem hlu)
                cases hvs1 : evalArgs ρ₁ as with
                | none => exact .stuck
                | some vs =>
                  have ⟨hvs2, hvi⟩ := evalArgs_replaceAt hvs1 hes hidx hz hargsAg
                  rw [hvs2, ← hsOrig]
                  exact hCallWorker s hsMem vs ws hvi hwlen
              · simp only [hmatch, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at htr
                obtain ⟨rfl, rfl⟩ := htr
                rw [evalArgs_agree hargsAg]
                cases evalArgs ρ₂ as with | none => exact .stuck | some vs => exact hCallId g vs
    | trap => simp only [rewriteCalls, eval]; exact .trap

private theorem refines_eq_trans {r₁ r₂ r₃ : Result Val}
    (h₁ : Result.Refines Eq r₁ r₂) (h₂ : Result.Refines Eq r₂ r₃) :
    Result.Refines Eq r₁ r₃ :=
  (h₁.trans h₂).mono fun _ _ ⟨_, ha, hb⟩ => ha.trans hb

private theorem applySpecs_ind (P : Program) (specs : List Spec)
    (hok : specsOk P specs = true) :
    ∀ k : Nat,
      (∀ g vs, Result.Refines Eq (evalCall (addWorkers P specs) k g vs)
        (evalCall (applySpecs P specs) k g vs)) ∧
      (∀ known ρ₁ ρ₂ J₁ J₂ c,
        KnownOk known ρ₁ →
        (∀ y, freeInCode y (rewriteCalls specs known c) = true → ρ₁.get? y = ρ₂.get? y) →
        Forall2 (RewriteJRel specs) J₁ J₂ →
        Result.Refines Eq (eval (addWorkers P specs) k ρ₁ J₁ c)
          (eval (applySpecs P specs) k ρ₂ J₂ (rewriteCalls specs known c))) := by
  let Q := addWorkers P specs
  intro k; induction k with
  | zero =>
    have hCall0 : ∀ g vs, Result.Refines Eq (evalCall Q 0 g vs) (evalCall (applySpecs P specs) 0 g vs) := by
      intro g vs
      simp only [evalCall, applySpecs, rewriteProgram_fun?]
      cases hfd : Q.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some]
        by_cases hlen : vs.length = fd.params.length <;> simp [hlen]
        · exact .timeout
        · exact .stuck
    have hW0 : ∀ s ∈ specs, ∀ vs ws, vs[s.idx]? = some (.ctor s.ctor ws) → ws.length = s.ctor.arity →
        Result.Refines Eq (evalCall Q 0 s.orig vs)
          (evalCall (applySpecs P specs) 0 s.worker (replaceAt s.idx ws vs)) :=
      fun s hs vs ws hvi hwlen =>
        refines_eq_trans (addWorkers_worker_self_refines P specs hok hs 0 vs ws hvi hwlen)
          (hCall0 s.worker (replaceAt s.idx ws vs))
    exact ⟨hCall0, fun known ρ₁ ρ₂ J₁ J₂ c hkn hag hJ =>
      eval_rewriteCalls_step Q specs 0 hCall0 hW0 (fun _ h => nomatch h)
        (c.size + jweight J₁) c known ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hkn hag hJ⟩
  | succ k0 ih =>
    have hCallS : ∀ g vs, Result.Refines Eq (evalCall Q (k0 + 1) g vs)
        (evalCall (applySpecs P specs) (k0 + 1) g vs) := by
      intro g vs
      simp only [evalCall, applySpecs, rewriteProgram_fun?]
      cases hfd : Q.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          exact ih.2 [] _ _ [] [] fd.body (fun _ _ _ h => nomatch h) (fun _ _ => rfl) .nil
        · simp only [hlen, ↓reduceIte]; exact .stuck
    have hWS : ∀ s ∈ specs, ∀ vs ws, vs[s.idx]? = some (.ctor s.ctor ws) → ws.length = s.ctor.arity →
        Result.Refines Eq (evalCall Q (k0 + 1) s.orig vs)
          (evalCall (applySpecs P specs) (k0 + 1) s.worker (replaceAt s.idx ws vs)) :=
      fun s hs vs ws hvi hwlen =>
        refines_eq_trans (addWorkers_worker_self_refines P specs hok hs (k0 + 1) vs ws hvi hwlen)
          (hCallS s.worker (replaceAt s.idx ws vs))
    exact ⟨hCallS, fun known ρ₁ ρ₂ J₁ J₂ c hkn hag hJ =>
      eval_rewriteCalls_step Q specs (k0 + 1) hCallS hWS (fun k' hk => by cases hk; exact ih.2)
        (c.size + jweight J₁) c known ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hkn hag hJ⟩

/-! ## Clocked simulation and language refinement -/

theorem step_call_refines (P : Program) (k : Nat) (f : FunId) (vs : List Val) :
    Result.Refines Eq (evalCall P k f vs) (evalCall (step P) k f vs) := by
  unfold step; dsimp only
  split
  · next hok =>
    exact refines_eq_trans ((addWorkers_ind P (discoverSpecs P) hok k).1 f vs)
      ((applySpecs_ind P (discoverSpecs P) hok k).1 f vs)
  · exact Result.Refines.refl (fun _ => rfl)

theorem step_call_sim (P : Program) (f : FunId) (vs : List Val) :
    Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (step P) k f vs) where
  forward k _ := ⟨k, step_call_refines P k f vs⟩
  timeout k h := by
    have hr := step_call_refines P k f vs
    change evalCall P k f vs = .timeout at h
    rw [h] at hr
    exact Result.Refines.timeout_iff.mp hr

private theorem step_fun?_some (P : Program) {f : FunId} {fd : Fun} (hfd : P.fun? f = some fd) :
    ∃ fd', (step P).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  unfold step; dsimp only
  split
  · next hok =>
    have hq := addWorkers_fun?_orig hok hfd
    refine ⟨{ fd with body := rewriteCalls (discoverSpecs P) [] fd.body }, ?_, rfl⟩
    simp only [applySpecs, rewriteProgram_fun?, hq, Option.map_some]
  · exact ⟨fd, hfd, rfl⟩

theorem step_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (step P) i) := by
  obtain ⟨r, ns⟩ := i
  show Sim Eq id (firRun P (r, ns)) (firRun (step P) (r, ns))
  unfold firRun
  rw [step_exports]
  cases P.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    dsimp only
    cases hfd : P.fun? f with
    | none =>
      dsimp only
      exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      obtain ⟨fd', hfd', hplen⟩ := step_fun?_some P hfd
      dsimp only
      rw [hfd']
      dsimp only
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, hplen, he, ↓reduceIte]
        exact step_call_sim P f (litArgs ns)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, hplen, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
          · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun k h => h)
        · simp only [Sem.entryRun, hplen, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (step_call_sim P f (litArgs (ns.take fd.params.length)))
            fun _ _ _ => rfl

theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (run P) i) :=
  (Sim.comp (Lang.mono (run P) i) (step_sim P i) (step_sim (step P) i)).mono
    fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

theorem run_retained (P : Program) (i : Nat × List Nat) :
    Sem.Behaviour.Refines Eq (Lang.behaviour P i) (Lang.behaviour (run P) i) :=
  (run_sim P i).refines (Lang.mono P i) (Lang.mono (run P) i)

theorem run_refines (P : Program) : Sem.Refines P (run P) :=
  Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i =>
    ⟨id, (run_sim P i).mono fun _ _ h => by rw [h]; rfl⟩

end IxCC.Own.Plain.UnboxProd


