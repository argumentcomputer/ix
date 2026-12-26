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

theorem addRetWorkers_size (P : Program) (specs : List RetSpec) :
    (addRetWorkers P specs).size = P.size + specs.length := rfl

theorem addRetWorkers_exports (P : Program) (specs : List RetSpec) :
    (addRetWorkers P specs).exports = P.exports := rfl

theorem addRetWorkers_ctors (P : Program) (specs : List RetSpec) :
    (addRetWorkers P specs).ctors = P.ctors := rfl

theorem addRetWorkers_known (P : Program) (specs : List RetSpec) :
    (addRetWorkers P specs).known = P.known := rfl

theorem rewriteRetProgram_size (Q : Program) (specs : List RetSpec) :
    (rewriteRetProgram Q specs).size = Q.size := rfl

theorem rewriteRetProgram_fun? (Q : Program) (specs : List RetSpec) (f : FunId) :
    (rewriteRetProgram Q specs).fun? f =
      (Q.fun? f).map (fun fd => { fd with body := rewriteRetCalls specs fd.body }) :=
  natMap_get?_map _ Q.funs f

theorem retStep_size_le (P : Program) : P.size ≤ (retStep P).size := by
  unfold retStep; dsimp only; split
  · simp [applyRetSpecs, rewriteRetProgram_size, addRetWorkers_size]
  · exact Nat.le_refl _

theorem retStep_exports (P : Program) : (retStep P).exports = P.exports := by
  unfold retStep; dsimp only; split <;> rfl

theorem retStep_ctors (P : Program) : (retStep P).ctors = P.ctors := by
  unfold retStep; dsimp only; split <;> rfl

theorem retStep_known (P : Program) : (retStep P).known = P.known := by
  unfold retStep; dsimp only; split <;> rfl

theorem splitEmptyProgWith_size (ep : Src.NatMap (List (Nat × Nat))) (P : Program) :
    (splitEmptyProgWith ep P).size = P.size := rfl
theorem splitEmptyProgWith_exports (ep : Src.NatMap (List (Nat × Nat))) (P : Program) :
    (splitEmptyProgWith ep P).exports = P.exports := rfl
theorem splitEmptyProgWith_ctors (ep : Src.NatMap (List (Nat × Nat))) (P : Program) :
    (splitEmptyProgWith ep P).ctors = P.ctors := rfl
theorem splitEmptyProgWith_known (ep : Src.NatMap (List (Nat × Nat))) (P : Program) :
    (splitEmptyProgWith ep P).known = P.known := rfl

theorem splitEmptyProgWith_fun? (ep : Src.NatMap (List (Nat × Nat))) (P : Program) (f : FunId) :
    (splitEmptyProgWith ep P).fun? f = (P.fun? f).map (splitEmptyFunWith ep f) := by
  simpa [splitEmptyProgWith, Program.fun?] using
    CafHoist.mapWithKeyAux_get? (splitEmptyFunWith ep) P.funs 0 1 f

theorem splitEmptyProg_size (P : Program) : (splitEmptyProg P).size = P.size := rfl
theorem splitEmptyProg_exports (P : Program) : (splitEmptyProg P).exports = P.exports := rfl
theorem splitEmptyProg_ctors (P : Program) : (splitEmptyProg P).ctors = P.ctors := rfl
theorem splitEmptyProg_known (P : Program) : (splitEmptyProg P).known = P.known := rfl

theorem run_size_le (P : Program) : P.size ≤ (run P).size := by
  unfold run; rw [splitEmptyProg_size]
  exact Nat.le_trans (Nat.le_trans (step_size_le P) (step_size_le (step P)))
    (retStep_size_le (step (step P)))

theorem run_exports (P : Program) : (run P).exports = P.exports := by
  unfold run; rw [splitEmptyProg_exports, retStep_exports, step_exports, step_exports]

theorem run_ctors (P : Program) : (run P).ctors = P.ctors := by
  unfold run; rw [splitEmptyProg_ctors, retStep_ctors, step_ctors, step_ctors]

theorem run_known (P : Program) : (run P).known = P.known := by
  unfold run; rw [splitEmptyProg_known, retStep_known, step_known, step_known]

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
    exact .cons { he with charged_eq := rfl, isRec_eq := by simp } hJ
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
      by_cases hmat : (!pBound && needsMaterialize p c.key b) = true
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
    exact .cons { he with charged_eq := rfl, isRec_eq := by simp } hJ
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

theorem step_fun?_some (P : Program) {f : FunId} {fd : Fun} (hfd : P.fun? f = some fd) :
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

/-! ## Soundness of single-field return projection worker-wrapper (`retStep`) -/

private theorem addRetWorkers_evalRhs (P : Program) (specs : List RetSpec) (ρ : Env) (r : Rhs) :
    evalRhs (addRetWorkers P specs) ρ r = evalRhs P ρ r := by
  cases r <;> rfl

private theorem rewriteRetProgram_evalRhs (Q : Program) (specs : List RetSpec) (ρ : Env) (r : Rhs) :
    evalRhs (rewriteRetProgram Q specs) ρ r = evalRhs Q ρ r := by
  cases r <;> rfl

private theorem addRetWorkers_fold_orig (P : Program) :
    ∀ (specs : List RetSpec) (m : Src.NatMap Fun) (f : FunId),
      (∀ s ∈ specs, s.worker ≠ f) →
      (specs.foldl (fun m s =>
        match P.fun? s.orig with
        | some fd =>
          match projRetCode s.orig s.worker s.ctor s.fieldIdx [] fd.body with
          | some body' => m.insert s.worker { fd with body := body' }
          | none => m
        | none => m) m).get? f = m.get? f
  | [], _, _, _ => rfl
  | s :: rest, m, f, hne => by
    simp only [List.foldl_cons]
    rw [addRetWorkers_fold_orig P rest _ f (fun s' hs' => hne s' (List.mem_cons_of_mem _ hs'))]
    cases P.fun? s.orig with
    | none => rfl
    | some fd =>
      dsimp only
      cases projRetCode s.orig s.worker s.ctor s.fieldIdx [] fd.body with
      | none => rfl
      | some body' => exact nm_get?_insert_ne (Ne.symm (hne s (List.mem_cons_self ..)))

private theorem addRetWorkers_fold_worker (P : Program) :
    ∀ (specs : List RetSpec) (m : Src.NatMap Fun) (s : RetSpec) (fd : Fun) (body' : Code),
      s ∈ specs →
      allDistinct (specs.map (·.worker)) = true →
      P.fun? s.orig = some fd →
      projRetCode s.orig s.worker s.ctor s.fieldIdx [] fd.body = some body' →
      (specs.foldl (fun m s =>
        match P.fun? s.orig with
        | some fd =>
          match projRetCode s.orig s.worker s.ctor s.fieldIdx [] fd.body with
          | some body' => m.insert s.worker { fd with body := body' }
          | none => m
        | none => m) m).get? s.worker = some { fd with body := body' }
  | [], _, _, _, _, hmem, _, _, _ => nomatch hmem
  | s0 :: rest, m, s, fd, body', hmem, hdist, hfd, hpr => by
    simp only [List.map_cons, allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hmemR
    · rw [addRetWorkers_fold_orig P rest _ s.worker]
      · simp only [hfd, hpr, nm_get?_insert_self]
      · intro s' hs' heq
        have h1 : s.worker ∈ rest.map (·.worker) := by
          rw [← heq]; exact List.mem_map_of_mem hs'
        have h2 := List.contains_iff_mem.mpr h1
        rw [hdist.1] at h2; cases h2
    · exact addRetWorkers_fold_worker P rest _ s fd body' hmemR hdist.2 hfd hpr

private theorem retSpecsOk_mem {P : Program} {specs : List RetSpec} (hok : retSpecsOk P specs = true)
    {s : RetSpec} (hs : s ∈ specs) :
    s.orig < P.size ∧ P.size ≤ s.worker ∧ validProdCtor P s.ctor = true ∧
      s.fieldIdx < s.ctor.arity ∧ (P.fun? s.worker).isNone = true ∧
      ∃ fd body', P.fun? s.orig = some fd ∧
        projRetCode s.orig s.worker s.ctor s.fieldIdx [] fd.body = some body' := by
  unfold retSpecsOk at hok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  have h1 := hok.1.1.1.2 s hs
  have h2 := hok.1.2 s hs
  refine ⟨h1.1.1.1.1.1, h1.1.1.1.2, h1.1.1.2, h1.1.2, h2.2, ?_⟩
  cases hfd : P.fun? s.orig with
  | none =>
    have hpr := h1.2; rw [hfd] at hpr; cases hpr
  | some fd =>
    have hpr := h1.2
    rw [hfd] at hpr; dsimp only at hpr
    cases hp : projRetCode s.orig s.worker s.ctor s.fieldIdx [] fd.body with
    | none => rw [hp] at hpr; cases hpr
    | some body' => exact ⟨fd, body', rfl, hp⟩

private theorem addRetWorkers_fun?_orig {P : Program} {specs : List RetSpec}
    (hok : retSpecsOk P specs = true) {f : FunId} {fd : Fun} (hfd : P.fun? f = some fd) :
    (addRetWorkers P specs).fun? f = some fd := by
  change (specs.foldl (fun m s =>
    match P.fun? s.orig with
    | some fd =>
      match projRetCode s.orig s.worker s.ctor s.fieldIdx [] fd.body with
      | some body' => m.insert s.worker { fd with body := body' }
      | none => m
    | none => m) P.funs).get? f = some fd
  rw [addRetWorkers_fold_orig P specs P.funs f]
  · exact hfd
  · intro s hs heq
    have hnone := (retSpecsOk_mem hok hs).2.2.2.2.1
    rw [heq, hfd] at hnone; cases hnone

private theorem addRetWorkers_fun?_worker {P : Program} {specs : List RetSpec}
    (hok : retSpecsOk P specs = true) {s : RetSpec} (hs : s ∈ specs)
    {fd : Fun} {body' : Code} (hfd : P.fun? s.orig = some fd)
    (hpr : projRetCode s.orig s.worker s.ctor s.fieldIdx [] fd.body = some body') :
    (addRetWorkers P specs).fun? s.worker = some { fd with body := body' } := by
  unfold retSpecsOk at hok
  simp only [Bool.and_eq_true] at hok
  exact addRetWorkers_fold_worker P specs P.funs s fd body' hs hok.1.1.2 hfd hpr

private theorem findRetSpec_mem {specs : List RetSpec} {g : FunId} {s : RetSpec}
    (h : findRetSpec specs g = some s) : s ∈ specs ∧ s.orig = g := by
  unfold findRetSpec at h
  have h2 := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using h2⟩

/-- Refinement relation for a return-projection worker: whenever the original returns `.ok v`,
`v` MUST be `.ctor c vs` with `vs.length = c.arity` and `vs[j]? = some w`, and the worker
returns `.ok w`. -/
private abbrev RetProjRel (c : CtorInfo) (j : Nat) (v w : Val) : Prop :=
  ∃ vs, v = .ctor c vs ∧ vs.length = c.arity ∧ vs[j]? = some w

private abbrev RetProjRefines (c : CtorInfo) (j : Nat) (r₁ r₂ : Result Val) : Prop :=
  Result.Refines (RetProjRel c j) r₁ r₂

private theorem retProjRefines_trans_eq {c : CtorInfo} {j : Nat} {r₁ r₂ r₃ : Result Val}
    (h1 : RetProjRefines c j r₁ r₂) (h2 : Result.Refines Eq r₂ r₃) :
    RetProjRefines c j r₁ r₃ :=
  (h1.trans h2).mono fun _ _ ⟨_, ha, hb⟩ => by subst hb; exact ha

private theorem retProjRefines_match {c : CtorInfo} {j : Nat}
    {a₁ a₂ : Result Val} {f₁ f₂ : Val → Result Val}
    (ha : Result.Refines Eq a₁ a₂)
    (hf : ∀ v, a₁ = .ok v → a₂ = .ok v → RetProjRefines c j (f₁ v) (f₂ v)) :
    RetProjRefines c j
      (match (generalizing := false) a₁ with
       | .ok v => f₁ v
       | .timeout => .timeout
       | .resource r => .resource r
       | .trap => .trap
       | .stuck => .stuck)
      (match (generalizing := false) a₂ with
       | .ok v => f₂ v
       | .timeout => .timeout
       | .resource r => .resource r
       | .trap => .trap
       | .stuck => .stuck) := by
  cases ha with
  | ok heq => cases heq; exact hf _ rfl rfl
  | timeout => exact .timeout
  | trap => exact .trap
  | stuck => exact .stuck
  | resource e => exact .resource e

private structure ProjRetJRel (orig worker : FunId) (c : CtorInfo) (j : Nat)
    (e₁ e₂ : JEntry) : Prop where
  id_eq : e₁.id = e₂.id
  charged_eq : e₁.charged = e₂.charged
  params_eq : e₁.params = e₂.params
  isRec_eq : e₁.isRec = e₂.isRec
  known_body : ∃ known, KnownOk known e₁.env ∧
    projRetCode orig worker c j (killKnownAll e₁.params known) e₁.body = some e₂.body ∧
    ∀ y, (!e₁.params.contains y) = true → freeInCode y e₂.body = true → e₁.env.get? y = e₂.env.get? y

private theorem projRetJRel_lookup {orig worker : FunId} {c : CtorInfo} {j : Nat} (jid : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 (ProjRetJRel orig worker c j) J₁ J₂ →
      match lookupJ jid J₁, lookupJ jid J₂ with
      | none, none => True
      | some (e₁, r₁), some (e₂, r₂) =>
          ProjRetJRel orig worker c j e₁ e₂ ∧ Forall2 (ProjRetJRel orig worker c j) r₁ r₂
      | _, _ => False
  | [], [], .nil => trivial
  | e₁ :: r₁, e₂ :: r₂, .cons he hr => by
    simp only [lookupJ, he.id_eq]
    by_cases h : e₂.id = jid
    · simp only [h, ↓reduceIte]; exact ⟨he, hr⟩
    · simp only [h, ↓reduceIte]; exact projRetJRel_lookup jid hr

private theorem projRetJRel_after {orig worker : FunId} {c : CtorInfo} {j : Nat}
    {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : ProjRetJRel orig worker c j e₁ e₂) (hr : Forall2 (ProjRetJRel orig worker c j) r₁ r₂) :
    Forall2 (ProjRetJRel orig worker c j) (e₁.after r₁) (e₂.after r₂) := by
  unfold JEntry.after
  rw [he.isRec_eq]
  cases e₂.isRec with
  | true => exact .cons ⟨he.id_eq, rfl, he.params_eq, rfl, he.known_body⟩ hr
  | false => exact hr

private theorem eval_projRetCode_step (P Q : Program) (orig worker : FunId)
    (c : CtorInfo) (j : Nat) (k : Nat)
    (hKnown : Q.known = P.known)
    (hEvalRhs : ∀ ρ r, evalRhs Q ρ r = evalRhs P ρ r)
    (hCallId : ∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall Q k g vs))
    (hCallSelf : ∀ vs, RetProjRefines c j (evalCall P k orig vs) (evalCall Q k worker vs))
    (hSmall : ∀ k', k' + 1 = k → ∀ known ρ₁ ρ₂ J₁ J₂ body body',
      projRetCode orig worker c j known body = some body' →
      KnownOk known ρ₁ →
      (∀ y, freeInCode y body' = true → ρ₁.get? y = ρ₂.get? y) →
      Forall2 (ProjRetJRel orig worker c j) J₁ J₂ →
      RetProjRefines c j (eval P k' ρ₁ J₁ body) (eval Q k' ρ₂ J₂ body')) :
    ∀ m (code : Code) known ρ₁ ρ₂ J₁ J₂ body',
      code.size + jweight J₁ ≤ m →
      projRetCode orig worker c j known code = some body' →
      KnownOk known ρ₁ →
      (∀ y, freeInCode y body' = true → ρ₁.get? y = ρ₂.get? y) →
      Forall2 (ProjRetJRel orig worker c j) J₁ J₂ →
      RetProjRefines c j (eval P k ρ₁ J₁ code) (eval Q k ρ₂ J₂ body') := by
  intro m; induction m with
  | zero => intro code _ _ _ _ _ _ hm; have := code.size_pos; omega
  | succ m ih =>
    intro code known ρ₁ ρ₂ J₁ J₂ body' hm hpr hkn hag hJ
    cases code with
    | bind x r rest =>
      cases r with
      | ctor ci es =>
        simp only [projRetCode] at hpr
        generalize hprk : projRetCode orig worker c j
          (if (es.length == ci.arity && !argsHas x es) = true then (x, ci, es) :: killKnown x known
           else killKnown x known) rest = ropt at hpr
        cases ropt with
        | none => cases hpr
        | some k' =>
          simp only at hpr
          let known' := killKnown x known
          let known'' := if es.length == ci.arity && !argsHas x es then (x, ci, es) :: known' else known'
          have hkStep : ∀ ws, evalArgs ρ₁ es = some ws → ws.length = ci.arity →
              KnownOk known'' (ρ₁.insert x (.ctor ci ws)) := by
            intro ws hev hwlen
            dsimp only [known'']
            split
            · next hcond =>
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
              intro z cz esz hmem
              rcases List.mem_cons.mp hmem with heq | htail
              · cases heq
                exact ⟨ws, by rw [evalArgs_insert_not_has hcond.2]; exact hev,
                  hwlen, nm_get?_insert_self _ _ _⟩
              · exact knownOk_kill hkn x (.ctor ci ws) z cz esz htail
            · exact knownOk_kill hkn x (.ctor ci ws)
          by_cases hdrop : (es.length == ci.arity && !freeInCode x k') = true
          · simp only [hdrop, ↓reduceIte, Option.some.injEq] at hpr
            subst hpr
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hdrop
            simp only [eval, evalRhs]
            cases hev : evalArgs ρ₁ es with
            | none => exact .stuck
            | some ws =>
              dsimp only
              by_cases hwlen : ws.length = ci.arity
              · simp only [hwlen, ↓reduceIte]
                apply ih rest known'' (ρ₁.insert x (.ctor ci ws)) ρ₂ J₁ J₂ k'
                  (by simp [Code.size] at hm; omega) hprk (hkStep ws hev hwlen) _ hJ
                intro y hy
                have hyx : y ≠ x := fun h => by subst h; rw [hy] at hdrop; cases hdrop.2
                rw [nm_get?_insert_ne hyx]; exact hag y hy
              · simp only [hwlen, ↓reduceIte]; exact .stuck
          · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hpr
            subst hpr
            simp only [eval, hEvalRhs]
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
                apply ih rest known'' (ρ₁.insert x (.ctor ci ws)) (ρ₂.insert x (.ctor ci ws)) J₁ J₂ k'
                  (by simp [Code.size] at hm; omega) hprk (hkStep ws hev1 hwlen) _ hJ
                intro y hy
                by_cases hyx : y = x
                · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
                · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
                  exact hag y (by
                    have hne : (x != y) = true := bne_iff_ne.mpr (Ne.symm hyx)
                    simp only [freeInCode, hne, hy, Bool.and_self, Bool.or_true])
              · simp only [hwlen, ↓reduceIte]; exact .stuck
      | call g as =>
        simp only [projRetCode] at hpr
        cases hprk : projRetCode orig worker c j (killKnown x known) rest with
        | none => rw [hprk] at hpr; cases hpr
        | some k' =>
          rw [hprk] at hpr; cases hpr
          simp only [eval]
          have hargsEq : evalArgs ρ₁ as = evalArgs ρ₂ as := evalArgs_agree fun y hy =>
            hag y (by simp [freeInCode, rhsHas, hy])
          rw [hargsEq]
          cases evalArgs ρ₂ as with
          | none => exact .stuck
          | some vs =>
            apply retProjRefines_match (hCallId g vs)
            intro v _ _
            apply ih rest (killKnown x known) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ k'
              (by simp [Code.size] at hm; omega) hprk (knownOk_kill hkn x v) _ hJ
            intro y hy
            by_cases hyx : y = x
            · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
            · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
              exact hag y (by simp [freeInCode, hy, bne_iff_ne, Ne.symm hyx])
      | arg a =>
        simp only [projRetCode] at hpr
        cases hprk : projRetCode orig worker c j (killKnown x known) rest with
        | none => rw [hprk] at hpr; cases hpr
        | some k' =>
          rw [hprk] at hpr; cases hpr
          simp only [eval, hEvalRhs]
          rw [evalRhs_agree (ρ₁ := ρ₁) (ρ₂ := ρ₂) (fun y hy => hag y (by simp [freeInCode, hy]))]
          apply retProjRefines_match (Result.Refines.refl (fun _ => rfl))
          intro v _ _
          apply ih rest (killKnown x known) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ k'
            (by simp [Code.size] at hm; omega) hprk (knownOk_kill hkn x v) _ hJ
          intro y hy
          by_cases hyx : y = x
          · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
          · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
            exact hag y (by simp [freeInCode, hy, bne_iff_ne, Ne.symm hyx])
      | proj z ck i =>
        simp only [projRetCode] at hpr
        cases hprk : projRetCode orig worker c j (killKnown x known) rest with
        | none => rw [hprk] at hpr; cases hpr
        | some k' =>
          rw [hprk] at hpr; cases hpr
          simp only [eval, hEvalRhs]
          rw [evalRhs_agree (ρ₁ := ρ₁) (ρ₂ := ρ₂) (fun y hy => hag y (by simp [freeInCode, hy]))]
          apply retProjRefines_match (Result.Refines.refl (fun _ => rfl))
          intro v _ _
          apply ih rest (killKnown x known) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ k'
            (by simp [Code.size] at hm; omega) hprk (knownOk_kill hkn x v) _ hJ
          intro y hy
          by_cases hyx : y = x
          · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
          · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
            exact hag y (by simp [freeInCode, hy, bne_iff_ne, Ne.symm hyx])
      | prim op as =>
        simp only [projRetCode] at hpr
        cases hprk : projRetCode orig worker c j (killKnown x known) rest with
        | none => rw [hprk] at hpr; cases hpr
        | some k' =>
          rw [hprk] at hpr; cases hpr
          simp only [eval, hEvalRhs]
          rw [evalRhs_agree (ρ₁ := ρ₁) (ρ₂ := ρ₂) (fun y hy => hag y (by simp [freeInCode, hy]))]
          apply retProjRefines_match (Result.Refines.refl (fun _ => rfl))
          intro v _ _
          apply ih rest (killKnown x known) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ k'
            (by simp [Code.size] at hm; omega) hprk (knownOk_kill hkn x v) _ hJ
          intro y hy
          by_cases hyx : y = x
          · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
          · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
            exact hag y (by simp [freeInCode, hy, bne_iff_ne, Ne.symm hyx])
    | jp jid ps rec b rest =>
      simp only [projRetCode] at hpr
      cases hprb : projRetCode orig worker c j (killKnownAll ps known) b with
      | none => rw [hprb] at hpr; cases hpr
      | some b' =>
        cases hprk : projRetCode orig worker c j known rest with
        | none => rw [hprb, hprk] at hpr; cases hpr
        | some k' =>
          rw [hprb, hprk] at hpr; cases hpr
          simp only [eval]
          have hje : ProjRetJRel orig worker c j
              { id := jid, charged := false, env := ρ₁, params := ps, body := b, isRec := rec }
              { id := jid, charged := false, env := ρ₂, params := ps, body := b', isRec := rec } :=
            ⟨rfl, rfl, rfl, rfl, ⟨known, hkn, hprb, fun y hnp hy => by
              exact hag y (by simp only [freeInCode, hnp, hy, Bool.and_self, Bool.true_or])⟩⟩
          exact ih rest known ρ₁ ρ₂ _ _ k'
            (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega) hprk hkn
            (fun y hy => hag y (by simp [freeInCode, hy])) (.cons hje hJ)
    | jmp jid as =>
      simp only [projRetCode] at hpr; cases hpr
      simp only [eval]
      rw [evalArgs_agree (ρ₁ := ρ₁) (ρ₂ := ρ₂) (fun y hy => hag y (by simp [freeInCode, hy]))]
      have hlu := projRetJRel_lookup jid hJ
      cases hl1 : lookupJ jid J₁ with
      | none =>
        rw [hl1] at hlu
        cases hl2 : lookupJ jid J₂ with
        | none => exact .stuck
        | some _ => rw [hl2] at hlu; exact False.elim hlu
      | some p1 =>
        obtain ⟨e₁, r₁⟩ := p1
        rw [hl1] at hlu
        cases hl2 : lookupJ jid J₂ with
        | none => rw [hl2] at hlu; exact False.elim hlu
        | some p2 =>
          obtain ⟨e₂, r₂⟩ := p2
          rw [hl2] at hlu
          obtain ⟨hje, hr⟩ := hlu
          cases evalArgs ρ₂ as with
          | none => exact .stuck
          | some vs =>
            dsimp only
            simp only [hje.params_eq, hje.charged_eq]
            by_cases hlen : vs.length = e₂.params.length
            · simp only [hlen, ↓reduceIte]
              have hlen1 : vs.length = e₁.params.length := hlen.trans (congrArg List.length hje.params_eq.symm)
              obtain ⟨kJ, hkJ, hprJ, hagJ⟩ := hje.known_body
              have hkn' := knownOk_killAll hlen1 hkJ
              have hag' := bindAll_agree_free hlen1 (fun y hnp hy => hagJ y (by simpa using hnp) hy)
              rw [hje.params_eq] at hag' hkn'
              cases hch : e₂.charged with
              | true =>
                cases k with
                | zero => exact .timeout
                | succ k0 =>
                  rw [← hje.params_eq] at hag' hkn' ⊢
                  exact hSmall k0 rfl (killKnownAll e₁.params kJ)
                    (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                    (e₁.after r₁) (e₂.after r₂) e₁.body e₂.body hprJ hkn' hag'
                    (projRetJRel_after hje hr)
              | false =>
                have hch1 : e₁.charged = false := hje.charged_eq.trans hch
                have hw := lookupJ_weight jid hl1
                have hwa : jweight (e₁.after r₁) = jweight r₁ := e₁.jweight_after r₁
                rw [← hje.params_eq] at hag' hkn' ⊢
                exact ih e₁.body (killKnownAll e₁.params kJ)
                  (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                  (e₁.after r₁) (e₂.after r₂) e₂.body
                  (by simp [Code.size, JEntry.weight, hch1] at hm hw ⊢; omega)
                  hprJ hkn' hag' (projRetJRel_after hje hr)
            · simp only [hlen, ↓reduceIte]; exact .stuck
    | case x alts d =>
      simp only [projRetCode] at hpr
      cases hpra : projRetAlts orig worker c j known alts with
      | none => rw [hpra] at hpr; cases hpr
      | some alts' =>
        cases hprd : projRetOpt orig worker c j known d with
        | none => rw [hpra, hprd] at hpr; cases hpr
        | some d' =>
          rw [hpra, hprd] at hpr; cases hpr
          simp only [eval, hKnown, hag x (by simp [freeInCode])]
          cases ρ₂.get? x with
          | none => exact .stuck
          | some v =>
            dsimp only
            cases v.asCtor P.known with
            | none => exact .stuck
            | some kv =>
              obtain ⟨key, _⟩ := kv
              dsimp only
              have hAlts : ∀ (as1 as2 : List Alt),
                  projRetAlts orig worker c j known as1 = some as2 →
                  (∀ y, freeInAlts y as2 = true → ρ₁.get? y = ρ₂.get? y) →
                  Code.altsSize as1 + Code.optSize d + jweight J₁ ≤ m →
                  RetProjRefines c j (evalAlts P k ρ₁ J₁ key as1 d)
                    (evalAlts Q k ρ₂ J₂ key as2 d') := by
                intro as1; induction as1 with
                | nil =>
                  intro as2 hpa _ hsz
                  simp only [projRetAlts, Option.some.injEq] at hpa; subst hpa
                  cases d with
                  | none =>
                    simp only [projRetOpt, Option.some.injEq] at hprd; subst hprd
                    simp only [evalAlts]; exact .stuck
                  | some dc =>
                    simp only [projRetOpt] at hprd
                    cases hdc : projRetCode orig worker c j known dc with
                    | none => rw [hdc] at hprd; cases hprd
                    | some dc' =>
                      rw [hdc] at hprd; simp only [Option.map_some, Option.some.injEq] at hprd
                      subst hprd
                      simp only [evalAlts]
                      exact ih dc known ρ₁ ρ₂ J₁ J₂ dc'
                        (by simp [Code.optSize] at hsz; omega) hdc hkn
                        (fun y hy => hag y (by simp only [freeInCode, freeInOpt, hy, Bool.or_true])) hJ
                | cons alt restA ihA =>
                  intro as2 hpa haAg hsz
                  cases alt with
                  | mk ak ab =>
                    simp only [projRetAlts] at hpa
                    cases hab : projRetCode orig worker c j known ab with
                    | none => rw [hab] at hpa; cases hpa
                    | some ab' =>
                      cases hrestA : projRetAlts orig worker c j known restA with
                      | none => rw [hab, hrestA] at hpa; cases hpa
                      | some restA' =>
                        rw [hab, hrestA] at hpa; cases hpa
                        simp only [evalAlts]
                        by_cases hkeq : ak = key
                        · simp only [hkeq, ↓reduceIte]
                          exact ih ab known ρ₁ ρ₂ J₁ J₂ ab'
                            (by simp [Code.altsSize] at hsz; omega) hab hkn
                            (fun y hy => haAg y (by simp only [freeInAlts, hy, Bool.true_or])) hJ
                        · simp only [hkeq, ↓reduceIte]
                          exact ihA restA' hrestA
                            (fun y hy => haAg y (by simp only [freeInAlts, hy, Bool.or_true]))
                            (by simp [Code.altsSize] at hsz; omega)
              exact hAlts alts alts' hpra (fun y hy => hag y (by simp [freeInCode, hy]))
                (by simp [Code.size] at hm; omega)
    | ret a =>
      cases a with
      | lit _ | erased => simp only [projRetCode] at hpr; cases hpr
      | var z =>
        simp only [projRetCode] at hpr
        cases hlu : lookupKnown z known with
        | none => rw [hlu] at hpr; cases hpr
        | some pair =>
          obtain ⟨c', es⟩ := pair
          rw [hlu] at hpr; dsimp only at hpr
          by_cases hmatch : (c' == c && es.length == c.arity) = true
          · simp only [hmatch, ↓reduceIte] at hpr
            cases hget : es[j]? with
            | none => rw [hget] at hpr; cases hpr
            | some aj =>
              rw [hget] at hpr; cases hpr
              simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
              obtain ⟨hcEq, _⟩ := hmatch
              subst hcEq
              obtain ⟨ws, hes, hwlen, hz⟩ := hkn z c' es (lookupKnown_mem hlu)
              have hgetW : ∃ w, ws[j]? = some w ∧ aj.eval ρ₁ = some w := by
                have hlenEq : ∀ {bs : List Arg} {us : List Val}, evalArgs ρ₁ bs = some us →
                    ∀ (i : Nat) (b : Arg), bs[i]? = some b → ∃ u, us[i]? = some u ∧ b.eval ρ₁ = some u := by
                  intro bs; induction bs with
                  | nil => intro _ _ _ _ hb; simp at hb
                  | cons b0 br ihB =>
                    intro us hus i b hb
                    simp only [evalArgs] at hus
                    cases hb0 : b0.eval ρ₁ with
                    | none => simp [hb0] at hus
                    | some u0 =>
                      cases hbr : evalArgs ρ₁ br with
                      | none => simp [hb0, hbr] at hus
                      | some ur =>
                        simp only [hb0, hbr, Option.some.injEq] at hus; subst hus
                        cases i with
                        | zero => simp at hb; subst hb; exact ⟨u0, rfl, hb0⟩
                        | succ i' => exact ihB hbr i' b (by simpa using hb)
                exact hlenEq hes j aj hget
              obtain ⟨w, hwsj, haj1⟩ := hgetW
              have haj2 : aj.eval ρ₂ = some w := by
                rw [← arg_eval_agree (ρ₁ := ρ₁) (ρ₂ := ρ₂) (fun y hy => hag y (by simp [freeInCode, hy]))]
                exact haj1
              simp only [eval, Result.ofOption]
              rw [haj2]
              simp only [Arg.eval, hz]
              exact Result.Refines.ok (⟨ws, rfl, hwlen, hwsj⟩ : RetProjRel c' j (.ctor c' ws) w)
          · simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hpr; cases hpr
    | tcall g as =>
      simp only [projRetCode] at hpr
      by_cases hge : (g == orig) = true
      · simp only [hge, ↓reduceIte, Option.some.injEq] at hpr
        subst hpr
        simp only [beq_iff_eq] at hge; subst hge
        simp only [eval]
        rw [evalArgs_agree (ρ₁ := ρ₁) (ρ₂ := ρ₂) (fun y hy => hag y (by simp [freeInCode, hy]))]
        cases evalArgs ρ₂ as with
        | none => exact .stuck
        | some vs => exact hCallSelf vs
      · simp only [hge, Bool.false_eq_true, ↓reduceIte] at hpr; cases hpr
    | trap =>
      simp only [projRetCode] at hpr; cases hpr
      simp only [eval]; exact .trap

private theorem eval_addRetWorkers_id_step (P : Program) (specs : List RetSpec) (k : Nat)
    (hCallId : ∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (addRetWorkers P specs) k g vs))
    (hSmall : ∀ k', k' + 1 = k → ∀ ρ J c,
      Result.Refines Eq (eval P k' ρ J c) (eval (addRetWorkers P specs) k' ρ J c)) :
    ∀ m (code : Code) ρ J, code.size + jweight J ≤ m →
      Result.Refines Eq (eval P k ρ J code) (eval (addRetWorkers P specs) k ρ J code) := by
  let Q := addRetWorkers P specs
  intro m; induction m with
  | zero => intro code _ _ hm; have := code.size_pos; omega
  | succ m ihM =>
    intro code ρ J hm
    cases code with
    | bind x r rest =>
      cases r with
      | call g as =>
        simp only [eval]
        cases evalArgs ρ as with
        | none => exact .stuck
        | some vs =>
          apply refines_match (hCallId g vs)
          intro v _ _
          exact ihM rest (ρ.insert x v) J (by simp [Code.size] at hm; omega)
      | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
        simp only [eval, addRetWorkers_evalRhs]
        apply refines_match (Result.Refines.refl (fun _ => rfl))
        intro v _ _
        exact ihM rest (ρ.insert x v) J (by simp [Code.size] at hm; omega)
    | jp jid ps rec b rest =>
      simp only [eval]
      exact ihM rest ρ _ (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega)
    | jmp jid as =>
      simp only [eval]
      cases hl : lookupJ jid J with
      | none => exact .stuck
      | some p =>
        obtain ⟨e, restJ⟩ := p
        cases evalArgs ρ as with
        | none => exact .stuck
        | some vs =>
          by_cases hlen : vs.length = e.params.length
          · simp only [hlen, ↓reduceIte]
            cases hch : e.charged with
            | true =>
              cases k with
              | zero => exact .timeout
              | succ k0 => exact hSmall k0 rfl (bindAll e.env e.params vs) (e.after restJ) e.body
            | false =>
              have hw := lookupJ_weight jid hl
              have hwa : jweight (e.after restJ) = jweight restJ := e.jweight_after restJ
              exact ihM e.body (bindAll e.env e.params vs) (e.after restJ)
                (by simp [Code.size, JEntry.weight, hch] at hm hw ⊢; omega)
          · simp only [hlen, ↓reduceIte]; exact .stuck
    | case x alts d =>
      simp only [eval, addRetWorkers_known]
      cases ρ.get? x with
      | none => exact .stuck
      | some v =>
        dsimp only
        cases v.asCtor P.known with
        | none => exact .stuck
        | some kv =>
          obtain ⟨key, _⟩ := kv
          dsimp only
          have hA : ∀ as', Code.altsSize as' + Code.optSize d + jweight J ≤ m →
              Result.Refines Eq (evalAlts P k ρ J key as' d) (evalAlts Q k ρ J key as' d) := by
            intro as'; induction as' with
            | nil =>
              intro hsz; cases d with
              | none => simp only [evalAlts]; exact .stuck
              | some dc =>
                simp only [evalAlts]
                exact ihM dc ρ J (by simp [Code.optSize] at hsz; omega)
            | cons alt rA ihA =>
              cases alt with
              | mk ak ab =>
                intro hsz; simp only [evalAlts]
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte]
                  exact ihM ab ρ J (by simp [Code.altsSize] at hsz; omega)
                · simp only [hkeq, ↓reduceIte]
                  exact ihA (by simp [Code.altsSize] at hsz; omega)
          exact hA alts (by simp [Code.size] at hm; omega)
    | ret _ => simp only [eval]; exact Result.Refines.refl (fun _ => rfl)
    | tcall g as =>
      simp only [eval]
      cases evalArgs ρ as with
      | none => exact .stuck
      | some vs => exact hCallId g vs
    | trap => simp only [eval]; exact .trap

private theorem addRetWorkers_ind (P : Program) (specs : List RetSpec)
    (hok : retSpecsOk P specs = true) :
    ∀ k : Nat,
      (∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (addRetWorkers P specs) k g vs)) ∧
      (∀ ρ J c, Result.Refines Eq (eval P k ρ J c) (eval (addRetWorkers P specs) k ρ J c)) ∧
      (∀ s ∈ specs, ∀ vs,
        RetProjRefines s.ctor s.fieldIdx (evalCall P k s.orig vs)
          (evalCall (addRetWorkers P specs) k s.worker vs)) ∧
      (∀ s ∈ specs, ∀ known ρ₁ ρ₂ J₁ J₂ body body',
        projRetCode s.orig s.worker s.ctor s.fieldIdx known body = some body' →
        KnownOk known ρ₁ →
        (∀ y, freeInCode y body' = true → ρ₁.get? y = ρ₂.get? y) →
        Forall2 (ProjRetJRel s.orig s.worker s.ctor s.fieldIdx) J₁ J₂ →
        RetProjRefines s.ctor s.fieldIdx (eval P k ρ₁ J₁ body)
          (eval (addRetWorkers P specs) k ρ₂ J₂ body')) := by
  let Q := addRetWorkers P specs
  intro k; induction k with
  | zero =>
    have hId0 : ∀ g vs, Result.Refines Eq (evalCall P 0 g vs) (evalCall Q 0 g vs) := by
      intro g vs; simp only [evalCall]
      cases hfd : P.fun? g with
      | none => exact .stuck
      | some fd =>
        rw [addRetWorkers_fun?_orig hok hfd]
        by_cases hlen : vs.length = fd.params.length <;> simp [hlen]
        · exact .timeout
        · exact .stuck
    have hEval0 : ∀ ρ J c, Result.Refines Eq (eval P 0 ρ J c) (eval Q 0 ρ J c) :=
      fun ρ J c => eval_addRetWorkers_id_step P specs 0 hId0 (fun _ h => nomatch h)
        (c.size + jweight J) c ρ J (Nat.le_refl _)
    have hW0 : ∀ s ∈ specs, ∀ vs,
        RetProjRefines s.ctor s.fieldIdx (evalCall P 0 s.orig vs) (evalCall Q 0 s.worker vs) := by
      intro s hs vs
      obtain ⟨_, _, _, _, _, fd, body', hfd, hpr⟩ := retSpecsOk_mem hok hs
      simp only [Q, evalCall, hfd, addRetWorkers_fun?_worker hok hs hfd hpr]
      by_cases hlen : vs.length = fd.params.length <;> simp [hlen]
      · exact .timeout
      · exact .stuck
    exact ⟨hId0, hEval0, hW0, fun s hs known ρ₁ ρ₂ J₁ J₂ body body' hpr hkn hag hJ =>
      eval_projRetCode_step P Q s.orig s.worker s.ctor s.fieldIdx 0 rfl
        (addRetWorkers_evalRhs P specs) hId0 (hW0 s hs) (fun _ h => nomatch h)
        (body.size + jweight J₁) body known ρ₁ ρ₂ J₁ J₂ body' (Nat.le_refl _) hpr hkn hag hJ⟩
  | succ k0 ih =>
    have hIdS : ∀ g vs, Result.Refines Eq (evalCall P (k0 + 1) g vs) (evalCall Q (k0 + 1) g vs) := by
      intro g vs; simp only [evalCall]
      cases hfd : P.fun? g with
      | none => exact .stuck
      | some fd =>
        rw [addRetWorkers_fun?_orig hok hfd]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]; exact ih.2.1 _ [] fd.body
        · simp only [hlen, ↓reduceIte]; exact .stuck
    have hEvalS : ∀ ρ J c, Result.Refines Eq (eval P (k0 + 1) ρ J c) (eval Q (k0 + 1) ρ J c) :=
      fun ρ J c => eval_addRetWorkers_id_step P specs (k0 + 1) hIdS
        (fun k' hk => by cases hk; exact ih.2.1) (c.size + jweight J) c ρ J (Nat.le_refl _)
    have hWS : ∀ s ∈ specs, ∀ vs,
        RetProjRefines s.ctor s.fieldIdx (evalCall P (k0 + 1) s.orig vs)
          (evalCall Q (k0 + 1) s.worker vs) := by
      intro s hs vs
      obtain ⟨_, _, _, _, _, fd, body', hfd, hpr⟩ := retSpecsOk_mem hok hs
      simp only [Q, evalCall, hfd, addRetWorkers_fun?_worker hok hs hfd hpr]
      by_cases hlen : vs.length = fd.params.length
      · simp only [hlen, ↓reduceIte]
        exact ih.2.2.2 s hs [] _ _ [] [] fd.body body' hpr (fun _ _ _ h => nomatch h)
          (fun _ _ => rfl) .nil
      · simp only [hlen, ↓reduceIte]; exact .stuck
    exact ⟨hIdS, hEvalS, hWS, fun s hs known ρ₁ ρ₂ J₁ J₂ body body' hpr hkn hag hJ =>
      eval_projRetCode_step P Q s.orig s.worker s.ctor s.fieldIdx (k0 + 1) rfl
        (addRetWorkers_evalRhs P specs) hIdS (hWS s hs)
        (fun k' hk => by cases hk; exact ih.2.2.2 s hs)
        (body.size + jweight J₁) body known ρ₁ ρ₂ J₁ J₂ body' (Nat.le_refl _) hpr hkn hag hJ⟩

/-! ### Standalone projection replacement (`replaceProjWithArg`) on a fixed program `R` -/

private def EnvProjRel (x : Var) (c : CtorInfo) (j : Nat) (ρ₁ ρ₂ : Env) : Prop :=
  ∃ vs w, ρ₁.get? x = some (.ctor c vs) ∧ vs.length = c.arity ∧ vs[j]? = some w ∧
    ρ₂.get? x = some w ∧ ∀ y, y ≠ x → ρ₁.get? y = ρ₂.get? y

private structure ReplaceProjJRel (x : Var) (c : CtorInfo) (j : Nat)
    (e₁ e₂ : JEntry) : Prop where
  id_eq : e₁.id = e₂.id
  charged_eq : e₁.charged = e₂.charged
  params_eq : e₁.params = e₂.params
  isRec_eq : e₁.isRec = e₂.isRec
  rel : ((∀ y, e₁.env.get? y = e₂.env.get? y) ∧ e₁.body = e₂.body) ∨
        (EnvProjRel x c j e₁.env e₂.env ∧
          (if e₁.params.contains x then e₁.body = e₂.body
           else onlyProjUse x c.key j e₁.body = true ∧
             e₂.body = replaceProjWithArg x c.key j e₁.body))

private theorem replaceProjJRel_lookup {x : Var} {c : CtorInfo} {j : Nat} (jid : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 (ReplaceProjJRel x c j) J₁ J₂ →
      match lookupJ jid J₁, lookupJ jid J₂ with
      | none, none => True
      | some (e₁, r₁), some (e₂, r₂) =>
          ReplaceProjJRel x c j e₁ e₂ ∧ Forall2 (ReplaceProjJRel x c j) r₁ r₂
      | _, _ => False
  | [], [], .nil => trivial
  | e₁ :: r₁, e₂ :: r₂, .cons he hr => by
    simp only [lookupJ, he.id_eq]
    by_cases h : e₂.id = jid
    · simp only [h, ↓reduceIte]; exact ⟨he, hr⟩
    · simp only [h, ↓reduceIte]; exact replaceProjJRel_lookup jid hr

private theorem replaceProjJRel_after {x : Var} {c : CtorInfo} {j : Nat}
    {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : ReplaceProjJRel x c j e₁ e₂) (hr : Forall2 (ReplaceProjJRel x c j) r₁ r₂) :
    Forall2 (ReplaceProjJRel x c j) (e₁.after r₁) (e₂.after r₂) := by
  unfold JEntry.after
  rw [he.isRec_eq]
  cases e₂.isRec with
  | true => exact .cons ⟨he.id_eq, rfl, he.params_eq, rfl, he.rel⟩ hr
  | false => exact hr

private theorem bindAll_envEq :
    ∀ {ps : List Var} {vs : List Val} {ρ₁ ρ₂ : Env},
      (∀ y, ρ₁.get? y = ρ₂.get? y) → ∀ y, (bindAll ρ₁ ps vs).get? y = (bindAll ρ₂ ps vs).get? y
  | [], _, _, _, he, y => he y
  | _ :: _, [], _, _, he, y => he y
  | p :: ps, v :: vs, ρ₁, ρ₂, he, y => by
    simp only [bindAll]
    exact bindAll_envEq (fun z => by
      by_cases hzp : z = p
      · subst hzp; rw [nm_get?_insert_self, nm_get?_insert_self]
      · rw [nm_get?_insert_ne hzp, nm_get?_insert_ne hzp]; exact he z) y

private theorem envProjRel_insert_eq {x : Var} {c : CtorInfo} {j : Nat} {ρ₁ ρ₂ : Env} (v : Val)
    (h : EnvProjRel x c j ρ₁ ρ₂) : ∀ y, (ρ₁.insert x v).get? y = (ρ₂.insert x v).get? y := by
  obtain ⟨_, _, _, _, _, _, hne⟩ := h
  intro y
  by_cases hyx : y = x
  · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
  · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]; exact hne y hyx

private theorem envProjRel_insert_ne {x y : Var} {c : CtorInfo} {j : Nat} {ρ₁ ρ₂ : Env} (v : Val)
    (hyx : y ≠ x) (h : EnvProjRel x c j ρ₁ ρ₂) :
    EnvProjRel x c j (ρ₁.insert y v) (ρ₂.insert y v) := by
  obtain ⟨vs, w, hx1, hlen, hget, hx2, hne⟩ := h
  refine ⟨vs, w, by rw [nm_get?_insert_ne (Ne.symm hyx)]; exact hx1, hlen, hget,
    by rw [nm_get?_insert_ne (Ne.symm hyx)]; exact hx2, fun z hzx => ?_⟩
  by_cases hzy : z = y
  · subst hzy; rw [nm_get?_insert_self, nm_get?_insert_self]
  · rw [nm_get?_insert_ne hzy, nm_get?_insert_ne hzy]; exact hne z hzx

private theorem envProjRel_bindAll {x : Var} {c : CtorInfo} {j : Nat} :
    ∀ {ps : List Var} {vs : List Val} {ρ₁ ρ₂ : Env},
      vs.length = ps.length → EnvProjRel x c j ρ₁ ρ₂ →
      (ps.contains x = true → ∀ y, (bindAll ρ₁ ps vs).get? y = (bindAll ρ₂ ps vs).get? y) ∧
      (ps.contains x = false → EnvProjRel x c j (bindAll ρ₁ ps vs) (bindAll ρ₂ ps vs))
  | [], [], _, _, _, hrel => ⟨fun h => by simp at h, fun _ => hrel⟩
  | p :: ps, v :: vs, ρ₁, ρ₂, hlen, hrel => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    by_cases hpx : p = x
    · subst hpx
      exact ⟨fun _ => by simp only [bindAll]; exact bindAll_envEq (envProjRel_insert_eq v hrel),
             fun h => by simp at h⟩
    · have hrel' := envProjRel_insert_ne v hpx hrel
      have ⟨ht, hf⟩ := envProjRel_bindAll hlen hrel'
      have hne : (x == p) = false := beq_false_of_ne (Ne.symm hpx)
      exact ⟨fun hc => by
               simp only [bindAll]
               simp only [List.contains_cons, hne, Bool.false_or] at hc
               exact ht hc,
             fun hc => by
               simp only [bindAll]
               simp only [List.contains_cons, hne, Bool.false_or] at hc
               exact hf hc⟩

private theorem envProjRel_agree_not_x {x : Var} {c : CtorInfo} {j : Nat} {ρ₁ ρ₂ : Env}
    (h : EnvProjRel x c j ρ₁ ρ₂) {y : Var} (hy : y ≠ x) : ρ₁.get? y = ρ₂.get? y := by
  obtain ⟨_, _, _, _, _, _, hne⟩ := h
  exact hne y hy

private theorem eval_replaceProj_step (R : Program) (x : Var) (c : CtorInfo) (j : Nat) (k : Nat)
    (hSmallEq : ∀ k', k' + 1 = k → ∀ ρ₁ ρ₂ J₁ J₂ code,
      (∀ y, ρ₁.get? y = ρ₂.get? y) →
      Forall2 (ReplaceProjJRel x c j) J₁ J₂ →
      eval R k' ρ₁ J₁ code = eval R k' ρ₂ J₂ code)
    (hSmallProj : ∀ k', k' + 1 = k → ∀ ρ₁ ρ₂ J₁ J₂ code,
      EnvProjRel x c j ρ₁ ρ₂ →
      onlyProjUse x c.key j code = true →
      Forall2 (ReplaceProjJRel x c j) J₁ J₂ →
      eval R k' ρ₁ J₁ code = eval R k' ρ₂ J₂ (replaceProjWithArg x c.key j code)) :
    ∀ m (code : Code) ρ₁ ρ₂ J₁ J₂, code.size + jweight J₁ ≤ m →
      ((∀ y, ρ₁.get? y = ρ₂.get? y) → Forall2 (ReplaceProjJRel x c j) J₁ J₂ →
        eval R k ρ₁ J₁ code = eval R k ρ₂ J₂ code) ∧
      (EnvProjRel x c j ρ₁ ρ₂ → onlyProjUse x c.key j code = true →
        Forall2 (ReplaceProjJRel x c j) J₁ J₂ →
        eval R k ρ₁ J₁ code = eval R k ρ₂ J₂ (replaceProjWithArg x c.key j code)) := by
  intro m; induction m with
  | zero => intro code _ _ _ _ hm; have := code.size_pos; omega
  | succ m ihM =>
    intro code ρ₁ ρ₂ J₁ J₂ hm
    have hJump : ∀ jid as,
        evalArgs ρ₁ as = evalArgs ρ₂ as →
        Forall2 (ReplaceProjJRel x c j) J₁ J₂ →
        Code.size (.jmp jid as) + jweight J₁ ≤ m + 1 →
        eval R k ρ₁ J₁ (.jmp jid as) = eval R k ρ₂ J₂ (.jmp jid as) := by
      intro jid as hargsEq hJ hmj
      simp only [eval, hargsEq]
      have hlu := replaceProjJRel_lookup jid hJ
      cases hl1 : lookupJ jid J₁ with
      | none =>
        rw [hl1] at hlu
        cases hl2 : lookupJ jid J₂ with
        | none => rfl
        | some _ => rw [hl2] at hlu; exact False.elim hlu
      | some p1 =>
        obtain ⟨e₁, r₁⟩ := p1
        rw [hl1] at hlu
        cases hl2 : lookupJ jid J₂ with
        | none => rw [hl2] at hlu; exact False.elim hlu
        | some p2 =>
          obtain ⟨e₂, r₂⟩ := p2
          rw [hl2] at hlu
          obtain ⟨hje, hr⟩ := hlu
          cases evalArgs ρ₂ as with
          | none => rfl
          | some vs =>
            dsimp only
            simp only [hje.params_eq, hje.charged_eq]
            by_cases hlen : vs.length = e₂.params.length
            · simp only [hlen, ↓reduceIte]
              have hlen1 : vs.length = e₁.params.length := hlen.trans (congrArg List.length hje.params_eq.symm)
              cases hch : e₂.charged with
              | true =>
                cases k with
                | zero => rfl
                | succ k0 =>
                  rw [← hje.params_eq]
                  rcases hje.rel with ⟨henv, hbody⟩ | ⟨hprel, hcond⟩
                  · rw [← hbody]
                    exact hSmallEq k0 rfl _ _ _ _ _ (bindAll_envEq henv) (replaceProjJRel_after hje hr)
                  · cases hcon : e₁.params.contains x with
                    | true =>
                      simp only [hcon, ↓reduceIte] at hcond
                      rw [← hcond]
                      exact hSmallEq k0 rfl _ _ _ _ _ ((envProjRel_bindAll hlen1 hprel).1 hcon)
                        (replaceProjJRel_after hje hr)
                    | false =>
                      simp only [hcon, Bool.false_eq_true, ↓reduceIte] at hcond
                      rw [hcond.2]
                      exact hSmallProj k0 rfl _ _ _ _ _ ((envProjRel_bindAll hlen1 hprel).2 hcon)
                        hcond.1 (replaceProjJRel_after hje hr)
              | false =>
                have hch1 : e₁.charged = false := hje.charged_eq.trans hch
                have hw := lookupJ_weight jid hl1
                have hwa : jweight (e₁.after r₁) = jweight r₁ := e₁.jweight_after r₁
                have hsz : e₁.body.size + jweight (e₁.after r₁) ≤ m := by
                  simp [Code.size, JEntry.weight, hch1] at hmj hw ⊢; omega
                rw [← hje.params_eq]
                rcases hje.rel with ⟨henv, hbody⟩ | ⟨hprel, hcond⟩
                · rw [← hbody]
                  exact (ihM e₁.body _ _ (e₁.after r₁) (e₂.after r₂) hsz).1
                    (bindAll_envEq henv) (replaceProjJRel_after hje hr)
                · cases hcon : e₁.params.contains x with
                  | true =>
                    simp only [hcon, ↓reduceIte] at hcond
                    rw [← hcond]
                    exact (ihM e₁.body _ _ (e₁.after r₁) (e₂.after r₂) hsz).1
                      ((envProjRel_bindAll hlen1 hprel).1 hcon) (replaceProjJRel_after hje hr)
                  | false =>
                    simp only [hcon, Bool.false_eq_true, ↓reduceIte] at hcond
                    rw [hcond.2]
                    exact (ihM e₁.body _ _ (e₁.after r₁) (e₂.after r₂) hsz).2
                      ((envProjRel_bindAll hlen1 hprel).2 hcon) hcond.1
                      (replaceProjJRel_after hje hr)
            · simp only [hlen, ↓reduceIte]
    constructor
    · intro heq hJ
      cases code with
      | bind y r rest =>
        cases r with
        | call g as =>
          simp only [eval, evalArgs_agree (fun z _ => heq z)]
          cases evalArgs ρ₂ as with
          | none => rfl
          | some vs =>
            dsimp only
            cases evalCall R k g vs with
            | ok v =>
              exact (ihM rest (ρ₁.insert y v) (ρ₂.insert y v) J₁ J₂
                (by simp [Code.size] at hm; omega)).1
                (fun z => by
                  by_cases hzy : z = y
                  · subst hzy; rw [nm_get?_insert_self, nm_get?_insert_self]
                  · rw [nm_get?_insert_ne hzy, nm_get?_insert_ne hzy]; exact heq z) hJ
            | timeout | resource _ | trap | stuck => rfl
        | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
          simp only [eval, evalRhs_agree (fun z _ => heq z)]
          cases evalRhs R ρ₂ _ with
          | ok v =>
            exact (ihM rest (ρ₁.insert y v) (ρ₂.insert y v) J₁ J₂
              (by simp [Code.size] at hm; omega)).1
              (fun z => by
                by_cases hzy : z = y
                · subst hzy; rw [nm_get?_insert_self, nm_get?_insert_self]
                · rw [nm_get?_insert_ne hzy, nm_get?_insert_ne hzy]; exact heq z) hJ
          | timeout | resource _ | trap | stuck => rfl
      | jp jid ps rec b rest =>
        simp only [eval]
        have hje : ReplaceProjJRel x c j
            { id := jid, charged := false, env := ρ₁, params := ps, body := b, isRec := rec }
            { id := jid, charged := false, env := ρ₂, params := ps, body := b, isRec := rec } :=
          ⟨rfl, rfl, rfl, rfl, .inl ⟨heq, rfl⟩⟩
        exact (ihM rest ρ₁ ρ₂ _ _ (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega)).1
          heq (.cons hje hJ)
      | jmp jid as =>
        exact hJump jid as (evalArgs_agree (fun z _ => heq z)) hJ hm
      | case s alts d =>
        simp only [eval, heq s]
        cases ρ₂.get? s with
        | none => rfl
        | some v =>
          dsimp only
          cases v.asCtor R.known with
          | none => rfl
          | some kv =>
            obtain ⟨key, _⟩ := kv
            dsimp only
            have hA : ∀ as', Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
                evalAlts R k ρ₁ J₁ key as' d = evalAlts R k ρ₂ J₂ key as' d := by
              intro as'; induction as' with
              | nil =>
                intro hsz; cases d with
                | none => simp only [evalAlts]
                | some dc =>
                  simp only [evalAlts]
                  exact (ihM dc ρ₁ ρ₂ J₁ J₂ (by simp [Code.optSize] at hsz; omega)).1 heq hJ
              | cons alt rA ihA =>
                cases alt with
                | mk ak ab =>
                  intro hsz; simp only [evalAlts]
                  by_cases hkeq : ak = key
                  · simp only [hkeq, ↓reduceIte]
                    exact (ihM ab ρ₁ ρ₂ J₁ J₂ (by simp [Code.altsSize] at hsz; omega)).1 heq hJ
                  · simp only [hkeq, ↓reduceIte]
                    exact ihA (by simp [Code.altsSize] at hsz; omega)
            exact hA alts (by simp [Code.size] at hm; omega)
      | ret a => simp only [eval]; rw [arg_eval_agree (ρ₁ := ρ₁) (ρ₂ := ρ₂) (fun z _ => heq z)]
      | tcall g as => simp only [eval]; rw [evalArgs_agree (ρ₁ := ρ₁) (ρ₂ := ρ₂) (fun z _ => heq z)]
      | trap => simp only [eval]
    · intro hrel huse hJ
      cases code with
      | bind y r rest =>
        cases r with
        | proj z ck i =>
          simp only [onlyProjUse, Bool.and_eq_true] at huse
          simp only [replaceProjWithArg]
          have hrEq : evalRhs R ρ₁ (.proj z ck i) =
              evalRhs R ρ₂ (if (z == x && ck == c.key && i == j) = true then .arg (.var x) else .proj z ck i) := by
            by_cases hzx : z = x
            · subst hzx
              have huse1 := huse.1
              simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at huse1
              obtain ⟨rfl, rfl⟩ := huse1
              simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
              obtain ⟨vs, w, hx1, _, hget, hx2, _⟩ := hrel
              simp only [evalRhs, hx1, Val.asCtor, ↓reduceIte, Result.ofOption, Arg.eval, hx2, hget]
            · have hbf : (z == x) = false := beq_false_of_ne hzx
              simp only [hbf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              simp only [evalRhs, envProjRel_agree_not_x hrel hzx]
          have hEvalBind :
              eval R k ρ₂ J₂ (.bind y (if (z == x && ck == c.key && i == j) = true then .arg (.var x) else .proj z ck i)
                (if (y == x) = true then rest else replaceProjWithArg x c.key j rest)) =
              match evalRhs R ρ₂ (if (z == x && ck == c.key && i == j) = true then .arg (.var x) else .proj z ck i) with
              | .ok v => eval R k (ρ₂.insert y v) J₂ (if (y == x) = true then rest else replaceProjWithArg x c.key j rest)
              | .timeout => .timeout
              | .resource e => .resource e
              | .trap => .trap
              | .stuck => .stuck := by
            by_cases hc : (z == x && ck == c.key && i == j) = true
            · simp only [hc, ↓reduceIte, eval]
              rfl
            · simp only [hc, Bool.false_eq_true, ↓reduceIte, eval]
              rfl
          rw [hEvalBind]; simp only [eval, hrEq]
          cases evalRhs R ρ₂ (if (z == x && ck == c.key && i == j) = true then .arg (.var x) else .proj z ck i) with
          | ok v =>
            by_cases hyx : y = x
            · subst hyx
              simp only [beq_self_eq_true, ↓reduceIte]
              exact (ihM rest (ρ₁.insert y v) (ρ₂.insert y v) J₁ J₂
                (by simp [Code.size] at hm; omega)).1 (envProjRel_insert_eq v hrel) hJ
            · have hbf : (y == x) = false := beq_false_of_ne hyx
              simp only [hbf, Bool.false_eq_true, ↓reduceIte] at huse ⊢
              exact (ihM rest (ρ₁.insert y v) (ρ₂.insert y v) J₁ J₂
                (by simp [Code.size] at hm; omega)).2 (envProjRel_insert_ne v hyx hrel) huse.2 hJ
          | timeout | resource _ | trap | stuck => rfl
        | call g as =>
          simp only [onlyProjUse, rhsHas, Bool.and_eq_true, Bool.not_eq_true'] at huse
          simp only [replaceProjWithArg, eval]
          have hargsEq : evalArgs ρ₁ as = evalArgs ρ₂ as := evalArgs_agree fun z hz =>
            envProjRel_agree_not_x hrel (fun h => by subst h; rw [hz] at huse; cases huse.1)
          rw [hargsEq]
          cases evalArgs ρ₂ as with
          | none => rfl
          | some vs =>
            dsimp only
            cases evalCall R k g vs with
            | ok v =>
              by_cases hyx : y = x
              · subst hyx
                simp only [beq_self_eq_true, ↓reduceIte]
                exact (ihM rest (ρ₁.insert y v) (ρ₂.insert y v) J₁ J₂
                  (by simp [Code.size] at hm; omega)).1 (envProjRel_insert_eq v hrel) hJ
              · have hbf : (y == x) = false := beq_false_of_ne hyx
                simp only [hbf, Bool.false_eq_true, ↓reduceIte] at huse ⊢
                exact (ihM rest (ρ₁.insert y v) (ρ₂.insert y v) J₁ J₂
                  (by simp [Code.size] at hm; omega)).2 (envProjRel_insert_ne v hyx hrel) huse.2 hJ
            | timeout | resource _ | trap | stuck => rfl
        | arg _ | ctor _ _ | prim _ _ =>
          simp only [onlyProjUse, Bool.and_eq_true, Bool.not_eq_true'] at huse
          simp only [replaceProjWithArg, eval]
          have hrEq : evalRhs R ρ₁ _ = evalRhs R ρ₂ _ := evalRhs_agree fun z hz =>
            envProjRel_agree_not_x hrel (fun h => by subst h; rw [hz] at huse; cases huse.1)
          rw [hrEq]
          cases evalRhs R ρ₂ _ with
          | ok v =>
            by_cases hyx : y = x
            · subst hyx
              simp only [beq_self_eq_true, ↓reduceIte]
              exact (ihM rest (ρ₁.insert y v) (ρ₂.insert y v) J₁ J₂
                (by simp [Code.size] at hm; omega)).1 (envProjRel_insert_eq v hrel) hJ
            · have hbf : (y == x) = false := beq_false_of_ne hyx
              simp only [hbf, Bool.false_eq_true, ↓reduceIte] at huse ⊢
              exact (ihM rest (ρ₁.insert y v) (ρ₂.insert y v) J₁ J₂
                (by simp [Code.size] at hm; omega)).2 (envProjRel_insert_ne v hyx hrel) huse.2 hJ
          | timeout | resource _ | trap | stuck => rfl
      | jp jid ps rec b rest =>
        simp only [onlyProjUse, Bool.and_eq_true] at huse
        simp only [replaceProjWithArg, eval]
        have hje : ReplaceProjJRel x c j
            { id := jid, charged := false, env := ρ₁, params := ps, body := b, isRec := rec }
            { id := jid, charged := false, env := ρ₂, params := ps,
              body := if ps.contains x then b else replaceProjWithArg x c.key j b, isRec := rec } := by
          refine ⟨rfl, rfl, rfl, rfl, .inr ⟨hrel, ?_⟩⟩
          cases hcon : ps.contains x with
          | true => simp
          | false =>
            simp only [hcon, Bool.false_eq_true, ↓reduceIte] at huse
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨huse.1, trivial⟩
        exact (ihM rest ρ₁ ρ₂ _ _ (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega)).2
          hrel huse.2 (.cons hje hJ)
      | jmp jid as =>
        simp only [onlyProjUse, Bool.not_eq_true'] at huse
        simp only [replaceProjWithArg]
        exact hJump jid as (evalArgs_agree fun z hz =>
          envProjRel_agree_not_x hrel (fun h => by subst h; rw [hz] at huse; cases huse)) hJ hm
      | case s alts d =>
        simp only [onlyProjUse, Bool.and_eq_true, bne_iff_ne] at huse
        simp only [replaceProjWithArg, eval]
        rw [envProjRel_agree_not_x hrel huse.1.1]
        cases ρ₂.get? s with
        | none => rfl
        | some v =>
          dsimp only
          cases v.asCtor R.known with
          | none => rfl
          | some kv =>
            obtain ⟨key, _⟩ := kv
            dsimp only
            have hA : ∀ as', onlyProjUseAlts x c.key j as' = true →
                Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
                evalAlts R k ρ₁ J₁ key as' d =
                  evalAlts R k ρ₂ J₂ key (replaceProjAlts x c.key j as') (replaceProjOpt x c.key j d) := by
              intro as'; induction as' with
              | nil =>
                intro _ hsz; cases d with
                | none => simp only [replaceProjAlts, replaceProjOpt, evalAlts]
                | some dc =>
                  simp only [replaceProjAlts, replaceProjOpt, evalAlts]
                  exact (ihM dc ρ₁ ρ₂ J₁ J₂ (by simp [Code.optSize] at hsz; omega)).2 hrel huse.2 hJ
              | cons alt rA ihA =>
                cases alt with
                | mk ak ab =>
                  intro ha hsz
                  simp only [onlyProjUseAlts, Bool.and_eq_true] at ha
                  simp only [replaceProjAlts, evalAlts]
                  by_cases hkeq : ak = key
                  · simp only [hkeq, ↓reduceIte]
                    exact (ihM ab ρ₁ ρ₂ J₁ J₂ (by simp [Code.altsSize] at hsz; omega)).2 hrel ha.1 hJ
                  · simp only [hkeq, ↓reduceIte]
                    exact ihA ha.2 (by simp [Code.altsSize] at hsz; omega)
            exact hA alts huse.1.2 (by simp [Code.size] at hm; omega)
      | ret a =>
        simp only [onlyProjUse, Bool.not_eq_true'] at huse
        simp only [replaceProjWithArg, eval]
        rw [arg_eval_agree (ρ₁ := ρ₁) (ρ₂ := ρ₂) fun z hz => envProjRel_agree_not_x hrel (fun h => by subst h; rw [hz] at huse; cases huse)]
      | tcall g as =>
        simp only [onlyProjUse, Bool.not_eq_true'] at huse
        simp only [replaceProjWithArg, eval]
        rw [evalArgs_agree (ρ₁ := ρ₁) (ρ₂ := ρ₂) fun z hz => envProjRel_agree_not_x hrel (fun h => by subst h; rw [hz] at huse; cases huse)]
      | trap => simp only [replaceProjWithArg, eval]

private theorem eval_replaceProj_ind (R : Program) (x : Var) (c : CtorInfo) (j : Nat) :
    ∀ k : Nat,
      (∀ ρ₁ ρ₂ J₁ J₂ code,
        (∀ y, ρ₁.get? y = ρ₂.get? y) →
        Forall2 (ReplaceProjJRel x c j) J₁ J₂ →
        eval R k ρ₁ J₁ code = eval R k ρ₂ J₂ code) ∧
      (∀ ρ₁ ρ₂ J₁ J₂ code,
        EnvProjRel x c j ρ₁ ρ₂ →
        onlyProjUse x c.key j code = true →
        Forall2 (ReplaceProjJRel x c j) J₁ J₂ →
        eval R k ρ₁ J₁ code = eval R k ρ₂ J₂ (replaceProjWithArg x c.key j code)) := by
  intro k; induction k with
  | zero =>
    exact ⟨fun ρ₁ ρ₂ J₁ J₂ code heq hJ =>
        (eval_replaceProj_step R x c j 0 (fun _ h => nomatch h) (fun _ h => nomatch h)
          (code.size + jweight J₁) code ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _)).1 heq hJ,
      fun ρ₁ ρ₂ J₁ J₂ code hrel huse hJ =>
        (eval_replaceProj_step R x c j 0 (fun _ h => nomatch h) (fun _ h => nomatch h)
          (code.size + jweight J₁) code ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _)).2 hrel huse hJ⟩
  | succ k0 ih =>
    exact ⟨fun ρ₁ ρ₂ J₁ J₂ code heq hJ =>
        (eval_replaceProj_step R x c j (k0 + 1) (fun k' hk => by cases hk; exact ih.1)
          (fun k' hk => by cases hk; exact ih.2)
          (code.size + jweight J₁) code ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _)).1 heq hJ,
      fun ρ₁ ρ₂ J₁ J₂ code hrel huse hJ =>
        (eval_replaceProj_step R x c j (k0 + 1) (fun k' hk => by cases hk; exact ih.1)
          (fun k' hk => by cases hk; exact ih.2)
          (code.size + jweight J₁) code ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _)).2 hrel huse hJ⟩

private theorem replaceProjJRel_refl {x : Var} {c : CtorInfo} {j : Nat} :
    ∀ J : List JEntry, Forall2 (ReplaceProjJRel x c j) J J
  | [] => .nil
  | _ :: r => .cons ⟨rfl, rfl, rfl, rfl, .inl ⟨fun _ => rfl, rfl⟩⟩ (replaceProjJRel_refl r)

/-! ### Call-site rewriting for return-projection workers (`rewriteRetCalls`) -/

private structure RewriteRetJRel (specs : List RetSpec) (e₁ e₂ : JEntry) : Prop where
  id_eq : e₁.id = e₂.id
  charged_eq : e₁.charged = e₂.charged
  params_eq : e₁.params = e₂.params
  isRec_eq : e₁.isRec = e₂.isRec
  env_eq : e₁.env = e₂.env
  body_eq : e₂.body = rewriteRetCalls specs e₁.body

private theorem rewriteRetJRel_lookup {specs : List RetSpec} (jid : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 (RewriteRetJRel specs) J₁ J₂ →
      match lookupJ jid J₁, lookupJ jid J₂ with
      | none, none => True
      | some (e₁, r₁), some (e₂, r₂) =>
          RewriteRetJRel specs e₁ e₂ ∧ Forall2 (RewriteRetJRel specs) r₁ r₂
      | _, _ => False
  | [], [], .nil => trivial
  | e₁ :: r₁, e₂ :: r₂, .cons he hr => by
    simp only [lookupJ, he.id_eq]
    by_cases h : e₂.id = jid
    · simp only [h, ↓reduceIte]; exact ⟨he, hr⟩
    · simp only [h, ↓reduceIte]; exact rewriteRetJRel_lookup jid hr

private theorem rewriteRetJRel_after {specs : List RetSpec}
    {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : RewriteRetJRel specs e₁ e₂) (hr : Forall2 (RewriteRetJRel specs) r₁ r₂) :
    Forall2 (RewriteRetJRel specs) (e₁.after r₁) (e₂.after r₂) := by
  unfold JEntry.after
  rw [he.isRec_eq]
  cases e₂.isRec with
  | true => exact .cons ⟨he.id_eq, rfl, he.params_eq, rfl, he.env_eq, he.body_eq⟩ hr
  | false => exact hr

private theorem eval_rewriteRetCalls_step (Q : Program) (specs : List RetSpec) (k : Nat)
    (hCallId : ∀ g vs, Result.Refines Eq (evalCall Q k g vs) (evalCall (rewriteRetProgram Q specs) k g vs))
    (hCallWorker : ∀ s ∈ specs, ∀ vs,
      RetProjRefines s.ctor s.fieldIdx (evalCall Q k s.orig vs)
        (evalCall (rewriteRetProgram Q specs) k s.worker vs))
    (hSmall : ∀ k', k' + 1 = k → ∀ ρ J₁ J₂ code,
      Forall2 (RewriteRetJRel specs) J₁ J₂ →
      Result.Refines Eq (eval Q k' ρ J₁ code)
        (eval (rewriteRetProgram Q specs) k' ρ J₂ (rewriteRetCalls specs code))) :
    ∀ m (code : Code) ρ J₁ J₂, code.size + jweight J₁ ≤ m →
      Forall2 (RewriteRetJRel specs) J₁ J₂ →
      Result.Refines Eq (eval Q k ρ J₁ code)
        (eval (rewriteRetProgram Q specs) k ρ J₂ (rewriteRetCalls specs code)) := by
  let R := rewriteRetProgram Q specs
  intro m; induction m with
  | zero => intro code _ _ _ hm; have := code.size_pos; omega
  | succ m ih =>
    intro code ρ J₁ J₂ hm hJ
    cases code with
    | bind x r rest =>
      cases r with
      | call g as =>
        simp only [rewriteRetCalls]
        cases hfs : findRetSpec specs g with
        | none =>
          simp only [eval]
          cases evalArgs ρ as with
          | none => exact .stuck
          | some vs =>
            apply refines_match (hCallId g vs)
            intro v _ _
            exact ih rest (ρ.insert x v) J₁ J₂ (by simp [Code.size] at hm; omega) hJ
        | some s =>
          have ⟨hsMem, hsOrig⟩ := findRetSpec_mem hfs
          by_cases huse : onlyProjUse x s.ctor.key s.fieldIdx (rewriteRetCalls specs rest) = true
          · simp only [huse, ↓reduceIte, eval]
            cases evalArgs ρ as with
            | none => exact .stuck
            | some vs =>
              dsimp only
              have hw := hCallWorker s hsMem vs
              rw [hsOrig] at hw
              generalize hq : evalCall Q k g vs = r1 at hw ⊢
              generalize hr : evalCall R k s.worker vs = r2 at hw ⊢
              cases hw with
              | stuck => exact .stuck
              | timeout => exact .timeout
              | trap => exact .trap
              | resource e => exact .resource e
              | ok hrelW =>
                obtain ⟨vs', rfl, hlen, hget⟩ := hrelW
                dsimp only
                have hbody := ih rest (ρ.insert x (.ctor s.ctor vs')) J₁ J₂
                  (by simp [Code.size] at hm; omega) hJ
                have hprojEq := (eval_replaceProj_ind R x s.ctor s.fieldIdx k).2
                  (ρ.insert x (.ctor s.ctor vs')) (ρ.insert x _) J₂ J₂
                  (rewriteRetCalls specs rest)
                  ⟨vs', _, nm_get?_insert_self _ _ _, hlen, hget, nm_get?_insert_self _ _ _,
                    fun y hy => by rw [nm_get?_insert_ne hy, nm_get?_insert_ne hy]⟩
                  huse (replaceProjJRel_refl J₂)
                rw [← hprojEq]
                exact hbody
          · simp only [huse, Bool.false_eq_true, ↓reduceIte, eval]
            cases evalArgs ρ as with
            | none => exact .stuck
            | some vs =>
              apply refines_match (hCallId g vs)
              intro v _ _
              exact ih rest (ρ.insert x v) J₁ J₂ (by simp [Code.size] at hm; omega) hJ
      | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
        simp only [rewriteRetCalls, eval, rewriteRetProgram_evalRhs]
        apply refines_match (Result.Refines.refl (fun _ => rfl))
        intro v _ _
        exact ih rest (ρ.insert x v) J₁ J₂ (by simp [Code.size] at hm; omega) hJ
    | jp jid ps rec b rest =>
      simp only [rewriteRetCalls, eval]
      have hje : RewriteRetJRel specs
          { id := jid, charged := false, env := ρ, params := ps, body := b, isRec := rec }
          { id := jid, charged := false, env := ρ, params := ps, body := rewriteRetCalls specs b, isRec := rec } :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ih rest ρ _ _ (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega) (.cons hje hJ)
    | jmp jid as =>
      simp only [rewriteRetCalls, eval]
      have hlu := rewriteRetJRel_lookup jid hJ
      cases hl1 : lookupJ jid J₁ with
      | none =>
        rw [hl1] at hlu
        cases hl2 : lookupJ jid J₂ with
        | none => exact .stuck
        | some _ => rw [hl2] at hlu; exact False.elim hlu
      | some p1 =>
        obtain ⟨e₁, r₁⟩ := p1
        rw [hl1] at hlu
        cases hl2 : lookupJ jid J₂ with
        | none => rw [hl2] at hlu; exact False.elim hlu
        | some p2 =>
          obtain ⟨e₂, r₂⟩ := p2
          rw [hl2] at hlu
          obtain ⟨hje, hr⟩ := hlu
          cases evalArgs ρ as with
          | none => exact .stuck
          | some vs =>
            dsimp only
            simp only [hje.params_eq, hje.charged_eq, hje.env_eq, hje.body_eq]
            by_cases hlen : vs.length = e₂.params.length
            · simp only [hlen, ↓reduceIte]
              cases hch : e₂.charged with
              | true =>
                cases k with
                | zero => exact .timeout
                | succ k0 =>
                  exact hSmall k0 rfl (bindAll e₂.env e₂.params vs) (e₁.after r₁) (e₂.after r₂)
                    e₁.body (rewriteRetJRel_after hje hr)
              | false =>
                have hch1 : e₁.charged = false := hje.charged_eq.trans hch
                have hw := lookupJ_weight jid hl1
                have hwa : jweight (e₁.after r₁) = jweight r₁ := e₁.jweight_after r₁
                exact ih e₁.body (bindAll e₂.env e₂.params vs) (e₁.after r₁) (e₂.after r₂)
                  (by simp [Code.size, JEntry.weight, hch1] at hm hw ⊢; omega)
                  (rewriteRetJRel_after hje hr)
            · simp only [hlen, ↓reduceIte]; exact .stuck
    | case s alts d =>
      have hKnown : (rewriteRetProgram Q specs).known = Q.known := rfl
      simp only [rewriteRetCalls, eval, hKnown]
      cases ρ.get? s with
      | none => exact .stuck
      | some v =>
        dsimp only
        cases v.asCtor Q.known with
        | none => exact .stuck
        | some kv =>
          obtain ⟨key, _⟩ := kv
          dsimp only
          have hA : ∀ as', Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              Result.Refines Eq (evalAlts Q k ρ J₁ key as' d)
                (evalAlts R k ρ J₂ key (rewriteRetCallsAlts specs as') (rewriteRetCallsOpt specs d)) := by
            intro as'; induction as' with
            | nil =>
              intro hsz; cases d with
              | none => simp only [rewriteRetCallsAlts, rewriteRetCallsOpt, evalAlts]; exact .stuck
              | some dc =>
                simp only [rewriteRetCallsAlts, rewriteRetCallsOpt, evalAlts]
                exact ih dc ρ J₁ J₂ (by simp [Code.optSize] at hsz; omega) hJ
            | cons alt rA ihA =>
              cases alt with
              | mk ak ab =>
                intro hsz; simp only [rewriteRetCallsAlts, evalAlts]
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte]
                  exact ih ab ρ J₁ J₂ (by simp [Code.altsSize] at hsz; omega) hJ
                · simp only [hkeq, ↓reduceIte]
                  exact ihA (by simp [Code.altsSize] at hsz; omega)
          exact hA alts (by simp [Code.size] at hm; omega)
    | ret a => simp only [rewriteRetCalls, eval]; exact Result.Refines.refl (fun _ => rfl)
    | tcall g as =>
      simp only [rewriteRetCalls, eval]
      cases evalArgs ρ as with
      | none => exact .stuck
      | some vs => exact hCallId g vs
    | trap => simp only [rewriteRetCalls, eval]; exact .trap

private theorem applyRetSpecs_ind (P : Program) (specs : List RetSpec)
    (hok : retSpecsOk P specs = true) :
    ∀ k : Nat,
      (∀ g vs, Result.Refines Eq (evalCall (addRetWorkers P specs) k g vs)
        (evalCall (applyRetSpecs P specs) k g vs)) ∧
      (∀ ρ J₁ J₂ c,
        Forall2 (RewriteRetJRel specs) J₁ J₂ →
        Result.Refines Eq (eval (addRetWorkers P specs) k ρ J₁ c)
          (eval (applyRetSpecs P specs) k ρ J₂ (rewriteRetCalls specs c))) := by
  let Q := addRetWorkers P specs
  intro k; induction k with
  | zero =>
    have hCall0 : ∀ g vs, Result.Refines Eq (evalCall Q 0 g vs) (evalCall (applyRetSpecs P specs) 0 g vs) := by
      intro g vs; simp only [evalCall, applyRetSpecs, rewriteRetProgram_fun?]
      cases hfd : Q.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some]
        by_cases hlen : vs.length = fd.params.length <;> simp [hlen]
        · exact .timeout
        · exact .stuck
    have hW0 : ∀ s ∈ specs, ∀ vs,
        RetProjRefines s.ctor s.fieldIdx (evalCall Q 0 s.orig vs)
          (evalCall (applyRetSpecs P specs) 0 s.worker vs) := by
      intro s hs vs
      obtain ⟨_, _, _, _, _, fd, body', hfd, hpr⟩ := retSpecsOk_mem hok hs
      have horig := addRetWorkers_fun?_orig hok hfd
      have hw := addRetWorkers_fun?_worker hok hs hfd hpr
      simp only [Q, evalCall, applyRetSpecs, rewriteRetProgram_fun?, horig, hw, Option.map_some]
      by_cases hlen : vs.length = fd.params.length <;> simp [hlen]
      · exact .timeout
      · exact .stuck
    exact ⟨hCall0, fun ρ J₁ J₂ c hJ =>
      eval_rewriteRetCalls_step Q specs 0 hCall0 hW0 (fun _ h => nomatch h)
        (c.size + jweight J₁) c ρ J₁ J₂ (Nat.le_refl _) hJ⟩
  | succ k0 ih =>
    have hCallS : ∀ g vs, Result.Refines Eq (evalCall Q (k0 + 1) g vs)
        (evalCall (applyRetSpecs P specs) (k0 + 1) g vs) := by
      intro g vs; simp only [evalCall, applyRetSpecs, rewriteRetProgram_fun?]
      cases hfd : Q.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]; exact ih.2 _ [] [] fd.body .nil
        · simp only [hlen, ↓reduceIte]; exact .stuck
    have hWS : ∀ s ∈ specs, ∀ vs,
        RetProjRefines s.ctor s.fieldIdx (evalCall Q (k0 + 1) s.orig vs)
          (evalCall (applyRetSpecs P specs) (k0 + 1) s.worker vs) := by
      intro s hs vs
      obtain ⟨_, _, _, _, _, fd, body', hfd, hpr⟩ := retSpecsOk_mem hok hs
      have h1 := (addRetWorkers_ind P specs hok (k0 + 1)).2.2.1 s hs vs
      -- Note `evalCall Q (k0 + 1) s.orig vs = evalCall P (k0 + 1) s.orig vs`? Wait: `P` refines `Q`,
      -- we want `Q` refines `applyRetSpecs`! Actually `evalCall Q k s.orig vs` calls `Q`, not `P`,
      -- so we prove `eval_projRetCode_step` on `Q` -> `Q` directly!
      have hQself : RetProjRefines s.ctor s.fieldIdx (evalCall Q (k0 + 1) s.orig vs)
          (evalCall Q (k0 + 1) s.worker vs) := by
        have hIndQ : ∀ n, ∀ s' ∈ specs, ∀ ws,
            RetProjRefines s'.ctor s'.fieldIdx (evalCall Q n s'.orig ws) (evalCall Q n s'.worker ws) := by
          have hAll : ∀ n,
              (∀ s' ∈ specs, ∀ ws,
                RetProjRefines s'.ctor s'.fieldIdx (evalCall Q n s'.orig ws) (evalCall Q n s'.worker ws)) ∧
              (∀ s' ∈ specs, ∀ known ρ₁ ρ₂ J₁ J₂ body b',
                projRetCode s'.orig s'.worker s'.ctor s'.fieldIdx known body = some b' →
                KnownOk known ρ₁ →
                (∀ y, freeInCode y b' = true → ρ₁.get? y = ρ₂.get? y) →
                Forall2 (ProjRetJRel s'.orig s'.worker s'.ctor s'.fieldIdx) J₁ J₂ →
                RetProjRefines s'.ctor s'.fieldIdx (eval Q n ρ₁ J₁ body) (eval Q n ρ₂ J₂ b')) := by
            intro n; induction n with
            | zero =>
              have hw0 : ∀ s' ∈ specs, ∀ ws,
                  RetProjRefines s'.ctor s'.fieldIdx (evalCall Q 0 s'.orig ws) (evalCall Q 0 s'.worker ws) := by
                intro s' hs' ws
                obtain ⟨_, _, _, _, _, fd', b', hfd', hpr'⟩ := retSpecsOk_mem hok hs'
                simp only [Q, evalCall, addRetWorkers_fun?_orig hok hfd', addRetWorkers_fun?_worker hok hs' hfd' hpr']
                by_cases hlen : ws.length = fd'.params.length <;> simp [hlen]
                · exact .timeout
                · exact .stuck
              exact ⟨hw0, fun s' hs' known ρ₁ ρ₂ J₁ J₂ body b' hpr' hkn hag hJ =>
                eval_projRetCode_step Q Q s'.orig s'.worker s'.ctor s'.fieldIdx 0 rfl
                  (fun _ _ => rfl) (fun _ _ => Result.Refines.refl (fun _ => rfl)) (hw0 s' hs')
                  (fun _ h => nomatch h) (body.size + jweight J₁) body known ρ₁ ρ₂ J₁ J₂ b'
                  (Nat.le_refl _) hpr' hkn hag hJ⟩
            | succ n0 ihN =>
              have hwS : ∀ s' ∈ specs, ∀ ws,
                  RetProjRefines s'.ctor s'.fieldIdx (evalCall Q (n0 + 1) s'.orig ws) (evalCall Q (n0 + 1) s'.worker ws) := by
                intro s' hs' ws
                obtain ⟨_, _, _, _, _, fd', b', hfd', hpr'⟩ := retSpecsOk_mem hok hs'
                simp only [Q, evalCall, addRetWorkers_fun?_orig hok hfd', addRetWorkers_fun?_worker hok hs' hfd' hpr']
                by_cases hlen : ws.length = fd'.params.length
                · simp only [hlen, ↓reduceIte]
                  exact ihN.2 s' hs' [] _ _ [] [] fd'.body b' hpr' (fun _ _ _ h => nomatch h)
                    (fun _ _ => rfl) .nil
                · simp only [hlen, ↓reduceIte]; exact .stuck
              exact ⟨hwS, fun s' hs' known ρ₁ ρ₂ J₁ J₂ body b' hpr' hkn hag hJ =>
                eval_projRetCode_step Q Q s'.orig s'.worker s'.ctor s'.fieldIdx (n0 + 1) rfl
                  (fun _ _ => rfl) (fun _ _ => Result.Refines.refl (fun _ => rfl)) (hwS s' hs')
                  (fun k' hk => by cases hk; exact ihN.2 s' hs') (body.size + jweight J₁) body known
                  ρ₁ ρ₂ J₁ J₂ b' (Nat.le_refl _) hpr' hkn hag hJ⟩
          exact fun n => (hAll n).1
        exact hIndQ (k0 + 1) s hs vs
      exact retProjRefines_trans_eq hQself (hCallS s.worker vs)
    exact ⟨hCallS, fun ρ J₁ J₂ c hJ =>
      eval_rewriteRetCalls_step Q specs (k0 + 1) hCallS hWS (fun k' hk => by cases hk; exact ih.2)
        (c.size + jweight J₁) c ρ J₁ J₂ (Nat.le_refl _) hJ⟩

theorem retStep_call_refines (P : Program) (k : Nat) (f : FunId) (vs : List Val) :
    Result.Refines Eq (evalCall P k f vs) (evalCall (retStep P) k f vs) := by
  unfold retStep; dsimp only
  split
  · next hok =>
    exact refines_eq_trans ((addRetWorkers_ind P (discoverRetSpecs P) hok k).1 f vs)
      ((applyRetSpecs_ind P (discoverRetSpecs P) hok k).1 f vs)
  · exact Result.Refines.refl (fun _ => rfl)

theorem retStep_call_sim (P : Program) (f : FunId) (vs : List Val) :
    Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (retStep P) k f vs) where
  forward k _ := ⟨k, retStep_call_refines P k f vs⟩
  timeout k h := by
    have hr := retStep_call_refines P k f vs
    change evalCall P k f vs = .timeout at h
    rw [h] at hr
    exact Result.Refines.timeout_iff.mp hr

private theorem retStep_fun?_some (P : Program) {f : FunId} {fd : Fun} (hfd : P.fun? f = some fd) :
    ∃ fd', (retStep P).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  unfold retStep; dsimp only
  split
  · next hok =>
    have hq := addRetWorkers_fun?_orig hok hfd
    refine ⟨{ fd with body := rewriteRetCalls (discoverRetSpecs P) fd.body }, ?_, rfl⟩
    simp only [applyRetSpecs, rewriteRetProgram_fun?, hq, Option.map_some]
  · exact ⟨fd, hfd, rfl⟩

theorem retStep_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (retStep P) i) := by
  obtain ⟨r, ns⟩ := i
  show Sim Eq id (firRun P (r, ns)) (firRun (retStep P) (r, ns))
  unfold firRun
  rw [retStep_exports]
  cases P.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    dsimp only
    cases hfd : P.fun? f with
    | none =>
      dsimp only
      exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      obtain ⟨fd', hfd', hplen⟩ := retStep_fun?_some P hfd
      dsimp only
      rw [hfd']
      dsimp only
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, hplen, he, ↓reduceIte]
        exact retStep_call_sim P f (litArgs ns)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, hplen, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
          · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun k h => h)
        · simp only [Sem.entryRun, hplen, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (retStep_call_sim P f (litArgs (ns.take fd.params.length)))
            fun _ _ _ => rfl

/-! ## Soundness of polymorphic `arrEmpty` unsharing (`splitEmptyProg`) -/

private theorem splitEmptyProg_evalRhs (P : Program) (ρ : Env) (r : Rhs) :
    evalRhs (splitEmptyProg P) ρ r = evalRhs P ρ r := by
  cases r <;> rfl

private theorem evalRhs_arrEmpty_lit (P : Program) (ρ : Env) (cap : Nat) :
    evalRhs P ρ (.prim (.arr .empty) [.lit (.nat cap)]) = .ok (.ctor (arrInfo 0) []) := by
  simp only [evalRhs, evalArgs, Arg.eval, primResult_arr, Src.ArrOp.eval, modelOf]
  rfl

private def EmptyEnvOk (empties : List (Var × Nat)) (ρ : Env) : Prop :=
  ∀ y cap, (y, cap) ∈ empties → ρ.get? y = some (.ctor (arrInfo 0) [])

private theorem lookupEmpty_mem {y cap : Nat} {empties : List (Var × Nat)}
    (h : lookupEmpty y empties = some cap) : (y, cap) ∈ empties := by
  induction empties with
  | nil => simp [lookupEmpty] at h
  | cons p rest ih =>
    obtain ⟨z, c⟩ := p
    simp only [lookupEmpty] at h
    by_cases hzy : z = y
    · subst hzy; simp at h; subst h; exact List.mem_cons_self ..
    · have hbf : (z == y) = false := beq_false_of_ne hzy
      rw [hbf] at h; exact List.mem_cons_of_mem _ (ih h)

private theorem emptyEnvOk_filter {empties : List (Var × Nat)} {ρ : Env}
    (hok : EmptyEnvOk empties ρ) (x : Var) (v : Val) :
    EmptyEnvOk (empties.filter (·.1 != x)) (ρ.insert x v) := by
  intro y cap hmem
  rw [List.mem_filter] at hmem
  have hyx : y ≠ x := bne_iff_ne.mp hmem.2
  rw [nm_get?_insert_ne hyx]
  exact hok y cap hmem.1

private theorem emptyEnvOk_filter_bindAll {empties : List (Var × Nat)} :
    ∀ {ps : List Var} {vs : List Val} {ρ : Env},
      EmptyEnvOk empties ρ →
      EmptyEnvOk (empties.filter fun e => !ps.contains e.1) (bindAll ρ ps vs)
  | [], _, _, hok => by
      intro y cap hm
      have h1 := (List.mem_filter.mp hm).1
      cases ‹List Val› <;> exact hok y cap h1
  | _ :: _, [], _, hok => fun y cap hm => hok y cap (List.mem_filter.mp hm).1
  | p :: ps, v :: vs, ρ, hok => by
    intro y cap hm
    rw [List.mem_filter] at hm
    have hm2 := hm.2
    simp only [List.contains_cons, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hm2
    have hok1 : EmptyEnvOk (empties.filter (·.1 != p)) (ρ.insert p v) :=
      emptyEnvOk_filter hok p v
    have hok2 := emptyEnvOk_filter_bindAll (ps := ps) (vs := vs) hok1
    simp only [bindAll]
    exact hok2 y cap (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hm.1, bne_iff_ne.mpr hm2.1⟩,
      by simp only [hm2.2, Bool.not_false]⟩)

private def bindEmpties (ρ : Env) : List (Var × Nat) → Env
  | [] => ρ
  | (z, _) :: rest => bindEmpties (ρ.insert z (.ctor (arrInfo 0) [])) rest

private theorem eval_wrapEmpties (R : Program) (k : Nat) (J : List JEntry) (c : Code) :
    ∀ (binds : List (Var × Nat)) (ρ : Env),
      eval R k ρ J (wrapEmpties binds c) = eval R k (bindEmpties ρ binds) J c
  | [], _ => rfl
  | (z, cap) :: rest, ρ => by
    simp only [wrapEmpties, bindEmpties, eval, evalRhs_arrEmpty_lit]
    exact eval_wrapEmpties R k J c rest (ρ.insert z (.ctor (arrInfo 0) []))

private theorem bindEmpties_get?_lt :
    ∀ {B : Nat} {binds : List (Var × Nat)} {ρ : Env},
      (∀ p ∈ binds, B ≤ p.1) → ∀ v < B, (bindEmpties ρ binds).get? v = ρ.get? v
  | _, [], _, _, _, _ => rfl
  | B, (z, cap) :: rest, ρ, hge, v, hv => by
    have hz : B ≤ z := hge (z, cap) (List.mem_cons_self ..)
    rw [bindEmpties, bindEmpties_get?_lt (fun p hp => hge p (List.mem_cons_of_mem _ hp)) v hv,
      nm_get?_insert_ne (by omega)]

private theorem bindEmpties_get?_mem :
    ∀ {binds : List (Var × Nat)} {ρ : Env} {z cap : Nat},
      (z, cap) ∈ binds → (bindEmpties ρ binds).get? z = some (.ctor (arrInfo 0) [])
  | [], _, _, _, hm => nomatch hm
  | (z0, cap0) :: rest, ρ, z, cap, hm => by
    rcases List.mem_cons.mp hm with heq | htail
    · cases heq
      by_cases hagain : ∃ c', (z0, c') ∈ rest
      · obtain ⟨c', hc'⟩ := hagain
        rw [bindEmpties]
        exact bindEmpties_get?_mem hc'
      · have hnot : ∀ p ∈ rest, p.1 ≠ z0 := fun p hp h => hagain ⟨p.2, by rwa [← h]⟩
        have hpres : ∀ {bs : List (Var × Nat)} {r : Env}, (∀ p ∈ bs, p.1 ≠ z0) →
            (bindEmpties r bs).get? z0 = r.get? z0 := by
          intro bs; induction bs with
          | nil => intro _ _; rfl
          | cons q qr ihQ =>
            intro r hne
            rw [bindEmpties, ihQ (fun p hp => hne p (List.mem_cons_of_mem _ hp)),
              nm_get?_insert_ne (Ne.symm (hne q (List.mem_cons_self ..)))]
        rw [bindEmpties, hpres hnot, nm_get?_insert_self]
    · rw [bindEmpties]; exact bindEmpties_get?_mem htail

private theorem splitArgs_spec {B : Nat} {empties : List (Var × Nat)} {ρ₁ ρ₂ : Env}
    (hemp : EmptyEnvOk empties ρ₁)
    (hag : ∀ v < B, ρ₁.get? v = ρ₂.get? v) :
    ∀ {nv : Nat} {as as' : List Arg} {binds : List (Var × Nat)} {nv' : Nat},
      B ≤ nv → maxArgsVar as < B →
      splitArgs empties nv as = (as', binds, nv') →
      nv ≤ nv' ∧ (∀ p ∈ binds, nv ≤ p.1) ∧
        evalArgs (bindEmpties ρ₂ binds) as' = evalArgs ρ₁ as := by
  intro nv as
  induction as generalizing nv with
  | nil =>
    intro as' binds nv' _ _ hsp
    simp only [splitArgs, Prod.mk.injEq] at hsp
    obtain ⟨rfl, rfl, rfl⟩ := hsp
    exact ⟨Nat.le_refl _, (fun _ h => nomatch h), rfl⟩
  | cons a rest ih =>
    intro as' binds nv' hB hmax hsp
    have hmaxA : maxArgVar a < B := by simp [maxArgsVar] at hmax; omega
    have hmaxR : maxArgsVar rest < B := by simp [maxArgsVar] at hmax; omega
    cases a with
    | lit _ | erased =>
      simp only [splitArgs] at hsp
      generalize hsr : splitArgs empties nv rest = p at hsp
      obtain ⟨rest', bindsR, nv'⟩ := p
      simp only [Prod.mk.injEq] at hsp
      obtain ⟨rfl, rfl, rfl⟩ := hsp
      obtain ⟨hle, hge, hevR⟩ := ih hB hmaxR hsr
      refine ⟨hle, hge, ?_⟩
      simp only [evalArgs, Arg.eval, hevR]
    | var y =>
      simp only [splitArgs] at hsp
      cases hlu : lookupEmpty y empties with
      | none =>
        rw [hlu] at hsp
        generalize hsr : splitArgs empties nv rest = p at hsp
        obtain ⟨rest', bindsR, nv'⟩ := p
        simp only [Prod.mk.injEq] at hsp
        obtain ⟨rfl, rfl, rfl⟩ := hsp
        obtain ⟨hle, hge, hevR⟩ := ih hB hmaxR hsr
        have hyB : y < B := by simpa [maxArgVar] using hmaxA
        refine ⟨hle, hge, ?_⟩
        simp only [evalArgs, Arg.eval, bindEmpties_get?_lt (fun p hp => Nat.le_trans hB (hge p hp)) y hyB,
          ← hag y hyB, hevR]
      | some cap =>
        rw [hlu] at hsp
        generalize hsr : splitArgs empties (nv + 1) rest = p at hsp
        obtain ⟨rest', bindsR, nv'⟩ := p
        simp only [Prod.mk.injEq] at hsp
        obtain ⟨rfl, rfl, rfl⟩ := hsp
        obtain ⟨hle, hge, hevR⟩ := ih (by omega) hmaxR hsr
        have hgeAll : ∀ p ∈ (nv, cap) :: bindsR, nv ≤ p.1 := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | ht
          · exact Nat.le_refl _
          · exact Nat.le_trans (Nat.le_succ _) (hge p ht)
        have hhead : (bindEmpties ρ₂ ((nv, cap) :: bindsR)).get? nv = some (.ctor (arrInfo 0) []) :=
          bindEmpties_get?_mem (List.mem_cons_self ..)
        have hyVal : ρ₁.get? y = some (.ctor (arrInfo 0) []) := hemp y cap (lookupEmpty_mem hlu)
        have hrestEq : evalArgs (bindEmpties (ρ₂.insert nv (.ctor (arrInfo 0) [])) bindsR) rest' =
            evalArgs (bindEmpties ρ₂ bindsR) rest' := by
          have hlift : ∀ {bds3 : List (Var × Nat)} {a b : Env},
              (∀ z, z ≠ nv → a.get? z = b.get? z) →
              ∀ z, z ≠ nv → (bindEmpties a bds3).get? z = (bindEmpties b bds3).get? z := by
            intro bds3; induction bds3 with
            | nil => intro _ _ h z hz; exact h z hz
            | cons p pr ihP =>
              intro a b h z hz
              exact ihP (fun w hw => by
                by_cases hwp : w = p.1
                · subst hwp; rw [nm_get?_insert_self, nm_get?_insert_self]
                · rw [nm_get?_insert_ne hwp, nm_get?_insert_ne hwp]; exact h w hw) z hz
          have hnoNv : ∀ {xs xs' : List Arg} {bds3 : List (Var × Nat)} {m1 m2 : Nat},
              B ≤ m1 → nv < m1 → maxArgsVar xs < B →
              splitArgs empties m1 xs = (xs', bds3, m2) → argsHas nv xs' = false := by
            intro xs; induction xs with
            | nil =>
              intro xs' bds3 m1 m2 _ _ _ h; simp [splitArgs] at h
              obtain ⟨rfl, _, _⟩ := h; rfl
            | cons x0 xr ihX =>
              intro xs' bds3 m1 m2 hBm hltm hmx h
              have hmx0 : maxArgVar x0 < B := by simp [maxArgsVar] at hmx; omega
              have hmxr : maxArgsVar xr < B := by simp [maxArgsVar] at hmx; omega
              cases x0 with
              | lit _ | erased =>
                simp only [splitArgs] at h
                generalize hr3 : splitArgs empties m1 xr = q at h
                obtain ⟨xr', _, _⟩ := q; simp at h; obtain ⟨rfl, _, _⟩ := h
                simp [argsHas, argHas, ihX hBm hltm hmxr hr3]
              | var w0 =>
                simp only [splitArgs] at h
                cases hl3 : lookupEmpty w0 empties with
                | none =>
                  rw [hl3] at h
                  generalize hr3 : splitArgs empties m1 xr = q at h
                  obtain ⟨xr', _, _⟩ := q; simp at h; obtain ⟨rfl, _, _⟩ := h
                  have hw0B : w0 < B := hmx0
                  have hne0 : (w0 == nv) = false := beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hw0B hB))
                  simp [argsHas, argHas, hne0, ihX hBm hltm hmxr hr3]
                | some c3 =>
                  rw [hl3] at h
                  generalize hr3 : splitArgs empties (m1 + 1) xr = q at h
                  obtain ⟨xr', _, _⟩ := q; simp at h; obtain ⟨rfl, _, _⟩ := h
                  have hne0 : (m1 == nv) = false := beq_false_of_ne (by omega)
                  simp [argsHas, argHas, hne0, ihX (by omega) (by omega) hmxr hr3]
          have hno : argsHas nv rest' = false := hnoNv (by omega) (Nat.lt_succ_self nv) hmaxR hsr
          exact evalArgs_agree fun z hz =>
            hlift (fun w hw => nm_get?_insert_ne hw) z (fun h => by subst h; rw [hz] at hno; cases hno)
        refine ⟨Nat.le_trans (Nat.le_succ _) hle, hgeAll, ?_⟩
        simp only [evalArgs, Arg.eval, hhead, hyVal]
        rw [bindEmpties, hrestEq, hevR]

private theorem splitArgs_headD_spec {B : Nat} {empties : List (Var × Nat)} {ρ₁ ρ₂ : Env}
    (hemp : EmptyEnvOk empties ρ₁) (hag : ∀ v < B, ρ₁.get? v = ρ₂.get? v)
    {nv nv' : Nat} {a : Arg} {as' : List Arg} {binds : List (Var × Nat)}
    (hB : B ≤ nv) (hmax : maxArgVar a < B)
    (hsp : splitArgs empties nv [a] = (as', binds, nv')) :
    nv ≤ nv' ∧ (∀ p ∈ binds, nv ≤ p.1) ∧
      (as'.head?.getD a).eval (bindEmpties ρ₂ binds) = a.eval ρ₁ := by
  have hmaxL : maxArgsVar [a] < B := by simpa [maxArgsVar] using hmax
  obtain ⟨hle, hge, hev⟩ := splitArgs_spec hemp hag hB hmaxL hsp
  refine ⟨hle, hge, ?_⟩
  cases as' with
  | nil =>
    cases a with
    | lit _ | erased => simp [splitArgs] at hsp
    | var y =>
      simp only [splitArgs] at hsp
      cases hlu : lookupEmpty y empties with
      | none => simp [hlu] at hsp
      | some _ => simp [hlu] at hsp
  | cons a' tail =>
    have htail : tail = [] := by
      cases a with
      | lit _ | erased => simp [splitArgs] at hsp; exact hsp.1.2
      | var y =>
        simp only [splitArgs] at hsp
        cases hlu : lookupEmpty y empties with
        | none => simp [hlu] at hsp; exact hsp.1.2
        | some _ => simp [hlu] at hsp; exact hsp.1.2
    subst htail
    simp only [List.head?_cons, Option.getD_some]
    simp only [evalArgs] at hev
    cases ha1 : a'.eval (bindEmpties ρ₂ binds) <;> cases ha2 : a.eval ρ₁ <;> simp_all

private theorem splitRhs_spec {B : Nat} {empties : List (Var × Nat)} {ρ₁ ρ₂ : Env}
    (ep : Src.NatMap (List (Nat × Nat))) (P : Program)
    (hemp : EmptyEnvOk empties ρ₁) (hag : ∀ v < B, ρ₁.get? v = ρ₂.get? v)
    {nv nv' : Nat} {r r' : Rhs} {binds : List (Var × Nat)}
    (hB : B ≤ nv) (hmax : maxRhsVar r < B)
    (hsp : splitRhs empties nv r = (r', binds, nv')) :
    nv ≤ nv' ∧ (∀ p ∈ binds, nv ≤ p.1) ∧
      evalRhs (splitEmptyProgWith ep P) (bindEmpties ρ₂ binds) r' = evalRhs P ρ₁ r := by
  cases r with
  | arg a =>
    simp only [splitRhs] at hsp
    generalize hsa : splitArgs empties nv [a] = p at hsp
    obtain ⟨as', bds, n1⟩ := p; simp at hsp; obtain ⟨rfl, rfl, rfl⟩ := hsp
    obtain ⟨hle, hge, hev⟩ := splitArgs_headD_spec hemp hag hB (by simpa [maxRhsVar] using hmax) hsa
    exact ⟨hle, hge, by simp [evalRhs, hev]⟩
  | ctor c as =>
    simp only [splitRhs] at hsp
    generalize hsa : splitArgs empties nv as = p at hsp
    obtain ⟨as', bds, n1⟩ := p; simp at hsp; obtain ⟨rfl, rfl, rfl⟩ := hsp
    obtain ⟨hle, hge, hev⟩ := splitArgs_spec hemp hag hB (by simpa [maxRhsVar] using hmax) hsa
    exact ⟨hle, hge, by simp [evalRhs, hev]⟩
  | proj y ck i =>
    simp only [splitRhs, Prod.mk.injEq] at hsp
    obtain ⟨rfl, rfl, rfl⟩ := hsp
    have hyB : y < B := by simpa [maxRhsVar] using hmax
    exact ⟨Nat.le_refl _, (fun _ h => nomatch h), by simp [bindEmpties, evalRhs, splitEmptyProgWith_known, hag y hyB]⟩
  | prim op as =>
    simp only [splitRhs] at hsp
    generalize hsa : splitArgs empties nv as = p at hsp
    obtain ⟨as', bds, n1⟩ := p; simp at hsp; obtain ⟨rfl, rfl, rfl⟩ := hsp
    obtain ⟨hle, hge, hev⟩ := splitArgs_spec hemp hag hB (by simpa [maxRhsVar] using hmax) hsa
    exact ⟨hle, hge, by simp [evalRhs, hev]; rfl⟩
  | call g as =>
    simp only [splitRhs] at hsp
    generalize hsa : splitArgs empties nv as = p at hsp
    obtain ⟨as', bds, n1⟩ := p; simp at hsp; obtain ⟨rfl, rfl, rfl⟩ := hsp
    obtain ⟨hle, hge, _⟩ := splitArgs_spec hemp hag hB (by simpa [maxRhsVar] using hmax) hsa
    exact ⟨hle, hge, rfl⟩

private theorem splitArgs_nv_le (empties : List (Var × Nat)) :
    ∀ (bs : List Arg) (n : Nat), n ≤ (splitArgs empties n bs).2.2
  | [], n => Nat.le_refl n
  | .lit _ :: br, n => splitArgs_nv_le empties br n
  | .erased :: br, n => splitArgs_nv_le empties br n
  | .var y :: br, n => by
    simp only [splitArgs]
    cases lookupEmpty y empties
    · exact splitArgs_nv_le empties br n
    · exact Nat.le_trans (Nat.le_succ n) (splitArgs_nv_le empties br (n + 1))

private theorem splitRhs_nv_le (empties : List (Var × Nat)) (n : Nat) (r : Rhs) :
    n ≤ (splitRhs empties n r).2.2 := by
  cases r with
  | arg a => exact splitArgs_nv_le empties [a] n
  | ctor _ as => exact splitArgs_nv_le empties as n
  | proj _ _ _ => exact Nat.le_refl n
  | prim _ as => exact splitArgs_nv_le empties as n
  | call _ as => exact splitArgs_nv_le empties as n

mutual
private theorem splitEmptyCode_nv_le (empties : List (Var × Nat)) (nv : Nat) :
    ∀ (c : Code), nv ≤ (splitEmptyCode empties nv c).2
  | .bind x r k => by
    have hgen : ∀ (empties' : List (Var × Nat)), nv ≤ (splitEmptyCode empties' (splitRhs empties nv r).2.2 k).2 :=
      fun _ => Nat.le_trans (splitRhs_nv_le empties nv r) (splitEmptyCode_nv_le _ _ k)
    cases r with
    | prim op as =>
      cases op with
      | arr aop =>
        cases aop with
        | empty =>
          cases as with
          | cons a tail =>
            cases a with
            | lit l =>
              cases l with
              | nat cap =>
                cases tail with
                | nil =>
                  simp only [splitEmptyCode]
                  split
                  · split <;> exact splitEmptyCode_nv_le _ nv k
                  · exact splitEmptyCode_nv_le _ nv k
                | cons _ _ => exact hgen _
              | str _ => exact hgen _
            | var _ | erased => exact hgen _
          | nil => exact hgen _
        | _ => exact hgen _
      | _ => exact hgen _
    | arg _ | ctor _ _ | proj _ _ _ | call _ _ => exact hgen _
  | .jp _ ps _ b k =>
    Nat.le_trans (splitEmptyCode_nv_le _ nv b) (splitEmptyCode_nv_le _ _ k)
  | .jmp _ as => splitArgs_nv_le empties as nv
  | .case _ alts d =>
    Nat.le_trans (splitEmptyAlts_nv_le empties nv alts) (splitEmptyOpt_nv_le empties _ d)
  | .ret a => splitArgs_nv_le empties [a] nv
  | .tcall _ as => splitArgs_nv_le empties as nv
  | .trap => Nat.le_refl nv
termination_by c => sizeOf c

private theorem splitEmptyAlts_nv_le (empties : List (Var × Nat)) (nv : Nat) :
    ∀ (as : List Alt), nv ≤ (splitEmptyAlts empties nv as).2
  | [] => Nat.le_refl nv
  | .mk _ b :: rest =>
    Nat.le_trans (splitEmptyCode_nv_le empties nv b) (splitEmptyAlts_nv_le empties _ rest)
termination_by as => sizeOf as

private theorem splitEmptyOpt_nv_le (empties : List (Var × Nat)) (nv : Nat) :
    ∀ (o : Option Code), nv ≤ (splitEmptyOpt empties nv o).2
  | none => Nat.le_refl nv
  | some c => splitEmptyCode_nv_le empties nv c
termination_by o => sizeOf o
end

private def EmptyArgsOk (ep : Src.NatMap (List (Nat × Nat))) (g : FunId) (vs : List Val) : Prop :=
  ∀ idx cap, (idx, cap) ∈ ep.getD g [] → vs[idx]? = some (.ctor (arrInfo 0) [])

private theorem evalArgs_getElem? {ρ : Env} :
    ∀ {as : List Arg} {vs : List Val}, evalArgs ρ as = some vs →
      ∀ {idx : Nat} {a : Arg}, as[idx]? = some a →
        ∃ v, vs[idx]? = some v ∧ a.eval ρ = some v
  | [], _, _, _, _, ha => by simp at ha
  | a0 :: rest, vs, hev, idx, a, ha => by
    simp only [evalArgs] at hev
    cases ha0 : a0.eval ρ with
    | none => simp [ha0] at hev
    | some v0 =>
      cases hr : evalArgs ρ rest with
      | none => simp [ha0, hr] at hev
      | some vr =>
        simp only [ha0, hr, Option.some.injEq] at hev
        subst hev
        cases idx with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
          subst ha
          exact ⟨v0, rfl, ha0⟩
        | succ i =>
          simp only [List.getElem?_cons_succ] at ha ⊢
          exact evalArgs_getElem? hr ha

private theorem bindAll_get?_not_mem :
    ∀ {ps : List Var} {vs : List Val} {ρ : Env} {q : Var},
      q ∉ ps → (bindAll ρ ps vs).get? q = ρ.get? q
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | p :: ps, v :: vs, ρ, q, hnot => by
    have hqp : q ≠ p := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnot' : q ∉ ps := fun h => hnot (List.mem_cons_of_mem _ h)
    simp only [bindAll, bindAll_get?_not_mem hnot', nm_get?_insert_ne hqp]

private theorem bindAll_getElem?_distinct :
    ∀ {ps : List Var} {vs : List Val} {ρ : Env},
      allDistinct ps = true → vs.length = ps.length →
      ∀ {idx : Nat} {p : Var}, ps[idx]? = some p →
        (bindAll ρ ps vs).get? p = vs[idx]?
  | [], _, _, _, _, _, _, hp => by simp at hp
  | q :: qs, [], _, _, hlen, _, _, _ => by simp at hlen
  | q :: qs, v :: vr, ρ, hdist, hlen, idx, p, hp => by
    obtain ⟨hqnot, hdist'⟩ := allDistinct_cons hdist
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp ⊢
      subst hp
      rw [bindAll, bindAll_get?_not_mem hqnot, nm_get?_insert_self]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hp ⊢
      exact bindAll_getElem?_distinct hdist' (by simp at hlen; omega) hp

private theorem seedEmpties_envOk {ep : Src.NatMap (List (Nat × Nat))} {g : FunId} {fd : Fun}
    {vs : List Val} (hdist : allDistinct (fd.params.map (·.1)) = true)
    (hlen : vs.length = fd.params.length) (hargs : EmptyArgsOk ep g vs) :
    EmptyEnvOk (seedEmpties fd (ep.getD g [])) (bindAll .leaf (fd.params.map (·.1)) vs) := by
  have hgen : ∀ (specs : List (Nat × Nat)),
      (∀ idx cap, (idx, cap) ∈ specs → vs[idx]? = some (.ctor (arrInfo 0) [])) →
      EmptyEnvOk (seedEmpties fd specs) (bindAll .leaf (fd.params.map (·.1)) vs) := by
    intro specs
    induction specs with
    | nil => intro _ _ _ hm; cases hm
    | cons s rest ih =>
      obtain ⟨idx, cap⟩ := s
      intro hall y c hm
      simp only [seedEmpties] at hm
      cases hpi : fd.params[idx]? with
      | none =>
        rw [hpi] at hm
        exact ih (fun i cp h => hall i cp (List.mem_cons_of_mem _ h)) y c hm
      | some pp =>
        rw [hpi] at hm
        rcases List.mem_cons.mp hm with heq | htail
        · cases heq
          have hmap : (fd.params.map (·.1))[idx]? = some pp.1 := by
            rw [List.getElem?_map, hpi]; rfl
          rw [bindAll_getElem?_distinct hdist (by simpa using hlen) hmap]
          exact hall idx cap (List.mem_cons_self ..)
        · exact ih (fun i cp h => hall i cp (List.mem_cons_of_mem _ h)) y c htail
  exact hgen (ep.getD g []) hargs

private theorem checkEmptyCallArgs_spec {ep : Src.NatMap (List (Nat × Nat))}
    {envEmpty : List (Var × Nat)} {ρ : Env} {g : FunId} {as : List Arg} {vs : List Val}
    (hchk : checkEmptyCallArgs ep envEmpty g as = true)
    (hemp : EmptyEnvOk envEmpty ρ) (hev : evalArgs ρ as = some vs) :
    EmptyArgsOk ep g vs := by
  intro idx cap hmem
  have hall := List.all_eq_true.mp hchk (idx, cap) hmem
  dsimp only at hall
  cases ha : as[idx]? with
  | none => simp [ha] at hall
  | some a =>
    rw [ha] at hall
    cases a with
    | lit _ | erased => simp at hall
    | var y =>
      simp only [beq_iff_eq] at hall
      have hρy : ρ.get? y = some (.ctor (arrInfo 0) []) := hemp y cap (lookupEmpty_mem hall)
      obtain ⟨v, hvs, heva⟩ := evalArgs_getElem? hev ha
      simp only [Arg.eval, hρy, Option.some.injEq] at heva
      rw [hvs, heva]

private theorem checkEmptyCallArgs_leaf (envEmpty : List (Var × Nat)) (g : FunId) (as : List Arg) :
    checkEmptyCallArgs .leaf envEmpty g as = true := by
  simp [checkEmptyCallArgs, Src.NatMap.getD, Src.NatMap.get?]

mutual
private theorem checkEmptyCalls_leaf (envEmpty : List (Var × Nat)) :
    ∀ (c : Code), checkEmptyCalls .leaf envEmpty c = true
  | .bind x r k => by
    cases r with
    | prim op as =>
      cases op with
      | arr aop =>
        cases aop with
        | empty =>
          cases as with
          | cons a tail =>
            cases a with
            | lit l =>
              cases l with
              | nat cap =>
                cases tail with
                | nil => exact checkEmptyCalls_leaf _ k
                | cons _ _ => exact checkEmptyCalls_leaf _ k
              | str _ => exact checkEmptyCalls_leaf _ k
            | var _ | erased => exact checkEmptyCalls_leaf _ k
          | nil => exact checkEmptyCalls_leaf _ k
        | _ => exact checkEmptyCalls_leaf _ k
      | _ => exact checkEmptyCalls_leaf _ k
    | arg a =>
      cases a with
      | var _ => exact checkEmptyCalls_leaf _ k
      | lit _ | erased => exact checkEmptyCalls_leaf _ k
    | call g as =>
      simp only [checkEmptyCalls, checkEmptyCallArgs_leaf, Bool.true_and]
      exact checkEmptyCalls_leaf _ k
    | ctor _ _ | proj _ _ _ => exact checkEmptyCalls_leaf _ k
  | .jp _ ps _ b k => by
    simp only [checkEmptyCalls, checkEmptyCalls_leaf _ b, checkEmptyCalls_leaf _ k, Bool.and_self]
  | .jmp _ _ => rfl
  | .case _ alts d => by
    simp only [checkEmptyCalls, checkEmptyCallsAlts_leaf envEmpty alts,
      checkEmptyCallsOpt_leaf envEmpty d, Bool.and_self]
  | .ret _ => rfl
  | .tcall g as => checkEmptyCallArgs_leaf envEmpty g as
  | .trap => rfl
termination_by c => sizeOf c

private theorem checkEmptyCallsAlts_leaf (envEmpty : List (Var × Nat)) :
    ∀ (as : List Alt), checkEmptyCallsAlts .leaf envEmpty as = true
  | [] => rfl
  | .mk _ b :: rest => by
    simp only [checkEmptyCallsAlts, checkEmptyCalls_leaf envEmpty b,
      checkEmptyCallsAlts_leaf envEmpty rest, Bool.and_self]
termination_by as => sizeOf as

private theorem checkEmptyCallsOpt_leaf (envEmpty : List (Var × Nat)) :
    ∀ (o : Option Code), checkEmptyCallsOpt .leaf envEmpty o = true
  | none => rfl
  | some c => checkEmptyCalls_leaf envEmpty c
termination_by o => sizeOf o
end

private theorem checkEmptyFunsMap_leaf :
    ∀ (k w : Nat) (m : Src.NatMap Fun), checkEmptyFunsMap .leaf k w m = true
  | _, _, .leaf => rfl
  | k, w, .node v z o => by
    simp only [checkEmptyFunsMap, checkEmptyFunsMap_leaf k (2 * w) z,
      checkEmptyFunsMap_leaf (k + w) (2 * w) o, Bool.and_true]
    cases v with
    | none => rfl
    | some fd =>
      have hget : (Src.NatMap.leaf : Src.NatMap (List (Nat × Nat))).getD k [] = [] := rfl
      simp only [hget, List.isEmpty_nil, Bool.true_or, Bool.true_and, checkEmptyCalls_leaf]

private theorem emptyParamsValid_leaf (P : Program) : emptyParamsValid P .leaf = true := by
  simp only [emptyParamsValid, checkEmptyFunsMap_leaf, Bool.and_true, List.all_eq_true]
  intro e _
  rfl

private theorem checkEmptyFunsMap_get? (ep : Src.NatMap (List (Nat × Nat))) :
    ∀ (m : Src.NatMap Fun) (k w n : Nat) {fd : Fun},
      checkEmptyFunsMap ep k w m = true → m.get? n = some fd →
      (ep.getD (k + w * n) [] = [] ∨
        (allDistinct (fd.params.map (·.1)) = true ∧
          ∀ p ∈ ep.getD (k + w * n) [], p.1 < fd.params.length)) ∧
      checkEmptyCalls ep (seedEmpties fd (ep.getD (k + w * n) [])) fd.body = true
  | .leaf, _, _, _, _, _, hget => by simp [Src.NatMap.get?] at hget
  | .node v z o, k, w, n, fd, hchk, hget => by
    simp only [checkEmptyFunsMap, Bool.and_eq_true] at hchk
    obtain ⟨⟨hv, hz⟩, ho⟩ := hchk
    cases n with
    | zero =>
      simp only [Src.NatMap.get?_node_eq, beq_self_eq_true, ↓reduceIte] at hget
      simp only [Nat.mul_zero, Nat.add_zero]
      rw [hget] at hv
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true,
        decide_eq_true_eq] at hv
      exact hv
    | succ n' =>
      have hne0 : (n' + 1 == 0) = false := by simp
      simp only [Src.NatMap.get?_node_eq, hne0, Bool.false_eq_true, ↓reduceIte] at hget
      by_cases hmod : (n' + 1) % 2 = 0
      · have hmodb : ((n' + 1) % 2 == 0) = true := beq_iff_eq.mpr hmod
        simp only [hmodb, ↓reduceIte] at hget
        have hdiv : 2 * ((n' + 1) / 2) = n' + 1 := by omega
        have heq : k + 2 * w * ((n' + 1) / 2) = k + w * (n' + 1) := by
          rw [Nat.mul_assoc, Nat.mul_comm w, ← Nat.mul_assoc, hdiv, Nat.mul_comm]
        have := checkEmptyFunsMap_get? ep z k (2 * w) ((n' + 1) / 2) hz hget
        rwa [heq] at this
      · have hmodb : ((n' + 1) % 2 == 0) = false := beq_false_of_ne hmod
        simp only [hmodb, Bool.false_eq_true, ↓reduceIte] at hget
        have hdiv : 2 * ((n' + 1) / 2) + 1 = n' + 1 := by omega
        have heq : k + w + 2 * w * ((n' + 1) / 2) = k + w * (n' + 1) := by
          calc k + w + 2 * w * ((n' + 1) / 2)
              = k + (w * (2 * ((n' + 1) / 2)) + w * 1) := by
                  rw [Nat.mul_one, Nat.mul_assoc 2, Nat.mul_comm 2, Nat.mul_assoc w,
                    Nat.mul_comm ((n' + 1) / 2) 2]; omega
            _ = k + w * (2 * ((n' + 1) / 2) + 1) := by rw [← Nat.mul_add]
            _ = k + w * (n' + 1) := by rw [hdiv]
        have := checkEmptyFunsMap_get? ep o (k + w) (2 * w) ((n' + 1) / 2) ho hget
        rwa [heq] at this

private structure SplitJRel (ep : Src.NatMap (List (Nat × Nat))) (B : Nat) (e₁ e₂ : JEntry) : Prop where
  id_eq : e₁.id = e₂.id
  charged_eq : e₁.charged = e₂.charged
  params_eq : e₁.params = e₂.params
  isRec_eq : e₁.isRec = e₂.isRec
  max_lt : maxCodeVar e₁.body < B
  params_lt : ∀ p ∈ e₁.params, p < B
  env_ag : ∀ v < B, e₁.env.get? v = e₂.env.get? v
  body_rel : ∃ empties nv, B ≤ nv ∧ EmptyEnvOk empties e₁.env ∧
    (splitEmptyCode (empties.filter fun e => !e₁.params.contains e.1) nv e₁.body).1 = e₂.body
  check_ok : ∃ envEmpty, EmptyEnvOk envEmpty e₁.env ∧
    checkEmptyCalls ep (envEmpty.filter fun e => !e₁.params.contains e.1) e₁.body = true

private theorem splitJRel_lookup {ep : Src.NatMap (List (Nat × Nat))} {B : Nat} (jid : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 (SplitJRel ep B) J₁ J₂ →
      match lookupJ jid J₁, lookupJ jid J₂ with
      | none, none => True
      | some (e₁, r₁), some (e₂, r₂) => SplitJRel ep B e₁ e₂ ∧ Forall2 (SplitJRel ep B) r₁ r₂
      | _, _ => False
  | [], [], .nil => trivial
  | e₁ :: r₁, e₂ :: r₂, .cons he hr => by
    simp only [lookupJ, he.id_eq]
    by_cases h : e₂.id = jid
    · simp only [h, ↓reduceIte]; exact ⟨he, hr⟩
    · simp only [h, ↓reduceIte]; exact splitJRel_lookup jid hr

private theorem splitJRel_after {ep : Src.NatMap (List (Nat × Nat))} {B : Nat}
    {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : SplitJRel ep B e₁ e₂) (hr : Forall2 (SplitJRel ep B) r₁ r₂) :
    Forall2 (SplitJRel ep B) (e₁.after r₁) (e₂.after r₂) := by
  unfold JEntry.after
  rw [he.isRec_eq]
  cases e₂.isRec with
  | true => exact .cons ⟨he.id_eq, rfl, he.params_eq, rfl, he.max_lt, he.params_lt, he.env_ag, he.body_rel, he.check_ok⟩ hr
  | false => exact hr

private theorem bindAll_agree_lt {B : Nat} :
    ∀ {ps : List Var} {vs : List Val} {ρ₁ ρ₂ : Env},
      (∀ v < B, ρ₁.get? v = ρ₂.get? v) →
      ∀ v < B, (bindAll ρ₁ ps vs).get? v = (bindAll ρ₂ ps vs).get? v
  | [], _, _, _, hag, v, hv => hag v hv
  | _ :: _, [], _, _, hag, v, hv => hag v hv
  | p :: ps, w :: ws, ρ₁, ρ₂, hag, v, hv => by
    simp only [bindAll]
    exact bindAll_agree_lt (fun z hz => by
      by_cases hzp : z = p
      · subst hzp; rw [nm_get?_insert_self, nm_get?_insert_self]
      · rw [nm_get?_insert_ne hzp, nm_get?_insert_ne hzp]; exact hag z hz) v hv

private structure FreeJRel (e₁ e₂ : JEntry) : Prop where
  id_eq : e₁.id = e₂.id
  charged_eq : e₁.charged = e₂.charged
  params_eq : e₁.params = e₂.params
  isRec_eq : e₁.isRec = e₂.isRec
  body_eq : e₁.body = e₂.body
  env_ag : ∀ y, y ∉ e₁.params → freeInCode y e₁.body = true → e₁.env.get? y = e₂.env.get? y

private theorem freeJRel_refl : ∀ J : List JEntry, Forall2 FreeJRel J J
  | [] => .nil
  | _ :: r => .cons ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩ (freeJRel_refl r)

private theorem freeJRel_lookup (jid : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 FreeJRel J₁ J₂ →
      match lookupJ jid J₁, lookupJ jid J₂ with
      | none, none => True
      | some (e₁, r₁), some (e₂, r₂) => FreeJRel e₁ e₂ ∧ Forall2 FreeJRel r₁ r₂
      | _, _ => False
  | [], [], .nil => trivial
  | e₁ :: r₁, e₂ :: r₂, .cons he hr => by
    simp only [lookupJ, he.id_eq]
    by_cases h : e₂.id = jid
    · simp only [h, ↓reduceIte]; exact ⟨he, hr⟩
    · simp only [h, ↓reduceIte]; exact freeJRel_lookup jid hr

private theorem freeJRel_after {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : FreeJRel e₁ e₂) (hr : Forall2 FreeJRel r₁ r₂) :
    Forall2 FreeJRel (e₁.after r₁) (e₂.after r₂) := by
  unfold JEntry.after
  rw [he.isRec_eq]
  cases e₂.isRec with
  | true => exact .cons ⟨he.id_eq, rfl, he.params_eq, rfl, he.body_eq, he.env_ag⟩ hr
  | false => exact hr

private theorem eval_agree_free_step (R : Program) (k : Nat)
    (hSmall : ∀ k', k' + 1 = k → ∀ ρ₁ ρ₂ J₁ J₂ c,
      (∀ y, freeInCode y c = true → ρ₁.get? y = ρ₂.get? y) →
      Forall2 FreeJRel J₁ J₂ →
      eval R k' ρ₁ J₁ c = eval R k' ρ₂ J₂ c) :
    ∀ m (c : Code) ρ₁ ρ₂ J₁ J₂, c.size + jweight J₁ ≤ m →
      (∀ y, freeInCode y c = true → ρ₁.get? y = ρ₂.get? y) →
      Forall2 FreeJRel J₁ J₂ →
      eval R k ρ₁ J₁ c = eval R k ρ₂ J₂ c := by
  intro m; induction m with
  | zero => intro c _ _ _ _ hm; have := c.size_pos; omega
  | succ m ih =>
    intro c ρ₁ ρ₂ J₁ J₂ hm hag hJ
    cases c with
    | bind y r rest =>
      cases r with
      | call g as =>
        simp only [eval]
        rw [evalArgs_agree (ρ₁ := ρ₁) (ρ₂ := ρ₂) (fun z hz => hag z (by simp [freeInCode, rhsHas, hz]))]
        cases evalArgs ρ₂ as with
        | none => rfl
        | some vs =>
          dsimp only
          cases evalCall R k g vs with
          | ok v =>
            exact ih rest (ρ₁.insert y v) (ρ₂.insert y v) J₁ J₂ (by simp [Code.size] at hm; omega)
              (fun z hz => by
                by_cases hzy : z = y
                · subst hzy; rw [nm_get?_insert_self, nm_get?_insert_self]
                · rw [nm_get?_insert_ne hzy, nm_get?_insert_ne hzy]
                  exact hag z (by simp [freeInCode, hz, bne_iff_ne, Ne.symm hzy])) hJ
          | timeout | resource _ | trap | stuck => rfl
      | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
        simp only [eval]
        rw [evalRhs_agree (ρ₁ := ρ₁) (ρ₂ := ρ₂) (fun z hz => hag z (by simp [freeInCode, hz]))]
        cases evalRhs R ρ₂ _ with
        | ok v =>
          exact ih rest (ρ₁.insert y v) (ρ₂.insert y v) J₁ J₂ (by simp [Code.size] at hm; omega)
            (fun z hz => by
              by_cases hzy : z = y
              · subst hzy; rw [nm_get?_insert_self, nm_get?_insert_self]
              · rw [nm_get?_insert_ne hzy, nm_get?_insert_ne hzy]
                exact hag z (by simp [freeInCode, hz, bne_iff_ne, Ne.symm hzy])) hJ
        | timeout | resource _ | trap | stuck => rfl
    | jp jid ps rec b rest =>
      simp only [eval]
      have hje : FreeJRel
          { id := jid, charged := false, env := ρ₁, params := ps, body := b, isRec := rec }
          { id := jid, charged := false, env := ρ₂, params := ps, body := b, isRec := rec } :=
        ⟨rfl, rfl, rfl, rfl, rfl, fun z hnp hz => by
          dsimp only at hnp hz
          have hbf : ps.contains z = false := by
            cases hc : ps.contains z with
            | false => rfl
            | true => exact False.elim (hnp (List.contains_iff_mem.mp hc))
          exact hag z (by simp only [freeInCode, hbf, Bool.not_false, Bool.true_and, hz, Bool.true_or])⟩
      exact ih rest ρ₁ ρ₂ _ _ (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega)
        (fun z hz => hag z (by simp [freeInCode, hz])) (.cons hje hJ)
    | jmp jid as =>
      simp only [eval]
      rw [evalArgs_agree (ρ₁ := ρ₁) (ρ₂ := ρ₂) (fun z hz => hag z (by simp [freeInCode, hz]))]
      have hlu := freeJRel_lookup jid hJ
      cases hl1 : lookupJ jid J₁ with
      | none =>
        rw [hl1] at hlu
        cases hl2 : lookupJ jid J₂ with
        | none => rfl
        | some _ => rw [hl2] at hlu; exact False.elim hlu
      | some p1 =>
        obtain ⟨e₁, r₁⟩ := p1
        rw [hl1] at hlu
        cases hl2 : lookupJ jid J₂ with
        | none => rw [hl2] at hlu; exact False.elim hlu
        | some p2 =>
          obtain ⟨e₂, r₂⟩ := p2
          rw [hl2] at hlu
          obtain ⟨hje, hr⟩ := hlu
          cases evalArgs ρ₂ as with
          | none => rfl
          | some vs =>
            dsimp only
            simp only [hje.params_eq, hje.charged_eq, ← hje.body_eq]
            by_cases hlen : vs.length = e₂.params.length
            · simp only [hlen, ↓reduceIte]
              have hlen1 : vs.length = e₁.params.length := hlen.trans (congrArg List.length hje.params_eq.symm)
              have hag' := bindAll_agree_free hlen1 (fun y hnp hy => hje.env_ag y (by simpa using hnp) hy)
              cases hch : e₂.charged with
              | true =>
                cases k with
                | zero => rfl
                | succ k0 =>
                  rw [← hje.params_eq]
                  exact hSmall k0 rfl _ _ _ _ e₁.body hag' (freeJRel_after hje hr)
              | false =>
                have hch1 : e₁.charged = false := hje.charged_eq.trans hch
                have hw := lookupJ_weight jid hl1
                have hwa : jweight (e₁.after r₁) = jweight r₁ := e₁.jweight_after r₁
                rw [← hje.params_eq]
                exact ih e₁.body _ _ (e₁.after r₁) (e₂.after r₂)
                  (by simp [Code.size, JEntry.weight, hch1] at hm hw ⊢; omega)
                  hag' (freeJRel_after hje hr)
            · simp only [hlen, ↓reduceIte]
    | case s alts d =>
      simp only [eval, hag s (by simp [freeInCode])]
      cases ρ₂.get? s with
      | none => rfl
      | some v =>
        dsimp only
        cases v.asCtor R.known with
        | none => rfl
        | some kv =>
          obtain ⟨key, _⟩ := kv
          dsimp only
          have hA : ∀ as', (∀ z, freeInAlts z as' = true → ρ₁.get? z = ρ₂.get? z) →
              Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              evalAlts R k ρ₁ J₁ key as' d = evalAlts R k ρ₂ J₂ key as' d := by
            intro as'; induction as' with
            | nil =>
              intro _ hsz; cases d with
              | none => simp only [evalAlts]
              | some dc =>
                simp only [evalAlts]
                exact ih dc ρ₁ ρ₂ J₁ J₂ (by simp [Code.optSize] at hsz; omega)
                  (fun z hz => hag z (by simp [freeInCode, freeInOpt, hz])) hJ
            | cons alt rA ihA =>
              cases alt with
              | mk ak ab =>
                intro ha hsz; simp only [evalAlts]
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte]
                  exact ih ab ρ₁ ρ₂ J₁ J₂ (by simp [Code.altsSize] at hsz; omega)
                    (fun z hz => ha z (by simp [freeInAlts, hz])) hJ
                · simp only [hkeq, ↓reduceIte]
                  exact ihA (fun z hz => ha z (by simp [freeInAlts, hz]))
                    (by simp [Code.altsSize] at hsz; omega)
          exact hA alts (fun z hz => hag z (by simp [freeInCode, hz])) (by simp [Code.size] at hm; omega)
    | ret a =>
      simp only [eval]
      rw [arg_eval_agree (ρ₁ := ρ₁) (ρ₂ := ρ₂) (fun z hz => hag z (by simp [freeInCode, hz]))]
    | tcall g as =>
      simp only [eval]
      rw [evalArgs_agree (ρ₁ := ρ₁) (ρ₂ := ρ₂) (fun z hz => hag z (by simp [freeInCode, hz]))]
    | trap => simp only [eval]

private theorem eval_agree_free (R : Program) :
    ∀ k ρ₁ ρ₂ J₁ J₂ c,
      (∀ y, freeInCode y c = true → ρ₁.get? y = ρ₂.get? y) →
      Forall2 FreeJRel J₁ J₂ →
      eval R k ρ₁ J₁ c = eval R k ρ₂ J₂ c := by
  intro k; induction k with
  | zero =>
    intro ρ₁ ρ₂ J₁ J₂ c hag hJ
    exact eval_agree_free_step R 0 (fun _ h => nomatch h) (c.size + jweight J₁) c ρ₁ ρ₂ J₁ J₂
      (Nat.le_refl _) hag hJ
  | succ k0 ih =>
    intro ρ₁ ρ₂ J₁ J₂ c hag hJ
    exact eval_agree_free_step R (k0 + 1) (fun k' hk => by cases hk; exact ih)
      (c.size + jweight J₁) c ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hag hJ

private theorem eval_splitEmpty_step (ep : Src.NatMap (List (Nat × Nat)))
    (P : Program) (B : Nat) (k : Nat)
    (hCallId : ∀ g vs, EmptyArgsOk ep g vs →
      Result.Refines Eq (evalCall P k g vs) (evalCall (splitEmptyProgWith ep P) k g vs))
    (hSmall : ∀ k', k' + 1 = k → ∀ empties envEmpty nv ρ₁ ρ₂ J₁ J₂ code,
      B ≤ nv → maxCodeVar code < B → EmptyEnvOk empties ρ₁ → EmptyEnvOk envEmpty ρ₁ →
      checkEmptyCalls ep envEmpty code = true →
      (∀ v < B, ρ₁.get? v = ρ₂.get? v) →
      Forall2 (SplitJRel ep B) J₁ J₂ →
      Result.Refines Eq (eval P k' ρ₁ J₁ code)
        (eval (splitEmptyProgWith ep P) k' ρ₂ J₂ (splitEmptyCode empties nv code).1)) :
    ∀ m (code : Code) empties envEmpty nv ρ₁ ρ₂ J₁ J₂,
      code.size + jweight J₁ ≤ m →
      B ≤ nv → maxCodeVar code < B → EmptyEnvOk empties ρ₁ → EmptyEnvOk envEmpty ρ₁ →
      checkEmptyCalls ep envEmpty code = true →
      (∀ v < B, ρ₁.get? v = ρ₂.get? v) →
      Forall2 (SplitJRel ep B) J₁ J₂ →
      Result.Refines Eq (eval P k ρ₁ J₁ code)
        (eval (splitEmptyProgWith ep P) k ρ₂ J₂ (splitEmptyCode empties nv code).1) := by
  let R := splitEmptyProgWith ep P
  intro m; induction m with
  | zero => intro code _ _ _ _ _ _ _ hm; have := code.size_pos; omega
  | succ m ih =>
    intro code empties envEmpty nv ρ₁ ρ₂ J₁ J₂ hm hB hmax hemp hempE hchk hag hJ
    cases code with
    | bind x r rest =>
      have hmaxR : maxRhsVar r < B := by simp [maxCodeVar] at hmax; omega
      have hmaxK : maxCodeVar rest < B := by simp [maxCodeVar] at hmax; omega
      have hGeneric : ∀ (r' : Rhs) (binds : List (Var × Nat)) (nv1 : Nat),
          splitRhs empties nv r = (r', binds, nv1) →
          (∀ v, evalRhs P ρ₁ r = .ok v → ∃ envE', EmptyEnvOk envE' (ρ₁.insert x v) ∧ checkEmptyCalls ep envE' rest = true) →
          (∀ g as, r = .call g as → checkEmptyCallArgs ep envEmpty g as = true ∧ checkEmptyCalls ep (envEmpty.filter (·.1 != x)) rest = true) →
          Result.Refines Eq (eval P k ρ₁ J₁ (.bind x r rest))
            (eval R k ρ₂ J₂ (wrapEmpties binds (.bind x r' (splitEmptyCode (empties.filter (·.1 != x)) nv1 rest).1))) := by
        intro r' binds nv1 hsr hNext hCallChk
        rw [eval_wrapEmpties]
        obtain ⟨hle1, hge1, hrEq⟩ := splitRhs_spec ep P hemp hag hB hmaxR hsr
        have hagB : ∀ v < B, ρ₁.get? v = (bindEmpties ρ₂ binds).get? v := fun v hv => by
          rw [bindEmpties_get?_lt (fun p hp => Nat.le_trans hB (hge1 p hp)) v hv]; exact hag v hv
        cases r with
        | call g as =>
          obtain ⟨hca, hckR⟩ := hCallChk g as rfl
          simp only [splitRhs] at hsr
          generalize hsa : splitArgs empties nv as = p at hsr
          obtain ⟨as', bds', nv1'⟩ := p; simp at hsr; obtain ⟨rfl, rfl, rfl⟩ := hsr
          obtain ⟨_, _, hargsEq⟩ := splitArgs_spec hemp hag hB (by simpa [maxRhsVar] using hmaxR) hsa
          simp only [eval, hargsEq]
          cases hevAs : evalArgs ρ₁ as with
          | none => exact .stuck
          | some vs =>
            have hArgsOk : EmptyArgsOk ep g vs := checkEmptyCallArgs_spec hca hempE hevAs
            apply refines_match (hCallId g vs hArgsOk)
            intro v _ _
            exact ih rest (empties.filter (·.1 != x)) (envEmpty.filter (·.1 != x)) nv1'
              (ρ₁.insert x v) ((bindEmpties ρ₂ bds').insert x v) J₁ J₂ (by simp [Code.size] at hm; omega)
              (Nat.le_trans hB hle1) hmaxK (emptyEnvOk_filter hemp x v) (emptyEnvOk_filter hempE x v) hckR
              (fun z hz => by
                by_cases hzx : z = x
                · subst hzx; rw [nm_get?_insert_self, nm_get?_insert_self]
                · rw [nm_get?_insert_ne hzx, nm_get?_insert_ne hzx]; exact hagB z hz) hJ
        | arg a =>
          simp only [splitRhs] at hsr
          generalize hsa : splitArgs empties nv [a] = p at hsr
          obtain ⟨as', bds', nv1'⟩ := p; simp at hsr; obtain ⟨rfl, rfl, rfl⟩ := hsr
          simp only [eval]
          rw [hrEq]
          cases hev : evalRhs P ρ₁ (.arg a) with
          | ok v =>
            obtain ⟨envE', hempE', hckR⟩ := hNext v hev
            exact ih rest (empties.filter (·.1 != x)) envE' nv1' (ρ₁.insert x v)
              ((bindEmpties ρ₂ bds').insert x v) J₁ J₂ (by simp [Code.size] at hm; omega)
              (Nat.le_trans hB hle1) hmaxK (emptyEnvOk_filter hemp x v) hempE' hckR
              (fun z hz => by
                by_cases hzx : z = x
                · subst hzx; rw [nm_get?_insert_self, nm_get?_insert_self]
                · rw [nm_get?_insert_ne hzx, nm_get?_insert_ne hzx]; exact hagB z hz) hJ
          | timeout => exact .timeout
          | resource e => exact .resource e
          | trap => exact .trap
          | stuck => exact .stuck
        | ctor c as =>
          simp only [splitRhs] at hsr
          generalize hsa : splitArgs empties nv as = p at hsr
          obtain ⟨as', bds', nv1'⟩ := p; simp at hsr; obtain ⟨rfl, rfl, rfl⟩ := hsr
          simp only [eval]
          rw [hrEq]
          cases hev : evalRhs P ρ₁ (.ctor c as) with
          | ok v =>
            obtain ⟨envE', hempE', hckR⟩ := hNext v hev
            exact ih rest (empties.filter (·.1 != x)) envE' nv1' (ρ₁.insert x v)
              ((bindEmpties ρ₂ bds').insert x v) J₁ J₂ (by simp [Code.size] at hm; omega)
              (Nat.le_trans hB hle1) hmaxK (emptyEnvOk_filter hemp x v) hempE' hckR
              (fun z hz => by
                by_cases hzx : z = x
                · subst hzx; rw [nm_get?_insert_self, nm_get?_insert_self]
                · rw [nm_get?_insert_ne hzx, nm_get?_insert_ne hzx]; exact hagB z hz) hJ
          | timeout => exact .timeout
          | resource e => exact .resource e
          | trap => exact .trap
          | stuck => exact .stuck
        | proj y ck i =>
          simp only [splitRhs, Prod.mk.injEq] at hsr
          obtain ⟨rfl, rfl, rfl⟩ := hsr
          simp only [eval]
          rw [hrEq]
          cases hev : evalRhs P ρ₁ (.proj y ck i) with
          | ok v =>
            obtain ⟨envE', hempE', hckR⟩ := hNext v hev
            exact ih rest (empties.filter (·.1 != x)) envE' nv (ρ₁.insert x v)
              ((bindEmpties ρ₂ []).insert x v) J₁ J₂ (by simp [Code.size] at hm; omega)
              hB hmaxK (emptyEnvOk_filter hemp x v) hempE' hckR
              (fun z hz => by
                by_cases hzx : z = x
                · subst hzx; rw [nm_get?_insert_self, nm_get?_insert_self]
                · rw [nm_get?_insert_ne hzx, nm_get?_insert_ne hzx]; exact hagB z hz) hJ
          | timeout => exact .timeout
          | resource e => exact .resource e
          | trap => exact .trap
          | stuck => exact .stuck
        | prim op as =>
          simp only [splitRhs] at hsr
          generalize hsa : splitArgs empties nv as = p at hsr
          obtain ⟨as', bds', nv1'⟩ := p; simp at hsr; obtain ⟨rfl, rfl, rfl⟩ := hsr
          simp only [eval]
          rw [hrEq]
          cases hev : evalRhs P ρ₁ (.prim op as) with
          | ok v =>
            obtain ⟨envE', hempE', hckR⟩ := hNext v hev
            exact ih rest (empties.filter (·.1 != x)) envE' nv1' (ρ₁.insert x v)
              ((bindEmpties ρ₂ bds').insert x v) J₁ J₂ (by simp [Code.size] at hm; omega)
              (Nat.le_trans hB hle1) hmaxK (emptyEnvOk_filter hemp x v) hempE' hckR
              (fun z hz => by
                by_cases hzx : z = x
                · subst hzx; rw [nm_get?_insert_self, nm_get?_insert_self]
                · rw [nm_get?_insert_ne hzx, nm_get?_insert_ne hzx]; exact hagB z hz) hJ
          | timeout => exact .timeout
          | resource e => exact .resource e
          | trap => exact .trap
          | stuck => exact .stuck
      -- Dispatch on whether `r` is `.prim (.arr .empty) [.lit (.nat cap)]`
      cases r with
      | prim op as =>
        cases op with
        | arr aop =>
          cases aop with
          | empty =>
            cases as with
            | cons a tail =>
              cases a with
              | lit l =>
                cases l with
                | nat cap =>
                  cases tail with
                  | nil =>
                    simp only [checkEmptyCalls] at hchk
                    have hempE' : EmptyEnvOk ((x, cap) :: envEmpty.filter (·.1 != x))
                        (ρ₁.insert x (.ctor (arrInfo 0) [])) := by
                      intro y c' hmem
                      rcases List.mem_cons.mp hmem with heq | htail
                      · cases heq; exact nm_get?_insert_self _ _ _
                      · exact emptyEnvOk_filter hempE x (.ctor (arrInfo 0) []) y c' htail
                    simp only [splitEmptyCode]
                    by_cases hcnt : countUsesCode x rest ≥ 2
                    · simp only [hcnt, ↓reduceIte]
                      have hemp' : EmptyEnvOk ((x, cap) :: empties.filter (·.1 != x))
                          (ρ₁.insert x (.ctor (arrInfo 0) [])) := by
                        intro y c' hmem
                        rcases List.mem_cons.mp hmem with heq | htail
                        · cases heq; exact nm_get?_insert_self _ _ _
                        · exact emptyEnvOk_filter hemp x (.ctor (arrInfo 0) []) y c' htail
                      by_cases hfree : (!freeInCode x (splitEmptyCode ((x, cap) :: empties.filter (·.1 != x)) nv rest).1) = true
                      · simp only [hfree, ↓reduceIte]
                        simp only [Bool.not_eq_true'] at hfree
                        simp only [eval, evalRhs_arrEmpty_lit]
                        have hdrop := ih rest ((x, cap) :: empties.filter (·.1 != x))
                          ((x, cap) :: envEmpty.filter (·.1 != x)) nv
                          (ρ₁.insert x (.ctor (arrInfo 0) [])) (ρ₂.insert x (.ctor (arrInfo 0) [])) J₁ J₂
                          (by simp [Code.size] at hm; omega) hB hmaxK hemp' hempE' hchk
                          (fun z hz => by
                            by_cases hzx : z = x
                            · subst hzx; rw [nm_get?_insert_self, nm_get?_insert_self]
                            · rw [nm_get?_insert_ne hzx, nm_get?_insert_ne hzx]; exact hag z hz) hJ
                        rw [← eval_agree_free R k (ρ₂.insert x (.ctor (arrInfo 0) [])) ρ₂ J₂ J₂ _
                          (fun y hy => by
                            have hyx : y ≠ x := fun h => by subst h; rw [hy] at hfree; cases hfree
                            exact nm_get?_insert_ne hyx) (freeJRel_refl J₂)]
                        exact hdrop
                      · simp only [hfree, Bool.false_eq_true, ↓reduceIte]
                        simp only [eval, evalRhs_arrEmpty_lit]
                        exact ih rest ((x, cap) :: empties.filter (·.1 != x))
                          ((x, cap) :: envEmpty.filter (·.1 != x)) nv
                          (ρ₁.insert x (.ctor (arrInfo 0) [])) (ρ₂.insert x (.ctor (arrInfo 0) [])) J₁ J₂
                          (by simp [Code.size] at hm; omega) hB hmaxK hemp' hempE' hchk
                          (fun z hz => by
                            by_cases hzx : z = x
                            · subst hzx; rw [nm_get?_insert_self, nm_get?_insert_self]
                            · rw [nm_get?_insert_ne hzx, nm_get?_insert_ne hzx]; exact hag z hz) hJ
                    · simp only [hcnt, ↓reduceIte]
                      simp only [eval, evalRhs_arrEmpty_lit]
                      exact ih rest (empties.filter (·.1 != x))
                        ((x, cap) :: envEmpty.filter (·.1 != x)) nv
                        (ρ₁.insert x (.ctor (arrInfo 0) [])) (ρ₂.insert x (.ctor (arrInfo 0) [])) J₁ J₂
                        (by simp [Code.size] at hm; omega) hB hmaxK
                        (emptyEnvOk_filter hemp x (.ctor (arrInfo 0) [])) hempE' hchk
                        (fun z hz => by
                          by_cases hzx : z = x
                          · subst hzx; rw [nm_get?_insert_self, nm_get?_insert_self]
                          · rw [nm_get?_insert_ne hzx, nm_get?_insert_ne hzx]; exact hag z hz) hJ
                  | cons _ _ =>
                    exact hGeneric _ _ _ rfl (fun v _ => ⟨_, emptyEnvOk_filter hempE x v, hchk⟩) (fun _ _ h => nomatch h)
                | str _ =>
                  exact hGeneric _ _ _ rfl (fun v _ => ⟨_, emptyEnvOk_filter hempE x v, hchk⟩) (fun _ _ h => nomatch h)
              | var _ | erased =>
                exact hGeneric _ _ _ rfl (fun v _ => ⟨_, emptyEnvOk_filter hempE x v, hchk⟩) (fun _ _ h => nomatch h)
            | nil =>
              exact hGeneric _ _ _ rfl (fun v _ => ⟨_, emptyEnvOk_filter hempE x v, hchk⟩) (fun _ _ h => nomatch h)
          | _ =>
            exact hGeneric _ _ _ rfl (fun v _ => ⟨_, emptyEnvOk_filter hempE x v, hchk⟩) (fun _ _ h => nomatch h)
        | _ =>
          exact hGeneric _ _ _ rfl (fun v _ => ⟨_, emptyEnvOk_filter hempE x v, hchk⟩) (fun _ _ h => nomatch h)
      | arg a =>
        cases a with
        | var y =>
          simp only [checkEmptyCalls] at hchk
          exact hGeneric _ _ _ rfl (fun v hev => by
            cases hlu : lookupEmpty y envEmpty with
            | none =>
              rw [hlu] at hchk
              exact ⟨envEmpty.filter (·.1 != x), emptyEnvOk_filter hempE x v, hchk⟩
            | some cap =>
              rw [hlu] at hchk
              have hρy : ρ₁.get? y = some (.ctor (arrInfo 0) []) := hempE y cap (lookupEmpty_mem hlu)
              simp only [evalRhs, Arg.eval, hρy, Result.ofOption, Result.ok.injEq] at hev
              subst hev
              refine ⟨(x, cap) :: envEmpty.filter (·.1 != x), ?_, hchk⟩
              intro z c' hmem
              rcases List.mem_cons.mp hmem with heq | htail
              · cases heq; exact nm_get?_insert_self _ _ _
              · exact emptyEnvOk_filter hempE x (.ctor (arrInfo 0) []) z c' htail)
            (fun _ _ h => nomatch h)
        | lit _ | erased =>
          exact hGeneric _ _ _ rfl (fun v _ => ⟨_, emptyEnvOk_filter hempE x v, hchk⟩) (fun _ _ h => nomatch h)
      | call g as =>
        simp only [checkEmptyCalls, Bool.and_eq_true] at hchk
        exact hGeneric _ _ _ rfl (fun v _ => ⟨_, emptyEnvOk_filter hempE x v, hchk.2⟩)
          (fun g' as' h => by cases h; exact hchk)
      | ctor _ _ | proj _ _ _ =>
        exact hGeneric _ _ _ rfl (fun v _ => ⟨_, emptyEnvOk_filter hempE x v, hchk⟩) (fun _ _ h => nomatch h)
    | jp jid ps rec b rest =>
      have hmaxB : maxCodeVar b < B := by simp only [maxCodeVar, Nat.max_lt] at hmax; exact hmax.2.1
      have hmaxK : maxCodeVar rest < B := by simp only [maxCodeVar, Nat.max_lt] at hmax; exact hmax.2.2
      have hpsLt : ∀ p ∈ ps, p < B := by
        intro p hp
        have h1 : p ≤ ps.foldl max 0 := foldl_max_mem hp
        have h2 : ps.foldl max 0 < B := by simp only [maxCodeVar, Nat.max_lt] at hmax; exact hmax.1
        exact Nat.lt_of_le_of_lt h1 h2
      simp only [checkEmptyCalls, Bool.and_eq_true] at hchk
      simp only [splitEmptyCode, eval]
      have hje : SplitJRel ep B
          { id := jid, charged := false, env := ρ₁, params := ps, body := b, isRec := rec }
          { id := jid, charged := false, env := ρ₂, params := ps,
            body := (splitEmptyCode (empties.filter fun e => !ps.contains e.1) nv b).1, isRec := rec } :=
        ⟨rfl, rfl, rfl, rfl, hmaxB, hpsLt, hag, ⟨empties, nv, hB, hemp, rfl⟩, ⟨envEmpty, hempE, hchk.1⟩⟩
      exact ih rest empties envEmpty (splitEmptyCode (empties.filter fun e => !ps.contains e.1) nv b).2 ρ₁ ρ₂ _ _
        (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega)
        (Nat.le_trans hB (splitEmptyCode_nv_le _ nv b)) hmaxK hemp hempE hchk.2 hag (.cons hje hJ)
    | jmp jid as =>
      have hmaxA : maxArgsVar as < B := by simpa [maxCodeVar] using hmax
      simp only [splitEmptyCode]
      generalize hsa : splitArgs empties nv as = p
      obtain ⟨as', binds, nv1⟩ := p
      rw [eval_wrapEmpties]
      obtain ⟨_, _, hargsEq⟩ := splitArgs_spec hemp hag hB hmaxA hsa
      simp only [eval, hargsEq]
      have hlu := splitJRel_lookup jid hJ
      cases hl1 : lookupJ jid J₁ with
      | none =>
        rw [hl1] at hlu
        cases hl2 : lookupJ jid J₂ with
        | none => exact .stuck
        | some _ => rw [hl2] at hlu; exact False.elim hlu
      | some p1 =>
        obtain ⟨e₁, r₁⟩ := p1
        rw [hl1] at hlu
        cases hl2 : lookupJ jid J₂ with
        | none => rw [hl2] at hlu; exact False.elim hlu
        | some p2 =>
          obtain ⟨e₂, r₂⟩ := p2
          rw [hl2] at hlu
          obtain ⟨hje, hr⟩ := hlu
          cases evalArgs ρ₁ as with
          | none => exact .stuck
          | some vs =>
            dsimp only
            simp only [hje.params_eq, hje.charged_eq]
            by_cases hlen : vs.length = e₂.params.length
            · simp only [hlen, ↓reduceIte]
              obtain ⟨empJ, nvJ, hBJ, hempJ, hbodyEq⟩ := hje.body_rel
              obtain ⟨envEJ, hempEJ, hchkJ⟩ := hje.check_ok
              rw [← hbodyEq]
              have hemp' := emptyEnvOk_filter_bindAll (ps := e₁.params) (vs := vs) hempJ
              have hempE' := emptyEnvOk_filter_bindAll (ps := e₁.params) (vs := vs) hempEJ
              have hag' := bindAll_agree_lt (ps := e₁.params) (vs := vs) hje.env_ag
              cases hch : e₂.charged with
              | true =>
                cases k with
                | zero => exact .timeout
                | succ k0 =>
                  rw [← hje.params_eq]
                  exact hSmall k0 rfl _ _ nvJ (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                    (e₁.after r₁) (e₂.after r₂) e₁.body hBJ hje.max_lt hemp' hempE' hchkJ hag'
                    (splitJRel_after hje hr)
              | false =>
                have hch1 : e₁.charged = false := hje.charged_eq.trans hch
                have hw := lookupJ_weight jid hl1
                have hwa : jweight (e₁.after r₁) = jweight r₁ := e₁.jweight_after r₁
                rw [← hje.params_eq]
                exact ih e₁.body _ _ nvJ (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                  (e₁.after r₁) (e₂.after r₂)
                  (by simp [Code.size, JEntry.weight, hch1] at hm hw ⊢; omega)
                  hBJ hje.max_lt hemp' hempE' hchkJ hag' (splitJRel_after hje hr)
            · simp only [hlen, ↓reduceIte]; exact .stuck
    | case s alts d =>
      have hsB : s < B := by simp only [maxCodeVar, Nat.max_lt] at hmax; exact hmax.1
      simp only [checkEmptyCalls, Bool.and_eq_true] at hchk
      simp only [splitEmptyCode, eval, splitEmptyProgWith_known, hag s hsB]
      cases ρ₂.get? s with
      | none => exact .stuck
      | some v =>
        dsimp only
        cases v.asCtor P.known with
        | none => exact .stuck
        | some kv =>
          obtain ⟨key, _⟩ := kv
          dsimp only
          have hA : ∀ (as' : List Alt) (nv0 : Nat), B ≤ nv0 →
              maxAltsVar as' < B → maxOptVar d < B →
              checkEmptyCallsAlts ep envEmpty as' = true →
              checkEmptyCallsOpt ep envEmpty d = true →
              Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              Result.Refines Eq (evalAlts P k ρ₁ J₁ key as' d)
                (evalAlts R k ρ₂ J₂ key (splitEmptyAlts empties nv0 as').1
                  (splitEmptyOpt empties (splitEmptyAlts empties nv0 as').2 d).1) := by
            intro as'; induction as' with
            | nil =>
              intro nv0 hB0 _ hmaxD _ hchkD hsz
              simp only [splitEmptyAlts]
              cases d with
              | none => simp only [splitEmptyOpt, evalAlts]; exact .stuck
              | some dc =>
                simp only [splitEmptyOpt, evalAlts]
                exact ih dc empties envEmpty nv0 ρ₁ ρ₂ J₁ J₂ (by simp [Code.optSize] at hsz; omega)
                  hB0 (by simpa [maxOptVar] using hmaxD) hemp hempE hchkD hag hJ
            | cons alt rA ihA =>
              cases alt with
              | mk ak ab =>
                intro nv0 hB0 hmaxA hmaxD hchkA hchkD hsz
                have hmaxAb : maxCodeVar ab < B := by simp [maxAltsVar] at hmaxA; omega
                have hmaxRa : maxAltsVar rA < B := by simp [maxAltsVar] at hmaxA; omega
                simp only [checkEmptyCallsAlts, Bool.and_eq_true] at hchkA
                simp only [splitEmptyAlts, evalAlts]
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte]
                  exact ih ab empties envEmpty nv0 ρ₁ ρ₂ J₁ J₂ (by simp [Code.altsSize] at hsz; omega)
                    hB0 hmaxAb hemp hempE hchkA.1 hag hJ
                · simp only [hkeq, ↓reduceIte]
                  exact ihA (splitEmptyCode empties nv0 ab).2
                    (Nat.le_trans hB0 (splitEmptyCode_nv_le empties nv0 ab)) hmaxRa hmaxD
                    hchkA.2 hchkD (by simp [Code.altsSize] at hsz; omega)
          have hmaxAlts : maxAltsVar alts < B := by simp [maxCodeVar] at hmax; omega
          have hmaxD : maxOptVar d < B := by simp [maxCodeVar] at hmax; omega
          exact hA alts nv hB hmaxAlts hmaxD hchk.1 hchk.2 (by simp [Code.size] at hm; omega)
    | ret a =>
      have hmaxA : maxArgVar a < B := by simpa [maxCodeVar] using hmax
      simp only [splitEmptyCode]
      generalize hsa : splitArgs empties nv [a] = p
      obtain ⟨as', binds, nv1⟩ := p
      rw [eval_wrapEmpties]
      obtain ⟨_, _, hev⟩ := splitArgs_headD_spec hemp hag hB hmaxA hsa
      have hheadEq : as'.headD a = as'.head?.getD a := by cases as' <;> rfl
      simp only [eval, hheadEq, hev]
      exact Result.Refines.refl (fun _ => rfl)
    | tcall g as =>
      have hmaxA : maxArgsVar as < B := by simpa [maxCodeVar] using hmax
      simp only [checkEmptyCalls] at hchk
      simp only [splitEmptyCode]
      generalize hsa : splitArgs empties nv as = p
      obtain ⟨as', binds, nv1⟩ := p
      rw [eval_wrapEmpties]
      obtain ⟨_, _, hargsEq⟩ := splitArgs_spec hemp hag hB hmaxA hsa
      simp only [eval, hargsEq]
      cases hevAs : evalArgs ρ₁ as with
      | none => exact .stuck
      | some vs => exact hCallId g vs (checkEmptyCallArgs_spec hchk hempE hevAs)
    | trap => simp only [splitEmptyCode, eval]; exact .trap

private theorem splitEmptyProgWith_ind (ep : Src.NatMap (List (Nat × Nat))) (P : Program)
    (hvalid : emptyParamsValid P ep = true) :
    ∀ k : Nat,
      (∀ g vs, EmptyArgsOk ep g vs →
        Result.Refines Eq (evalCall P k g vs) (evalCall (splitEmptyProgWith ep P) k g vs)) ∧
      (∀ B empties envEmpty nv ρ₁ ρ₂ J₁ J₂ c,
        B ≤ nv → maxCodeVar c < B → EmptyEnvOk empties ρ₁ → EmptyEnvOk envEmpty ρ₁ →
        checkEmptyCalls ep envEmpty c = true →
        (∀ v < B, ρ₁.get? v = ρ₂.get? v) →
        Forall2 (SplitJRel ep B) J₁ J₂ →
        Result.Refines Eq (eval P k ρ₁ J₁ c)
          (eval (splitEmptyProgWith ep P) k ρ₂ J₂ (splitEmptyCode empties nv c).1)) := by
  have hFuns : checkEmptyFunsMap ep 0 1 P.funs = true :=
    (Bool.and_eq_true .. |>.mp hvalid).2
  intro k; induction k with
  | zero =>
    have hCall0 : ∀ g vs, EmptyArgsOk ep g vs →
        Result.Refines Eq (evalCall P 0 g vs) (evalCall (splitEmptyProgWith ep P) 0 g vs) := by
      intro g vs _; simp only [evalCall, splitEmptyProgWith_fun?]
      cases hfd : P.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some, splitEmptyFunWith]
        by_cases hlen : vs.length = fd.params.length <;> simp [hlen]
        · exact .timeout
        · exact .stuck
    exact ⟨hCall0, fun B empties envEmpty nv ρ₁ ρ₂ J₁ J₂ c hB hmax hemp hempE hchk hag hJ =>
      eval_splitEmpty_step ep P B 0 hCall0 (fun _ h => nomatch h)
        (c.size + jweight J₁) c empties envEmpty nv ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hB hmax hemp hempE hchk hag hJ⟩
  | succ k0 ih =>
    have hCallS : ∀ g vs, EmptyArgsOk ep g vs →
        Result.Refines Eq (evalCall P (k0 + 1) g vs)
          (evalCall (splitEmptyProgWith ep P) (k0 + 1) g vs) := by
      intro g vs hArgsOk; simp only [evalCall, splitEmptyProgWith_fun?]
      cases hfd : P.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some, splitEmptyFunWith]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          have hfSpec := checkEmptyFunsMap_get? ep P.funs 0 1 g hFuns hfd
          simp only [Nat.one_mul, Nat.zero_add] at hfSpec
          obtain ⟨hSpecsOk, hBodyChk⟩ := hfSpec
          have hempInit : EmptyEnvOk (seedEmpties fd (ep.getD g []))
              (bindAll .leaf (fd.params.map (·.1)) vs) := by
            rcases hSpecsOk with hempty | ⟨hdist, _⟩
            · rw [hempty]; intro _ _ hm; cases hm
            · exact seedEmpties_envOk hdist hlen hArgsOk
          exact ih.2 (freshBase fd) (seedEmpties fd (ep.getD g [])) (seedEmpties fd (ep.getD g []))
            (freshBase fd) _ _ [] [] fd.body (Nat.le_refl _)
            (freshBase_gt_body fd) hempInit hempInit hBodyChk (fun _ _ => rfl) .nil
        · simp only [hlen, ↓reduceIte]; exact .stuck
    exact ⟨hCallS, fun B empties envEmpty nv ρ₁ ρ₂ J₁ J₂ c hB hmax hemp hempE hchk hag hJ =>
      eval_splitEmpty_step ep P B (k0 + 1) hCallS (fun k' hk => by cases hk; exact ih.2 B)
        (c.size + jweight J₁) c empties envEmpty nv ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hB hmax hemp hempE hchk hag hJ⟩

theorem splitEmptyProgWith_call_sim (ep : Src.NatMap (List (Nat × Nat))) (P : Program)
    (hvalid : emptyParamsValid P ep = true) (f : FunId) (vs : List Val)
    (hArgsOk : EmptyArgsOk ep f vs) :
    Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (splitEmptyProgWith ep P) k f vs) where
  forward k _ := ⟨k, (splitEmptyProgWith_ind ep P hvalid k).1 f vs hArgsOk⟩
  timeout k h := by
    have hr := (splitEmptyProgWith_ind ep P hvalid k).1 f vs hArgsOk
    change evalCall P k f vs = .timeout at h
    rw [h] at hr
    exact Result.Refines.timeout_iff.mp hr

theorem splitEmptyProg_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (splitEmptyProg P) i) := by
  let ep := if emptyParamsValid P (inferEmptyParams P) then inferEmptyParams P else .leaf
  have hvalid : emptyParamsValid P ep = true := by
    dsimp only [ep]
    split
    · assumption
    · exact emptyParamsValid_leaf P
  have hExpEmpty : ∀ f ∈ P.exports, ep.getD f [] = [] := by
    have hExp := (Bool.and_eq_true .. |>.mp hvalid).1
    intro f hf
    exact List.isEmpty_iff.mp (List.all_eq_true.mp hExp f hf)
  obtain ⟨r, ns⟩ := i
  show Sim Eq id (firRun P (r, ns)) (firRun (splitEmptyProgWith ep P) (r, ns))
  unfold firRun
  rw [splitEmptyProgWith_exports]
  cases hexp : P.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    have hfMem : f ∈ P.exports := List.mem_of_getElem? hexp
    have hfEmpty : ep.getD f [] = [] := hExpEmpty f hfMem
    have hArgsAny : ∀ vs, EmptyArgsOk ep f vs := fun _ _ _ hm => by rw [hfEmpty] at hm; cases hm
    dsimp only
    cases hfd : P.fun? f with
    | none =>
      dsimp only
      exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      dsimp only
      rw [splitEmptyProgWith_fun?, hfd]
      dsimp only [Option.map_some, splitEmptyFunWith]
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]
        exact splitEmptyProgWith_call_sim ep P hvalid f (litArgs ns) (hArgsAny _)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
          · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun k h => h)
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          exact Sim.bindStuck
            (splitEmptyProgWith_call_sim ep P hvalid f (litArgs (ns.take fd.params.length)) (hArgsAny _))
            fun _ _ _ => rfl

theorem splitEmptyProg_fun_params (P : Program) {f : FunId} {fd : Fun} (hfd : P.fun? f = some fd) :
    ∃ fd', (splitEmptyProg P).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  unfold splitEmptyProg
  refine ⟨splitEmptyFunWith _ f fd, by rw [splitEmptyProgWith_fun?, hfd]; rfl, ?_⟩
  simp only [splitEmptyFunWith]

theorem splitEmptyProg_export_call_sim (P : Program) (f : FunId) (hf : f ∈ P.exports)
    (vs : List Val) :
    Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (splitEmptyProg P) k f vs) := by
  let ep := if emptyParamsValid P (inferEmptyParams P) then inferEmptyParams P else .leaf
  have hvalid : emptyParamsValid P ep = true := by
    dsimp only [ep]
    split
    · assumption
    · exact emptyParamsValid_leaf P
  have hfEmpty : ep.getD f [] = [] :=
    List.isEmpty_iff.mp (List.all_eq_true.mp (Bool.and_eq_true .. |>.mp hvalid).1 f hf)
  exact splitEmptyProgWith_call_sim ep P hvalid f vs
    (fun _i _c hm => by rw [hfEmpty] at hm; cases hm)

theorem run_fun_params (P : Program) {f : FunId} {fd : Fun} (hfd : P.fun? f = some fd) :
    ∃ fd', (run P).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  unfold run
  obtain ⟨fd1, h1, hp1⟩ := step_fun?_some P hfd
  obtain ⟨fd2, h2, hp2⟩ := step_fun?_some (step P) h1
  obtain ⟨fd3, h3, hp3⟩ := retStep_fun?_some (step (step P)) h2
  obtain ⟨fd4, h4, hp4⟩ := splitEmptyProg_fun_params (retStep (step (step P))) h3
  exact ⟨fd4, h4, by rw [hp4, hp3, hp2, hp1]⟩

/-- Call-level simulation of `run` at an exported function. Restricted to exports: the
empty-parameter split may change how a non-exported function reads arguments its callers
are rewritten to pass, so only an export's call is simulated for arbitrary `vs`. -/
theorem run_export_call_sim (P : Program) (f : FunId) (hf : f ∈ P.exports) (vs : List Val) :
    Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (run P) k f vs) := by
  have hf3 : f ∈ (retStep (step (step P))).exports := by
    rwa [retStep_exports, step_exports, step_exports]
  have h1 := (Sim.comp (Fir.run_mono (step (step P)) f vs) (step_call_sim P f vs)
    (step_call_sim (step P) f vs)).mono fun _ _ ⟨_, ha, hb⟩ => ha.trans hb
  have h2 := (Sim.comp (Fir.run_mono (retStep (step (step P))) f vs) h1
    (retStep_call_sim (step (step P)) f vs)).mono fun _ _ ⟨_, ha, hb⟩ => ha.trans hb
  exact (Sim.comp (Fir.run_mono (run P) f vs) h2
    (splitEmptyProg_export_call_sim (retStep (step (step P))) f hf3 vs)).mono fun _ _ ⟨_, ha, hb⟩ => ha.trans hb

theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (run P) i) := by
  have h1 := (Sim.comp (Lang.mono (step (step P)) i) (step_sim P i) (step_sim (step P) i)).mono
    fun _ _ ⟨_, ha, hb⟩ => ha.trans hb
  have h2 := (Sim.comp (Lang.mono (retStep (step (step P))) i) h1
    (retStep_sim (step (step P)) i)).mono fun _ _ ⟨_, ha, hb⟩ => ha.trans hb
  exact (Sim.comp (Lang.mono (run P) i) h2
    (splitEmptyProg_sim (retStep (step (step P))) i)).mono fun _ _ ⟨_, ha, hb⟩ => ha.trans hb

theorem run_retained (P : Program) (i : Nat × List Nat) :
    Sem.Behaviour.Refines Eq (Lang.behaviour P i) (Lang.behaviour (run P) i) :=
  (run_sim P i).refines (Lang.mono P i) (Lang.mono (run P) i)

theorem run_refines (P : Program) : Sem.Refines P (run P) :=
  Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i =>
    ⟨id, (run_sim P i).mono fun _ _ h => by rw [h]; rfl⟩

end IxCC.Own.Plain.UnboxProd


