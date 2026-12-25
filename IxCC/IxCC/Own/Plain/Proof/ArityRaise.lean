import IxCC.Own.Plain.ArityRaise
import IxCC.Fir.Proof.Mono
import IxCC.Fir.Proof.Lang

/-! # Soundness of Worker/Wrapper Arity Raising (`IxCC.Own.Plain.Proof.ArityRaise`)

Proves that `Own.Plain.ArityRaise.run : Fir.Program → Fir.Program` preserves
`exports`, `ctors`, `known`, `P.size ≤ (run P).size`, exact identity-clock
simulation (`ArityRaise.run_sim : Sim Eq id (firRun P i) (firRun (run P) i)`),
and unconditional behavioral refinement (`ArityRaise.run_refines : Sem.Refines P (run P)`). -/

set_option autoImplicit false

namespace IxCC.Own.Plain.ArityRaise

open IxCC.Fir
open IxCC.Sem (Result Sim Forall2 Lang ClockMono later)
open IxCC.Own.Plain.Sink (argHas argsHas rhsHas freeInCode freeInAlts freeInOpt)
open IxCC.Own.Plain.CafHoist (freshBase maxArgVar maxArgsVar maxRhsVar maxCodeVar maxAltsVar maxOptVar)

/-! ## Section 1: Basic `NatMap`, `replaceAt`, `bindAll`, `Result.Refines`, and `ClockMono` helpers -/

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

private theorem eraseAll_get?_not_mem {α : Type} :
    ∀ (m : Src.NatMap α) (xs : List Nat) (k : Nat), k ∉ xs → (eraseAll m xs).get? k = m.get? k
  | _, [], _, _ => rfl
  | m, x :: xs, k, h => by
    have hne : k ≠ x := fun heq => h (by simp [heq])
    have hnot : k ∉ xs := fun hm => h (List.mem_cons_of_mem _ hm)
    simp only [eraseAll]
    rw [eraseAll_get?_not_mem (m.erase x) xs k hnot, nm_get?_erase_ne hne]

private theorem allDistinct_cons {x : Nat} {xs : List Nat}
    (h : allDistinct (x :: xs) = true) : x ∉ xs ∧ allDistinct xs = true := by
  simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨fun hm => (by rw [List.contains_iff_mem.mpr hm] at h; exact Bool.noConfusion h.1), h.2⟩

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

private theorem result_bind_assoc {α β γ : Type} (r : Result α) (f : α → Result β) (g : β → Result γ) :
    (r.bind f).bind g = r.bind fun a => (f a).bind g := by
  cases r <;> rfl

private theorem evalArgs_append {ρ : Env} :
    ∀ {xs ys : List Arg} {ux uy : List Val},
      evalArgs ρ xs = some ux → evalArgs ρ ys = some uy →
      evalArgs ρ (xs ++ ys) = some (ux ++ uy)
  | [], _, _, _, hx, hy => by
    simp only [evalArgs, Option.some.injEq] at hx; subst hx; exact hy
  | x :: xs, ys, ux, uy, hx, hy => by
    simp only [List.cons_append, evalArgs] at hx ⊢
    cases hx1 : x.eval ρ with
    | none => simp [hx1] at hx
    | some vx =>
      cases hx2 : evalArgs ρ xs with
      | none => simp [hx1, hx2] at hx
      | some vxs =>
        simp only [hx1, hx2, Option.some.injEq] at hx; subst hx
        rw [evalArgs_append hx2 hy]; rfl

private theorem argsHas_append (y : Nat) :
    ∀ (xs ys : List Arg), argsHas y (xs ++ ys) = (argsHas y xs || argsHas y ys)
  | [], _ => rfl
  | a :: xs, ys => by
    simp only [List.cons_append, argsHas, argsHas_append y xs ys, Bool.or_assoc]

private theorem refines_bind {r₁ r₂ : Result Val} {f₁ f₂ : Val → Result Val}
    (hr : Result.Refines Eq r₁ r₂)
    (hf : ∀ v, r₁ = .ok v → r₂ = .ok v → Result.Refines Eq (f₁ v) (f₂ v)) :
    Result.Refines Eq (r₁.bind f₁) (r₂.bind f₂) := by
  cases hr with
  | ok hveq => cases hveq; exact hf _ rfl rfl
  | timeout => exact .timeout
  | trap => exact .trap
  | stuck => exact .stuck
  | resource e => exact .resource e

private theorem refines_eq_trans {r₁ r₂ r₃ : Result Val}
    (h₁ : Result.Refines Eq r₁ r₂) (h₂ : Result.Refines Eq r₂ r₃) :
    Result.Refines Eq r₁ r₃ :=
  (h₁.trans h₂).mono fun _ _ ⟨_, ha, hb⟩ => ha.trans hb

private theorem bind_timeout_of_mono {c₂ : Nat → Result Val} (hmono : ClockMono c₂)
    {k k' : Nat} (hle : k ≤ k') {r₁ : Result Val} {f₁ f₂ : Val → Result Val}
    (hfwd : r₁ ≠ .timeout → Result.Refines Eq r₁ (c₂ k'))
    (htmo : r₁ = .timeout → c₂ k = .timeout ∨ ∃ e, c₂ k = .resource e)
    (hftmo : ∀ v, r₁ = .ok v → c₂ k = .ok v →
      f₁ v = .timeout → f₂ v = .timeout ∨ ∃ e, f₂ v = .resource e)
    (h : r₁.bind f₁ = .timeout) :
    (c₂ k).bind f₂ = .timeout ∨ ∃ e, (c₂ k).bind f₂ = .resource e := by
  cases hr1 : r₁ with
  | timeout =>
    rcases htmo hr1 with ht | ⟨e, he⟩
    · rw [ht]; exact .inl rfl
    · rw [he]; exact .inr ⟨e, rfl⟩
  | trap => rw [hr1] at h; cases h
  | stuck => rw [hr1] at h; cases h
  | resource _ => rw [hr1] at h; cases h
  | ok v =>
    rw [hr1] at h
    by_cases ht : c₂ k = .timeout
    · rw [ht]; exact .inl rfl
    · have heq : c₂ k' = c₂ k := hmono hle ht
      have href := hfwd (by rw [hr1]; intro h'; cases h')
      rw [hr1, heq] at href
      cases h2 : c₂ k with
      | ok w =>
        rw [h2] at href
        cases href with
        | ok hveq => subst hveq; exact hftmo v hr1 h2 h
      | resource e => exact .inr ⟨e, rfl⟩
      | timeout => exact absurd h2 ht
      | trap => rw [h2] at href; cases href
      | stuck => rw [h2] at href; cases href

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

private theorem bindAll_preserve_neq {ρ : Env} {target : Nat} :
    ∀ (ks : List Nat) (ws : List Val),
      (∀ k ∈ ks, target ≠ k) → (bindAll ρ ks ws).get? target = ρ.get? target
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | k :: ks, w :: ws, hne => by
    rw [bindAll, bindAll_preserve_neq ks ws (fun q hq => hne q (List.mem_cons_of_mem _ hq)),
      nm_get?_insert_ne (hne k (List.mem_cons_self ..))]

private theorem bindAll_get?_distinct {ρ : Env} :
    ∀ {ks : List Nat} {ws : List Val} {i : Nat} {k : Nat} {v : Val},
      allDistinct ks = true → ks.length = ws.length →
      ks[i]? = some k → ws[i]? = some v → (bindAll ρ ks ws).get? k = some v
  | [], _, _, _, _, _, _, hk, _ => by simp at hk
  | _ :: _, [], _, _, _, _, hlen, _, _ => by simp at hlen
  | x :: xs, w :: ws, i, k, v, hdist, hlen, hk, hv => by
    have ⟨hnot, hdist'⟩ := allDistinct_cons hdist
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk hv
      subst hk; subst hv
      rw [bindAll, bindAll_preserve_neq xs ws (fun q hq heq => by subst heq; exact hnot hq),
        nm_get?_insert_self]
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hk hv
      exact bindAll_get?_distinct (ks := xs) (ws := ws) hdist' (by simpa using hlen) hk hv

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

/-! ## Section 2: Metadata preservation -/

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

theorem wrapStrictProgram_size (Q : Program) (specs : List Spec) :
    (wrapStrictProgram Q specs).size = Q.size := rfl
theorem wrapStrictProgram_exports (Q : Program) (specs : List Spec) :
    (wrapStrictProgram Q specs).exports = Q.exports := rfl
theorem wrapStrictProgram_ctors (Q : Program) (specs : List Spec) :
    (wrapStrictProgram Q specs).ctors = Q.ctors := rfl
theorem wrapStrictProgram_known (Q : Program) (specs : List Spec) :
    (wrapStrictProgram Q specs).known = Q.known := rfl

theorem step_size_le (P : Program) : P.size ≤ (step P).size := by
  unfold step; dsimp only; split
  · simp [applySpecs, wrapStrictProgram_size, rewriteProgram_size, addWorkers_size]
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

theorem evalRhs_same_meta {P Q : Program} (hc : Q.ctors = P.ctors) (hk : Q.known = P.known)
    (ρ : Env) (r : Rhs) : evalRhs Q ρ r = evalRhs P ρ r := by
  cases r with
  | arg _ | ctor _ _ => rfl
  | proj _ _ _ => simp [evalRhs, hk]
  | prim _ _ => simp [evalRhs, primResult, boolVal, Program.ctorInfo?, hc, hk]
  | call _ _ => rfl

/-! ## Section 3: `specsOk` decomposition and program lookup lemmas -/

private structure SpecOkProp (P : Program) (specs : List Spec) (s : Spec) : Type where
  origLt : s.orig < P.size
  workerGe : P.size ≤ s.worker
  workerLt : s.worker < P.size + specs.length
  workerNone : P.fun? s.worker = none
  validCtor : validRecordCtor P s.ctor = true
  fd : Fun
  hfd : P.fun? s.orig = some fd
  idxLt : s.idx < fd.params.length
  distinctParams : allDistinct (fd.params.map (·.1)) = true
  p : Nat
  pRep : Rep
  hp : fd.params[s.idx]? = some (p, pRep)
  notBound : varNotBound p fd.body = true
  nonEsc : nonEscaping s.orig s.idx p s.ctor.key s.ctor.arity fd.body = true
  strictWrap : s.wrapOrig = true → entryStrictLast p s.ctor.key s.ctor.arity fd.body = true

private structure SpecsOkData (P : Program) (specs : List Spec) : Type where
  spec : ∀ s ∈ specs, SpecOkProp P specs s
  distinctWorkers : allDistinct (specs.map (·.worker)) = true
  distinctOrigs : allDistinct (specs.map (·.orig)) = true

private def specsOk_unpack {P : Program} {specs : List Spec} (hok : specsOk P specs = true) :
    SpecsOkData P specs := by
  unfold specsOk at hok
  simp only [Bool.and_eq_true, List.all_eq_true] at hok
  have hall := hok.1.1.2
  have hdw := hok.1.2
  have hdo := hok.2
  refine ⟨fun s hs => ?_, hdw, hdo⟩
  have h1 := hall s hs
  simp only [decide_eq_true_eq, Option.isNone_iff_eq_none] at h1
  have horig : s.orig < P.size := h1.1.1.1.1.1
  have hwGe : P.size ≤ s.worker := h1.1.1.1.1.2
  have hwLt : s.worker < P.size + specs.length := h1.1.1.1.2
  have hwNone : P.fun? s.worker = none := h1.1.1.2
  have hvc : validRecordCtor P s.ctor = true := h1.1.2
  have hmatch := h1.2
  cases hfd : P.fun? s.orig with
  | none => exfalso; simp [hfd] at hmatch
  | some fd =>
    simp only [hfd, Bool.and_eq_true, decide_eq_true_eq] at hmatch
    have hidx : s.idx < fd.params.length := hmatch.1.1
    have hdp : allDistinct (fd.params.map (·.1)) = true := hmatch.1.2
    have hpm := hmatch.2
    cases hp : fd.params[s.idx]? with
    | none => exfalso; simp [hp] at hpm
    | some pr =>
      rcases pr with ⟨p, pRep⟩
      simp only [hp, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hpm
      exact ⟨horig, hwGe, hwLt, hwNone, hvc, fd, hfd, hidx, hdp, p, pRep, hp,
        hpm.1.1.1, hpm.1.2, fun hw => by
          rcases hpm.2 with hf | hst
          · rw [hw] at hf; cases hf
          · exact hst⟩

private theorem findSpec_mem {specs : List Spec} {g : FunId} {s : Spec}
    (h : findSpec specs g = some s) : s ∈ specs ∧ s.orig = g := by
  unfold findSpec at h
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  exact ⟨h1, beq_iff_eq.mp h2⟩

private theorem findSpec_none {specs : List Spec} {g : FunId}
    (h : findSpec specs g = none) : ∀ s ∈ specs, s.orig ≠ g := by
  intro s hs heq
  unfold findSpec at h
  have hnone := List.find?_eq_none.mp h s hs
  exact hnone (beq_iff_eq.mpr heq)

private theorem foldl_addWorkers_other (P : Program) :
    ∀ (specs : List Spec) (m : Src.NatMap Fun) (f : FunId),
      (∀ s ∈ specs, s.worker ≠ f) →
      (specs.foldl (fun acc s =>
        match P.fun? s.orig with
        | some fd => acc.insert s.worker (makeWorker s fd)
        | none => acc) m).get? f = m.get? f
  | [], _, _, _ => rfl
  | s :: rest, m, f, hne => by
    simp only [List.foldl_cons]
    rw [foldl_addWorkers_other P rest _ f (fun s' hs' => hne s' (List.mem_cons_of_mem _ hs'))]
    cases P.fun? s.orig with
    | none => rfl
    | some fd => exact nm_get?_insert_ne (hne s (List.mem_cons_self ..)).symm

private theorem foldl_addWorkers_mem (P : Program) :
    ∀ (specs : List Spec) (m : Src.NatMap Fun) (s : Spec) (fd : Fun),
      allDistinct (specs.map (·.worker)) = true →
      s ∈ specs → P.fun? s.orig = some fd →
      (specs.foldl (fun acc s' =>
        match P.fun? s'.orig with
        | some fd' => acc.insert s'.worker (makeWorker s' fd')
        | none => acc) m).get? s.worker = some (makeWorker s fd)
  | [], _, _, _, _, hmem, _ => nomatch hmem
  | s0 :: rest, m, s, fd, hdist, hmem, hfd => by
    have ⟨hnot, hdist'⟩ := allDistinct_cons hdist
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [foldl_addWorkers_other P rest _ s.worker (fun s' hs' heq =>
        hnot (List.mem_map.mpr ⟨s', hs', heq⟩))]
      rw [hfd, nm_get?_insert_self]
    · exact foldl_addWorkers_mem P rest _ s fd hdist' hrest hfd

private theorem addWorkers_fun?_orig {P : Program} {specs : List Spec}
    (hok : specsOk P specs = true) {f : FunId} (hf : f < P.size) :
    (addWorkers P specs).fun? f = P.fun? f := by
  let hsp := (specsOk_unpack hok).spec
  exact foldl_addWorkers_other P specs P.funs f (fun s hs =>
    Nat.ne_of_gt (Nat.lt_of_lt_of_le hf (hsp s hs).workerGe))

private theorem addWorkers_fun?_worker {P : Program} {specs : List Spec}
    (hok : specsOk P specs = true) {s : Spec} (hs : s ∈ specs) {fd : Fun}
    (hfd : P.fun? s.orig = some fd) :
    (addWorkers P specs).fun? s.worker = some (makeWorker s fd) := by
  have hdw := (specsOk_unpack hok).distinctWorkers
  exact foldl_addWorkers_mem P specs P.funs s fd hdw hs hfd

private theorem rewriteProgram_fun? (Q : Program) (specs : List Spec) (f : FunId) :
    (rewriteProgram Q specs).fun? f =
      (Q.fun? f).map (fun fd => { fd with body := rewriteCalls specs [] fd.body }) :=
  natMap_get?_map _ Q.funs f

private theorem foldl_wrap_other (Q : Program) :
    ∀ (specs : List Spec) (m : Src.NatMap Fun) (f : FunId),
      (∀ s ∈ specs, s.wrapOrig = true → s.orig ≠ f) →
      (specs.foldl (fun acc s =>
        if s.wrapOrig then
          match Q.fun? s.orig with
          | some fd => acc.insert s.orig (makeWrapper s fd)
          | none => acc
        else acc) m).get? f = m.get? f
  | [], _, _, _ => rfl
  | s :: rest, m, f, hne => by
    simp only [List.foldl_cons]
    rw [foldl_wrap_other Q rest _ f (fun s' hs' hw => hne s' (List.mem_cons_of_mem _ hs') hw)]
    cases hw : s.wrapOrig with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      cases Q.fun? s.orig with
      | none => rfl
      | some fd => exact nm_get?_insert_ne (hne s (List.mem_cons_self ..) hw).symm

private theorem foldl_wrap_mem (Q : Program) :
    ∀ (specs : List Spec) (m : Src.NatMap Fun) (s : Spec) (fd : Fun),
      allDistinct (specs.map (·.orig)) = true →
      s ∈ specs → s.wrapOrig = true → Q.fun? s.orig = some fd →
      (specs.foldl (fun acc s' =>
        if s'.wrapOrig then
          match Q.fun? s'.orig with
          | some fd' => acc.insert s'.orig (makeWrapper s' fd')
          | none => acc
        else acc) m).get? s.orig = some (makeWrapper s fd)
  | [], _, _, _, _, hmem, _, _ => nomatch hmem
  | s0 :: rest, m, s, fd, hdist, hmem, hw, hfd => by
    have ⟨hnot, hdist'⟩ := allDistinct_cons hdist
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · rw [foldl_wrap_other Q rest _ s.orig (fun s' hs' _ heq =>
        hnot (List.mem_map.mpr ⟨s', hs', heq⟩))]
      simp only [hw, ↓reduceIte, hfd, nm_get?_insert_self]
    · exact foldl_wrap_mem Q rest _ s fd hdist' hrest hw hfd

/-! ## Section 4: `entryStrictLast` stuckness & thin wrapper `mkProjChain` evaluation -/

private theorem asCtor_record_inv {K : Lam.Known} {v : Val} {ck : Key.CtorKey} {fs : List Val}
    (hnz : K.natZero ≠ some ck) (hns : K.natSucc ≠ some ck)
    (h : v.asCtor K = some (ck, fs)) :
    ∃ c', v = .ctor c' fs ∧ c'.key = ck := by
  cases v with
  | ctor c' fs' =>
    simp only [Val.asCtor, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨c', rfl, rfl⟩
  | lit l =>
    cases l with
    | nat n =>
      cases n with
      | zero =>
        simp only [Val.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨k, hk, rfl, _⟩ := h
        exact absurd hk hnz
      | succ n =>
        simp only [Val.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨k, hk, rfl, _⟩ := h
        exact absurd hk hns
    | str _ => simp [Val.asCtor] at h
  | erased => simp [Val.asCtor] at h

private theorem evalRhs_proj_ok_or_stuck (P : Program) (ρ : Env) (y : Var) (ck : Key.CtorKey) (j : Nat) :
    (∃ w, evalRhs P ρ (.proj y ck j) = .ok w) ∨ evalRhs P ρ (.proj y ck j) = .stuck := by
  dsimp only [evalRhs]
  cases h : ρ.get? y with
  | none => exact .inr rfl
  | some u =>
    dsimp only
    cases hu : u.asCtor P.known with
    | none => exact .inr rfl
    | some pr =>
      dsimp only
      split
      · cases hf : pr.2[j]? with
        | none => exact .inr rfl
        | some w => exact .inl ⟨w, rfl⟩
      · exact .inr rfl

private theorem entryStrictLast_stuck {P : Program} {p : Nat} {ck : Key.CtorKey} {arity : Nat}
    (har : 1 ≤ arity)
    (hnz : P.known.natZero ≠ some ck) (hns : P.known.natSucc ≠ some ck) :
    ∀ {code : Code} {k : Nat} {ρ : Env} {J : List JEntry} {v : Val},
      entryStrictLast p ck arity code = true →
      ρ.get? p = some v →
      (¬ ∃ c' fs, v = .ctor c' fs ∧ c'.key = ck ∧ arity ≤ fs.length) →
      eval P k ρ J code = .stuck
  | .bind x (.proj y ck' j) rest, k, ρ, J, v, hst, hp, hbad => by
    rw [eval_bind_proj]
    simp only [entryStrictLast] at hst
    by_cases hhit : (y == p && ck' == ck && decide (arity - 1 ≤ j)) = true
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhit
      obtain ⟨⟨hy, hckEq⟩, hge⟩ := hhit
      subst hy; subst hckEq
      simp only [evalRhs, hp]
      cases hac : v.asCtor P.known with
      | none => rfl
      | some pair =>
        obtain ⟨ck0, fs⟩ := pair
        dsimp only
        by_cases hkeq : ck0 = ck'
        · subst hkeq
          obtain ⟨c', rfl, hck⟩ := asCtor_record_inv hnz hns hac
          simp only [↓reduceIte]
          cases hget : fs[j]? with
          | none => rfl
          | some w =>
            exfalso
            have hjlt : j < fs.length := (List.getElem?_eq_some_iff.mp hget).1
            exact hbad ⟨c', fs, rfl, hck, by omega⟩
        · simp only [hkeq, ↓reduceIte]; rfl
    · simp only [hhit, Bool.false_eq_true, ↓reduceIte] at hst
      by_cases hne : (x != p) = true
      · simp only [hne, ↓reduceIte] at hst
        have hxp : x ≠ p := by simpa using hne
        rcases evalRhs_proj_ok_or_stuck P ρ y ck' j with ⟨w, hr⟩ | hr
        · rw [hr, Result.bind_ok]
          exact entryStrictLast_stuck har hnz hns hst (by rw [nm_get?_insert_ne hxp.symm]; exact hp) hbad
        · rw [hr]; rfl
      · simp [hne] at hst
  | .case s [.mk key body] none, k, ρ, J, v, hst, hp, hbad => by
    simp only [entryStrictLast, Bool.and_eq_true, beq_iff_eq] at hst
    obtain ⟨⟨hs, hk⟩, hstB⟩ := hst
    subst hs; subst hk
    rw [eval_case, hp]
    simp only [Result.ofOption, Result.bind_ok]
    cases hac : v.asCtor P.known with
    | none => rfl
    | some pair =>
      obtain ⟨ck0, fs⟩ := pair
      dsimp only
      rw [evalAlts_cons]
      by_cases hkeq : key = ck0
      · subst hkeq
        simp only [↓reduceIte]
        exact entryStrictLast_stuck har hnz hns hstB hp hbad
      · simp only [hkeq, ↓reduceIte, evalAlts_nil]
  | .bind _ (.arg _) _, _, _, _, _, hst, _, _ => by simp [entryStrictLast] at hst
  | .bind _ (.ctor _ _) _, _, _, _, _, hst, _, _ => by simp [entryStrictLast] at hst
  | .bind _ (.prim _ _) _, _, _, _, _, hst, _, _ => by simp [entryStrictLast] at hst
  | .bind _ (.call _ _) _, _, _, _, _, hst, _, _ => by simp [entryStrictLast] at hst
  | .jp .., _, _, _, _, hst, _, _ => by simp [entryStrictLast] at hst
  | .jmp .., _, _, _, _, hst, _, _ => by simp [entryStrictLast] at hst
  | .case _ [] _, _, _, _, _, hst, _, _ => by simp [entryStrictLast] at hst
  | .case _ (_ :: _ :: _) _, _, _, _, _, hst, _, _ => by simp [entryStrictLast] at hst
  | .case _ [_] (some _), _, _, _, _, hst, _, _ => by simp [entryStrictLast] at hst
  | .ret _, _, _, _, _, hst, _, _ => by simp [entryStrictLast] at hst
  | .tcall .., _, _, _, _, hst, _, _ => by simp [entryStrictLast] at hst
  | .trap, _, _, _, _, hst, _, _ => by simp [entryStrictLast] at hst

private theorem mkProjChain_eval (P : Program) (k : Nat) (p base : Nat) (c' : CtorInfo) (fs : List Val)
    (hpLt : p < base) :
    ∀ (off n : Nat) (ρ : Env) (J : List JEntry) (tail : Code),
      ρ.get? p = some (.ctor c' fs) →
      off + n ≤ fs.length →
      eval P k ρ J (mkProjChain p c'.key base off n tail) =
        eval P k (bindAll ρ ((List.range n).map fun j => base + off + j) ((fs.drop off).take n)) J tail
  | off, 0, ρ, J, tail, _, _ => by simp [mkProjChain, bindAll]
  | off, n + 1, ρ, J, tail, hp, hlen => by
    simp only [mkProjChain]
    rw [eval_bind_proj]
    have hlt : off < fs.length := by omega
    have hget : fs[off]? = some fs[off] := List.getElem?_eq_getElem hlt
    have hrhs : evalRhs P ρ (.proj p c'.key off) = .ok fs[off] := by
      simp [evalRhs, hp, Val.asCtor, hget, Result.ofOption]
    rw [hrhs, Result.bind_ok]
    have hp' : (ρ.insert (base + off) fs[off]).get? p = some (.ctor c' fs) := by
      rw [nm_get?_insert_ne (by omega)]; exact hp
    rw [mkProjChain_eval P k p base c' fs hpLt (off + 1) n _ J tail hp' (by omega)]
    have hdrop : (fs.drop off).take (n + 1) = fs[off] :: (fs.drop (off + 1)).take n := by
      rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons]
    have hmap : ((List.range n).map ((fun j => base + off + j) ∘ Nat.succ)) =
        (List.range n).map (fun j => base + (off + 1) + j) := by
      apply List.map_congr_left
      intro j _; simp only [Function.comp_apply, Nat.succ_eq_add_one]; omega
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, hdrop, bindAll, hmap]
    simp only [Nat.add_zero]

/-! ## Section 5: Micro-step 1 (`addWorkers`) — worker equivalence at exact same clock -/

private theorem validRecordCtor_bounds {P : Program} {c : CtorInfo}
    (h : validRecordCtor P c = true) :
    1 ≤ c.arity ∧ c.arity ≤ 16 ∧ c.tag = 0 ∧ c.key ≠ .arr ∧
    P.known.natZero ≠ some c.key ∧ P.known.natSucc ≠ some c.key := by
  unfold validRecordCtor at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩

/-- Environment invariant relating source env `ρ₁` (with `p ↦ .ctor c' fs`) to worker env `ρ₂`
(with `base + j ↦ fs[j]` and aliases `al` mapping projected vars to `base + j`). -/
private structure WEnvRel (p base : Nat) (c c' : CtorInfo) (fs : List Val)
    (al : Src.NatMap Nat) (ρ₁ ρ₂ : Env) : Prop where
  hp : ρ₁.get? p = some (.ctor c' fs)
  hck : c'.key = c.key
  hflen : c.arity ≤ fs.length
  hfields : ∀ j, j < c.arity → ρ₂.get? (base + j) = fs[j]?
  hagree : ∀ y, y ≠ p → y < base → ρ₁.get? y = ρ₂.get? (al.getD y y)
  halGe : ∀ y v, al.get? y = some v → base ≤ v
  halP : al.get? p = none

private theorem wEnvRel_al_eq_p {p base : Nat} {c c' : CtorInfo} {fs : List Val}
    {al : Src.NatMap Nat} {ρ₁ ρ₂ : Env} (h : WEnvRel p base c c' fs al ρ₁ ρ₂)
    (hpLt : p < base) {y : Nat} : al.getD y y = p ↔ y = p := by
  constructor
  · intro heq
    unfold Src.NatMap.getD at heq
    cases hget : al.get? y with
    | none => rw [hget] at heq; exact heq
    | some v =>
      rw [hget] at heq
      simp only [Option.getD_some] at heq
      have := h.halGe y v hget; omega
  · rintro rfl
    simp [Src.NatMap.getD, h.halP]

private theorem wEnvRel_insert_other {p base : Nat} {c c' : CtorInfo} {fs : List Val}
    {al : Src.NatMap Nat} {ρ₁ ρ₂ : Env} (h : WEnvRel p base c c' fs al ρ₁ ρ₂)
    {x : Nat} (hxp : x ≠ p) (hxLt : x < base) (v : Val) :
    WEnvRel p base c c' fs (al.erase x) (ρ₁.insert x v) (ρ₂.insert x v) where
  hp := by rw [nm_get?_insert_ne hxp.symm]; exact h.hp
  hck := h.hck
  hflen := h.hflen
  hfields j hj := by rw [nm_get?_insert_ne (by omega)]; exact h.hfields j hj
  hagree y hyp hyLt := by
    by_cases hyx : y = x
    · subst hyx
      rw [nm_get?_insert_self]
      simp only [Src.NatMap.getD, nm_get?_erase_self, Option.getD_none, nm_get?_insert_self]
    · rw [nm_get?_insert_ne hyx]
      have her : (al.erase x).getD y y = al.getD y y := by
        simp [Src.NatMap.getD, nm_get?_erase_ne hyx]
      rw [her]
      have hneX : al.getD y y ≠ x := by
        unfold Src.NatMap.getD
        cases hget : al.get? y with
        | none => exact hyx
        | some u => simp only [Option.getD_some]; have := h.halGe y u hget; omega
      rw [nm_get?_insert_ne hneX]
      exact h.hagree y hyp hyLt
  halGe y u hu := by
    by_cases hyx : y = x
    · subst hyx; rw [nm_get?_erase_self] at hu; cases hu
    · rw [nm_get?_erase_ne hyx] at hu; exact h.halGe y u hu
  halP := by rw [nm_get?_erase_ne hxp.symm]; exact h.halP

private theorem wEnvRel_insert_alias {p base : Nat} {c c' : CtorInfo} {fs : List Val}
    {al : Src.NatMap Nat} {ρ₁ ρ₂ : Env} (h : WEnvRel p base c c' fs al ρ₁ ρ₂)
    {x j : Nat} (hxp : x ≠ p) (hj : j < c.arity) {v : Val} (hv : fs[j]? = some v) :
    WEnvRel p base c c' fs (al.insert x (base + j)) (ρ₁.insert x v) ρ₂ where
  hp := by rw [nm_get?_insert_ne hxp.symm]; exact h.hp
  hck := h.hck
  hflen := h.hflen
  hfields := h.hfields
  hagree y hyp hyLt := by
    by_cases hyx : y = x
    · subst hyx
      rw [nm_get?_insert_self]
      simp only [Src.NatMap.getD, nm_get?_insert_self, Option.getD_some]
      rw [h.hfields j hj, hv]
    · rw [nm_get?_insert_ne hyx]
      have hins : (al.insert x (base + j)).getD y y = al.getD y y := by
        simp [Src.NatMap.getD, nm_get?_insert_ne hyx]
      rw [hins]
      exact h.hagree y hyp hyLt
  halGe y u hu := by
    by_cases hyx : y = x
    · subst hyx; rw [nm_get?_insert_self] at hu; cases hu; omega
    · rw [nm_get?_insert_ne hyx] at hu; exact h.halGe y u hu
  halP := by rw [nm_get?_insert_ne hxp.symm]; exact h.halP

private theorem wEnvRel_bindAll {p base : Nat} {c c' : CtorInfo} {fs : List Val} :
    ∀ (ps : List Nat) (vs : List Val) (al : Src.NatMap Nat) (ρ₁ ρ₂ : Env),
      WEnvRel p base c c' fs al ρ₁ ρ₂ →
      ps.length = vs.length →
      (∀ x ∈ ps, x ≠ p ∧ x < base) →
      WEnvRel p base c c' fs (eraseAll al ps) (bindAll ρ₁ ps vs) (bindAll ρ₂ ps vs)
  | [], [], al, ρ₁, ρ₂, h, _, _ => h
  | x :: ps, v :: vs, al, ρ₁, ρ₂, h, hlen, hps => by
    have ⟨hxp, hxLt⟩ := hps x (List.mem_cons_self ..)
    exact wEnvRel_bindAll ps vs (al.erase x) (ρ₁.insert x v) (ρ₂.insert x v)
      (wEnvRel_insert_other h hxp hxLt v) (by simpa using hlen)
      (fun y hy => hps y (List.mem_cons_of_mem _ hy))
  | [], _ :: _, _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, hlen, _ => by simp at hlen

private theorem wEnvRel_arg {p base : Nat} {c c' : CtorInfo} {fs : List Val}
    {al : Src.NatMap Nat} {ρ₁ ρ₂ : Env} (h : WEnvRel p base c c' fs al ρ₁ ρ₂)
    {a : Arg} (hnoP : argHas p a = false) (hlt : maxArgVar a < base) :
    a.eval ρ₁ = (substArg al a).eval ρ₂ := by
  cases a with
  | var y =>
    simp only [argHas, beq_eq_false_iff_ne] at hnoP
    simp only [maxArgVar] at hlt
    exact h.hagree y hnoP hlt
  | lit _ | erased => rfl

private theorem wEnvRel_args {p base : Nat} {c c' : CtorInfo} {fs : List Val}
    {al : Src.NatMap Nat} {ρ₁ ρ₂ : Env} (h : WEnvRel p base c c' fs al ρ₁ ρ₂) :
    ∀ {as : List Arg}, argsHas p as = false → maxArgsVar as < base →
      evalArgs ρ₁ as = evalArgs ρ₂ (substArgs al as)
  | [], _, _ => rfl
  | a :: as, hnoP, hlt => by
    simp only [argsHas, Bool.or_eq_false_iff] at hnoP
    simp only [maxArgsVar, Nat.max_lt] at hlt
    change evalArgs ρ₁ (a :: as) = evalArgs ρ₂ (substArg al a :: substArgs al as)
    simp only [evalArgs]
    rw [wEnvRel_arg h hnoP.1 hlt.1, wEnvRel_args h hnoP.2 hlt.2]

private theorem wEnvRel_fieldArgs {p base : Nat} {c c' : CtorInfo} {fs : List Val}
    {al : Src.NatMap Nat} {ρ₁ ρ₂ : Env} (h : WEnvRel p base c c' fs al ρ₁ ρ₂) :
    evalArgs ρ₂ (fieldArgs base c.arity) = some (fs.take c.arity) := by
  have go : ∀ off n, off + n ≤ c.arity →
      evalArgs ρ₂ ((List.range n).map fun j => Arg.var (base + off + j)) =
      some ((fs.drop off).take n) := by
    intro off n
    induction n generalizing off with
    | zero => intro _; simp [evalArgs]
    | succ n ih =>
      intro hle
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [evalArgs, Arg.eval, Nat.add_zero]
      have hlt : off < fs.length := Nat.lt_of_lt_of_le (by omega) h.hflen
      rw [h.hfields off (by omega), List.getElem?_eq_getElem hlt]
      have hmap : ((List.range n).map ((fun j => Arg.var (base + off + j)) ∘ Nat.succ)) =
          (List.range n).map (fun j => Arg.var (base + (off + 1) + j)) := by
        apply List.map_congr_left
        intro j _
        dsimp only [Function.comp_apply]
        exact congrArg Arg.var (by rw [Nat.add_succ, ← Nat.succ_add, ← Nat.add_succ])
      rw [hmap, ih (off + 1) (by omega)]
      simp only [List.drop_eq_getElem_cons hlt, List.take_succ_cons]
  have h0 := go 0 c.arity (by omega)
  simpa [fieldArgs] using h0

private theorem zipIdx_all_shift {α : Type} {f : α → Nat → Bool} :
    ∀ {xs : List α} {n : Nat},
      ((xs.zipIdx (n + 1)).all fun (a, i) => f a i) =
      ((xs.zipIdx n).all fun (a, i) => f a (i + 1))
  | [], _ => rfl
  | a :: xs, n => by
    simp only [List.zipIdx_cons, List.all_cons]
    congr 1
    exact zipIdx_all_shift (xs := xs) (n := n + 1)

private theorem argsHas_false_of_zipIdx_all {p : Nat} :
    ∀ {xs : List Arg} {n : Nat},
      ((xs.zipIdx n).all fun (a, _) => !argHas p a) = true →
      argsHas p xs = false
  | [], _, _ => rfl
  | a :: xs, n, h => by
    simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [argsHas, h.1, Bool.false_or]
    exact argsHas_false_of_zipIdx_all h.2

private theorem wEnvRel_callArgs_replace {p base : Nat} {c c' : CtorInfo} {fs : List Val}
    {al : Src.NatMap Nat} {ρ₁ ρ₂ : Env} (h : WEnvRel p base c c' fs al ρ₁ ρ₂)
    (hpLt : p < base) :
    ∀ {idx : Nat} {as : List Arg} {vs : List Val},
      ((as.zipIdx).all fun (a, i) => if i == idx then true else !argHas p a) = true →
      maxArgsVar as < base →
      (substArgs al as)[idx]? = some (.var p) →
      evalArgs ρ₁ as = some vs →
      evalArgs ρ₂ (replaceAt idx (fieldArgs base c.arity) (substArgs al as)) =
        some (replaceAt idx (fs.take c.arity) vs) ∧
      vs[idx]? = some (.ctor c' fs) := by
  intro idx as
  induction as generalizing idx with
  | nil => intro _ _ _ hidx _; simp [substArgs] at hidx
  | cons a rest ih =>
    intro vs hall hlt hidx hev
    simp only [evalArgs] at hev
    cases ha : a.eval ρ₁ with
    | none => simp [ha] at hev
    | some va =>
      cases hr : evalArgs ρ₁ rest with
      | none => simp [ha, hr] at hev
      | some vrest =>
        simp only [ha, hr, Option.some.injEq] at hev
        subst hev
        simp only [maxArgsVar, Nat.max_lt] at hlt
        cases idx with
        | zero =>
          simp only [substArgs, List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hidx
          have hap : a = .var p := by
            cases a with
            | var y =>
              simp only [substArg, Arg.var.injEq] at hidx
              rw [(wEnvRel_al_eq_p h hpLt).mp hidx]
            | lit _ => simp [substArg] at hidx
            | erased => simp [substArg] at hidx
          subst hap
          simp only [Arg.eval, h.hp, Option.some.injEq] at ha
          subst ha
          have hnoPRest : argsHas p rest = false := by
            simp only [List.zipIdx_cons, List.all_cons, beq_self_eq_true, ↓reduceIte, Bool.true_and] at hall
            rw [zipIdx_all_shift (f := fun a i => if i == 0 then true else !argHas p a)] at hall
            have hall' : ((rest.zipIdx 0).all fun (a, _) => !argHas p a) = true := by
              simpa using hall
            exact argsHas_false_of_zipIdx_all hall'
          have hrestEq : evalArgs ρ₂ (substArgs al rest) = some vrest := by
            rw [← wEnvRel_args h hnoPRest hlt.2]; exact hr
          refine ⟨?_, rfl⟩
          change evalArgs ρ₂ (fieldArgs base c.arity ++ substArgs al rest) = _
          exact evalArgs_append (wEnvRel_fieldArgs h) hrestEq
        | succ idx' =>
          simp only [substArgs, List.map_cons, List.getElem?_cons_succ] at hidx
          simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true] at hall
          have haNoP : argHas p a = false := by
            have h0 := hall.1
            simpa using h0
          have ha2 : (substArg al a).eval ρ₂ = some va := by
            rw [← wEnvRel_arg h haNoP hlt.1]; exact ha
          have hallRest : ((rest.zipIdx).all fun (a', i) => if i == idx' then true else !argHas p a') = true := by
            have h1 := hall.2
            rw [zipIdx_all_shift (f := fun a' i => if i == idx' + 1 then true else !argHas p a')] at h1
            simpa using h1
          obtain ⟨hrest2, hvi⟩ := ih hallRest hlt.2 hidx hr
          refine ⟨?_, hvi⟩
          change evalArgs ρ₂ (substArg al a :: replaceAt idx' (fieldArgs base c.arity) (substArgs al rest)) = _
          simp only [evalArgs, ha2, hrest2, replaceAt]

private theorem wEnvRel_rhs {P : Program} {p base : Nat} {c c' : CtorInfo} {fs : List Val}
    {al : Src.NatMap Nat} {ρ₁ ρ₂ : Env} (h : WEnvRel p base c c' fs al ρ₁ ρ₂)
    {r : Rhs} (hnoP : rhsHas p r = false) (hlt : maxRhsVar r < base) :
    evalRhs P ρ₁ r = evalRhs P ρ₂ (substRhs al r) := by
  cases r with
  | arg a =>
    simp only [rhsHas] at hnoP; simp only [maxRhsVar] at hlt
    simp only [evalRhs, substRhs, wEnvRel_arg h hnoP hlt]
  | ctor ci as =>
    simp only [rhsHas] at hnoP; simp only [maxRhsVar] at hlt
    simp only [evalRhs, substRhs, wEnvRel_args h hnoP hlt]
  | proj y ck j =>
    simp only [rhsHas, beq_eq_false_iff_ne] at hnoP; simp only [maxRhsVar] at hlt
    simp only [evalRhs, substRhs, h.hagree y hnoP hlt]
  | prim op as =>
    simp only [rhsHas] at hnoP; simp only [maxRhsVar] at hlt
    simp only [evalRhs, substRhs, wEnvRel_args h hnoP hlt]
  | call _ _ => rfl

/-- Join stack entry relation for `raiseWorkerBody`. -/
private def WJEntryRel (orig worker idx p base : Nat) (c c' : CtorInfo) (fs : List Val)
    (e₁ e₂ : JEntry) : Prop :=
  e₁.id = e₂.id ∧ e₁.charged = e₂.charged ∧ e₁.params = e₂.params ∧ e₁.isRec = e₂.isRec ∧
  ∃ al, WEnvRel p base c c' fs al e₁.env e₂.env ∧
    e₂.body = raiseWorkerBody orig worker idx p c base (eraseAll al e₁.params) e₁.body ∧
    varNotBound p e₁.body = true ∧
    nonEscaping orig idx p c.key c.arity e₁.body = true ∧
    maxCodeVar e₁.body < base ∧
    (∀ x ∈ e₁.params, x ≠ p ∧ x < base)

private theorem lookupJ_wJRel {orig worker idx p base : Nat} {c c' : CtorInfo} {fs : List Val} :
    ∀ {j : JoinId} {J₁ J₂ : List JEntry} {e₁ : JEntry} {rest₁ : List JEntry},
      Forall2 (WJEntryRel orig worker idx p base c c' fs) J₁ J₂ →
      lookupJ j J₁ = some (e₁, rest₁) →
      ∃ e₂ rest₂, lookupJ j J₂ = some (e₂, rest₂) ∧
        WJEntryRel orig worker idx p base c c' fs e₁ e₂ ∧
        Forall2 (WJEntryRel orig worker idx p base c c' fs) rest₁ rest₂
  | _, _, _, _, _, .nil, h => by simp [lookupJ] at h
  | j, a₁ :: rest₁', a₂ :: rest₂', e₁, rest₁, .cons he hrest, h => by
    obtain ⟨hid, hch, hps, hrec, hex⟩ := he
    simp only [lookupJ] at h ⊢
    rw [← hid]
    by_cases hjeq : a₁.id = j
    · simp only [hjeq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨a₂, rest₂', ⟨rfl, rfl⟩, ⟨hid, hch, hps, hrec, hex⟩, hrest⟩
    · simp only [hjeq, ↓reduceIte] at h ⊢
      exact lookupJ_wJRel hrest h

private theorem maxCodeVar_lt_foldl {ps : List Nat} {acc : Nat} {base : Nat}
    (h : ps.foldl max acc < base) : ∀ x ∈ ps, x < base := by
  induction ps generalizing acc with
  | nil => intro _ hx; cases hx
  | cons y ys ih =>
    intro x hx
    simp only [List.foldl_cons] at h
    rcases List.mem_cons.mp hx with rfl | hm
    · have hge : ∀ (zs : List Nat) (a : Nat), a ≤ zs.foldl max a := by
        intro zs; induction zs with
        | nil => intro a; exact Nat.le_refl a
        | cons z zs' ihz => intro a; exact Nat.le_trans (Nat.le_max_left _ _) (ihz _)
      have := hge ys (max acc x)
      omega
    · exact ih h x hm

private theorem argsHas_false_of_all {p : Nat} :
    ∀ {xs : List Arg}, (∀ (i : Nat) (a : Arg), xs[i]? = some a → argHas p a = false) →
      argsHas p xs = false
  | [], _ => rfl
  | a :: rest, h => by
    simp only [argsHas, Bool.or_eq_false_iff]
    exact ⟨h 0 a rfl, argsHas_false_of_all (fun i a' hi => h (i + 1) a' hi)⟩

/-- Core same-clock refinement for `raiseWorkerBody` in `Q₁ := addWorkers P specs`. -/
private theorem raiseWorkerBody_refines {Q : Program}
    {orig worker idx p base : Nat} {c c' : CtorInfo} {fs : List Val}
    (hpLt : p < base)
    {k : Nat}
    (hSelf : ∀ vs, vs[idx]? = some (.ctor c' fs) →
      Result.Refines Eq (evalCall Q k orig vs)
        (evalCall Q k worker (replaceAt idx (fs.take c.arity) vs)))
    (hCharged : ∀ j < k, ∀ (al : Src.NatMap Nat) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry) (code : Code),
      WEnvRel p base c c' fs al ρ₁ ρ₂ →
      Forall2 (WJEntryRel orig worker idx p base c c' fs) J₁ J₂ →
      varNotBound p code = true →
      nonEscaping orig idx p c.key c.arity code = true →
      maxCodeVar code < base →
      Result.Refines Eq (eval Q j ρ₁ J₁ code)
        (eval Q j ρ₂ J₂ (raiseWorkerBody orig worker idx p c base al code))) :
    ∀ (m : Nat) (al : Src.NatMap Nat) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry) (code : Code),
      code.size + jweight J₁ ≤ m →
      WEnvRel p base c c' fs al ρ₁ ρ₂ →
      Forall2 (WJEntryRel orig worker idx p base c c' fs) J₁ J₂ →
      varNotBound p code = true →
      nonEscaping orig idx p c.key c.arity code = true →
      maxCodeVar code < base →
      Result.Refines Eq (eval Q k ρ₁ J₁ code)
        (eval Q k ρ₂ J₂ (raiseWorkerBody orig worker idx p c base al code)) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro al ρ₁ ρ₂ J₁ J₂ code hm hrel hJ hnb hne hmax
    cases code with
    | trap =>
      simp only [raiseWorkerBody, eval_trap]; exact .trap
    | ret a =>
      simp only [nonEscaping, Bool.not_eq_true'] at hne
      simp only [maxCodeVar] at hmax
      simp only [raiseWorkerBody, eval_ret]
      rw [wEnvRel_arg hrel hne hmax]
      exact Result.Refines.refl (fun _ => rfl)
    | jmp j as =>
      simp only [nonEscaping, Bool.not_eq_true'] at hne
      simp only [maxCodeVar] at hmax
      simp only [raiseWorkerBody, eval_jmp]
      cases hlu : lookupJ j J₁ with
      | none => exact .stuck
      | some pair₁ =>
        obtain ⟨e₁, rest₁⟩ := pair₁
        obtain ⟨e₂, rest₂, hlu₂, heRel, hrestRel⟩ := lookupJ_wJRel hJ hlu
        rw [hlu₂]
        simp only [Result.ofOption, Result.bind_ok]
        rw [← wEnvRel_args hrel hne hmax]
        cases hvs : evalArgs ρ₁ as with
        | none => exact .stuck
        | some vs =>
          simp only [Result.bind_ok, jumpTo]
          obtain ⟨hid, hch, hps, hrec, alE, hrelE, hbodyE, hnbE, hneE, hmaxE, hpsOk⟩ := heRel
          rw [← hps, ← hch]
          by_cases hlen : vs.length = e₁.params.length
          · simp only [hlen, ↓reduceIte]
            have hrel' := wEnvRel_bindAll e₁.params vs alE e₁.env e₂.env hrelE hlen.symm hpsOk
            have hJ' : Forall2 (WJEntryRel orig worker idx p base c c' fs) (e₁.after rest₁) (e₂.after rest₂) := by
              unfold JEntry.after; rw [← hrec]
              cases e₁.isRec with
              | false => exact hrestRel
              | true =>
                exact .cons ⟨hid, rfl, hps, rfl, alE, hrelE, hbodyE, hnbE, hneE, hmaxE, hpsOk⟩ hrestRel
            rw [hbodyE]
            cases hch1 : e₁.charged with
            | true =>
              cases k with
              | zero => exact .timeout
              | succ k₀ =>
                simp only [later]
                exact hCharged k₀ (Nat.lt_succ_self k₀) _ _ _ _ _ _ hrel' hJ' hnbE hneE hmaxE
            | false =>
              have hlt : e₁.body.size + jweight (e₁.after rest₁) < m := by
                have hw := lookupJ_weight j hlu
                have hafter := JEntry.jweight_after e₁ rest₁
                simp only [Code.size] at hm
                simp only [JEntry.weight, hch1, Bool.false_eq_true, ↓reduceIte] at hw
                omega
              exact ih _ hlt _ _ _ _ _ _ (Nat.le_refl _) hrel' hJ' hnbE hneE hmaxE
          · simp only [hlen, ↓reduceIte]; exact .stuck
    | jp j ps isRec b body =>
      simp only [varNotBound, Bool.and_eq_true, Bool.not_eq_true'] at hnb
      obtain ⟨⟨hnp, hnbB⟩, hnbK⟩ := hnb
      simp only [nonEscaping, hnp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hne
      have hneB : nonEscaping orig idx p c.key c.arity b = true := hne.1
      have hneK : nonEscaping orig idx p c.key c.arity body = true := hne.2
      simp only [maxCodeVar, Nat.max_lt] at hmax
      have hmaxPs : ps.foldl max 0 < base := hmax.1
      have hmaxB : maxCodeVar b < base := hmax.2.1
      have hmaxK : maxCodeVar body < base := hmax.2.2
      have hpsOk : ∀ x ∈ ps, x ≠ p ∧ x < base := fun x hx =>
        ⟨fun heq => (by subst heq; rw [List.contains_iff_mem.mpr hx] at hnp; exact Bool.noConfusion hnp),
         maxCodeVar_lt_foldl hmaxPs x hx⟩
      simp only [raiseWorkerBody, eval_jp]
      have hJ' : Forall2 (WJEntryRel orig worker idx p base c c' fs)
          ({ id := j, charged := false, env := ρ₁, params := ps, body := b, isRec } :: J₁)
          ({ id := j, charged := false, env := ρ₂, params := ps,
             body := raiseWorkerBody orig worker idx p c base (eraseAll al ps) b, isRec } :: J₂) :=
        .cons ⟨rfl, rfl, rfl, rfl, al, hrel, rfl, hnbB, hneB, hmaxB, hpsOk⟩ hJ
      have hlt : body.size + jweight ({ id := j, charged := false, env := ρ₁, params := ps, body := b, isRec } :: J₁) < m := by
        simp only [Code.size] at hm
        simp only [jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]
        omega
      exact ih _ hlt al ρ₁ ρ₂ _ _ body (Nat.le_refl _) hrel hJ' hnbK hneK hmaxK
    | case x alts d =>
      simp only [varNotBound, Bool.and_eq_true] at hnb
      simp only [nonEscaping, Bool.and_eq_true] at hne
      simp only [maxCodeVar, Nat.max_lt] at hmax
      obtain ⟨⟨hscrOk, hneAlts⟩, hneOpt⟩ := hne
      unfold raiseWorkerBody
      by_cases hxp : al.getD x x = p
      · have hxEqP : x = p := (wEnvRel_al_eq_p hrel hpLt).mp hxp
        subst hxEqP
        simp only [beq_self_eq_true, ↓reduceIte] at hscrOk
        cases alts with
        | nil => simp at hscrOk
        | cons a1 restA =>
          cases restA with
          | cons _ _ => simp at hscrOk
          | nil =>
            cases d with
            | some _ => simp at hscrOk
            | none =>
              obtain ⟨key, arm⟩ := a1
              have hkEq : key = c.key := beq_iff_eq.mp hscrOk
              subst hkEq
              simp only [hxp, beq_self_eq_true, ↓reduceIte]
              rw [eval_case, hrel.hp]
              simp only [Result.ofOption, Result.bind_ok, Val.asCtor, hrel.hck,
                evalAlts_cons, ↓reduceIte]
              simp only [varNotBoundAlts, Bool.and_eq_true] at hnb
              simp only [nonEscapingAlts, Bool.and_eq_true] at hneAlts
              simp only [maxAltsVar, Nat.max_lt] at hmax
              have hlt : arm.size + jweight J₁ < m := by
                simp only [Code.size, Code.altsSize] at hm; omega
              exact ih _ hlt al ρ₁ ρ₂ J₁ J₂ arm (Nat.le_refl _) hrel hJ hnb.1.1 hneAlts.1 hmax.2.1.1
      · have hxNeP : x ≠ p := fun h => hxp ((wEnvRel_al_eq_p hrel hpLt).mpr h)
        have hbf : (al.getD x x == p) = false := beq_false_of_ne hxp
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        rw [eval_case, eval_case, ← hrel.hagree x hxNeP hmax.1]
        cases hx1 : ρ₁.get? x with
        | none => exact .stuck
        | some vx =>
          simp only [Result.ofOption, Result.bind_ok]
          cases vx.asCtor Q.known with
          | none => exact .stuck
          | some pair =>
            obtain ⟨key, _⟩ := pair
            have hwalk : ∀ (as' : List Alt),
                varNotBoundAlts p as' = true →
                nonEscapingAlts orig idx p c.key c.arity as' = true →
                maxAltsVar as' < base →
                Code.altsSize as' + Code.optSize d + 2 + jweight J₁ ≤ m →
                Result.Refines Eq (evalAlts Q k ρ₁ J₁ key as' d)
                  (evalAlts Q k ρ₂ J₂ key (raiseWorkerAlts orig worker idx p c base al as')
                    (raiseWorkerOpt orig worker idx p c base al d)) := by
              intro as'
              induction as' with
              | nil =>
                intro _ _ _ hsz
                simp only [raiseWorkerAlts]
                rw [evalAlts_nil, evalAlts_nil]
                cases d with
                | none => exact .stuck
                | some dc =>
                  simp only [raiseWorkerOpt]
                  simp only [varNotBoundOpt] at hnb
                  simp only [nonEscapingOpt] at hneOpt
                  simp only [maxOptVar] at hmax
                  have hlt : dc.size + jweight J₁ < m := by
                    simp only [Code.altsSize, Code.optSize] at hsz; omega
                  exact ih _ hlt al ρ₁ ρ₂ J₁ J₂ dc (Nat.le_refl _) hrel hJ hnb.2 hneOpt hmax.2.2
              | cons a rest ihA =>
                intro hnbA hneA hmaxA hsz
                obtain ⟨akey, abody⟩ := a
                simp only [varNotBoundAlts, Bool.and_eq_true] at hnbA
                simp only [nonEscapingAlts, Bool.and_eq_true] at hneA
                simp only [maxAltsVar, Nat.max_lt] at hmaxA
                simp only [raiseWorkerAlts, evalAlts_cons]
                by_cases hkeq : akey = key
                · simp only [hkeq, ↓reduceIte]
                  have hlt : abody.size + jweight J₁ < m := by
                    simp only [Code.altsSize] at hsz; omega
                  exact ih _ hlt al ρ₁ ρ₂ J₁ J₂ abody (Nat.le_refl _) hrel hJ
                    hnbA.1 hneA.1 hmaxA.1
                · simp only [hkeq, ↓reduceIte]
                  exact ihA hnbA.2 hneA.2 hmaxA.2 (by simp only [Code.altsSize] at hsz ⊢; omega)
            exact hwalk alts hnb.1 hneAlts hmax.2.1 (by simpa only [Code.size] using hm)
    | tcall g as =>
      simp only [nonEscaping, callArgsNonEscaping] at hne
      simp only [maxCodeVar] at hmax
      dsimp only [raiseWorkerBody]
      by_cases hhit : (g == orig && ((substArgs al as)[idx]? == some (.var p))) = true
      · simp only [hhit, ↓reduceIte]
        rw [eval_tcall, eval_tcall]
        simp only [Bool.and_eq_true, beq_iff_eq] at hhit
        obtain ⟨rfl, hidx⟩ := hhit
        simp only [beq_self_eq_true, ↓reduceIte] at hne
        cases hvs : evalArgs ρ₁ as with
        | none => exact .stuck
        | some vs =>
          obtain ⟨hvs2, hvi⟩ := wEnvRel_callArgs_replace hrel hpLt hne hmax hidx hvs
          rw [hvs2]
          simp only [Result.ofOption, Result.bind_ok]
          exact hSelf vs hvi
      · simp only [hhit, Bool.false_eq_true, ↓reduceIte]
        rw [eval_tcall, eval_tcall]
        have hnoP : argsHas p as = false := by
          by_cases hg : g = orig
          · subst hg
            simp only [beq_self_eq_true, ↓reduceIte] at hne
            have hnotIdx : (substArgs al as)[idx]? ≠ some (.var p) := by
              intro h; apply hhit; simp [h]
            have hall' : ∀ (i : Nat) (a : Arg), as[i]? = some a → argHas p a = false := by
              intro i a hi
              by_cases hieq : i = idx
              · subst hieq
                cases a with
                | var y =>
                  simp only [argHas, beq_eq_false_iff_ne]
                  intro heq; subst heq
                  apply hnotIdx
                  simp only [substArgs, List.getElem?_map, hi, Option.map_some, substArg]
                  rw [(wEnvRel_al_eq_p hrel hpLt).mpr rfl]
                | lit _ | erased => rfl
              · have hlti : i < as.length := (List.getElem?_eq_some_iff.mp hi).1
                have hval : as[i] = a := (List.getElem?_eq_some_iff.mp hi).2
                have hmem : (a, i) ∈ as.zipIdx := by
                  rw [List.mem_iff_getElem?]
                  exact ⟨i, by rw [List.getElem?_zipIdx]; simp [hlti, hval]⟩
                have h1 := List.all_eq_true.mp hne (a, i) hmem
                simpa [hieq] using h1
            exact argsHas_false_of_all hall'
          · have hbf : (g == orig) = false := beq_false_of_ne hg
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hne
            exact hne
        rw [← wEnvRel_args hrel hnoP hmax]
        cases evalArgs ρ₁ as with
        | none => exact .stuck
        | some vs => exact Result.Refines.refl (fun _ => rfl)
    | bind x rhs body =>
      simp only [varNotBound, Bool.and_eq_true, bne_iff_ne] at hnb
      obtain ⟨hxp, hnbK⟩ := hnb
      simp only [maxCodeVar, Nat.max_lt] at hmax
      have hxLt : x < base := hmax.1.1
      have hmaxR : maxRhsVar rhs < base := hmax.1.2
      have hmaxK : maxCodeVar body < base := hmax.2
      have hlt : body.size + jweight J₁ < m := by simp only [Code.size] at hm; omega
      cases rhs with
      | proj y ck j =>
        simp only [nonEscaping, Bool.and_eq_true, beq_false_of_ne hxp, Bool.false_eq_true,
          ↓reduceIte] at hne
        obtain ⟨hprojOk, hneK⟩ := hne
        dsimp only [raiseWorkerBody]
        by_cases hyp : al.getD y y = p
        · have hyEqP : y = p := (wEnvRel_al_eq_p hrel hpLt).mp hyp
          subst y
          simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
            decide_eq_true_eq] at hprojOk
          obtain ⟨rfl, hjlt⟩ := hprojOk
          simp only [hyp, beq_self_eq_true, hjlt, decide_true, Bool.and_true, ↓reduceIte]
          rw [eval_bind_proj]
          have hltFs : j < fs.length := Nat.lt_of_lt_of_le hjlt hrel.hflen
          have hget : fs[j]? = some fs[j] := List.getElem?_eq_getElem hltFs
          have hrhs : evalRhs Q ρ₁ (.proj p c.key j) = .ok fs[j] := by
            simp only [evalRhs, hrel.hp, Val.asCtor, hrel.hck, ↓reduceIte, hget, Result.ofOption]
          rw [hrhs, Result.bind_ok]
          exact ih _ hlt (al.insert x (base + j)) (ρ₁.insert x fs[j]) ρ₂ J₁ J₂ body (Nat.le_refl _)
            (wEnvRel_insert_alias hrel hxp hjlt hget) hJ hnbK hneK hmaxK
        · have hyNeP : y ≠ p := fun h => hyp ((wEnvRel_al_eq_p hrel hpLt).mpr h)
          have hbf : (al.getD y y == p) = false := beq_false_of_ne hyp
          simp only [hbf, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
          rw [eval_bind_proj, eval_bind_proj]
          have heqRhs : evalRhs Q ρ₁ (.proj y ck j) = evalRhs Q ρ₂ (.proj (al.getD y y) ck j) := by
            simp [evalRhs, hrel.hagree y hyNeP (by simpa [maxRhsVar] using hmaxR)]
          rw [heqRhs]
          apply refines_bind (Result.Refines.refl (fun _ => rfl))
          intro v _ _
          exact ih _ hlt (al.erase x) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ body (Nat.le_refl _)
            (wEnvRel_insert_other hrel hxp hxLt v) hJ hnbK hneK hmaxK
      | call g as =>
        simp only [nonEscaping, callArgsNonEscaping, Bool.and_eq_true, beq_false_of_ne hxp,
          Bool.false_eq_true, ↓reduceIte] at hne
        obtain ⟨hcallOk, hneK⟩ := hne
        dsimp only [raiseWorkerBody]
        by_cases hhit : (g == orig && ((substArgs al as)[idx]? == some (.var p))) = true
        · simp only [hhit, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq] at hhit
          obtain ⟨rfl, hidx⟩ := hhit
          simp only [beq_self_eq_true, ↓reduceIte] at hcallOk
          rw [eval_bindCall, eval_bindCall]
          cases hvs : evalArgs ρ₁ as with
          | none => exact .stuck
          | some vs =>
            obtain ⟨hvs2, hvi⟩ := wEnvRel_callArgs_replace hrel hpLt hcallOk hmaxR hidx hvs
            rw [hvs2]
            simp only [Result.ofOption, Result.bind_ok]
            apply refines_bind (hSelf vs hvi)
            intro v _ _
            exact ih _ hlt (al.erase x) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ body (Nat.le_refl _)
              (wEnvRel_insert_other hrel hxp hxLt v) hJ hnbK hneK hmaxK
        · simp only [hhit, Bool.false_eq_true, ↓reduceIte]
          have hnoP : argsHas p as = false := by
            by_cases hg : g = orig
            · subst hg
              simp only [beq_self_eq_true, ↓reduceIte] at hcallOk
              have hnotIdx : (substArgs al as)[idx]? ≠ some (.var p) := by
                intro h; apply hhit; simp [h]
              have hall' : ∀ (i : Nat) (a : Arg), as[i]? = some a → argHas p a = false := by
                intro i a hi
                by_cases hieq : i = idx
                · subst hieq
                  cases a with
                  | var y =>
                    simp only [argHas, beq_eq_false_iff_ne]
                    intro heq; subst heq
                    apply hnotIdx
                    simp only [substArgs, List.getElem?_map, hi, Option.map_some, substArg]
                    rw [(wEnvRel_al_eq_p hrel hpLt).mpr rfl]
                  | lit _ | erased => rfl
                · have hlti : i < as.length := (List.getElem?_eq_some_iff.mp hi).1
                  have hval : as[i] = a := (List.getElem?_eq_some_iff.mp hi).2
                  have hmem : (a, i) ∈ as.zipIdx := by
                    rw [List.mem_iff_getElem?]
                    exact ⟨i, by rw [List.getElem?_zipIdx]; simp [hlti, hval]⟩
                  have h1 := List.all_eq_true.mp hcallOk (a, i) hmem
                  simpa [hieq] using h1
              exact argsHas_false_of_all hall'
            · have hbf : (g == orig) = false := beq_false_of_ne hg
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hcallOk
              exact hcallOk
          rw [eval_bindCall, eval_bindCall, ← wEnvRel_args hrel hnoP hmaxR]
          cases evalArgs ρ₁ as with
          | none => exact .stuck
          | some vs =>
            simp only [Result.ofOption, Result.bind_ok]
            apply refines_bind (Result.Refines.refl (fun _ => rfl))
            intro v _ _
            exact ih _ hlt (al.erase x) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ body (Nat.le_refl _)
              (wEnvRel_insert_other hrel hxp hxLt v) hJ hnbK hneK hmaxK
      | arg a =>
        simp only [nonEscaping, Bool.and_eq_true, Bool.not_eq_true', beq_false_of_ne hxp,
          Bool.false_eq_true, ↓reduceIte] at hne
        simp only [raiseWorkerBody, substRhs]
        rw [eval_bind_arg, eval_bind_arg]
        have heqR := wEnvRel_rhs (P := Q) hrel hne.1 hmaxR
        simp only [substRhs] at heqR
        rw [← heqR]
        apply refines_bind (Result.Refines.refl (fun _ => rfl))
        intro v _ _
        exact ih _ hlt (al.erase x) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ body (Nat.le_refl _)
          (wEnvRel_insert_other hrel hxp hxLt v) hJ hnbK hne.2 hmaxK
      | ctor ci as =>
        simp only [nonEscaping, Bool.and_eq_true, Bool.not_eq_true', beq_false_of_ne hxp,
          Bool.false_eq_true, ↓reduceIte] at hne
        simp only [raiseWorkerBody, substRhs]
        rw [eval_bind_ctor, eval_bind_ctor]
        have heqR := wEnvRel_rhs (P := Q) hrel hne.1 hmaxR
        simp only [substRhs] at heqR
        rw [← heqR]
        apply refines_bind (Result.Refines.refl (fun _ => rfl))
        intro v _ _
        exact ih _ hlt (al.erase x) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ body (Nat.le_refl _)
          (wEnvRel_insert_other hrel hxp hxLt v) hJ hnbK hne.2 hmaxK
      | prim op as =>
        simp only [nonEscaping, Bool.and_eq_true, Bool.not_eq_true', beq_false_of_ne hxp,
          Bool.false_eq_true, ↓reduceIte] at hne
        simp only [raiseWorkerBody, substRhs]
        rw [eval_bind_prim, eval_bind_prim]
        have heqR := wEnvRel_rhs (P := Q) hrel hne.1 hmaxR
        simp only [substRhs] at heqR
        rw [← heqR]
        apply refines_bind (Result.Refines.refl (fun _ => rfl))
        intro v _ _
        exact ih _ hlt (al.erase x) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ body (Nat.le_refl _)
          (wEnvRel_insert_other hrel hxp hxLt v) hJ hnbK hne.2 hmaxK

private theorem allDistinct_nodup : ∀ {xs : List Nat}, allDistinct xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, h =>
    let ⟨h1, h2⟩ := allDistinct_cons h
    List.nodup_cons.mpr ⟨h1, allDistinct_nodup h2⟩

private theorem nodup_allDistinct : ∀ {xs : List Nat}, xs.Nodup → allDistinct xs = true
  | [], _ => rfl
  | _ :: _, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
    simp [allDistinct, h1, nodup_allDistinct h2]

/-- Build the initial `WEnvRel` at entry to `makeWorker s fd`. -/
private theorem init_wEnvRel {s : Spec} {fd : Fun} {p : Nat} {pRep : Rep}
    {c' : CtorInfo} {fs : List Val} {vs : List Val}
    (hdist : allDistinct (fd.params.map (·.1)) = true)
    (hp : fd.params[s.idx]? = some (p, pRep))
    (hlen : vs.length = fd.params.length)
    (hvi : vs[s.idx]? = some (.ctor c' fs))
    (hck : c'.key = s.ctor.key) (hflen : s.ctor.arity ≤ fs.length) :
    WEnvRel p (freshBase fd) s.ctor c' fs .leaf
      (bindAll .leaf (fd.params.map (·.1)) vs)
      (bindAll .leaf ((replaceAt s.idx ((List.range s.ctor.arity).map fun j => (freshBase fd + j, Rep.tobj)) fd.params).map (·.1))
        (replaceAt s.idx (fs.take s.ctor.arity) vs)) := by
  let base := freshBase fd
  let extraPs := (List.range s.ctor.arity).map fun j => base + j
  have htakeLen : (fs.take s.ctor.arity).length = s.ctor.arity := by
    rw [List.length_take, Nat.min_eq_left hflen]
  have hmapEq : ((replaceAt s.idx ((List.range s.ctor.arity).map fun j => (base + j, Rep.tobj)) fd.params).map (·.1)) =
      replaceAt s.idx extraPs (fd.params.map (·.1)) := by
    rw [replaceAt_map]; congr 1
    simp [extraPs, List.map_map]
  rw [hmapEq]
  have hsplit : ∀ {α : Type} (idx : Nat) (xs : List α) (x : α),
      xs[idx]? = some x → xs = xs.take idx ++ x :: xs.drop (idx + 1) := by
    intro α idx xs x hx
    have hlt := (List.getElem?_eq_some_iff.mp hx).1
    have hval := (List.getElem?_eq_some_iff.mp hx).2
    have h1 := List.take_append_drop idx xs
    rw [List.drop_eq_getElem_cons hlt, hval] at h1
    exact h1.symm
  have hreplEq : ∀ {α : Type} (idx : Nat) (repl xs : List α) (x : α),
      xs[idx]? = some x → replaceAt idx repl xs = xs.take idx ++ repl ++ xs.drop (idx + 1) := by
    intro α idx repl xs
    induction xs generalizing idx with
    | nil => intro x hx; simp at hx
    | cons y ys ih =>
      intro x hx
      cases idx with
      | zero => simp [replaceAt]
      | succ n =>
        simp only [List.getElem?_cons_succ] at hx
        simp only [replaceAt, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
        rw [ih n x hx]
  have hpMap : (fd.params.map (·.1))[s.idx]? = some p := by simp [List.getElem?_map, hp]
  have hpsEq := hsplit s.idx (fd.params.map (·.1)) p hpMap
  have hvsEq := hsplit s.idx vs (.ctor c' fs) hvi
  have hpsR := hreplEq s.idx extraPs (fd.params.map (·.1)) p hpMap
  have hvsR := hreplEq s.idx (fs.take s.ctor.arity) vs (.ctor c' fs) hvi
  have hlenTake : ((fd.params.map (·.1)).take s.idx).length = (vs.take s.idx).length := by
    simp [List.length_take, hlen]
  have hlenEx : extraPs.length = (fs.take s.ctor.arity).length := by
    simp [extraPs, htakeLen]
  have hpAllLt : ∀ q ∈ fd.params.map (·.1), q < freshBase fd := by
    intro q hq
    obtain ⟨⟨q', r'⟩, hm, rfl⟩ := List.mem_map.mp hq
    exact freshBase_gt_param fd hm
  have hdropLt : ∀ q ∈ (fd.params.map (·.1)).drop (s.idx + 1), q < freshBase fd :=
    fun q hq => hpAllLt q (List.mem_of_mem_drop hq)
  have hexGe : ∀ q ∈ extraPs, freshBase fd ≤ q := by
    intro q hq; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq; dsimp only [base]; omega
  refine ⟨?_, hck, hflen, ?_, ?_, (fun _ _ h => by cases h), rfl⟩
  · exact bindAll_get?_distinct hdist (by simp [hlen]) hpMap hvi
  · intro j hj
    rw [hpsR, hvsR, bindAll_append (by simp [hlenTake, hlenEx]),
      bindAll_preserve_neq (target := freshBase fd + j) ((fd.params.map (·.1)).drop (s.idx + 1)) _
        (fun q hq => Nat.ne_of_gt (Nat.lt_of_lt_of_le (hdropLt q hq) (Nat.le_add_right _ _))),
      bindAll_append hlenTake]
    have hltFs : j < fs.length := Nat.lt_of_lt_of_le hj hflen
    have hget : (fs.take s.ctor.arity)[j]? = some fs[j] := by
      rw [List.getElem?_take_of_lt hj, List.getElem?_eq_getElem hltFs]
    have hres := bindAll_range_get? base 0
      (bindAll .leaf ((fd.params.map (·.1)).take s.idx) (vs.take s.idx))
      (fs.take s.ctor.arity) j fs[j] hget
    rw [htakeLen] at hres
    simpa [extraPs, List.getElem?_eq_getElem hltFs] using hres
  · intro y hyp hyLt
    simp only [Src.NatMap.getD, Src.NatMap.get?, Option.getD_none]
    have hL : bindAll .leaf (fd.params.map (·.1)) vs =
        bindAll .leaf ((fd.params.map (·.1)).take s.idx ++ p :: (fd.params.map (·.1)).drop (s.idx + 1))
          (vs.take s.idx ++ .ctor c' fs :: vs.drop (s.idx + 1)) := by
      rw [← hpsEq, ← hvsEq]
    rw [hpsR, hvsR, hL]
    rw [bindAll_append hlenTake, bindAll_append (by simp [hlenTake, hlenEx]), bindAll_append hlenTake]
    simp only [bindAll]
    by_cases hyd : y ∈ (fd.params.map (·.1)).drop (s.idx + 1)
    · have ⟨i, hi⟩ := List.mem_iff_getElem?.mp hyd
      have hdropLen : ((fd.params.map (·.1)).drop (s.idx + 1)).length = (vs.drop (s.idx + 1)).length := by
        simp [hlen]
      have hdistDrop : allDistinct ((fd.params.map (·.1)).drop (s.idx + 1)) = true := by
        have hnd := allDistinct_nodup hdist
        rw [hpsEq] at hnd
        exact nodup_allDistinct (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
      have hilt : i < (vs.drop (s.idx + 1)).length := by
        rw [← hdropLen]; exact (List.getElem?_eq_some_iff.mp hi).1
      have hvi' : (vs.drop (s.idx + 1))[i]? = some (vs.drop (s.idx + 1))[i] :=
        List.getElem?_eq_getElem hilt
      rw [bindAll_get?_distinct hdistDrop hdropLen hi hvi',
        bindAll_get?_distinct hdistDrop hdropLen hi hvi']
    · rw [bindAll_preserve_neq (target := y) ((fd.params.map (·.1)).drop (s.idx + 1)) _
          (fun q hq heq => by subst heq; exact hyd hq),
        bindAll_preserve_neq (target := y) ((fd.params.map (·.1)).drop (s.idx + 1)) _
          (fun q hq heq => by subst heq; exact hyd hq),
        nm_get?_insert_ne hyp,
        bindAll_preserve_neq (target := y) extraPs _
          (fun q hq heq => by have := hexGe q hq; omega)]

/-- **Micro-step 1 (`addWorkers`)**: for every `s ∈ specs` and matching record argument at `s.idx`,
`s.orig` refines `s.worker` at the exact same clock `k`. -/
private theorem addWorkers_worker_refines {P : Program} {specs : List Spec}
    (hok : specsOk P specs = true) :
    ∀ k (s : Spec), s ∈ specs → ∀ (vs : List Val) (c' : CtorInfo) (fs : List Val),
      vs[s.idx]? = some (.ctor c' fs) → c'.key = s.ctor.key → s.ctor.arity ≤ fs.length →
      Result.Refines Eq (evalCall (addWorkers P specs) k s.orig vs)
        (evalCall (addWorkers P specs) k s.worker (replaceAt s.idx (fs.take s.ctor.arity) vs)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    intro s hs vs c' fs hvi hck hflen
    let hsp := (specsOk_unpack hok).spec
    let hsOk := hsp s hs
    let Q := addWorkers P specs
    have hOrig : Q.fun? s.orig = some hsOk.fd := by
      rw [addWorkers_fun?_orig hok hsOk.origLt]; exact hsOk.hfd
    have hWork : Q.fun? s.worker = some (makeWorker s hsOk.fd) :=
      addWorkers_fun?_worker hok hs hsOk.hfd
    rw [evalCall_of Q k hOrig, evalCall_of Q k hWork]
    unfold callFun
    have htakeLen : (fs.take s.ctor.arity).length = s.ctor.arity := by
      rw [List.length_take, Nat.min_eq_left hflen]
    have hlenW : (makeWorker s hsOk.fd).params.length + 1 = hsOk.fd.params.length + s.ctor.arity := by
      simpa [makeWorker, List.length_map, List.length_range] using
        replaceAt_length s.idx ((List.range s.ctor.arity).map fun j => (freshBase hsOk.fd + j, Rep.tobj))
          hsOk.fd.params hsOk.idxLt
    by_cases hlen : vs.length = hsOk.fd.params.length
    · have hlenR : (replaceAt s.idx (fs.take s.ctor.arity) vs).length =
          (makeWorker s hsOk.fd).params.length := by
        have hidxLt := hsOk.idxLt
        have h1 := replaceAt_length s.idx (fs.take s.ctor.arity) vs (by omega)
        rw [htakeLen] at h1; omega
      simp only [hlen, hlenR, ↓reduceIte]
      cases k with
      | zero => exact .timeout
      | succ k₀ =>
        simp only [later, makeWorker]
        have hpEq : ((hsOk.fd.params[s.idx]?).map (·.1)).getD 0 = hsOk.p := by
          simp [hsOk.hp]
        rw [hpEq]
        have hpLt : hsOk.p < freshBase hsOk.fd :=
          freshBase_gt_param hsOk.fd (List.mem_of_getElem? hsOk.hp)
        have hinit := init_wEnvRel hsOk.distinctParams hsOk.hp hlen hvi hck hflen
        have hSelf : ∀ vs', vs'[s.idx]? = some (.ctor c' fs) →
            Result.Refines Eq (evalCall Q k₀ s.orig vs')
              (evalCall Q k₀ s.worker (replaceAt s.idx (fs.take s.ctor.arity) vs')) :=
          fun vs' hvi' => ihk k₀ (Nat.lt_succ_self k₀) s hs vs' c' fs hvi' hck hflen
        have hCharged : ∀ j < k₀, ∀ al ρ₁ ρ₂ J₁ J₂ code,
            WEnvRel hsOk.p (freshBase hsOk.fd) s.ctor c' fs al ρ₁ ρ₂ →
            Forall2 (WJEntryRel s.orig s.worker s.idx hsOk.p (freshBase hsOk.fd) s.ctor c' fs) J₁ J₂ →
            varNotBound hsOk.p code = true →
            nonEscaping s.orig s.idx hsOk.p s.ctor.key s.ctor.arity code = true →
            maxCodeVar code < freshBase hsOk.fd →
            Result.Refines Eq (eval Q j ρ₁ J₁ code)
              (eval Q j ρ₂ J₂ (raiseWorkerBody s.orig s.worker s.idx hsOk.p s.ctor (freshBase hsOk.fd) al code)) := by
          intro j hj
          induction j using Nat.strongRecOn with
          | ind j ihj =>
            intro al ρ₁ ρ₂ J₁ J₂ code hrel hJ hnb hne hmax
            exact raiseWorkerBody_refines hpLt
              (fun vs' hvi' => ihk j (Nat.lt_trans hj (Nat.lt_succ_self k₀)) s hs vs' c' fs hvi' hck hflen)
              (fun j' hj' => ihj j' hj' (Nat.lt_trans hj' hj))
              (code.size + jweight J₁) al ρ₁ ρ₂ J₁ J₂ code (Nat.le_refl _) hrel hJ hnb hne hmax
        exact raiseWorkerBody_refines hpLt hSelf hCharged (hsOk.fd.body.size + jweight [])
          .leaf _ _ [] [] hsOk.fd.body (Nat.le_refl _) hinit .nil
          hsOk.notBound hsOk.nonEsc (freshBase_gt_body hsOk.fd)
    · simp only [hlen, ↓reduceIte]; exact .stuck

/-- Same-clock refinement from `P` to `addWorkers P specs` (adding workers at fresh `none` slots
preserves all original evaluations and refines stuck out-of-range calls). -/
private theorem addWorkers_eval_refines {P : Program} {specs : List Spec}
    (hok : specsOk P specs = true) :
    ∀ k,
      (∀ f vs, Result.Refines Eq (evalCall P k f vs) (evalCall (addWorkers P specs) k f vs)) ∧
      (∀ m ρ J c, c.size + jweight J ≤ m →
        Result.Refines Eq (eval P k ρ J c) (eval (addWorkers P specs) k ρ J c)) := by
  let Q := addWorkers P specs
  have hevalRhs : ∀ ρ r, evalRhs Q ρ r = evalRhs P ρ r :=
    fun ρ r => evalRhs_same_meta (addWorkers_ctors P specs) (addWorkers_known P specs) ρ r
  have hfunP : ∀ {g fd}, P.fun? g = some fd → Q.fun? g = some fd := by
    intro g fd hpf
    have hne : ∀ s ∈ specs, s.worker ≠ g := by
      intro s hs heq; subst heq
      rw [((specsOk_unpack hok).spec s hs).workerNone] at hpf; cases hpf
    rw [show Q.fun? g = P.fun? g from foldl_addWorkers_other P specs P.funs g hne, hpf]
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    have hCall : ∀ f vs, Result.Refines Eq (evalCall P k f vs) (evalCall Q k f vs) := by
      intro f vs
      cases hpf : P.fun? f with
      | none => rw [evalCall_eq, hpf]; exact .stuck
      | some fd =>
        rw [evalCall_of P k hpf, evalCall_of Q k (hfunP hpf)]
        unfold callFun
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          cases k with
          | zero => exact .timeout
          | succ k₀ =>
            simp only [later]
            exact (ihk k₀ (Nat.lt_succ_self k₀)).2 (fd.body.size + jweight []) _ [] fd.body (Nat.le_refl _)
        · simp only [hlen, ↓reduceIte]; exact .stuck
    refine ⟨hCall, fun m => ?_⟩
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro ρ J c hm
      cases c with
      | trap => simp [eval_trap]; exact .trap
      | ret a => simp [eval_ret]; exact Result.Refines.refl (fun _ => rfl)
      | tcall g as =>
        rw [eval_tcall, eval_tcall]
        cases evalArgs ρ as with
        | none => exact .stuck
        | some vs => simp only [Result.ofOption, Result.bind_ok]; exact hCall g vs
      | jmp j as =>
        rw [eval_jmp, eval_jmp]
        cases hlu : lookupJ j J with
        | none => exact .stuck
        | some pair =>
          obtain ⟨e, rest⟩ := pair
          simp only [Result.ofOption, Result.bind_ok]
          cases evalArgs ρ as with
          | none => exact .stuck
          | some vs =>
            simp only [Result.bind_ok, jumpTo]
            by_cases hlen : vs.length = e.params.length
            · simp only [hlen, ↓reduceIte]
              cases hch : e.charged with
              | true =>
                cases k with
                | zero => exact .timeout
                | succ k₀ =>
                  simp only [later]
                  exact (ihk k₀ (Nat.lt_succ_self k₀)).2 _ _ _ _ (Nat.le_refl _)
              | false =>
                have hlt : e.body.size + jweight (e.after rest) < m := by
                  have hw := lookupJ_weight j hlu
                  have hafter := JEntry.jweight_after e rest
                  simp only [Code.size] at hm
                  simp only [JEntry.weight, hch, Bool.false_eq_true, ↓reduceIte] at hw
                  omega
                exact ih _ hlt _ _ _ (Nat.le_refl _)
            · simp only [hlen, ↓reduceIte]; exact .stuck
      | jp j ps isRec b body =>
        rw [eval_jp, eval_jp]
        have hlt : body.size + jweight ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec } :: J) < m := by
          simp only [Code.size] at hm
          simp only [jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]
          omega
        exact ih _ hlt _ _ _ (Nat.le_refl _)
      | case x alts d =>
        rw [eval_case, eval_case]
        cases ρ.get? x with
        | none => exact .stuck
        | some v =>
          simp only [Result.ofOption, Result.bind_ok, addWorkers_known]
          cases v.asCtor P.known with
          | none => exact .stuck
          | some pair =>
            obtain ⟨key, _⟩ := pair
            have hwalk : ∀ (as' : List Alt),
                Code.altsSize as' + Code.optSize d + 2 + jweight J ≤ m →
                Result.Refines Eq (evalAlts P k ρ J key as' d) (evalAlts Q k ρ J key as' d) := by
              intro as'
              induction as' with
              | nil =>
                intro hsz
                rw [evalAlts_nil, evalAlts_nil]
                cases d with
                | none => exact .stuck
                | some dc =>
                  have hlt : dc.size + jweight J < m := by
                    simp only [Code.altsSize, Code.optSize] at hsz; omega
                  exact ih _ hlt _ _ _ (Nat.le_refl _)
              | cons a rest ihA =>
                intro hsz
                obtain ⟨akey, abody⟩ := a
                rw [evalAlts_cons, evalAlts_cons]
                by_cases hkeq : akey = key
                · simp only [hkeq, ↓reduceIte]
                  have hlt : abody.size + jweight J < m := by
                    simp only [Code.altsSize] at hsz; omega
                  exact ih _ hlt _ _ _ (Nat.le_refl _)
                · simp only [hkeq, ↓reduceIte]
                  exact ihA (by simp only [Code.altsSize] at hsz ⊢; omega)
            exact hwalk alts (by simpa only [Code.size] using hm)
      | bind x rhs body =>
        have hlt : body.size + jweight J < m := by simp only [Code.size] at hm; omega
        cases rhs with
        | call g as =>
          rw [eval_bindCall, eval_bindCall]
          cases evalArgs ρ as with
          | none => exact .stuck
          | some vs =>
            simp only [Result.ofOption, Result.bind_ok]
            exact refines_bind (hCall g vs) fun v _ _ => ih _ hlt _ _ _ (Nat.le_refl _)
        | arg a =>
          rw [eval_bind_arg, eval_bind_arg, hevalRhs]
          exact refines_bind (Result.Refines.refl (fun _ => rfl)) fun v _ _ => ih _ hlt _ _ _ (Nat.le_refl _)
        | ctor ci as =>
          rw [eval_bind_ctor, eval_bind_ctor, hevalRhs]
          exact refines_bind (Result.Refines.refl (fun _ => rfl)) fun v _ _ => ih _ hlt _ _ _ (Nat.le_refl _)
        | proj y ck i =>
          rw [eval_bind_proj, eval_bind_proj, hevalRhs]
          exact refines_bind (Result.Refines.refl (fun _ => rfl)) fun v _ _ => ih _ hlt _ _ _ (Nat.le_refl _)
        | prim op as =>
          rw [eval_bind_prim, eval_bind_prim, hevalRhs]
          exact refines_bind (Result.Refines.refl (fun _ => rfl)) fun v _ _ => ih _ hlt _ _ _ (Nat.le_refl _)

/-! ## Section 6: Micro-steps 2+3 (`rewriteProgram` + `wrapStrictProgram`) -/

/-- Known-constructor invariant for `rewriteCalls`. -/
private def KnownOk (ρ₁ : Env) (known : List (Nat × CtorInfo × List Arg)) : Prop :=
  ∀ z c es, (z, c, es) ∈ known →
    ∃ ws, evalArgs ρ₁ es = some ws ∧ ws.length = c.arity ∧ ρ₁.get? z = some (.ctor c ws)

private theorem lookupKnown_mem {z : Nat} {c : CtorInfo} {es : List Arg} :
    ∀ {known : List (Nat × CtorInfo × List Arg)},
      lookupKnown z known = some (c, es) → (z, c, es) ∈ known
  | [], h => by cases h
  | (w, cw, esw) :: rest, h => by
    simp only [lookupKnown] at h
    split at h
    · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookupKnown_mem h)

private theorem evalArgs_insert_not_has {ρ : Env} {x : Nat} {v : Val} :
    ∀ {es : List Arg}, argsHas x es = false → evalArgs (ρ.insert x v) es = evalArgs ρ es
  | [], _ => rfl
  | a :: es, h => by
    simp only [argsHas, Bool.or_eq_false_iff] at h
    simp only [evalArgs]
    have ha : a.eval (ρ.insert x v) = a.eval ρ := by
      cases a with
      | var y =>
        simp only [argHas, beq_eq_false_iff_ne] at h
        exact nm_get?_insert_ne h.1
      | lit _ | erased => rfl
    rw [ha, evalArgs_insert_not_has h.2]

private theorem knownOk_kill {ρ : Env} {known : List (Nat × CtorInfo × List Arg)}
    (h : KnownOk ρ known) (x : Nat) (v : Val) :
    KnownOk (ρ.insert x v) (killKnown x known) := by
  intro z c es hmem
  simp only [killKnown, List.mem_filter, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hmem
  obtain ⟨hmem0, hzx, hnoX⟩ := hmem
  obtain ⟨ws, hes, hwlen, hz⟩ := h z c es hmem0
  exact ⟨ws, by rw [evalArgs_insert_not_has hnoX]; exact hes, hwlen,
    by rw [nm_get?_insert_ne hzx]; exact hz⟩

private theorem knownOk_bindAll {ρ : Env} :
    ∀ (ps : List Nat) (vs : List Val) (known : List (Nat × CtorInfo × List Arg)),
      KnownOk ρ known → ps.length = vs.length →
      KnownOk (bindAll ρ ps vs) (killKnownAll ps known)
  | [], [], _, h, _ => h
  | x :: ps, v :: vs, known, h, hlen =>
    knownOk_bindAll ps vs (killKnown x known) (knownOk_kill h x v) (by simpa using hlen)
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

private theorem evalArgs_agree {ρ₁ ρ₂ : Env} :
    ∀ {as : List Arg}, (∀ y, argsHas y as = true → ρ₁.get? y = ρ₂.get? y) →
      evalArgs ρ₁ as = evalArgs ρ₂ as
  | [], _ => rfl
  | a :: as, hag => by
    simp only [evalArgs]
    have ha : a.eval ρ₁ = a.eval ρ₂ := by
      cases a with
      | var y => exact hag y (by simp [argsHas, argHas])
      | lit _ | erased => rfl
    rw [ha, evalArgs_agree (fun y hy => hag y (by simp [argsHas, hy]))]

private theorem evalRhs_agree {P : Program} {ρ₁ ρ₂ : Env} {r : Rhs}
    (hag : ∀ y, rhsHas y r = true → ρ₁.get? y = ρ₂.get? y) :
    evalRhs P ρ₁ r = evalRhs P ρ₂ r := by
  cases r with
  | arg a =>
    cases a with
    | var y => simp [evalRhs, Arg.eval, hag y (by simp [rhsHas, argHas])]
    | lit _ | erased => rfl
  | ctor ci as =>
    simp [evalRhs, evalArgs_agree (fun y hy => hag y (by simpa [rhsHas] using hy))]
  | proj y ck i =>
    simp [evalRhs, hag y (by simp [rhsHas])]
  | prim op as =>
    simp [evalRhs, evalArgs_agree (fun y hy => hag y (by simpa [rhsHas] using hy))]
  | call _ _ => rfl

private theorem evalArgs_replaceAt {ρ₁ ρ₂ : Env} {es : List Arg} {ws : List Val} {c : CtorInfo}
    {z : Nat} :
    ∀ {idx : Nat} {as : List Arg} {vs : List Val},
      evalArgs ρ₁ as = some vs →
      evalArgs ρ₁ es = some ws →
      as[idx]? = some (.var z) →
      ρ₁.get? z = some (.ctor c ws) →
      (∀ y, argsHas y (replaceAt idx es as) = true → ρ₁.get? y = ρ₂.get? y) →
      evalArgs ρ₂ (replaceAt idx es as) = some (replaceAt idx ws vs) ∧ vs[idx]? = some (.ctor c ws) := by
  intro idx as
  induction as generalizing idx with
  | nil => intro _ _ _ hidx _ _; simp at hidx
  | cons a rest ih =>
    intro vs hvs hes hidx hz hag
    simp only [evalArgs] at hvs
    cases ha : a.eval ρ₁ with
    | none => simp [ha] at hvs
    | some va =>
      cases hr : evalArgs ρ₁ rest with
      | none => simp [ha, hr] at hvs
      | some vrest =>
        simp only [ha, hr, Option.some.injEq] at hvs; subst hvs
        cases idx with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hidx; subst hidx
          simp only [Arg.eval, hz, Option.some.injEq] at ha; subst ha
          simp only [replaceAt] at hag ⊢
          have hes2 : evalArgs ρ₂ es = some ws := by
            rw [← evalArgs_agree (fun y hy => hag y (by rw [argsHas_append, hy]; rfl))]; exact hes
          have hrest2 : evalArgs ρ₂ rest = some vrest := by
            rw [← evalArgs_agree (fun y hy => hag y (by rw [argsHas_append, hy, Bool.or_true]))]; exact hr
          exact ⟨evalArgs_append hes2 hrest2, rfl⟩
        | succ idx' =>
          simp only [List.getElem?_cons_succ] at hidx
          simp only [replaceAt] at hag ⊢
          have ha2 : a.eval ρ₂ = some va := by
            cases a with
            | var y =>
              simp only [Arg.eval] at ha ⊢
              rw [← hag y (by simp [argsHas, argHas])]; exact ha
            | lit _ | erased => exact ha
          obtain ⟨hr2, hvi⟩ := ih hr hes hidx hz (fun y hy => hag y (by simp [argsHas, hy]))
          exact ⟨by simp [evalArgs, ha2, hr2], hvi⟩

/-- Join stack entry relation for `rewriteCalls`. -/
private def RWJEntryRel (specs : List Spec) (e₁ e₂ : JEntry) : Prop :=
  e₁.id = e₂.id ∧ e₁.charged = e₂.charged ∧ e₁.params = e₂.params ∧ e₁.isRec = e₂.isRec ∧
  ∃ known, KnownOk e₁.env known ∧
    e₂.body = rewriteCalls specs (killKnownAll e₁.params known) e₁.body ∧
    ∀ y, y ∉ e₁.params → freeInCode y e₂.body = true → e₁.env.get? y = e₂.env.get? y

private theorem lookupJ_rwJRel {specs : List Spec} :
    ∀ {j : JoinId} {J₁ J₂ : List JEntry} {e₁ : JEntry} {rest₁ : List JEntry},
      Forall2 (RWJEntryRel specs) J₁ J₂ →
      lookupJ j J₁ = some (e₁, rest₁) →
      ∃ e₂ rest₂, lookupJ j J₂ = some (e₂, rest₂) ∧
        RWJEntryRel specs e₁ e₂ ∧
        Forall2 (RWJEntryRel specs) rest₁ rest₂
  | _, _, _, _, _, .nil, h => by simp [lookupJ] at h
  | j, a₁ :: rest₁', a₂ :: rest₂', e₁, rest₁, .cons he hrest, h => by
    obtain ⟨hid, hch, hps, hrec, hex⟩ := he
    simp only [lookupJ] at h ⊢
    rw [← hid]
    by_cases hjeq : a₁.id = j
    · simp only [hjeq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨a₂, rest₂', ⟨rfl, rfl⟩, ⟨hid, hch, hps, hrec, hex⟩, hrest⟩
    · simp only [hjeq, ↓reduceIte] at h ⊢
      exact lookupJ_rwJRel hrest h

private theorem bindAll_agree_free {ρ₁ ρ₂ : Env} :
    ∀ (ps : List Nat) (vs : List Val) (y : Nat),
      ps.length = vs.length →
      (y ∉ ps → ρ₁.get? y = ρ₂.get? y) →
      (bindAll ρ₁ ps vs).get? y = (bindAll ρ₂ ps vs).get? y
  | [], [], _, _, h => h (by simp)
  | x :: ps, v :: vs, y, hlen, h => by
    apply bindAll_agree_free ps vs y (by simpa using hlen)
    intro hnot
    by_cases hyx : y = x
    · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
    · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
      exact h (fun hm => by rcases List.mem_cons.mp hm with rfl | h' <;> contradiction)
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h

private theorem evalArgs_length {ρ : Env} :
    ∀ {es : List Arg} {ws : List Val}, evalArgs ρ es = some ws → es.length = ws.length
  | [], _, h => by simp only [evalArgs, Option.some.injEq] at h; subst h; rfl
  | a :: es, _, h => by
    simp only [evalArgs] at h
    cases ha : a.eval ρ <;> simp [ha] at h
    case some v =>
      cases hr : evalArgs ρ es <;> simp [hr] at h
      case some vr => subst h; simp [evalArgs_length hr]

private theorem evalArgs_vars {ρ : Env} :
    ∀ {ps : List (Var × Rep)} {us : List Val},
      ps.length = us.length →
      (∀ (i : Nat) (v : Var) (r : Rep) (u : Val), ps[i]? = some (v, r) → us[i]? = some u → ρ.get? v = some u) →
      evalArgs ρ (ps.map fun (v, _) => Arg.var v) = some us
  | [], [], _, _ => rfl
  | (v, r) :: ps, u :: us, hlen, hget => by
    simp only [List.map_cons, evalArgs, Arg.eval, hget 0 v r u rfl rfl]
    rw [evalArgs_vars (by simpa using hlen) (fun i v' r' u' hi hu => hget (i + 1) v' r' u' hi hu)]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

private theorem makeWrapper_eval {Q : Program} {s : Spec} {fd : Fun} {p : Nat} {pRep : Rep}
    {c' : CtorInfo} {fs : List Val} {vs : List Val} {k : Nat}
    (hdist : allDistinct (fd.params.map (·.1)) = true)
    (hp : fd.params[s.idx]? = some (p, pRep))
    (hlen : vs.length = fd.params.length)
    (hvi : vs[s.idx]? = some (.ctor c' fs))
    (hck : c'.key = s.ctor.key) (hflen : s.ctor.arity ≤ fs.length) :
    eval Q k (bindAll .leaf (fd.params.map (·.1)) vs) [] (makeWrapper s fd).body =
      evalCall Q k s.worker (replaceAt s.idx (fs.take s.ctor.arity) vs) := by
  let base := freshBase fd
  have hpEq : ((fd.params[s.idx]?).map (·.1)).getD 0 = p := by simp [hp]
  have hpLt : p < base := freshBase_gt_param fd (List.mem_of_getElem? hp)
  have hpMap : (fd.params.map (·.1))[s.idx]? = some p := by simp [List.getElem?_map, hp]
  have hρp : (bindAll .leaf (fd.params.map (·.1)) vs).get? p = some (.ctor c' fs) :=
    bindAll_get?_distinct hdist (by simp [hlen]) hpMap hvi
  simp only [makeWrapper, hpEq]
  rw [← hck, mkProjChain_eval Q k p base c' fs hpLt 0 s.ctor.arity _ [] _ hρp (by omega)]
  rw [eval_tcall]
  let ρ0 := bindAll .leaf (fd.params.map (·.1)) vs
  let ρ1 := bindAll ρ0 ((List.range s.ctor.arity).map fun j => base + 0 + j)
      ((fs.drop 0).take s.ctor.arity)
  have htakeLen : (fs.take s.ctor.arity).length = s.ctor.arity := by
    rw [List.length_take, Nat.min_eq_left hflen]
  have hfields : evalArgs ρ1 (fieldArgs base s.ctor.arity) = some (fs.take s.ctor.arity) := by
    have go : ∀ off n, off + n ≤ s.ctor.arity →
        evalArgs ρ1 ((List.range n).map fun j => Arg.var (base + off + j)) =
        some ((fs.drop off).take n) := by
      intro off n
      induction n generalizing off with
      | zero => intro _; simp [evalArgs]
      | succ n ih =>
        intro hle
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [evalArgs, Arg.eval, Nat.add_zero]
        have hltFs : off < fs.length := Nat.lt_of_lt_of_le (by omega) hflen
        have hget : (fs.take s.ctor.arity)[off]? = some fs[off] := by
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hltFs]
        have hρ1 : ρ1.get? (base + off) = some fs[off] := by
          have := bindAll_range_get? base 0 ρ0 (fs.take s.ctor.arity) off fs[off] hget
          rw [htakeLen] at this
          simpa [ρ1] using this
        rw [hρ1]
        have hmap : ((List.range n).map ((fun j => Arg.var (base + off + j)) ∘ Nat.succ)) =
            (List.range n).map (fun j => Arg.var (base + (off + 1) + j)) := by
          apply List.map_congr_left
          intro j _
          dsimp only [Function.comp_apply]
          exact congrArg Arg.var (by rw [Nat.add_succ, ← Nat.succ_add, ← Nat.add_succ])
        rw [hmap, ih (off + 1) (by omega)]
        simp only [List.drop_eq_getElem_cons hltFs, List.take_succ_cons]
    simpa [fieldArgs] using go 0 s.ctor.arity (by omega)
  have hparamVal : ∀ (i : Nat) (v : Var) (r : Rep) (u : Val),
      fd.params[i]? = some (v, r) → vs[i]? = some u → ρ1.get? v = some u := by
    intro i v r u hpi hui
    have hvLt : v < base := freshBase_gt_param fd (List.mem_of_getElem? hpi)
    have hρ1v : ρ1.get? v = ρ0.get? v :=
      bindAll_preserve_neq (target := v) ((List.range s.ctor.arity).map fun j => base + 0 + j) _
        (fun q hq => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
          exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hvLt (by rw [Nat.add_zero]; exact Nat.le_add_right base j)))
    rw [hρ1v]
    exact bindAll_get?_distinct hdist (by simp [hlen]) (by simp [List.getElem?_map, hpi]) hui
  have hevalCall : evalArgs ρ1 (replaceAt s.idx (fieldArgs base s.ctor.arity)
      (fd.params.map fun (v, _) => Arg.var v)) = some (replaceAt s.idx (fs.take s.ctor.arity) vs) := by
    have hgo : ∀ (ps : List (Var × Rep)) (us : List Val),
        ps.length = us.length →
        (∀ (i : Nat) (v : Var) (r : Rep) (u : Val), ps[i]? = some (v, r) → us[i]? = some u → ρ1.get? v = some u) →
        ∀ (j : Nat),
          evalArgs ρ1 (replaceAt j (fieldArgs base s.ctor.arity) (ps.map fun (v, _) => Arg.var v)) =
          some (replaceAt j (fs.take s.ctor.arity) us) := by
      intro ps
      induction ps with
      | nil =>
        intro us hlu _ j
        cases us with
        | nil => simp [replaceAt, evalArgs]
        | cons _ _ => simp at hlu
      | cons pr ps' ihp =>
        intro us hlu hget j
        cases us with
        | nil => simp at hlu
        | cons u us' =>
          obtain ⟨v, r⟩ := pr
          cases j with
          | zero =>
            simp only [List.map_cons, replaceAt]
            have htail := evalArgs_vars (by simpa using hlu)
              (fun i v' r' u' hi hu => hget (i + 1) v' r' u' hi hu)
            exact evalArgs_append hfields htail
          | succ j' =>
            simp only [List.map_cons, replaceAt, evalArgs, Arg.eval]
            rw [hget 0 v r u rfl rfl]
            rw [ihp us' (by simpa using hlu) (fun i v0 r0 u0 hi hu => hget (i + 1) v0 r0 u0 hi hu) j']
    exact hgo fd.params vs hlen.symm hparamVal s.idx
  rw [hevalCall]; rfl


private theorem rewriteWrap_callSiteFwd {P : Program} {specs : List Spec}
    (hok : specsOk P specs = true) {k k' : Nat} (hk' : 2 * k ≤ k')
    (hCallFwd : ∀ k'' g vs, 2 * k ≤ k'' → evalCall (addWorkers P specs) k g vs ≠ .timeout →
      Result.Refines Eq (evalCall (addWorkers P specs) k g vs)
        (evalCall (wrapStrictProgram (rewriteProgram (addWorkers P specs) specs) specs) k'' g vs))
    {known : List (Nat × CtorInfo × List Arg)} {ρ₁ ρ₂ : Env}
    {g : FunId} {as : List Arg} {g' : FunId} {as' : List Arg}
    (hkn : KnownOk ρ₁ known)
    (htr : tryRewriteCall specs known g as = (g', as'))
    (hargsAg : ∀ y, argsHas y as' = true → ρ₁.get? y = ρ₂.get? y)
    (hntC : ((Result.ofOption (evalArgs ρ₁ as)).bind (evalCall (addWorkers P specs) k g)) ≠ .timeout) :
    Result.Refines Eq
      ((Result.ofOption (evalArgs ρ₁ as)).bind (evalCall (addWorkers P specs) k g))
      ((Result.ofOption (evalArgs ρ₂ as')).bind
        (evalCall (wrapStrictProgram (rewriteProgram (addWorkers P specs) specs) specs) k' g')) := by
  let Q₁ := addWorkers P specs
  unfold tryRewriteCall at htr
  cases hfs : findSpec specs g with
  | none =>
    rw [hfs] at htr; cases htr
    rw [evalArgs_agree hargsAg] at hntC ⊢
    cases hvs : evalArgs ρ₂ as with
    | none => exact .stuck
    | some vs =>
      simp only [hvs, Result.ofOption, Result.bind_ok] at hntC ⊢
      exact hCallFwd k' g vs hk' hntC
  | some s =>
    rw [hfs] at htr; dsimp only at htr
    obtain ⟨hsMem, hsOrig⟩ := findSpec_mem hfs
    cases hidx : as[s.idx]? with
    | none =>
      rw [hidx] at htr; cases htr
      rw [evalArgs_agree hargsAg] at hntC ⊢
      cases hvs : evalArgs ρ₂ as with
      | none => exact .stuck
      | some vs =>
        simp only [hvs, Result.ofOption, Result.bind_ok] at hntC ⊢
        exact hCallFwd k' g vs hk' hntC
    | some arg =>
      rw [hidx] at htr
      cases arg with
      | lit _ | erased =>
        cases htr; rw [evalArgs_agree hargsAg] at hntC ⊢
        cases hvs : evalArgs ρ₂ as with
        | none => exact .stuck
        | some vs =>
          simp only [hvs, Result.ofOption, Result.bind_ok] at hntC ⊢
          exact hCallFwd k' g vs hk' hntC
      | var z =>
        dsimp only at htr
        cases hlu : lookupKnown z known with
        | none =>
          rw [hlu] at htr; cases htr
          rw [evalArgs_agree hargsAg] at hntC ⊢
          cases hvs : evalArgs ρ₂ as with
          | none => exact .stuck
          | some vs =>
            simp only [hvs, Result.ofOption, Result.bind_ok] at hntC ⊢
            exact hCallFwd k' g vs hk' hntC
        | some pair =>
          obtain ⟨c', es⟩ := pair
          rw [hlu] at htr; dsimp only at htr
          by_cases hmatch : (c'.key == s.ctor.key && es.length == s.ctor.arity) = true
          · simp only [hmatch, ↓reduceIte, Prod.mk.injEq] at htr
            obtain ⟨rfl, rfl⟩ := htr
            simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
            obtain ⟨hckEq, hesLen⟩ := hmatch
            obtain ⟨ws, hes, _, hz⟩ := hkn z c' es (lookupKnown_mem hlu)
            cases hvs1 : evalArgs ρ₁ as with
            | none => exact .stuck
            | some vs =>
              have ⟨hvs2, hvi⟩ := evalArgs_replaceAt hvs1 hes hidx hz hargsAg
              rw [hvs2]
              simp only [hvs1, Result.ofOption, Result.bind_ok] at hntC ⊢
              rw [← hsOrig] at hntC ⊢
              have hlenEq : ws.length = s.ctor.arity := by
                have := evalArgs_length hes; omega
              have hstep1 := addWorkers_worker_refines hok k s hsMem vs c' ws hvi hckEq (by omega)
              have htake : ws.take s.ctor.arity = ws := List.take_of_length_le (by omega)
              rw [htake] at hstep1
              cases hst1 : evalCall Q₁ k s.orig vs with
              | stuck => exact .stuck
              | timeout => exact absurd hst1 hntC
              | ok _ | trap | resource _ =>
                rw [hst1] at hstep1
                have hntW' : evalCall Q₁ k s.worker (replaceAt s.idx ws vs) ≠ .timeout := by
                  intro ht; rw [ht] at hstep1; cases hstep1
                exact refines_eq_trans hstep1 (hCallFwd k' s.worker (replaceAt s.idx ws vs) hk' hntW')
          · simp only [hmatch, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at htr
            obtain ⟨rfl, rfl⟩ := htr
            rw [evalArgs_agree hargsAg] at hntC ⊢
            cases hvs : evalArgs ρ₂ as with
            | none => exact .stuck
            | some vs =>
              simp only [hvs, Result.ofOption, Result.bind_ok] at hntC ⊢
              exact hCallFwd k' g vs hk' hntC

private theorem rewriteWrap_callSiteTmo {P : Program} {specs : List Spec}
    (hok : specsOk P specs = true) {k : Nat}
    (hCallFwd : ∀ k'' g vs, 2 * k ≤ k'' → evalCall (addWorkers P specs) k g vs ≠ .timeout →
      Result.Refines Eq (evalCall (addWorkers P specs) k g vs)
        (evalCall (wrapStrictProgram (rewriteProgram (addWorkers P specs) specs) specs) k'' g vs))
    (hCallTmo : ∀ g vs, evalCall (addWorkers P specs) k g vs = .timeout →
      evalCall (wrapStrictProgram (rewriteProgram (addWorkers P specs) specs) specs) k g vs = .timeout ∨
        ∃ e, evalCall (wrapStrictProgram (rewriteProgram (addWorkers P specs) specs) specs) k g vs = .resource e)
    {known : List (Nat × CtorInfo × List Arg)} {ρ₁ ρ₂ : Env}
    {g : FunId} {as : List Arg} {g' : FunId} {as' : List Arg}
    (hkn : KnownOk ρ₁ known)
    (htr : tryRewriteCall specs known g as = (g', as'))
    (hargsAg : ∀ y, argsHas y as' = true → ρ₁.get? y = ρ₂.get? y)
    (htC : ((Result.ofOption (evalArgs ρ₁ as)).bind (evalCall (addWorkers P specs) k g)) = .timeout) :
    ((Result.ofOption (evalArgs ρ₂ as')).bind
      (evalCall (wrapStrictProgram (rewriteProgram (addWorkers P specs) specs) specs) k g')) = .timeout ∨
      ∃ e, ((Result.ofOption (evalArgs ρ₂ as')).bind
        (evalCall (wrapStrictProgram (rewriteProgram (addWorkers P specs) specs) specs) k g')) = .resource e := by
  let Q₁ := addWorkers P specs
  let Q₃ := wrapStrictProgram (rewriteProgram Q₁ specs) specs
  have hTmoTransfer : ∀ {f : FunId} {vs : List Val},
      Result.Refines Eq .timeout (evalCall Q₁ k f vs) →
      evalCall Q₃ k f vs = .timeout ∨ ∃ e, evalCall Q₃ k f vs = .resource e := by
    intro f vs href
    cases hw : evalCall Q₁ k f vs with
    | timeout => exact hCallTmo f vs hw
    | ok _ | trap | stuck => rw [hw] at href; cases href
    | resource e =>
      by_cases ht3 : evalCall Q₃ k f vs = .timeout
      · exact .inl ht3
      · have hmono3 : evalCall Q₃ (2 * k) f vs = evalCall Q₃ k f vs :=
          Fir.evalCall_mono Q₃ f vs (by omega) ht3
        have href3 := hCallFwd (2 * k) f vs (Nat.le_refl _) (by rw [hw]; intro h; cases h)
        rw [hw, hmono3] at href3
        cases hq3 : evalCall Q₃ k f vs with
        | resource e' => exact .inr ⟨e', rfl⟩
        | ok _ | timeout | trap | stuck => rw [hq3] at href3; cases href3
  unfold tryRewriteCall at htr
  cases hfs : findSpec specs g with
  | none =>
    rw [hfs] at htr; cases htr
    rw [evalArgs_agree hargsAg] at htC
    cases hvs : evalArgs ρ₂ as with
    | none => rw [hvs] at htC; cases htC
    | some vs =>
      simp only [hvs, Result.ofOption, Result.bind_ok] at htC ⊢
      exact hCallTmo g vs htC
  | some s =>
    rw [hfs] at htr; dsimp only at htr
    obtain ⟨hsMem, hsOrig⟩ := findSpec_mem hfs
    cases hidx : as[s.idx]? with
    | none =>
      rw [hidx] at htr; cases htr
      rw [evalArgs_agree hargsAg] at htC
      cases hvs : evalArgs ρ₂ as with
      | none => rw [hvs] at htC; cases htC
      | some vs => simp only [hvs, Result.ofOption, Result.bind_ok] at htC ⊢; exact hCallTmo g vs htC
    | some arg =>
      rw [hidx] at htr
      cases arg with
      | lit _ | erased =>
        cases htr; rw [evalArgs_agree hargsAg] at htC
        cases hvs : evalArgs ρ₂ as with
        | none => rw [hvs] at htC; cases htC
        | some vs => simp only [hvs, Result.ofOption, Result.bind_ok] at htC ⊢; exact hCallTmo g vs htC
      | var z =>
        dsimp only at htr
        cases hlu : lookupKnown z known with
        | none =>
          rw [hlu] at htr; cases htr
          rw [evalArgs_agree hargsAg] at htC
          cases hvs : evalArgs ρ₂ as with
          | none => rw [hvs] at htC; cases htC
          | some vs => simp only [hvs, Result.ofOption, Result.bind_ok] at htC ⊢; exact hCallTmo g vs htC
        | some pair =>
          obtain ⟨c', es⟩ := pair
          rw [hlu] at htr; dsimp only at htr
          by_cases hmatch : (c'.key == s.ctor.key && es.length == s.ctor.arity) = true
          · simp only [hmatch, ↓reduceIte, Prod.mk.injEq] at htr
            obtain ⟨rfl, rfl⟩ := htr
            simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
            obtain ⟨hckEq, hesLen⟩ := hmatch
            obtain ⟨ws, hes, _, hz⟩ := hkn z c' es (lookupKnown_mem hlu)
            cases hvs1 : evalArgs ρ₁ as with
            | none => rw [hvs1] at htC; cases htC
            | some vs =>
              have ⟨hvs2, hvi⟩ := evalArgs_replaceAt hvs1 hes hidx hz hargsAg
              rw [hvs2]
              simp only [hvs1, Result.ofOption, Result.bind_ok] at htC ⊢
              rw [← hsOrig] at htC
              have hlenEq : ws.length = s.ctor.arity := by
                have := evalArgs_length hes; omega
              have hstep1 := addWorkers_worker_refines hok k s hsMem vs c' ws hvi hckEq (by omega)
              have htake : ws.take s.ctor.arity = ws := List.take_of_length_le (by omega)
              rw [htake, htC] at hstep1
              exact hTmoTransfer hstep1
          · simp only [hmatch, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at htr
            obtain ⟨rfl, rfl⟩ := htr
            rw [evalArgs_agree hargsAg] at htC
            cases hvs : evalArgs ρ₂ as with
            | none => rw [hvs] at htC; cases htC
            | some vs => simp only [hvs, Result.ofOption, Result.bind_ok] at htC ⊢; exact hCallTmo g vs htC

private theorem rewriteWrap_codeFwd {P : Program} {specs : List Spec}
    (hok : specsOk P specs = true) {k : Nat}
    (hCallFwd : ∀ k'' g vs, 2 * k ≤ k'' → evalCall (addWorkers P specs) k g vs ≠ .timeout →
      Result.Refines Eq (evalCall (addWorkers P specs) k g vs)
        (evalCall (wrapStrictProgram (rewriteProgram (addWorkers P specs) specs) specs) k'' g vs))
    (hCodePrev : ∀ j < k, ∀ m k' known ρ₁ ρ₂ J₁ J₂ c,
      c.size + jweight J₁ ≤ m → 2 * j ≤ k' →
      KnownOk ρ₁ known →
      (∀ y, freeInCode y (rewriteCalls specs known c) = true → ρ₁.get? y = ρ₂.get? y) →
      Forall2 (RWJEntryRel specs) J₁ J₂ →
      eval (addWorkers P specs) j ρ₁ J₁ c ≠ .timeout →
      Result.Refines Eq (eval (addWorkers P specs) j ρ₁ J₁ c)
        (eval (wrapStrictProgram (rewriteProgram (addWorkers P specs) specs) specs) k' ρ₂ J₂
          (rewriteCalls specs known c))) :
    ∀ m k' known ρ₁ ρ₂ J₁ J₂ c,
      c.size + jweight J₁ ≤ m → 2 * k ≤ k' →
      KnownOk ρ₁ known →
      (∀ y, freeInCode y (rewriteCalls specs known c) = true → ρ₁.get? y = ρ₂.get? y) →
      Forall2 (RWJEntryRel specs) J₁ J₂ →
      eval (addWorkers P specs) k ρ₁ J₁ c ≠ .timeout →
      Result.Refines Eq (eval (addWorkers P specs) k ρ₁ J₁ c)
        (eval (wrapStrictProgram (rewriteProgram (addWorkers P specs) specs) specs) k' ρ₂ J₂
          (rewriteCalls specs known c)) := by
  let Q₁ := addWorkers P specs
  let Q₃ := wrapStrictProgram (rewriteProgram Q₁ specs) specs
  have hmetaK : (wrapStrictProgram (rewriteProgram (addWorkers P specs) specs) specs).known =
      (addWorkers P specs).known := rfl
  have hRhsEq : ∀ ρ r, evalRhs Q₃ ρ r = evalRhs Q₁ ρ r :=
    fun ρ r => evalRhs_same_meta rfl rfl ρ r
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro k' known ρ₁ ρ₂ J₁ J₂ c hm hk' hkn hag hJ hnt
    cases c with
    | trap => simp [rewriteCalls, eval_trap]; exact .trap
    | ret a =>
      simp only [rewriteCalls, eval_ret] at hag ⊢
      have ha : a.eval ρ₁ = a.eval ρ₂ := by
        cases a with
        | var y => exact hag y (by simp [freeInCode, argHas])
        | lit _ | erased => rfl
      rw [ha]; exact Result.Refines.refl (fun _ => rfl)
    | tcall g as =>
      simp only [rewriteCalls] at hag ⊢
      generalize htr : tryRewriteCall specs known g as = p at hag ⊢
      obtain ⟨g', as'⟩ := p
      rw [eval_tcall] at hnt; rw [eval_tcall, eval_tcall]
      exact rewriteWrap_callSiteFwd hok hk' hCallFwd hkn htr
        (fun y hy => hag y (by simpa [freeInCode] using hy)) hnt
    | jmp j as =>
      simp only [rewriteCalls] at hag ⊢
      rw [eval_jmp] at hnt; rw [eval_jmp, eval_jmp]
      cases hlu : lookupJ j J₁ with
      | none => exact .stuck
      | some pair₁ =>
        obtain ⟨e₁, rest₁⟩ := pair₁
        obtain ⟨e₂, rest₂, hlu₂, heRel, hrestRel⟩ := lookupJ_rwJRel hJ hlu
        rw [hlu₂]
        simp only [hlu, Result.ofOption, Result.bind_ok] at hnt ⊢
        rw [evalArgs_agree (fun y hy => hag y (by simpa [freeInCode] using hy))] at hnt ⊢
        cases hvs : evalArgs ρ₂ as with
        | none => exact .stuck
        | some vs =>
          simp only [hvs, Result.bind_ok, jumpTo] at hnt ⊢
          obtain ⟨hid, hch, hps, hrec, knE, hknE, hbodyE, hagE⟩ := heRel
          rw [← hps, ← hch]
          by_cases hlen : vs.length = e₁.params.length
          · simp only [hlen, ↓reduceIte] at hnt ⊢
            have hkn' := knownOk_bindAll e₁.params vs knE hknE hlen.symm
            have hag' : ∀ y, freeInCode y e₂.body = true →
                (bindAll e₁.env e₁.params vs).get? y = (bindAll e₂.env e₁.params vs).get? y :=
              fun y hy => bindAll_agree_free e₁.params vs y hlen.symm (fun hnp => hagE y hnp hy)
            have hJ' : Forall2 (RWJEntryRel specs) (e₁.after rest₁) (e₂.after rest₂) := by
              unfold JEntry.after; rw [← hrec]
              cases e₁.isRec with
              | false => exact hrestRel
              | true => exact .cons ⟨hid, rfl, hps, rfl, knE, hknE, hbodyE, hagE⟩ hrestRel
            rw [hbodyE] at hag' ⊢
            cases hch1 : e₁.charged with
            | true =>
              simp only [hch1, ↓reduceIte] at hnt
              cases k with
              | zero => exact absurd rfl hnt
              | succ k₀ =>
                obtain ⟨k₀', rfl⟩ : ∃ k₀', k' = k₀' + 1 := ⟨k' - 1, by omega⟩
                simp only [later] at hnt ⊢
                exact hCodePrev k₀ (Nat.lt_succ_self k₀) (e₁.body.size + jweight (e₁.after rest₁)) k₀'
                  _ _ _ _ _ e₁.body (Nat.le_refl _) (by omega) hkn' hag' hJ' hnt
            | false =>
              simp only [hch1, Bool.false_eq_true, ↓reduceIte] at hnt
              have hlt : e₁.body.size + jweight (e₁.after rest₁) < m := by
                have hw := lookupJ_weight j hlu
                have hafter := JEntry.jweight_after e₁ rest₁
                simp only [Code.size] at hm
                simp only [JEntry.weight, hch1, Bool.false_eq_true, ↓reduceIte] at hw
                omega
              exact ih _ hlt k' _ _ _ _ _ _ (Nat.le_refl _) hk' hkn' hag' hJ' hnt
          · simp only [hlen, ↓reduceIte]; exact .stuck
    | jp j ps isRec b body =>
      simp only [rewriteCalls] at hag ⊢
      rw [eval_jp] at hnt; rw [eval_jp, eval_jp]
      have hagB : ∀ y, y ∉ ps → freeInCode y (rewriteCalls specs (killKnownAll ps known) b) = true →
          ρ₁.get? y = ρ₂.get? y := by
        intro y hnp hy
        apply hag y
        simp only [freeInCode, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
        left
        have hnotc : ps.contains y = false := by
          cases hc : ps.contains y with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp hc) hnp
        exact ⟨hnotc, hy⟩
      have hagK : ∀ y, freeInCode y (rewriteCalls specs known body) = true → ρ₁.get? y = ρ₂.get? y :=
        fun y hy => hag y (by simp [freeInCode, hy])
      have hJ' : Forall2 (RWJEntryRel specs)
          ({ id := j, charged := false, env := ρ₁, params := ps, body := b, isRec } :: J₁)
          ({ id := j, charged := false, env := ρ₂, params := ps,
             body := rewriteCalls specs (killKnownAll ps known) b, isRec } :: J₂) :=
        .cons ⟨rfl, rfl, rfl, rfl, known, hkn, rfl, hagB⟩ hJ
      have hlt : body.size + jweight ({ id := j, charged := false, env := ρ₁, params := ps, body := b, isRec } :: J₁) < m := by
        simp only [Code.size] at hm
        simp only [jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega
      exact ih _ hlt k' known ρ₁ ρ₂ _ _ body (Nat.le_refl _) hk' hkn hagK hJ' hnt
    | case x alts d =>
      simp only [rewriteCalls] at hag ⊢
      rw [eval_case] at hnt; rw [eval_case, eval_case]
      have hxEq : ρ₁.get? x = ρ₂.get? x := hag x (by simp [freeInCode])
      rw [← hxEq]
      cases hx1 : ρ₁.get? x with
      | none => exact .stuck
      | some vx =>
        rw [hx1] at hnt
        simp only [Result.ofOption, Result.bind_ok, hmetaK] at hnt ⊢
        cases hac : vx.asCtor (addWorkers P specs).known with
        | none => exact .stuck
        | some pair =>
          obtain ⟨key, _⟩ := pair
          simp only [hac] at hnt ⊢
          have hwalk : ∀ (as' : List Alt),
              (∀ y, freeInAlts y (rewriteCallsAlts specs known as') = true → ρ₁.get? y = ρ₂.get? y) →
              (∀ y, freeInOpt y (rewriteCallsOpt specs known d) = true → ρ₁.get? y = ρ₂.get? y) →
              Code.altsSize as' + Code.optSize d + 2 + jweight J₁ ≤ m →
              evalAlts Q₁ k ρ₁ J₁ key as' d ≠ .timeout →
              Result.Refines Eq (evalAlts Q₁ k ρ₁ J₁ key as' d)
                (evalAlts Q₃ k' ρ₂ J₂ key (rewriteCallsAlts specs known as') (rewriteCallsOpt specs known d)) := by
            intro as'
            induction as' with
            | nil =>
              intro _ hagD hsz hntA
              simp only [rewriteCallsAlts]
              rw [evalAlts_nil] at hntA; rw [evalAlts_nil, evalAlts_nil]
              cases d with
              | none => exact .stuck
              | some dc =>
                simp only [rewriteCallsOpt] at hagD ⊢
                have hlt : dc.size + jweight J₁ < m := by
                  simp only [Code.altsSize, Code.optSize] at hsz; omega
                exact ih _ hlt k' known ρ₁ ρ₂ J₁ J₂ dc (Nat.le_refl _) hk' hkn
                  (fun y hy => hagD y (by simpa [freeInOpt] using hy)) hJ hntA
            | cons a rest ihA =>
              intro hagA hagD hsz hntA
              obtain ⟨akey, abody⟩ := a
              simp only [rewriteCallsAlts] at hagA ⊢
              rw [evalAlts_cons] at hntA; rw [evalAlts_cons, evalAlts_cons]
              by_cases hkeq : akey = key
              · simp only [hkeq, ↓reduceIte] at hntA ⊢
                have hlt : abody.size + jweight J₁ < m := by
                  simp only [Code.altsSize] at hsz; omega
                exact ih _ hlt k' known ρ₁ ρ₂ J₁ J₂ abody (Nat.le_refl _) hk' hkn
                  (fun y hy => hagA y (by simp [freeInAlts, hy])) hJ hntA
              · simp only [hkeq, ↓reduceIte] at hntA ⊢
                exact ihA (fun y hy => hagA y (by simp [freeInAlts, hy])) hagD
                  (by simp only [Code.altsSize] at hsz ⊢; omega) hntA
          exact hwalk alts (fun y hy => hag y (by simp [freeInCode, hy]))
            (fun y hy => hag y (by simp [freeInCode, hy])) (by simpa only [Code.size] using hm) hnt
    | bind x rhs body =>
      have hlt : body.size + jweight J₁ < m := by simp only [Code.size] at hm; omega
      cases rhs with
      | ctor ci es =>
        simp only [rewriteCalls] at hag ⊢
        let known' := killKnown x known
        let known'' := if es.length == ci.arity && !argsHas x es then (x, ci, es) :: known' else known'
        let k'c := rewriteCalls specs known'' body
        change ∀ y, freeInCode y (if es.length == ci.arity && !freeInCode x k'c then k'c else .bind x (.ctor ci es) k'c) = true → _ at hag
        change Result.Refines Eq _ (eval Q₃ k' ρ₂ J₂ (if es.length == ci.arity && !freeInCode x k'c then k'c else .bind x (.ctor ci es) k'c))
        rw [eval_bind_ctor] at hnt ⊢
        cases hes1 : evalArgs ρ₁ es with
        | none => simp [evalRhs, hes1]; exact .stuck
        | some ws =>
          by_cases hlen : ws.length = ci.arity
          · have hr1 : evalRhs Q₁ ρ₁ (.ctor ci es) = .ok (.ctor ci ws) := by
              simp [evalRhs, hes1, hlen]
            rw [hr1, Result.bind_ok] at hnt ⊢
            have hkn'' : KnownOk (ρ₁.insert x (.ctor ci ws)) known'' := by
              dsimp only [known'']
              split
              · rename_i hcond
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
                intro z cz esz hmem
                rcases List.mem_cons.mp hmem with heq | hrest
                · cases heq
                  exact ⟨ws, by rw [evalArgs_insert_not_has hcond.2]; exact hes1, hlen, nm_get?_insert_self ..⟩
                · exact knownOk_kill hkn x (.ctor ci ws) z cz esz hrest
              · exact knownOk_kill hkn x (.ctor ci ws)
            by_cases hdrop : (es.length == ci.arity && !freeInCode x k'c) = true
            · simp only [hdrop, ↓reduceIte] at hag ⊢
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hdrop
              have hagK : ∀ y, freeInCode y k'c = true → (ρ₁.insert x (.ctor ci ws)).get? y = ρ₂.get? y := by
                intro y hy
                have hyx : y ≠ x := fun heq => by subst heq; rw [hdrop.2] at hy; cases hy
                rw [nm_get?_insert_ne hyx]; exact hag y hy
              exact ih _ hlt k' known'' (ρ₁.insert x (.ctor ci ws)) ρ₂ J₁ J₂ body
                (Nat.le_refl _) hk' hkn'' hagK hJ hnt
            · simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at hag ⊢
              rw [eval_bind_ctor]
              have hes2 : evalArgs ρ₂ es = some ws := by
                rw [← evalArgs_agree (fun y hy => hag y (by simp [freeInCode, rhsHas, hy]))]; exact hes1
              have hr2 : evalRhs Q₃ ρ₂ (.ctor ci es) = .ok (.ctor ci ws) := by
                simp [evalRhs, hes2, hlen]
              rw [hr2, Result.bind_ok]
              have hagK : ∀ y, freeInCode y k'c = true →
                  (ρ₁.insert x (.ctor ci ws)).get? y = (ρ₂.insert x (.ctor ci ws)).get? y := by
                intro y hy
                by_cases hyx : y = x
                · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
                · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
                  exact hag y (by simp [freeInCode, hy, bne_iff_ne.mpr (Ne.symm hyx)])
              exact ih _ hlt k' known'' (ρ₁.insert x (.ctor ci ws)) (ρ₂.insert x (.ctor ci ws)) J₁ J₂ body
                (Nat.le_refl _) hk' hkn'' hagK hJ hnt
          · simp [evalRhs, hes1, hlen]; exact .stuck
      | call g as =>
        simp only [rewriteCalls] at hag ⊢
        generalize htr : tryRewriteCall specs known g as = p at hag ⊢
        obtain ⟨g', as'⟩ := p
        rw [eval_bindCall] at hnt; rw [eval_bindCall, eval_bindCall]
        rw [← result_bind_assoc] at hnt
        rw [← result_bind_assoc, ← result_bind_assoc]
        have hntCall : ((Result.ofOption (evalArgs ρ₁ as)).bind (evalCall Q₁ k g)) ≠ .timeout := by
          intro ht; rw [ht] at hnt; exact hnt rfl
        have hcallRef := rewriteWrap_callSiteFwd hok hk' hCallFwd hkn htr
          (fun y hy => hag y (by simp [freeInCode, rhsHas, hy])) hntCall
        apply refines_bind hcallRef
        intro v hv1 _
        rw [hv1, Result.bind_ok] at hnt
        have hagK : ∀ y, freeInCode y (rewriteCalls specs (killKnown x known) body) = true →
            (ρ₁.insert x v).get? y = (ρ₂.insert x v).get? y := by
          intro y hy
          by_cases hyx : y = x
          · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
          · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
            exact hag y (by simp [freeInCode, hy, bne_iff_ne.mpr (Ne.symm hyx)])
        exact ih _ hlt k' (killKnown x known) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ body
          (Nat.le_refl _) hk' (knownOk_kill hkn x v) hagK hJ hnt
      | arg a =>
        simp only [rewriteCalls] at hag ⊢
        rw [eval_bind_arg] at hnt; rw [eval_bind_arg, eval_bind_arg]
        rw [hRhsEq, ← evalRhs_agree (fun y hy => hag y (by simp [freeInCode, hy]))]
        cases hr : evalRhs Q₁ ρ₁ (.arg a) with
        | ok v =>
          rw [hr, Result.bind_ok] at hnt
          have hagK : ∀ y, freeInCode y (rewriteCalls specs (killKnown x known) body) = true →
              (ρ₁.insert x v).get? y = (ρ₂.insert x v).get? y := by
            intro y hy
            by_cases hyx : y = x
            · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
            · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
              exact hag y (by simp [freeInCode, hy, bne_iff_ne.mpr (Ne.symm hyx)])
          exact ih _ hlt k' (killKnown x known) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ body
            (Nat.le_refl _) hk' (knownOk_kill hkn x v) hagK hJ hnt
        | timeout => exact .timeout
        | trap => exact .trap
        | stuck => exact .stuck
        | resource e => exact .resource e
      | proj y ck i =>
        simp only [rewriteCalls] at hag ⊢
        rw [eval_bind_proj] at hnt; rw [eval_bind_proj, eval_bind_proj]
        rw [hRhsEq, ← evalRhs_agree (fun w hw => hag w (by simp [freeInCode, hw]))]
        cases hr : evalRhs Q₁ ρ₁ (.proj y ck i) with
        | ok v =>
          rw [hr, Result.bind_ok] at hnt
          have hagK : ∀ w, freeInCode w (rewriteCalls specs (killKnown x known) body) = true →
              (ρ₁.insert x v).get? w = (ρ₂.insert x v).get? w := by
            intro w hw
            by_cases hwx : w = x
            · subst hwx; rw [nm_get?_insert_self, nm_get?_insert_self]
            · rw [nm_get?_insert_ne hwx, nm_get?_insert_ne hwx]
              exact hag w (by simp [freeInCode, hw, bne_iff_ne.mpr (Ne.symm hwx)])
          exact ih _ hlt k' (killKnown x known) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ body
            (Nat.le_refl _) hk' (knownOk_kill hkn x v) hagK hJ hnt
        | timeout => exact .timeout
        | trap => exact .trap
        | stuck => exact .stuck
        | resource e => exact .resource e
      | prim op as =>
        simp only [rewriteCalls] at hag ⊢
        rw [eval_bind_prim] at hnt; rw [eval_bind_prim, eval_bind_prim]
        rw [hRhsEq, ← evalRhs_agree (fun y hy => hag y (by simp [freeInCode, hy]))]
        cases hr : evalRhs Q₁ ρ₁ (.prim op as) with
        | ok v =>
          rw [hr, Result.bind_ok] at hnt
          have hagK : ∀ y, freeInCode y (rewriteCalls specs (killKnown x known) body) = true →
              (ρ₁.insert x v).get? y = (ρ₂.insert x v).get? y := by
            intro y hy
            by_cases hyx : y = x
            · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
            · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
              exact hag y (by simp [freeInCode, hy, bne_iff_ne.mpr (Ne.symm hyx)])
          exact ih _ hlt k' (killKnown x known) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ body
            (Nat.le_refl _) hk' (knownOk_kill hkn x v) hagK hJ hnt
        | timeout => exact .timeout
        | trap => exact .trap
        | stuck => exact .stuck
        | resource e => exact .resource e

private theorem rewriteWrap_codeTmo {P : Program} {specs : List Spec}
    (hok : specsOk P specs = true) {k : Nat}
    (hCallFwd : ∀ k'' g vs, 2 * k ≤ k'' → evalCall (addWorkers P specs) k g vs ≠ .timeout →
      Result.Refines Eq (evalCall (addWorkers P specs) k g vs)
        (evalCall (wrapStrictProgram (rewriteProgram (addWorkers P specs) specs) specs) k'' g vs))
    (hCallTmo : ∀ g vs, evalCall (addWorkers P specs) k g vs = .timeout →
      evalCall (wrapStrictProgram (rewriteProgram (addWorkers P specs) specs) specs) k g vs = .timeout ∨
        ∃ e, evalCall (wrapStrictProgram (rewriteProgram (addWorkers P specs) specs) specs) k g vs = .resource e)
    (hCodeTmoPrev : ∀ j < k, ∀ m known ρ₁ ρ₂ J₁ J₂ c,
      c.size + jweight J₁ ≤ m →
      KnownOk ρ₁ known →
      (∀ y, freeInCode y (rewriteCalls specs known c) = true → ρ₁.get? y = ρ₂.get? y) →
      Forall2 (RWJEntryRel specs) J₁ J₂ →
      eval (addWorkers P specs) j ρ₁ J₁ c = .timeout →
      eval (wrapStrictProgram (rewriteProgram (addWorkers P specs) specs) specs) j ρ₂ J₂
        (rewriteCalls specs known c) = .timeout ∨
        ∃ e, eval (wrapStrictProgram (rewriteProgram (addWorkers P specs) specs) specs) j ρ₂ J₂
          (rewriteCalls specs known c) = .resource e) :
    ∀ m known ρ₁ ρ₂ J₁ J₂ c,
      c.size + jweight J₁ ≤ m →
      KnownOk ρ₁ known →
      (∀ y, freeInCode y (rewriteCalls specs known c) = true → ρ₁.get? y = ρ₂.get? y) →
      Forall2 (RWJEntryRel specs) J₁ J₂ →
      eval (addWorkers P specs) k ρ₁ J₁ c = .timeout →
      eval (wrapStrictProgram (rewriteProgram (addWorkers P specs) specs) specs) k ρ₂ J₂
        (rewriteCalls specs known c) = .timeout ∨
        ∃ e, eval (wrapStrictProgram (rewriteProgram (addWorkers P specs) specs) specs) k ρ₂ J₂
          (rewriteCalls specs known c) = .resource e := by
  let Q₁ := addWorkers P specs
  let Q₃ := wrapStrictProgram (rewriteProgram Q₁ specs) specs
  have hmetaK : (wrapStrictProgram (rewriteProgram (addWorkers P specs) specs) specs).known =
      (addWorkers P specs).known := rfl
  have hRhsEq : ∀ ρ r, evalRhs Q₃ ρ r = evalRhs Q₁ ρ r :=
    fun ρ r => evalRhs_same_meta rfl rfl ρ r
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro known ρ₁ ρ₂ J₁ J₂ c hm hkn hag hJ ht
    cases c with
    | trap => rw [eval_trap] at ht; cases ht
    | ret a =>
      rw [eval_ret] at ht
      cases h : a.eval ρ₁ <;> rw [h] at ht <;> cases ht
    | tcall g as =>
      simp only [rewriteCalls] at hag ⊢
      generalize htr : tryRewriteCall specs known g as = p at hag ⊢
      obtain ⟨g', as'⟩ := p
      rw [eval_tcall] at ht; rw [eval_tcall]
      exact rewriteWrap_callSiteTmo hok hCallFwd hCallTmo hkn htr
        (fun y hy => hag y (by simpa [freeInCode] using hy)) ht
    | jmp j as =>
      simp only [rewriteCalls] at hag ⊢
      rw [eval_jmp] at ht; rw [eval_jmp]
      cases hlu : lookupJ j J₁ with
      | none => rw [hlu] at ht; cases ht
      | some pair₁ =>
        obtain ⟨e₁, rest₁⟩ := pair₁
        obtain ⟨e₂, rest₂, hlu₂, heRel, hrestRel⟩ := lookupJ_rwJRel hJ hlu
        rw [hlu₂]
        simp only [hlu, Result.ofOption, Result.bind_ok] at ht ⊢
        rw [evalArgs_agree (fun y hy => hag y (by simpa [freeInCode] using hy))] at ht
        cases hvs : evalArgs ρ₂ as with
        | none => rw [hvs] at ht; cases ht
        | some vs =>
          simp only [hvs, Result.bind_ok, jumpTo] at ht ⊢
          obtain ⟨hid, hch, hps, hrec, knE, hknE, hbodyE, hagE⟩ := heRel
          rw [← hps, ← hch]
          by_cases hlen : vs.length = e₁.params.length
          · simp only [hlen, ↓reduceIte] at ht ⊢
            have hkn' := knownOk_bindAll e₁.params vs knE hknE hlen.symm
            have hag' : ∀ y, freeInCode y e₂.body = true →
                (bindAll e₁.env e₁.params vs).get? y = (bindAll e₂.env e₁.params vs).get? y :=
              fun y hy => bindAll_agree_free e₁.params vs y hlen.symm (fun hnp => hagE y hnp hy)
            have hJ' : Forall2 (RWJEntryRel specs) (e₁.after rest₁) (e₂.after rest₂) := by
              unfold JEntry.after; rw [← hrec]
              cases e₁.isRec with
              | false => exact hrestRel
              | true => exact .cons ⟨hid, rfl, hps, rfl, knE, hknE, hbodyE, hagE⟩ hrestRel
            rw [hbodyE] at hag' ⊢
            cases hch1 : e₁.charged with
            | true =>
              simp only [hch1, ↓reduceIte] at ht
              cases k with
              | zero => exact .inl rfl
              | succ k₀ =>
                simp only [later] at ht ⊢
                exact hCodeTmoPrev k₀ (Nat.lt_succ_self k₀) (e₁.body.size + jweight (e₁.after rest₁))
                  _ _ _ _ _ e₁.body (Nat.le_refl _) hkn' hag' hJ' ht
            | false =>
              simp only [hch1, Bool.false_eq_true, ↓reduceIte] at ht
              have hlt : e₁.body.size + jweight (e₁.after rest₁) < m := by
                have hw := lookupJ_weight j hlu
                have hafter := JEntry.jweight_after e₁ rest₁
                simp only [Code.size] at hm
                simp only [JEntry.weight, hch1, Bool.false_eq_true, ↓reduceIte] at hw
                omega
              exact ih _ hlt _ _ _ _ _ _ (Nat.le_refl _) hkn' hag' hJ' ht
          · simp only [hlen, ↓reduceIte] at ht; cases ht
    | jp j ps isRec b body =>
      simp only [rewriteCalls] at hag ⊢
      rw [eval_jp] at ht; rw [eval_jp]
      have hagB : ∀ y, y ∉ ps → freeInCode y (rewriteCalls specs (killKnownAll ps known) b) = true →
          ρ₁.get? y = ρ₂.get? y := by
        intro y hnp hy
        apply hag y
        simp only [freeInCode, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
        left
        have hnotc : ps.contains y = false := by
          cases hc : ps.contains y with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp hc) hnp
        exact ⟨hnotc, hy⟩
      have hagK : ∀ y, freeInCode y (rewriteCalls specs known body) = true → ρ₁.get? y = ρ₂.get? y :=
        fun y hy => hag y (by simp [freeInCode, hy])
      have hJ' : Forall2 (RWJEntryRel specs)
          ({ id := j, charged := false, env := ρ₁, params := ps, body := b, isRec } :: J₁)
          ({ id := j, charged := false, env := ρ₂, params := ps,
             body := rewriteCalls specs (killKnownAll ps known) b, isRec } :: J₂) :=
        .cons ⟨rfl, rfl, rfl, rfl, known, hkn, rfl, hagB⟩ hJ
      have hlt : body.size + jweight ({ id := j, charged := false, env := ρ₁, params := ps, body := b, isRec } :: J₁) < m := by
        simp only [Code.size] at hm
        simp only [jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega
      exact ih _ hlt known ρ₁ ρ₂ _ _ body (Nat.le_refl _) hkn hagK hJ' ht
    | case x alts d =>
      simp only [rewriteCalls] at hag ⊢
      rw [eval_case] at ht; rw [eval_case]
      have hxEq : ρ₁.get? x = ρ₂.get? x := hag x (by simp [freeInCode])
      rw [← hxEq]
      cases hx1 : ρ₁.get? x with
      | none => rw [hx1] at ht; cases ht
      | some vx =>
        rw [hx1] at ht
        simp only [Result.ofOption, Result.bind_ok, hmetaK] at ht ⊢
        cases hac : vx.asCtor (addWorkers P specs).known with
        | none => rw [hac] at ht; cases ht
        | some pair =>
          obtain ⟨key, _⟩ := pair
          simp only [hac] at ht ⊢
          have hwalk : ∀ (as' : List Alt),
              (∀ y, freeInAlts y (rewriteCallsAlts specs known as') = true → ρ₁.get? y = ρ₂.get? y) →
              (∀ y, freeInOpt y (rewriteCallsOpt specs known d) = true → ρ₁.get? y = ρ₂.get? y) →
              Code.altsSize as' + Code.optSize d + 2 + jweight J₁ ≤ m →
              evalAlts Q₁ k ρ₁ J₁ key as' d = .timeout →
              evalAlts Q₃ k ρ₂ J₂ key (rewriteCallsAlts specs known as') (rewriteCallsOpt specs known d) = .timeout ∨
                ∃ e, evalAlts Q₃ k ρ₂ J₂ key (rewriteCallsAlts specs known as') (rewriteCallsOpt specs known d) = .resource e := by
            intro as'
            induction as' with
            | nil =>
              intro _ hagD hsz htA
              simp only [rewriteCallsAlts]
              rw [evalAlts_nil] at htA; rw [evalAlts_nil]
              cases d with
              | none => cases htA
              | some dc =>
                simp only [rewriteCallsOpt] at hagD ⊢
                have hlt : dc.size + jweight J₁ < m := by
                  simp only [Code.altsSize, Code.optSize] at hsz; omega
                exact ih _ hlt known ρ₁ ρ₂ J₁ J₂ dc (Nat.le_refl _) hkn
                  (fun y hy => hagD y (by simpa [freeInOpt] using hy)) hJ htA
            | cons a rest ihA =>
              intro hagA hagD hsz htA
              obtain ⟨akey, abody⟩ := a
              simp only [rewriteCallsAlts] at hagA ⊢
              rw [evalAlts_cons] at htA; rw [evalAlts_cons]
              by_cases hkeq : akey = key
              · simp only [hkeq, ↓reduceIte] at htA ⊢
                have hlt : abody.size + jweight J₁ < m := by
                  simp only [Code.altsSize] at hsz; omega
                exact ih _ hlt known ρ₁ ρ₂ J₁ J₂ abody (Nat.le_refl _) hkn
                  (fun y hy => hagA y (by simp [freeInAlts, hy])) hJ htA
              · simp only [hkeq, ↓reduceIte] at htA ⊢
                exact ihA (fun y hy => hagA y (by simp [freeInAlts, hy])) hagD
                  (by simp only [Code.altsSize] at hsz ⊢; omega) htA
          exact hwalk alts (fun y hy => hag y (by simp [freeInCode, hy]))
            (fun y hy => hag y (by simp [freeInCode, hy])) (by simpa only [Code.size] using hm) ht
    | bind x rhs body =>
      have hlt : body.size + jweight J₁ < m := by simp only [Code.size] at hm; omega
      cases rhs with
      | ctor ci es =>
        simp only [rewriteCalls] at hag ⊢
        let known' := killKnown x known
        let known'' := if es.length == ci.arity && !argsHas x es then (x, ci, es) :: known' else known'
        let k'c := rewriteCalls specs known'' body
        change ∀ y, freeInCode y (if es.length == ci.arity && !freeInCode x k'c then k'c else .bind x (.ctor ci es) k'c) = true → _ at hag
        change eval Q₃ k ρ₂ J₂ (if es.length == ci.arity && !freeInCode x k'c then k'c else .bind x (.ctor ci es) k'c) = .timeout ∨
          ∃ e, eval Q₃ k ρ₂ J₂ (if es.length == ci.arity && !freeInCode x k'c then k'c else .bind x (.ctor ci es) k'c) = .resource e
        rw [eval_bind_ctor] at ht
        cases hes1 : evalArgs ρ₁ es with
        | none =>
          have hs : evalRhs (addWorkers P specs) ρ₁ (.ctor ci es) = .stuck := by simp [evalRhs, hes1]
          rw [hs] at ht; cases ht
        | some ws =>
          by_cases hlen : ws.length = ci.arity
          · have hr1 : evalRhs Q₁ ρ₁ (.ctor ci es) = .ok (.ctor ci ws) := by
              simp [evalRhs, hes1, hlen]
            rw [hr1, Result.bind_ok] at ht
            have hkn'' : KnownOk (ρ₁.insert x (.ctor ci ws)) known'' := by
              dsimp only [known'']
              split
              · rename_i hcond
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
                intro z cz esz hmem
                rcases List.mem_cons.mp hmem with heq | hrest
                · cases heq
                  exact ⟨ws, by rw [evalArgs_insert_not_has hcond.2]; exact hes1, hlen, nm_get?_insert_self ..⟩
                · exact knownOk_kill hkn x (.ctor ci ws) z cz esz hrest
              · exact knownOk_kill hkn x (.ctor ci ws)
            by_cases hdrop : (es.length == ci.arity && !freeInCode x k'c) = true
            · simp only [hdrop, ↓reduceIte] at hag ⊢
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hdrop
              have hagK : ∀ y, freeInCode y k'c = true → (ρ₁.insert x (.ctor ci ws)).get? y = ρ₂.get? y := by
                intro y hy
                have hyx : y ≠ x := fun heq => by subst heq; rw [hdrop.2] at hy; cases hy
                rw [nm_get?_insert_ne hyx]; exact hag y hy
              exact ih _ hlt known'' (ρ₁.insert x (.ctor ci ws)) ρ₂ J₁ J₂ body
                (Nat.le_refl _) hkn'' hagK hJ ht
            · simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at hag ⊢
              rw [eval_bind_ctor]
              have hes2 : evalArgs ρ₂ es = some ws := by
                rw [← evalArgs_agree (fun y hy => hag y (by simp [freeInCode, rhsHas, hy]))]; exact hes1
              have hr2 : evalRhs Q₃ ρ₂ (.ctor ci es) = .ok (.ctor ci ws) := by
                simp [evalRhs, hes2, hlen]
              rw [hr2, Result.bind_ok]
              have hagK : ∀ y, freeInCode y k'c = true →
                  (ρ₁.insert x (.ctor ci ws)).get? y = (ρ₂.insert x (.ctor ci ws)).get? y := by
                intro y hy
                by_cases hyx : y = x
                · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
                · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
                  exact hag y (by simp [freeInCode, hy, bne_iff_ne.mpr (Ne.symm hyx)])
              exact ih _ hlt known'' (ρ₁.insert x (.ctor ci ws)) (ρ₂.insert x (.ctor ci ws)) J₁ J₂ body
                (Nat.le_refl _) hkn'' hagK hJ ht
          · have hs : evalRhs (addWorkers P specs) ρ₁ (.ctor ci es) = .stuck := by simp [evalRhs, hes1, hlen]
            rw [hs] at ht; cases ht
      | call g as =>
        simp only [rewriteCalls] at hag ⊢
        generalize htr : tryRewriteCall specs known g as = p at hag ⊢
        obtain ⟨g', as'⟩ := p
        rw [eval_bindCall] at ht; rw [eval_bindCall]
        rw [← result_bind_assoc] at ht ⊢
        have hmono2 : ClockMono fun j => (Result.ofOption (evalArgs ρ₂ as')).bind (evalCall Q₃ j g') := by
          cases evalArgs ρ₂ as' with
          | none => exact ClockMono.const .stuck
          | some vs' => exact Fir.evalCall_mono Q₃ g' vs'
        refine bind_timeout_of_mono hmono2 (k := k) (k' := 2 * k) (by omega)
          (rewriteWrap_callSiteFwd hok (Nat.le_refl _) hCallFwd hkn htr
            (fun y hy => hag y (by simp [freeInCode, rhsHas, hy])))
          (rewriteWrap_callSiteTmo hok hCallFwd hCallTmo hkn htr
            (fun y hy => hag y (by simp [freeInCode, rhsHas, hy])))
          (fun v _ _ => ?_) ht
        have hagK : ∀ y, freeInCode y (rewriteCalls specs (killKnown x known) body) = true →
            (ρ₁.insert x v).get? y = (ρ₂.insert x v).get? y := by
          intro y hy
          by_cases hyx : y = x
          · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
          · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
            exact hag y (by simp [freeInCode, hy, bne_iff_ne.mpr (Ne.symm hyx)])
        exact ih _ hlt (killKnown x known) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ body
          (Nat.le_refl _) (knownOk_kill hkn x v) hagK hJ
      | arg a =>
        simp only [rewriteCalls] at hag ⊢
        rw [eval_bind_arg] at ht; rw [eval_bind_arg]
        rw [hRhsEq, ← evalRhs_agree (fun y hy => hag y (by simp [freeInCode, hy]))]
        cases hr : evalRhs Q₁ ρ₁ (.arg a) with
        | ok v =>
          rw [hr, Result.bind_ok] at ht
          have hagK : ∀ y, freeInCode y (rewriteCalls specs (killKnown x known) body) = true →
              (ρ₁.insert x v).get? y = (ρ₂.insert x v).get? y := by
            intro y hy
            by_cases hyx : y = x
            · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
            · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
              exact hag y (by simp [freeInCode, hy, bne_iff_ne.mpr (Ne.symm hyx)])
          exact ih _ hlt (killKnown x known) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ body
            (Nat.le_refl _) (knownOk_kill hkn x v) hagK hJ ht
        | timeout => exact .inl rfl
        | trap => rw [hr] at ht; cases ht
        | stuck => rw [hr] at ht; cases ht
        | resource e => exact .inr ⟨e, rfl⟩
      | proj y ck i =>
        simp only [rewriteCalls] at hag ⊢
        rw [eval_bind_proj] at ht; rw [eval_bind_proj]
        rw [hRhsEq, ← evalRhs_agree (fun w hw => hag w (by simp [freeInCode, hw]))]
        cases hr : evalRhs Q₁ ρ₁ (.proj y ck i) with
        | ok v =>
          rw [hr, Result.bind_ok] at ht
          have hagK : ∀ w, freeInCode w (rewriteCalls specs (killKnown x known) body) = true →
              (ρ₁.insert x v).get? w = (ρ₂.insert x v).get? w := by
            intro w hw
            by_cases hwx : w = x
            · subst hwx; rw [nm_get?_insert_self, nm_get?_insert_self]
            · rw [nm_get?_insert_ne hwx, nm_get?_insert_ne hwx]
              exact hag w (by simp [freeInCode, hw, bne_iff_ne.mpr (Ne.symm hwx)])
          exact ih _ hlt (killKnown x known) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ body
            (Nat.le_refl _) (knownOk_kill hkn x v) hagK hJ ht
        | timeout => exact .inl rfl
        | trap => rw [hr] at ht; cases ht
        | stuck => rw [hr] at ht; cases ht
        | resource e => exact .inr ⟨e, rfl⟩
      | prim op as =>
        simp only [rewriteCalls] at hag ⊢
        rw [eval_bind_prim] at ht; rw [eval_bind_prim]
        rw [hRhsEq, ← evalRhs_agree (fun y hy => hag y (by simp [freeInCode, hy]))]
        cases hr : evalRhs Q₁ ρ₁ (.prim op as) with
        | ok v =>
          rw [hr, Result.bind_ok] at ht
          have hagK : ∀ y, freeInCode y (rewriteCalls specs (killKnown x known) body) = true →
              (ρ₁.insert x v).get? y = (ρ₂.insert x v).get? y := by
            intro y hy
            by_cases hyx : y = x
            · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
            · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]
              exact hag y (by simp [freeInCode, hy, bne_iff_ne.mpr (Ne.symm hyx)])
          exact ih _ hlt (killKnown x known) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ body
            (Nat.le_refl _) (knownOk_kill hkn x v) hagK hJ ht
        | timeout => exact .inl rfl
        | trap => rw [hr] at ht; cases ht
        | stuck => rw [hr] at ht; cases ht
        | resource e => exact .inr ⟨e, rfl⟩

/-- **Forward & Timeout simulation for `Q₁ → Q₃ := wrapStrictProgram (rewriteProgram Q₁ specs) specs`**
proved simultaneously by strong induction on clock `k`. -/
private theorem rewriteWrap_sim_core {P : Program} {specs : List Spec}
    (hok : specsOk P specs = true) :
    let Q₁ := addWorkers P specs
    let Q₃ := wrapStrictProgram (rewriteProgram Q₁ specs) specs
    ∀ k,
      (∀ k' f vs, 2 * k ≤ k' → evalCall Q₁ k f vs ≠ .timeout →
        Result.Refines Eq (evalCall Q₁ k f vs) (evalCall Q₃ k' f vs)) ∧
      (∀ f vs, evalCall Q₁ k f vs = .timeout →
        evalCall Q₃ k f vs = .timeout ∨ ∃ e, evalCall Q₃ k f vs = .resource e) ∧
      (∀ m k' known ρ₁ ρ₂ J₁ J₂ c,
        c.size + jweight J₁ ≤ m → 2 * k ≤ k' →
        KnownOk ρ₁ known →
        (∀ y, freeInCode y (rewriteCalls specs known c) = true → ρ₁.get? y = ρ₂.get? y) →
        Forall2 (RWJEntryRel specs) J₁ J₂ →
        eval Q₁ k ρ₁ J₁ c ≠ .timeout →
        Result.Refines Eq (eval Q₁ k ρ₁ J₁ c) (eval Q₃ k' ρ₂ J₂ (rewriteCalls specs known c))) ∧
      (∀ m known ρ₁ ρ₂ J₁ J₂ c,
        c.size + jweight J₁ ≤ m →
        KnownOk ρ₁ known →
        (∀ y, freeInCode y (rewriteCalls specs known c) = true → ρ₁.get? y = ρ₂.get? y) →
        Forall2 (RWJEntryRel specs) J₁ J₂ →
        eval Q₁ k ρ₁ J₁ c = .timeout →
        eval Q₃ k ρ₂ J₂ (rewriteCalls specs known c) = .timeout ∨
          ∃ e, eval Q₃ k ρ₂ J₂ (rewriteCalls specs known c) = .resource e) := by
  intro Q₁ Q₃
  let hsp := (specsOk_unpack hok).spec
  have hdo := (specsOk_unpack hok).distinctOrigs
  have hQ₃_unwrapped : ∀ {f : FunId}, (∀ s ∈ specs, s.wrapOrig = true → s.orig ≠ f) →
      Q₃.fun? f = (Q₁.fun? f).map (fun fd => { fd with body := rewriteCalls specs [] fd.body }) := by
    intro f hne
    show (wrapStrictProgram (rewriteProgram Q₁ specs) specs).fun? f = _
    rw [show (wrapStrictProgram (rewriteProgram Q₁ specs) specs).fun? f = (rewriteProgram Q₁ specs).fun? f from
      foldl_wrap_other (rewriteProgram Q₁ specs) specs (rewriteProgram Q₁ specs).funs f hne]
    exact rewriteProgram_fun? Q₁ specs f
  have hQ₃_wrapped : ∀ {s : Spec} {fd : Fun}, s ∈ specs → s.wrapOrig = true →
      Q₁.fun? s.orig = some fd →
      Q₃.fun? s.orig = some (makeWrapper s { fd with body := rewriteCalls specs [] fd.body }) := by
    intro s fd hs hw hfd
    have hrw : (rewriteProgram Q₁ specs).fun? s.orig =
        some { fd with body := rewriteCalls specs [] fd.body } := by
      rw [rewriteProgram_fun?, hfd]; rfl
    exact foldl_wrap_mem (rewriteProgram Q₁ specs) specs (rewriteProgram Q₁ specs).funs s _ hdo hs hw hrw
  have hworkerUnwrapped : ∀ s ∈ specs, ∀ s' ∈ specs, s'.wrapOrig = true → s'.orig ≠ s.worker := by
    intro s hs s' hs' _
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (hsp s' hs').origLt (hsp s hs).workerGe)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    have hCallFwd : ∀ k' f vs, 2 * k ≤ k' → evalCall Q₁ k f vs ≠ .timeout →
        Result.Refines Eq (evalCall Q₁ k f vs) (evalCall Q₃ k' f vs) := by
      intro k' f vs hk' hnt
      cases k with
      | zero =>
        cases hq1 : Q₁.fun? f with
        | none => rw [evalCall_eq, hq1]; exact .stuck
        | some fd =>
          rw [evalCall_of Q₁ 0 hq1] at hnt ⊢
          unfold callFun at hnt ⊢
          by_cases hlen : vs.length = fd.params.length
          · simp only [hlen, ↓reduceIte] at hnt; exact absurd rfl hnt
          · simp only [hlen, ↓reduceIte]; exact .stuck
      | succ k₀ =>
        by_cases hwrap : ∃ s ∈ specs, s.wrapOrig = true ∧ s.orig = f
        · obtain ⟨s, hs, hw, rfl⟩ := hwrap
          let hsOk := hsp s hs
          have hOrig : Q₁.fun? s.orig = some hsOk.fd := by
            rw [addWorkers_fun?_orig hok hsOk.origLt]; exact hsOk.hfd
          have hQ3Orig := hQ₃_wrapped hs hw hOrig
          rw [evalCall_of Q₁ (k₀ + 1) hOrig] at hnt ⊢
          rw [evalCall_of Q₃ k' hQ3Orig]
          unfold callFun at hnt ⊢
          have hparamsWrap : (makeWrapper s { hsOk.fd with body := rewriteCalls specs [] hsOk.fd.body }).params =
              hsOk.fd.params := rfl
          rw [hparamsWrap]
          by_cases hlen : vs.length = hsOk.fd.params.length
          · simp only [hlen, ↓reduceIte, later] at hnt ⊢
            by_cases hctor : ∃ c' fs, vs[s.idx]? = some (.ctor c' fs) ∧ c'.key = s.ctor.key ∧ s.ctor.arity ≤ fs.length
            · obtain ⟨c', fs, hvi, hck, hflen⟩ := hctor
              obtain ⟨k₁', rfl⟩ : ∃ k₁', k' = k₁' + 1 := ⟨k' - 1, by omega⟩
              obtain ⟨k₂', rfl⟩ : ∃ k₂', k₁' = k₂' + 1 := ⟨k₁' - 1, by omega⟩
              dsimp only
              let fd' : Fun := { hsOk.fd with body := rewriteCalls specs [] hsOk.fd.body }
              rw [makeWrapper_eval (fd := fd') hsOk.distinctParams hsOk.hp hlen hvi hck hflen]
              have hstep1 := addWorkers_worker_refines hok (k₀ + 1) s hs vs c' fs hvi hck hflen
              rw [evalCall_of Q₁ (k₀ + 1) hOrig] at hstep1
              unfold callFun at hstep1
              simp only [hlen, ↓reduceIte, later] at hstep1
              cases hres1 : eval Q₁ k₀ (bindAll .leaf (hsOk.fd.params.map (·.1)) vs) [] hsOk.fd.body with
              | stuck => exact .stuck
              | timeout => exact absurd hres1 hnt
              | ok _ | trap | resource _ =>
                rw [hres1] at hstep1
                have hntW : evalCall Q₁ (k₀ + 1) s.worker (replaceAt s.idx (fs.take s.ctor.arity) vs) ≠ .timeout := by
                  intro ht; rw [ht] at hstep1; cases hstep1
                have hWorkQ1 : Q₁.fun? s.worker = some (makeWorker s hsOk.fd) :=
                  addWorkers_fun?_worker hok hs hsOk.hfd
                have hWorkQ3 : Q₃.fun? s.worker =
                    some { makeWorker s hsOk.fd with body := rewriteCalls specs [] (makeWorker s hsOk.fd).body } := by
                  rw [hQ₃_unwrapped (hworkerUnwrapped s hs), hWorkQ1]; rfl
                rw [evalCall_of Q₁ (k₀ + 1) hWorkQ1] at hstep1 hntW
                rw [evalCall_of Q₃ (k₂' + 1) hWorkQ3]
                unfold callFun at hstep1 hntW ⊢
                by_cases hlenW : (replaceAt s.idx (fs.take s.ctor.arity) vs).length = (makeWorker s hsOk.fd).params.length
                · simp only [hlenW, ↓reduceIte, later] at hstep1 hntW ⊢
                  have hstep2 := (ihk k₀ (Nat.lt_succ_self k₀)).2.2.1
                    ((makeWorker s hsOk.fd).body.size + jweight []) k₂' [] _ _ [] [] (makeWorker s hsOk.fd).body
                    (Nat.le_refl _) (by omega) (fun _ _ _ h => nomatch h) (fun _ _ => rfl) .nil hntW
                  exact refines_eq_trans hstep1 hstep2
                · simp only [hlenW, ↓reduceIte] at hstep1; cases hstep1
            · have hidxLt : s.idx < vs.length := by have := hsOk.idxLt; omega
              have hvi : vs[s.idx]? = some vs[s.idx] := List.getElem?_eq_getElem hidxLt
              have hρp : (bindAll .leaf (hsOk.fd.params.map (·.1)) vs).get? hsOk.p = some vs[s.idx] :=
                bindAll_get?_distinct hsOk.distinctParams (by simp [hlen])
                  (by simp [List.getElem?_map, hsOk.hp]) hvi
              have hbounds := validRecordCtor_bounds hsOk.validCtor
              have hbad : ¬ ∃ c' fs, vs[s.idx] = .ctor c' fs ∧ c'.key = s.ctor.key ∧ s.ctor.arity ≤ fs.length := by
                rintro ⟨c', fs, heq, hck, hflen⟩
                exact hctor ⟨c', fs, by rw [hvi, heq], hck, hflen⟩
              have hst : eval Q₁ k₀ (bindAll .leaf (hsOk.fd.params.map (·.1)) vs) [] hsOk.fd.body = .stuck :=
                entryStrictLast_stuck (P := Q₁) (by omega) hbounds.2.2.2.2.1 hbounds.2.2.2.2.2
                  (hsOk.strictWrap hw) hρp hbad
              rw [hst]; exact .stuck
          · simp only [hlen, ↓reduceIte]; exact .stuck
        · have hne : ∀ s ∈ specs, s.wrapOrig = true → s.orig ≠ f := by
            intro s hs hw heq; exact hwrap ⟨s, hs, hw, heq⟩
          cases hq1 : Q₁.fun? f with
          | none => rw [evalCall_eq, hq1]; exact .stuck
          | some fd =>
            have hq3 : Q₃.fun? f = some { fd with body := rewriteCalls specs [] fd.body } := by
              rw [hQ₃_unwrapped hne, hq1]; rfl
            rw [evalCall_of Q₁ (k₀ + 1) hq1] at hnt ⊢
            rw [evalCall_of Q₃ k' hq3]
            unfold callFun at hnt ⊢
            by_cases hlen : vs.length = fd.params.length
            · obtain ⟨k₁', rfl⟩ : ∃ k₁', k' = k₁' + 1 := ⟨k' - 1, by omega⟩
              simp only [hlen, ↓reduceIte, later] at hnt ⊢
              exact (ihk k₀ (Nat.lt_succ_self k₀)).2.2.1 (fd.body.size + jweight []) k₁' [] _ _ [] [] fd.body
                (Nat.le_refl _) (by omega) (fun _ _ _ h => nomatch h) (fun _ _ => rfl) .nil hnt
            · simp only [hlen, ↓reduceIte]; exact .stuck
    have hCallTmo : ∀ f vs, evalCall Q₁ k f vs = .timeout →
        evalCall Q₃ k f vs = .timeout ∨ ∃ e, evalCall Q₃ k f vs = .resource e := by
      intro f vs ht
      cases k with
      | zero =>
        cases hq1 : Q₁.fun? f with
        | none => rw [evalCall_eq, hq1] at ht; cases ht
        | some fd =>
          rw [evalCall_of Q₁ 0 hq1] at ht
          unfold callFun at ht
          by_cases hlen : vs.length = fd.params.length
          · by_cases hwrap : ∃ s ∈ specs, s.wrapOrig = true ∧ s.orig = f
            · obtain ⟨s, hs, hw, rfl⟩ := hwrap
              rw [evalCall_of Q₃ 0 (hQ₃_wrapped hs hw hq1)]
              unfold callFun
              have hparamsWrap : (makeWrapper s { fd with body := rewriteCalls specs [] fd.body }).params = fd.params := rfl
              rw [hparamsWrap]; simp [hlen]
            · have hne : ∀ s ∈ specs, s.wrapOrig = true → s.orig ≠ f := by
                intro s hs hw heq; exact hwrap ⟨s, hs, hw, heq⟩
              have hq3 : Q₃.fun? f = some { fd with body := rewriteCalls specs [] fd.body } := by
                rw [hQ₃_unwrapped hne, hq1]; rfl
              rw [evalCall_of Q₃ 0 hq3]; unfold callFun; simp [hlen]
          · simp [hlen] at ht
      | succ k₀ =>
        by_cases hwrap : ∃ s ∈ specs, s.wrapOrig = true ∧ s.orig = f
        · obtain ⟨s, hs, hw, rfl⟩ := hwrap
          let hsOk := hsp s hs
          have hOrig : Q₁.fun? s.orig = some hsOk.fd := by
            rw [addWorkers_fun?_orig hok hsOk.origLt]; exact hsOk.hfd
          have hQ3Orig := hQ₃_wrapped hs hw hOrig
          rw [evalCall_of Q₁ (k₀ + 1) hOrig] at ht
          rw [evalCall_of Q₃ (k₀ + 1) hQ3Orig]
          unfold callFun at ht ⊢
          have hparamsWrap : (makeWrapper s { hsOk.fd with body := rewriteCalls specs [] hsOk.fd.body }).params =
              hsOk.fd.params := rfl
          rw [hparamsWrap]
          by_cases hlen : vs.length = hsOk.fd.params.length
          · simp only [hlen, ↓reduceIte, later] at ht ⊢
            by_cases hctor : ∃ c' fs, vs[s.idx]? = some (.ctor c' fs) ∧ c'.key = s.ctor.key ∧ s.ctor.arity ≤ fs.length
            · obtain ⟨c', fs, hvi, hck, hflen⟩ := hctor
              let fd' : Fun := { hsOk.fd with body := rewriteCalls specs [] hsOk.fd.body }
              rw [makeWrapper_eval (fd := fd') hsOk.distinctParams hsOk.hp hlen hvi hck hflen]
              have hstep1 := addWorkers_worker_refines hok (k₀ + 1) s hs vs c' fs hvi hck hflen
              rw [evalCall_of Q₁ (k₀ + 1) hOrig] at hstep1
              unfold callFun at hstep1
              simp only [hlen, ↓reduceIte, later, ht] at hstep1
              let vs' := replaceAt s.idx (fs.take s.ctor.arity) vs
              by_cases htw : evalCall Q₁ k₀ s.worker vs' = .timeout
              · exact (ihk k₀ (Nat.lt_succ_self k₀)).2.1 s.worker vs' htw
              · have hmono1 : evalCall Q₁ (k₀ + 1) s.worker vs' = evalCall Q₁ k₀ s.worker vs' :=
                  Fir.evalCall_mono Q₁ s.worker vs' (Nat.le_succ k₀) htw
                rw [hmono1] at hstep1
                cases hwk0 : evalCall Q₁ k₀ s.worker vs' with
                | timeout => exact absurd hwk0 htw
                | ok _ | trap | stuck => rw [hwk0] at hstep1; cases hstep1
                | resource e =>
                  by_cases ht3 : evalCall Q₃ k₀ s.worker vs' = .timeout
                  · exact .inl ht3
                  · have hmono3 : evalCall Q₃ (2 * k₀) s.worker vs' = evalCall Q₃ k₀ s.worker vs' :=
                      Fir.evalCall_mono Q₃ s.worker vs' (by omega) ht3
                    have href3 := (ihk k₀ (Nat.lt_succ_self k₀)).1 (2 * k₀) s.worker vs' (Nat.le_refl _)
                      (by rw [hwk0]; intro h; cases h)
                    rw [hwk0, hmono3] at href3
                    cases hq3 : evalCall Q₃ k₀ s.worker vs' with
                    | resource e' => exact .inr ⟨e', rfl⟩
                    | ok _ | timeout | trap | stuck => rw [hq3] at href3; cases href3
            · exfalso
              have hidxLt : s.idx < vs.length := by have := hsOk.idxLt; omega
              have hvi : vs[s.idx]? = some vs[s.idx] := List.getElem?_eq_getElem hidxLt
              have hρp : (bindAll .leaf (hsOk.fd.params.map (·.1)) vs).get? hsOk.p = some vs[s.idx] :=
                bindAll_get?_distinct hsOk.distinctParams (by simp [hlen])
                  (by simp [List.getElem?_map, hsOk.hp]) hvi
              have hbounds := validRecordCtor_bounds hsOk.validCtor
              have hbad : ¬ ∃ c' fs, vs[s.idx] = .ctor c' fs ∧ c'.key = s.ctor.key ∧ s.ctor.arity ≤ fs.length := by
                rintro ⟨c', fs, heq, hck, hflen⟩
                exact hctor ⟨c', fs, by rw [hvi, heq], hck, hflen⟩
              have hst : eval Q₁ k₀ (bindAll .leaf (hsOk.fd.params.map (·.1)) vs) [] hsOk.fd.body = .stuck :=
                entryStrictLast_stuck (P := Q₁) (by omega) hbounds.2.2.2.2.1 hbounds.2.2.2.2.2
                  (hsOk.strictWrap hw) hρp hbad
              rw [hst] at ht; cases ht
          · simp [hlen] at ht
        · have hne : ∀ s ∈ specs, s.wrapOrig = true → s.orig ≠ f := by
            intro s hs hw heq; exact hwrap ⟨s, hs, hw, heq⟩
          cases hq1 : Q₁.fun? f with
          | none => rw [evalCall_eq, hq1] at ht; cases ht
          | some fd =>
            have hq3 : Q₃.fun? f = some { fd with body := rewriteCalls specs [] fd.body } := by
              rw [hQ₃_unwrapped hne, hq1]; rfl
            rw [evalCall_of Q₁ (k₀ + 1) hq1] at ht
            rw [evalCall_of Q₃ (k₀ + 1) hq3]
            unfold callFun at ht ⊢
            by_cases hlen : vs.length = fd.params.length
            · simp only [hlen, ↓reduceIte, later] at ht ⊢
              exact (ihk k₀ (Nat.lt_succ_self k₀)).2.2.2 (fd.body.size + jweight []) [] _ _ [] [] fd.body
                (Nat.le_refl _) (fun _ _ _ h => nomatch h) (fun _ _ => rfl) .nil ht
            · simp [hlen] at ht
    exact ⟨hCallFwd, hCallTmo,
      rewriteWrap_codeFwd hok hCallFwd (fun j hj => (ihk j hj).2.2.1),
      rewriteWrap_codeTmo hok hCallFwd hCallTmo (fun j hj => (ihk j hj).2.2.2)⟩

/-! ## Section 7: Composition to `applySpecs_sim`, `step_sim`, `run_sim`, and `run_refines` -/

private theorem sim_id_trans_mono {c₁ c₂ c₃ : Nat → Result Val}
    (h₃ : ClockMono c₃)
    (h₁₂ : Sim Eq id c₁ c₂) (h₂₃ : Sim Eq id c₂ c₃) :
    Sim Eq id c₁ c₃ where
  forward k hk := by
    obtain ⟨k₂, hr₁₂⟩ := h₁₂.forward k hk
    cases h1 : c₁ k with
    | stuck => exact ⟨0, .stuck⟩
    | timeout => exact absurd h1 hk
    | ok _ | trap | resource _ =>
      rw [h1] at hr₁₂
      have hnt₂ : c₂ k₂ ≠ .timeout := by intro ht; rw [ht] at hr₁₂; cases hr₁₂
      obtain ⟨k₃, hr₂₃⟩ := h₂₃.forward k₂ hnt₂
      exact ⟨k₃, refines_eq_trans hr₁₂ hr₂₃⟩
  timeout k ht := by
    rcases h₁₂.timeout k ht with ht₂ | ⟨e, he₂⟩
    · exact h₂₃.timeout k ht₂
    · have hnt₂ : c₂ k ≠ .timeout := by rw [he₂]; intro h; cases h
      obtain ⟨k₃, hr₂₃⟩ := h₂₃.forward k hnt₂
      rw [he₂] at hr₂₃
      obtain ⟨e', he3⟩ := hr₂₃.of_resource
      by_cases ht₃ : c₃ k = .timeout
      · exact .inl ht₃
      · by_cases hle : k ≤ k₃
        · have heq : c₃ k₃ = c₃ k := h₃ hle ht₃
          exact .inr ⟨e', heq.symm.trans he3⟩
        · have heq : c₃ k = c₃ k₃ := h₃ (Nat.le_of_lt (Nat.gt_of_not_le hle)) (by rw [he3]; intro h; cases h)
          exact .inr ⟨e', heq.trans he3⟩

theorem applySpecs_call_sim {P : Program} {specs : List Spec}
    (hok : specsOk P specs = true) (f : FunId) (vs : List Val) :
    Sim Eq id (fun k => evalCall P k f vs) (fun k => evalCall (applySpecs P specs) k f vs) := by
  let Q₁ := addWorkers P specs
  let Q₃ := wrapStrictProgram (rewriteProgram Q₁ specs) specs
  have h₁₂ : Sim Eq id (fun k => evalCall P k f vs) (fun k => evalCall Q₁ k f vs) :=
    { forward := fun k _ => ⟨k, (addWorkers_eval_refines hok k).1 f vs⟩
      timeout := fun k ht => by
        dsimp only [id] at ht
        have hr := (addWorkers_eval_refines hok k).1 f vs
        rw [ht] at hr
        exact Result.Refines.timeout_iff.mp hr }
  have h₂₃ : Sim Eq id (fun k => evalCall Q₁ k f vs) (fun k => evalCall Q₃ k f vs) :=
    { forward := fun k hk => ⟨2 * k, (rewriteWrap_sim_core hok k).1 (2 * k) f vs (Nat.le_refl _) hk⟩
      timeout := fun k ht => (rewriteWrap_sim_core hok k).2.1 f vs ht }
  exact sim_id_trans_mono (Fir.evalCall_mono Q₃ f vs) h₁₂ h₂₃

theorem applySpecs_fun?_params_len {P : Program} {specs : List Spec}
    (hok : specsOk P specs = true) {f : FunId} {fd : Fun} (hpf : P.fun? f = some fd) :
    ∃ fd', (applySpecs P specs).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  let hsp := (specsOk_unpack hok).spec
  have hdo := (specsOk_unpack hok).distinctOrigs
  let Q₁ := addWorkers P specs
  have hneW : ∀ s ∈ specs, s.worker ≠ f := by
    intro s hs heq; subst heq
    rw [(hsp s hs).workerNone] at hpf; cases hpf
  have hq1 : Q₁.fun? f = some fd := by
    show (addWorkers P specs).fun? f = some fd
    rw [show (addWorkers P specs).fun? f = P.fun? f from foldl_addWorkers_other P specs P.funs f hneW, hpf]
  by_cases hwrap : ∃ s ∈ specs, s.wrapOrig = true ∧ s.orig = f
  · obtain ⟨s, hs, hw, rfl⟩ := hwrap
    have hrw : (rewriteProgram Q₁ specs).fun? s.orig =
        some { fd with body := rewriteCalls specs [] fd.body } := by
      rw [rewriteProgram_fun?, hq1]; rfl
    exact ⟨makeWrapper s { fd with body := rewriteCalls specs [] fd.body },
      foldl_wrap_mem (rewriteProgram Q₁ specs) specs (rewriteProgram Q₁ specs).funs s _ hdo hs hw hrw, rfl⟩
  · have hne : ∀ s ∈ specs, s.wrapOrig = true → s.orig ≠ f := by
      intro s hs hw heq; exact hwrap ⟨s, hs, hw, heq⟩
    refine ⟨{ fd with body := rewriteCalls specs [] fd.body }, ?_, rfl⟩
    show (wrapStrictProgram (rewriteProgram Q₁ specs) specs).fun? f = _
    rw [show (wrapStrictProgram (rewriteProgram Q₁ specs) specs).fun? f = (rewriteProgram Q₁ specs).fun? f from
      foldl_wrap_other (rewriteProgram Q₁ specs) specs (rewriteProgram Q₁ specs).funs f hne]
    rw [rewriteProgram_fun?, hq1]; rfl

theorem applySpecs_sim {P : Program} {specs : List Spec} (hok : specsOk P specs = true)
    (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (applySpecs P specs) i) := by
  have hexp : (applySpecs P specs).exports = P.exports := rfl
  cases hExp : P.exports[i.1]? with
  | none =>
    exact
      { forward := fun _ _ => ⟨0, by simp only [firRun, hExp]; exact .stuck⟩
        timeout := fun _ h => by simp only [firRun, hExp] at h; cases h }
  | some f =>
    cases hpf : P.fun? f with
    | none =>
      exact
        { forward := fun _ _ => ⟨0, by simp only [firRun, hExp, hpf]; exact .stuck⟩
          timeout := fun _ h => by simp only [firRun, hExp, hpf] at h; cases h }
    | some fd =>
      obtain ⟨fd', hqf, hplen⟩ := applySpecs_fun?_params_len hok hpf
      have h1 : ∀ k, firRun P i k =
          Sem.entryRun fd.params.length .erased (fun ns k => evalCall P k f (litArgs ns)) i.2 k :=
        fun k => by simp only [firRun, hExp, hpf]; rfl
      have h2 : ∀ k, firRun (applySpecs P specs) i k =
          Sem.entryRun fd.params.length .erased (fun ns k => evalCall (applySpecs P specs) k f (litArgs ns)) i.2 k :=
        fun k => by simp only [firRun, hexp, hExp, hqf, hplen]; rfl
      refine Sem.Sim.ofEq ?_ h1 h2
      unfold Sem.entryRun
      by_cases he : i.2.length = fd.params.length
      · simp only [he, ↓reduceIte]
        exact applySpecs_call_sim hok f (litArgs i.2)
      · simp only [he, ↓reduceIte]
        by_cases hl : i.2.length < fd.params.length
        · simp only [hl, ↓reduceIte]
          by_cases hn : i.2 = []
          · simp only [hn, ↓reduceIte]; exact Sem.Sim.okConst rfl
          · simp only [hn, ↓reduceIte]; exact Sem.Sim.laterConst rfl (fun _ h => h)
        · simp only [hl, ↓reduceIte]
          exact Sem.Sim.bindStuck (applySpecs_call_sim hok f (litArgs (i.2.take fd.params.length)))
            (fun _ _ _ => rfl)

theorem step_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (step P) i) := by
  unfold step; dsimp only
  split
  · rename_i hok; exact applySpecs_sim hok i
  · exact { forward := fun k _ => ⟨k, Result.Refines.refl (fun _ => rfl)⟩
            timeout := fun _ ht => .inl ht }

/-- Exact identity-clock simulation for two-round arity raising (`run P = step (step P)`). -/
theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (run P) i) :=
  sim_id_trans_mono (Lang.mono (run P) i) (step_sim P i) (step_sim (step P) i)

/-- Unconditional behavioral refinement for `ArityRaise.run`. -/
theorem run_refines (P : Program) : Sem.Refines P (run P) :=
  Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i =>
    ⟨id, (run_sim P i).mono fun _ _ h => by subst h; rfl⟩

theorem step_call_sim (P : Program) (f : FunId) (vs : List Val) :
    Sim Eq id (fun k => evalCall P k f vs) (fun k => evalCall (step P) k f vs) := by
  unfold step; dsimp only
  split
  · rename_i hok; exact applySpecs_call_sim hok f vs
  · exact { forward := fun k _ => ⟨k, Result.Refines.refl (fun _ => rfl)⟩
            timeout := fun _ ht => .inl ht }

/-- Call-level identity-clock simulation for `ArityRaise.run` on every callee. -/
theorem run_call_sim (P : Program) (f : FunId) (vs : List Val) :
    Sim Eq id (fun k => evalCall P k f vs) (fun k => evalCall (run P) k f vs) :=
  sim_id_trans_mono (Fir.evalCall_mono (run P) f vs) (step_call_sim P f vs)
    (step_call_sim (step P) f vs)

theorem step_fun_params (P : Program) {f : FunId} {fd : Fun} (hfd : P.fun? f = some fd) :
    ∃ fd', (step P).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  unfold step; dsimp only
  split
  · rename_i hok; exact applySpecs_fun?_params_len hok hfd
  · exact ⟨fd, hfd, rfl⟩

theorem run_fun_params (P : Program) {f : FunId} {fd : Fun} (hfd : P.fun? f = some fd) :
    ∃ fd', (run P).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  obtain ⟨fd1, h1, hp1⟩ := step_fun_params P hfd
  obtain ⟨fd2, h2, hp2⟩ := step_fun_params (step P) h1
  exact ⟨fd2, h2, hp2.trans hp1⟩

end IxCC.Own.Plain.ArityRaise
