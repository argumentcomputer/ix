import IxCC.Src.KernelFront.Annotate
import IxCC.Src.Relevance.Proof.Sound

/-! # The kernel annotator's classes, as the kernel's answers

The kernel front end's annotator classifies a position by asking the cached
kernel core four questions (`Ctx.classifyTerm`): the annotation pass on the
position's term, inference of its type, inference of that type's type, and
weak head normalisation of the result. These lemmas say, at one position and
in both directions, that a `proof` class is exactly the zero condition of the
sort those runs give:

* **a class is the kernel's answer**: a `proof w` class comes from successful
  runs ending in `Sort u` with `w` the zero condition of `u`
  (`classifyTerm_proof`, `classifyType_proof`);
* **the kernel's answer is the class**: such runs, with `u` zero under some
  condition, give that class (`classifyTerm_of_runs`, `classifyType_of_runs`).

They are about the executed core's runs. With the kernel's simulation of the
specification by the cached core (`Ix.Kernel.Cached.ssimC`) and its bridge from
an accepting run to a derivation (`Ix.Kernel.Rules.inferTypeCore_bridge`,
`whnf_bridge`), the runs are derivations of the relational judgements, which
are sound in every model meeting `RulesInputs` (`IxCC/docs/kernel-front-end-design.md`,
"Statements"). -/

namespace IxCC.Src.KernelFront

open IxCC.Src

/-- A condition other than `never` is the zero condition of a level that is
zero under it. -/
theorem condOfLevel_ne_never {back : Nat → Nat} {u : KLevel} :
    condOfLevel back u ≠ .never ↔ (zeroCond u).isSome := by
  unfold condOfLevel
  cases zeroCond u <;> simp

/-- **A sort condition is the kernel's**: a condition other than `never` comes
from inference of the type's type and its reduction to `Sort u`, and is `u`'s
zero condition. -/
theorem Ctx.sortCond_spec {k : Ctx} {d : Nat} {ty : KTerm} {s s' : Ix.Kernel.Cached.CState .anon}
    {w : PropWhen} (h : k.sortCond d ty s = .ok (w, s')) (hw : w ≠ .never) :
    ∃ t s₁ u, k.core.infer d ty s = .ok (t, s₁) ∧ k.core.whnf d t s₁ = .ok (.sort u, s') ∧
      condOfLevel k.back u = w := by
  unfold Ctx.sortCond at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact absurd h.1.symm hw
  · rename_i t s₁ hi
    split at h
    · rename_i u s₂ hs
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨t, s₁, u, hi, hs, rfl⟩
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact absurd h.1.symm hw
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact absurd h.1.symm hw

/-- **The kernel's sort is the condition**: inference of the type's type and
its reduction to `Sort u` give `u`'s zero condition. -/
theorem Ctx.sortCond_of_runs {k : Ctx} {d : Nat} {ty t : KTerm} {u : KLevel}
    {s s₁ s₂ : Ix.Kernel.Cached.CState .anon}
    (hi : k.core.infer d ty s = .ok (t, s₁)) (hs : k.core.whnf d t s₁ = .ok (.sort u, s₂)) :
    k.sortCond d ty s = .ok (condOfLevel k.back u, s₂) := by
  unfold Ctx.sortCond
  simp only [hi, hs]

/-- A `proof` class of an annotated type is its sort condition. -/
theorem Ctx.classifyAnnotated_proof {k : Ctx} {d : Nat} {ty : KTerm}
    {s s' : Ix.Kernel.Cached.CState .anon} {w : PropWhen}
    (h : k.classifyAnnotated d ty s = .ok (.proof w, s')) :
    k.sortCond d ty s = .ok (w, s') ∧ w ≠ .never := by
  unfold Ctx.classifyAnnotated at h
  split at h
  · cases h
  · rename_i w' s₁ hs
    split at h
    · split at h <;> simp at h
    · rename_i hne
      simp only [Except.ok.injEq, Prod.mk.injEq, Rel.proof.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hs, hne⟩

/-- A sort condition other than `never` is the class. -/
theorem Ctx.classifyAnnotated_of_sortCond {k : Ctx} {d : Nat} {ty : KTerm}
    {s s' : Ix.Kernel.Cached.CState .anon} {w : PropWhen}
    (h : k.sortCond d ty s = .ok (w, s')) (hw : w ≠ .never) :
    k.classifyAnnotated d ty s = .ok (.proof w, s') := by
  unfold Ctx.classifyAnnotated
  simp only [h, hw, ↓reduceIte]

/-- **A position's `proof` class is the kernel's answer**: the annotation
pass gives the position's annotated term `e'`, inference its type `t`,
inference `t`'s type `ty` and reduction `Sort u`, and the class's condition is
`u`'s zero condition, which is not `never`. -/
theorem Ctx.classifyTerm_proof {k : Ctx} {d : Nat} {e : KTerm}
    {s s' : Ix.Kernel.Cached.CState .anon} {w : PropWhen}
    (h : k.classifyTerm d e s = .ok (.proof w, s')) :
    ∃ e' s₁ t s₂ ty s₃ u,
      k.core.annotate d e s = .ok (e', s₁) ∧ k.core.infer d e' s₁ = .ok (t, s₂) ∧
      k.core.infer d t s₂ = .ok (ty, s₃) ∧ k.core.whnf d ty s₃ = .ok (.sort u, s') ∧
      condOfLevel k.back u = w ∧ (zeroCond u).isSome := by
  unfold Ctx.classifyTerm at h
  split at h
  · cases h
  · rename_i e' s₁ ha
    split at h
    · cases h
    · rename_i t s₂ hi
      obtain ⟨hs, hw⟩ := Ctx.classifyAnnotated_proof h
      obtain ⟨ty, s₃, u, hi', hw', rfl⟩ := Ctx.sortCond_spec hs hw
      exact ⟨e', s₁, t, s₂, ty, s₃, u, ha, hi, hi', hw', rfl, condOfLevel_ne_never.mp hw⟩

/-- **The kernel's answer is the position's class**: when the runs succeed
with `Sort u` and `u` is zero under some condition, the position's class is
`proof` under that condition. -/
theorem Ctx.classifyTerm_of_runs {k : Ctx} {d : Nat} {e e' t ty : KTerm} {u : KLevel}
    {s s₁ s₂ s₃ s₄ : Ix.Kernel.Cached.CState .anon}
    (ha : k.core.annotate d e s = .ok (e', s₁)) (hi : k.core.infer d e' s₁ = .ok (t, s₂))
    (hi' : k.core.infer d t s₂ = .ok (ty, s₃)) (hw : k.core.whnf d ty s₃ = .ok (.sort u, s₄))
    (hz : (zeroCond u).isSome) :
    k.classifyTerm d e s = .ok (.proof (condOfLevel k.back u), s₄) := by
  unfold Ctx.classifyTerm
  simp only [ha, hi]
  exact Ctx.classifyAnnotated_of_sortCond (Ctx.sortCond_of_runs hi' hw)
    (condOfLevel_ne_never.mpr hz)

/-- **A binder's or let's `proof` class is the kernel's answer**: the same, for
a position whose type is the read term `ty` (the annotation pass gives the
annotated type, whose type inference and reduction give `Sort u`). -/
theorem Ctx.classifyType_proof {k : Ctx} {d : Nat} {ty : KTerm}
    {s s' : Ix.Kernel.Cached.CState .anon} {w : PropWhen}
    (h : k.classifyType d ty s = .ok (.proof w, s')) :
    ∃ ty' s₁ t s₂ u,
      k.core.annotate d ty s = .ok (ty', s₁) ∧ k.core.infer d ty' s₁ = .ok (t, s₂) ∧
      k.core.whnf d t s₂ = .ok (.sort u, s') ∧
      condOfLevel k.back u = w ∧ (zeroCond u).isSome := by
  unfold Ctx.classifyType at h
  split at h
  · cases h
  · rename_i ty' s₁ ha
    obtain ⟨hs, hw⟩ := Ctx.classifyAnnotated_proof h
    obtain ⟨t, s₂, u, hi, hw', rfl⟩ := Ctx.sortCond_spec hs hw
    exact ⟨ty', s₁, t, s₂, u, ha, hi, hw', rfl, condOfLevel_ne_never.mp hw⟩

/-- **The kernel's answer is the binder's class.** -/
theorem Ctx.classifyType_of_runs {k : Ctx} {d : Nat} {ty ty' t : KTerm} {u : KLevel}
    {s s₁ s₂ s₃ : Ix.Kernel.Cached.CState .anon}
    (ha : k.core.annotate d ty s = .ok (ty', s₁)) (hi : k.core.infer d ty' s₁ = .ok (t, s₂))
    (hw : k.core.whnf d t s₂ = .ok (.sort u, s₃)) (hz : (zeroCond u).isSome) :
    k.classifyType d ty s = .ok (.proof (condOfLevel k.back u), s₃) := by
  unfold Ctx.classifyType
  simp only [ha]
  exact Ctx.classifyAnnotated_of_sortCond (Ctx.sortCond_of_runs hi hw)
    (condOfLevel_ne_never.mpr hz)

/-! ## Table-theorem and subject `corrRec` correspondence (`checkReachedTypes`) -/

theorem checkEachId_mem {f : CId → Except String Unit} :
    ∀ {xs : List CId}, checkEachId f xs = .ok () → ∀ c ∈ xs, f c = .ok ()
  | [], _, _, h => by cases h
  | x :: xs, h, c, hmem => by
    simp only [checkEachId, bind, Except.bind] at h
    cases hx : f x with
    | error _ => rw [hx] at h; cases h
    | ok u =>
      cases u
      rw [hx] at h
      rcases List.mem_cons.1 hmem with rfl | htail
      · exact hx
      · exact checkEachId_mem h c htail

/-- `Reading.typeCheck` establishes `corrRec` between `p`'s declaration type,
the kernel's declaration type, and the accepted v5 record's binder data. -/
theorem Reading.typeCheck_corrRec {rd : Reading} {p : Program} {c : CId}
    (h : rd.typeCheck p c = .ok ()) :
    ∃ d info rec b,
      p.decl? c = some d ∧
      rd.info? c = some info ∧
      rd.typeRoot? c = some rec ∧
      corrRec rd.keys info.cv.levelParams rec depthBudget d.type info.cv.type nodeBudget = .ok b := by
  unfold Reading.typeCheck at h
  cases hd : p.decl? c with
  | none => simp [hd] at h
  | some d =>
    cases hi : rd.info? c with
    | none => simp [hd, hi] at h
    | some info =>
      cases hr : rd.typeRoot? c with
      | none => simp [hd, hi, hr] at h
      | some rec =>
        simp only [hd, hi, hr, Except.mapError, bind, Except.bind, pure, Except.pure] at h
        cases hc : corrRec rd.keys info.cv.levelParams rec depthBudget d.type info.cv.type nodeBudget with
        | error _ => simp [hc] at h
        | ok b => exact ⟨d, info, rec, b, rfl, rfl, rfl, hc⟩

/-- `Reading.valueCheck` establishes `corrRec` between `p`'s definition value,
the kernel's definition value, and the accepted v5 record's binder data. -/
theorem Reading.valueCheck_corrRec {rd : Reading} {p : Program} {c : CId} {budget : Nat}
    (h : rd.valueCheck p c budget = .ok ()) :
    ∃ dk ds dl ty v cv kv kk rec b,
      p.decl? c = some (.defn dk ds dl ty v) ∧
      rd.info? c = some (.defn cv kv kk) ∧
      rd.valueRoot? c = some rec ∧
      corrRec rd.keys cv.levelParams rec depthBudget v kv budget = .ok b := by
  unfold Reading.valueCheck at h
  cases hd : p.decl? c with
  | none => simp [hd] at h
  | some d =>
    cases d with
    | defn dk ds dl ty v =>
      cases hi : rd.info? c with
      | none => simp [hd, hi] at h
      | some info =>
        cases info with
        | defn cv kv kk =>
          cases hr : rd.valueRoot? c with
          | none => simp [hd, hi, hr] at h
          | some rec =>
            simp only [hd, hi, hr, Except.mapError, bind, Except.bind, pure, Except.pure] at h
            cases hc : corrRec rd.keys cv.levelParams rec depthBudget v kv budget with
            | error _ => simp [hc] at h
            | ok b => exact ⟨dk, ds, dl, ty, v, cv, kv, kk, rec, b, rfl, rfl, rfl, hc⟩
        | _ => simp [hd, hi] at h
    | _ => simp [hd] at h

/-- `Reading.thmCheck` guarantees `thm` is a safe theorem in `p`, was read with
its proof (not `byStatement`), stands in the kernel's logical environment as a
theorem (not typing tier), and passes `Reading.typeCheck` (`corrRec`). -/
theorem Reading.thmCheck_spec {rd : Reading} {p : Program} {thm : CId}
    (h : rd.thmCheck p thm = .ok ()) :
    ∃ dl ty v cv kv,
      p.decl? thm = some (.defn .thm .safe dl ty v) ∧
      p.byStatement.contains thm = false ∧
      rd.info? thm = some (.defn cv kv .thm) ∧
      rd.typeCheck p thm = .ok () := by
  unfold Reading.thmCheck at h
  cases hd : p.decl? thm with
  | none => simp [hd] at h
  | some d =>
    cases d with
    | defn dk ds dl ty v =>
      cases dk with
      | thm =>
        cases ds with
        | safe =>
          cases hbs : p.byStatement.contains thm with
          | true =>
            simp [hd, hbs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          | false =>
            cases hi : rd.info? thm with
            | none => simp [hd, hbs, hi] at h
            | some info =>
              cases info with
              | defn cv kv kk =>
                cases kk with
                | thm =>
                  simp only [hd, hbs, hi, Bool.false_eq_true, ↓reduceIte] at h
                  exact ⟨dl, ty, v, cv, kv, rfl, rfl, rfl, h⟩
                | _ => simp [hd, hbs, hi] at h
              | _ => simp [hd, hbs, hi] at h
        | _ => simp [hd] at h
      | _ => simp [hd] at h
    | _ => simp [hd] at h

/-- Decomposition of `checkReachedTypes`: every reached/table constant passes
`typeCheck`, every table theorem passes `thmCheck`, and every table subject
passes `checkTableSubjectValue`. -/
theorem checkReachedTypes_spec {rd : Reading} {p : Program} {a : Relevance.Ann}
    (h : checkReachedTypes rd p a = .ok ()) :
    (∀ c ∈ annReached a p.size ++ tableConstants p, rd.typeCheck p c = .ok ()) ∧
    (∀ thm ∈ tableTheorems p, rd.thmCheck p thm = .ok ()) ∧
    (∀ c < p.size, checkTableSubjectValue rd p c = .ok ()) := by
  unfold checkReachedTypes at h
  simp only [bind, Except.bind] at h
  cases h1 : checkEachId (rd.typeCheck p) (annReached a p.size ++ tableConstants p).eraseDups with
  | error _ => rw [h1] at h; cases h
  | ok u =>
    cases u; rw [h1] at h
    cases h2 : checkEachId (rd.thmCheck p) (tableTheorems p).eraseDups with
    | error _ => rw [h2] at h; cases h
    | ok u =>
      cases u; rw [h2] at h
      refine ⟨fun c hc => checkEachId_mem h1 c (List.mem_eraseDups.2 hc),
              fun thm ht => checkEachId_mem h2 thm (List.mem_eraseDups.2 ht),
              fun c hc => checkEachId_mem h c (List.mem_range.2 hc)⟩

/-- Every theorem justifying an `.eqn`, `.csimp`, or `.word` entry in `p.table`
is verified by `Reading.thmCheck` (and hence `corrRec`) when `checkReachedTypes`
accepts. -/
theorem checkReachedTypes_tableThm_checked {rd : Reading} {p : Program} {a : Relevance.Ann}
    (h : checkReachedTypes rd p a = .ok ()) {c thm : CId} (hc : c < p.size)
    (hres : (∃ body, p.table.resolveOf c = some (.eqn thm body)) ∨
            (∃ g us, p.table.resolveOf c = some (.csimp g us thm)) ∨
            (∃ w op, p.table.resolveOf c = some (.word w op thm))) :
    rd.thmCheck p thm = .ok () ∧ rd.typeCheck p thm = .ok () := by
  obtain ⟨_, hthms, _⟩ := checkReachedTypes_spec h
  have hmem : thm ∈ tableTheorems p := by
    unfold tableTheorems
    rw [List.mem_flatMap]
    refine ⟨c, List.mem_range.2 hc, ?_⟩
    rcases hres with ⟨body, hr⟩ | ⟨g, us, hr⟩ | ⟨w, op, hr⟩ <;> simp [hr]
  have hok := hthms thm hmem
  obtain ⟨_, _, _, _, _, _, _, _, hty⟩ := Reading.thmCheck_spec hok
  exact ⟨hok, hty⟩

/-- Every `.case r` entry in `p.table` has both its subject value (`valueCheck`)
and its subject/recursor types (`typeCheck`) verified by `corrRec` when
`checkReachedTypes` accepts. -/
theorem checkReachedTypes_case_checked {rd : Reading} {p : Program} {a : Relevance.Ann}
    (h : checkReachedTypes rd p a = .ok ()) {c r : CId} (hc : c < p.size)
    (hres : p.table.resolveOf c = some (.case r)) :
    rd.valueCheck p c = .ok () ∧ rd.typeCheck p c = .ok () ∧ rd.typeCheck p r = .ok () := by
  obtain ⟨htypes, _, hvals⟩ := checkReachedTypes_spec h
  have hv := hvals c hc
  simp only [checkTableSubjectValue, hres] at hv
  have htc : c ∈ tableConstants p := by
    unfold tableConstants
    rw [List.mem_flatMap]
    exact ⟨c, List.mem_range.2 hc, by simp [hres]⟩
  have htr : r ∈ tableConstants p := by
    unfold tableConstants
    rw [List.mem_flatMap]
    exact ⟨c, List.mem_range.2 hc, by simp [hres]⟩
  exact ⟨hv, htypes c (List.mem_append_right _ htc), htypes r (List.mem_append_right _ htr)⟩

/-! ## Maximal-λ-run `imax` sort equivalence (`Annotate.lean:32-38`, `S1-10`)

Discharges the documented maximal-λ-run optimization in `Annotate.lean`:
because `Π x : A, B` has inferred sort `Sort (imax u₁ u₂)` (`Infer.forallE`)
and `zeroCond (imax u₁ u₂) = zeroCond u₂`, every λ in a maximal run of λs has
the exact same zero condition as the run's innermost body's type's sort. -/

/-- `zeroCond` of an `imax` depends only on its right operand. -/
theorem zeroCond_imax (u₁ u₂ : KLevel) : zeroCond (.imax u₁ u₂) = zeroCond u₂ := rfl

/-- `condOfLevel` of an `imax` depends only on its right operand. -/
theorem condOfLevel_imax (back : Nat → Nat) (u₁ u₂ : KLevel) :
    condOfLevel back (.imax u₁ u₂) = condOfLevel back u₂ := rfl

/-- Semantic exactness of `zeroCond` with respect to `Ix.Kernel.Level.eval`:
a kernel level evaluates to `0` under `φ` if and only if `zeroCond` returns
`some ps` and every parameter in `ps` evaluates to `0` under `φ`. -/
theorem zeroCond_eval_iff (u : KLevel) (φ : Nat → Nat) :
    Ix.Kernel.Level.eval φ u = 0 ↔ ∃ ps, zeroCond u = some ps ∧ ∀ i ∈ ps, φ i = 0 := by
  induction u with
  | zero =>
    simp [Ix.Kernel.Level.eval, zeroCond]
  | succ l _ =>
    simp [Ix.Kernel.Level.eval, zeroCond]
  | param i =>
    simp [Ix.Kernel.Level.eval, zeroCond]
  | max a b iha ihb =>
    simp only [Ix.Kernel.Level.eval, zeroCond, Nat.max_eq_zero_iff, iha, ihb]
    cases ha : zeroCond a with
    | none => simp
    | some xs =>
      cases hb : zeroCond b with
      | none => simp
      | some ys =>
        simp only [Option.some.injEq, exists_eq_left']
        constructor
        · rintro ⟨h1, h2⟩ i hi
          rcases List.mem_append.mp hi with hia | hib
          · exact h1 i hia
          · exact h2 i hib
        · intro h
          exact ⟨fun i hi => h i (List.mem_append_left _ hi),
                 fun i hi => h i (List.mem_append_right _ hi)⟩
  | imax a b _ ihb =>
    simp only [Ix.Kernel.Level.eval, zeroCond_imax, ← ihb]
    by_cases hb : Ix.Kernel.Level.eval φ b = 0
    · simp [hb]
    · simp [hb]

/-- `condOfLevel` evaluated at concrete universe levels `ls` agrees with
`Ix.Kernel.Level.eval` under the pullback assignment `fun i => ls.getD (back i) 0`. -/
theorem condOfLevel_holds_iff (back : Nat → Nat) (u : KLevel) (ls : Levels) :
    (condOfLevel back u).holds ls = true ↔
      Ix.Kernel.Level.eval (fun i => ls.getD (back i) 0) u = 0 := by
  rw [zeroCond_eval_iff]
  unfold condOfLevel
  cases hz : zeroCond u with
  | none =>
    simp [PropWhen.holds]
  | some ps =>
    simp only [PropWhen.holds, List.all_eq_true, beq_iff_eq, Option.some.injEq, exists_eq_left']
    constructor
    · intro h i hi
      exact h (back i) (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨i, hi, rfl⟩))
    · intro h q hq
      rcases List.mem_map.mp (List.mem_eraseDups.mp hq) with ⟨i, hi, rfl⟩
      exact h i hi

/-- `condOfLevel` evaluated at a universe profile `prof` agrees with
`Ix.Kernel.Level.eval` under the pullback indicator assignment. -/
theorem condOfLevel_holdsP_iff (back : Nat → Nat) (u : KLevel) (prof : Profile) :
    (condOfLevel back u).holdsP prof = true ↔
      Ix.Kernel.Level.eval (fun i => if prof.getD (back i) true then 0 else 1) u = 0 := by
  rw [zeroCond_eval_iff]
  unfold condOfLevel
  cases hz : zeroCond u with
  | none =>
    simp [PropWhen.holdsP]
  | some ps =>
    simp only [PropWhen.holdsP, List.all_eq_true, Option.some.injEq, exists_eq_left']
    constructor
    · intro h i hi
      have hbi := h (back i) (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨i, hi, rfl⟩))
      simp only [hbi, ↓reduceIte]
    · intro h q hq
      rcases List.mem_map.mp (List.mem_eraseDups.mp hq) with ⟨i, hi, rfl⟩
      have hi0 := h i hi
      cases hp : prof.getD (back i) true with
      | false =>
        simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.one_ne_zero] at hi0
      | true => rfl

/-- Two kernel levels with the same zero-set induce identical `PropWhen`
decisions at every concrete level list and every universe profile. -/
theorem condOfLevel_holds_eq_of_eval_zero_iff {back : Nat → Nat} {u₁ u₂ : KLevel}
    (h : ∀ φ, Ix.Kernel.Level.eval φ u₁ = 0 ↔ Ix.Kernel.Level.eval φ u₂ = 0) :
    (∀ ls, (condOfLevel back u₁).holds ls = (condOfLevel back u₂).holds ls) ∧
    (∀ prof, (condOfLevel back u₁).holdsP prof = (condOfLevel back u₂).holdsP prof) := by
  constructor
  · intro ls
    apply Bool.eq_iff_iff.mpr
    rw [condOfLevel_holds_iff, condOfLevel_holds_iff]
    exact h _
  · intro prof
    apply Bool.eq_iff_iff.mpr
    rw [condOfLevel_holdsP_iff, condOfLevel_holdsP_iff]
    exact h _

private theorem red_sort_eq_aux {env : Ix.Kernel.Env .anon} {d : Nat} {e₁ e₂ : KTerm}
    (h : Ix.Kernel.Rules.Red env d e₁ e₂) : ∀ {u : KLevel}, e₁ = .sort u → e₂ = .sort u := by
  apply @Ix.Kernel.Rules.Red.rec .anon env
    (motive_1 := fun _ e₁ e₂ _ => ∀ {u : KLevel}, e₁ = .sort u → e₂ = .sort u)
    (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ => True)
    (motive_7 := fun _ _ _ _ _ _ _ _ => True)
  all_goals first
    | exact h
    | (intros; trivial)
    | (intro _ _ _ heq; exact heq)
    | (intro _ _ _ _ _ _ ih1 ih2 _ heq; exact ih2 (ih1 heq))
    | (intro _ _ _ hd _ heq; subst heq; simp [Ix.Kernel.unfoldDefinition, Ix.Kernel.Expr.getAppFn] at hd)
    | (intro _ _ _ _ heq; simp [Ix.Kernel.strLitToConstructor] at heq)
    | (intros; rename_i heq; cases heq; done)
    | (intros; rename_i heq; subst heq; simp [Ix.Kernel.Expr.getAppFn] at *; done)
    | (intros; rename_i heq; subst heq; simp [Ix.Kernel.Rules.isSortOrPi] at *; done)
    | (intros; rename_i heq; subst heq
       cases ‹Ix.Kernel.Rules.Infer env Ix.Kernel.Rules.Grade.io _ (Ix.Kernel.Expr.sort _) _›
       rename_i ih
       have htm := ih rfl
       subst htm
       simp [Ix.Kernel.Expr.getAppFn] at *)

/-- Sort rigidity of `Ix.Kernel.Rules.Red`: a `.sort u` reduces only to itself. -/
theorem red_sort_eq {env : Ix.Kernel.Env .anon} {d : Nat} {u : KLevel} {e : KTerm}
    (h : Ix.Kernel.Rules.Red env d (.sort u) e) : e = .sort u :=
  red_sort_eq_aux h rfl

/-- Single-binder Π-sort `zeroCond` equivalence: if `∀ x : A, B` infers a type
reducing to `Sort u`, then opening the binder yields a body whose inferred type
reduces to `Sort v` with `zeroCond u = zeroCond v` and
`condOfLevel back u = condOfLevel back v`. -/
theorem infer_forallE_sort_zeroCond_eq {env : Ix.Kernel.Env .anon} {g : Ix.Kernel.Rules.Grade}
    {d : Nat} {A B sT : KTerm} {mb : Ix.Kernel.BinderMeta} {u : KLevel} (back : Nat → Nat)
    (hT : Ix.Kernel.Rules.Infer env g d (.forallE A B mb) sT)
    (hrT : Ix.Kernel.Rules.Red env d sT (.sort u)) :
    ∃ bs u₁ v,
      u = .imax u₁ v ∧
      Ix.Kernel.Rules.Infer env g (d + 1) (B.instantiate1 (.fvar d A)) bs ∧
      Ix.Kernel.Rules.Red env (d + 1) bs (.sort v) ∧
      zeroCond u = zeroCond v ∧
      condOfLevel back u = condOfLevel back v := by
  cases hT with
  | forallE _ _ hB hrB _ =>
    have hsort : Ix.Kernel.Expr.sort (md := .anon) u = Ix.Kernel.Expr.sort (.imax _ _) :=
      red_sort_eq hrT
    cases hsort
    exact ⟨_, _, _, rfl, hB, hrB, zeroCond_imax _ _, condOfLevel_imax back _ _⟩

/-- `PiTele d T d' B` relates a Π-telescope `T = ∀ x₁ : A₁, ..., ∀ xₙ : Aₙ, B`
at depth `d` to its innermost body `B` opened at depth `d' = d + n` by
repeatedly instantiating each binder with `.fvar k A` (matching `Infer.forallE`
and `Ctx.openLams`). -/
inductive PiTele : Nat → KTerm → Nat → KTerm → Prop where
  | refl {d : Nat} {B : KTerm} : PiTele d B d B
  | step {d d' : Nat} {A B C : KTerm} {mb : Ix.Kernel.BinderMeta} :
      PiTele (d + 1) (B.instantiate1 (.fvar d A)) d' C →
      PiTele d (.forallE A B mb) d' C

/-- **Maximal-λ-run `imax` sort equivalence (`Annotate.lean:32-38`)**:
if a Π-telescope `∀ x₁ : A₁, ..., ∀ xₙ : Aₙ, B` at depth `d` has inferred sort
reducing to `Sort u`, then its opened innermost body `B` at depth `d'` has
inferred sort reducing to `Sort v` with the exact same `zeroCond` and
`condOfLevel back` (`zeroCond u = zeroCond v` and
`condOfLevel back u = condOfLevel back v`). -/
theorem infer_pi_sort_zeroCond_eq {env : Ix.Kernel.Env .anon} {g : Ix.Kernel.Rules.Grade}
    {d d' : Nat} {T B sT : KTerm} {u : KLevel} (back : Nat → Nat)
    (htele : PiTele d T d' B)
    (hT : Ix.Kernel.Rules.Infer env g d T sT)
    (hrT : Ix.Kernel.Rules.Red env d sT (.sort u)) :
    ∃ sB v,
      Ix.Kernel.Rules.Infer env g d' B sB ∧
      Ix.Kernel.Rules.Red env d' sB (.sort v) ∧
      zeroCond u = zeroCond v ∧
      condOfLevel back u = condOfLevel back v := by
  induction htele generalizing sT u with
  | refl =>
    exact ⟨sT, u, hT, hrT, rfl, rfl⟩
  | step hrest ih =>
    obtain ⟨bs, _, v₀, _, hB, hrB, hzc, hcl⟩ := infer_forallE_sort_zeroCond_eq back hT hrT
    obtain ⟨sB, v, hB', hrB', hzc', hcl'⟩ := ih hB hrB
    exact ⟨sB, v, hB', hrB', hzc.trans hzc', hcl.trans hcl'⟩

/-- `Ctx.openLams` peels a maximal run of leading λs: the returned depth is at
least `d` and the returned innermost body is not a `.lam`. -/
theorem Ctx.openLams_not_lam {k : Ctx} :
    ∀ {fuel d d' : Nat} {e inner : KTerm} {s s' : Ix.Kernel.Cached.CState .anon},
      k.openLams fuel d e s = .ok ((d', inner), s') →
      d ≤ d' ∧ ∀ ty body mb, inner ≠ .lam ty body mb
  | 0, _, _, _, _, _, _, h => by
    simp [Ctx.openLams, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, Except.map] at h
  | fuel + 1, d, d', e, inner, s, s', h => by
    cases e with
    | lam kty kbody mb =>
      simp only [Ctx.openLams, Ctx.annotate, kcall, bind, StateT.bind, Except.bind] at h
      cases ha : k.core.annotate d kty s with
      | error _ => simp [ha] at h
      | ok p =>
        obtain ⟨kty', s₁⟩ := p
        simp only [ha] at h
        obtain ⟨hle, hnot⟩ := Ctx.openLams_not_lam h
        exact ⟨Nat.le_trans (Nat.le_succ d) hle, hnot⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _
    | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp only [Ctx.openLams, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, _⟩ := h
      exact ⟨Nat.le_refl _, fun _ _ _ heq => by cases heq⟩

/-! ## Memo-order & `checkCanonical` independence (`Annotate.lean:63-65`, `S1-10`)

Discharges the memo-state dependence caveat in `Annotate.lean:63-65`:
1. Under any memo-preserving soundness contract `CoreSound env core Inv AnnotOk`
   (instantiated in `IxCCGrounding`/`IxCCCorrect` by `Ix.Kernel.Cached.ssimC`
   and `Ix.Kernel.Rules.inferTypeCore_bridge` / `whnf_bridge`), every accepting
   call to `Ctx.sortCond`, `Ctx.classifyType`, `Ctx.classifyTerm`, or
   `Ctx.propWhenOf` from ANY valid memo state `s` produces a memo-state-independent
   `Ix.Kernel.Rules.Infer`/`Red` derivation witness, and any two memo states
   producing semantically equivalent sorts agree on every `PropWhen.holds` /
   `PropWhen.holdsP` decision.
2. Downstream, `Relevance.check` and `Relevance.checkCanonical` take only
   `(p', ann)` (never `CState`), so `WellAnnotated` soundness depends strictly on
   the returned `Ann`, independent of the memo state or query order that produced it. -/

/-- Soundness contract for a cached kernel core `core` over `env` with memo
invariant `Inv`: from ANY memo state `s` satisfying `Inv s`, accepting calls to
`annotate`, `infer`, and `whnf` on well-scoped terms preserve `Inv` and
`wscopedB` and yield memo-state-independent `Ix.Kernel.Rules.Infer` / `Red`
derivations. -/
structure CoreSound (env : Ix.Kernel.Env .anon) (core : Ix.Kernel.Cached.CoreFnsI .anon)
    (Inv : Ix.Kernel.Cached.CState .anon → Prop)
    (AnnotOk : Nat → KTerm → KTerm → Prop := fun _ _ _ => True) : Prop where
  empty_inv : Inv {}
  annotate_sound : ∀ d e s e' s',
    Inv s → e.wscopedB d = true → core.annotate d e s = .ok (e', s') →
    Inv s' ∧ e'.wscopedB d = true ∧ AnnotOk d e e'
  infer_sound : ∀ d e s t s',
    Inv s → e.wscopedB d = true → core.infer d e s = .ok (t, s') →
    Inv s' ∧ t.wscopedB d = true ∧ Ix.Kernel.Rules.Infer env .full d e t
  whnf_sound : ∀ d e s w s',
    Inv s → e.wscopedB d = true → core.whnf d e s = .ok (w, s') →
    Inv s' ∧ w.wscopedB d = true ∧ Ix.Kernel.Rules.Red env d e w

/-- `Ctx.sortCond` preserves `Inv` on every branch, including the empty-memo
fallback on kernel errors. -/
theorem Ctx.sortCond_preserves_inv {env : Ix.Kernel.Env .anon} {k : Ctx}
    {Inv : Ix.Kernel.Cached.CState .anon → Prop} {AnnotOk : Nat → KTerm → KTerm → Prop}
    (hsound : CoreSound env k.core Inv AnnotOk)
    {d : Nat} {ty : KTerm} {s s' : Ix.Kernel.Cached.CState .anon} {w : PropWhen}
    (hs : Inv s) (hty : ty.wscopedB d = true)
    (h : k.sortCond d ty s = .ok (w, s')) : Inv s' := by
  unfold Ctx.sortCond at h
  cases hi : k.core.infer d ty s with
  | error _ =>
    simp only [hi, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact hsound.empty_inv
  | ok p =>
    obtain ⟨t, s₁⟩ := p
    simp only [hi] at h
    obtain ⟨hs₁, ht, _⟩ := hsound.infer_sound d ty s t s₁ hs hty hi
    cases hw : k.core.whnf d t s₁ with
    | error _ =>
      simp only [hw, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact hsound.empty_inv
    | ok q =>
      obtain ⟨r, s₂⟩ := q
      obtain ⟨hs₂, _, _⟩ := hsound.whnf_sound d t s₁ r s₂ hs₁ ht hw
      cases r <;> (simp only [hw, Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hs₂)

/-- **Memo-state independence of `Ctx.sortCond`**: whenever `k.sortCond d ty s`
returns a non-`never` condition `w` from ANY valid memo state `s`, `s'` preserves
`Inv` and `ty` has a memo-state-independent `Infer`/`Red` derivation to `Sort u`
with `condOfLevel k.back u = w`. -/
theorem Ctx.sortCond_memo_independent {env : Ix.Kernel.Env .anon} {k : Ctx}
    {Inv : Ix.Kernel.Cached.CState .anon → Prop} {AnnotOk : Nat → KTerm → KTerm → Prop}
    (hsound : CoreSound env k.core Inv AnnotOk)
    {d : Nat} {ty : KTerm} {s s' : Ix.Kernel.Cached.CState .anon} {w : PropWhen}
    (hs : Inv s) (hty : ty.wscopedB d = true)
    (h : k.sortCond d ty s = .ok (w, s')) (hw : w ≠ .never) :
    Inv s' ∧ ∃ t u,
      Ix.Kernel.Rules.Infer env .full d ty t ∧
      Ix.Kernel.Rules.Red env d t (.sort u) ∧
      condOfLevel k.back u = w ∧
      (zeroCond u).isSome = true := by
  obtain ⟨t, s₁, u, hi, hr, hcond⟩ := Ctx.sortCond_spec h hw
  obtain ⟨hs₁, ht, hinfer⟩ := hsound.infer_sound d ty s t s₁ hs hty hi
  obtain ⟨hs', _, hred⟩ := hsound.whnf_sound d t s₁ (.sort u) s' hs₁ ht hr
  exact ⟨hs', t, u, hinfer, hred, hcond, condOfLevel_ne_never.mp (hcond.symm ▸ hw)⟩

/-- **Memo-state independence of `Ctx.classifyType`**: whenever `k.classifyType`
returns `.proof w` from ANY valid memo state `s`, `s'` preserves `Inv` and there
is a memo-state-independent `AnnotOk` / `Infer` / `Red` witness for `w`. -/
theorem Ctx.classifyType_proof_memo_independent {env : Ix.Kernel.Env .anon} {k : Ctx}
    {Inv : Ix.Kernel.Cached.CState .anon → Prop} {AnnotOk : Nat → KTerm → KTerm → Prop}
    (hsound : CoreSound env k.core Inv AnnotOk)
    {d : Nat} {ty : KTerm} {s s' : Ix.Kernel.Cached.CState .anon} {w : PropWhen}
    (hs : Inv s) (hty : ty.wscopedB d = true)
    (h : k.classifyType d ty s = .ok (.proof w, s')) :
    Inv s' ∧ ∃ ty' t u,
      AnnotOk d ty ty' ∧
      Ix.Kernel.Rules.Infer env .full d ty' t ∧
      Ix.Kernel.Rules.Red env d t (.sort u) ∧
      condOfLevel k.back u = w ∧
      (zeroCond u).isSome = true := by
  obtain ⟨ty', s₁, t, s₂, u, ha, hi, hr, hcond, hz⟩ := Ctx.classifyType_proof h
  obtain ⟨hs₁, hty', haok⟩ := hsound.annotate_sound d ty s ty' s₁ hs hty ha
  obtain ⟨hs₂, ht, hinfer⟩ := hsound.infer_sound d ty' s₁ t s₂ hs₁ hty' hi
  obtain ⟨hs', _, hred⟩ := hsound.whnf_sound d t s₂ (.sort u) s' hs₂ ht hr
  exact ⟨hs', ty', t, u, haok, hinfer, hred, hcond, hz⟩

/-- **Memo-state independence of `Ctx.classifyTerm`**: whenever `k.classifyTerm`
returns `.proof w` from ANY valid memo state `s`, `s'` preserves `Inv` and there
is a memo-state-independent `AnnotOk` / `Infer` / `Red` witness for `w`. -/
theorem Ctx.classifyTerm_proof_memo_independent {env : Ix.Kernel.Env .anon} {k : Ctx}
    {Inv : Ix.Kernel.Cached.CState .anon → Prop} {AnnotOk : Nat → KTerm → KTerm → Prop}
    (hsound : CoreSound env k.core Inv AnnotOk)
    {d : Nat} {e : KTerm} {s s' : Ix.Kernel.Cached.CState .anon} {w : PropWhen}
    (hs : Inv s) (he : e.wscopedB d = true)
    (h : k.classifyTerm d e s = .ok (.proof w, s')) :
    Inv s' ∧ ∃ e' t ty u,
      AnnotOk d e e' ∧
      Ix.Kernel.Rules.Infer env .full d e' t ∧
      Ix.Kernel.Rules.Infer env .full d t ty ∧
      Ix.Kernel.Rules.Red env d ty (.sort u) ∧
      condOfLevel k.back u = w ∧
      (zeroCond u).isSome = true := by
  obtain ⟨e', s₁, t, s₂, ty, s₃, u, ha, hi1, hi2, hr, hcond, hz⟩ := Ctx.classifyTerm_proof h
  obtain ⟨hs₁, he', haok⟩ := hsound.annotate_sound d e s e' s₁ hs he ha
  obtain ⟨hs₂, ht, hinfer1⟩ := hsound.infer_sound d e' s₁ t s₂ hs₁ he' hi1
  obtain ⟨hs₃, hty, hinfer2⟩ := hsound.infer_sound d t s₂ ty s₃ hs₂ ht hi2
  obtain ⟨hs', _, hred⟩ := hsound.whnf_sound d ty s₃ (.sort u) s' hs₃ hty hr
  exact ⟨hs', e', t, ty, u, haok, hinfer1, hinfer2, hred, hcond, hz⟩

/-- Decomposition of `Ctx.propWhenOf`: an accepting run comes from annotation,
two inferences, and weak-head reduction to `Sort u`. -/
theorem Ctx.propWhenOf_spec {k : Ctx} {d : Nat} {body : KTerm}
    {s s' : Ix.Kernel.Cached.CState .anon} {w : PropWhen}
    (h : k.propWhenOf d body s = .ok (w, s')) :
    ∃ b' s₁ bty s₂ st s₃ u,
      k.core.annotate d body s = .ok (b', s₁) ∧
      k.core.infer d b' s₁ = .ok (bty, s₂) ∧
      k.core.infer d bty s₂ = .ok (st, s₃) ∧
      k.core.whnf d st s₃ = .ok (.sort u, s') ∧
      condOfLevel k.back u = w := by
  unfold Ctx.propWhenOf at h
  simp only [Ctx.annotate, kcall, bind, StateT.bind, Except.bind] at h
  cases ha : k.core.annotate d body s with
  | error _ => simp [ha] at h
  | ok p1 =>
    obtain ⟨b', s₁⟩ := p1
    simp only [ha] at h
    cases hi1 : k.core.infer d b' s₁ with
    | error _ => simp [hi1] at h
    | ok p2 =>
      obtain ⟨bty, s₂⟩ := p2
      simp only [hi1] at h
      cases hi2 : k.core.infer d bty s₂ with
      | error _ => simp [hi2] at h
      | ok p3 =>
        obtain ⟨st, s₃⟩ := p3
        simp only [hi2] at h
        cases hw : k.core.whnf d st s₃ with
        | error _ => simp [hw] at h
        | ok p4 =>
          obtain ⟨r, s₄⟩ := p4
          cases r with
          | sort u =>
            simp only [hw, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨b', s₁, bty, s₂, st, s₃, u, rfl, hi1, hi2, hw, rfl⟩
          | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _
          | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
            simp [hw, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, Except.map] at h

/-- **Memo-state independence of `Ctx.propWhenOf`**: whenever `k.propWhenOf`
accepts from ANY valid memo state `s`, `s'` preserves `Inv` and yields a
memo-state-independent `AnnotOk` / `Infer` / `Red` witness for `w`. -/
theorem Ctx.propWhenOf_memo_independent {env : Ix.Kernel.Env .anon} {k : Ctx}
    {Inv : Ix.Kernel.Cached.CState .anon → Prop} {AnnotOk : Nat → KTerm → KTerm → Prop}
    (hsound : CoreSound env k.core Inv AnnotOk)
    {d : Nat} {body : KTerm} {s s' : Ix.Kernel.Cached.CState .anon} {w : PropWhen}
    (hs : Inv s) (hbody : body.wscopedB d = true)
    (h : k.propWhenOf d body s = .ok (w, s')) :
    Inv s' ∧ ∃ b' bty st u,
      AnnotOk d body b' ∧
      Ix.Kernel.Rules.Infer env .full d b' bty ∧
      Ix.Kernel.Rules.Infer env .full d bty st ∧
      Ix.Kernel.Rules.Red env d st (.sort u) ∧
      condOfLevel k.back u = w := by
  obtain ⟨b', s₁, bty, s₂, st, s₃, u, ha, hi1, hi2, hr, hcond⟩ := Ctx.propWhenOf_spec h
  obtain ⟨hs₁, hb', haok⟩ := hsound.annotate_sound d body s b' s₁ hs hbody ha
  obtain ⟨hs₂, hbty, hinfer1⟩ := hsound.infer_sound d b' s₁ bty s₂ hs₁ hb' hi1
  obtain ⟨hs₃, hst, hinfer2⟩ := hsound.infer_sound d bty s₂ st s₃ hs₂ hbty hi2
  obtain ⟨hs', _, hred⟩ := hsound.whnf_sound d st s₃ (.sort u) s' hs₃ hst hr
  exact ⟨hs', b', bty, st, u, haok, hinfer1, hinfer2, hred, hcond⟩

/-- **Memo-order semantic agreement of `Ctx.sortCond`**: if two runs from ANY
two valid memo states `s₁` and `s₂` both produce non-`never` conditions `w₁`
and `w₂`, and inferred sorts of `ty` in `env` have identical zero-sets (as
guaranteed by soundness in any model of `env`), then `w₁` and `w₂` decide
identically at every concrete level list and every universe profile. -/
theorem Ctx.sortCond_memo_agree {env : Ix.Kernel.Env .anon} {k : Ctx}
    {Inv : Ix.Kernel.Cached.CState .anon → Prop} {AnnotOk : Nat → KTerm → KTerm → Prop}
    (hsound : CoreSound env k.core Inv AnnotOk)
    {d : Nat} {ty : KTerm} {s₁ s₁' s₂ s₂' : Ix.Kernel.Cached.CState .anon} {w₁ w₂ : PropWhen}
    (hs₁ : Inv s₁) (hs₂ : Inv s₂) (hty : ty.wscopedB d = true)
    (h₁ : k.sortCond d ty s₁ = .ok (w₁, s₁')) (hw₁ : w₁ ≠ .never)
    (h₂ : k.sortCond d ty s₂ = .ok (w₂, s₂')) (hw₂ : w₂ ≠ .never)
    (huniq : ∀ t₁ t₂ u₁ u₂,
      Ix.Kernel.Rules.Infer env .full d ty t₁ → Ix.Kernel.Rules.Red env d t₁ (.sort u₁) →
      Ix.Kernel.Rules.Infer env .full d ty t₂ → Ix.Kernel.Rules.Red env d t₂ (.sort u₂) →
      ∀ φ, Ix.Kernel.Level.eval φ u₁ = 0 ↔ Ix.Kernel.Level.eval φ u₂ = 0) :
    (∀ ls, w₁.holds ls = w₂.holds ls) ∧ (∀ prof, w₁.holdsP prof = w₂.holdsP prof) := by
  obtain ⟨_, t₁, u₁, hi₁, hr₁, hc₁, _⟩ := Ctx.sortCond_memo_independent hsound hs₁ hty h₁ hw₁
  obtain ⟨_, t₂, u₂, hi₂, hr₂, hc₂, _⟩ := Ctx.sortCond_memo_independent hsound hs₂ hty h₂ hw₂
  rw [← hc₁, ← hc₂]
  exact condOfLevel_holds_eq_of_eval_zero_iff (huniq t₁ t₂ u₁ u₂ hi₁ hr₁ hi₂ hr₂)

/-- **Memo-order semantic agreement of `Ctx.classifyTerm`**: if two runs from ANY
two valid memo states `s₁` and `s₂` both classify `e` as proofs `w₁` and `w₂`,
and the inferred sorts of any two `AnnotOk` readings of `e` have identical
zero-sets, then `w₁` and `w₂` decide identically at every concrete level list
and every universe profile. -/
theorem Ctx.classifyTerm_proof_memo_agree {env : Ix.Kernel.Env .anon} {k : Ctx}
    {Inv : Ix.Kernel.Cached.CState .anon → Prop} {AnnotOk : Nat → KTerm → KTerm → Prop}
    (hsound : CoreSound env k.core Inv AnnotOk)
    {d : Nat} {e : KTerm} {s₁ s₁' s₂ s₂' : Ix.Kernel.Cached.CState .anon} {w₁ w₂ : PropWhen}
    (hs₁ : Inv s₁) (hs₂ : Inv s₂) (he : e.wscopedB d = true)
    (h₁ : k.classifyTerm d e s₁ = .ok (.proof w₁, s₁'))
    (h₂ : k.classifyTerm d e s₂ = .ok (.proof w₂, s₂'))
    (huniq : ∀ e₁' e₂' t₁ t₂ ty₁ ty₂ u₁ u₂,
      AnnotOk d e e₁' → AnnotOk d e e₂' →
      Ix.Kernel.Rules.Infer env .full d e₁' t₁ → Ix.Kernel.Rules.Infer env .full d t₁ ty₁ →
      Ix.Kernel.Rules.Red env d ty₁ (.sort u₁) →
      Ix.Kernel.Rules.Infer env .full d e₂' t₂ → Ix.Kernel.Rules.Infer env .full d t₂ ty₂ →
      Ix.Kernel.Rules.Red env d ty₂ (.sort u₂) →
      ∀ φ, Ix.Kernel.Level.eval φ u₁ = 0 ↔ Ix.Kernel.Level.eval φ u₂ = 0) :
    (∀ ls, w₁.holds ls = w₂.holds ls) ∧ (∀ prof, w₁.holdsP prof = w₂.holdsP prof) := by
  obtain ⟨_, e₁', t₁, ty₁, u₁, ha₁, hi₁, hi₁', hr₁, hc₁, _⟩ :=
    Ctx.classifyTerm_proof_memo_independent hsound hs₁ he h₁
  obtain ⟨_, e₂', t₂, ty₂, u₂, ha₂, hi₂, hi₂', hr₂, hc₂, _⟩ :=
    Ctx.classifyTerm_proof_memo_independent hsound hs₂ he h₂
  rw [← hc₁, ← hc₂]
  exact condOfLevel_holds_eq_of_eval_zero_iff
    (huniq e₁' e₂' t₁ t₂ ty₁ ty₂ u₁ u₂ ha₁ ha₂ hi₁ hi₁' hr₁ hi₂ hi₂' hr₂)

/-- **`Relevance.check` and `checkCanonical` soundness depend only on `Ann`**,
never on the `CState` memo state or query order from which `annotateRun`
produced `ann`: any `ann` (regardless of initial/final memo states `s₀`, `s₁`)
accepted by `Relevance.check p' ann = .ok ch` satisfies
`Relevance.Proof.WellAnnotated p' ann ch`, and `Relevance.checkCanonical p' ann ch`
is a pure function of `(p', ann, ch)`. -/
theorem checkCanonical_memo_independent {p' : Program} {ann : Relevance.Ann}
    {ch : Relevance.Checked}
    (hchk : Relevance.check p' ann = .ok ch)
    (_hcanon : Relevance.checkCanonical p' ann ch = []) :
    Relevance.Proof.WellAnnotated p' ann ch :=
  Relevance.Proof.check_sound hchk

/-- End-to-end memo-independent soundness of `Kernel.annotateChecked`:
an accepted annotation satisfies `checkReachedTypes_spec` (every reached/table
constant passes `typeCheck`, every table theorem passes `thmCheck`, every
`.case`/`.eqn` subject passes `valueCheck`), and whenever the installed program
`p'` passes `Relevance.check p' ann = .ok ch` and
`Relevance.checkCanonical p' ann ch = []`, it satisfies
`Relevance.Proof.WellAnnotated p' ann ch`. -/
theorem annotateChecked_sound {k : Kernel} {p : Program} {ann : Relevance.Ann}
    (h : k.annotateChecked p = .ok ann) :
    (∀ c ∈ annReached ann p.size ++ tableConstants p, k.rd.typeCheck p c = .ok ()) ∧
    (∀ thm ∈ tableTheorems p, k.rd.thmCheck p thm = .ok ()) ∧
    (∀ c < p.size, checkTableSubjectValue k.rd p c = .ok ()) ∧
    (∀ (p' : Program) (ch : Relevance.Checked),
      Relevance.check p' ann = .ok ch →
      Relevance.checkCanonical p' ann ch = [] →
      Relevance.Proof.WellAnnotated p' ann ch) := by
  unfold Kernel.annotateChecked at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hann : annotate k.fe k.rd p with
  | error _ => simp [hann] at h
  | ok a =>
    simp only [hann] at h
    cases hcr : checkReachedTypes k.rd p a with
    | error _ => simp [hcr] at h
    | ok u =>
      cases u
      simp only [hcr, Except.ok.injEq] at h
      subst h
      obtain ⟨ht, hth, hv⟩ := checkReachedTypes_spec hcr
      exact ⟨ht, hth, hv, fun _ _ hchk hcan => checkCanonical_memo_independent hchk hcan⟩

/-! ## N5 `resourceModeCheck` specification (`Accept.lean:471-504`, `S1-10`) -/

/-- The `IxCK.Resource.Subject` constructed by `resourceModeCheck` from an
accepted closure `acc` (definitionally identical to `Accept.lean:476-486`). -/
def resourceSubject (acc : Accepted) : IxCK.Resource.Subject :=
  let constMap : Std.HashMap KAddr KConstant :=
    acc.constants.foldl (fun m (a, c) => m.insert a c) {}
  let blobMap : Std.HashMap KAddr ByteArray :=
    acc.blobs.foldl (fun m (a, b) => m.insert a b) {}
  let logicalSeeds := (Ix.Kernel.Admission.partitionTier acc.constants).1.map (·.1)
  { table := acc.table
    store := (constMap[·]?)
    blob := (blobMap[·]?)
    seeds := logicalSeeds }

private theorem forIn_except_list_ok {α ε : Type} (f : α → Except ε Unit) :
    ∀ (xs : List α),
      (forIn (m := Except ε) xs PUnit.unit fun x _ =>
        Except.bind (f x) fun _ => pure (ForInStep.yield PUnit.unit)) = .ok () →
      ∀ x ∈ xs, f x = .ok ()
  | [], _, _, hmem => by cases hmem
  | x₀ :: rest, h, x, hmem => by
    rw [List.forIn_cons] at h
    cases hf : f x₀ with
    | error _ =>
      rw [hf] at h
      simp [bind, Except.bind] at h
    | ok u =>
      cases u
      rw [hf] at h
      simp only [pure, Except.pure, bind, Except.bind] at h
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact hf
      · exact forIn_except_list_ok f rest h x htail

/-- **Strong specification of `resourceModeCheck` (Finding 45 Fixes 1–3)**:
if `resourceModeCheck acc = .ok ()`, then:
(a) every decoded constant record `(a, c) ∈ acc.constants` satisfies
    `IxCK.Resource.recordWellFormed a c = .ok ()`,
(b) every Tier-2 (`partial`/`unsafe`) record satisfies `IxCK.Resource.recordDefault c = .ok true`
    (no non-default modes or `DefAsserts`),
(c) `IxCK.Resource.checkDefAssertsPlacement (resourceSubject acc)` succeeded, and
(d) `IxCK.Resource.check modeCheckLimits acc.env (resourceSubject acc)` unconditionally accepted
    across the full logical closure (never skipping `rolesDisjointOk` or `readProg`). -/
theorem resourceModeCheck_spec_strong {acc : Accepted}
    (h : resourceModeCheck acc = .ok ()) :
    (∀ a c, (a, c) ∈ acc.constants → IxCK.Resource.recordWellFormed a c = .ok ()) ∧
    (∀ t ∈ (Ix.Kernel.Admission.partitionTier acc.constants).2.toList,
      IxCK.Resource.recordDefault t.2.2 = .ok true) ∧
    (∃ hasAsserts, IxCK.Resource.checkDefAssertsPlacement (resourceSubject acc) = .ok hasAsserts) ∧
    ∃ n fp,
      IxCK.Resource.check modeCheckLimits acc.env (resourceSubject acc) = .accept n fp := by
  unfold resourceModeCheck resourceModeCheckCore at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i u hloop
    cases u
    have hwf : ∀ a c, (a, c) ∈ acc.constants → IxCK.Resource.recordWellFormed a c = .ok () := by
      intro a c hmem
      have h1 := forIn_except_list_ok
        (fun x : KAddr × KConstant =>
          (IxCK.Resource.recordWellFormed x.1 x.2).mapError fun e =>
            ({ stage := .modeCheck, outcome := some .rejected,
               message := s!"malformed modes: {e}", record := some x.1 } : Refusal))
        acc.constants hloop (a, c) hmem
      cases hr : IxCK.Resource.recordWellFormed a c with
      | error _ => simp [hr, Except.mapError] at h1
      | ok v => cases v; rfl
    split at h
    · cases h
    · rename_i u2 htierLoop
      cases u2
      have htier : ∀ t ∈ (Ix.Kernel.Admission.partitionTier acc.constants).2.toList,
          IxCK.Resource.recordDefault t.2.2 = .ok true := by
        intro t hmem
        have h1 := forIn_except_list_ok
          (fun x : Nat × KAddr × KConstant => checkTierRecordDefault x.2.1 x.2.2)
          (Ix.Kernel.Admission.partitionTier acc.constants).2.toList htierLoop t hmem
        unfold checkTierRecordDefault at h1
        cases hd : IxCK.Resource.recordDefault t.2.2 with
        | error _ => simp [hd, throw, throwThe, MonadExceptOf.throw] at h1
        | ok b =>
          cases b with
          | false => simp [hd, throw, throwThe, MonadExceptOf.throw] at h1
          | true => rfl
      cases hp : IxCK.Resource.checkDefAssertsPlacement (resourceSubject acc) with
      | error e =>
        simp only [resourceSubject] at hp
        rw [hp] at h
        simp [Except.mapError] at h
      | ok hasAsserts =>
        simp only [resourceSubject] at hp
        rw [hp] at h
        simp only [Except.mapError] at h
        cases hchk : IxCK.Resource.check modeCheckLimits acc.env (resourceSubject acc) with
        | accept n fp =>
          exact ⟨hwf, htier, ⟨hasAsserts, rfl⟩, n, fp, rfl⟩
        | refuse at_ w =>
          simp only [resourceSubject] at hchk
          rw [hchk] at h
          simp [throw, throwThe, MonadExceptOf.throw] at h
        | decline r =>
          simp only [resourceSubject] at hchk
          rw [hchk] at h
          simp [throw, throwThe, MonadExceptOf.throw] at h

/-- **Specification of `resourceModeCheck` (`Accept.lean`, `S1-10`)**:
backward-compatible projection of `resourceModeCheck_spec_strong` (always taking the
unconditional `IxCK.Resource.check` acceptance branch with `seeds = (resourceSubject acc).seeds`). -/
theorem resourceModeCheck_spec {acc : Accepted}
    (h : resourceModeCheck acc = .ok ()) :
    (∀ a c, (a, c) ∈ acc.constants → IxCK.Resource.recordWellFormed a c = .ok ()) ∧
    (IxCK.Resource.allDefault (resourceSubject acc) = .ok true ∨
      ∃ seeds n fp,
        modeCheckSeeds (resourceSubject acc) = .ok seeds ∧
        IxCK.Resource.check modeCheckLimits acc.env { resourceSubject acc with seeds } =
          .accept n fp) := by
  obtain ⟨hwf, _, _, n, fp, hchk⟩ := resourceModeCheck_spec_strong h
  exact ⟨hwf, Or.inr ⟨(resourceSubject acc).seeds, n, fp, rfl, hchk⟩⟩

/-- Specification of `defaultModeCheck` (identical to `resourceModeCheck_spec`). -/
theorem defaultModeCheck_spec {acc : Accepted}
    (h : defaultModeCheck acc = .ok ()) :
    (∀ a c, (a, c) ∈ acc.constants → IxCK.Resource.recordWellFormed a c = .ok ()) ∧
    (IxCK.Resource.allDefault (resourceSubject acc) = .ok true ∨
      ∃ seeds n fp,
        modeCheckSeeds (resourceSubject acc) = .ok seeds ∧
        IxCK.Resource.check modeCheckLimits acc.env { resourceSubject acc with seeds } =
          .accept n fp) :=
  resourceModeCheck_spec h

end IxCC.Src.KernelFront
