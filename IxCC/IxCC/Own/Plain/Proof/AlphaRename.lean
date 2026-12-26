import IxCC.Own.Plain.AlphaRename
import IxCC.Own.Plain.Proof.Sink

/-! # Soundness proof for `IxCC.Own.Plain.AlphaRename`

Proves `Sim Eq id (firRun P i) (firRun (AlphaRename.run P) i)` with zero `sorry` and
zero new axioms, plus `run_size`, `run_exports`, `run_ctors`, `run_known`, `run_retained`,
`run_refines`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.AlphaRename

open IxCC.Fir
open IxCC.Sem (Result Sim Forall2 Lang)

/-! ## Metadata preservation -/

theorem run_size (P : Program) : (run P).size = P.size := rfl
theorem run_exports (P : Program) : (run P).exports = P.exports := rfl
theorem run_ctors (P : Program) : (run P).ctors = P.ctors := rfl
theorem run_known (P : Program) : (run P).known = P.known := rfl

private theorem mapWithKeyAux_get? {α β : Type} (f : Nat → α → β) :
    ∀ (m : Src.NatMap α) (base step k : Nat),
      (mapWithKeyAux f base step m).get? k = (m.get? k).map (f (base + k * step))
  | .leaf, _, _, _ => rfl
  | .node v z o, base, step, k => by
    simp only [mapWithKeyAux, Src.NatMap.get?_node_eq]
    split
    · next hk =>
      have hk0 : k = 0 := beq_iff_eq.mp hk
      subst hk0; simp
    · next hk =>
      have hne : k ≠ 0 := fun h => hk (beq_iff_eq.mpr h)
      split
      · next hev =>
        have hmod : k % 2 = 0 := beq_iff_eq.mp hev
        rw [mapWithKeyAux_get? f z base (2 * step) (k / 2)]
        have hmul : k / 2 * (2 * step) = k * step := by
          have : k / 2 * 2 = k := by omega
          rw [← Nat.mul_assoc, this]
        rw [hmul]
      · next hodd =>
        have hmod : k % 2 = 1 := by
          have : k % 2 ≠ 0 := fun h => hodd (beq_iff_eq.mpr h)
          omega
        rw [mapWithKeyAux_get? f o (base + step) (2 * step) (k / 2)]
        have hmul : base + step + k / 2 * (2 * step) = base + k * step := by
          have h1 : k = 2 * (k / 2) + 1 := by omega
          calc base + step + k / 2 * (2 * step)
              = base + (1 + 2 * (k / 2)) * step := by rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm (k / 2) 2, Nat.add_assoc]
            _ = base + k * step := by congr 2; omega
        rw [hmul]

theorem run_fun? (P : Program) (f : FunId) :
    (run P).fun? f = (P.fun? f).map (renameFun f) := by
  unfold run Program.fun?
  rw [mapWithKeyAux_get? renameFun P.funs 0 1 f]
  simp

private theorem nm_get?_insert_self {α : Type} (m : Src.NatMap α) (x : Nat) (v : α) :
    (m.insert x v).get? x = some v :=
  Src.NatMap.get?_insert_self m x v

private theorem nm_get?_insert_ne {α : Type} {m : Src.NatMap α} {x y : Nat} {v : α}
    (h : y ≠ x) : (m.insert x v).get? y = m.get? y :=
  Src.NatMap.get?_insert_ne m v h

private theorem ns_contains_insert (s : Src.NatSet) (x y : Nat) :
    (s.insert x).contains y = (decide (y = x) || s.contains y) := by
  unfold Src.NatSet.insert Src.NatMap.contains
  by_cases h : y = x
  · subst h; simp [nm_get?_insert_self]
  · simp [h, nm_get?_insert_ne h]

private theorem allocVars_length :
    ∀ (ps : List Var) (ren : Src.NatMap Nat) (next : Nat),
      (allocVars ps ren next).1.length = ps.length
  | [], _, _ => rfl
  | _ :: ps, ren, next => by
    simp only [allocVars, List.length_cons, allocVars_length ps]

private theorem allocParams_length :
    ∀ (ps : List (Var × Rep)) (ren : Src.NatMap Nat) (next : Nat),
      (allocParams ps ren next).1.length = ps.length
  | [], _, _ => rfl
  | (_, _) :: ps, ren, next => by
    simp only [allocParams, List.length_cons, allocParams_length ps]

private theorem renameFun_params_length (self : FunId) (fd : Fun) :
    (renameFun self fd).params.length = fd.params.length := by
  unfold renameFun
  split
  · exact allocParams_length fd.params .leaf 0
  · rfl

theorem run_fun_params (P : Program) {f : FunId} {fd : Fun} (hfd : P.fun? f = some fd) :
    ∃ fd', (run P).fun? f = some fd' ∧ fd'.params.length = fd.params.length :=
  ⟨renameFun f fd, by rw [run_fun?, hfd]; rfl, renameFun_params_length f fd⟩

/-! ## Renaming environment relation -/

/-- `RenEnv bound ren next ρ₁ ρ₂`: every variable in `bound` is mapped by `ren` to a fresh ID
strictly below `next`, and `ρ₁` / `ρ₂` agree on those mapped values. -/
private abbrev RenEnv (bound : Src.NatSet) (ren : Src.NatMap Nat) (next : Nat)
    (ρ₁ ρ₂ : Env) : Prop :=
  ∀ y, bound.contains y = true → ren.getD y 0 < next ∧ ρ₁.get? y = ρ₂.get? (ren.getD y 0)

private theorem renEnv_mono {bound : Src.NatSet} {ren : Src.NatMap Nat} {n₁ n₂ : Nat}
    {ρ₁ ρ₂ : Env} (hle : n₁ ≤ n₂) (he : RenEnv bound ren n₁ ρ₁ ρ₂) :
    RenEnv bound ren n₂ ρ₁ ρ₂ :=
  fun y hy => ⟨Nat.lt_of_lt_of_le (he y hy).1 hle, (he y hy).2⟩

private theorem allocVars_le :
    ∀ (ps : List Var) (ren : Src.NatMap Nat) (next : Nat),
      next ≤ (allocVars ps ren next).2.2
  | [], _, next => Nat.le_refl next
  | p :: ps, ren, next => Nat.le_trans (Nat.le_succ next) (allocVars_le ps (ren.insert p next) (next + 1))

private theorem renCode_le (self : FunId) :
    ∀ (ren : Src.NatMap Nat) (next : Nat) (c : Code), next ≤ (renCode self ren next c).2
  | ren, next, .bind x _ body =>
    Nat.le_trans (Nat.le_succ next) (renCode_le self (ren.insert x next) (next + 1) body)
  | ren, next, .jp _ ps _ b body =>
    let h1 := allocVars_le ps ren next
    let h2 := renCode_le self (allocVars ps ren next).2.1 (allocVars ps ren next).2.2 b
    let h3 := renCode_le self ren (renCode self (allocVars ps ren next).2.1 (allocVars ps ren next).2.2 b).2 body
    Nat.le_trans h1 (Nat.le_trans h2 h3)
  | ren, next, .case _ alts d =>
    Nat.le_trans (renAlts_le self ren next alts) (renOpt_le self ren (renAlts self ren next alts).2 d)
  | ren, next, .tcall f as => by
    simp only [renCode]
    split <;> omega
  | _, next, .jmp _ _ | _, next, .ret _ | _, next, .trap => Nat.le_refl next
where
  renAlts_le (self : FunId) : ∀ (ren : Src.NatMap Nat) (next : Nat) (alts : List Alt), next ≤ (renAlts self ren next alts).2
    | _, next, [] => Nat.le_refl next
    | ren, next, .mk _ b :: rest =>
      Nat.le_trans (renCode_le self ren next b) (renAlts_le self ren (renCode self ren next b).2 rest)
  renOpt_le (self : FunId) : ∀ (ren : Src.NatMap Nat) (next : Nat) (d : Option Code), next ≤ (renOpt self ren next d).2
    | _, next, none => Nat.le_refl next
    | ren, next, some c => renCode_le self ren next c

private theorem renEnv_insert {bound : Src.NatSet} {ren : Src.NatMap Nat} {next : Nat}
    {ρ₁ ρ₂ : Env} (he : RenEnv bound ren next ρ₁ ρ₂) (x : Var) (v : Val) :
    RenEnv (bound.insert x) (ren.insert x next) (next + 1)
      (ρ₁.insert x v) (ρ₂.insert next v) := by
  intro y hy
  rw [ns_contains_insert] at hy
  by_cases hyx : y = x
  · subst hyx
    simp only [Src.NatMap.getD, nm_get?_insert_self, Option.getD_some,
      Nat.lt_succ_self, true_and]
  · simp only [hyx, decide_false, Bool.false_or] at hy
    obtain ⟨hlt, hget⟩ := he y hy
    have hren : (ren.insert x next).getD y 0 = ren.getD y 0 := by
      simp only [Src.NatMap.getD, nm_get?_insert_ne hyx]
    rw [hren]
    have hne : ren.getD y 0 ≠ next := Nat.ne_of_lt hlt
    exact ⟨Nat.lt_succ_of_lt hlt, by rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hne]; exact hget⟩

private theorem renEnv_allocVars :
    ∀ {ps : List Var} {vs : List Val} {bound : Src.NatSet} {ren : Src.NatMap Nat}
      {next : Nat} {ρ₁ ρ₂ : Env},
      vs.length = ps.length →
      RenEnv bound ren next ρ₁ ρ₂ →
      RenEnv (insertVars bound ps) (allocVars ps ren next).2.1 (allocVars ps ren next).2.2
        (bindAll ρ₁ ps vs) (bindAll ρ₂ (allocVars ps ren next).1 vs)
  | [], [], _, _, _, _, _, _, he => he
  | [], _ :: _, _, _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, hlen, _ => by simp at hlen
  | p :: ps, v :: vs, bound, ren, next, ρ₁, ρ₂, hlen, he => by
    simp only [insertVars, allocVars, bindAll]
    exact renEnv_allocVars (by simpa using hlen) (renEnv_insert he p v)

private theorem renEnv_allocParams :
    ∀ {ps : List (Var × Rep)} {vs : List Val} {bound : Src.NatSet} {ren : Src.NatMap Nat}
      {next : Nat} {ρ₁ ρ₂ : Env},
      vs.length = ps.length →
      RenEnv bound ren next ρ₁ ρ₂ →
      RenEnv (insertVars bound (ps.map (·.1))) (allocParams ps ren next).2.1
        (allocParams ps ren next).2.2
        (bindAll ρ₁ (ps.map (·.1)) vs) (bindAll ρ₂ ((allocParams ps ren next).1.map (·.1)) vs)
  | [], [], _, _, _, _, _, _, he => he
  | [], _ :: _, _, _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, hlen, _ => by simp at hlen
  | (p, rep) :: ps, v :: vs, bound, ren, next, ρ₁, ρ₂, hlen, he => by
    simp only [List.map_cons, insertVars, allocParams, bindAll]
    exact renEnv_allocParams (by simpa using hlen) (renEnv_insert he p v)

private theorem renArg_eval {bound : Src.NatSet} {ren : Src.NatMap Nat} {next : Nat}
    {ρ₁ ρ₂ : Env} (he : RenEnv bound ren next ρ₁ ρ₂) {a : Arg} (hc : closedArg bound a = true) :
    a.eval ρ₁ = (renArg ren a).eval ρ₂ := by
  cases a with
  | lit _ | erased => rfl
  | var x => exact (he x hc).2

private theorem renArgs_eval {bound : Src.NatSet} {ren : Src.NatMap Nat} {next : Nat}
    {ρ₁ ρ₂ : Env} (he : RenEnv bound ren next ρ₁ ρ₂) :
    ∀ {as : List Arg}, closedArgs bound as = true → evalArgs ρ₁ as = evalArgs ρ₂ (renArgs ren as)
  | [], _ => rfl
  | a :: rest, hc => by
    simp only [closedArgs, Bool.and_eq_true] at hc
    simp only [renArgs, List.map_cons, evalArgs, renArg_eval he hc.1]
    have ih := renArgs_eval he hc.2
    simp only [renArgs] at ih
    rw [ih]

private theorem renRhs_eval {P : Program} {bound : Src.NatSet} {ren : Src.NatMap Nat}
    {next : Nat} {ρ₁ ρ₂ : Env} (he : RenEnv bound ren next ρ₁ ρ₂)
    {r : Rhs} (hc : closedRhs bound r = true) :
    evalRhs P ρ₁ r = evalRhs (run P) ρ₂ (renRhs ren r) := by
  cases r with
  | arg a => simp only [renRhs, evalRhs, renArg_eval he hc]
  | ctor ci as => simp only [renRhs, evalRhs, renArgs_eval he hc]
  | proj x ck i => simp only [renRhs, evalRhs, run_known, (he x hc).2]
  | prim op as =>
    simp only [renRhs, evalRhs, renArgs_eval he hc]
    cases evalArgs ρ₂ (renArgs ren as) with
    | none => rfl
    | some vs => simp only [primResult, boolVal, Program.ctorInfo?, run_ctors, run_known]
  | call _ _ => rfl

/-! ## Join-stack relation & simulation -/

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
  | ok h => subst h; exact hf _ rfl rfl
  | stuck => exact .stuck
  | timeout => exact .timeout
  | trap => exact .trap
  | resource => exact .resource _

private structure RenJRel (fn : FunId) (e₁ e₂ : JEntry) : Prop where
  id_eq : e₁.id = e₂.id
  charged_eq : e₁.charged = e₂.charged
  isRec_eq : e₁.isRec = e₂.isRec
  state : ∃ bound ren next,
    closedCode (insertVars bound e₁.params) e₁.body = true ∧
    RenEnv bound ren next e₁.env e₂.env ∧
    e₂.params = (allocVars e₁.params ren next).1 ∧
    e₂.body = (renCode fn (allocVars e₁.params ren next).2.1 (allocVars e₁.params ren next).2.2 e₁.body).1

private theorem renJRel_after {self : FunId} {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : RenJRel self e₁ e₂) (hr : Forall2 (RenJRel self) r₁ r₂) :
    Forall2 (RenJRel self) (e₁.after r₁) (e₂.after r₂) := by
  cases h1 : e₁.isRec with
  | false =>
    have h2 : e₂.isRec = false := he.isRec_eq.symm.trans h1
    simp only [JEntry.after, h1, h2]; exact hr
  | true =>
    have h2 : e₂.isRec = true := he.isRec_eq.symm.trans h1
    simp only [JEntry.after, h1, h2]
    exact .cons ⟨he.id_eq, rfl, rfl, he.state⟩ hr

private theorem renJRel_lookup {self : FunId} (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 (RenJRel self) J₁ J₂ →
      match lookupJ j J₁, lookupJ j J₂ with
      | none, none => True
      | some (e₁, r₁), some (e₂, r₂) => RenJRel self e₁ e₂ ∧ Forall2 (RenJRel self) r₁ r₂
      | _, _ => False
  | [], [], .nil => trivial
  | e₁ :: r₁, e₂ :: r₂, .cons he hr => by
    simp only [lookupJ, he.id_eq]
    by_cases hje : e₂.id = j
    · simp only [hje, ↓reduceIte]; exact ⟨he, hr⟩
    · simp only [hje, ↓reduceIte]; exact renJRel_lookup j hr

private theorem eval_renCode_step (P : Program) (k : Nat)
    (hCall : ∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (run P) k g vs))
    (hSmall : ∀ k0, k = k0 + 1 →
      ∀ (self : FunId) (bound : Src.NatSet) (ren : Src.NatMap Nat) (next : Nat)
        (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry) (c : Code),
      closedCode bound c = true →
      RenEnv bound ren next ρ₁ ρ₂ →
      Forall2 (RenJRel self) J₁ J₂ →
      Result.Refines Eq (eval P k0 ρ₁ J₁ c)
        (eval (run P) k0 ρ₂ J₂ (renCode self ren next c).1)) :
    ∀ (m : Nat) (self : FunId) (bound : Src.NatSet) (ren : Src.NatMap Nat) (next : Nat)
      (c : Code) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      closedCode bound c = true →
      RenEnv bound ren next ρ₁ ρ₂ →
      Forall2 (RenJRel self) J₁ J₂ →
      Result.Refines Eq (eval P k ρ₁ J₁ c)
        (eval (run P) k ρ₂ J₂ (renCode self ren next c).1) := by
  intro m; induction m with
  | zero => intro _ _ _ _ c _ _ J₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro self bound ren next c ρ₁ ρ₂ J₁ J₂ hm hcl he hJ
    cases c with
    | bind x r body =>
      simp only [closedCode, Bool.and_eq_true] at hcl
      cases r with
      | call g as =>
        simp only [renCode, renRhs, eval]
        rw [renArgs_eval he hcl.1]
        cases evalArgs ρ₂ (renArgs ren as) with
        | none => exact .stuck
        | some vs =>
          apply refines_match (hCall g vs)
          intro v _ _
          exact ih self (bound.insert x) (ren.insert x next) (next + 1) body
            (ρ₁.insert x v) (ρ₂.insert next v) J₁ J₂
            (by simp [Code.size] at hm; omega) hcl.2 (renEnv_insert he x v) hJ
      | arg a =>
        have hr := renRhs_eval (P := P) he hcl.1
        simp only [renRhs] at hr
        simp only [renCode, renRhs, eval]
        rw [hr]
        apply refines_match (Result.Refines.refl (fun _ => rfl))
        intro v _ _
        exact ih self (bound.insert x) (ren.insert x next) (next + 1) body
          (ρ₁.insert x v) (ρ₂.insert next v) J₁ J₂
          (by simp [Code.size] at hm; omega) hcl.2 (renEnv_insert he x v) hJ
      | ctor ci as =>
        have hr := renRhs_eval (P := P) he hcl.1
        simp only [renRhs] at hr
        simp only [renCode, renRhs, eval]
        rw [hr]
        apply refines_match (Result.Refines.refl (fun _ => rfl))
        intro v _ _
        exact ih self (bound.insert x) (ren.insert x next) (next + 1) body
          (ρ₁.insert x v) (ρ₂.insert next v) J₁ J₂
          (by simp [Code.size] at hm; omega) hcl.2 (renEnv_insert he x v) hJ
      | proj y ck i =>
        have hr := renRhs_eval (P := P) he hcl.1
        simp only [renRhs] at hr
        simp only [renCode, renRhs, eval]
        rw [hr]
        apply refines_match (Result.Refines.refl (fun _ => rfl))
        intro v _ _
        exact ih self (bound.insert x) (ren.insert x next) (next + 1) body
          (ρ₁.insert x v) (ρ₂.insert next v) J₁ J₂
          (by simp [Code.size] at hm; omega) hcl.2 (renEnv_insert he x v) hJ
      | prim op as =>
        have hr := renRhs_eval (P := P) he hcl.1
        simp only [renRhs] at hr
        simp only [renCode, renRhs, eval]
        rw [hr]
        apply refines_match (Result.Refines.refl (fun _ => rfl))
        intro v _ _
        exact ih self (bound.insert x) (ren.insert x next) (next + 1) body
          (ρ₁.insert x v) (ρ₂.insert next v) J₁ J₂
          (by simp [Code.size] at hm; omega) hcl.2 (renEnv_insert he x v) hJ
    | jp j ps rec b body =>
      simp only [closedCode, Bool.and_eq_true] at hcl
      simp only [renCode, eval]
      have hle1 : next ≤ (renCode self (allocVars ps ren next).2.1 (allocVars ps ren next).2.2 b).2 :=
        Nat.le_trans (allocVars_le ps ren next) (renCode_le self _ _ b)
      have hje : RenJRel self
          { id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec }
          { id := j, charged := false, env := ρ₂, params := (allocVars ps ren next).1,
            body := (renCode self (allocVars ps ren next).2.1 (allocVars ps ren next).2.2 b).1,
            isRec := rec } :=
        ⟨rfl, rfl, rfl, ⟨bound, ren, next, hcl.1, he, rfl, rfl⟩⟩
      exact ih self bound ren _ body ρ₁ ρ₂ _ _
        (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega) hcl.2 (renEnv_mono hle1 he) (.cons hje hJ)
    | jmp j as =>
      simp only [renCode, eval]
      rw [renArgs_eval he hcl]
      have hlu := renJRel_lookup j hJ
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
          cases evalArgs ρ₂ (renArgs ren as) with
          | none => exact .stuck
          | some vs =>
            obtain ⟨bJ, renJ, nextJ, hclJ, heJ, hpsJ, hbodyJ⟩ := hje.state
            have hplen : e₂.params.length = e₁.params.length := by
              rw [hpsJ]; exact allocVars_length e₁.params renJ nextJ
            dsimp only
            simp only [hplen, ← hje.charged_eq]
            by_cases hlen : vs.length = e₁.params.length
            · simp only [hlen, ↓reduceIte]
              have heB := renEnv_allocVars hlen heJ
              rw [hpsJ, hbodyJ]
              cases hch : e₁.charged with
              | true =>
                cases k with
                | zero => exact .timeout
                | succ k0 =>
                  exact hSmall k0 rfl self (insertVars bJ e₁.params) (allocVars e₁.params renJ nextJ).2.1
                    (allocVars e₁.params renJ nextJ).2.2
                    (bindAll e₁.env e₁.params vs) (bindAll e₂.env (allocVars e₁.params renJ nextJ).1 vs)
                    (e₁.after r₁) (e₂.after r₂) e₁.body hclJ heB (renJRel_after hje hr)
              | false =>
                have hw := lookupJ_weight j hl1
                have hwa : jweight (e₁.after r₁) = jweight r₁ := e₁.jweight_after r₁
                exact ih self (insertVars bJ e₁.params) (allocVars e₁.params renJ nextJ).2.1
                  (allocVars e₁.params renJ nextJ).2.2 e₁.body
                  (bindAll e₁.env e₁.params vs) (bindAll e₂.env (allocVars e₁.params renJ nextJ).1 vs)
                  (e₁.after r₁) (e₂.after r₂)
                  (by simp [Code.size, JEntry.weight, hch] at hm hw ⊢; omega)
                  hclJ heB (renJRel_after hje hr)
            · simp only [hlen, ↓reduceIte]; exact .stuck
    | case s alts d =>
      simp only [closedCode, Bool.and_eq_true] at hcl
      simp only [renCode, eval, run_known, (he s hcl.1.1).2]
      cases ρ₂.get? (ren.getD s 0) with
      | none => exact .stuck
      | some v =>
        dsimp only
        cases v.asCtor P.known with
        | none => exact .stuck
        | some kv =>
          obtain ⟨key, _⟩ := kv
          dsimp only
          have hAlts : ∀ (as' : List Alt) (n' : Nat),
              next ≤ n' →
              closedAlts bound as' = true →
              Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              Result.Refines Eq (evalAlts P k ρ₁ J₁ key as' d)
                (evalAlts (run P) k ρ₂ J₂ key (renAlts self ren n' as').1 (renOpt self ren (renAlts self ren n' as').2 d).1) := by
            intro as'; induction as' with
            | nil =>
              intro n' hn' _ hsz
              cases d with
              | none => simp only [evalAlts, renAlts, renOpt]; exact .stuck
              | some dc =>
                simp only [evalAlts, renAlts, renOpt]
                exact ih self bound ren n' dc ρ₁ ρ₂ J₁ J₂
                  (by simp [Code.optSize] at hsz; omega) hcl.2 (renEnv_mono hn' he) hJ
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro n' hn' hca hsz
                simp only [closedAlts, Bool.and_eq_true] at hca
                simp only [renAlts, evalAlts]
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte]
                  exact ih self bound ren n' ab ρ₁ ρ₂ J₁ J₂
                    (by simp [Code.altsSize] at hsz; omega) hca.1 (renEnv_mono hn' he) hJ
                · simp only [hkeq, ↓reduceIte]
                  exact ihA (renCode self ren n' ab).2 (Nat.le_trans hn' (renCode_le self ren n' ab)) hca.2
                    (by simp [Code.altsSize] at hsz; omega)
          exact hAlts alts next (Nat.le_refl _) hcl.1.2 (by simp [Code.size] at hm; omega)
    | ret a =>
      simp only [renCode, eval, renArg_eval he hcl]
      exact Result.Refines.refl (fun _ => rfl)
    | tcall g as =>
      simp only [renCode]
      by_cases htail : (g == self || (renArgs ren as).length ≤ maxCrossTailArgs) = true
      · simp only [htail, ↓reduceIte, eval, renArgs_eval he hcl]
        cases evalArgs ρ₂ (renArgs ren as) with
        | none => exact .stuck
        | some vs => exact hCall g vs
      · simp only [htail, Bool.false_eq_true, ↓reduceIte, eval, renArgs_eval he hcl]
        cases evalArgs ρ₂ (renArgs ren as) with
        | none => exact .stuck
        | some vs =>
          dsimp only
          generalize hr1 : evalCall P k g vs = r1
          generalize hr2 : evalCall (run P) k g vs = r2
          have href : Result.Refines Eq r1 r2 := hr1 ▸ hr2 ▸ hCall g vs
          cases href with
          | ok h => subst h; simp only [Arg.eval, nm_get?_insert_self, Result.ofOption]; exact .ok rfl
          | stuck => exact .stuck
          | timeout => exact .timeout
          | trap => exact .trap
          | resource => exact .resource _
    | trap => simp only [renCode, eval]; exact .trap

/-- Identity-body simulation when `renameFun fd = fd` (for unclosed functions). -/
private theorem eval_same_body_step (P : Program) (k : Nat)
    (hCall : ∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (run P) k g vs))
    (hSmall : ∀ k0, k = k0 + 1 →
      ∀ (ρ : Env) (J : List JEntry) (c : Code),
      Result.Refines Eq (eval P k0 ρ J c) (eval (run P) k0 ρ J c)) :
    ∀ (m : Nat) (c : Code) (ρ : Env) (J : List JEntry),
      c.size + jweight J ≤ m →
      Result.Refines Eq (eval P k ρ J c) (eval (run P) k ρ J c) := by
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
        simp only [eval]
        have hr : evalRhs P ρ (.arg a) = evalRhs (run P) ρ (.arg a) := rfl
        rw [hr]
        apply refines_match (Result.Refines.refl (fun _ => rfl))
        intro v _ _
        exact ih body (ρ.insert x v) J (by simp [Code.size] at hm; omega)
      | ctor ci as =>
        simp only [eval]
        have hr : evalRhs P ρ (.ctor ci as) = evalRhs (run P) ρ (.ctor ci as) := rfl
        rw [hr]
        apply refines_match (Result.Refines.refl (fun _ => rfl))
        intro v _ _
        exact ih body (ρ.insert x v) J (by simp [Code.size] at hm; omega)
      | proj y ck i =>
        simp only [eval]
        have hr : evalRhs P ρ (.proj y ck i) = evalRhs (run P) ρ (.proj y ck i) := by
          simp only [evalRhs, run_known]
        rw [hr]
        apply refines_match (Result.Refines.refl (fun _ => rfl))
        intro v _ _
        exact ih body (ρ.insert x v) J (by simp [Code.size] at hm; omega)
      | prim op as =>
        simp only [eval]
        have hr : evalRhs P ρ (.prim op as) = evalRhs (run P) ρ (.prim op as) := by
          simp only [evalRhs]
          cases evalArgs ρ as with
          | none => rfl
          | some vs => simp only [primResult, boolVal, Program.ctorInfo?, run_ctors, run_known]
        rw [hr]
        apply refines_match (Result.Refines.refl (fun _ => rfl))
        intro v _ _
        exact ih body (ρ.insert x v) J (by simp [Code.size] at hm; omega)
    | jp j ps rec b body =>
      simp only [eval]
      exact ih body ρ ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: J)
        (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega)
    | jmp j as =>
      simp only [eval]
      cases hl : lookupJ j J with
      | none => exact .stuck
      | some p =>
        obtain ⟨e, rest⟩ := p
        cases evalArgs ρ as with
        | none => exact .stuck
        | some vs =>
          dsimp only
          by_cases hlen : vs.length = e.params.length
          · simp only [hlen, ↓reduceIte]
            cases hc : e.charged with
            | true =>
              cases k with
              | zero => exact .timeout
              | succ k0 => exact hSmall k0 rfl (bindAll e.env e.params vs) (e.after rest) e.body
            | false =>
              have hw := lookupJ_weight j hl
              have hwa : jweight (e.after rest) = jweight rest := e.jweight_after rest
              exact ih e.body (bindAll e.env e.params vs) (e.after rest)
                (by simp [Code.size, JEntry.weight, hc] at hm hw ⊢; omega)
          · simp only [hlen, ↓reduceIte]; exact .stuck
    | case s alts d =>
      simp only [eval, run_known]
      cases ρ.get? s with
      | none => exact .stuck
      | some v =>
        dsimp only
        cases v.asCtor P.known with
        | none => exact .stuck
        | some kv =>
          obtain ⟨key, _⟩ := kv
          dsimp only
          have hAlts : ∀ (as' : List Alt),
              Code.altsSize as' + Code.optSize d + jweight J ≤ m →
              Result.Refines Eq (evalAlts P k ρ J key as' d) (evalAlts (run P) k ρ J key as' d) := by
            intro as'; induction as' with
            | nil =>
              intro hsz
              cases d with
              | none => simp only [evalAlts]; exact .stuck
              | some dc =>
                simp only [evalAlts]
                exact ih dc ρ J (by simp [Code.optSize] at hsz; omega)
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro hsz
                simp only [evalAlts]
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte]
                  exact ih ab ρ J (by simp [Code.altsSize] at hsz; omega)
                · simp only [hkeq, ↓reduceIte]
                  exact ihA (by simp [Code.altsSize] at hsz; omega)
          exact hAlts alts (by simp [Code.size] at hm; omega)
    | ret a => simp only [eval]; exact Result.Refines.refl (fun _ => rfl)
    | tcall g as =>
      simp only [eval]
      cases evalArgs ρ as with
      | none => exact .stuck
      | some vs => exact hCall g vs
    | trap => simp only [eval]; exact .trap

private theorem run_joint (P : Program) :
    ∀ (k : Nat),
      (∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (run P) k g vs)) ∧
      (∀ (self : FunId) (bound : Src.NatSet) (ren : Src.NatMap Nat) (next : Nat)
        (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry) (c : Code),
        closedCode bound c = true →
        RenEnv bound ren next ρ₁ ρ₂ →
        Forall2 (RenJRel self) J₁ J₂ →
        Result.Refines Eq (eval P k ρ₁ J₁ c) (eval (run P) k ρ₂ J₂ (renCode self ren next c).1)) ∧
      (∀ (ρ : Env) (J : List JEntry) (c : Code),
        Result.Refines Eq (eval P k ρ J c) (eval (run P) k ρ J c)) := by
  intro k; induction k with
  | zero =>
    have hCall : ∀ g vs, Result.Refines Eq (evalCall P 0 g vs) (evalCall (run P) 0 g vs) := by
      intro g vs
      simp only [evalCall, run_fun?]
      cases P.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some, renameFun_params_length]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]; exact .timeout
        · simp only [hlen, ↓reduceIte]; exact .stuck
    refine ⟨hCall,
      fun self bound ren next ρ₁ ρ₂ J₁ J₂ c hcl he hJ =>
        eval_renCode_step P 0 hCall (fun _ h => nomatch h)
          (c.size + jweight J₁) self bound ren next c ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hcl he hJ,
      fun ρ J c =>
        eval_same_body_step P 0 hCall (fun _ h => nomatch h)
          (c.size + jweight J) c ρ J (Nat.le_refl _)⟩
  | succ k ih =>
    obtain ⟨_, ihRen, ihSame⟩ := ih
    have hCall : ∀ g vs, Result.Refines Eq (evalCall P (k + 1) g vs) (evalCall (run P) (k + 1) g vs) := by
      intro g vs
      simp only [evalCall, run_fun?]
      cases P.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some, renameFun_params_length]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          unfold renameFun
          by_cases hcl : closedCode (insertVars .leaf (fd.params.map (·.1))) fd.body = true
          · simp only [hcl, ↓reduceIte]
            have he0 : RenEnv .leaf .leaf 0 .leaf .leaf := fun _ h => by
              simp [Src.NatMap.contains, Src.NatMap.get?] at h
            exact ihRen g (insertVars .leaf (fd.params.map (·.1)))
              (allocParams fd.params .leaf 0).2.1 (allocParams fd.params .leaf 0).2.2
              (bindAll .leaf (fd.params.map (·.1)) vs)
              (bindAll .leaf ((allocParams fd.params .leaf 0).1.map (·.1)) vs)
              [] [] fd.body hcl (renEnv_allocParams hlen he0) .nil
          · simp only [hcl, Bool.false_eq_true, ↓reduceIte]
            exact ihSame (bindAll .leaf (fd.params.map (·.1)) vs) [] fd.body
        · simp only [hlen, ↓reduceIte]; exact .stuck
    refine ⟨hCall,
      fun self bound ren next ρ₁ ρ₂ J₁ J₂ c hcl he hJ =>
        eval_renCode_step P (k + 1) hCall (fun k0 hk => by cases hk; exact ihRen)
          (c.size + jweight J₁) self bound ren next c ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hcl he hJ,
      fun ρ J c =>
        eval_same_body_step P (k + 1) hCall (fun k0 hk => by cases hk; exact ihSame)
          (c.size + jweight J) c ρ J (Nat.le_refl _)⟩

theorem run_call_sim (P : Program) (f : FunId) (args : List Val) :
    Sim Eq id (fun k => evalCall P k f args) (fun k => evalCall (run P) k f args) where
  forward k _ := ⟨k, (run_joint P k).1 f args⟩
  timeout k h := by
    have href := (run_joint P k).1 f args
    dsimp only [id] at h
    rw [h] at href
    generalize evalCall (run P) k f args = r at href ⊢
    cases href with
    | timeout => exact .inl rfl
    | resource => exact .inr ⟨_, rfl⟩

theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (run P) i) := by
  obtain ⟨r, ns⟩ := i
  show Sim Eq id (firRun P (r, ns)) (firRun (run P) (r, ns))
  unfold firRun
  rw [run_exports]
  cases P.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    dsimp only
    cases hfd : P.fun? f with
    | none =>
      dsimp only
      exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      dsimp only
      rw [run_fun?, hfd, Option.map_some]
      dsimp only
      have hplen := renameFun_params_length f fd
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, hplen, he, ↓reduceIte]
        exact run_call_sim P f (litArgs ns)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, hplen, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
          · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun k h => h)
        · simp only [Sem.entryRun, hplen, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (run_call_sim P f (litArgs (ns.take fd.params.length)))
            fun _ _ _ => rfl

theorem run_retained (P : Program) (i : Nat × List Nat) :
    Sem.Behaviour.Refines Eq (Lang.behaviour P i) (Lang.behaviour (run P) i) :=
  (run_sim P i).refines (Lang.mono P i) (Lang.mono (run P) i)

theorem run_refines (P : Program) : Sem.Refines P (run P) :=
  Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i =>
    ⟨id, (run_sim P i).mono fun _ _ h => by rw [h]; rfl⟩

end IxCC.Own.Plain.AlphaRename
