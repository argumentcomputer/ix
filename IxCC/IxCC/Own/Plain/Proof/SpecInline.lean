import IxCC.Own.Plain.SpecInline
import IxCC.Own.Plain.Proof.Sink
import IxCC.Fir.Proof.Mono

/-! # Soundness proof for `IxCC.Own.Plain.SpecInline` (`Sim Eq`)

Proves that `SpecInline.run` preserves program exports, constructor table, known
constructors, and program size, and satisfies `Sem.Sim Eq (clockMap P)` against
the source FIR semantics (`run_sim`), with zero `sorry` and zero new axioms. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.SpecInline

open IxCC.Fir
open IxCC.Sem (Result Sim Forall2 ClockMono Lang)

private theorem nm_get?_insert_self {α : Type} (m : Src.NatMap α) (x : Nat) (v : α) :
    (m.insert x v).get? x = some v :=
  Src.NatMap.get?_insert_self m x v

private theorem nm_get?_insert_ne {α : Type} {m : Src.NatMap α} {x y : Nat} {v : α}
    (hne : y ≠ x) : (m.insert x v).get? y = m.get? y :=
  Src.NatMap.get?_insert_ne m v hne

private theorem nm_get?_erase_self {α : Type} (m : Src.NatMap α) (x : Nat) :
    (m.erase x).get? x = none := by
  unfold Src.NatMap.erase
  rw [Src.NatMap.get?_setF _ _ _ _ _ (Nat.lt_succ_self x)]
  simp

private theorem nm_get?_erase_ne {α : Type} {m : Src.NatMap α} {x y : Nat}
    (hne : y ≠ x) : (m.erase x).get? y = m.get? y := by
  unfold Src.NatMap.erase
  rw [Src.NatMap.get?_setF _ _ _ _ _ (Nat.lt_succ_self x)]
  simp [hne]

private theorem nm_map_get? {α β : Type} (f : α → β) :
    ∀ (m : Src.NatMap α) (k : Nat), (m.map f).get? k = (m.get? k).map f
  | .leaf, _ => rfl
  | .node v z o, k => by
    simp only [Src.NatMap.map, Src.NatMap.get?]
    split
    · rfl
    · split
      · exact nm_map_get? f z (k / 2)
      · exact nm_map_get? f o (k / 2)


/-! ## `NatSet` membership helpers -/

private theorem contains_leaf (x : Var) : (Src.NatMap.leaf : Src.NatSet).contains x = false := rfl

private theorem contains_insert (s : Src.NatSet) (y x : Var) :
    (s.insert y).contains x = ((y == x) || s.contains x) := by
  unfold Src.NatSet.insert Src.NatMap.contains
  by_cases h : x = y
  · subst h; rw [nm_get?_insert_self]; simp
  · rw [nm_get?_insert_ne h]; simp [Ne.symm h]

private theorem contains_erase (s : Src.NatSet) (y x : Var) :
    (s.erase y).contains x = ((y != x) && s.contains x) := by
  unfold Src.NatMap.contains
  by_cases h : x = y
  · subst h; rw [nm_get?_erase_self]; simp
  · rw [nm_get?_erase_ne h]; simp [Ne.symm h]

private theorem contains_unionSet :
    ∀ (s1 s2 : Src.NatSet) (x : Var), (unionSet s1 s2).contains x = (s1.contains x || s2.contains x)
  | .leaf, s2, x => by simp [unionSet, Src.NatMap.contains, Src.NatMap.get?]
  | .node _ _ _, .leaf, x => by simp [unionSet, Src.NatMap.contains, Src.NatMap.get?]
  | .node v1 z1 o1, .node v2 z2 o2, x => by
    simp only [unionSet, Src.NatMap.contains, Src.NatMap.get?]
    split
    · cases v1 <;> cases v2 <;> rfl
    · split
      · exact contains_unionSet z1 z2 (x / 2)
      · exact contains_unionSet o1 o2 (x / 2)

private theorem contains_addArgSet (s : Src.NatSet) (a : Arg) (x : Var) :
    (addArgSet s a).contains x = (argUsesVar x a || s.contains x) := by
  cases a with
  | var y => exact contains_insert s y x
  | lit _ | erased => rfl

private theorem contains_addArgsSet (s : Src.NatSet) :
    ∀ (as : List Arg) (x : Var), (addArgsSet s as).contains x = (argsUseVar x as || s.contains x)
  | [], _ => rfl
  | a :: rest, x => by
    simp only [addArgsSet, argsUseVar, contains_addArgSet, contains_addArgsSet s rest x, Bool.or_assoc]

private theorem contains_addRhsSet (s : Src.NatSet) (r : Rhs) (x : Var) :
    (addRhsSet s r).contains x = (rhsUsesVar x r || s.contains x) := by
  cases r with
  | arg a => exact contains_addArgSet s a x
  | ctor _ as | call _ as | prim _ as => exact contains_addArgsSet s as x
  | proj y _ _ => exact contains_insert s y x

private theorem contains_eraseAllSet :
    ∀ (ps : List Var) (s : Src.NatSet) (x : Var),
      (eraseAllSet s ps).contains x = (!ps.contains x && s.contains x)
  | [], s, x => by simp [eraseAllSet]
  | p :: ps, s, x => by
    simp only [eraseAllSet, List.contains_cons, contains_eraseAllSet ps (s.erase p) x, contains_erase]
    by_cases hxp : x = p
    · subst hxp; simp
    · have hp : (p == x) = false := beq_false_of_ne (Ne.symm hxp)
      have hx : (x == p) = false := beq_false_of_ne hxp
      have hne : (p != x) = true := by simp [bne, hp]
      simp [hx, hne]

/-! ## Unused variable invariance (`eval_unused`) -/

private def EnvEq (ρ₁ ρ₂ : Env) : Prop :=
  ∀ y, ρ₁.get? y = ρ₂.get? y

private theorem envEq_refl (ρ : Env) : EnvEq ρ ρ := fun _ => rfl

private theorem envEq_insert {ρ₁ ρ₂ : Env} (h : EnvEq ρ₁ ρ₂) (y : Var) (v : Val) :
    EnvEq (ρ₁.insert y v) (ρ₂.insert y v) := by
  intro z
  by_cases hzy : z = y
  · subst hzy; rw [nm_get?_insert_self, nm_get?_insert_self]
  · rw [nm_get?_insert_ne hzy, nm_get?_insert_ne hzy]; exact h z

private theorem envEq_bindAll :
    ∀ {ps : List Var} {vs : List Val} {ρ₁ ρ₂ : Env},
      EnvEq ρ₁ ρ₂ → EnvEq (bindAll ρ₁ ps vs) (bindAll ρ₂ ps vs)
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | p :: ps, v :: vs, _, _, h => by
    simp only [bindAll]
    exact envEq_bindAll (envEq_insert h p v)

private theorem envEq_evalArg {ρ₁ ρ₂ : Env} (h : EnvEq ρ₁ ρ₂) (a : Arg) :
    Arg.eval ρ₁ a = Arg.eval ρ₂ a := by
  cases a with | var y => exact h y | lit _ | erased => rfl

private theorem envEq_evalArgs {ρ₁ ρ₂ : Env} (h : EnvEq ρ₁ ρ₂) :
    ∀ (as : List Arg), evalArgs ρ₁ as = evalArgs ρ₂ as
  | [] => rfl
  | a :: rest => by simp only [evalArgs, envEq_evalArg h a, envEq_evalArgs h rest]

private theorem envEq_evalRhs {P : Program} {ρ₁ ρ₂ : Env} (h : EnvEq ρ₁ ρ₂) (r : Rhs) :
    evalRhs P ρ₁ r = evalRhs P ρ₂ r := by
  cases r with
  | arg a => simp only [evalRhs, envEq_evalArg h a]
  | ctor _ as => simp only [evalRhs, envEq_evalArgs h as]
  | proj y _ _ => simp only [evalRhs, h y]
  | prim _ as => simp only [evalRhs, envEq_evalArgs h as]
  | call _ _ => rfl

private def EnvOff (x : Var) (ρ₁ ρ₂ : Env) : Prop :=
  ∀ y, y ≠ x → ρ₁.get? y = ρ₂.get? y

private theorem envOff_insert_self (x : Var) (v : Val) (ρ : Env) : EnvOff x (ρ.insert x v) ρ := by
  intro y hy; exact nm_get?_insert_ne hy

private theorem envOff_insert_ne {x y : Var} {ρ₁ ρ₂ : Env} (h : EnvOff x ρ₁ ρ₂) (v : Val) :
    EnvOff x (ρ₁.insert y v) (ρ₂.insert y v) := by
  intro z hz
  by_cases hzy : z = y
  · subst hzy; rw [nm_get?_insert_self, nm_get?_insert_self]
  · rw [nm_get?_insert_ne hzy, nm_get?_insert_ne hzy]; exact h z hz

private theorem envOff_insert_eq {x : Var} {ρ₁ ρ₂ : Env} (h : EnvOff x ρ₁ ρ₂) (v : Val) :
    EnvEq (ρ₁.insert x v) (ρ₂.insert x v) := by
  intro z
  by_cases hzx : z = x
  · subst hzx; rw [nm_get?_insert_self, nm_get?_insert_self]
  · rw [nm_get?_insert_ne hzx, nm_get?_insert_ne hzx]; exact h z hzx

private theorem envOff_bindAll {x : Var} :
    ∀ {ps : List Var} {vs : List Val} {ρ₁ ρ₂ : Env},
      EnvOff x ρ₁ ρ₂ → EnvOff x (bindAll ρ₁ ps vs) (bindAll ρ₂ ps vs)
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | p :: ps, v :: vs, _, _, h => by
    simp only [bindAll]
    exact envOff_bindAll (envOff_insert_ne h v)

private theorem envOff_bindAll_eq {x : Var} :
    ∀ {ps : List Var} {vs : List Val} {ρ₁ ρ₂ : Env},
      EnvOff x ρ₁ ρ₂ → ps.length = vs.length → x ∈ ps →
      EnvEq (bindAll ρ₁ ps vs) (bindAll ρ₂ ps vs)
  | [], _, _, _, _, _, hx => by simp at hx
  | p :: ps, v :: vs, ρ₁, ρ₂, h, hlen, hx => by
    simp only [bindAll]
    by_cases hxp : x = p
    · subst hxp; exact envEq_bindAll (envOff_insert_eq h v)
    · have hmem : x ∈ ps := by
        rcases List.mem_cons.mp hx with rfl | h'; exact absurd rfl hxp; exact h'
      have hlen' : ps.length = vs.length := by simpa using hlen
      exact envOff_bindAll_eq (envOff_insert_ne h v) hlen' hmem
  | _ :: _, [], _, _, _, hlen, _ => by simp at hlen

private theorem envOff_evalArg {x : Var} {ρ₁ ρ₂ : Env} (h : EnvOff x ρ₁ ρ₂)
    {a : Arg} (hu : argUsesVar x a = false) : Arg.eval ρ₁ a = Arg.eval ρ₂ a := by
  cases a with
  | var y =>
    simp only [argUsesVar, beq_eq_false_iff_ne] at hu
    exact h y hu
  | lit _ | erased => rfl

private theorem envOff_evalArgs {x : Var} {ρ₁ ρ₂ : Env} (h : EnvOff x ρ₁ ρ₂) :
    ∀ {as : List Arg}, argsUseVar x as = false → evalArgs ρ₁ as = evalArgs ρ₂ as
  | [], _ => rfl
  | a :: rest, hu => by
    simp only [argsUseVar, Bool.or_eq_false_iff] at hu
    simp only [evalArgs, envOff_evalArg h hu.1, envOff_evalArgs h hu.2]

private theorem envOff_evalRhs {P : Program} {x : Var} {ρ₁ ρ₂ : Env} (h : EnvOff x ρ₁ ρ₂)
    {r : Rhs} (hu : rhsUsesVar x r = false) : evalRhs P ρ₁ r = evalRhs P ρ₂ r := by
  cases r with
  | arg a => simp only [evalRhs, envOff_evalArg h hu]
  | ctor ci as => simp only [evalRhs, envOff_evalArgs h hu]
  | proj y ck i =>
    simp only [rhsUsesVar, beq_eq_false_iff_ne] at hu
    simp only [evalRhs, h y hu]
  | prim op as => simp only [evalRhs, envOff_evalArgs h hu]
  | call _ _ => rfl

private def JOff (x : Var) (e₁ e₂ : JEntry) : Prop :=
  e₁.id = e₂.id ∧ e₁.charged = e₂.charged ∧ e₁.isRec = e₂.isRec ∧
  e₁.params = e₂.params ∧ e₁.body = e₂.body ∧
  (EnvEq e₁.env e₂.env ∨
    (EnvOff x e₁.env e₂.env ∧ (e₁.params.contains x = true ∨ usesVar x e₁.body = false)))

private theorem jOff_after {x : Var} {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JOff x e₁ e₂) (hr : Forall2 (JOff x) r₁ r₂) :
    Forall2 (JOff x) (e₁.after r₁) (e₂.after r₂) := by
  obtain ⟨hid, _, hrec, hps, hbd, henv⟩ := he
  cases h1 : e₁.isRec with
  | false =>
    have h2 : e₂.isRec = false := hrec.symm.trans h1
    simp only [JEntry.after, h1, h2]; exact hr
  | true =>
    have h2 : e₂.isRec = true := hrec.symm.trans h1
    simp only [JEntry.after, h1, h2]
    exact .cons ⟨hid, rfl, rfl, hps, hbd, henv⟩ hr

private theorem jOff_lookup {x : Var} (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 (JOff x) J₁ J₂ →
      match lookupJ j J₁, lookupJ j J₂ with
      | none, none => True
      | some (e₁, r₁), some (e₂, r₂) => JOff x e₁ e₂ ∧ Forall2 (JOff x) r₁ r₂
      | _, _ => False
  | [], [], .nil => trivial
  | e₁ :: r₁, e₂ :: r₂, .cons he hr => by
    simp only [lookupJ, he.1]
    by_cases hje : e₂.id = j
    · simp only [hje, ↓reduceIte]; exact ⟨he, hr⟩
    · simp only [hje, ↓reduceIte]; exact jOff_lookup j hr

private theorem jOff_refl (x : Var) : ∀ (J : List JEntry), Forall2 (JOff x) J J
  | [] => .nil
  | _ :: r => .cons ⟨rfl, rfl, rfl, rfl, rfl, Or.inl (envEq_refl _)⟩ (jOff_refl x r)

private theorem eval_unused_step (P : Program) (x : Var) (k : Nat)
    (hSmall : ∀ k0, k = k0 + 1 →
      ∀ (c : Code) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
        (EnvEq ρ₁ ρ₂ ∨ (EnvOff x ρ₁ ρ₂ ∧ usesVar x c = false)) →
        Forall2 (JOff x) J₁ J₂ →
        eval P k0 ρ₁ J₁ c = eval P k0 ρ₂ J₂ c) :
    ∀ (m : Nat) (c : Code) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      (EnvEq ρ₁ ρ₂ ∨ (EnvOff x ρ₁ ρ₂ ∧ usesVar x c = false)) →
      Forall2 (JOff x) J₁ J₂ →
      eval P k ρ₁ J₁ c = eval P k ρ₂ J₂ c := by
  intro m; induction m with
  | zero => intro c _ _ J₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c ρ₁ ρ₂ J₁ J₂ hm hρ hJ
    cases c with
    | bind y r body =>
      have hbodySize : body.size + jweight J₁ ≤ m := by simp [Code.size] at hm; omega
      have hNext : ∀ v, (EnvEq (ρ₁.insert y v) (ρ₂.insert y v) ∨
          (EnvOff x (ρ₁.insert y v) (ρ₂.insert y v) ∧ usesVar x body = false)) := by
        intro v
        rcases hρ with heq | ⟨hoff, hu⟩
        · exact Or.inl (envEq_insert heq y v)
        · simp only [usesVar, Bool.or_eq_false_iff] at hu
          by_cases hyx : y = x
          · subst hyx; exact Or.inl (envOff_insert_eq hoff v)
          · have hne : (y != x) = true := bne_iff_ne.mpr hyx
            have hub : usesVar x body = false := by simpa [hne] using hu.2
            exact Or.inr ⟨envOff_insert_ne hoff v, hub⟩
      cases r with
      | call g as =>
        have haEq : evalArgs ρ₁ as = evalArgs ρ₂ as := by
          rcases hρ with heq | ⟨hoff, hu⟩
          · exact envEq_evalArgs heq as
          · simp only [usesVar, Bool.or_eq_false_iff] at hu; exact envOff_evalArgs hoff hu.1
        simp only [eval, haEq]
        cases evalArgs ρ₂ as with
        | none => rfl
        | some vs =>
          dsimp only
          cases evalCall P k g vs with
          | ok v => exact ih body _ _ J₁ J₂ hbodySize (hNext v) hJ
          | timeout => rfl
          | resource _ => rfl
          | trap => rfl
          | stuck => rfl
      | arg a =>
        have hre : evalRhs P ρ₁ (.arg a) = evalRhs P ρ₂ (.arg a) := by
          rcases hρ with heq | ⟨hoff, hu⟩
          · exact envEq_evalRhs heq (.arg a)
          · simp only [usesVar, Bool.or_eq_false_iff] at hu; exact envOff_evalRhs hoff hu.1
        simp only [eval, hre]
        cases evalRhs P ρ₂ (.arg a) with
        | ok v => exact ih body _ _ J₁ J₂ hbodySize (hNext v) hJ
        | _ => rfl
      | ctor ci as =>
        have hre : evalRhs P ρ₁ (.ctor ci as) = evalRhs P ρ₂ (.ctor ci as) := by
          rcases hρ with heq | ⟨hoff, hu⟩
          · exact envEq_evalRhs heq (.ctor ci as)
          · simp only [usesVar, Bool.or_eq_false_iff] at hu; exact envOff_evalRhs hoff hu.1
        simp only [eval, hre]
        cases evalRhs P ρ₂ (.ctor ci as) with
        | ok v => exact ih body _ _ J₁ J₂ hbodySize (hNext v) hJ
        | _ => rfl
      | proj z ck i =>
        have hre : evalRhs P ρ₁ (.proj z ck i) = evalRhs P ρ₂ (.proj z ck i) := by
          rcases hρ with heq | ⟨hoff, hu⟩
          · exact envEq_evalRhs heq (.proj z ck i)
          · simp only [usesVar, Bool.or_eq_false_iff] at hu; exact envOff_evalRhs hoff hu.1
        simp only [eval, hre]
        cases evalRhs P ρ₂ (.proj z ck i) with
        | ok v => exact ih body _ _ J₁ J₂ hbodySize (hNext v) hJ
        | _ => rfl
      | prim op as =>
        have hre : evalRhs P ρ₁ (.prim op as) = evalRhs P ρ₂ (.prim op as) := by
          rcases hρ with heq | ⟨hoff, hu⟩
          · exact envEq_evalRhs heq (.prim op as)
          · simp only [usesVar, Bool.or_eq_false_iff] at hu; exact envOff_evalRhs hoff hu.1
        simp only [eval, hre]
        cases evalRhs P ρ₂ (.prim op as) with
        | ok v => exact ih body _ _ J₁ J₂ hbodySize (hNext v) hJ
        | _ => rfl
    | jp j ps rec b body =>
      simp only [eval]
      have hsz : body.size + jweight ({ id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec } :: J₁) ≤ m := by
        simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega
      rcases hρ with heq | ⟨hoff, hu⟩
      · exact ih body ρ₁ ρ₂ _ _ hsz (Or.inl heq) (.cons ⟨rfl, rfl, rfl, rfl, rfl, Or.inl heq⟩ hJ)
      · simp only [usesVar, Bool.or_eq_false_iff] at hu
        have hnu : ps.contains x = true ∨ usesVar x b = false := by
          cases hpc : ps.contains x with
          | true => exact Or.inl rfl
          | false =>
            have h1 := hu.1
            simp only [hpc, Bool.not_false] at h1
            exact Or.inr h1
        exact ih body ρ₁ ρ₂ _ _ hsz (Or.inr ⟨hoff, hu.2⟩)
          (.cons ⟨rfl, rfl, rfl, rfl, rfl, Or.inr ⟨hoff, hnu⟩⟩ hJ)
    | jmp j as =>
      simp only [eval]
      have haEq : evalArgs ρ₁ as = evalArgs ρ₂ as := by
        rcases hρ with heq | ⟨hoff, hu⟩
        · exact envEq_evalArgs heq as
        · exact envOff_evalArgs hoff hu
      rw [haEq]
      have hlu := jOff_lookup j hJ
      cases hl1 : lookupJ j J₁ with
      | none =>
        rw [hl1] at hlu
        cases hl2 : lookupJ j J₂ with
        | none => rfl
        | some _ => rw [hl2] at hlu; exact False.elim hlu
      | some p1 =>
        obtain ⟨e₁, r₁⟩ := p1; rw [hl1] at hlu
        cases hl2 : lookupJ j J₂ with
        | none => rw [hl2] at hlu; exact False.elim hlu
        | some p2 =>
          obtain ⟨e₂, r₂⟩ := p2; rw [hl2] at hlu
          obtain ⟨hje, hr⟩ := hlu
          cases evalArgs ρ₂ as with
          | none => rfl
          | some vs =>
            have hchEq : e₁.charged = e₂.charged := hje.2.1
            have hpsEq : e₁.params = e₂.params := hje.2.2.2.1
            have hbdEq : e₁.body = e₂.body := hje.2.2.2.2.1
            have henv := hje.2.2.2.2.2
            dsimp only
            rw [← hpsEq, ← hchEq, ← hbdEq]
            by_cases hlen : vs.length = e₁.params.length
            · simp only [hlen, ↓reduceIte]
              have hρB : EnvEq (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs) ∨
                  (EnvOff x (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs) ∧
                    usesVar x e₁.body = false) := by
                rcases henv with heq | ⟨hoff, hnu⟩
                · exact Or.inl (envEq_bindAll heq)
                · rcases hnu with hpc | hub
                  · exact Or.inl (envOff_bindAll_eq hoff hlen.symm (List.contains_iff_mem.mp hpc))
                  · exact Or.inr ⟨envOff_bindAll hoff, hub⟩
              cases hch : e₁.charged with
              | true =>
                cases k with
                | zero => rfl
                | succ k0 => exact hSmall k0 rfl e₁.body _ _ (e₁.after r₁) (e₂.after r₂) hρB (jOff_after hje hr)
              | false =>
                have hw := lookupJ_weight j hl1
                have hwa : jweight (e₁.after r₁) = jweight r₁ := e₁.jweight_after r₁
                exact ih e₁.body _ _ (e₁.after r₁) (e₂.after r₂)
                  (by simp [Code.size, JEntry.weight, hch] at hm hw ⊢; omega) hρB (jOff_after hje hr)
            · simp only [hlen, ↓reduceIte]
    | case s alts d =>
      have hsEq : ρ₁.get? s = ρ₂.get? s := by
        rcases hρ with heq | ⟨hoff, hu⟩
        · exact heq s
        · simp only [usesVar, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hu
          exact hoff s hu.1.1
      simp only [eval, hsEq]
      cases ρ₂.get? s with
      | none => rfl
      | some v =>
        dsimp only
        cases v.asCtor P.known with
        | none => rfl
        | some kv =>
          obtain ⟨key, _⟩ := kv
          dsimp only
          have hAlts : ∀ (as' : List Alt),
              (EnvEq ρ₁ ρ₂ ∨ (EnvOff x ρ₁ ρ₂ ∧ altsUseVar x as' = false ∧ optUsesVar x d = false)) →
              Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              evalAlts P k ρ₁ J₁ key as' d = evalAlts P k ρ₂ J₂ key as' d := by
            intro as'; induction as' with
            | nil =>
              intro hr' hsz
              cases d with
              | none => simp only [evalAlts]
              | some dc =>
                simp only [evalAlts]
                exact ih dc ρ₁ ρ₂ J₁ J₂ (by simp [Code.optSize] at hsz; omega)
                  (by rcases hr' with heq | ⟨ho, _, hd⟩; exact Or.inl heq; exact Or.inr ⟨ho, hd⟩) hJ
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro hr' hsz
                simp only [evalAlts]
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte]
                  exact ih ab ρ₁ ρ₂ J₁ J₂ (by simp [Code.altsSize] at hsz; omega)
                    (by
                      rcases hr' with heq | ⟨ho, ha, _⟩
                      · exact Or.inl heq
                      · simp only [altsUseVar, Bool.or_eq_false_iff] at ha
                        exact Or.inr ⟨ho, ha.1⟩) hJ
                · simp only [hkeq, ↓reduceIte]
                  exact ihA (by
                    rcases hr' with heq | ⟨ho, ha, hd⟩
                    · exact Or.inl heq
                    · simp only [altsUseVar, Bool.or_eq_false_iff] at ha
                      exact Or.inr ⟨ho, ha.2, hd⟩) (by simp [Code.altsSize] at hsz; omega)
          exact hAlts alts (by
            rcases hρ with heq | ⟨ho, hu⟩
            · exact Or.inl heq
            · simp only [usesVar, Bool.or_eq_false_iff] at hu
              exact Or.inr ⟨ho, hu.1.2, hu.2⟩) (by simp [Code.size] at hm; omega)
    | ret a =>
      have haEq : Arg.eval ρ₁ a = Arg.eval ρ₂ a := by
        rcases hρ with heq | ⟨hoff, hu⟩
        · exact envEq_evalArg heq a
        · exact envOff_evalArg hoff hu
      simp only [eval, haEq]
    | tcall g as =>
      have haEq : evalArgs ρ₁ as = evalArgs ρ₂ as := by
        rcases hρ with heq | ⟨hoff, hu⟩
        · exact envEq_evalArgs heq as
        · exact envOff_evalArgs hoff hu
      simp only [eval, haEq]
    | trap => simp only [eval]

private theorem eval_unused_all (P : Program) (x : Var) :
    ∀ (k : Nat) (c : Code) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
      (EnvEq ρ₁ ρ₂ ∨ (EnvOff x ρ₁ ρ₂ ∧ usesVar x c = false)) →
      Forall2 (JOff x) J₁ J₂ →
      eval P k ρ₁ J₁ c = eval P k ρ₂ J₂ c := by
  intro k; induction k with
  | zero =>
    intro c ρ₁ ρ₂ J₁ J₂ hρ hJ
    exact eval_unused_step P x 0 (fun _ h => by omega) (c.size + jweight J₁) c ρ₁ ρ₂ J₁ J₂
      (Nat.le_refl _) hρ hJ
  | succ k ihk =>
    intro c ρ₁ ρ₂ J₁ J₂ hρ hJ
    exact eval_unused_step P x (k + 1) (fun k0 hk => by cases hk; exact ihk)
      (c.size + jweight J₁) c ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hρ hJ

private theorem eval_unused (P : Program) (k : Nat) (ρ : Env) (J : List JEntry)
    (x : Var) (v : Val) (c : Code) (hu : usesVar x c = false) :
    eval P k (ρ.insert x v) J c = eval P k ρ J c :=
  eval_unused_all P x k c (ρ.insert x v) ρ J J (Or.inr ⟨envOff_insert_self x v ρ, hu⟩) (jOff_refl x J)


/-! ## Soundness of non-recursive join-point constructor parameter unpacking (`unpackJpProg`) -/

theorem unpackJpStep_size (P : Program) : (unpackJpStep P).size = P.size := rfl
theorem unpackJpStep_exports (P : Program) : (unpackJpStep P).exports = P.exports := rfl
theorem unpackJpStep_ctors (P : Program) : (unpackJpStep P).ctors = P.ctors := rfl
theorem unpackJpStep_known (P : Program) : (unpackJpStep P).known = P.known := rfl

theorem dropDeadCtorProg_size (P : Program) : (dropDeadCtorProg P).size = P.size := rfl
theorem dropDeadCtorProg_exports (P : Program) : (dropDeadCtorProg P).exports = P.exports := rfl
theorem dropDeadCtorProg_ctors (P : Program) : (dropDeadCtorProg P).ctors = P.ctors := rfl
theorem dropDeadCtorProg_known (P : Program) : (dropDeadCtorProg P).known = P.known := rfl

theorem unpackJpProg_size (P : Program) : (unpackJpProg P).size = P.size := rfl
theorem unpackJpProg_exports (P : Program) : (unpackJpProg P).exports = P.exports := rfl
theorem unpackJpProg_ctors (P : Program) : (unpackJpProg P).ctors = P.ctors := rfl
theorem unpackJpProg_known (P : Program) : (unpackJpProg P).known = P.known := rfl

private theorem unpackJpStep_fun? (P : Program) (f : FunId) :
    (unpackJpStep P).fun? f = (P.fun? f).map (unpackJpFun P.known) :=
  nm_map_get? (unpackJpFun P.known) P.funs f

private theorem dropDeadCtorProg_fun? (P : Program) (f : FunId) :
    (dropDeadCtorProg P).fun? f = (P.fun? f).map dropDeadCtorFun :=
  nm_map_get? dropDeadCtorFun P.funs f

private theorem evalRhs_unpackJpStep (P : Program) (ρ : Env) (r : Rhs) :
    evalRhs (unpackJpStep P) ρ r = evalRhs P ρ r := by cases r <;> rfl

private theorem evalRhs_dropDeadCtorProg (P : Program) (ρ : Env) (r : Rhs) :
    evalRhs (dropDeadCtorProg P) ρ r = evalRhs P ρ r := by cases r <;> rfl

/-! ### List, `replaceAt`, `freshVars`, and `jpVarBound` helpers -/

private theorem length_freshVars (base a : Nat) : (freshVars base a).length = a := by
  simp [freshVars]

private theorem getElem?_freshVars (base a m : Nat) (hm : m < a) :
    (freshVars base a)[m]? = some (base + m) := by
  simp [freshVars, hm]

private theorem mem_freshVars_ge {base a x : Nat} (hx : x ∈ freshVars base a) : base ≤ x := by
  simp only [freshVars, List.mem_map, List.mem_range] at hx
  rcases hx with ⟨m, _, rfl⟩; omega

private theorem jpVarBoundList_mem {xs : List Var} {x : Var} (h : x ∈ xs) :
    x < jpVarBoundList xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [jpVarBoundList]
    rcases List.mem_cons.mp h with rfl | hy
    · exact Nat.lt_of_succ_le (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih hy) (Nat.le_max_right _ _)

private theorem jpVarBoundList_append (xs ys : List Var) :
    jpVarBoundList (xs ++ ys) = max (jpVarBoundList xs) (jpVarBoundList ys) := by
  induction xs with
  | nil => simp [jpVarBoundList]
  | cons x xs ih => simp [jpVarBoundList, ih, Nat.max_assoc]

private theorem jpVarBoundList_freshVars (base a : Nat) :
    jpVarBoundList (freshVars base a) ≤ base + a := by
  suffices ∀ (xs : List Var), (∀ x ∈ xs, x < base + a) → jpVarBoundList xs ≤ base + a by
    refine this _ fun x hx => ?_
    simp only [freshVars, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨m, hm, rfl⟩
    exact Nat.add_lt_add_left hm base
  intro xs hxs; induction xs with
  | nil => simp [jpVarBoundList]
  | cons x xs ih =>
    simp only [jpVarBoundList, Nat.max_le]
    exact ⟨hxs x (List.mem_cons_self ..), ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)⟩

private theorem jpVarBoundList_replaceAt {idx : Nat} {repl xs : List Var} {b : Nat}
    (hr : jpVarBoundList repl ≤ b) (hx : jpVarBoundList xs ≤ b) :
    jpVarBoundList (replaceAt idx repl xs) ≤ b := by
  induction idx generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [replaceAt, jpVarBoundList]
    | cons x rest =>
      simp only [replaceAt, jpVarBoundList_append, Nat.max_le]
      simp only [jpVarBoundList, Nat.max_le] at hx
      exact ⟨hr, hx.2⟩
  | succ n ih =>
    cases xs with
    | nil => simp [replaceAt, jpVarBoundList]
    | cons x rest =>
      simp only [replaceAt, jpVarBoundList, Nat.max_le] at hx ⊢
      exact ⟨hx.1, ih hx.2⟩

private theorem jpVarBoundArgs_append (as bs : List Arg) :
    jpVarBoundArgs (as ++ bs) = max (jpVarBoundArgs as) (jpVarBoundArgs bs) := by
  induction as with
  | nil => simp [jpVarBoundArgs]
  | cons a as ih => simp [jpVarBoundArgs, ih, Nat.max_assoc]

private theorem jpVarBoundArgs_replaceAt {idx : Nat} {repl as : List Arg} {b : Nat}
    (hr : jpVarBoundArgs repl ≤ b) (ha : jpVarBoundArgs as ≤ b) :
    jpVarBoundArgs (replaceAt idx repl as) ≤ b := by
  induction idx generalizing as with
  | zero =>
    cases as with
    | nil => simp [replaceAt, jpVarBoundArgs]
    | cons a rest =>
      simp only [replaceAt, jpVarBoundArgs_append, Nat.max_le]
      simp only [jpVarBoundArgs, Nat.max_le] at ha
      exact ⟨hr, ha.2⟩
  | succ n ih =>
    cases as with
    | nil => simp [replaceAt, jpVarBoundArgs]
    | cons a rest =>
      simp only [replaceAt, jpVarBoundArgs, Nat.max_le] at ha ⊢
      exact ⟨ha.1, ih ha.2⟩

private theorem jpVarBoundArg_subst {al : Src.NatMap Var} {b : Nat} {a : Arg}
    (hal : ∀ x y, al.get? x = some y → y < b) (ha : jpVarBoundArg a ≤ b) :
    jpVarBoundArg (substVarArg al a) ≤ b := by
  cases a with
  | var x =>
    simp only [substVarArg, jpVarBoundArg, Src.NatMap.getD]
    cases h : al.get? x with
    | none => exact ha
    | some y => exact hal x y h
  | lit _ | erased => simp [substVarArg, jpVarBoundArg]

private theorem jpVarBoundArgs_subst {al : Src.NatMap Var} {b : Nat} {as : List Arg}
    (hal : ∀ x y, al.get? x = some y → y < b) (ha : jpVarBoundArgs as ≤ b) :
    jpVarBoundArgs (substVarArgs al as) ≤ b := by
  induction as with
  | nil => simp [substVarArgs, jpVarBoundArgs]
  | cons a rest ih =>
    simp only [substVarArgs, jpVarBoundArgs, Nat.max_le] at ha ⊢
    exact ⟨jpVarBoundArg_subst hal ha.1, ih ha.2⟩

private theorem jpVarBoundRhs_subst {al : Src.NatMap Var} {b : Nat} {r : Rhs}
    (hal : ∀ x y, al.get? x = some y → y < b) (hr : jpVarBoundRhs r ≤ b) :
    jpVarBoundRhs (substVarRhs al r) ≤ b := by
  cases r with
  | arg a => exact jpVarBoundArg_subst hal hr
  | ctor _ as | prim _ as | call _ as => exact jpVarBoundArgs_subst hal hr
  | proj y _ _ =>
    simp only [substVarRhs, jpVarBoundRhs, Src.NatMap.getD]
    cases h : al.get? y with
    | none => exact hr
    | some z => exact hal y z h

private theorem eraseAllVar_get?_sub {al : Src.NatMap Var} {ps : List Var} {x y : Var}
    (h : (eraseAllVar al ps).get? x = some y) : al.get? x = some y := by
  induction ps generalizing al with
  | nil => exact h
  | cons q qs ih =>
    have h1 := ih h
    by_cases hxq : x = q
    · subst hxq; rw [nm_get?_erase_self] at h1; cases h1
    · rwa [nm_get?_erase_ne hxq] at h1

mutual
private theorem jpVarBoundCode_unpackBody (p : Var) (ci : CtorInfo) (base : Nat)
    (c : Code) (al : Src.NatMap Var)
    (hB : jpVarBoundCode c ≤ base) (hOD : onlyDestructured p ci c = true)
    (hal : ∀ x y, al.get? x = some y → y < base + ci.arity) :
    jpVarBoundCode (unpackBody p ci base al c) ≤ base + ci.arity := by
  cases c with
  | bind x r k =>
    simp only [jpVarBoundCode, Nat.max_le] at hB
    cases r with
    | proj y ck m =>
      simp only [unpackBody]
      simp only [onlyDestructured, Bool.and_eq_true] at hOD
      by_cases hyp : y = p
      · subst hyp
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hOD ⊢
        refine jpVarBoundCode_unpackBody y ci base k _ hB.2.2 hOD.2 fun u v huv => ?_
        by_cases hux : u = x
        · subst hux; rw [Src.NatMap.get?_insert_self] at huv; cases huv
          exact Nat.add_lt_add_left hOD.1.2.2 base
        · rw [Src.NatMap.get?_insert_ne _ _ hux] at huv; exact hal u v huv
      · simp only [beq_eq_false_iff_ne.mpr hyp, Bool.false_eq_true, ↓reduceIte]
        simp only [jpVarBoundCode, jpVarBoundRhs, Nat.max_le]
        refine ⟨by omega, ?_, jpVarBoundCode_unpackBody p ci base k _ hB.2.2 hOD.2 fun u v huv => ?_⟩
        · simp only [Src.NatMap.getD]
          cases hy : al.get? y with
          | none => simp only [Option.getD_none]; simp only [jpVarBoundRhs] at hB; omega
          | some z => simp only [Option.getD_some]; exact hal y z hy
        · by_cases hux : u = x
          · subst hux; rw [nm_get?_erase_self] at huv; cases huv
          · rw [nm_get?_erase_ne hux] at huv; exact hal u v huv
    | arg _ | ctor _ _ | prim _ _ | call _ _ =>
      simp only [unpackBody, jpVarBoundCode, Nat.max_le]
      simp only [onlyDestructured, Bool.and_eq_true] at hOD
      refine ⟨by omega, jpVarBoundRhs_subst hal (Nat.le_trans hB.2.1 (Nat.le_add_right _ _)),
        jpVarBoundCode_unpackBody p ci base k _ hB.2.2 hOD.2 fun u v huv => ?_⟩
      by_cases hux : u = x
      · subst hux; rw [nm_get?_erase_self] at huv; cases huv
      · rw [nm_get?_erase_ne hux] at huv; exact hal u v huv
  | jp j ps rec b k =>
    simp only [jpVarBoundCode, Nat.max_le] at hB
    simp only [onlyDestructured, Bool.and_eq_true] at hOD
    simp only [unpackBody, jpVarBoundCode, Nat.max_le]
    refine ⟨Nat.le_trans hB.1 (Nat.le_add_right _ _),
      jpVarBoundCode_unpackBody p ci base b _ hB.2.1 hOD.1.2 (fun u v huv => hal u v (eraseAllVar_get?_sub huv)),
      jpVarBoundCode_unpackBody p ci base k _ hB.2.2 hOD.2 hal⟩
  | jmp j as =>
    simp only [unpackBody, jpVarBoundCode] at hB ⊢
    exact jpVarBoundArgs_subst hal (Nat.le_trans hB (Nat.le_add_right _ _))
  | case y alts d =>
    simp only [jpVarBoundCode, Nat.max_le] at hB
    simp only [unpackBody]
    by_cases hyp : y = p
    · subst hyp
      simp only [beq_self_eq_true, ↓reduceIte]
      simp only [onlyDestructured, beq_self_eq_true, ↓reduceIte] at hOD
      exact jpVarBoundFindAlt_unpackBody y ci base alts d al hB.2.1 hB.2.2 hOD hal
    · simp only [beq_eq_false_iff_ne.mpr hyp, Bool.false_eq_true, ↓reduceIte]
      simp only [onlyDestructured, beq_eq_false_iff_ne.mpr hyp, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true] at hOD
      simp only [jpVarBoundCode, Nat.max_le]
      refine ⟨?_, jpVarBoundAlts_unpackBody p ci base alts al hB.2.1 hOD.1 hal,
        jpVarBoundOpt_unpackBody p ci base d al hB.2.2 hOD.2 hal⟩
      simp only [Src.NatMap.getD]
      cases hy : al.get? y with
      | none => simp only [Option.getD_none]; omega
      | some z => simp only [Option.getD_some]; exact hal y z hy
  | ret a =>
    simp only [unpackBody, jpVarBoundCode] at hB ⊢
    exact jpVarBoundArg_subst hal (Nat.le_trans hB (Nat.le_add_right _ _))
  | tcall g as =>
    simp only [unpackBody, jpVarBoundCode] at hB ⊢
    exact jpVarBoundArgs_subst hal (Nat.le_trans hB (Nat.le_add_right _ _))
  | trap => simp [unpackBody, jpVarBoundCode]
termination_by sizeOf c

private theorem jpVarBoundFindAlt_unpackBody (p : Var) (ci : CtorInfo) (base : Nat)
    (alts : List Alt) (d : Option Code) (al : Src.NatMap Var)
    (hBa : jpVarBoundAlts alts ≤ base) (hBd : jpVarBoundOpt d ≤ base)
    (hOD : onlyDestructuredFindAlt p ci alts d = true)
    (hal : ∀ x y, al.get? x = some y → y < base + ci.arity) :
    jpVarBoundCode (unpackBodyFindAlt p ci base al alts d) ≤ base + ci.arity := by
  cases alts with
  | nil =>
    cases d with
    | none => simp [onlyDestructuredFindAlt] at hOD
    | some dc =>
      simp only [unpackBodyFindAlt, onlyDestructuredFindAlt] at hOD ⊢
      exact jpVarBoundCode_unpackBody p ci base dc al hBd hOD hal
  | cons a rest =>
    cases a with
    | mk ak ab =>
      simp only [jpVarBoundAlts, Nat.max_le] at hBa
      simp only [unpackBodyFindAlt, onlyDestructuredFindAlt] at hOD ⊢
      by_cases hEq : ak = ci.key
      · simp only [hEq, ↓reduceIte] at hOD ⊢
        exact jpVarBoundCode_unpackBody p ci base ab al hBa.1 hOD hal
      · simp only [hEq, ↓reduceIte] at hOD ⊢
        exact jpVarBoundFindAlt_unpackBody p ci base rest d al hBa.2 hBd hOD hal
termination_by sizeOf alts + sizeOf d

private theorem jpVarBoundAlts_unpackBody (p : Var) (ci : CtorInfo) (base : Nat)
    (alts : List Alt) (al : Src.NatMap Var)
    (hBa : jpVarBoundAlts alts ≤ base) (hOD : onlyDestructuredAlts p ci alts = true)
    (hal : ∀ x y, al.get? x = some y → y < base + ci.arity) :
    jpVarBoundAlts (unpackBodyAlts p ci base al alts) ≤ base + ci.arity := by
  cases alts with
  | nil => simp [unpackBodyAlts, jpVarBoundAlts]
  | cons a rest =>
    cases a with
    | mk ak ab =>
      simp only [jpVarBoundAlts, Nat.max_le] at hBa
      simp only [onlyDestructuredAlts, Bool.and_eq_true] at hOD
      simp only [unpackBodyAlts, jpVarBoundAlts, Nat.max_le]
      exact ⟨jpVarBoundCode_unpackBody p ci base ab al hBa.1 hOD.1 hal,
        jpVarBoundAlts_unpackBody p ci base rest al hBa.2 hOD.2 hal⟩
termination_by sizeOf alts

private theorem jpVarBoundOpt_unpackBody (p : Var) (ci : CtorInfo) (base : Nat)
    (d : Option Code) (al : Src.NatMap Var)
    (hBd : jpVarBoundOpt d ≤ base) (hOD : onlyDestructuredOpt p ci d = true)
    (hal : ∀ x y, al.get? x = some y → y < base + ci.arity) :
    jpVarBoundOpt (unpackBodyOpt p ci base al d) ≤ base + ci.arity := by
  cases d with
  | none => simp [unpackBodyOpt, jpVarBoundOpt]
  | some dc =>
    simp only [unpackBodyOpt, jpVarBoundOpt, onlyDestructuredOpt] at hBd hOD ⊢
    exact jpVarBoundCode_unpackBody p ci base dc al hBd hOD hal
termination_by sizeOf d
end

private theorem lookupCtor_filter {z : Var} {ci : CtorInfo} {es : List Arg}
    {p : Var × CtorInfo × List Arg → Bool} {cenv : CtorEnv}
    (h : lookupCtor z (cenv.filter p) = some (ci, es)) :
    ∃ (ci' : CtorInfo) (es' : List Arg), (z, ci', es') ∈ cenv ∧ ci' = ci ∧ es' = es ∧ p (z, ci, es) = true := by
  induction cenv with
  | nil => simp [lookupCtor] at h
  | cons hd tl ih =>
    rcases hd with ⟨w, ci0, es0⟩
    simp only [List.filter_cons] at h
    cases hp : p (w, ci0, es0) with
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      rcases ih h with ⟨ci', es', hmem, rfl, rfl, hp'⟩
      exact ⟨ci', es', List.mem_cons_of_mem _ hmem, rfl, rfl, hp'⟩
    | true =>
      simp only [hp, ↓reduceIte, lookupCtor] at h
      by_cases hw : w = z
      · subst hw; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨ci0, es0, List.mem_cons_self .., rfl, rfl, hp⟩
      · simp only [beq_eq_false_iff_ne.mpr hw, Bool.false_eq_true, ↓reduceIte] at h
        rcases ih h with ⟨ci', es', hmem, rfl, rfl, hp'⟩
        exact ⟨ci', es', List.mem_cons_of_mem _ hmem, rfl, rfl, hp'⟩

private theorem lookupCtor_mem {z : Var} {ci : CtorInfo} {es : List Arg} {cenv : CtorEnv}
    (h : lookupCtor z cenv = some (ci, es)) : (z, ci, es) ∈ cenv := by
  induction cenv with
  | nil => simp [lookupCtor] at h
  | cons hd tl ih =>
    rcases hd with ⟨w, ci0, es0⟩
    simp only [lookupCtor] at h
    by_cases hw : w = z
    · subst hw; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact List.mem_cons_self ..
    · simp only [beq_eq_false_iff_ne.mpr hw, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem cenvBound_kill {v : Nat} {x : Var} {cenv : CtorEnv}
    (h : ∀ w ci es, (w, ci, es) ∈ cenv → jpVarBoundArgs es ≤ v) :
    ∀ w ci es, (w, ci, es) ∈ cenvKill cenv x → jpVarBoundArgs es ≤ v := by
  intro w ci es hm
  simp only [cenvKill, List.mem_filter] at hm
  exact h w ci es hm.1

private theorem cenvBound_killAll {v : Nat} {ps : List Var} {cenv : CtorEnv}
    (h : ∀ w ci es, (w, ci, es) ∈ cenv → jpVarBoundArgs es ≤ v) :
    ∀ w ci es, (w, ci, es) ∈ cenvKillAll cenv ps → jpVarBoundArgs es ≤ v := by
  intro w ci es hm
  simp only [cenvKillAll, List.mem_filter] at hm
  exact h w ci es hm.1

private theorem cenvBound_bind {known : Lam.Known} {v : Nat} {x : Var} {ci0 : CtorInfo} {es0 : List Arg}
    {cenv : CtorEnv}
    (h : ∀ w ci es, (w, ci, es) ∈ cenv → jpVarBoundArgs es ≤ v) (hes : jpVarBoundArgs es0 ≤ v) :
    ∀ w ci es, (w, ci, es) ∈ cenvBind known cenv x ci0 es0 → jpVarBoundArgs es ≤ v := by
  intro w ci es hm
  unfold cenvBind at hm; dsimp only at hm
  split at hm
  · rcases List.mem_cons.mp hm with heq | hrest
    · cases heq; exact hes
    · exact cenvBound_kill h w ci es hrest
  · exact cenvBound_kill h w ci es hm

mutual
private theorem jpVarBoundCode_rewriteJmp (known : Lam.Known) (j : JoinId) (idx : Nat)
    (ci : CtorInfo) (v : Nat) :
    ∀ (c : Code) (cenv : CtorEnv),
      jpVarBoundCode c ≤ v → (∀ w ci' es, (w, ci', es) ∈ cenv → jpVarBoundArgs es ≤ v) →
      jpVarBoundCode (rewriteJmp known j idx ci cenv c) ≤ v
  | .bind x (.ctor ci' es) k, cenv, hB, hC => by
    simp only [jpVarBoundCode, jpVarBoundRhs, Nat.max_le] at hB
    simp only [rewriteJmp, jpVarBoundCode, jpVarBoundRhs, Nat.max_le]
    exact ⟨hB.1, hB.2.1, jpVarBoundCode_rewriteJmp known j idx ci v k _ hB.2.2 (cenvBound_bind hC hB.2.1)⟩
  | .bind x (.arg a) k, cenv, hB, hC => by
    simp only [jpVarBoundCode, Nat.max_le] at hB
    simp only [rewriteJmp, jpVarBoundCode, Nat.max_le]
    exact ⟨hB.1, hB.2.1, jpVarBoundCode_rewriteJmp known j idx ci v k _ hB.2.2 (cenvBound_kill hC)⟩
  | .bind x (.proj y ck m) k, cenv, hB, hC => by
    simp only [jpVarBoundCode, Nat.max_le] at hB
    simp only [rewriteJmp, jpVarBoundCode, Nat.max_le]
    exact ⟨hB.1, hB.2.1, jpVarBoundCode_rewriteJmp known j idx ci v k _ hB.2.2 (cenvBound_kill hC)⟩
  | .bind x (.prim op as) k, cenv, hB, hC => by
    simp only [jpVarBoundCode, Nat.max_le] at hB
    simp only [rewriteJmp, jpVarBoundCode, Nat.max_le]
    exact ⟨hB.1, hB.2.1, jpVarBoundCode_rewriteJmp known j idx ci v k _ hB.2.2 (cenvBound_kill hC)⟩
  | .bind x (.call g as) k, cenv, hB, hC => by
    simp only [jpVarBoundCode, Nat.max_le] at hB
    simp only [rewriteJmp, jpVarBoundCode, Nat.max_le]
    exact ⟨hB.1, hB.2.1, jpVarBoundCode_rewriteJmp known j idx ci v k _ hB.2.2 (cenvBound_kill hC)⟩
  | .jp j' ps rec b k, cenv, hB, hC => by
    simp only [jpVarBoundCode, Nat.max_le] at hB
    simp only [rewriteJmp, jpVarBoundCode, Nat.max_le]
    exact ⟨hB.1, jpVarBoundCode_rewriteJmp known j idx ci v b _ hB.2.1 (cenvBound_killAll hC),
      jpVarBoundCode_rewriteJmp known j idx ci v k _ hB.2.2 hC⟩
  | .jmp j' as, cenv, hB, hC => by
    simp only [rewriteJmp]
    split
    · cases has : as[idx]? with
      | none => exact hB
      | some a =>
        cases a with
        | var z =>
          dsimp only
          cases hl : lookupCtor z cenv with
          | none => exact hB
          | some p =>
            rcases p with ⟨ci', es⟩
            dsimp only; split
            · exact jpVarBoundArgs_replaceAt (hC z ci' es (lookupCtor_mem hl)) hB
            · exact hB
        | lit _ | erased => exact hB
    · exact hB
  | .case s alts d, cenv, hB, hC => by
    simp only [jpVarBoundCode, Nat.max_le] at hB
    simp only [rewriteJmp, jpVarBoundCode, Nat.max_le]
    exact ⟨hB.1, jpVarBoundAlts_rewriteJmp known j idx ci v alts cenv hB.2.1 hC,
      jpVarBoundOpt_rewriteJmp known j idx ci v d cenv hB.2.2 hC⟩
  | .ret _, _, hB, _ => hB
  | .tcall _ _, _, hB, _ => hB
  | .trap, _, hB, _ => hB

private theorem jpVarBoundAlts_rewriteJmp (known : Lam.Known) (j : JoinId) (idx : Nat)
    (ci : CtorInfo) (v : Nat) :
    ∀ (alts : List Alt) (cenv : CtorEnv),
      jpVarBoundAlts alts ≤ v → (∀ w ci' es, (w, ci', es) ∈ cenv → jpVarBoundArgs es ≤ v) →
      jpVarBoundAlts (rewriteJmpAlts known j idx ci cenv alts) ≤ v
  | [], _, _, _ => Nat.zero_le _
  | .mk ak ab :: rest, cenv, hB, hC => by
    simp only [jpVarBoundAlts, Nat.max_le] at hB
    simp only [rewriteJmpAlts, jpVarBoundAlts, Nat.max_le]
    exact ⟨jpVarBoundCode_rewriteJmp known j idx ci v ab cenv hB.1 hC,
      jpVarBoundAlts_rewriteJmp known j idx ci v rest cenv hB.2 hC⟩

private theorem jpVarBoundOpt_rewriteJmp (known : Lam.Known) (j : JoinId) (idx : Nat)
    (ci : CtorInfo) (v : Nat) :
    ∀ (d : Option Code) (cenv : CtorEnv),
      jpVarBoundOpt d ≤ v → (∀ w ci' es, (w, ci', es) ∈ cenv → jpVarBoundArgs es ≤ v) →
      jpVarBoundOpt (rewriteJmpOpt known j idx ci cenv d) ≤ v
  | none, _, _, _ => Nat.zero_le _
  | some c, cenv, hB, hC => jpVarBoundCode_rewriteJmp known j idx ci v c cenv hB hC
end

private theorem findUnpackParamAux_spec {known : Lam.Known} {j : JoinId} {nParams : Nat}
    {b k : Code} {idx0 idx : Nat} {ps : List Var} {p : Var} {ci : CtorInfo}
    (h : findUnpackParamAux known j nParams b k idx0 ps = some (idx, p, ci)) :
    idx0 ≤ idx ∧ ps[idx - idx0]? = some p ∧
    ci.arity ≥ 1 ∧ ci.arity ≤ 16 ∧ ci.key ≠ .arr ∧ isNonNatCtor known ci = true ∧
    onlyDestructured p ci b = true ∧ checkJmps known j nParams idx ci [] k = true := by
  induction ps generalizing idx0 with
  | nil => simp [findUnpackParamAux] at h
  | cons x rest ih =>
    unfold findUnpackParamAux at h
    split at h
    · cases hinf : inferJpCtor known j nParams idx0 [] k with
      | none =>
        simp only [hinf] at h
        rcases ih h with ⟨hle, hget, hrest⟩
        refine ⟨by omega, ?_, hrest⟩
        have hsub : idx - idx0 = (idx - (idx0 + 1)) + 1 := by omega
        rw [hsub]; exact hget
      | some ci0 =>
        simp only [hinf] at h
        split at h
        · rename_i hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
          exact ⟨Nat.le_refl _, by simp, hcond.1.1.1.1.1, hcond.1.1.1.1.2, hcond.1.1.1.2,
            hcond.1.1.2, hcond.1.2, hcond.2⟩
        · rcases ih h with ⟨hle, hget, hrest⟩
          refine ⟨by omega, ?_, hrest⟩
          have hsub : idx - idx0 = (idx - (idx0 + 1)) + 1 := by omega
          rw [hsub]; exact hget
    · rcases ih h with ⟨hle, hget, hrest⟩
      refine ⟨by omega, ?_, hrest⟩
      have hsub : idx - idx0 = (idx - (idx0 + 1)) + 1 := by omega
      rw [hsub]; exact hget

private theorem findUnpackParam_spec {known : Lam.Known} {j : JoinId} {ps : List Var}
    {b k : Code} {idx : Nat} {p : Var} {ci : CtorInfo}
    (h : findUnpackParam known j ps b k = some (idx, p, ci)) :
    allDistinct ps = true ∧ ps[idx]? = some p ∧
    ci.arity ≥ 1 ∧ ci.arity ≤ 16 ∧ ci.key ≠ .arr ∧ isNonNatCtor known ci = true ∧
    onlyDestructured p ci b = true ∧ checkJmps known j ps.length idx ci [] k = true := by
  unfold findUnpackParam at h
  split at h
  · rename_i hdist
    rcases findUnpackParamAux_spec h with ⟨_, hget, hrest⟩
    exact ⟨hdist, by simpa using hget, hrest⟩
  · cases h

mutual
private theorem jpVarBoundCode_unpackJpCode (known : Lam.Known) :
    ∀ (c : Code) (nextV : Nat),
      jpVarBoundCode c ≤ nextV →
      jpVarBoundCode (unpackJpCode known nextV c).1 ≤ (unpackJpCode known nextV c).2 ∧
      nextV ≤ (unpackJpCode known nextV c).2
  | .bind x r k, nextV, hB => by
    simp only [jpVarBoundCode, Nat.max_le] at hB
    simp only [unpackJpCode]
    have hk := jpVarBoundCode_unpackJpCode known k nextV hB.2.2
    cases h : unpackJpCode known nextV k with
    | mk k' v1 =>
      rw [h] at hk
      simp only [jpVarBoundCode, Nat.max_le]
      exact ⟨⟨Nat.le_trans hB.1 hk.2, Nat.le_trans hB.2.1 hk.2, hk.1⟩, hk.2⟩
  | .jp j ps rec b k, nextV, hB => by
    simp only [jpVarBoundCode, Nat.max_le] at hB
    simp only [unpackJpCode]
    have hb := jpVarBoundCode_unpackJpCode known b nextV hB.2.1
    cases h1 : unpackJpCode known nextV b with
    | mk b1 v1 =>
      rw [h1] at hb
      have hk := jpVarBoundCode_unpackJpCode known k v1 (Nat.le_trans hB.2.2 hb.2)
      cases h2 : unpackJpCode known v1 k with
      | mk k1 v2 =>
        rw [h2] at hk
        cases rec with
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, jpVarBoundCode, Nat.max_le]
          exact ⟨⟨Nat.le_trans hB.1 (Nat.le_trans hb.2 hk.2), Nat.le_trans hb.1 hk.2, hk.1⟩,
            Nat.le_trans hb.2 hk.2⟩
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          cases hf : findUnpackParam known j ps b1 k1 with
          | none =>
            simp only [jpVarBoundCode, Nat.max_le]
            exact ⟨⟨Nat.le_trans hB.1 (Nat.le_trans hb.2 hk.2), Nat.le_trans hb.1 hk.2, hk.1⟩,
              Nat.le_trans hb.2 hk.2⟩
          | some triple =>
            rcases triple with ⟨idx, p, ci⟩
            rcases findUnpackParam_spec hf with ⟨_, _, _, _, _, _, hOD, _⟩
            simp only [jpVarBoundCode, Nat.max_le]
            refine ⟨⟨jpVarBoundList_replaceAt (jpVarBoundList_freshVars v2 ci.arity)
                (Nat.le_trans hB.1 (Nat.le_trans (Nat.le_trans hb.2 hk.2) (Nat.le_add_right _ _))),
              jpVarBoundCode_unpackBody p ci v2 b1 .leaf (Nat.le_trans hb.1 hk.2) hOD
                (fun _ _ h => by simp [Src.NatMap.get?] at h),
              Nat.le_trans (jpVarBoundCode_rewriteJmp known j idx ci v2 k1 [] hk.1 (fun _ _ _ hm => nomatch hm))
                (Nat.le_add_right _ _)⟩,
              Nat.le_trans (Nat.le_trans hb.2 hk.2) (Nat.le_add_right _ _)⟩
  | .case s alts d, nextV, hB => by
    simp only [jpVarBoundCode, Nat.max_le] at hB
    simp only [unpackJpCode]
    have ha := jpVarBoundAlts_unpackJpAlts known alts nextV hB.2.1
    cases h1 : unpackJpAlts known nextV alts with
    | mk alts' v1 =>
      rw [h1] at ha
      have hd := jpVarBoundOpt_unpackJpOpt known d v1 (Nat.le_trans hB.2.2 ha.2)
      cases h2 : unpackJpOpt known v1 d with
      | mk d' v2 =>
        rw [h2] at hd
        simp only [jpVarBoundCode, Nat.max_le]
        exact ⟨⟨Nat.le_trans hB.1 (Nat.le_trans ha.2 hd.2), Nat.le_trans ha.1 hd.2, hd.1⟩,
          Nat.le_trans ha.2 hd.2⟩
  | .jmp _ _, _, hB => ⟨hB, Nat.le_refl _⟩
  | .ret _, _, hB => ⟨hB, Nat.le_refl _⟩
  | .tcall _ _, _, hB => ⟨hB, Nat.le_refl _⟩
  | .trap, _, hB => ⟨hB, Nat.le_refl _⟩

private theorem jpVarBoundAlts_unpackJpAlts (known : Lam.Known) :
    ∀ (alts : List Alt) (nextV : Nat),
      jpVarBoundAlts alts ≤ nextV →
      jpVarBoundAlts (unpackJpAlts known nextV alts).1 ≤ (unpackJpAlts known nextV alts).2 ∧
      nextV ≤ (unpackJpAlts known nextV alts).2
  | [], _, _ => ⟨Nat.zero_le _, Nat.le_refl _⟩
  | .mk ak ab :: rest, nextV, hB => by
    simp only [jpVarBoundAlts, Nat.max_le] at hB
    simp only [unpackJpAlts]
    have hb := jpVarBoundCode_unpackJpCode known ab nextV hB.1
    cases h1 : unpackJpCode known nextV ab with
    | mk ab' v1 =>
      rw [h1] at hb
      have hr := jpVarBoundAlts_unpackJpAlts known rest v1 (Nat.le_trans hB.2 hb.2)
      cases h2 : unpackJpAlts known v1 rest with
      | mk rest' v2 =>
        rw [h2] at hr
        simp only [jpVarBoundAlts, Nat.max_le]
        exact ⟨⟨Nat.le_trans hb.1 hr.2, hr.1⟩, Nat.le_trans hb.2 hr.2⟩

private theorem jpVarBoundOpt_unpackJpOpt (known : Lam.Known) :
    ∀ (d : Option Code) (nextV : Nat),
      jpVarBoundOpt d ≤ nextV →
      jpVarBoundOpt (unpackJpOpt known nextV d).1 ≤ (unpackJpOpt known nextV d).2 ∧
      nextV ≤ (unpackJpOpt known nextV d).2
  | none, _, _ => ⟨Nat.zero_le _, Nat.le_refl _⟩
  | some c, nextV, hB => by
    simp only [unpackJpOpt]
    have hc := jpVarBoundCode_unpackJpCode known c nextV hB
    cases h1 : unpackJpCode known nextV c with
    | mk c' v1 => rw [h1] at hc; exact hc
end

/-! ### Lemma A: Exact-clock equivalence for `unpackBody` on a fixed program `Q` -/

private structure EnvUnpack (base : Nat) (p : Var) (ci : CtorInfo) (vs : List Val)
    (al : Src.NatMap Var) (ρ₁ ρ₂ : Env) : Prop where
  hp : ρ₁.get? p = some (.ctor ci vs)
  hlen : vs.length = ci.arity
  hfields : ∀ m < ci.arity, ρ₂.get? (base + m) = vs[m]?
  hagree : ∀ z < base, z ≠ p → ρ₁.get? z = ρ₂.get? (al.getD z z)
  halGe : ∀ x y, al.get? x = some y → base ≤ y

private theorem EnvUnpack.insert_both {base : Nat} {p : Var} {ci : CtorInfo} {vs : List Val}
    {al : Src.NatMap Var} {ρ₁ ρ₂ : Env} (h : EnvUnpack base p ci vs al ρ₁ ρ₂)
    {x : Var} (hxb : x < base) (hxp : x ≠ p) (v : Val) :
    EnvUnpack base p ci vs (al.erase x) (ρ₁.insert x v) (ρ₂.insert x v) where
  hp := by rw [Src.NatMap.get?_insert_ne _ _ (Ne.symm hxp)]; exact h.hp
  hlen := h.hlen
  hfields m hm := by
    have hne : base + m ≠ x := Nat.ne_of_gt (Nat.lt_of_lt_of_le hxb (Nat.le_add_right base m))
    rw [Src.NatMap.get?_insert_ne _ _ hne]; exact h.hfields m hm
  hagree z hzb hzp := by
    by_cases hzx : z = x
    · subst hzx
      simp only [Src.NatMap.getD, nm_get?_erase_self, Option.getD_none, Src.NatMap.get?_insert_self]
    · rw [Src.NatMap.get?_insert_ne _ _ hzx]
      simp only [Src.NatMap.getD, nm_get?_erase_ne hzx]
      cases halz : al.get? z with
      | none =>
        simp only [Option.getD_none]
        rw [Src.NatMap.get?_insert_ne _ _ hzx]
        simpa [Src.NatMap.getD, halz] using h.hagree z hzb hzp
      | some y =>
        simp only [Option.getD_some]
        have hge := h.halGe z y halz
        have hne : y ≠ x := Nat.ne_of_gt (Nat.lt_of_lt_of_le hxb hge)
        rw [Src.NatMap.get?_insert_ne _ _ hne]
        simpa [Src.NatMap.getD, halz] using h.hagree z hzb hzp
  halGe u y huy := by
    by_cases hux : u = x
    · subst hux; rw [nm_get?_erase_self] at huy; cases huy
    · rw [nm_get?_erase_ne hux] at huy; exact h.halGe u y huy

private theorem EnvUnpack.insert_proj {base : Nat} {p : Var} {ci : CtorInfo} {vs : List Val}
    {al : Src.NatMap Var} {ρ₁ ρ₂ : Env} (h : EnvUnpack base p ci vs al ρ₁ ρ₂)
    {x m : Var} (hxp : x ≠ p) (hm : m < ci.arity) {w : Val} (hw : vs[m]? = some w) :
    EnvUnpack base p ci vs (al.insert x (base + m)) (ρ₁.insert x w) ρ₂ where
  hp := by rw [Src.NatMap.get?_insert_ne _ _ (Ne.symm hxp)]; exact h.hp
  hlen := h.hlen
  hfields := h.hfields
  hagree z hzb hzp := by
    by_cases hzx : z = x
    · subst hzx
      rw [Src.NatMap.get?_insert_self]
      simp only [Src.NatMap.getD, Src.NatMap.get?_insert_self, Option.getD_some]
      rw [h.hfields m hm, hw]
    · rw [Src.NatMap.get?_insert_ne _ _ hzx]
      simp only [Src.NatMap.getD, Src.NatMap.get?_insert_ne _ _ hzx]
      exact h.hagree z hzb hzp
  halGe u y huy := by
    by_cases hux : u = x
    · subst hux; rw [Src.NatMap.get?_insert_self] at huy; cases huy; omega
    · rw [Src.NatMap.get?_insert_ne _ _ hux] at huy; exact h.halGe u y huy

private theorem EnvUnpack.bindAll_erase {base : Nat} {p : Var} {ci : CtorInfo} {vs : List Val} :
    ∀ {ps : List Var} {ws : List Val} {al : Src.NatMap Var} {ρ₁ ρ₂ : Env},
      EnvUnpack base p ci vs al ρ₁ ρ₂ →
      jpVarBoundList ps ≤ base → ps.contains p = false →
      ws.length = ps.length →
      EnvUnpack base p ci vs (eraseAllVar al ps) (bindAll ρ₁ ps ws) (bindAll ρ₂ ps ws)
  | [], [], _, _, _, h, _, _, _ => h
  | q :: qs, w :: ws, al, ρ₁, ρ₂, h, hB, hP, hLen => by
    simp only [jpVarBoundList, Nat.max_le] at hB
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hP
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
    simp only [eraseAllVar, bindAll]
    exact EnvUnpack.bindAll_erase (h.insert_both (Nat.lt_of_succ_le hB.1) (Ne.symm hP.1) w)
      hB.2 hP.2 hLen

private theorem EnvUnpack.evalArg {base : Nat} {p : Var} {ci : CtorInfo} {vs : List Val}
    {al : Src.NatMap Var} {ρ₁ ρ₂ : Env} (h : EnvUnpack base p ci vs al ρ₁ ρ₂)
    {a : Arg} (hB : jpVarBoundArg a ≤ base) (hNoP : argUsesVar p a = false) :
    Arg.eval ρ₁ a = Arg.eval ρ₂ (substVarArg al a) := by
  cases a with
  | var x =>
    simp only [argUsesVar, beq_eq_false_iff_ne] at hNoP
    simp only [Arg.eval, substVarArg]
    exact h.hagree x (Nat.lt_of_succ_le hB) hNoP
  | lit _ | erased => rfl

private theorem EnvUnpack.evalArgs {base : Nat} {p : Var} {ci : CtorInfo} {vs : List Val}
    {al : Src.NatMap Var} {ρ₁ ρ₂ : Env} (h : EnvUnpack base p ci vs al ρ₁ ρ₂)
    {as : List Arg} (hB : jpVarBoundArgs as ≤ base) (hNoP : argsUseVar p as = false) :
    Fir.evalArgs ρ₁ as = Fir.evalArgs ρ₂ (substVarArgs al as) := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    simp only [jpVarBoundArgs, Nat.max_le] at hB
    simp only [argsUseVar, Bool.or_eq_false_iff] at hNoP
    simp only [substVarArgs, Fir.evalArgs]
    rw [h.evalArg hB.1 hNoP.1, ih hB.2 hNoP.2]

private theorem EnvUnpack.evalRhs {Q : Program} {base : Nat} {p : Var} {ci : CtorInfo} {vs : List Val}
    {al : Src.NatMap Var} {ρ₁ ρ₂ : Env} (h : EnvUnpack base p ci vs al ρ₁ ρ₂)
    {r : Rhs} (hB : jpVarBoundRhs r ≤ base) (hNoP : rhsUsesVar p r = false) :
    Fir.evalRhs Q ρ₁ r = Fir.evalRhs Q ρ₂ (substVarRhs al r) := by
  cases r with
  | arg a => simp only [Fir.evalRhs, substVarRhs]; rw [h.evalArg hB hNoP]
  | ctor c as => simp only [Fir.evalRhs, substVarRhs]; rw [h.evalArgs hB hNoP]
  | proj y ck i =>
    simp only [rhsUsesVar, beq_eq_false_iff_ne] at hNoP
    simp only [Fir.evalRhs, substVarRhs]
    rw [h.hagree y (Nat.lt_of_succ_le hB) hNoP]
  | prim op as => simp only [Fir.evalRhs, substVarRhs]; rw [h.evalArgs hB hNoP]
  | call _ _ => rfl

private def JEntryUnpack (base : Nat) (p : Var) (ci : CtorInfo) (vs : List Val) (e₁ e₂ : JEntry) : Prop :=
  e₂.id = e₁.id ∧ e₂.charged = e₁.charged ∧ e₂.params = e₁.params ∧ e₂.isRec = e₁.isRec ∧
  jpVarBoundList e₁.params ≤ base ∧ jpVarBoundCode e₁.body ≤ base ∧
  onlyDestructured p ci e₁.body = true ∧ e₁.params.contains p = false ∧
  ∃ al, e₂.body = unpackBody p ci base (eraseAllVar al e₁.params) e₁.body ∧
    EnvUnpack base p ci vs al e₁.env e₂.env

private inductive JUnpackStack (base : Nat) (p : Var) (ci : CtorInfo) (vs : List Val)
    (tail : List JEntry) : List JEntry → List JEntry → Prop where
  | base : JUnpackStack base p ci vs tail tail tail
  | cons {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry} :
      JEntryUnpack base p ci vs e₁ e₂ →
      JUnpackStack base p ci vs tail r₁ r₂ →
      JUnpackStack base p ci vs tail (e₁ :: r₁) (e₂ :: r₂)

private theorem JUnpackStack.after_cons {base : Nat} {p : Var} {ci : CtorInfo} {vs : List Val}
    {tail : List JEntry} {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JEntryUnpack base p ci vs e₁ e₂) (hr : JUnpackStack base p ci vs tail r₁ r₂) :
    JUnpackStack base p ci vs tail (e₁.after r₁) (e₂.after r₂) := by
  obtain ⟨hid, _, hps, hrec, hBp, hBb, hOD, hP, hEx⟩ := he
  simp only [JEntry.after, hrec]
  cases hrec1 : e₁.isRec with
  | false => exact hr
  | true => exact .cons ⟨hid, rfl, hps, rfl, hBp, hBb, hOD, hP, hEx⟩ hr

private theorem lookupJ_unpack {base : Nat} {p : Var} {ci : CtorInfo} {vs : List Val}
    {tail : List JEntry} (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, JUnpackStack base p ci vs tail J₁ J₂ →
      lookupJ j J₁ = lookupJ j J₂ ∨
      ∃ e₁ r₁ e₂ r₂, lookupJ j J₁ = some (e₁, r₁) ∧ lookupJ j J₂ = some (e₂, r₂) ∧
        JEntryUnpack base p ci vs e₁ e₂ ∧ JUnpackStack base p ci vs tail r₁ r₂
  | _, _, .base => .inl rfl
  | e₁ :: J₁, e₂ :: J₂, .cons he hrest => by
    simp only [lookupJ, he.1]
    split
    · exact .inr ⟨e₁, J₁, e₂, J₂, rfl, rfl, he, hrest⟩
    · exact lookupJ_unpack j hrest

private theorem eval_unpackBody_step (Q : Program) (base : Nat) (p : Var) (ci : CtorInfo) (vs : List Val)
    (tail : List JEntry) (k : Nat)
    (hSmall : ∀ k0, k = k0 + 1 → ∀ c al ρ₁ ρ₂ J₁ J₂,
      jpVarBoundCode c ≤ base → onlyDestructured p ci c = true →
      EnvUnpack base p ci vs al ρ₁ ρ₂ → JUnpackStack base p ci vs tail J₁ J₂ →
      eval Q k0 ρ₁ J₁ c = eval Q k0 ρ₂ J₂ (unpackBody p ci base al c)) :
    ∀ m c al ρ₁ ρ₂ J₁ J₂,
      c.size + jweight J₁ ≤ m → jpVarBoundCode c ≤ base → onlyDestructured p ci c = true →
      EnvUnpack base p ci vs al ρ₁ ρ₂ → JUnpackStack base p ci vs tail J₁ J₂ →
      eval Q k ρ₁ J₁ c = eval Q k ρ₂ J₂ (unpackBody p ci base al c) := by
  intro m; induction m with
  | zero => intro c _ _ _ J₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c al ρ₁ ρ₂ J₁ J₂ hm hB hOD hEnv hJ
    cases c with
    | bind x r body =>
      simp only [jpVarBoundCode, Nat.max_le] at hB
      have hSz : body.size + jweight J₁ ≤ m := by simp [Code.size] at hm; omega
      cases r with
      | proj y ck idx =>
        simp only [unpackBody]
        simp only [onlyDestructured, Bool.and_eq_true, bne_iff_ne] at hOD
        by_cases hyp : y = p
        · subst hyp
          simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOD ⊢
          rcases hOD with ⟨⟨hxp, hck, hidx⟩, hODk⟩
          subst hck
          have hlt : idx < vs.length := by rw [hEnv.hlen]; exact hidx
          cases hget : vs[idx]? with
          | none =>
            have := List.getElem?_eq_none_iff.mp hget; omega
          | some w =>
            rw [eval_bind_proj]
            have hr : evalRhs Q ρ₁ (.proj y ci.key idx) = .ok w := by
              simp [evalRhs, hEnv.hp, Val.asCtor, hget, Result.ofOption]
            rw [hr, Result.bind_ok]
            exact ih body _ _ _ J₁ J₂ hSz hB.2.2 hODk (hEnv.insert_proj hxp hidx hget) hJ
        · simp only [beq_eq_false_iff_ne.mpr hyp, Bool.false_eq_true, ↓reduceIte]
          rcases hOD with ⟨⟨hxp, _⟩, hODk⟩
          rw [eval_bind_proj, eval_bind_proj]
          have hr : evalRhs Q ρ₁ (.proj y ck idx) = evalRhs Q ρ₂ (.proj (al.getD y y) ck idx) := by
            simp only [evalRhs, hEnv.hagree y (Nat.lt_of_succ_le hB.2.1) hyp]
          rw [hr]
          cases evalRhs Q ρ₂ (.proj (al.getD y y) ck idx) with
          | ok v =>
            simp only [Result.bind_ok]
            exact ih body _ _ _ J₁ J₂ hSz hB.2.2 hODk (hEnv.insert_both (Nat.lt_of_succ_le hB.1) hxp v) hJ
          | timeout | resource _ | trap | stuck => rfl
      | call g as =>
        simp only [unpackBody, substVarRhs]
        simp only [onlyDestructured, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hOD
        rcases hOD with ⟨⟨hxp, hNoP⟩, hODk⟩
        rw [eval_bindCall, eval_bindCall, hEnv.evalArgs hB.2.1 hNoP]
        cases evalArgs ρ₂ (substVarArgs al as) with
        | none => rfl
        | some ws =>
          simp only [Result.ofOption, Result.bind_ok]
          cases evalCall Q k g ws with
          | ok v =>
            simp only [Result.bind_ok]
            exact ih body _ _ _ J₁ J₂ hSz hB.2.2 hODk (hEnv.insert_both (Nat.lt_of_succ_le hB.1) hxp v) hJ
          | timeout | resource _ | trap | stuck => rfl
      | arg a =>
        simp only [unpackBody, substVarRhs]
        simp only [onlyDestructured, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hOD
        rcases hOD with ⟨⟨hxp, hNoP⟩, hODk⟩
        rw [eval_bind_arg, eval_bind_arg]
        have hr : evalRhs Q ρ₁ (.arg a) = evalRhs Q ρ₂ (.arg (substVarArg al a)) := hEnv.evalRhs hB.2.1 hNoP
        rw [hr]
        cases evalRhs Q ρ₂ (.arg (substVarArg al a)) with
        | ok v =>
          simp only [Result.bind_ok]
          exact ih body _ _ _ J₁ J₂ hSz hB.2.2 hODk (hEnv.insert_both (Nat.lt_of_succ_le hB.1) hxp v) hJ
        | timeout | resource _ | trap | stuck => rfl
      | ctor c as =>
        simp only [unpackBody, substVarRhs]
        simp only [onlyDestructured, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hOD
        rcases hOD with ⟨⟨hxp, hNoP⟩, hODk⟩
        rw [eval_bind_ctor, eval_bind_ctor]
        have hr : evalRhs Q ρ₁ (.ctor c as) = evalRhs Q ρ₂ (.ctor c (substVarArgs al as)) := hEnv.evalRhs hB.2.1 hNoP
        rw [hr]
        cases evalRhs Q ρ₂ (.ctor c (substVarArgs al as)) with
        | ok v =>
          simp only [Result.bind_ok]
          exact ih body _ _ _ J₁ J₂ hSz hB.2.2 hODk (hEnv.insert_both (Nat.lt_of_succ_le hB.1) hxp v) hJ
        | timeout | resource _ | trap | stuck => rfl
      | prim op as =>
        simp only [unpackBody, substVarRhs]
        simp only [onlyDestructured, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hOD
        rcases hOD with ⟨⟨hxp, hNoP⟩, hODk⟩
        rw [eval_bind_prim, eval_bind_prim]
        have hr : evalRhs Q ρ₁ (.prim op as) = evalRhs Q ρ₂ (.prim op (substVarArgs al as)) := hEnv.evalRhs hB.2.1 hNoP
        rw [hr]
        cases evalRhs Q ρ₂ (.prim op (substVarArgs al as)) with
        | ok v =>
          simp only [Result.bind_ok]
          exact ih body _ _ _ J₁ J₂ hSz hB.2.2 hODk (hEnv.insert_both (Nat.lt_of_succ_le hB.1) hxp v) hJ
        | timeout | resource _ | trap | stuck => rfl
    | jp j ps rec b body =>
      simp only [jpVarBoundCode, Nat.max_le] at hB
      simp only [onlyDestructured, Bool.and_eq_true, Bool.not_eq_true'] at hOD
      simp only [unpackBody]
      rw [eval_jp, eval_jp]
      have he : JEntryUnpack base p ci vs
          { id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec }
          { id := j, charged := false, env := ρ₂, params := ps,
            body := unpackBody p ci base (eraseAllVar al ps) b, isRec := rec } :=
        ⟨rfl, rfl, rfl, rfl, hB.1, hB.2.1, hOD.1.2, hOD.1.1, al, rfl, hEnv⟩
      exact ih body al ρ₁ ρ₂ _ _ (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega)
        hB.2.2 hOD.2 hEnv (.cons he hJ)
    | jmp j as =>
      simp only [onlyDestructured, Bool.not_eq_true'] at hOD
      simp only [unpackBody]
      rw [eval_jmp, eval_jmp, hEnv.evalArgs hB hOD]
      rcases lookupJ_unpack j hJ with hEq | ⟨e₁, r₁, e₂, r₂, h1, h2, he, hrest⟩
      · rw [hEq]
      · rw [h1, h2]
        cases evalArgs ρ₂ (substVarArgs al as) with
        | none => rfl
        | some ws =>
          simp only [Result.ofOption, Result.bind_ok, jumpTo]
          have hafter := JUnpackStack.after_cons he hrest
          obtain ⟨_, hchg, hps, _, hBp, hBb, hODb, hP, al', hbody, hEnvE⟩ := he
          rw [hchg, hps, hbody]
          by_cases hlen : ws.length = e₁.params.length
          · simp only [hlen, ↓reduceIte]
            have hEnvB := hEnvE.bindAll_erase hBp hP hlen
            cases hc : e₁.charged with
            | true =>
              simp only [↓reduceIte]
              cases k with
              | zero => rfl
              | succ k0 =>
                simp only [Sem.later_succ]
                exact hSmall k0 rfl e₁.body _ _ _ _ _ hBb hODb hEnvB hafter
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hw := lookupJ_weight j h1
              have hwa := e₁.jweight_after r₁
              exact ih e₁.body _ _ _ _ _
                (by simp [Code.size, JEntry.weight, hc] at hm hw ⊢; omega) hBb hODb hEnvB hafter
          · simp only [hlen, ↓reduceIte]
    | case y alts d =>
      simp only [jpVarBoundCode, Nat.max_le] at hB
      simp only [unpackBody]
      by_cases hyp : y = p
      · subst hyp
        simp only [beq_self_eq_true, ↓reduceIte]
        simp only [onlyDestructured, beq_self_eq_true, ↓reduceIte] at hOD
        rw [eval_case, hEnv.hp]
        simp only [Result.ofOption, Result.bind_ok, Val.asCtor]
        have hFind : ∀ (as' : List Alt),
            Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
            jpVarBoundAlts as' ≤ base → onlyDestructuredFindAlt y ci as' d = true →
            evalAlts Q k ρ₁ J₁ ci.key as' d = eval Q k ρ₂ J₂ (unpackBodyFindAlt y ci base al as' d) := by
          intro as'; induction as' with
          | nil =>
            intro hsz _ hOD'
            rw [evalAlts_nil]
            cases d with
            | none => simp [onlyDestructuredFindAlt] at hOD'
            | some dc =>
              simp only [unpackBodyFindAlt, onlyDestructuredFindAlt] at hOD' ⊢
              exact ih dc al ρ₁ ρ₂ J₁ J₂ (by simp [Code.optSize] at hsz; omega) hB.2.2 hOD' hEnv hJ
          | cons a rest ihR =>
            intro hsz hBa hOD'
            cases a with
            | mk ak ab =>
              simp only [jpVarBoundAlts, Nat.max_le] at hBa
              rw [evalAlts_cons]
              simp only [unpackBodyFindAlt, onlyDestructuredFindAlt] at hOD' ⊢
              by_cases hEq : ak = ci.key
              · simp only [hEq, ↓reduceIte] at hOD' ⊢
                exact ih ab al ρ₁ ρ₂ J₁ J₂ (by simp [Code.altsSize] at hsz; omega) hBa.1 hOD' hEnv hJ
              · simp only [hEq, ↓reduceIte] at hOD' ⊢
                exact ihR (by simp [Code.altsSize] at hsz; omega) hBa.2 hOD'
        exact hFind alts (by simp [Code.size] at hm; omega) hB.2.1 hOD
      · simp only [beq_eq_false_iff_ne.mpr hyp, Bool.false_eq_true, ↓reduceIte]
        simp only [onlyDestructured, beq_eq_false_iff_ne.mpr hyp, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true] at hOD
        rw [eval_case, eval_case, hEnv.hagree y (Nat.lt_of_succ_le hB.1) hyp]
        cases ρ₂.get? (al.getD y y) with
        | none => rfl
        | some vy =>
          simp only [Result.ofOption, Result.bind_ok]
          cases vy.asCtor Q.known with
          | none => rfl
          | some pair =>
            have hAlts : ∀ (as' : List Alt),
                Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
                jpVarBoundAlts as' ≤ base → onlyDestructuredAlts p ci as' = true →
                evalAlts Q k ρ₁ J₁ pair.1 as' d =
                  evalAlts Q k ρ₂ J₂ pair.1 (unpackBodyAlts p ci base al as') (unpackBodyOpt p ci base al d) := by
              intro as'; induction as' with
              | nil =>
                intro hsz _ _
                simp only [unpackBodyAlts]; rw [evalAlts_nil, evalAlts_nil]
                cases d with
                | none => simp [unpackBodyOpt]
                | some dc =>
                  simp only [unpackBodyOpt, onlyDestructuredOpt] at hOD ⊢
                  exact ih dc al ρ₁ ρ₂ J₁ J₂ (by simp [Code.optSize] at hsz; omega) hB.2.2 hOD.2 hEnv hJ
              | cons a rest ihR =>
                intro hsz hBa hODa
                cases a with
                | mk ak ab =>
                  simp only [jpVarBoundAlts, Nat.max_le] at hBa
                  simp only [onlyDestructuredAlts, Bool.and_eq_true] at hODa
                  simp only [unpackBodyAlts]; rw [evalAlts_cons, evalAlts_cons]
                  split
                  · exact ih ab al ρ₁ ρ₂ J₁ J₂ (by simp [Code.altsSize] at hsz; omega) hBa.1 hODa.1 hEnv hJ
                  · exact ihR (by simp [Code.altsSize] at hsz; omega) hBa.2 hODa.2
            exact hAlts alts (by simp [Code.size] at hm; omega) hB.2.1 hOD.1
    | ret a =>
      simp only [onlyDestructured, Bool.not_eq_true'] at hOD
      simp only [unpackBody]
      rw [eval_ret, eval_ret, hEnv.evalArg hB hOD]
    | tcall g as =>
      simp only [onlyDestructured, Bool.not_eq_true'] at hOD
      simp only [unpackBody]
      rw [eval_tcall, eval_tcall, hEnv.evalArgs hB hOD]
    | trap => simp only [unpackBody]; rw [eval_trap, eval_trap]

private theorem eval_unpackBody_eq (Q : Program) (base : Nat) (p : Var) (ci : CtorInfo) (vs : List Val)
    (tail : List JEntry) :
    ∀ k c al ρ₁ ρ₂ J₁ J₂,
      jpVarBoundCode c ≤ base → onlyDestructured p ci c = true →
      EnvUnpack base p ci vs al ρ₁ ρ₂ → JUnpackStack base p ci vs tail J₁ J₂ →
      eval Q k ρ₁ J₁ c = eval Q k ρ₂ J₂ (unpackBody p ci base al c) := by
  intro k; induction k with
  | zero =>
    intro c al ρ₁ ρ₂ J₁ J₂ hB hOD hEnv hJ
    exact eval_unpackBody_step Q base p ci vs tail 0 (fun _ h => nomatch h)
      (c.size + jweight J₁) c al ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hB hOD hEnv hJ
  | succ k0 ih =>
    intro c al ρ₁ ρ₂ J₁ J₂ hB hOD hEnv hJ
    exact eval_unpackBody_step Q base p ci vs tail (k0 + 1) (fun k' hk => by cases hk; exact ih)
      (c.size + jweight J₁) c al ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hB hOD hEnv hJ

/-! ### `bindAll` with `replaceAt` and `freshVars` -/

private theorem bindAll_append (ρ : Env) :
    ∀ (xs ys : List Var) (vs ws : List Val),
      vs.length = xs.length →
      bindAll ρ (xs ++ ys) (vs ++ ws) = bindAll (bindAll ρ xs vs) ys ws
  | [], _, [], _, _ => rfl
  | x :: xs, ys, v :: vs, ws, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    exact bindAll_append (ρ.insert x v) xs ys vs ws h
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

private theorem bindAll_freshVars_get?_ge (ρ : Env) (base : Nat) :
    ∀ (k : Nat) (ws : List Val) (m : Nat),
      ws.length = k → m < k →
      (bindAll ρ ((List.range k).map (base + ·)) ws).get? (base + m) = ws[m]? := by
  suffices ∀ (k start : Nat) (ρ' : Env) (ws : List Val) (m : Nat),
      ws.length = k → m < k →
      (bindAll ρ' ((List.range' start k).map (base + ·)) ws).get? (base + (start + m)) = ws[m]? by
    intro k ws m hlen hm
    have h := this k 0 ρ ws m hlen hm
    simpa [List.range_eq_range'] using h
  intro k; induction k with
  | zero => intro _ _ _ _ _ hm; omega
  | succ k ih =>
    intro start ρ' ws m hlen hm
    cases ws with
    | nil => simp at hlen
    | cons w rest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.range'_succ, List.map_cons, bindAll]
      cases m with
      | zero =>
        simp only [Nat.add_zero, List.getElem?_cons_zero]
        have hnot : ∀ (len s : Nat) (ρ'' : Env) (us : List Val) (t : Nat),
            t < s → (bindAll ρ'' ((List.range' s len).map (base + ·)) us).get? (base + t) = ρ''.get? (base + t) := by
          intro len; induction len with
          | zero => intro _ _ _ _ _; rfl
          | succ l ihl =>
            intro s ρ'' us t ht
            cases us with
            | nil => rfl
            | cons u us' =>
              simp only [List.range'_succ, List.map_cons, bindAll]
              rw [ihl (s + 1) _ us' t (by omega), Src.NatMap.get?_insert_ne _ _ (by omega)]
        rw [hnot k (start + 1) _ rest start (by omega), Src.NatMap.get?_insert_self]
      | succ m' =>
        have hEq : start + (m' + 1) = (start + 1) + m' := by omega
        rw [hEq, List.getElem?_cons_succ]
        exact ih (start + 1) (ρ'.insert (base + start) w) rest m' hlen (by omega)

private theorem bindAll_freshVars_get?_lt (ρ : Env) (base a : Nat) (ws : List Val) {z : Var}
    (hz : z < base) :
    (bindAll ρ (freshVars base a) ws).get? z = ρ.get? z := by
  have hgen : ∀ (xs : List Var) (ρ' : Env) (us : List Val),
      (∀ x ∈ xs, base ≤ x) → (bindAll ρ' xs us).get? z = ρ'.get? z := by
    intro xs; induction xs with
    | nil => intro _ _ _; rfl
    | cons x rest ih =>
      intro ρ' us hall
      cases us with
      | nil => rfl
      | cons u us' =>
        simp only [bindAll]
        have hxge : base ≤ x := hall x (List.mem_cons_self ..)
        have hne : z ≠ x := Nat.ne_of_lt (Nat.lt_of_lt_of_le hz hxge)
        rw [ih _ us' (fun y hy => hall y (List.mem_cons_of_mem _ hy)),
          Src.NatMap.get?_insert_ne _ _ hne]
  exact hgen (freshVars base a) ρ ws (fun _ hx => mem_freshVars_ge hx)

private theorem bindAll_get?_not_mem (ρ : Env) :
    ∀ (xs : List Var) (vs : List Val) {z : Var},
      xs.contains z = false → (bindAll ρ xs vs).get? z = ρ.get? z
  | [], _, _, _ => rfl
  | x :: xs, [], _, _ => rfl
  | x :: xs, v :: vs, z, hz => by
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hz
    simp only [bindAll]
    rw [bindAll_get?_not_mem _ xs vs hz.2, Src.NatMap.get?_insert_ne _ _ hz.1]

private theorem bindAll_agree_below {base : Nat} {p : Var} :
    ∀ (ps : List Var) (vs : List Val) (ρ₁ ρ₂ : Env),
      (∀ z < base, z ≠ p → ρ₁.get? z = ρ₂.get? z) →
      ∀ z < base, z ≠ p → (bindAll ρ₁ ps vs).get? z = (bindAll ρ₂ ps vs).get? z
  | [], _, _, _, h, z, hzb, hzp => h z hzb hzp
  | _ :: _, [], _, _, h, z, hzb, hzp => h z hzb hzp
  | q :: qs, v :: vs, ρ₁, ρ₂, h, z, hzb, hzp =>
    bindAll_agree_below qs vs (ρ₁.insert q v) (ρ₂.insert q v) (fun u hub hup => by
      by_cases huq : u = q
      · subst huq; rw [Src.NatMap.get?_insert_self, Src.NatMap.get?_insert_self]
      · rw [Src.NatMap.get?_insert_ne _ _ huq, Src.NatMap.get?_insert_ne _ _ huq]; exact h u hub hup)
      z hzb hzp

private theorem length_replaceAt {α : Type} :
    ∀ (idx : Nat) (repl xs : List α), idx < xs.length →
      (replaceAt idx repl xs).length = xs.length - 1 + repl.length
  | 0, repl, _ :: rest, _ => by simp [replaceAt]; omega
  | n + 1, repl, _ :: rest, h => by
    simp only [List.length_cons] at h
    simp only [replaceAt, List.length_cons, length_replaceAt n repl rest (by omega)]
    omega
  | _, _, [], h => by simp at h

private theorem bindAll_replaceAt_unpack {base : Nat} {p : Var} {ci : CtorInfo} {ws : List Val} :
    ∀ (idx : Nat) (ps : List Var) (vs : List Val) (ρ0 : Env),
      allDistinct ps = true → ps[idx]? = some p → jpVarBoundList ps ≤ base →
      vs.length = ps.length → vs[idx]? = some (.ctor ci ws) → ws.length = ci.arity →
      (replaceAt idx ws vs).length = (replaceAt idx (freshVars base ci.arity) ps).length ∧
      EnvUnpack base p ci ws .leaf (bindAll ρ0 ps vs)
        (bindAll ρ0 (replaceAt idx (freshVars base ci.arity) ps) (replaceAt idx ws vs))
  | 0, q :: qs, v :: vs, ρ0, hdist, hgetP, hB, hlen, hgetV, hws => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hgetP hgetV
    subst hgetP; subst hgetV
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    simp only [jpVarBoundList, Nat.max_le] at hB
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [replaceAt]
    refine ⟨by simp [length_freshVars, hws, hlen], ?_⟩
    rw [bindAll_append _ (freshVars base ci.arity) qs ws vs (by rw [length_freshVars, hws])]
    simp only [bindAll]
    refine
      { hp := by rw [bindAll_get?_not_mem _ qs vs hdist.1, Src.NatMap.get?_insert_self]
        hlen := hws
        hfields := fun m hm => by
          have hnot : qs.contains (base + m) = false := by
            cases hc : qs.contains (base + m) with
            | false => rfl
            | true =>
              have hlt : base + m < jpVarBoundList qs := jpVarBoundList_mem (List.contains_iff_mem.mp hc)
              have hle : jpVarBoundList qs ≤ base := hB.2
              omega
          rw [bindAll_get?_not_mem _ qs vs hnot]
          exact bindAll_freshVars_get?_ge ρ0 base ci.arity ws m hws hm
        hagree := fun z hzb hzp => by
          simp only [Src.NatMap.getD, Src.NatMap.get?]
          refine bindAll_agree_below qs vs (ρ0.insert q (.ctor ci ws))
            (bindAll ρ0 (freshVars base ci.arity) ws) (fun u hub hup => ?_) z hzb hzp
          rw [Src.NatMap.get?_insert_ne _ _ hup, bindAll_freshVars_get?_lt ρ0 base ci.arity ws hub]
        halGe := fun _ _ h => by simp [Src.NatMap.get?] at h }
  | n + 1, q :: qs, v :: vs, ρ0, hdist, hgetP, hB, hlen, hgetV, hws => by
    simp only [List.getElem?_cons_succ] at hgetP hgetV
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    simp only [jpVarBoundList, Nat.max_le] at hB
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [replaceAt, List.length_cons, bindAll]
    have hrec := bindAll_replaceAt_unpack n qs vs (ρ0.insert q v) hdist.2 hgetP hB.2 hlen hgetV hws
    exact ⟨by omega, hrec.2⟩
  | _, [], _, _, _, hgetP, _, _, _, _ => by simp at hgetP
  | _, _ :: _, [], _, _, _, _, hlen, _, _ => by simp at hlen

/-! ### Lemma B: Exact-clock equivalence for `rewriteJmp` on a fixed program `Q` -/

private def CenvOk (ρ : Env) (cenv : CtorEnv) : Prop :=
  ∀ z ci es, (z, ci, es) ∈ cenv →
    ∃ ws, ρ.get? z = some (.ctor ci ws) ∧ evalArgs ρ es = some ws ∧ ws.length = ci.arity

private theorem evalArg_insert_not_uses {ρ : Env} {x : Var} {v : Val} {a : Arg}
    (h : argUsesVar x a = false) : Arg.eval (ρ.insert x v) a = Arg.eval ρ a := by
  cases a with
  | var y =>
    simp only [argUsesVar, beq_eq_false_iff_ne] at h
    exact Src.NatMap.get?_insert_ne ρ v h
  | lit _ | erased => rfl

private theorem evalArgs_insert_not_uses {ρ : Env} {x : Var} {v : Val} {as : List Arg}
    (h : argsUseVar x as = false) : evalArgs (ρ.insert x v) as = evalArgs ρ as := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    simp only [argsUseVar, Bool.or_eq_false_iff] at h
    simp only [evalArgs, evalArg_insert_not_uses h.1, ih h.2]

private theorem CenvOk.kill {ρ : Env} {cenv : CtorEnv} (h : CenvOk ρ cenv) (x : Var) (v : Val) :
    CenvOk (ρ.insert x v) (cenvKill cenv x) := by
  intro z ci es hm
  simp only [cenvKill, List.mem_filter, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hm
  rcases h z ci es hm.1 with ⟨ws, hgz, hes, hlen⟩
  refine ⟨ws, ?_, ?_, hlen⟩
  · rw [Src.NatMap.get?_insert_ne _ _ hm.2.1]; exact hgz
  · rw [evalArgs_insert_not_uses hm.2.2]; exact hes

private theorem CenvOk.bind {known : Lam.Known} {ρ : Env} {cenv : CtorEnv} (h : CenvOk ρ cenv)
    {x : Var} {ci : CtorInfo} {es : List Arg} {ws : List Val}
    (hes : evalArgs ρ es = some ws) (hlen : ws.length = ci.arity) :
    CenvOk (ρ.insert x (.ctor ci ws)) (cenvBind known cenv x ci es) := by
  intro z ci' es' hm
  unfold cenvBind at hm; dsimp only at hm
  split at hm
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rcases List.mem_cons.mp hm with heq | hrest
    · cases heq
      exact ⟨ws, Src.NatMap.get?_insert_self .., by rw [evalArgs_insert_not_uses hcond.1.1.1.1.1, hes], hlen⟩
    · exact h.kill x (.ctor ci ws) z ci' es' hrest
  · exact h.kill x (.ctor ci ws) z ci' es' hm

private theorem CenvOk.killAll {ρ : Env} {cenv : CtorEnv} (h : CenvOk ρ cenv) :
    ∀ (ps : List Var) (ws : List Val), CenvOk (bindAll ρ ps ws) (cenvKillAll cenv ps) := by
  intro ps ws z ci es hm
  simp only [cenvKillAll, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
  rcases h z ci es hm.1 with ⟨us, hgz, hes, hlen⟩
  have hEval : ∀ (qs : List Var) (vs : List Val) (ρ' : Env),
      qs.any (fun p => argsUseVar p es) = false →
      evalArgs (bindAll ρ' qs vs) es = evalArgs ρ' es := by
    intro qs; induction qs with
    | nil => intro _ _ _; rfl
    | cons q rest ih =>
      intro vs ρ' hany
      cases vs with
      | nil => rfl
      | cons v vs' =>
        simp only [List.any_cons, Bool.or_eq_false_iff] at hany
        simp only [bindAll]
        rw [ih vs' _ hany.2, evalArgs_insert_not_uses hany.1]
  exact ⟨us, by rw [bindAll_get?_not_mem _ ps ws hm.2.1]; exact hgz, by rw [hEval ps ws ρ hm.2.2]; exact hes, hlen⟩

private theorem evalArgs_append (ρ : Env) :
    ∀ (as bs : List Arg),
      evalArgs ρ (as ++ bs) =
        match evalArgs ρ as, evalArgs ρ bs with
        | some vs, some ws => some (vs ++ ws)
        | _, _ => none
  | [], bs => by simp only [List.nil_append, evalArgs]; cases evalArgs ρ bs <;> simp
  | a :: as, bs => by
    simp only [List.cons_append, evalArgs, evalArgs_append ρ as bs]
    cases Arg.eval ρ a with
    | none => rfl
    | some v =>
      cases evalArgs ρ as with
      | none => rfl
      | some vs =>
        cases evalArgs ρ bs <;> rfl

private theorem evalArgs_len {ρ : Env} :
    ∀ {as : List Arg} {vs : List Val}, evalArgs ρ as = some vs → vs.length = as.length
  | [], _, h => by simp [evalArgs] at h; subst h; rfl
  | a :: rest, _, h => by
    simp only [evalArgs] at h
    cases ha : Arg.eval ρ a with
    | none => simp [ha] at h
    | some v =>
      cases hr : evalArgs ρ rest with
      | none => simp [ha, hr] at h
      | some vs =>
        simp [ha, hr] at h; subst h
        simp [evalArgs_len hr]

private theorem evalArgs_replaceAt {ρ : Env} {z : Var} {ci : CtorInfo} {es : List Arg} {ws : List Val}
    (hgz : ρ.get? z = some (.ctor ci ws)) (hes : evalArgs ρ es = some ws) :
    ∀ (idx : Nat) (as : List Arg), as[idx]? = some (.var z) →
      match evalArgs ρ as with
      | none => evalArgs ρ (replaceAt idx es as) = none
      | some vs =>
        evalArgs ρ (replaceAt idx es as) = some (replaceAt idx ws vs) ∧
        vs.length = as.length ∧ vs[idx]? = some (.ctor ci ws)
  | 0, a :: rest, hget => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
    simp only [replaceAt, evalArgs, Arg.eval, hgz, evalArgs_append, hes]
    cases hrest : evalArgs ρ rest with
    | none => rfl
    | some vs =>
      refine ⟨rfl, ?_, by simp⟩
      have hlen := evalArgs_len hrest
      simp [hlen]
  | n + 1, a :: rest, hget => by
    simp only [List.getElem?_cons_succ] at hget
    have ih := evalArgs_replaceAt hgz hes n rest hget
    simp only [replaceAt, evalArgs]
    cases ha : Arg.eval ρ a with
    | none => rfl
    | some v =>
      cases hrest : evalArgs ρ rest with
      | none => rw [hrest] at ih; simp [ih]
      | some vs =>
        rw [hrest] at ih
        rcases ih with ⟨heq, hlen, hgetV⟩
        simp only [heq, replaceAt, List.length_cons, List.getElem?_cons_succ]
        exact ⟨trivial, congrArg Nat.succ hlen, hgetV⟩
  | _, [], hget => by simp at hget

private inductive JRewriteRel (known : Lam.Known) (j : JoinId) (nParams idx : Nat) (ci : CtorInfo)
    (e₁ e₂ : JEntry) (rest : List JEntry) : List JEntry → List JEntry → Prop where
  | base : JRewriteRel known j nParams idx ci e₁ e₂ rest (e₁ :: rest) (e₂ :: rest)
  | cons {e' : JEntry} {cenv0 : CtorEnv} {J₁ J₂ : List JEntry} :
      e'.id ≠ j → CenvOk e'.env cenv0 →
      checkJmps known j nParams idx ci (cenvKillAll cenv0 e'.params) e'.body = true →
      JRewriteRel known j nParams idx ci e₁ e₂ rest J₁ J₂ →
      JRewriteRel known j nParams idx ci e₁ e₂ rest (e' :: J₁)
        ({ e' with body := rewriteJmp known j idx ci (cenvKillAll cenv0 e'.params) e'.body } :: J₂)

private theorem JRewriteRel.after_cons {known : Lam.Known} {j : JoinId} {nParams idx : Nat}
    {ci : CtorInfo} {e₁ e₂ e' : JEntry} {cenv0 : CtorEnv} {rest J₁ J₂ : List JEntry}
    (hne : e'.id ≠ j) (hc : CenvOk e'.env cenv0)
    (hchk : checkJmps known j nParams idx ci (cenvKillAll cenv0 e'.params) e'.body = true)
    (hr : JRewriteRel known j nParams idx ci e₁ e₂ rest J₁ J₂) :
    JRewriteRel known j nParams idx ci e₁ e₂ rest (e'.after J₁)
      (({ e' with body := rewriteJmp known j idx ci (cenvKillAll cenv0 e'.params) e'.body }).after J₂) := by
  simp only [JEntry.after]
  cases e'.isRec with
  | false => exact hr
  | true => exact .cons hne hc hchk hr

private theorem lookupJ_rewrite_self {known : Lam.Known} {j : JoinId} {nParams idx : Nat}
    {ci : CtorInfo} {e₁ e₂ : JEntry} {rest : List JEntry} (h1 : e₁.id = j) (h2 : e₂.id = j) :
    ∀ {J₁ J₂}, JRewriteRel known j nParams idx ci e₁ e₂ rest J₁ J₂ →
      lookupJ j J₁ = some (e₁, rest) ∧ lookupJ j J₂ = some (e₂, rest)
  | _, _, .base => by simp [lookupJ, h1, h2]
  | _, _, .cons hne _ _ hr => by
    simp only [lookupJ, hne, ↓reduceIte]
    exact lookupJ_rewrite_self h1 h2 hr

private theorem lookupJ_rewrite_ne {known : Lam.Known} {j j' : JoinId} {nParams idx : Nat}
    {ci : CtorInfo} {e₁ e₂ : JEntry} {rest : List JEntry} (h1 : e₁.id = j) (h2 : e₂.id = j) (hne : j' ≠ j) :
    ∀ {J₁ J₂}, JRewriteRel known j nParams idx ci e₁ e₂ rest J₁ J₂ →
      (lookupJ j' J₁ = lookupJ j' J₂ ∧
        ∀ e r, lookupJ j' J₁ = some (e, r) → lookupJ j' J₂ = some (e, r)) ∨
      ∃ e' cenv0 r₁ r₂,
        lookupJ j' J₁ = some (e', r₁) ∧
        lookupJ j' J₂ = some ({ e' with body := rewriteJmp known j idx ci (cenvKillAll cenv0 e'.params) e'.body }, r₂) ∧
        e'.id ≠ j ∧ CenvOk e'.env cenv0 ∧
        checkJmps known j nParams idx ci (cenvKillAll cenv0 e'.params) e'.body = true ∧
        JRewriteRel known j nParams idx ci e₁ e₂ rest r₁ r₂
  | _, _, .base => by
    have h1' : e₁.id ≠ j' := h1 ▸ Ne.symm hne
    have h2' : e₂.id ≠ j' := h2 ▸ Ne.symm hne
    exact .inl ⟨by simp [lookupJ, h1', h2'], fun e r h => by simpa [lookupJ, h1', h2'] using h⟩
  | _, _, .cons (e' := e') (cenv0 := cenv0) hne' hc hchk hr => by
    simp only [lookupJ]
    by_cases heq : e'.id = j'
    · subst heq; simp only [↓reduceIte]
      exact .inr ⟨e', cenv0, _, _, rfl, rfl, hne', hc, hchk, hr⟩
    · simp only [heq, ↓reduceIte]
      exact lookupJ_rewrite_ne h1 h2 hne hr

private theorem eval_rewriteJmp_step (Q : Program) (j : JoinId) (nParams idx : Nat) (ci : CtorInfo)
    (e₁ e₂ : JEntry) (rest : List JEntry)
    (hid1 : e₁.id = j) (hid2 : e₂.id = j) (hch1 : e₁.charged = false) (hch2 : e₂.charged = false)
    (hrec1 : e₁.isRec = false) (hrec2 : e₂.isRec = false) (hplen : e₁.params.length = nParams)
    (hJump : ∀ k' vs ws, vs.length = nParams → vs[idx]? = some (.ctor ci ws) → ws.length = ci.arity →
      (replaceAt idx ws vs).length = e₂.params.length ∧
      eval Q k' (bindAll e₁.env e₁.params vs) rest e₁.body =
        eval Q k' (bindAll e₂.env e₂.params (replaceAt idx ws vs)) rest e₂.body)
    (k : Nat)
    (hSmall : ∀ k0, k = k0 + 1 → ∀ c cenv ρ J₁ J₂,
      CenvOk ρ cenv → checkJmps Q.known j nParams idx ci cenv c = true →
      JRewriteRel Q.known j nParams idx ci e₁ e₂ rest J₁ J₂ →
      eval Q k0 ρ J₁ c = eval Q k0 ρ J₂ (rewriteJmp Q.known j idx ci cenv c)) :
    ∀ m c cenv ρ J₁ J₂,
      c.size + jweight J₁ ≤ m → CenvOk ρ cenv →
      checkJmps Q.known j nParams idx ci cenv c = true →
      JRewriteRel Q.known j nParams idx ci e₁ e₂ rest J₁ J₂ →
      eval Q k ρ J₁ c = eval Q k ρ J₂ (rewriteJmp Q.known j idx ci cenv c) := by
  intro m; induction m with
  | zero => intro c _ _ J₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c cenv ρ J₁ J₂ hm hCenv hChk hJ
    cases c with
    | bind x r body =>
      have hSz : body.size + jweight J₁ ≤ m := by simp [Code.size] at hm; omega
      cases r with
      | ctor ci' es =>
        simp only [checkJmps] at hChk
        simp only [rewriteJmp]
        rw [eval_bind_ctor, eval_bind_ctor]
        cases hr : evalRhs Q ρ (.ctor ci' es) with
        | ok v =>
          simp only [Result.bind_ok]
          simp only [evalRhs] at hr
          cases hes : evalArgs ρ es with
          | none => simp [hes] at hr
          | some ws =>
            simp only [hes] at hr
            split at hr
            · rename_i hlen; simp only [Result.ok.injEq] at hr; subst hr
              exact ih body _ _ J₁ J₂ hSz (hCenv.bind hes hlen) hChk hJ
            · cases hr
        | timeout | resource _ | trap | stuck => rfl
      | call g as =>
        simp only [checkJmps] at hChk; simp only [rewriteJmp]
        rw [eval_bindCall, eval_bindCall]
        cases evalArgs ρ as with
        | none => rfl
        | some ws =>
          simp only [Result.ofOption, Result.bind_ok]
          cases evalCall Q k g ws with
          | ok v => simp only [Result.bind_ok]; exact ih body _ _ J₁ J₂ hSz (hCenv.kill x v) hChk hJ
          | timeout | resource _ | trap | stuck => rfl
      | arg a =>
        simp only [checkJmps] at hChk; simp only [rewriteJmp]
        rw [eval_bind_arg, eval_bind_arg]
        cases evalRhs Q ρ (.arg a) with
        | ok v => simp only [Result.bind_ok]; exact ih body _ _ J₁ J₂ hSz (hCenv.kill x v) hChk hJ
        | timeout | resource _ | trap | stuck => rfl
      | proj y ck i =>
        simp only [checkJmps] at hChk; simp only [rewriteJmp]
        rw [eval_bind_proj, eval_bind_proj]
        cases evalRhs Q ρ (.proj y ck i) with
        | ok v => simp only [Result.bind_ok]; exact ih body _ _ J₁ J₂ hSz (hCenv.kill x v) hChk hJ
        | timeout | resource _ | trap | stuck => rfl
      | prim op as =>
        simp only [checkJmps] at hChk; simp only [rewriteJmp]
        rw [eval_bind_prim, eval_bind_prim]
        cases evalRhs Q ρ (.prim op as) with
        | ok v => simp only [Result.bind_ok]; exact ih body _ _ J₁ J₂ hSz (hCenv.kill x v) hChk hJ
        | timeout | resource _ | trap | stuck => rfl
    | jp j' ps rec b body =>
      simp only [checkJmps, Bool.and_eq_true, bne_iff_ne] at hChk
      rcases hChk with ⟨⟨hne, hChkb⟩, hChkk⟩
      simp only [rewriteJmp]; rw [eval_jp, eval_jp]
      let e' : JEntry := { id := j', charged := false, env := ρ, params := ps, body := b, isRec := rec }
      have hJ' : JRewriteRel Q.known j nParams idx ci e₁ e₂ rest (e' :: J₁)
          ({ e' with body := rewriteJmp Q.known j idx ci (cenvKillAll cenv ps) b } :: J₂) :=
        .cons hne hCenv hChkb hJ
      exact ih body cenv ρ _ _ (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega) hCenv hChkk hJ'
    | jmp j' as =>
      by_cases heq : j' = j
      · subst heq
        simp only [checkJmps, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hChk
        rcases hChk with ⟨hlen, harg⟩
        cases has : as[idx]? with
        | none => simp [has] at harg
        | some a =>
          cases a with
          | lit _ | erased => simp [has] at harg
          | var z =>
            simp only [has] at harg
            cases hl : lookupCtor z cenv with
            | none => simp [hl] at harg
            | some pair =>
              rcases pair with ⟨ci', es⟩
              simp only [hl, beq_iff_eq] at harg
              subst harg
              simp only [rewriteJmp, beq_self_eq_true, ↓reduceIte, has, hl]
              rcases hCenv z ci' es (lookupCtor_mem hl) with ⟨ws, hgz, hes, hwslen⟩
              have hLk := lookupJ_rewrite_self hid1 hid2 hJ
              rw [eval_jmp, eval_jmp, hLk.1, hLk.2]
              have hEA := evalArgs_replaceAt hgz hes idx as has
              cases hA : evalArgs ρ as with
              | none =>
                rw [hA] at hEA
                simp only [hEA, Result.ofOption, Result.bind]
              | some vs =>
                rw [hA] at hEA
                rcases hEA with ⟨hA', hvslen, hgetV⟩
                rw [hA']
                simp only [Result.ofOption, Result.bind_ok, jumpTo, hch1, hch2, JEntry.after, hrec1, hrec2,
                  Bool.false_eq_true, ↓reduceIte]
                have hvsN : vs.length = nParams := by omega
                have hJmp := hJump k vs ws hvsN hgetV hwslen
                simp only [hplen, hvsN, hJmp.1, ↓reduceIte]
                exact hJmp.2
      · simp only [rewriteJmp, beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte]
        rw [eval_jmp, eval_jmp]
        rcases lookupJ_rewrite_ne hid1 hid2 heq hJ with ⟨hLk, _⟩ | ⟨e', cenv0, r₁, r₂, h1, h2, hne', hC', hChk', hr⟩
        · rw [hLk]
        · rw [h1, h2]
          cases evalArgs ρ as with
          | none => rfl
          | some vs =>
            simp only [Result.ofOption, Result.bind_ok, jumpTo]
            by_cases hlen : vs.length = e'.params.length
            · simp only [hlen, ↓reduceIte]
              have hJ' := JRewriteRel.after_cons hne' hC' hChk' hr
              have hCenv' : CenvOk (bindAll e'.env e'.params vs) (cenvKillAll cenv0 e'.params) :=
                hC'.killAll e'.params vs
              cases hc : e'.charged with
              | true =>
                simp only [↓reduceIte]
                cases k with
                | zero => rfl
                | succ k0 =>
                  simp only [Sem.later_succ]
                  exact hSmall k0 rfl e'.body (cenvKillAll cenv0 e'.params) _ _ _ hCenv' hChk' hJ'
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hw := lookupJ_weight j' h1
                have hwa := e'.jweight_after r₁
                exact ih e'.body (cenvKillAll cenv0 e'.params) _ _ _
                  (by simp [Code.size, JEntry.weight, hc] at hm hw ⊢; omega) hCenv' hChk' hJ'
            · simp only [hlen, ↓reduceIte]
    | case s alts d =>
      simp only [checkJmps, Bool.and_eq_true] at hChk
      simp only [rewriteJmp]
      rw [eval_case, eval_case]
      cases ρ.get? s with
      | none => rfl
      | some v =>
        simp only [Result.ofOption, Result.bind_ok]
        cases v.asCtor Q.known with
        | none => rfl
        | some pair =>
          have hAlts : ∀ (as' : List Alt),
              Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              checkJmpsAlts Q.known j nParams idx ci cenv as' = true →
              evalAlts Q k ρ J₁ pair.1 as' d =
                evalAlts Q k ρ J₂ pair.1 (rewriteJmpAlts Q.known j idx ci cenv as')
                  (rewriteJmpOpt Q.known j idx ci cenv d) := by
            intro as'; induction as' with
            | nil =>
              intro hsz _
              simp only [rewriteJmpAlts]; rw [evalAlts_nil, evalAlts_nil]
              cases d with
              | none => rfl
              | some dc =>
                simp only [rewriteJmpOpt, checkJmpsOpt] at hChk ⊢
                exact ih dc cenv ρ J₁ J₂ (by simp [Code.optSize] at hsz; omega) hCenv hChk.2 hJ
            | cons a rest ihR =>
              intro hsz hCa
              cases a with
              | mk ak ab =>
                simp only [checkJmpsAlts, Bool.and_eq_true] at hCa
                simp only [rewriteJmpAlts]; rw [evalAlts_cons, evalAlts_cons]
                split
                · exact ih ab cenv ρ J₁ J₂ (by simp [Code.altsSize] at hsz; omega) hCenv hCa.1 hJ
                · exact ihR (by simp [Code.altsSize] at hsz; omega) hCa.2
          exact hAlts alts (by simp [Code.size] at hm; omega) hChk.1
    | ret a => simp only [rewriteJmp]; rw [eval_ret, eval_ret]
    | tcall g as => simp only [rewriteJmp]; rw [eval_tcall, eval_tcall]
    | trap => simp only [rewriteJmp]; rw [eval_trap, eval_trap]

private theorem eval_rewriteJmp_eq (Q : Program) (j : JoinId) (nParams idx : Nat) (ci : CtorInfo)
    (e₁ e₂ : JEntry) (rest : List JEntry)
    (hid1 : e₁.id = j) (hid2 : e₂.id = j) (hch1 : e₁.charged = false) (hch2 : e₂.charged = false)
    (hrec1 : e₁.isRec = false) (hrec2 : e₂.isRec = false) (hplen : e₁.params.length = nParams)
    (hJump : ∀ k' vs ws, vs.length = nParams → vs[idx]? = some (.ctor ci ws) → ws.length = ci.arity →
      (replaceAt idx ws vs).length = e₂.params.length ∧
      eval Q k' (bindAll e₁.env e₁.params vs) rest e₁.body =
        eval Q k' (bindAll e₂.env e₂.params (replaceAt idx ws vs)) rest e₂.body) :
    ∀ k c cenv ρ J₁ J₂,
      CenvOk ρ cenv → checkJmps Q.known j nParams idx ci cenv c = true →
      JRewriteRel Q.known j nParams idx ci e₁ e₂ rest J₁ J₂ →
      eval Q k ρ J₁ c = eval Q k ρ J₂ (rewriteJmp Q.known j idx ci cenv c) := by
  intro k; induction k with
  | zero =>
    intro c cenv ρ J₁ J₂ hC hChk hJ
    exact eval_rewriteJmp_step Q j nParams idx ci e₁ e₂ rest hid1 hid2 hch1 hch2 hrec1 hrec2 hplen hJump
      0 (fun _ h => nomatch h) (c.size + jweight J₁) c cenv ρ J₁ J₂ (Nat.le_refl _) hC hChk hJ
  | succ k0 ih =>
    intro c cenv ρ J₁ J₂ hC hChk hJ
    exact eval_rewriteJmp_step Q j nParams idx ci e₁ e₂ rest hid1 hid2 hch1 hch2 hrec1 hrec2 hplen hJump
      (k0 + 1) (fun k' hk => by cases hk; exact ih)
      (c.size + jweight J₁) c cenv ρ J₁ J₂ (Nat.le_refl _) hC hChk hJ

private theorem eval_unpackOneJp_eq (Q : Program) (k : Nat) (ρ : Env) (J : List JEntry)
    (j : JoinId) (ps : List Var) (b1 k1 : Code) (base idx : Nat) (p : Var) (ci : CtorInfo)
    (hBp : jpVarBoundList ps ≤ base) (hBb : jpVarBoundCode b1 ≤ base)
    (hFind : findUnpackParam Q.known j ps b1 k1 = some (idx, p, ci)) :
    eval Q k ρ J (.jp j ps false b1 k1) =
      eval Q k ρ J (.jp j (replaceAt idx (freshVars base ci.arity) ps) false
        (unpackBody p ci base .leaf b1) (rewriteJmp Q.known j idx ci [] k1)) := by
  rcases findUnpackParam_spec hFind with ⟨hdist, hgetP, _, _, _, _, hOD, hChk⟩
  rw [eval_jp, eval_jp]
  let e₁ : JEntry := { id := j, charged := false, env := ρ, params := ps, body := b1, isRec := false }
  let e₂ : JEntry :=
    { id := j, charged := false, env := ρ, params := replaceAt idx (freshVars base ci.arity) ps,
      body := unpackBody p ci base .leaf b1, isRec := false }
  refine eval_rewriteJmp_eq Q j ps.length idx ci e₁ e₂ J rfl rfl rfl rfl rfl rfl rfl
    (fun k' vs ws hlen hgetV hwslen => ?_) k k1 [] ρ (e₁ :: J) (e₂ :: J)
    (fun _ _ _ hm => nomatch hm) hChk .base
  have hB := bindAll_replaceAt_unpack idx ps vs ρ hdist hgetP hBp hlen hgetV hwslen
  exact ⟨hB.1, eval_unpackBody_eq Q base p ci ws J k' b1 .leaf _ _ J J hBb hOD hB.2 .base⟩

/-! ### Cross-program lifting for `unpackJpStep` -/

private def JEntryUnpackStep (known : Lam.Known) (e₁ e₂ : JEntry) : Prop :=
  e₂.id = e₁.id ∧ e₂.charged = e₁.charged ∧ e₂.env = e₁.env ∧
  e₂.params = e₁.params ∧ e₂.isRec = e₁.isRec ∧
  ∃ nextV, jpVarBoundCode e₁.body ≤ nextV ∧ e₂.body = (unpackJpCode known nextV e₁.body).1

private theorem JEntryUnpackStep.after {known : Lam.Known} {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JEntryUnpackStep known e₁ e₂) (hr : Forall2 (JEntryUnpackStep known) r₁ r₂) :
    Forall2 (JEntryUnpackStep known) (e₁.after r₁) (e₂.after r₂) := by
  obtain ⟨hid, _, henv, hps, hrec, hEx⟩ := he
  simp only [JEntry.after, hrec]
  cases hrec1 : e₁.isRec with
  | false => exact hr
  | true => exact .cons ⟨hid, rfl, henv, hps, rfl, hEx⟩ hr

private theorem lookupJ_unpackStep {known : Lam.Known} (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 (JEntryUnpackStep known) J₁ J₂ →
      (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
      ∃ e₁ r₁ e₂ r₂, lookupJ j J₁ = some (e₁, r₁) ∧ lookupJ j J₂ = some (e₂, r₂) ∧
        JEntryUnpackStep known e₁ e₂ ∧ Forall2 (JEntryUnpackStep known) r₁ r₂
  | [], [], .nil => .inl ⟨rfl, rfl⟩
  | e₁ :: J₁, e₂ :: J₂, .cons he hrest => by
    simp only [lookupJ, he.1]
    split
    · exact .inr ⟨e₁, J₁, e₂, J₂, rfl, rfl, he, hrest⟩
    · exact lookupJ_unpackStep j hrest

private theorem eval_unpackJpStep_step (P : Program) (k : Nat)
    (hCall : ∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (unpackJpStep P) k g vs))
    (hSmall : ∀ k0, k = k0 + 1 → ∀ nextV c ρ J₁ J₂,
      jpVarBoundCode c ≤ nextV → Forall2 (JEntryUnpackStep P.known) J₁ J₂ →
      Result.Refines Eq (eval P k0 ρ J₁ c) (eval (unpackJpStep P) k0 ρ J₂ (unpackJpCode P.known nextV c).1)) :
    ∀ m nextV c ρ J₁ J₂,
      c.size + jweight J₁ ≤ m → jpVarBoundCode c ≤ nextV →
      Forall2 (JEntryUnpackStep P.known) J₁ J₂ →
      Result.Refines Eq (eval P k ρ J₁ c) (eval (unpackJpStep P) k ρ J₂ (unpackJpCode P.known nextV c).1) := by
  let Q := unpackJpStep P
  intro m; induction m with
  | zero => intro _ c _ J₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro nextV c ρ J₁ J₂ hm hB hJ
    cases c with
    | bind x r body =>
      simp only [jpVarBoundCode, Nat.max_le] at hB
      have hSz : body.size + jweight J₁ ≤ m := by simp [Code.size] at hm; omega
      simp only [unpackJpCode]
      cases r with
      | call g as =>
        rw [eval_bindCall, eval_bindCall]
        cases evalArgs ρ as with
        | none => exact .stuck
        | some ws =>
          simp only [Result.ofOption, Result.bind_ok]
          have hc := hCall g ws
          generalize evalCall P k g ws = r1 at hc
          generalize evalCall Q k g ws = r2 at hc
          cases hc with
          | ok heq =>
            subst heq; simp only [Result.bind_ok]
            exact ih nextV body (ρ.insert x _) J₁ J₂ hSz hB.2.2 hJ
          | timeout => exact .timeout
          | resource f => exact .resource f
          | trap => exact .trap
          | stuck => exact .stuck
      | arg a =>
        rw [eval_bind_arg, eval_bind_arg, evalRhs_unpackJpStep]
        cases evalRhs P ρ (.arg a) with
        | ok v => simp only [Result.bind_ok]; exact ih nextV body (ρ.insert x v) J₁ J₂ hSz hB.2.2 hJ
        | timeout => exact .timeout
        | resource f => exact .resource f
        | trap => exact .trap
        | stuck => exact .stuck
      | ctor ci as =>
        rw [eval_bind_ctor, eval_bind_ctor, evalRhs_unpackJpStep]
        cases evalRhs P ρ (.ctor ci as) with
        | ok v => simp only [Result.bind_ok]; exact ih nextV body (ρ.insert x v) J₁ J₂ hSz hB.2.2 hJ
        | timeout => exact .timeout
        | resource f => exact .resource f
        | trap => exact .trap
        | stuck => exact .stuck
      | proj y ck i =>
        rw [eval_bind_proj, eval_bind_proj, evalRhs_unpackJpStep]
        cases evalRhs P ρ (.proj y ck i) with
        | ok v => simp only [Result.bind_ok]; exact ih nextV body (ρ.insert x v) J₁ J₂ hSz hB.2.2 hJ
        | timeout => exact .timeout
        | resource f => exact .resource f
        | trap => exact .trap
        | stuck => exact .stuck
      | prim op as =>
        rw [eval_bind_prim, eval_bind_prim, evalRhs_unpackJpStep]
        cases evalRhs P ρ (.prim op as) with
        | ok v => simp only [Result.bind_ok]; exact ih nextV body (ρ.insert x v) J₁ J₂ hSz hB.2.2 hJ
        | timeout => exact .timeout
        | resource f => exact .resource f
        | trap => exact .trap
        | stuck => exact .stuck
    | jp j ps rec b body =>
      simp only [jpVarBoundCode, Nat.max_le] at hB
      have hbB := jpVarBoundCode_unpackJpCode P.known b nextV hB.2.1
      cases h1 : unpackJpCode P.known nextV b with
      | mk b1 v1 =>
        rw [h1] at hbB
        have hkB := jpVarBoundCode_unpackJpCode P.known body v1 (Nat.le_trans hB.2.2 hbB.2)
        cases h2 : unpackJpCode P.known v1 body with
        | mk k1 v2 =>
          rw [h2] at hkB
          have hBase : Result.Refines Eq (eval P k ρ J₁ (.jp j ps rec b body))
              (eval Q k ρ J₂ (.jp j ps rec b1 k1)) := by
            rw [eval_jp, eval_jp]
            have he : JEntryUnpackStep P.known
                { id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec }
                { id := j, charged := false, env := ρ, params := ps, body := b1, isRec := rec } :=
              ⟨rfl, rfl, rfl, rfl, rfl, nextV, hB.2.1, by rw [h1]⟩
            have hstep := ih v1 body ρ _ _
              (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega)
              (Nat.le_trans hB.2.2 hbB.2) (.cons he hJ)
            rw [h2] at hstep; exact hstep
          simp only [unpackJpCode, h1, h2]
          cases rec with
          | true => exact hBase
          | false =>
            simp only [Bool.not_false, ↓reduceIte]
            cases hf : findUnpackParam P.known j ps b1 k1 with
            | none => exact hBase
            | some triple =>
              rcases triple with ⟨idx, p, ci⟩
              have heq := eval_unpackOneJp_eq Q k ρ J₂ j ps b1 k1 v2 idx p ci
                (Nat.le_trans hB.1 (Nat.le_trans hbB.2 hkB.2)) (Nat.le_trans hbB.1 hkB.2) hf
              simp only [Q, unpackJpStep_known] at heq
              show Result.Refines Eq _ (eval Q k ρ J₂ _)
              rw [← heq]; exact hBase
    | jmp j as =>
      simp only [unpackJpCode]
      rw [eval_jmp, eval_jmp]
      rcases lookupJ_unpackStep j hJ with ⟨h1, h2⟩ | ⟨e₁, r₁, e₂, r₂, h1, h2, he, hrest⟩
      · rw [h1, h2]; exact .stuck
      · rw [h1, h2]
        cases evalArgs ρ as with
        | none => exact .stuck
        | some ws =>
          simp only [Result.ofOption, Result.bind_ok, jumpTo]
          have hafter := he.after hrest
          obtain ⟨_, hchg, henv, hps, _, nv, hBb, hbody⟩ := he
          rw [hchg, henv, hps, hbody]
          by_cases hlen : ws.length = e₁.params.length
          · simp only [hlen, ↓reduceIte]
            cases hc : e₁.charged with
            | true =>
              simp only [↓reduceIte]
              cases k with
              | zero => exact .timeout
              | succ k0 =>
                simp only [Sem.later_succ]
                exact hSmall k0 rfl nv e₁.body _ _ _ hBb hafter
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hw := lookupJ_weight j h1
              have hwa := e₁.jweight_after r₁
              exact ih nv e₁.body _ _ _
                (by simp [Code.size, JEntry.weight, hc] at hm hw ⊢; omega) hBb hafter
          · simp only [hlen, ↓reduceIte]; exact .stuck
    | case s alts d =>
      simp only [jpVarBoundCode, Nat.max_le] at hB
      simp only [unpackJpCode]
      have haB := jpVarBoundAlts_unpackJpAlts P.known alts nextV hB.2.1
      cases h1 : unpackJpAlts P.known nextV alts with
      | mk alts' v1 =>
        rw [h1] at haB
        cases h2 : unpackJpOpt P.known v1 d with
        | mk d' v2 =>
          rw [eval_case, eval_case, unpackJpStep_known]
          cases ρ.get? s with
          | none => exact .stuck
          | some v =>
            simp only [Result.ofOption, Result.bind_ok]
            cases v.asCtor P.known with
            | none => exact .stuck
            | some pair =>
              have hAlts : ∀ (as' : List Alt) (nv : Nat),
                  Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
                  jpVarBoundAlts as' ≤ nv → jpVarBoundOpt d ≤ nv →
                  ∀ (asOut : List Alt) (vOut : Nat),
                    unpackJpAlts P.known nv as' = (asOut, vOut) →
                    Result.Refines Eq (evalAlts P k ρ J₁ pair.1 as' d)
                      (evalAlts Q k ρ J₂ pair.1 asOut (unpackJpOpt P.known vOut d).1) := by
                intro as'; induction as' with
                | nil =>
                  intro nv hsz _ hBd asOut vOut hU
                  simp only [unpackJpAlts, Prod.mk.injEq] at hU
                  rcases hU with ⟨rfl, rfl⟩
                  rw [evalAlts_nil, evalAlts_nil]
                  cases d with
                  | none => exact .stuck
                  | some dc =>
                    simp only [unpackJpOpt]
                    exact ih nv dc ρ J₁ J₂ (by simp [Code.optSize] at hsz; omega) hBd hJ
                | cons a rest ihR =>
                  intro nv hsz hBa hBd asOut vOut hU
                  cases a with
                  | mk ak ab =>
                    simp only [jpVarBoundAlts, Nat.max_le] at hBa
                    simp only [unpackJpAlts] at hU
                    have habB := jpVarBoundCode_unpackJpCode P.known ab nv hBa.1
                    cases hu1 : unpackJpCode P.known nv ab with
                    | mk ab' vA =>
                      rw [hu1] at habB hU
                      cases hu2 : unpackJpAlts P.known vA rest with
                      | mk rest' vR =>
                        rw [hu2] at hU
                        simp only [Prod.mk.injEq] at hU
                        rcases hU with ⟨rfl, rfl⟩
                        rw [evalAlts_cons, evalAlts_cons]
                        split
                        · have hstep := ih nv ab ρ J₁ J₂ (by simp [Code.altsSize] at hsz; omega) hBa.1 hJ
                          rw [hu1] at hstep; exact hstep
                        · exact ihR vA (by simp [Code.altsSize] at hsz; omega) (Nat.le_trans hBa.2 habB.2)
                            (Nat.le_trans hBd habB.2) rest' vR hu2
              have hres := hAlts alts nextV (by simp [Code.size] at hm; omega) hB.2.1 hB.2.2 alts' v1 h1
              rw [h2] at hres; exact hres
    | ret a => simp only [unpackJpCode]; rw [eval_ret, eval_ret]; exact Result.Refines.refl (fun _ => rfl)
    | tcall g as =>
      simp only [unpackJpCode]
      rw [eval_tcall, eval_tcall]
      cases evalArgs ρ as with
      | none => exact .stuck
      | some ws => exact hCall g ws
    | trap => simp only [unpackJpCode]; rw [eval_trap, eval_trap]; exact .trap

private theorem unpackJpStep_ind (P : Program) :
    ∀ k, (∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (unpackJpStep P) k g vs)) ∧
      (∀ nextV c ρ J₁ J₂, jpVarBoundCode c ≤ nextV → Forall2 (JEntryUnpackStep P.known) J₁ J₂ →
        Result.Refines Eq (eval P k ρ J₁ c) (eval (unpackJpStep P) k ρ J₂ (unpackJpCode P.known nextV c).1)) := by
  intro k; induction k with
  | zero =>
    have hC : ∀ g vs, Result.Refines Eq (evalCall P 0 g vs) (evalCall (unpackJpStep P) 0 g vs) := by
      intro g vs; rw [evalCall_eq, evalCall_eq, unpackJpStep_fun?]
      cases P.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun, unpackJpFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]; exact .timeout
        · simp only [hlen, ↓reduceIte]; exact .stuck
    exact ⟨hC, fun nextV c ρ J₁ J₂ hB hJ =>
      eval_unpackJpStep_step P 0 hC (fun _ h => nomatch h) (c.size + jweight J₁) nextV c ρ J₁ J₂ (Nat.le_refl _) hB hJ⟩
  | succ k0 ih =>
    have hC : ∀ g vs, Result.Refines Eq (evalCall P (k0 + 1) g vs) (evalCall (unpackJpStep P) (k0 + 1) g vs) := by
      intro g vs; rw [evalCall_eq, evalCall_eq, unpackJpStep_fun?]
      cases P.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun, unpackJpFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte, Sem.later_succ]
          have hB : jpVarBoundCode fd.body ≤ max fd.vars (jpVarBoundFun fd) :=
            Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
          exact ih.2 _ fd.body _ [] [] hB .nil
        · simp only [hlen, ↓reduceIte]; exact .stuck
    exact ⟨hC, fun nextV c ρ J₁ J₂ hB hJ =>
      eval_unpackJpStep_step P (k0 + 1) hC (fun k' hk => by cases hk; exact ih.2)
        (c.size + jweight J₁) nextV c ρ J₁ J₂ (Nat.le_refl _) hB hJ⟩

private theorem unpackJpStep_call_sim (P : Program) (f : FunId) (vs : List Val) :
    Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (unpackJpStep P) k f vs) where
  forward k _ := ⟨k, (unpackJpStep_ind P k).1 f vs⟩
  timeout k h := by
    have hr := (unpackJpStep_ind P k).1 f vs
    change evalCall P k f vs = .timeout at h
    rw [h] at hr
    exact Result.Refines.timeout_iff.mp hr

theorem unpackJpStep_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (unpackJpStep P) i) := by
  obtain ⟨r, ns⟩ := i
  show Sim Eq id (firRun P (r, ns)) (firRun (unpackJpStep P) (r, ns))
  unfold firRun; rw [unpackJpStep_exports]
  cases P.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    simp only [unpackJpStep_fun?]
    cases P.fun? f with
    | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      simp only [Option.map_some, unpackJpFun]
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]; exact unpackJpStep_call_sim P f (litArgs ns)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
          · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun _ h => h)
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (unpackJpStep_call_sim P f (litArgs (ns.take fd.params.length))) fun _ _ _ => rfl

/-! ### Soundness of dead constructor cleanup (`dropDeadCtorProg`) -/

mutual
private theorem dropDeadCtorFV_fv :
    ∀ (c : Code) (x : Var), (dropDeadCtorFV c).2.contains x = usesVar x (dropDeadCtorFV c).1
  | .bind y (.ctor ci as) k, x => by
    simp only [dropDeadCtorFV]
    have ih := dropDeadCtorFV_fv k
    cases hk : dropDeadCtorFV k with
    | mk k' fv =>
      rw [hk] at ih
      cases hmem : fv.contains y with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, usesVar, rhsUsesVar,
          contains_addArgsSet, contains_erase, ih]
      | false =>
        simp only [Bool.not_false, ↓reduceIte, ih]
  | .bind y (.arg a) k, x => by
    simp only [dropDeadCtorFV]
    have ih := dropDeadCtorFV_fv k
    cases hk : dropDeadCtorFV k with
    | mk k' fv =>
      rw [hk] at ih
      simp only [usesVar, contains_addRhsSet, contains_erase, ih]
  | .bind y (.proj z ck i) k, x => by
    simp only [dropDeadCtorFV]
    have ih := dropDeadCtorFV_fv k
    cases hk : dropDeadCtorFV k with
    | mk k' fv =>
      rw [hk] at ih
      simp only [usesVar, contains_addRhsSet, contains_erase, ih]
  | .bind y (.prim op as) k, x => by
    simp only [dropDeadCtorFV]
    have ih := dropDeadCtorFV_fv k
    cases hk : dropDeadCtorFV k with
    | mk k' fv =>
      rw [hk] at ih
      simp only [usesVar, contains_addRhsSet, contains_erase, ih]
  | .bind y (.call g as) k, x => by
    simp only [dropDeadCtorFV]
    have ih := dropDeadCtorFV_fv k
    cases hk : dropDeadCtorFV k with
    | mk k' fv =>
      rw [hk] at ih
      simp only [usesVar, contains_addRhsSet, contains_erase, ih]
  | .jp j ps rec b k, x => by
    simp only [dropDeadCtorFV]
    have ihb := dropDeadCtorFV_fv b x
    have ihk := dropDeadCtorFV_fv k x
    cases hb : dropDeadCtorFV b with
    | mk b' bfv =>
      cases hk : dropDeadCtorFV k with
      | mk k' kfv =>
        rw [hb] at ihb; rw [hk] at ihk
        simp only [usesVar, contains_unionSet, contains_eraseAllSet, ihb, ihk]
  | .jmp _ as, x => by simp [dropDeadCtorFV, usesVar, contains_addArgsSet, contains_leaf]
  | .case s alts d, x => by
    simp only [dropDeadCtorFV]
    have iha := dropDeadCtorAltsFV_fv alts x
    have ihd := dropDeadCtorOptFV_fv d x
    cases ha : dropDeadCtorAltsFV alts with
    | mk alts' afv =>
      cases hd : dropDeadCtorOptFV d with
      | mk d' dfv =>
        rw [ha] at iha; rw [hd] at ihd
        simp only [usesVar, contains_insert, contains_unionSet, iha, ihd, Bool.or_assoc]
  | .ret a, x => by simp [dropDeadCtorFV, usesVar, contains_addArgSet, contains_leaf]
  | .tcall _ as, x => by simp [dropDeadCtorFV, usesVar, contains_addArgsSet, contains_leaf]
  | .trap, _ => rfl

private theorem dropDeadCtorAltsFV_fv :
    ∀ (alts : List Alt) (x : Var), (dropDeadCtorAltsFV alts).2.contains x = altsUseVar x (dropDeadCtorAltsFV alts).1
  | [], _ => rfl
  | .mk ak ab :: rest, x => by
    simp only [dropDeadCtorAltsFV]
    have ihb := dropDeadCtorFV_fv ab x
    have ihr := dropDeadCtorAltsFV_fv rest x
    cases hb : dropDeadCtorFV ab with
    | mk ab' bfv =>
      cases hr : dropDeadCtorAltsFV rest with
      | mk rest' rfv =>
        rw [hb] at ihb; rw [hr] at ihr
        simp only [altsUseVar, contains_unionSet, ihb, ihr]

private theorem dropDeadCtorOptFV_fv :
    ∀ (d : Option Code) (x : Var), (dropDeadCtorOptFV d).2.contains x = optUsesVar x (dropDeadCtorOptFV d).1
  | none, _ => rfl
  | some c, x => by
    simp only [dropDeadCtorOptFV]
    have ih := dropDeadCtorFV_fv c x
    cases hc : dropDeadCtorFV c with
    | mk c' cfv => rw [hc] at ih; simpa [optUsesVar] using ih
end

private def JEntryDropCtor (e₁ e₂ : JEntry) : Prop :=
  e₂.id = e₁.id ∧ e₂.charged = e₁.charged ∧ e₂.env = e₁.env ∧
  e₂.params = e₁.params ∧ e₂.isRec = e₁.isRec ∧ e₂.body = (dropDeadCtorFV e₁.body).1

private theorem JEntryDropCtor.after {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JEntryDropCtor e₁ e₂) (hr : Forall2 JEntryDropCtor r₁ r₂) :
    Forall2 JEntryDropCtor (e₁.after r₁) (e₂.after r₂) := by
  obtain ⟨hid, _, henv, hps, hrec, hb⟩ := he
  simp only [JEntry.after, hrec]
  cases hrec1 : e₁.isRec with
  | false => exact hr
  | true => exact .cons ⟨hid, rfl, henv, hps, rfl, hb⟩ hr

private theorem lookupJ_dropCtor (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 JEntryDropCtor J₁ J₂ →
      (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
      ∃ e₁ r₁ e₂ r₂, lookupJ j J₁ = some (e₁, r₁) ∧ lookupJ j J₂ = some (e₂, r₂) ∧
        JEntryDropCtor e₁ e₂ ∧ Forall2 JEntryDropCtor r₁ r₂
  | [], [], .nil => .inl ⟨rfl, rfl⟩
  | e₁ :: J₁, e₂ :: J₂, .cons he hrest => by
    simp only [lookupJ, he.1]
    split
    · exact .inr ⟨e₁, J₁, e₂, J₂, rfl, rfl, he, hrest⟩
    · exact lookupJ_dropCtor j hrest

private theorem eval_dropDeadCtor_step (P : Program) (k : Nat)
    (hCall : ∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (dropDeadCtorProg P) k g vs))
    (hSmall : ∀ k0, k = k0 + 1 → ∀ c ρ J₁ J₂, Forall2 JEntryDropCtor J₁ J₂ →
      Result.Refines Eq (eval P k0 ρ J₁ c) (eval (dropDeadCtorProg P) k0 ρ J₂ (dropDeadCtorFV c).1)) :
    ∀ m c ρ J₁ J₂, c.size + jweight J₁ ≤ m → Forall2 JEntryDropCtor J₁ J₂ →
      Result.Refines Eq (eval P k ρ J₁ c) (eval (dropDeadCtorProg P) k ρ J₂ (dropDeadCtorFV c).1) := by
  let Q := dropDeadCtorProg P
  intro m; induction m with
  | zero => intro c _ J₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c ρ J₁ J₂ hm hJ
    cases c with
    | bind x r body =>
      have hSz : body.size + jweight J₁ ≤ m := by simp [Code.size] at hm; omega
      cases r with
      | ctor ci as =>
        simp only [dropDeadCtorFV]
        have hfv := dropDeadCtorFV_fv body x
        cases hk : dropDeadCtorFV body with
        | mk k' fv =>
          rw [hk] at hfv
          rw [eval_bind_ctor]
          cases hr : evalRhs P ρ (.ctor ci as) with
          | ok v =>
            simp only [Result.bind_ok]
            cases hmem : fv.contains x with
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [eval_bind_ctor, evalRhs_dropDeadCtorProg, hr, Result.bind_ok]
              have hstep := ih body (ρ.insert x v) J₁ J₂ hSz hJ
              rw [hk] at hstep; exact hstep
            | false =>
              simp only [Bool.not_false, ↓reduceIte]
              have hstep := ih body (ρ.insert x v) J₁ J₂ hSz hJ
              rw [hk] at hstep
              have hu : usesVar x k' = false := by rw [← hfv, hmem]
              rw [eval_unused Q k ρ J₂ x v k' hu] at hstep
              exact hstep
          | stuck => exact .stuck
          | timeout =>
            simp only [evalRhs] at hr
            cases hA : evalArgs ρ as with
            | none => simp [hA] at hr
            | some vs => simp only [hA] at hr; split at hr <;> cases hr
          | resource _ =>
            simp only [evalRhs] at hr
            cases hA : evalArgs ρ as with
            | none => simp [hA] at hr
            | some vs => simp only [hA] at hr; split at hr <;> cases hr
          | trap =>
            simp only [evalRhs] at hr
            cases hA : evalArgs ρ as with
            | none => simp [hA] at hr
            | some vs => simp only [hA] at hr; split at hr <;> cases hr
      | call g as =>
        simp only [dropDeadCtorFV]
        rw [eval_bindCall, eval_bindCall]
        cases evalArgs ρ as with
        | none => exact .stuck
        | some ws =>
          simp only [Result.ofOption, Result.bind_ok]
          have hc := hCall g ws
          generalize evalCall P k g ws = r1 at hc
          generalize evalCall Q k g ws = r2 at hc
          cases hc with
          | ok heq => subst heq; simp only [Result.bind_ok]; exact ih body (ρ.insert x _) J₁ J₂ hSz hJ
          | timeout => exact .timeout
          | resource f => exact .resource f
          | trap => exact .trap
          | stuck => exact .stuck
      | arg a =>
        simp only [dropDeadCtorFV]; rw [eval_bind_arg, eval_bind_arg, evalRhs_dropDeadCtorProg]
        cases evalRhs P ρ (.arg a) with
        | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) J₁ J₂ hSz hJ
        | timeout => exact .timeout
        | resource f => exact .resource f
        | trap => exact .trap
        | stuck => exact .stuck
      | proj y ck i =>
        simp only [dropDeadCtorFV]; rw [eval_bind_proj, eval_bind_proj, evalRhs_dropDeadCtorProg]
        cases evalRhs P ρ (.proj y ck i) with
        | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) J₁ J₂ hSz hJ
        | timeout => exact .timeout
        | resource f => exact .resource f
        | trap => exact .trap
        | stuck => exact .stuck
      | prim op as =>
        simp only [dropDeadCtorFV]; rw [eval_bind_prim, eval_bind_prim, evalRhs_dropDeadCtorProg]
        cases evalRhs P ρ (.prim op as) with
        | ok v => simp only [Result.bind_ok]; exact ih body (ρ.insert x v) J₁ J₂ hSz hJ
        | timeout => exact .timeout
        | resource f => exact .resource f
        | trap => exact .trap
        | stuck => exact .stuck
    | jp j ps rec b body =>
      simp only [dropDeadCtorFV]; rw [eval_jp, eval_jp]
      have he : JEntryDropCtor
          { id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec }
          { id := j, charged := false, env := ρ, params := ps, body := (dropDeadCtorFV b).1, isRec := rec } :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ih body ρ _ _ (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega) (.cons he hJ)
    | jmp j as =>
      simp only [dropDeadCtorFV]; rw [eval_jmp, eval_jmp]
      rcases lookupJ_dropCtor j hJ with ⟨h1, h2⟩ | ⟨e₁, r₁, e₂, r₂, h1, h2, he, hrest⟩
      · rw [h1, h2]; exact .stuck
      · rw [h1, h2]
        cases evalArgs ρ as with
        | none => exact .stuck
        | some ws =>
          simp only [Result.ofOption, Result.bind_ok, jumpTo]
          have hafter := he.after hrest
          obtain ⟨_, hchg, henv, hps, _, hbody⟩ := he
          rw [hchg, henv, hps, hbody]
          by_cases hlen : ws.length = e₁.params.length
          · simp only [hlen, ↓reduceIte]
            cases hc : e₁.charged with
            | true =>
              simp only [↓reduceIte]
              cases k with
              | zero => exact .timeout
              | succ k0 => simp only [Sem.later_succ]; exact hSmall k0 rfl e₁.body _ _ _ hafter
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hw := lookupJ_weight j h1
              have hwa := e₁.jweight_after r₁
              exact ih e₁.body _ _ _ (by simp [Code.size, JEntry.weight, hc] at hm hw ⊢; omega) hafter
          · simp only [hlen, ↓reduceIte]; exact .stuck
    | case s alts d =>
      simp only [dropDeadCtorFV]; rw [eval_case, eval_case, dropDeadCtorProg_known]
      cases ρ.get? s with
      | none => exact .stuck
      | some v =>
        simp only [Result.ofOption, Result.bind_ok]
        cases v.asCtor P.known with
        | none => exact .stuck
        | some pair =>
          have hAlts : ∀ (as' : List Alt),
              Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              Result.Refines Eq (evalAlts P k ρ J₁ pair.1 as' d)
                (evalAlts Q k ρ J₂ pair.1 (dropDeadCtorAltsFV as').1 (dropDeadCtorOptFV d).1) := by
            intro as'; induction as' with
            | nil =>
              intro hsz; simp only [dropDeadCtorAltsFV]; rw [evalAlts_nil, evalAlts_nil]
              cases d with
              | none => exact .stuck
              | some dc =>
                simp only [dropDeadCtorOptFV]
                exact ih dc ρ J₁ J₂ (by simp [Code.optSize] at hsz; omega) hJ
            | cons a rest ihR =>
              intro hsz
              cases a with
              | mk ak ab =>
                simp only [dropDeadCtorAltsFV]; rw [evalAlts_cons, evalAlts_cons]
                split
                · exact ih ab ρ J₁ J₂ (by simp [Code.altsSize] at hsz; omega) hJ
                · exact ihR (by simp [Code.altsSize] at hsz; omega)
          exact hAlts alts (by simp [Code.size] at hm; omega)
    | ret a => simp only [dropDeadCtorFV]; rw [eval_ret, eval_ret]; exact Result.Refines.refl (fun _ => rfl)
    | tcall g as =>
      simp only [dropDeadCtorFV]; rw [eval_tcall, eval_tcall]
      cases evalArgs ρ as with
      | none => exact .stuck
      | some ws => exact hCall g ws
    | trap => simp only [dropDeadCtorFV]; rw [eval_trap, eval_trap]; exact .trap

private theorem dropDeadCtorProg_ind (P : Program) :
    ∀ k, (∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (dropDeadCtorProg P) k g vs)) ∧
      (∀ c ρ J₁ J₂, Forall2 JEntryDropCtor J₁ J₂ →
        Result.Refines Eq (eval P k ρ J₁ c) (eval (dropDeadCtorProg P) k ρ J₂ (dropDeadCtorFV c).1)) := by
  intro k; induction k with
  | zero =>
    have hC : ∀ g vs, Result.Refines Eq (evalCall P 0 g vs) (evalCall (dropDeadCtorProg P) 0 g vs) := by
      intro g vs; rw [evalCall_eq, evalCall_eq, dropDeadCtorProg_fun?]
      cases P.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun, dropDeadCtorFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]; exact .timeout
        · simp only [hlen, ↓reduceIte]; exact .stuck
    exact ⟨hC, fun c ρ J₁ J₂ hJ =>
      eval_dropDeadCtor_step P 0 hC (fun _ h => nomatch h) (c.size + jweight J₁) c ρ J₁ J₂ (Nat.le_refl _) hJ⟩
  | succ k0 ih =>
    have hC : ∀ g vs, Result.Refines Eq (evalCall P (k0 + 1) g vs) (evalCall (dropDeadCtorProg P) (k0 + 1) g vs) := by
      intro g vs; rw [evalCall_eq, evalCall_eq, dropDeadCtorProg_fun?]
      cases P.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun, dropDeadCtorFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte, Sem.later_succ]; exact ih.2 fd.body _ [] [] .nil
        · simp only [hlen, ↓reduceIte]; exact .stuck
    exact ⟨hC, fun c ρ J₁ J₂ hJ =>
      eval_dropDeadCtor_step P (k0 + 1) hC (fun k' hk => by cases hk; exact ih.2)
        (c.size + jweight J₁) c ρ J₁ J₂ (Nat.le_refl _) hJ⟩

theorem dropDeadCtorProg_call_sim (P : Program) (f : FunId) (vs : List Val) :
    Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (dropDeadCtorProg P) k f vs) where
  forward k _ := ⟨k, (dropDeadCtorProg_ind P k).1 f vs⟩
  timeout k h := by
    have hr := (dropDeadCtorProg_ind P k).1 f vs
    change evalCall P k f vs = .timeout at h
    rw [h] at hr
    exact Result.Refines.timeout_iff.mp hr

theorem dropDeadCtorProg_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (dropDeadCtorProg P) i) := by
  obtain ⟨r, ns⟩ := i
  show Sim Eq id (firRun P (r, ns)) (firRun (dropDeadCtorProg P) (r, ns))
  unfold firRun; rw [dropDeadCtorProg_exports]
  cases P.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    simp only [dropDeadCtorProg_fun?]
    cases P.fun? f with
    | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      simp only [Option.map_some, dropDeadCtorFun]
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]; exact dropDeadCtorProg_call_sim P f (litArgs ns)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
          · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun _ h => h)
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (dropDeadCtorProg_call_sim P f (litArgs (ns.take fd.params.length))) fun _ _ _ => rfl

theorem unpackJpProg_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (unpackJpProg P) i) := by
  let P1 := unpackJpStep P
  let P2 := unpackJpStep P1
  let P3 := unpackJpStep P2
  have s12 : Sim Eq id (firRun P i) (firRun P2 i) :=
    (Sim.comp (Lang.mono P2 i) (unpackJpStep_sim P i) (unpackJpStep_sim P1 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s13 : Sim Eq id (firRun P i) (firRun P3 i) :=
    (Sim.comp (Lang.mono P3 i) s12 (unpackJpStep_sim P2 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  exact (Sim.comp (Lang.mono (unpackJpProg P) i) s13 (dropDeadCtorProg_sim P3 i)).mono
    fun _ _ ⟨_, h1, h2⟩ => h1.trans h2


/-! ## Combined structural & semantic preservation for `SpecInline.run` -/

/-- Exact-clock map for `SpecInline.run` (`unpackJpProg`). -/
def clockMap (_ : Program) (k : Nat) : Nat := k

theorem run_size (P : Program) : (run P).size = P.size :=
  unpackJpProg_size P

theorem run_exports (P : Program) : (run P).exports = P.exports :=
  unpackJpProg_exports P

theorem run_ctors (P : Program) : (run P).ctors = P.ctors :=
  unpackJpProg_ctors P

theorem run_known (P : Program) : (run P).known = P.known :=
  unpackJpProg_known P

theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq (clockMap P) (firRun P i) (firRun (run P) i) :=
  unpackJpProg_sim P i

/-- Call-level simulation for `SpecInline.run`: every call of `f` on `args` in `P` is simulated
by the same call in `run P` at the same clock. -/
theorem run_call_sim (P : Program) (f : FunId) (args : List Val) :
    Sim Eq (clockMap P) (fun k => evalCall P k f args) (fun k => evalCall (run P) k f args) := by
  let P1 := unpackJpStep P
  let P2 := unpackJpStep P1
  let P3 := unpackJpStep P2
  have s12 : Sim Eq id (fun k => Fir.run P k f args) (fun k => Fir.run P2 k f args) :=
    (Sim.comp (Fir.run_mono P2 f args) (unpackJpStep_call_sim P f args)
      (unpackJpStep_call_sim P1 f args)).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s13 : Sim Eq id (fun k => Fir.run P k f args) (fun k => Fir.run P3 k f args) :=
    (Sim.comp (Fir.run_mono P3 f args) s12 (unpackJpStep_call_sim P2 f args)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s : Sim Eq id (fun k => Fir.run P k f args) (fun k => Fir.run (run P) k f args) :=
    (Sim.comp (Fir.run_mono (run P) f args) s13 (dropDeadCtorProg_call_sim P3 f args)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  exact s

theorem dropDeadCtorProg_fun_params (P : Program) {f : FunId} {fd : Fun}
    (hfd : P.fun? f = some fd) :
    ∃ fd', (dropDeadCtorProg P).fun? f = some fd' ∧ fd'.params.length = fd.params.length :=
  ⟨dropDeadCtorFun fd, by rw [dropDeadCtorProg_fun?, hfd]; rfl, rfl⟩

theorem run_fun_params (P : Program) {f : FunId} {fd : Fun} (hfd : P.fun? f = some fd) :
    ∃ fd', (run P).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  have h1 := unpackJpStep_fun? P f
  rw [hfd] at h1
  have h2 := unpackJpStep_fun? (unpackJpStep P) f
  rw [h1] at h2
  have h3 := unpackJpStep_fun? (unpackJpStep (unpackJpStep P)) f
  rw [h2] at h3
  obtain ⟨fd', h4, hp⟩ := dropDeadCtorProg_fun_params _ h3
  exact ⟨fd', h4, hp.trans rfl⟩

theorem run_retained (P : Program) (i : Nat × List Nat) :
    Sem.Behaviour.Refines Eq (Lang.behaviour P i) (Lang.behaviour (run P) i) :=
  (run_sim P i).refines (Lang.mono P i) (Lang.mono (run P) i)

theorem run_refines (P : Program) : Sem.Refines P (run P) :=
  Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i =>
    ⟨clockMap P, (run_sim P i).mono fun _ _ h => by rw [h]; rfl⟩

end IxCC.Own.Plain.SpecInline
