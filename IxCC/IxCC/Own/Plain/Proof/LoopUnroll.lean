import IxCC.Own.Plain.LoopUnroll
import IxCC.Own.Plain.Proof.Sink
import IxCC.Lam.WordSem

/-! # Simulation proof for `IxCC.Own.Plain.LoopUnroll`

Proves `Sim Eq clockMap (firRun P i) (firRun (LoopUnroll.run P) i)` with
`clockMap k = (maxUnroll + 1) * k + maxUnroll` (zero `sorry`, zero new axioms),
plus metadata preservation (`run_size`, `run_exports`, `run_ctors`, `run_known`,
`run_retained`, `run_refines`). -/

set_option autoImplicit false

namespace IxCC.Own.Plain.LoopUnroll

open IxCC.Fir
open IxCC.Sem (Result Sim Forall2 Lang)

/-! ## Metadata preservation -/

theorem run_size (P : Program) : (run P).size = P.size := rfl
theorem run_exports (P : Program) : (run P).exports = P.exports := rfl
theorem run_ctors (P : Program) : (run P).ctors = P.ctors := rfl
theorem run_known (P : Program) : (run P).known = P.known := rfl

private theorem natMap_get?_succ {α : Type} (v : Option α) (z o : Src.NatMap α) (n : Nat) :
    (Src.NatMap.node v z o).get? (n + 1) =
      if (n + 1) % 2 == 0 then z.get? ((n + 1) / 2) else o.get? ((n + 1) / 2) := by
  simp [Src.NatMap.get?]

private theorem mapFunsIdx_get? (f : FunId → Fun → Fun) :
    ∀ (m : Src.NatMap Fun) (base w key : Nat),
      (mapFunsIdx f base w m).get? key = (m.get? key).map (f (base + w * key))
  | .leaf, _, _, _ => rfl
  | .node v z o, base, w, key => by
    simp only [mapFunsIdx]
    cases key with
    | zero =>
      simp [Src.NatMap.get?]
    | succ n =>
      rw [natMap_get?_succ, natMap_get?_succ]
      let q := (n + 1) / 2
      rcases Nat.mod_two_eq_zero_or_one (n + 1) with hmod | hmod
      · simp only [hmod]
        have hdiv : n + 1 = 2 * q := by omega
        have hidx : base + w * (n + 1) = base + 2 * w * q := by
          rw [hdiv, ← Nat.mul_assoc, Nat.mul_comm w 2]
        rw [hidx]
        exact mapFunsIdx_get? f z base (2 * w) q
      · simp only [hmod]
        have hdiv : n + 1 = 1 + 2 * q := by omega
        have hidx : base + w * (n + 1) = base + w + 2 * w * q := by
          rw [hdiv, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm w 2]
        rw [hidx]
        exact mapFunsIdx_get? f o (base + w) (2 * w) q

theorem run_fun? (P : Program) (fid : FunId) :
    (run P).fun? fid = (P.fun? fid).map (unrollFun P fid) := by
  unfold run Program.fun?
  have h := mapFunsIdx_get? (unrollFun P) P.funs 0 1 fid
  simpa only [Nat.one_mul, Nat.zero_add] using h

private theorem matchLoopHeader_spec {c : Code} {vc pi : Var} {N : Nat} {alts : List Alt}
    (h : matchLoopHeader c = some (vc, pi, N, alts)) :
    c = .bind vc (.prim .natBlt [.var pi, .lit (.nat N)]) (.case vc alts none) := by
  unfold matchLoopHeader at h
  split at h
  · split at h
    · next hEq =>
      simp only [beq_iff_eq] at hEq; subst hEq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
    · cases h
  · cases h

theorem hoistStraightFun_params (P : Program) (fd : Fun) :
    (hoistStraightFun P fd).params = fd.params := by
  unfold hoistStraightFun
  cases boolKeys? P with
  | none => rfl
  | some p =>
    dsimp only
    split
    · rfl
    · split
      · rfl
      · cases specStraight _ _ _ _ _ _ _ _ _ _ _ with
        | none => rfl
        | some r =>
          dsimp only; split <;> rfl

theorem unrollFun_params (P : Program) (fid : FunId) (fd : Fun) :
    (unrollFun P fid fd).params = fd.params := by
  unfold unrollFun
  cases boolKeys? P with
  | none => rfl
  | some p =>
    dsimp only
    split
    · rfl
    · cases matchLoopHeader fd.body with
      | none => exact hoistStraightFun_params P fd
      | some hdr =>
        dsimp only; split
        · rfl
        · cases indexOfVar _ _ 0 <;> try rfl
          cases findAlt _ _ none <;> try rfl
          rename_i rf
          cases rf <;> try rfl
          cases findAlt _ _ none <;> try rfl
          dsimp only; split
          · rfl
          · split
            · rfl
            · cases unrollIters _ _ _ _ _ _ _ _ _ _ _ _ <;> rfl

/-! ## `NatMap`, `List`, and `Fir` helper lemmas -/

private theorem nm_get?_insert_self {α : Type} (m : Src.NatMap α) (x : Nat) (v : α) :
    (m.insert x v).get? x = some v :=
  Src.NatMap.get?_insert_self m x v

private theorem nm_get?_insert_ne {α : Type} {m : Src.NatMap α} {x y : Nat} {v : α}
    (h : y ≠ x) : (m.insert x v).get? y = m.get? y :=
  Src.NatMap.get?_insert_ne m v h

private theorem nm_get?_erase_self {α : Type} (m : Src.NatMap α) (x : Nat) :
    (m.erase x).get? x = none := by
  unfold Src.NatMap.erase
  rw [Src.NatMap.get?_setF _ _ _ _ _ (Nat.lt_succ_self x)]
  simp

private theorem nm_get?_erase_ne {α : Type} {m : Src.NatMap α} {x y : Nat}
    (h : y ≠ x) : (m.erase x).get? y = m.get? y := by
  unfold Src.NatMap.erase
  rw [Src.NatMap.get?_setF _ _ _ _ _ (Nat.lt_succ_self x)]
  simp [h]

private theorem eval_bind_nonCall {P : Program} {k : Nat} {ρ : Env} {J : List JEntry}
    {x : Var} {r : Rhs} {c : Code} (hnc : ∀ f as, r ≠ .call f as) :
    eval P k ρ J (.bind x r c) =
      match evalRhs P ρ r with
      | .ok v => eval P k (ρ.insert x v) J c
      | .timeout => .timeout
      | .resource e => .resource e
      | .trap => .trap
      | .stuck => .stuck := by
  cases r with
  | call f as => exact absurd rfl (hnc f as)
  | arg _ | ctor _ _ | proj _ _ _ | prim _ _ => rw [eval] <;> first | rfl | exact hnc

private theorem evalRhs_run (P : Program) (ρ : Env) (r : Rhs) :
    evalRhs (run P) ρ r = evalRhs P ρ r := by
  cases r <;> rfl

private theorem eval_findAlt {P : Program} {k : Nat} {ρ : Env} {J : List JEntry}
    {key : Key.CtorKey} :
    ∀ {alts : List Alt} {d : Option Code} {b : Code},
      findAlt key alts d = some b → evalAlts P k ρ J key alts d = eval P k ρ J b
  | [], none, _, h => by simp [findAlt] at h
  | [], some dc, b, h => by
    simp only [findAlt, Option.some.injEq] at h; subst h; rw [evalAlts]
  | .mk ak ab :: rest, d, b, h => by
    simp only [findAlt] at h; rw [evalAlts]
    by_cases hEq : ak = key
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at h ⊢; subst h; rfl
    · simp only [hEq, ↓reduceIte] at h ⊢; exact eval_findAlt h

private theorem indexOfVar_spec :
    ∀ {x : Var} {ps : List Var} {start idx : Nat},
      indexOfVar x ps start = some idx → start ≤ idx ∧ ps[idx - start]? = some x
  | _, [], _, _, h => by simp [indexOfVar] at h
  | x, y :: ys, start, idx, h => by
    simp only [indexOfVar] at h
    by_cases hEq : y = x
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h; exact ⟨Nat.le_refl _, by simp⟩
    · have hb : (y == x) = false := beq_eq_false_iff_ne.mpr hEq
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hle, hget⟩ := indexOfVar_spec h
      have hsub : idx - start = (idx - (start + 1)) + 1 := by omega
      exact ⟨by omega, by rw [hsub]; exact hget⟩

private theorem bindAll_get?_of_distinct :
    ∀ {ρ : Env} {ps : List Var} {vs : List Val} {i : Nat} {p : Var} {v : Val},
      allDistinct ps = true → vs.length = ps.length →
      ps[i]? = some p → vs[i]? = some v →
      (bindAll ρ ps vs).get? p = some v
  | _, [], _, _, _, _, _, _, hp, _ => by simp at hp
  | _, _ :: _, [], _, _, _, _, hlen, _, _ => by simp at hlen
  | ρ, x :: ps, w :: vs, i, p, v, hdist, hlen, hp, hv => by
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hv
      subst hp; subst hv
      simp only [bindAll]
      have hnot : x ∉ ps := by
        intro hm; have h1 := List.contains_iff_mem.mpr hm; rw [hdist.1] at h1; cases h1
      have hgen : ∀ (m : Env) (qs : List Var) (ws : List Val),
          x ∉ qs → m.get? x = some w → (bindAll m qs ws).get? x = some w := by
        intro m qs; induction qs generalizing m with
        | nil => intro ws _ hm; cases ws <;> exact hm
        | cons q qs' ihq =>
          intro ws hq hm; cases ws with
          | nil => exact hm
          | cons a as' =>
            simp only [List.mem_cons, not_or] at hq
            exact ihq (m.insert q a) as' hq.2 (by rw [nm_get?_insert_ne hq.1]; exact hm)
      exact hgen (ρ.insert x w) ps vs hnot (nm_get?_insert_self _ _ _)
    | succ j =>
      simp only [List.getElem?_cons_succ] at hp hv
      simp only [bindAll]
      exact bindAll_get?_of_distinct hdist.2 hlen hp hv

private theorem varBoundList_get?_lt :
    ∀ {ps : List Var} {i : Nat} {p : Var},
      ps[i]? = some p → p < varBoundList ps
  | [], _, _, h => by simp at h
  | x :: xs, 0, p, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [varBoundList]; exact Nat.lt_of_succ_le (Nat.le_max_left _ _)
  | x :: xs, i + 1, p, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [varBoundList]
    exact Nat.lt_of_lt_of_le (varBoundList_get?_lt h) (Nat.le_max_right _ _)

/-! ## Environment agreement below variable bound -/

private def EnvAgreeBelow (v0 : Nat) (ρ₁ ρ₂ : Env) : Prop :=
  ∀ x, x < v0 → ρ₁.get? x = ρ₂.get? x

private theorem EnvAgreeBelow.refl (v0 : Nat) (ρ : Env) : EnvAgreeBelow v0 ρ ρ :=
  fun _ _ => rfl

private theorem EnvAgreeBelow.mono {v1 v2 : Nat} {ρ₁ ρ₂ : Env} (hle : v1 ≤ v2)
    (h : EnvAgreeBelow v2 ρ₁ ρ₂) : EnvAgreeBelow v1 ρ₁ ρ₂ :=
  fun x hx => h x (Nat.lt_of_lt_of_le hx hle)

private theorem EnvAgreeBelow.trans {v0 : Nat} {ρ₁ ρ₂ ρ₃ : Env}
    (h1 : EnvAgreeBelow v0 ρ₁ ρ₂) (h2 : EnvAgreeBelow v0 ρ₂ ρ₃) : EnvAgreeBelow v0 ρ₁ ρ₃ :=
  fun x hx => (h1 x hx).trans (h2 x hx)

private theorem EnvAgreeBelow.insert_above {v0 : Nat} {ρ₁ ρ₂ : Env} (h : EnvAgreeBelow v0 ρ₁ ρ₂)
    {y : Var} (hy : v0 ≤ y) (v : Val) : EnvAgreeBelow v0 ρ₁ (ρ₂.insert y v) :=
  fun x hx => by rw [nm_get?_insert_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx hy))]; exact h x hx

private theorem EnvAgreeBelow.insert_both {v0 : Nat} {ρ₁ ρ₂ : Env} (h : EnvAgreeBelow v0 ρ₁ ρ₂)
    (y : Var) (v : Val) : EnvAgreeBelow v0 (ρ₁.insert y v) (ρ₂.insert y v) := by
  intro x hx
  by_cases hxy : x = y
  · subst hxy; rw [nm_get?_insert_self, nm_get?_insert_self]
  · rw [nm_get?_insert_ne hxy, nm_get?_insert_ne hxy]; exact h x hx

private theorem EnvAgreeBelow.bindAll_both {v0 : Nat} :
    ∀ {ρ₁ ρ₂ : Env} (ps : List Var) (vs : List Val),
      EnvAgreeBelow v0 ρ₁ ρ₂ → EnvAgreeBelow v0 (bindAll ρ₁ ps vs) (bindAll ρ₂ ps vs)
  | _, _, [], _, h => h
  | _, _, _ :: _, [], h => h
  | _, _, p :: ps, v :: vs, h => EnvAgreeBelow.bindAll_both ps vs (h.insert_both p v)

private theorem evalArg_agree {v0 : Nat} {ρ₁ ρ₂ : Env} (h : EnvAgreeBelow v0 ρ₁ ρ₂) :
    ∀ {a : Arg}, varBoundArg a ≤ v0 → a.eval ρ₁ = a.eval ρ₂
  | .var x, hb => h x (Nat.lt_of_succ_le hb)
  | .lit _, _ => rfl
  | .erased, _ => rfl

private theorem evalArgs_agree {v0 : Nat} {ρ₁ ρ₂ : Env} (h : EnvAgreeBelow v0 ρ₁ ρ₂) :
    ∀ {as : List Arg}, varBoundArgs as ≤ v0 → evalArgs ρ₁ as = evalArgs ρ₂ as
  | [], _ => rfl
  | a :: r, hb => by
    simp only [varBoundArgs, Nat.max_le] at hb
    simp only [evalArgs, evalArg_agree h hb.1, evalArgs_agree h hb.2]

private theorem evalRhs_agree {P : Program} {v0 : Nat} {ρ₁ ρ₂ : Env} (h : EnvAgreeBelow v0 ρ₁ ρ₂) :
    ∀ {r : Rhs}, varBoundRhs r ≤ v0 → evalRhs P ρ₁ r = evalRhs P ρ₂ r
  | .arg a, hb => by simp only [evalRhs, evalArg_agree h hb]
  | .ctor c as, hb => by simp only [evalRhs, evalArgs_agree h hb]
  | .proj x ck i, hb => by simp only [evalRhs, h x (Nat.lt_of_succ_le hb)]
  | .prim op as, hb => by simp only [evalRhs, evalArgs_agree h hb]
  | .call _ _, _ => rfl

private structure AgreeJRel (v0 : Nat) (e₁ e₂ : JEntry) : Prop where
  id_eq : e₁.id = e₂.id
  charged_eq : e₁.charged = e₂.charged
  params_eq : e₁.params = e₂.params
  body_eq : e₁.body = e₂.body
  isRec_eq : e₁.isRec = e₂.isRec
  body_bound : varBoundCode e₁.body ≤ v0
  env_agree : EnvAgreeBelow v0 e₁.env e₂.env

private theorem lookupJ_agreeJRel {v0 : Nat} (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 (AgreeJRel v0) J₁ J₂ →
      match lookupJ j J₁, lookupJ j J₂ with
      | none, none => True
      | some (e₁, r₁), some (e₂, r₂) => AgreeJRel v0 e₁ e₂ ∧ Forall2 (AgreeJRel v0) r₁ r₂
      | _, _ => False
  | [], [], .nil => trivial
  | e₁ :: _, e₂ :: _, .cons he hr => by
    simp only [lookupJ, he.id_eq]
    by_cases hEq : e₂.id = j
    · simp only [hEq, ↓reduceIte]; exact ⟨he, hr⟩
    · simp only [hEq, ↓reduceIte]; exact lookupJ_agreeJRel j hr

private theorem agreeJRel_after {v0 : Nat} {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : AgreeJRel v0 e₁ e₂) (hr : Forall2 (AgreeJRel v0) r₁ r₂) :
    Forall2 (AgreeJRel v0) (e₁.after r₁) (e₂.after r₂) := by
  unfold JEntry.after; rw [he.isRec_eq]
  cases e₂.isRec with
  | false => exact hr
  | true => exact .cons ⟨he.id_eq, rfl, he.params_eq, he.body_eq, rfl, he.body_bound, he.env_agree⟩ hr

private theorem eval_agree_step {P : Program} {v0 : Nat} (k : Nat)
    (hSmall : ∀ k', k' + 1 = k → ∀ c ρ₁ ρ₂ J₁ J₂,
      varBoundCode c ≤ v0 → EnvAgreeBelow v0 ρ₁ ρ₂ → Forall2 (AgreeJRel v0) J₁ J₂ →
      eval P k' ρ₁ J₁ c = eval P k' ρ₂ J₂ c) :
    ∀ m (c : Code) ρ₁ ρ₂ J₁ J₂,
      c.size + jweight J₁ ≤ m → varBoundCode c ≤ v0 → EnvAgreeBelow v0 ρ₁ ρ₂ →
      Forall2 (AgreeJRel v0) J₁ J₂ →
      eval P k ρ₁ J₁ c = eval P k ρ₂ J₂ c := by
  intro m; induction m with
  | zero => intro c _ _ _ _ hm; have := c.size_pos; omega
  | succ m ih =>
    intro c ρ₁ ρ₂ J₁ J₂ hm hB hAg hJ
    cases c with
    | bind x r rest =>
      simp only [varBoundCode, Nat.max_le] at hB
      cases r with
      | call g as =>
        simp only [eval, evalArgs_agree hAg hB.2.1]
        cases evalArgs ρ₂ as with
        | none => rfl
        | some vs =>
          dsimp only
          cases evalCall P k g vs with
          | ok v =>
            exact ih rest _ _ J₁ J₂ (by simp [Code.size] at hm; omega) hB.2.2 (hAg.insert_both x v) hJ
          | timeout | resource _ | trap | stuck => rfl
      | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
        rw [eval_bind_nonCall (by intro _ _ h; cases h), eval_bind_nonCall (by intro _ _ h; cases h),
          evalRhs_agree hAg hB.2.1]
        cases evalRhs P ρ₂ _ with
        | ok v =>
          exact ih rest _ _ J₁ J₂ (by simp [Code.size] at hm; omega) hB.2.2 (hAg.insert_both x v) hJ
        | timeout | resource _ | trap | stuck => rfl
    | jp j ps rec b rest =>
      simp only [varBoundCode, Nat.max_le] at hB
      simp only [eval]
      exact ih rest ρ₁ ρ₂ _ _ (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega)
        hB.2.2 hAg (.cons ⟨rfl, rfl, rfl, rfl, rfl, hB.2.1, hAg⟩ hJ)
    | jmp j as =>
      simp only [eval, evalArgs_agree hAg hB]
      have hlu := lookupJ_agreeJRel j hJ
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
          obtain ⟨he, hr⟩ := hlu
          cases evalArgs ρ₂ as with
          | none => rfl
          | some vs =>
            simp only [he.params_eq, he.charged_eq, he.body_eq]
            by_cases hlen : vs.length = e₂.params.length
            · simp only [hlen, ↓reduceIte]
              cases hch : e₂.charged with
              | false =>
                have hch1 : e₁.charged = false := he.charged_eq.trans hch
                have hw := lookupJ_weight j hl1
                have hwa : jweight (e₁.after r₁) = jweight r₁ := e₁.jweight_after r₁
                simp only [Bool.false_eq_true]
                rw [← he.body_eq]
                exact ih e₁.body _ _ (e₁.after r₁) (e₂.after r₂)
                  (by simp [Code.size, JEntry.weight, hch1] at hm hw ⊢; omega)
                  he.body_bound (he.env_agree.bindAll_both _ _) (agreeJRel_after he hr)
              | true =>
                cases k with
                | zero => rfl
                | succ k0 =>
                  rw [← he.body_eq]
                  exact hSmall k0 rfl e₁.body _ _ (e₁.after r₁) (e₂.after r₂)
                    he.body_bound (he.env_agree.bindAll_both _ _) (agreeJRel_after he hr)
            · simp only [hlen, ↓reduceIte]
    | case s alts d =>
      simp only [varBoundCode, Nat.max_le] at hB
      simp only [eval, hAg s (Nat.lt_of_succ_le hB.1)]
      cases ρ₂.get? s with
      | none => rfl
      | some v =>
        dsimp only
        cases v.asCtor P.known with
        | none => rfl
        | some kv =>
          obtain ⟨key, _⟩ := kv
          dsimp only
          have hA : ∀ (as' : List Alt),
              varBoundAlts as' ≤ v0 → Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              evalAlts P k ρ₁ J₁ key as' d = evalAlts P k ρ₂ J₂ key as' d := by
            intro as'; induction as' with
            | nil =>
              intro _ hsz
              cases d with
              | none => rw [evalAlts, evalAlts]
              | some dc =>
                rw [evalAlts, evalAlts]
                exact ih dc ρ₁ ρ₂ J₁ J₂ (by simp [Code.optSize] at hsz; omega) hB.2.2 hAg hJ
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro hba hsz; simp only [varBoundAlts, Nat.max_le] at hba
                rw [evalAlts, evalAlts]
                by_cases hEq : ak = key
                · simp only [hEq, ↓reduceIte]
                  exact ih ab ρ₁ ρ₂ J₁ J₂ (by simp [Code.altsSize] at hsz; omega) hba.1 hAg hJ
                · simp only [hEq, ↓reduceIte]
                  exact ihA hba.2 (by simp [Code.altsSize] at hsz; omega)
          exact hA alts hB.2.1 (by simp [Code.size] at hm; omega)
    | ret a => simp only [eval, evalArg_agree hAg hB]
    | tcall g as => simp only [eval, evalArgs_agree hAg hB]
    | trap => simp [eval]

private theorem eval_agree {P : Program} {v0 : Nat} (k : Nat) (c : Code) (ρ₁ ρ₂ : Env)
    (hB : varBoundCode c ≤ v0) (hAg : EnvAgreeBelow v0 ρ₁ ρ₂) :
    eval P k ρ₁ [] c = eval P k ρ₂ [] c := by
  have hall : ∀ k c ρ₁ ρ₂ J₁ J₂,
      varBoundCode c ≤ v0 → EnvAgreeBelow v0 ρ₁ ρ₂ → Forall2 (AgreeJRel v0) J₁ J₂ →
      eval P k ρ₁ J₁ c = eval P k ρ₂ J₂ c := by
    intro k; induction k with
    | zero =>
      intro c ρ₁ ρ₂ J₁ J₂ hB hAg hJ
      exact eval_agree_step 0 (fun _ h => nomatch h) (c.size + jweight J₁) c ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hB hAg hJ
    | succ k0 ih =>
      intro c ρ₁ ρ₂ J₁ J₂ hB hAg hJ
      exact eval_agree_step (k0 + 1) (fun k' hk => by cases hk; exact ih)
        (c.size + jweight J₁) c ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hB hAg hJ
  exact hall k c ρ₁ ρ₂ [] [] hB hAg .nil

/-! ## Bool and primitive evaluation lemmas -/

private structure BoolKeysOk (P : Program) (kT kF : Key.CtorKey) where
  hTrue : P.known.boolTrue = some kT
  hFalse : P.known.boolFalse = some kF
  hNe : kT ≠ kF
  ciT : CtorInfo
  ciF : CtorInfo
  hCiT : P.ctorInfo? kT = some ciT
  hCiF : P.ctorInfo? kF = some ciF
  hArT : ciT.arity = 0
  hArF : ciF.arity = 0
  hCiTKey : ciT.key = kT
  hCiFKey : ciF.key = kF

private def BoolKeysOk.run {P : Program} {kT kF : Key.CtorKey} (hb : BoolKeysOk P kT kF) :
    BoolKeysOk (LoopUnroll.run P) kT kF :=
  ⟨hb.hTrue, hb.hFalse, hb.hNe, hb.ciT, hb.ciF, hb.hCiT, hb.hCiF, hb.hArT, hb.hArF, hb.hCiTKey, hb.hCiFKey⟩

private theorem ctorInfo?_key {P : Program} {k : Key.CtorKey} {ci : CtorInfo}
    (h : P.ctorInfo? k = some ci) : ci.key = k := by
  unfold Program.ctorInfo? CtorInfo.ofKey at h
  cases hf : P.ctors.find? (·.key == k) with
  | none => simp [hf] at h
  | some e =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    subst h; rfl

private def boolKeys?_spec {P : Program} {kT kF : Key.CtorKey}
    (h : boolKeys? P = some (kT, kF)) : BoolKeysOk P kT kF := by
  unfold boolKeys? at h
  cases hT : P.known.boolTrue with
  | none => simp [hT] at h
  | some k1 =>
    cases hF : P.known.boolFalse with
    | none => simp [hT, hF] at h
    | some k2 =>
      simp only [hT, hF] at h
      split at h
      · next hne =>
        cases hc1 : P.ctorInfo? k1 with
        | none => simp [hc1] at h
        | some ci1 =>
          cases hc2 : P.ctorInfo? k2 with
          | none => simp [hc1, hc2] at h
          | some ci2 =>
            simp only [hc1, hc2] at h
            split at h
            · next hok =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hok hne
              exact ⟨hT, hF, hne, ci1, ci2, hc1, hc2, hok.1.1.1.1.1, hok.1.1.1.1.2,
                ctorInfo?_key hc1, ctorInfo?_key hc2⟩
            · cases h
      · cases h

private theorem boolVal_true_of {P : Program} {kT kF : Key.CtorKey} (hb : BoolKeysOk P kT kF) :
    boolVal P true = some (.ctor hb.ciT []) := by
  unfold boolVal; simp [hb.hTrue, hb.hCiT]

private theorem boolVal_false_of {P : Program} {kT kF : Key.CtorKey} (hb : BoolKeysOk P kT kF) :
    boolVal P false = some (.ctor hb.ciF []) := by
  unfold boolVal; simp [hb.hFalse, hb.hCiF]

private theorem evalPrim_natBlt_ok {P : Program} {kT kF : Key.CtorKey} (hb : BoolKeysOk P kT kF)
    (a b : Nat) :
    primResult P .natBlt [.lit (.nat a), .lit (.nat b)] =
      .ok (if a < b then .ctor hb.ciT [] else .ctor hb.ciF []) := by
  unfold primResult; simp only [natArgs, Lam.Prim.sem]
  by_cases hlt : a < b
  · simp [hlt, boolVal_true_of hb, Result.ofOption]
  · simp [hlt, boolVal_false_of hb, Result.ofOption]

private theorem evalPrim_natBle_ok {P : Program} {kT kF : Key.CtorKey} (hb : BoolKeysOk P kT kF)
    (a b : Nat) :
    primResult P .natBle [.lit (.nat a), .lit (.nat b)] =
      .ok (if a ≤ b then .ctor hb.ciT [] else .ctor hb.ciF []) := by
  unfold primResult; simp only [natArgs, Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2]
  by_cases hle : a ≤ b
  · simp [hle, boolVal_true_of hb, Result.ofOption]
  · simp [hle, boolVal_false_of hb, Result.ofOption]

private theorem evalPrim_natBeq_ok {P : Program} {kT kF : Key.CtorKey} (hb : BoolKeysOk P kT kF)
    (a b : Nat) :
    primResult P .natBeq [.lit (.nat a), .lit (.nat b)] =
      .ok (if a = b then .ctor hb.ciT [] else .ctor hb.ciF []) := by
  unfold primResult; simp only [natArgs, Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2]
  by_cases heq : a = b
  · simp [heq, boolVal_true_of hb, Result.ofOption]
  · have hbf : (a == b) = false := beq_eq_false_iff_ne.mpr heq
    simp [heq, hbf, boolVal_false_of hb, Result.ofOption]

private theorem evalPrim_natAdd_ok (P : Program) (a b : Nat) :
    primResult P .natAdd [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (a + b))) := by
  simp [primResult, natArgs, Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2]

private theorem evalPrim_natSub_ok (P : Program) (a b : Nat) :
    primResult P .natSub [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (a - b))) := by
  simp [primResult, natArgs, Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2]

private theorem evalPrim_natBin_nonNat (P : Program) {p : Lam.Prim} (hp : p.isArr = false)
    {v1 v2 : Val} (h : (∀ n, v1 ≠ .lit (.nat n)) ∨ (∀ n, v2 ≠ .lit (.nat n))) :
    primResult P p [v1, v2] = .stuck := by
  unfold primResult
  have hna : natArgs [v1, v2] = none := by
    rcases h with h1 | h2
    · cases v1 with
      | lit l => cases l with | nat n => exact absurd rfl (h1 n) | str _ => rfl
      | ctor _ _ | erased => rfl
    · cases v1 with
      | lit l =>
        cases l with
        | str _ => rfl
        | nat _ =>
          cases v2 with
          | lit l2 => cases l2 with | nat n => exact absurd rfl (h2 n) | str _ => rfl
          | ctor _ _ | erased => rfl
      | ctor _ _ | erased => rfl
  rw [hna]; exact arrResult_of_not_arr hp [v1, v2]

private theorem evalPrim_arrSize_arr (P : Program) (c : CtorInfo) (xs : List Val) (hc : c.key = .arr) :
    primResult P (.arr .size) [.ctor c xs] = .ok (.lit (.nat xs.length)) := by
  rw [primResult_arr]; simp [Src.ArrOp.eval, modelOf, Val.asArr, hc]

private theorem evalPrim_arrSize_nonArr (P : Program) (v : Val)
    (h : ∀ c xs, c.key = .arr → v ≠ .ctor c xs) :
    primResult P (.arr .size) [v] = .stuck := by
  rw [primResult_arr]
  cases v with
  | lit _ | erased => simp [Src.ArrOp.eval, modelOf, Val.asArr]
  | ctor c xs =>
    by_cases hc : c.key = .arr
    · exact absurd rfl (h c xs hc)
    · simp [Src.ArrOp.eval, modelOf, Val.asArr, hc]

private theorem evalPrim_nonArr_ok_or_stuck (P : Program) {p : Lam.Prim} (hp : p.isArr = false)
    (vs : List Val) : (∃ v, primResult P p vs = .ok v) ∨ primResult P p vs = .stuck := by
  unfold primResult
  cases natArgs vs with
  | none => right; exact arrResult_of_not_arr hp vs
  | some ns =>
    dsimp only
    cases p.sem ns with
    | none => right; exact arrResult_of_not_arr hp vs
    | some sr =>
      cases sr with
      | nat n => left; exact ⟨.lit (.nat n), rfl⟩
      | bool b =>
        dsimp only [Result.ofOption]
        cases boolVal P b with
        | none => right; rfl
        | some v => left; exact ⟨v, rfl⟩

private theorem evalPrim_u8ToNat_bound (P : Program) (vs : List Val) {v : Val}
    (h : primResult P (.word .w8 .toNat) vs = .ok v) :
    ∃ m, v = .lit (.nat m) ∧ m < 256 := by
  unfold primResult at h
  cases hna : natArgs vs with
  | none => rw [hna] at h; simp [arrResult] at h
  | some ns =>
    simp only [hna] at h
    cases hsem : (Lam.Prim.word .w8 .toNat).sem ns with
    | none => simp [hsem, arrResult] at h
    | some sr =>
      simp only [hsem] at h
      cases sr with
      | bool b =>
        exfalso; rw [Lam.Prim.sem_word] at hsem
        exact Lam.wordSem_ne_bool .w8 .toNat ns b hsem
      | nat m =>
        simp only [Result.ok.injEq] at h; subst h
        rw [Lam.Prim.sem_word] at hsem
        cases ns with
        | nil => simp [Lam.wordSem] at hsem
        | cons p rest =>
          cases rest with
          | nil =>
            obtain ⟨_, _, hp, hm⟩ := Lam.wordSem_one hsem
            rcases hp with hEq | hlt
            · cases hEq
            · exact ⟨m, rfl, by simpa [hm, Src.WordOp.eval, Src.WordResult.val, Src.Width.size, Src.Width.bits] using hlt⟩
          | cons q rest2 =>
            cases rest2 with
            | nil =>
              have h1 := (Lam.wordSem_two hsem).1
              simp [Src.WordOp.arity] at h1
            | cons r rest3 =>
              cases rest3 with
              | nil =>
                have h1 := (Lam.wordSem_three hsem).1
                simp [Src.WordOp.arity] at h1
              | cons _ _ => simp [Lam.wordSem] at hsem

private theorem evalPrim_arrGet_ok (P : Program) (c : CtorInfo) (xs : List Val) (n : Nat)
    (hc : c.key = .arr) (hlt : n < xs.length) :
    ∃ v, primResult P (.arr .get) [.ctor c xs, .lit (.nat n)] = .ok v := by
  rw [primResult_arr]
  simp only [Src.ArrOp.eval, modelOf, Val.asArr, Val.asNat, hc, ↓reduceIte]
  exact ⟨xs[n], by simp [getElem?_pos xs n hlt]⟩

private theorem evalPrim_arrSet_len (P : Program) (c : CtorInfo) (xs : List Val) (idx val v : Val)
    (hc : c.key = .arr) (h : primResult P (.arr .set) [.ctor c xs, idx, val] = .ok v) :
    ∃ xs', v = .ctor (arrInfo xs'.length) xs' ∧ xs'.length = xs.length := by
  rw [primResult_arr] at h
  simp only [Src.ArrOp.eval, modelOf, Val.asArr, hc, ↓reduceIte] at h
  cases idx with
  | lit l =>
    cases l with
    | str _ => simp [Val.asNat] at h
    | nat n =>
      simp only [Val.asNat] at h
      split at h
      · simp only [Result.ok.injEq] at h; subst h
        exact ⟨xs.set n val, rfl, List.length_set⟩
      · cases h
  | ctor _ _ | erased => simp [Val.asNat] at h

private theorem evalPrim_arrPush_len (P : Program) (c : CtorInfo) (xs : List Val) (val v : Val)
    (hc : c.key = .arr) (h : primResult P (.arr .push) [.ctor c xs, val] = .ok v) :
    ∃ xs', v = .ctor (arrInfo xs'.length) xs' ∧ xs.length ≤ xs'.length := by
  rw [primResult_arr] at h
  simp only [Src.ArrOp.eval, modelOf, Val.asArr, hc, ↓reduceIte, Result.ok.injEq] at h
  subst h; exact ⟨xs ++ [val], rfl, by simp⟩

/-! ## Semantics of `ArrGuard`, `Fact`, `VMapOk`, and `classifyBind` -/

private def GuardBound (g : ArrGuard) (initVals : List Val) (len : Nat) : Prop :=
  match g with
  | .constBound _ B => B ≤ len
  | .offBound _ oIdx B => ∃ m, initVals[oIdx]? = some (.lit (.nat m)) ∧ m + B ≤ len

private theorem GuardBound.mono {g : ArrGuard} {initVals : List Val} {l1 l2 : Nat}
    (hle : l1 ≤ l2) (h : GuardBound g initVals l1) : GuardBound g initVals l2 := by
  cases g with
  | constBound _ B => exact Nat.le_trans h hle
  | offBound _ oIdx B => rcases h with ⟨m, hm, hmb⟩; exact ⟨m, hm, Nat.le_trans hmb hle⟩

private def GuardHolds (g : ArrGuard) (initVals : List Val) : Prop :=
  ∃ c xs, c.key = .arr ∧ initVals[guardArrIdx g]? = some (.ctor c xs) ∧ GuardBound g initVals xs.length

private def GuardsHoldPrefix (guards : List ArrGuard) (initVals : List Val) (m : Nat) : Prop :=
  ∀ i < m, ∀ g, guards[i]? = some g → GuardHolds g initVals

private def FactOk (P : Program) (guards : List ArrGuard) (initVals : List Val) (seen : Nat)
    (v : Val) : Fact → Prop
  | .litNat n => v = .lit (.nat n)
  | .addOff oIdx n => ∃ m, initVals[oIdx]? = some (.lit (.nat m)) ∧ v = .lit (.nat (m + n))
  | .ltBound B => ∃ m, v = .lit (.nat m) ∧ m < B
  | .arrWith gIdx =>
    ∃ g, guards[gIdx]? = some g ∧
      (gIdx < seen → ∃ c xs, c.key = .arr ∧ v = .ctor c xs ∧ GuardBound g initVals xs.length) ∧
      (seen ≤ gIdx → initVals[guardArrIdx g]? = some v)
  | .arrLen gIdx =>
    ∃ g, guards[gIdx]? = some g ∧ (gIdx < seen → ∃ len, v = .lit (.nat len) ∧ GuardBound g initVals len)
  | .boolTrue => boolVal P true = some v
  | .ofParam oIdx => initVals[oIdx]? = some v

private def FEnvOk (P : Program) (guards : List ArrGuard) (initVals : List Val) (seen : Nat)
    (fenv : Src.NatMap Fact) (ρ₁ : Env) : Prop :=
  ∀ x fa, fenv.get? x = some fa → ∃ v, ρ₁.get? x = some v ∧ FactOk P guards initVals seen v fa

private def VMapOk (vmap : Src.NatMap Arg) (nextV : Nat) (ρ₁ ρ₂ : Env) : Prop :=
  ∀ x a, vmap.get? x = some a →
    varBoundArg a ≤ nextV ∧ ∃ v, ρ₁.get? x = some v ∧ a.eval ρ₂ = some v

private theorem factOfArg_ok {P : Program} {guards : List ArrGuard} {initVals : List Val}
    {seen : Nat} {fenv : Src.NatMap Fact} {ρ₁ : Env}
    (hf : FEnvOk P guards initVals seen fenv ρ₁) {a : Arg} {fa : Fact}
    (h : factOfArg fenv a = some fa) :
    ∃ v, a.eval ρ₁ = some v ∧ FactOk P guards initVals seen v fa := by
  cases a with
  | var x => exact hf x fa h
  | lit l =>
    cases l with
    | nat n => simp only [factOfArg, Option.some.injEq] at h; subst h; exact ⟨.lit (.nat n), rfl, rfl⟩
    | str _ => simp [factOfArg] at h
  | erased => simp [factOfArg] at h

private theorem substArg?_ok {vmap : Src.NatMap Arg} {nextV : Nat} {ρ₁ ρ₂ : Env}
    (hv : VMapOk vmap nextV ρ₁ ρ₂) {a a' : Arg} (h : substArg? vmap a = some a') :
    varBoundArg a' ≤ nextV ∧ ∃ v, a.eval ρ₁ = some v ∧ a'.eval ρ₂ = some v := by
  cases a with
  | var x => exact hv x a' h
  | lit l => simp only [substArg?, Option.some.injEq] at h; subst h; exact ⟨Nat.zero_le _, .lit l, rfl, rfl⟩
  | erased => simp only [substArg?, Option.some.injEq] at h; subst h; exact ⟨Nat.zero_le _, .erased, rfl, rfl⟩

private theorem substArgs?_ok {vmap : Src.NatMap Arg} {nextV : Nat} {ρ₁ ρ₂ : Env}
    (hv : VMapOk vmap nextV ρ₁ ρ₂) :
    ∀ {as as' : List Arg}, substArgs? vmap as = some as' →
      varBoundArgs as' ≤ nextV ∧ ∃ vs, evalArgs ρ₁ as = some vs ∧ evalArgs ρ₂ as' = some vs
  | [], _, h => by simp only [substArgs?, Option.some.injEq] at h; subst h; exact ⟨Nat.zero_le _, [], rfl, rfl⟩
  | a :: rest, as', h => by
    simp only [substArgs?] at h
    cases ha : substArg? vmap a with
    | none => simp [ha] at h
    | some a' =>
      cases hr : substArgs? vmap rest with
      | none => simp [ha, hr] at h
      | some rest' =>
        simp only [ha, hr, Option.some.injEq] at h; subst h
        obtain ⟨hb1, v, hv1, hv2⟩ := substArg?_ok hv ha
        obtain ⟨hb2, vs, hvs1, hvs2⟩ := substArgs?_ok hv hr
        exact ⟨Nat.max_le.mpr ⟨hb1, hb2⟩, v :: vs, by simp [evalArgs, hv1, hvs1], by simp [evalArgs, hv2, hvs2]⟩

private theorem substRhs?_ok {P : Program} {vmap : Src.NatMap Arg} {nextV : Nat} {ρ₁ ρ₂ : Env}
    (hv : VMapOk vmap nextV ρ₁ ρ₂) {r r' : Rhs} (h : substRhs? vmap r = some r') :
    (∀ f as, r' ≠ .call f as) ∧ varBoundRhs r' ≤ nextV ∧ evalRhs P ρ₂ r' = evalRhs P ρ₁ r := by
  cases r with
  | call _ _ => simp [substRhs?] at h
  | arg a =>
    simp only [substRhs?] at h
    cases ha : substArg? vmap a with
    | none => simp [ha] at h
    | some a' =>
      simp only [ha, Option.map_some, Option.some.injEq] at h; subst h
      obtain ⟨hb1, v, hv1, hv2⟩ := substArg?_ok hv ha
      exact ⟨fun _ _ hc => (by cases hc), hb1, by simp only [evalRhs, hv1, hv2]⟩
  | ctor ci as =>
    simp only [substRhs?] at h
    cases ha : substArgs? vmap as with
    | none => simp [ha] at h
    | some as' =>
      simp only [ha, Option.map_some, Option.some.injEq] at h; subst h
      obtain ⟨hb1, vs, hvs1, hvs2⟩ := substArgs?_ok hv ha
      exact ⟨fun _ _ hc => (by cases hc), hb1, by simp only [evalRhs, hvs1, hvs2]⟩
  | proj y ck i =>
    simp only [substRhs?] at h
    cases hy : vmap.get? y with
    | none => simp [hy] at h
    | some ay =>
      cases ay with
      | lit _ | erased => simp [hy] at h
      | var y' =>
        simp only [hy, Option.some.injEq] at h; subst h
        obtain ⟨hb1, v, hv1, hv2⟩ := hv y (.var y') hy
        exact ⟨fun _ _ hc => (by cases hc), hb1, by simp only [evalRhs, hv1]; rw [show ρ₂.get? y' = some v from hv2]⟩
  | prim op as =>
    simp only [substRhs?] at h
    cases ha : substArgs? vmap as with
    | none => simp [ha] at h
    | some as' =>
      simp only [ha, Option.map_some, Option.some.injEq] at h; subst h
      obtain ⟨hb1, vs, hvs1, hvs2⟩ := substArgs?_ok hv ha
      exact ⟨fun _ _ hc => (by cases hc), hb1, by simp only [evalRhs, hvs1, hvs2]⟩

private theorem idxLtGuard_spec {P : Program} {guards : List ArrGuard} {initVals : List Val}
    {seen gIdx len : Nat} {g : ArrGuard} {vIdx : Val} {idxF : Fact}
    (hg : guards[gIdx]? = some g) (hlen : GuardBound g initVals len)
    (hf : FactOk P guards initVals seen vIdx idxF)
    (hlt : idxLtGuard guards gIdx (some idxF) = true) :
    ∃ n, vIdx = .lit (.nat n) ∧ n < len := by
  unfold idxLtGuard at hlt; rw [hg] at hlt
  cases g with
  | constBound _ B =>
    cases idxF with
    | litNat n => simp only [decide_eq_true_eq] at hlt; exact ⟨n, hf, Nat.lt_of_lt_of_le hlt hlen⟩
    | ltBound M =>
      simp only [decide_eq_true_eq] at hlt; rcases hf with ⟨m, rfl, hm⟩
      exact ⟨m, rfl, Nat.lt_of_lt_of_le hm (Nat.le_trans hlt hlen)⟩
    | addOff _ _ | arrWith _ | arrLen _ | boolTrue | ofParam _ => simp at hlt
  | offBound _ oIdx B =>
    cases idxF with
    | addOff oIdx' n =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlt
      rcases hlt with ⟨rfl, hn⟩; rcases hf with ⟨m1, hm1, rfl⟩; rcases hlen with ⟨m2, hm2, hm2b⟩
      rw [hm1] at hm2; cases hm2; exact ⟨m1 + n, rfl, by omega⟩
    | litNat _ | ltBound _ | arrWith _ | arrLen _ | boolTrue | ofParam _ => simp at hlt

private theorem VMapOk.insert_fresh {vmap : Src.NatMap Arg} {nextV : Nat} {ρ₁ ρ₂ : Env}
    (hv : VMapOk vmap nextV ρ₁ ρ₂) (x : Var) (v : Val) :
    VMapOk (vmap.insert x (.var nextV)) (nextV + 1) (ρ₁.insert x v) (ρ₂.insert nextV v) := by
  intro y a hget
  by_cases hyx : y = x
  · subst hyx; rw [nm_get?_insert_self] at hget; cases hget
    exact ⟨Nat.le_refl _, v, nm_get?_insert_self _ _ _, by simp [Arg.eval, nm_get?_insert_self]⟩
  · rw [nm_get?_insert_ne hyx] at hget
    obtain ⟨hb, w, hw1, hw2⟩ := hv y a hget
    refine ⟨Nat.le_trans hb (Nat.le_succ _), w, by rw [nm_get?_insert_ne hyx]; exact hw1, ?_⟩
    cases a with
    | lit _ | erased => exact hw2
    | var z =>
      simp only [Arg.eval] at hw2 ⊢
      rw [nm_get?_insert_ne (Nat.ne_of_lt (Nat.lt_of_succ_le hb))]; exact hw2

private theorem VMapOk.insert_alias {vmap : Src.NatMap Arg} {nextV : Nat} {ρ₁ ρ₂ : Env}
    (hv : VMapOk vmap nextV ρ₁ ρ₂) (x : Var) (a' : Arg) (v : Val)
    (hb : varBoundArg a' ≤ nextV) (hev : a'.eval ρ₂ = some v) :
    VMapOk (vmap.insert x a') nextV (ρ₁.insert x v) ρ₂ := by
  intro y a hget
  by_cases hyx : y = x
  · subst hyx; rw [nm_get?_insert_self] at hget; cases hget
    exact ⟨hb, v, nm_get?_insert_self _ _ _, hev⟩
  · rw [nm_get?_insert_ne hyx] at hget
    obtain ⟨hby, w, hw1, hw2⟩ := hv y a hget
    exact ⟨hby, w, by rw [nm_get?_insert_ne hyx]; exact hw1, hw2⟩

private theorem VMapOk.erase_left {vmap : Src.NatMap Arg} {nextV : Nat} {ρ₁ ρ₂ : Env}
    (hv : VMapOk vmap nextV ρ₁ ρ₂) (x : Var) (v : Val) :
    VMapOk (vmap.erase x) nextV (ρ₁.insert x v) ρ₂ := by
  intro y a hget
  by_cases hyx : y = x
  · subst hyx; rw [nm_get?_erase_self] at hget; cases hget
  · rw [nm_get?_erase_ne hyx] at hget
    obtain ⟨hby, w, hw1, hw2⟩ := hv y a hget
    exact ⟨hby, w, by rw [nm_get?_insert_ne hyx]; exact hw1, hw2⟩

private theorem VMapOk.mono_env {vmap : Src.NatMap Arg} {n1 n2 : Nat} {ρ₁ ρ₂ ρ₂' : Env}
    (hv : VMapOk vmap n1 ρ₁ ρ₂) (hle : n1 ≤ n2) (hag : EnvAgreeBelow n1 ρ₂ ρ₂') :
    VMapOk vmap n2 ρ₁ ρ₂' := by
  intro x a hget
  obtain ⟨hb, w, hw1, hw2⟩ := hv x a hget
  exact ⟨Nat.le_trans hb hle, w, hw1, by rw [← evalArg_agree hag hb]; exact hw2⟩

private theorem FEnvOk.insert_ok {P : Program} {guards : List ArrGuard} {initVals : List Val}
    {seen : Nat} {fenv : Src.NatMap Fact} {ρ₁ : Env}
    (hf : FEnvOk P guards initVals seen fenv ρ₁) (x : Var) (v : Val) (fa : Fact)
    (hfa : FactOk P guards initVals seen v fa) :
    FEnvOk P guards initVals seen (fenv.insert x fa) (ρ₁.insert x v) := by
  intro y fy hget
  by_cases hyx : y = x
  · subst hyx; rw [nm_get?_insert_self] at hget; cases hget
    exact ⟨v, nm_get?_insert_self _ _ _, hfa⟩
  · rw [nm_get?_insert_ne hyx] at hget
    obtain ⟨w, hw, hok⟩ := hf y fy hget
    exact ⟨w, by rw [nm_get?_insert_ne hyx]; exact hw, hok⟩

private theorem FEnvOk.erase_ok {P : Program} {guards : List ArrGuard} {initVals : List Val}
    {seen : Nat} {fenv : Src.NatMap Fact} {ρ₁ : Env}
    (hf : FEnvOk P guards initVals seen fenv ρ₁) (x : Var) (v : Val) :
    FEnvOk P guards initVals seen (fenv.erase x) (ρ₁.insert x v) := by
  intro y fy hget
  by_cases hyx : y = x
  · subst hyx; rw [nm_get?_erase_self] at hget; cases hget
  · rw [nm_get?_erase_ne hyx] at hget
    obtain ⟨w, hw, hok⟩ := hf y fy hget
    exact ⟨w, by rw [nm_get?_insert_ne hyx]; exact hw, hok⟩

private theorem bindSpecParams_ok {P : Program} {guards : List ArrGuard} {initVals : List Val}
    {seen nextV : Nat} :
    ∀ {ps : List Var} {as as' : List Arg} {vs : List Val}
      {vmap0 : Src.NatMap Arg} {fenv1 fenv0 : Src.NatMap Fact} {ρ₁ ρe ρ₂ : Env},
      as.length = ps.length →
      evalArgs ρ₁ as = some vs →
      evalArgs ρ₂ as' = some vs →
      varBoundArgs as' ≤ nextV →
      FEnvOk P guards initVals seen fenv1 ρ₁ →
      VMapOk vmap0 nextV ρe ρ₂ →
      FEnvOk P guards initVals seen fenv0 ρe →
      let (vm', fm') := bindSpecParams ps as' (as.map (factOfArg fenv1)) vmap0 fenv0
      VMapOk vm' nextV (bindAll ρe ps vs) ρ₂ ∧ FEnvOk P guards initVals seen fm' (bindAll ρe ps vs)
  | [], [], [], [], _, _, _, _, _, _, _, _, _, _, _, hv0, hf0 => ⟨hv0, hf0⟩
  | [], [], a' :: as', _, _, _, _, _, _, ρ₂, _, h1, h2, _, _, _, _ => by
    simp only [evalArgs, Option.some.injEq] at h1; subst h1
    simp only [evalArgs] at h2
    cases h : a'.eval ρ₂ with
    | none => simp [h] at h2
    | some _ => cases h' : evalArgs ρ₂ as' <;> simp [h, h'] at h2
  | [], _ :: _, _, _, _, _, _, _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, a :: as, [], _, _, _, _, ρ₁, _, _, _, h1, h2, _, _, _, _ => by
    simp only [evalArgs, Option.some.injEq] at h2; subst h2
    simp only [evalArgs] at h1
    cases h : a.eval ρ₁ with
    | none => simp [h] at h1
    | some _ => cases h' : evalArgs ρ₁ as <;> simp [h, h'] at h1
  | p :: ps, a :: as, a' :: as', vs, vmap0, fenv1, fenv0, ρ₁, ρe, ρ₂,
      hlen, h1, h2, hb, hf1, hv0, hf0 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [varBoundArgs, Nat.max_le] at hb
    simp only [evalArgs] at h1 h2
    cases ha1 : a.eval ρ₁ with
    | none => simp [ha1] at h1
    | some v1 =>
      cases ha1r : evalArgs ρ₁ as with
      | none => simp [ha1, ha1r] at h1
      | some vs' =>
        simp only [ha1, ha1r, Option.some.injEq] at h1; subst h1
        cases ha2 : a'.eval ρ₂ with
        | none => simp [ha2] at h2
        | some v =>
          cases ha2r : evalArgs ρ₂ as' with
          | none => simp [ha2, ha2r] at h2
          | some vs2 =>
            simp only [ha2, ha2r, Option.some.injEq, List.cons.injEq] at h2
            obtain ⟨rfl, rfl⟩ := h2
            simp only [List.map_cons, bindSpecParams, bindAll]
            have hv1 : VMapOk (vmap0.insert p a') nextV (ρe.insert p v) ρ₂ :=
              hv0.insert_alias p a' v hb.1 ha2
            have hfNext : FEnvOk P guards initVals seen
                (match factOfArg fenv1 a with | some fa => fenv0.insert p fa | none => fenv0.erase p)
                (ρe.insert p v) := by
              cases hfa : factOfArg fenv1 a with
              | none => exact hf0.erase_ok p v
              | some fa =>
                obtain ⟨v', hv', hok⟩ := factOfArg_ok hf1 hfa
                rw [ha1] at hv'; cases hv'
                exact hf0.insert_ok p v fa hok
            exact bindSpecParams_ok hlen ha1r ha2r hb.2 hf1 hv1 hfNext

private def SpecJRel (P : Program) (guards : List ArrGuard) (initVals : List Val)
    (seen nextV : Nat) (ρ₂ : Env) (e₁ : JEntry) (e₂ : SpecJ) : Prop :=
  e₁.id = e₂.id ∧ e₁.charged = false ∧ e₁.isRec = false ∧
  e₁.params = e₂.params ∧ e₁.body = e₂.body ∧
  VMapOk e₂.vmap nextV e₁.env ρ₂ ∧
  FEnvOk P guards initVals seen e₂.fenv e₁.env

private theorem SpecJRel.mono_env {P : Program} {guards : List ArrGuard} {initVals : List Val}
    {seen n1 n2 : Nat} {ρ₂ ρ₂' : Env} {J₁ : List JEntry} {J₂ : List SpecJ}
    (hJ : Forall2 (SpecJRel P guards initVals seen n1 ρ₂) J₁ J₂)
    (hle : n1 ≤ n2) (hag : EnvAgreeBelow n1 ρ₂ ρ₂') :
    Forall2 (SpecJRel P guards initVals seen n2 ρ₂') J₁ J₂ := by
  induction hJ with
  | nil => exact .nil
  | cons he _ ih =>
    exact .cons ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1,
      he.2.2.2.2.2.1.mono_env hle hag, he.2.2.2.2.2.2⟩ ih

private theorem lookupSpecJ_rel {P : Program} {guards : List ArrGuard} {initVals : List Val}
    {seen nextV : Nat} {ρ₂ : Env} (j : JoinId) :
    ∀ {J₁ : List JEntry} {J₂ : List SpecJ},
      Forall2 (SpecJRel P guards initVals seen nextV ρ₂) J₁ J₂ →
      match lookupJ j J₁, lookupSpecJ j J₂ with
      | none, none => True
      | some (e₁, r₁), some (e₂, r₂) =>
        SpecJRel P guards initVals seen nextV ρ₂ e₁ e₂ ∧
        Forall2 (SpecJRel P guards initVals seen nextV ρ₂) r₁ r₂
      | _, _ => False
  | [], [], .nil => trivial
  | e₁ :: _, e₂ :: _, .cons he hr => by
    simp only [lookupJ, lookupSpecJ, he.1]
    by_cases hEq : e₂.id = j
    · simp only [hEq, beq_self_eq_true, ↓reduceIte]; exact ⟨he, hr⟩
    · have hb : (e₂.id == j) = false := beq_eq_false_iff_ne.mpr hEq
      simp only [hEq, hb, Bool.false_eq_true, ↓reduceIte]; exact lookupSpecJ_rel j hr

private theorem wrapBinds_append (bs1 bs2 : List (Var × Rhs)) (tail : Code) :
    wrapBinds (bs1 ++ bs2) tail = wrapBinds bs1 (wrapBinds bs2 tail) := by
  induction bs1 with
  | nil => rfl
  | cons b rest ih => cases b; simp only [List.cons_append, wrapBinds, ih]

private def AccOk (P : Program) (ρ₂_start ρ₂_cur : Env) (acc : List (Var × Rhs)) : Prop :=
  ∀ (k : Nat) (tail : Code),
    eval P k ρ₂_start [] (wrapBinds acc.reverse tail) = eval P k ρ₂_cur [] tail

private theorem AccOk.nil (P : Program) (ρ₂ : Env) : AccOk P ρ₂ ρ₂ [] :=
  fun _ _ => rfl

private theorem AccOk.snoc {P : Program} {nextV : Nat} {ρ₂_start ρ₂ : Env} {acc : List (Var × Rhs)}
    (hAcc : AccOk P ρ₂_start ρ₂ acc) {r' : Rhs} {v : Val}
    (hnc : ∀ f as, r' ≠ .call f as) (hev : evalRhs P ρ₂ r' = .ok v) :
    AccOk P ρ₂_start (ρ₂.insert nextV v) ((nextV, r') :: acc) := by
  intro k tail
  simp only [List.reverse_cons, wrapBinds_append, wrapBinds]
  rw [hAcc k (.bind nextV r' tail), eval_bind_nonCall hnc, hev]

private theorem eval_wrapBinds_err {P : Program} {nextV : Nat} {ρ₂_start ρ₂ : Env}
    {acc : List (Var × Rhs)} (hAcc : AccOk P ρ₂_start ρ₂ acc)
    {r' : Rhs} (hnc : ∀ f as, r' ≠ .call f as)
    {res : Result Val} (hev : evalRhs P ρ₂ r' = res) (hnok : ∀ v, res ≠ .ok v)
    (k : Nat) (bs : List (Var × Rhs)) (tail : Code) :
    eval P k ρ₂_start [] (wrapBinds (((nextV, r') :: acc).reverse ++ bs) tail) = res := by
  simp only [List.reverse_cons, List.append_assoc, List.singleton_append, wrapBinds_append, wrapBinds]
  rw [hAcc k (.bind nextV r' (wrapBinds bs tail)), eval_bind_nonCall hnc, hev]
  cases res with
  | ok v => exact absurd rfl (hnok v)
  | timeout | resource _ | trap | stuck => rfl

private theorem specStep_acc_prefix {f nParams iIdx iter : Nat} {kT : Key.CtorKey}
    {guards : List ArrGuard} :
    ∀ {fuel : Nat} {c : Code} {vmap : Src.NatMap Arg} {fenv : Src.NatMap Fact}
      {jEnv : List SpecJ} {seen : Nat} {offDem : Src.NatSet} {nextV : Nat}
      {acc binds : List (Var × Rhs)} {nextArgs : List Arg} {seenOut nextVOut : Nat},
      specStep f nParams iIdx iter kT guards fuel c vmap fenv jEnv seen offDem nextV acc =
        some (binds, nextArgs, seenOut, nextVOut) →
      ∃ suf, binds = acc.reverse ++ suf ∧ nextV ≤ nextVOut
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [specStep] at h
  | fuel + 1, c, vmap, fenv, jEnv, seen, offDem, nextV, acc, binds, nextArgs, seenOut, nextVOut, h => by
    unfold specStep at h
    cases c with
    | ret _ | trap => simp at h
    | tcall g as =>
      dsimp only at h
      cases hai : as[iIdx]? with
      | none => simp [hai] at h
      | some aI =>
        simp only [hai] at h
        split at h
        · cases hsub : substArgs? vmap as with
          | none => simp [hsub] at h
          | some as' =>
            simp only [hsub, Option.some.injEq, Prod.mk.injEq] at h
            exact ⟨[], by simp [← h.1], by omega⟩
        · cases h
    | jp j ps rec b k =>
      dsimp only at h
      cases rec with
      | true => simp at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact specStep_acc_prefix h
    | jmp j as =>
      dsimp only at h
      cases hlu : lookupSpecJ j jEnv with
      | none => simp [hlu] at h
      | some p =>
        obtain ⟨e, restJ⟩ := p; simp only [hlu] at h
        split at h
        · cases h
        · cases hsub : substArgs? vmap as with
          | none => simp [hsub] at h
          | some as' => simp only [hsub] at h; exact specStep_acc_prefix h
    | case s alts d =>
      dsimp only at h
      split at h
      · cases hfa : findAlt kT alts d with
        | none => simp [hfa] at h
        | some bT => simp only [hfa] at h; exact specStep_acc_prefix h
      · cases h
    | bind x r k =>
      dsimp only at h
      split at h
      · cases h
      · cases hcl : classifyBind iter guards vmap fenv seen offDem x r with
        | none => simp [hcl] at h
        | some res =>
          simp only [hcl] at h
          cases res with
          | skip vm' fm' s' => exact specStep_acc_prefix h
          | emit r' fm' od' =>
            obtain ⟨suf, hsuf, hle⟩ := specStep_acc_prefix h
            exact ⟨(nextV, r') :: suf, by simp [hsuf], Nat.le_trans (Nat.le_succ _) hle⟩

private theorem checkNextGuards_spec {P : Program} {guards : List ArrGuard} {initVals : List Val}
    {fenv : Src.NatMap Fact} {ρ₁ : Env} {nextArgs : List Arg} {nextVals : List Val}
    (hf : FEnvOk P guards initVals guards.length fenv ρ₁)
    (hArgs : evalArgs ρ₁ nextArgs = some nextVals) :
    ∀ {m : Nat}, m ≤ guards.length → checkNextGuards guards fenv nextArgs m = true →
      ∀ i < m, ∀ g, guards[i]? = some g →
        (∃ c xs, c.key = .arr ∧ nextVals[guardArrIdx g]? = some (.ctor c xs) ∧ GuardBound g initVals xs.length) ∧
        (∀ a o B, g = .offBound a o B → nextVals[o]? = initVals[o]?)
  | 0, _, _, _, hi, _, _ => nomatch hi
  | m + 1, hm, hchk, i, hi, g, hg => by
    simp only [checkNextGuards, Bool.and_eq_true] at hchk
    by_cases him : i = m
    · subst him
      have h1 := hchk.1; rw [hg] at h1
      have evalArg_get? : ∀ {idx : Nat} {a : Arg}, nextArgs[idx]? = some a →
          ∃ v, a.eval ρ₁ = some v ∧ nextVals[idx]? = some v := by
        intro idx a ha
        clear hchk h1 hg hm hi
        induction nextArgs generalizing idx nextVals with
        | nil => simp at ha
        | cons b bs ih =>
          simp only [evalArgs] at hArgs
          cases hb : b.eval ρ₁ with
          | none => simp [hb] at hArgs
          | some w =>
            cases hbs : evalArgs ρ₁ bs with
            | none => simp [hb, hbs] at hArgs
            | some ws =>
              simp only [hb, hbs, Option.some.injEq] at hArgs; subst hArgs
              cases idx with
              | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; subst ha; exact ⟨w, hb, by simp⟩
              | succ j => exact ih hbs ha
      cases g with
      | constBound aIdx B =>
        cases ha : nextArgs[aIdx]? with
        | none => simp [ha] at h1
        | some a =>
          simp only [ha, beq_iff_eq] at h1
          obtain ⟨v, hva, hnv⟩ := evalArg_get? ha
          obtain ⟨v', hv', hok⟩ := factOfArg_ok hf h1
          rw [hva] at hv'; cases hv'
          rcases hok with ⟨g', hg', hlt, _⟩
          rw [hg] at hg'; cases hg'
          obtain ⟨c, xs, hck, rfl, hgb⟩ := hlt (by omega)
          exact ⟨⟨c, xs, hck, hnv, hgb⟩, fun _ _ _ h => by cases h⟩
      | offBound aIdx oIdx B =>
        cases ha : nextArgs[aIdx]? with
        | none => simp [ha] at h1
        | some a =>
          cases ho : nextArgs[oIdx]? with
          | none => simp [ha, ho] at h1
          | some o =>
            simp only [ha, ho, Bool.and_eq_true, beq_iff_eq] at h1
            obtain ⟨va, hva, hnva⟩ := evalArg_get? ha
            obtain ⟨vo, hvo, hnvo⟩ := evalArg_get? ho
            obtain ⟨va', hva', hoka⟩ := factOfArg_ok hf h1.1
            obtain ⟨vo', hvo', hoko⟩ := factOfArg_ok hf h1.2
            rw [hva] at hva'; cases hva'
            rw [hvo] at hvo'; cases hvo'
            rcases hoka with ⟨g', hg', hlt, _⟩
            rw [hg] at hg'; cases hg'
            obtain ⟨c, xs, hck, rfl, hgb⟩ := hlt (by omega)
            refine ⟨⟨c, xs, hck, hnva, hgb⟩, fun a' o' B' heq => ?_⟩
            cases heq; rw [hnvo, hoko]
    · exact checkNextGuards_spec hf hArgs (by omega) hchk.2 i (by omega) g hg

private def ClassifyBindOk (P : Program) (guards : List ArrGuard) (initVals : List Val)
    (vmap : Src.NatMap Arg) (nextV : Nat) (x : Var) (r : Rhs) (ρ₁ ρ₂ : Env) :
    StepBindRes → Prop
  | .skip vmap' fenv' _ =>
    ∃ v, evalRhs P ρ₁ r = .ok v ∧
      VMapOk vmap' nextV (ρ₁.insert x v) ρ₂ ∧
      FEnvOk P guards initVals guards.length fenv' (ρ₁.insert x v)
  | .emit r' fenv' _ =>
    (∀ f as, r' ≠ .call f as) ∧
    evalRhs P ρ₂ r' = evalRhs P ρ₁ r ∧
    (∀ v, evalRhs P ρ₁ r = .ok v →
      VMapOk (vmap.insert x (.var nextV)) (nextV + 1) (ρ₁.insert x v) (ρ₂.insert nextV v) ∧
      FEnvOk P guards initVals guards.length fenv' (ρ₁.insert x v))

private theorem emit_fast_sound {P : Program} {guards : List ArrGuard} {initVals : List Val}
    {vmap : Src.NatMap Arg} {fenv' : Src.NatMap Fact} {od' : Src.NatSet}
    {nextV : Nat} {x : Var} {r : Rhs} {res : StepBindRes} {ρ₁ ρ₂ : Env}
    (hv : VMapOk vmap nextV ρ₁ ρ₂)
    (hnc : ∀ f as, r ≠ .call f as)
    (hmap : (substRhs? vmap r).map (fun r' => StepBindRes.emit r' fenv' od') = some res)
    (hfe : ∀ v, evalRhs P ρ₁ r = .ok v → FEnvOk P guards initVals guards.length fenv' (ρ₁.insert x v)) :
    (∀ f as, r ≠ .call f as) ∧ ClassifyBindOk P guards initVals vmap nextV x r ρ₁ ρ₂ res := by
  cases hsub : substRhs? vmap r with
  | none => simp [hsub] at hmap
  | some r' =>
    simp only [hsub, Option.map_some, Option.some.injEq] at hmap
    subst hmap
    obtain ⟨hnc', _, heq⟩ := substRhs?_ok hv hsub
    exact ⟨hnc, hnc', heq, fun v hvOk => ⟨hv.insert_fresh x v, hfe v hvOk⟩⟩

private theorem classifyBind_fast_sound {P : Program} {kT kF : Key.CtorKey}
    (hb : BoolKeysOk P kT kF) {iter : Nat} {guards : List ArrGuard} {initVals : List Val}
    {vmap : Src.NatMap Arg} {fenv : Src.NatMap Fact} {seen : Nat} {offDem : Src.NatSet}
    {nextV : Nat} {x : Var} {r : Rhs} {res : StepBindRes} {ρ₁ ρ₂ : Env}
    (hcl : classifyBind iter guards vmap fenv seen offDem x r = some res)
    (hv : VMapOk vmap nextV ρ₁ ρ₂)
    (hf : FEnvOk P guards initVals guards.length fenv ρ₁) :
    (∀ f as, r ≠ .call f as) ∧ ClassifyBindOk P guards initVals vmap nextV x r ρ₁ ρ₂ res := by
  unfold classifyBind at hcl; dsimp only at hcl
  cases r with
  | call _ _ => simp [substRhs?] at hcl
  | arg a =>
    cases ha : substArg? vmap a with
    | none => simp [ha] at hcl
    | some a' =>
      simp only [ha, Option.some.injEq] at hcl; subst hcl
      obtain ⟨hba', v, hv1, hv2⟩ := substArg?_ok hv ha
      refine ⟨fun _ _ h => (by cases h), v, by simp [evalRhs, hv1, Result.ofOption],
        hv.insert_alias x a' v hba' hv2, ?_⟩
      cases hfa : factOfArg fenv a with
      | none => exact hf.erase_ok x v
      | some fa =>
        obtain ⟨v', hv', hok⟩ := factOfArg_ok hf hfa
        rw [hv1] at hv'; cases hv'
        exact hf.insert_ok x v fa hok
  | ctor ci as =>
    exact emit_fast_sound hv (fun _ _ h => by cases h) hcl (fun v _ => hf.erase_ok x v)
  | proj y ck i =>
    exact emit_fast_sound hv (fun _ _ h => by cases h) hcl (fun v _ => hf.erase_ok x v)
  | prim op as =>
    have hMapEmit : ∀ (fenv' : Src.NatMap Fact) (od' : Src.NatSet),
        (substRhs? vmap (.prim op as)).map (fun r' => StepBindRes.emit r' fenv' od') = some res →
        (∀ v, evalRhs P ρ₁ (.prim op as) = .ok v → FEnvOk P guards initVals guards.length fenv' (ρ₁.insert x v)) →
        (∀ f as', Rhs.prim op as ≠ .call f as') ∧
        ClassifyBindOk P guards initVals vmap nextV x (.prim op as) ρ₁ ρ₂ res :=
      fun _ _ hmap hfe => emit_fast_sound hv (fun _ _ h => by cases h) hmap hfe
    cases op with
    | arr aop =>
      cases aop with
      | size =>
        cases as with
        | cons a rest =>
          cases rest with
          | nil =>
            cases hfa : factOfArg fenv a with
            | none =>
              simp only [hfa] at hcl
              exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
            | some fa =>
              cases fa with
              | arrWith gIdx =>
                simp only [hfa] at hcl
                split at hcl
                · cases hcl
                · simp only [Option.some.injEq] at hcl; subst hcl
                  obtain ⟨va, hva, hok⟩ := factOfArg_ok hf hfa
                  rcases hok with ⟨g, hg, hlt, _⟩
                  have hgLt : gIdx < guards.length := (List.getElem?_eq_some_iff.mp hg).1
                  obtain ⟨c, xs, hck, rfl, hgb⟩ := hlt hgLt
                  refine ⟨fun _ _ h => (by cases h), .lit (.nat xs.length), ?_,
                    hv.erase_left x _, hf.insert_ok x _ (.arrLen gIdx) ⟨g, hg, fun _ => ⟨xs.length, rfl, hgb⟩⟩⟩
                  simp only [evalRhs, evalArgs, hva]
                  exact evalPrim_arrSize_arr P c xs hck
              | litNat _ | addOff _ _ | ltBound _ | arrLen _ | boolTrue | ofParam _ =>
                simp only [hfa] at hcl
                exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
          | cons _ _ => exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
        | nil => exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
      | set =>
        cases as with
        | cons aArr r1 =>
          cases r1 with
          | cons aIdx r2 =>
            cases r2 with
            | cons aVal r3 =>
              cases r3 with
              | nil =>
                cases hsub : substRhs? vmap (.prim (.arr .set) [aArr, aIdx, aVal]) with
                | none => simp [hsub] at hcl
                | some r' =>
                  simp only [hsub, Option.map_some, Option.some.injEq] at hcl; subst hcl
                  obtain ⟨hnc', _, heq⟩ := substRhs?_ok hv hsub
                  refine ⟨fun _ _ h => (by cases h), hnc', heq, fun v hvOk => ⟨hv.insert_fresh x v, ?_⟩⟩
                  cases hfa : factOfArg fenv aArr with
                  | none => exact hf.erase_ok x v
                  | some fa =>
                    cases fa with
                    | arrWith gIdx =>
                      obtain ⟨va, hva, g, hg, hlt, _⟩ := factOfArg_ok hf hfa
                      have hgLt : gIdx < guards.length := (List.getElem?_eq_some_iff.mp hg).1
                      obtain ⟨c, xs, hck, rfl, hgb⟩ := hlt hgLt
                      simp only [evalRhs, evalArgs, hva] at hvOk
                      cases hi : aIdx.eval ρ₁ with
                      | none => simp [hi] at hvOk
                      | some vi =>
                        cases hval : aVal.eval ρ₁ with
                        | none => simp [hi, hval] at hvOk
                        | some vv =>
                          simp only [hi, hval] at hvOk
                          obtain ⟨xs', rfl, hlenEq⟩ := evalPrim_arrSet_len P c xs vi vv v hck hvOk
                          exact hf.insert_ok x _ (.arrWith gIdx)
                            ⟨g, hg, fun _ => ⟨arrInfo xs'.length, xs', rfl, rfl, hlenEq ▸ hgb⟩,
                              fun hge => absurd hgLt (Nat.not_lt.mpr hge)⟩
                    | litNat _ | addOff _ _ | ltBound _ | arrLen _ | boolTrue | ofParam _ =>
                      exact hf.erase_ok x v
              | cons _ _ => exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
            | nil => exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
          | nil => exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
        | nil => exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
      | push =>
        cases as with
        | cons aArr r1 =>
          cases r1 with
          | cons aVal r2 =>
            cases r2 with
            | nil =>
              cases hsub : substRhs? vmap (.prim (.arr .push) [aArr, aVal]) with
              | none => simp [hsub] at hcl
              | some r' =>
                simp only [hsub, Option.map_some, Option.some.injEq] at hcl; subst hcl
                obtain ⟨hnc', _, heq⟩ := substRhs?_ok hv hsub
                refine ⟨fun _ _ h => (by cases h), hnc', heq, fun v hvOk => ⟨hv.insert_fresh x v, ?_⟩⟩
                cases hfa : factOfArg fenv aArr with
                | none => exact hf.erase_ok x v
                | some fa =>
                  cases fa with
                  | arrWith gIdx =>
                    obtain ⟨va, hva, g, hg, hlt, _⟩ := factOfArg_ok hf hfa
                    have hgLt : gIdx < guards.length := (List.getElem?_eq_some_iff.mp hg).1
                    obtain ⟨c, xs, hck, rfl, hgb⟩ := hlt hgLt
                    simp only [evalRhs, evalArgs, hva] at hvOk
                    cases hval : aVal.eval ρ₁ with
                    | none => simp [hval] at hvOk
                    | some vv =>
                      simp only [hval] at hvOk
                      obtain ⟨xs', rfl, hlenLe⟩ := evalPrim_arrPush_len P c xs vv v hck hvOk
                      exact hf.insert_ok x _ (.arrWith gIdx)
                        ⟨g, hg, fun _ => ⟨arrInfo xs'.length, xs', rfl, rfl, hgb.mono hlenLe⟩,
                          fun hge => absurd hgLt (Nat.not_lt.mpr hge)⟩
                  | litNat _ | addOff _ _ | ltBound _ | arrLen _ | boolTrue | ofParam _ =>
                    exact hf.erase_ok x v
            | cons _ _ => exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
          | nil => exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
        | nil => exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
      | _ => exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
    | natBlt =>
      cases as with
      | cons a1 r1 =>
        cases r1 with
        | cons a2 r2 =>
          cases r2 with
          | nil =>
            cases hfa2 : factOfArg fenv a2 with
            | none =>
              simp only [hfa2] at hcl
              exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
            | some fa2 =>
              cases fa2 with
              | arrLen gIdx =>
                simp only [hfa2] at hcl
                split at hcl
                · next hcond =>
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                  simp only [Option.some.injEq] at hcl; subst hcl
                  obtain ⟨v2, hv2, g, hg, hlen2⟩ := factOfArg_ok hf hfa2
                  obtain ⟨len, rfl, hgb⟩ := hlen2 (List.getElem?_eq_some_iff.mp hg).1
                  cases hfa1 : factOfArg fenv a1 with
                  | none => simp [hfa1, idxLtGuard] at hcond
                  | some fa1 =>
                    rw [hfa1] at hcond
                    obtain ⟨v1, hv1, hok1⟩ := factOfArg_ok hf hfa1
                    obtain ⟨n, rfl, hlt⟩ := idxLtGuard_spec hg hgb hok1 hcond.2
                    refine ⟨fun _ _ h => (by cases h), .ctor hb.ciT [], ?_,
                      hv.erase_left x _, hf.insert_ok x _ .boolTrue (boolVal_true_of hb)⟩
                    simp only [evalRhs, evalArgs, hv1, hv2]
                    rw [evalPrim_natBlt_ok hb n len]; simp [hlt]
                · exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
              | litNat _ | addOff _ _ | ltBound _ | arrWith _ | boolTrue | ofParam _ =>
                simp only [hfa2] at hcl
                exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
          | cons _ _ => exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
        | nil => exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
      | nil => exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
    | natAdd =>
      cases as with
      | cons a1 r1 =>
        cases r1 with
        | cons a2 r2 =>
          cases r2 with
          | nil =>
            cases h1 : factOfArg fenv a1 with
            | none =>
              simp only [h1] at hcl
              exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
            | some fa1 =>
              cases h2 : factOfArg fenv a2 with
              | none =>
                simp only [h1, h2] at hcl
                exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
              | some fa2 =>
                simp only [h1, h2] at hcl
                cases fa1 with
                | litNat m =>
                  cases fa2 with
                  | litNat n =>
                    simp only [Option.some.injEq] at hcl; subst hcl
                    obtain ⟨v1, hv1, rfl⟩ := factOfArg_ok hf h1
                    obtain ⟨v2, hv2, rfl⟩ := factOfArg_ok hf h2
                    refine ⟨fun _ _ h => (by cases h), .lit (.nat (m + n)), ?_,
                      hv.insert_alias x (.lit (.nat (m + n))) _ (Nat.zero_le _) rfl,
                      hf.insert_ok x _ (.litNat (m + n)) rfl⟩
                    simp only [evalRhs, evalArgs, hv1, hv2]; exact evalPrim_natAdd_ok P m n
                  | ofParam oIdx =>
                    refine hMapEmit (fenv.insert x (.addOff oIdx m)) (offDem.insert oIdx) hcl fun v hvOk => ?_
                    obtain ⟨v1, hv1, rfl⟩ := factOfArg_ok hf h1
                    obtain ⟨v2, hv2, ho2⟩ := factOfArg_ok hf h2
                    simp only [evalRhs, evalArgs, hv1, hv2] at hvOk
                    cases v2 with
                    | lit l =>
                      cases l with
                      | str _ => simp [primResult, natArgs, arrResult] at hvOk
                      | nat p =>
                        rw [evalPrim_natAdd_ok] at hvOk; cases hvOk
                        exact hf.insert_ok x _ (.addOff oIdx m) ⟨p, ho2, by rw [Nat.add_comm]⟩
                    | ctor _ _ | erased => simp [primResult, natArgs, arrResult] at hvOk
                  | addOff _ _ | ltBound _ | arrWith _ | arrLen _ | boolTrue =>
                    exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
                | ofParam oIdx =>
                  cases fa2 with
                  | litNat n =>
                    refine hMapEmit (fenv.insert x (.addOff oIdx n)) (offDem.insert oIdx) hcl fun v hvOk => ?_
                    obtain ⟨v1, hv1, ho1⟩ := factOfArg_ok hf h1
                    obtain ⟨v2, hv2, rfl⟩ := factOfArg_ok hf h2
                    simp only [evalRhs, evalArgs, hv1, hv2] at hvOk
                    cases v1 with
                    | lit l =>
                      cases l with
                      | str _ => simp [primResult, natArgs, arrResult] at hvOk
                      | nat p =>
                        rw [evalPrim_natAdd_ok] at hvOk; cases hvOk
                        exact hf.insert_ok x _ (.addOff oIdx n) ⟨p, ho1, rfl⟩
                    | ctor _ _ | erased => simp [primResult, natArgs, arrResult] at hvOk
                  | ofParam _ | addOff _ _ | ltBound _ | arrWith _ | arrLen _ | boolTrue =>
                    exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
                | addOff _ _ | ltBound _ | arrWith _ | arrLen _ | boolTrue =>
                  exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
          | cons _ _ => exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
        | nil => exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
      | nil => exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
    | word w wop =>
      dsimp only at hcl
      split at hcl
      · next hcond =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨⟨rfl, rfl⟩, _⟩ := hcond
        refine hMapEmit (fenv.insert x (.ltBound 256)) offDem hcl fun v hvOk => ?_
        simp only [evalRhs] at hvOk
        cases heva : evalArgs ρ₁ as with
        | none => simp [heva] at hvOk
        | some vs =>
          rw [heva] at hvOk
          exact hf.insert_ok x v (.ltBound 256) (evalPrim_u8ToNat_bound P vs hvOk)
      · exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)
    | _ => exact hMapEmit (fenv.erase x) offDem hcl (fun v _ => hf.erase_ok x v)

/-! ## Fast-path single-iteration equivalence (`eval_specStep_fast`) -/

private theorem eval_specStep_fast {P : Program} {f nParams iIdx iter : Nat} {kT kF : Key.CtorKey}
    (hb : BoolKeysOk P kT kF) {guards : List ArrGuard} {initVals : List Val} :
    ∀ {fuel : Nat} {c : Code} {vmap : Src.NatMap Arg} {fenv : Src.NatMap Fact}
      {jEnv : List SpecJ} {seen : Nat} {offDem : Src.NatSet} {nextV : Nat}
      {acc binds : List (Var × Rhs)} {nextArgs : List Arg} {seenOut nextVOut : Nat}
      {ρ₁ ρ₂_start ρ₂ : Env} {J₁ : List JEntry} (kS kTgt : Nat) (tail : Code),
      specStep f nParams iIdx iter kT guards fuel c vmap fenv jEnv seen offDem nextV acc =
        some (binds, nextArgs, seenOut, nextVOut) →
      VMapOk vmap nextV ρ₁ ρ₂ →
      FEnvOk P guards initVals guards.length fenv ρ₁ →
      Forall2 (SpecJRel P guards initVals guards.length nextV ρ₂) J₁ jEnv →
      AccOk P ρ₂_start ρ₂ acc →
      (∀ ρ₂_end nextVals,
        evalArgs ρ₂_end nextArgs = some nextVals →
        varBoundArgs nextArgs ≤ nextVOut →
        nextVals.length = nParams →
        nextVals[iIdx]? = some (.lit (.nat (iter + 1))) →
        (∀ i < guards.length, ∀ g, guards[i]? = some g →
          ∃ c xs, c.key = .arr ∧ nextVals[guardArrIdx g]? = some (.ctor c xs) ∧ GuardBound g initVals xs.length) →
        (∀ i < guards.length, ∀ a o B, guards[i]? = some (.offBound a o B) → nextVals[o]? = initVals[o]?) →
        EnvAgreeBelow nextV ρ₂ ρ₂_end →
        evalCall P kS f nextVals = eval P kTgt ρ₂_end [] tail) →
      eval P kS ρ₁ J₁ c = eval P kTgt ρ₂_start [] (wrapBinds binds tail)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp [specStep] at h
  | fuel + 1, c, vmap, fenv, jEnv, seen, offDem, nextV, acc, binds, nextArgs, seenOut, nextVOut,
      ρ₁, ρ₂_start, ρ₂, J₁, kS, kTgt, tail, h, hv, hf, hJ, hAcc, hCont => by
    unfold specStep at h
    cases c with
    | ret _ | trap => simp at h
    | tcall g as =>
      dsimp only at h
      cases haI : as[iIdx]? with
      | none => simp [haI] at h
      | some aI =>
        simp only [haI] at h
        split at h
        · next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨⟨⟨rfl, hlen⟩, hIdxFact⟩, hChk⟩ := hcond
          cases hsub : substArgs? vmap as with
          | none => simp [hsub] at h
          | some as' =>
            simp only [hsub, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            obtain ⟨hb', vs, hvs1, hvs2⟩ := substArgs?_ok hv hsub
            have hLenVs : vs.length = nParams := by rw [← hlen]; exact Fir.evalArgs_length ρ₁ hvs1
            have hIdxVal : vs[iIdx]? = some (.lit (.nat (iter + 1))) := by
              obtain ⟨vI, hvI, rfl⟩ := factOfArg_ok hf hIdxFact
              have hEvGet : ∀ (l : List Arg) (ws : List Val) (idx : Nat),
                  evalArgs ρ₁ l = some ws → l[idx]? = some aI → ws[idx]? = some (.lit (.nat (iter + 1))) := by
                intro l; induction l with
                | nil => intro _ _ _ h1; simp at h1
                | cons b bs ih =>
                  intro ws idx hev hget
                  simp only [evalArgs] at hev
                  cases hb1 : b.eval ρ₁ with
                  | none => simp [hb1] at hev
                  | some w =>
                    cases hbs1 : evalArgs ρ₁ bs with
                    | none => simp [hb1, hbs1] at hev
                    | some ws' =>
                      simp only [hb1, hbs1, Option.some.injEq] at hev; subst hev
                      cases idx with
                      | zero =>
                        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
                        rw [hb1] at hvI; cases hvI; rfl
                      | succ j => exact ih ws' j hbs1 hget
              exact hEvGet as vs iIdx hvs1 haI
            have hNextG := checkNextGuards_spec hf hvs1 (Nat.le_refl _) hChk
            rw [eval, hvs1, hAcc kTgt tail]
            exact hCont ρ₂ vs hvs2 hb' hLenVs hIdxVal (fun i hi g hg => (hNextG i hi g hg).1)
              (fun i hi a o B hg => (hNextG i hi _ hg).2 a o B rfl) (EnvAgreeBelow.refl _ _)
        · cases h
    | jp j ps rec b k =>
      dsimp only at h
      cases rec with
      | true => simp at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [eval]
        exact eval_specStep_fast hb kS kTgt tail h hv hf
          (.cons ⟨rfl, rfl, rfl, rfl, rfl, hv, hf⟩ hJ) hAcc hCont
    | jmp j as =>
      dsimp only at h
      have hlu := lookupSpecJ_rel j hJ
      cases hl2 : lookupSpecJ j jEnv with
      | none => simp [hl2] at h
      | some p2 =>
        obtain ⟨e₂, restJ⟩ := p2; simp only [hl2] at h; rw [hl2] at hlu
        cases hl1 : lookupJ j J₁ with
        | none => rw [hl1] at hlu; exact False.elim hlu
        | some p1 =>
          obtain ⟨e₁, r₁⟩ := p1; rw [hl1] at hlu
          obtain ⟨⟨_, hch, hrec, hps, hbody, hvE, hfE⟩, hrJ⟩ := hlu
          split at h
          · cases h
          · next hlenNe =>
            have hlen : as.length = e₂.params.length := by
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlenNe; exact hlenNe
            cases hsub : substArgs? vmap as with
            | none => simp [hsub] at h
            | some as' =>
              simp only [hsub] at h
              obtain ⟨hb', vs, hvs1, hvs2⟩ := substArgs?_ok hv hsub
              have hLenVs : vs.length = e₁.params.length := by
                rw [hps, ← hlen]; exact Fir.evalArgs_length ρ₁ hvs1
              have hBnd := bindSpecParams_ok hlen hvs1 hvs2 hb' hf hvE hfE
              rw [eval, hl1, hvs1]
              simp only [hLenVs, ↓reduceIte, hch, Bool.false_eq_true, JEntry.after, hrec, hps, hbody]
              exact eval_specStep_fast hb kS kTgt tail h hBnd.1 hBnd.2 hrJ hAcc hCont
    | case s alts d =>
      dsimp only at h
      split at h
      · next hsTrue =>
        simp only [beq_iff_eq] at hsTrue
        cases hfa : findAlt kT alts d with
        | none => simp [hfa] at h
        | some bT =>
          simp only [hfa] at h
          obtain ⟨vs, hvs, hbv⟩ := hf s .boolTrue hsTrue
          simp only [FactOk] at hbv
          rw [boolVal_true_of hb, Option.some.injEq] at hbv; subst hbv
          rw [eval, hvs]
          simp only [Val.asCtor, hb.hCiTKey]
          rw [eval_findAlt hfa]
          exact eval_specStep_fast hb kS kTgt tail h hv hf hJ hAcc hCont
      · cases h
    | bind x r k =>
      dsimp only at h
      split at h
      · cases h
      · cases hcl : classifyBind iter guards vmap fenv seen offDem x r with
        | none => simp [hcl] at h
        | some res =>
          simp only [hcl] at h
          have hclOk := classifyBind_fast_sound hb hcl hv hf
          cases res with
          | skip vm' fm' s' =>
            obtain ⟨hnc, v, hev, hv', hf'⟩ := hclOk
            rw [eval_bind_nonCall hnc, hev]
            exact eval_specStep_fast hb kS kTgt tail h hv' hf' hJ hAcc hCont
          | emit r' fm' od' =>
            obtain ⟨hnc, hnc', heqR, hOk⟩ := hclOk
            rw [eval_bind_nonCall hnc]
            cases hev : evalRhs P ρ₁ r with
            | ok v =>
              obtain ⟨hv', hf'⟩ := hOk v hev
              have hAgStep : EnvAgreeBelow nextV ρ₂ (ρ₂.insert nextV v) :=
                (EnvAgreeBelow.refl nextV ρ₂).insert_above (Nat.le_refl _) v
              have hJ' := SpecJRel.mono_env hJ (Nat.le_succ _) hAgStep
              have hAcc' := hAcc.snoc (nextV := nextV) hnc' (heqR.trans hev)
              exact eval_specStep_fast hb kS kTgt tail h hv' hf' hJ' hAcc'
                fun ρ₂_end nextVals h1 h2 h3 h4 h5 h6 hAg =>
                  hCont ρ₂_end nextVals h1 h2 h3 h4 h5 h6 (hAgStep.trans (hAg.mono (Nat.le_succ _)))
            | timeout =>
              obtain ⟨suf, rfl, _⟩ := specStep_acc_prefix h
              exact (eval_wrapBinds_err hAcc hnc' (heqR.trans hev) (by simp) kTgt suf tail).symm
            | resource e =>
              obtain ⟨suf, rfl, _⟩ := specStep_acc_prefix h
              exact (eval_wrapBinds_err hAcc hnc' (heqR.trans hev) (by simp) kTgt suf tail).symm
            | trap =>
              obtain ⟨suf, rfl, _⟩ := specStep_acc_prefix h
              exact (eval_wrapBinds_err hAcc hnc' (heqR.trans hev) (by simp) kTgt suf tail).symm
            | stuck =>
              obtain ⟨suf, rfl, _⟩ := specStep_acc_prefix h
              exact (eval_wrapBinds_err hAcc hnc' (heqR.trans hev) (by simp) kTgt suf tail).symm

/-! ## Guard-`.stuck` equivalence on iteration 0 (`eval_specStep_stuck`) -/

private def OffDemOk (offDem : Src.NatSet) (initVals : List Val) : Prop :=
  ∀ oIdx, offDem.contains oIdx = true → ∃ n, initVals[oIdx]? = some (.lit (.nat n))

private def GuardStuckAt (g : ArrGuard) (initVals : List Val) : Prop :=
  (∃ v, initVals[guardArrIdx g]? = some v ∧ ∀ c xs, c.key = .arr → v ≠ .ctor c xs) ∨
  (∃ a o B v, g = .offBound a o B ∧ initVals[o]? = some v ∧ ∀ n, v ≠ .lit (.nat n))

private theorem rhsSafe_ok_or_stuck {P : Program} {guards : List ArrGuard} {initVals : List Val}
    {m seen : Nat} {fenv : Src.NatMap Fact} {ρ₁ : Env} {r : Rhs}
    (hsm : seen ≤ m)
    (hf : FEnvOk P guards initVals m fenv ρ₁)
    (hsafe : rhsSafeBeforeGuard guards fenv seen r = true) :
    (∀ f as, r ≠ .call f as) ∧ ((∃ v, evalRhs P ρ₁ r = .ok v) ∨ evalRhs P ρ₁ r = .stuck) := by
  cases r with
  | call _ _ => simp [rhsSafeBeforeGuard] at hsafe
  | arg a =>
    refine ⟨fun _ _ h => (by cases h), ?_⟩
    cases ha : a.eval ρ₁ with
    | none => right; simp [evalRhs, ha, Result.ofOption]
    | some v => left; exact ⟨v, by simp [evalRhs, ha, Result.ofOption]⟩
  | ctor ci as =>
    refine ⟨fun _ _ h => (by cases h), ?_⟩
    simp only [evalRhs]
    cases evalArgs ρ₁ as with
    | none => right; rfl
    | some vs => by_cases hlen : vs.length = ci.arity <;> simp [hlen]
  | proj y ck i =>
    refine ⟨fun _ _ h => (by cases h), ?_⟩
    simp only [evalRhs]
    cases ρ₁.get? y with
    | none => right; rfl
    | some v =>
      dsimp only
      cases v.asCtor P.known with
      | none => right; rfl
      | some p =>
        dsimp only
        by_cases hc : p.1 = ck
        · simp only [hc, ↓reduceIte]
          cases p.2[i]? with
          | none => right; rfl
          | some fv => left; exact ⟨fv, rfl⟩
        · right; simp [hc]
  | prim op as =>
    refine ⟨fun _ _ h => (by cases h), ?_⟩
    cases op with
    | arr aop =>
      cases aop with
      | size =>
        simp only [evalRhs]
        cases evalArgs ρ₁ as with
        | none => right; rfl
        | some vs =>
          dsimp only
          rw [primResult_arr]
          cases vs with
          | cons v rest =>
            cases rest with
            | nil =>
              cases v with
              | ctor c xs =>
                by_cases hck : c.key = .arr
                · left; exact ⟨.lit (.nat xs.length), by simp [Src.ArrOp.eval, modelOf, Val.asArr, hck]⟩
                · right; simp [Src.ArrOp.eval, modelOf, Val.asArr, hck]
              | lit _ | erased => right; simp [Src.ArrOp.eval, modelOf, Val.asArr]
            | cons _ _ => right; simp [Src.ArrOp.eval]
          | nil => right; simp [Src.ArrOp.eval]
      | get =>
        cases as with
        | cons aArr rest1 =>
          cases rest1 with
          | cons aIdx rest2 =>
            cases rest2 with
            | nil =>
              simp only [rhsSafeBeforeGuard] at hsafe
              cases hfa : factOfArg fenv aArr with
              | none => simp [hfa] at hsafe
              | some fa =>
                cases fa with
                | arrWith gIdx =>
                  simp only [hfa, Bool.and_eq_true, decide_eq_true_eq] at hsafe
                  obtain ⟨va, hva, g, hg, hlt, _⟩ := factOfArg_ok hf hfa
                  obtain ⟨c, xs, hck, rfl, hgb⟩ := hlt (Nat.lt_of_lt_of_le hsafe.1 hsm)
                  cases hfi : factOfArg fenv aIdx with
                  | none => simp [hfi, idxLtGuard] at hsafe
                  | some fi =>
                    rw [hfi] at hsafe
                    obtain ⟨vi, hvi, hoki⟩ := factOfArg_ok hf hfi
                    obtain ⟨n, rfl, hltN⟩ := idxLtGuard_spec hg hgb hoki hsafe.2
                    left; simp only [evalRhs, evalArgs, hva, hvi]
                    exact evalPrim_arrGet_ok P c xs n hck hltN
                | litNat _ | addOff _ _ | ltBound _ | arrLen _ | boolTrue | ofParam _ =>
                  simp [hfa] at hsafe
            | cons _ _ => simp [rhsSafeBeforeGuard] at hsafe
          | nil => simp [rhsSafeBeforeGuard] at hsafe
        | nil => simp [rhsSafeBeforeGuard] at hsafe
      | empty | set | push | pop | replicate | append | extract | copySlice | ofList | toList | toLimbs | ofLimbs =>
        simp [rhsSafeBeforeGuard] at hsafe
    | natAdd | natSub | natMul | natDiv | natMod | natPow | natGcd | natBeq | natBle | natBlt
    | natLand | natLor | natXor | natShl | natShr | natPred | word _ _ =>
      simp only [evalRhs]
      cases evalArgs ρ₁ as with
      | none => right; rfl
      | some vs => dsimp only; exact evalPrim_nonArr_ok_or_stuck P rfl vs

private theorem eval_specStep_stuck {P : Program} {f nParams iIdx : Nat} {kT kF : Key.CtorKey}
    (hb : BoolKeysOk P kT kF) {guards : List ArrGuard} {initVals : List Val}
    {m : Nat} {gm : ArrGuard} (hmLt : m < guards.length) (hgm : guards[m]? = some gm)
    (hStuck : GuardStuckAt gm initVals) :
    ∀ {fuel : Nat} {c : Code} {vmap : Src.NatMap Arg} {fenv : Src.NatMap Fact}
      {jEnv : List SpecJ} {seen : Nat} {offDem : Src.NatSet} {nextV : Nat}
      {acc binds : List (Var × Rhs)} {nextArgs : List Arg} {seenOut nextVOut : Nat}
      {ρ₁ : Env} {J₁ : List JEntry} (kS : Nat),
      specStep f nParams iIdx 0 kT guards fuel c vmap fenv jEnv seen offDem nextV acc =
        some (binds, nextArgs, seenOut, nextVOut) →
      seenOut = guards.length →
      seen ≤ m →
      OffDemOk offDem initVals →
      FEnvOk P guards initVals m fenv ρ₁ →
      Forall2 (fun e₁ e₂ => e₁.id = e₂.id ∧ e₁.charged = false ∧ e₁.isRec = false ∧
        e₁.params = e₂.params ∧ e₁.body = e₂.body ∧ FEnvOk P guards initVals m e₂.fenv e₁.env) J₁ jEnv →
      eval P kS ρ₁ J₁ c = .stuck
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp [specStep] at h
  | fuel + 1, c, vmap, fenv, jEnv, seen, offDem, nextV, acc, binds, nextArgs, seenOut, nextVOut,
      ρ₁, J₁, kS, h, hOut, hsm, hOff, hf, hJ => by
    unfold specStep at h
    cases c with
    | ret _ | trap => simp at h
    | tcall g as =>
      dsimp only at h
      cases hai : as[iIdx]? with
      | none => simp [hai] at h
      | some aI =>
        simp only [hai] at h
        split at h
        · cases hsub : substArgs? vmap as with
          | none => simp [hsub] at h
          | some as' =>
            simp only [hsub, Option.some.injEq, Prod.mk.injEq] at h
            have hse := h.2.2.1; omega
        · cases h
    | jp j ps rec b k =>
      dsimp only at h
      cases rec with
      | true => simp at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [eval]
        exact eval_specStep_stuck hb hmLt hgm hStuck kS h hOut hsm hOff hf
          (.cons ⟨rfl, rfl, rfl, rfl, rfl, hf⟩ hJ)
    | jmp j as =>
      dsimp only at h
      have hlu : ∀ {J₁ J₂},
          Forall2 (fun e₁ e₂ => e₁.id = e₂.id ∧ e₁.charged = false ∧ e₁.isRec = false ∧
            e₁.params = e₂.params ∧ e₁.body = e₂.body ∧ FEnvOk P guards initVals m e₂.fenv e₁.env) J₁ J₂ →
          match lookupJ j J₁, lookupSpecJ j J₂ with
          | none, none => True
          | some (e₁, r₁), some (e₂, r₂) =>
            (e₁.id = e₂.id ∧ e₁.charged = false ∧ e₁.isRec = false ∧
              e₁.params = e₂.params ∧ e₁.body = e₂.body ∧ FEnvOk P guards initVals m e₂.fenv e₁.env) ∧
            Forall2 (fun e₁ e₂ => e₁.id = e₂.id ∧ e₁.charged = false ∧ e₁.isRec = false ∧
              e₁.params = e₂.params ∧ e₁.body = e₂.body ∧ FEnvOk P guards initVals m e₂.fenv e₁.env) r₁ r₂
          | _, _ => False := by
        intro J₁' J₂' hF; induction hF with
        | nil => trivial
        | cons he hr ih =>
          rename_i e₁' e₂' r₁' r₂'
          simp only [lookupJ, lookupSpecJ, he.1]
          by_cases hEq : e₂'.id = j
          · subst hEq; simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨he, hr⟩
          · have hbEq : (e₂'.id == j) = false := beq_eq_false_iff_ne.mpr hEq
            simp only [hEq, hbEq, Bool.false_eq_true, ↓reduceIte]; exact ih
      have hluJ := hlu hJ
      cases hl2 : lookupSpecJ j jEnv with
      | none => simp [hl2] at h
      | some p2 =>
        obtain ⟨e₂, restJ⟩ := p2; simp only [hl2] at h; rw [hl2] at hluJ
        cases hl1 : lookupJ j J₁ with
        | none => rw [hl1] at hluJ; exact False.elim hluJ
        | some p1 =>
          obtain ⟨e₁, r₁⟩ := p1; rw [hl1] at hluJ
          obtain ⟨⟨_, hch, hrec, hps, hbody, hfE⟩, hrJ⟩ := hluJ
          split at h
          · cases h
          · next hlenNe =>
            have hlen : as.length = e₂.params.length := by
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlenNe; exact hlenNe
            cases hsub : substArgs? vmap as with
            | none => simp [hsub] at h
            | some as' =>
              simp only [hsub] at h
              rw [eval, hl1]
              cases hvs1 : evalArgs ρ₁ as with
              | none => rfl
              | some vs =>
                have hLenVs : vs.length = e₁.params.length := by
                  rw [hps, ← hlen]; exact Fir.evalArgs_length ρ₁ hvs1
                simp only [hLenVs, ↓reduceIte, hch, Bool.false_eq_true, JEntry.after, hrec, hps, hbody]
                -- Bind facts for `bindSpecParams`
                have hfBind : ∀ {ps : List Var} {bs bs' : List Arg} {ws : List Val}
                    {vm0 : Src.NatMap Arg} {fm0 : Src.NatMap Fact} {ρe : Env},
                    bs.length = ps.length → bs'.length = bs.length →
                    evalArgs ρ₁ bs = some ws →
                    FEnvOk P guards initVals m fm0 ρe →
                    FEnvOk P guards initVals m
                      (bindSpecParams ps bs' (bs.map (factOfArg fenv)) vm0 fm0).2 (bindAll ρe ps ws) := by
                  intro ps; induction ps with
                  | nil =>
                    intro bs bs' ws vm0 fm0 ρe hl1' hl2' hev hf0
                    cases bs with
                    | nil =>
                      cases bs' with
                      | nil =>
                        simp only [evalArgs, Option.some.injEq] at hev; subst hev; exact hf0
                      | cons _ _ => simp at hl2'
                    | cons _ _ => simp at hl1'
                  | cons p ps' ih =>
                    intro bs bs' ws vm0 fm0 ρe hl1' hl2' hev hf0
                    cases bs with
                    | nil => simp at hl1'
                    | cons b bs1 =>
                      cases bs' with
                      | nil => simp at hl2'
                      | cons b' bs1' =>
                        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl1' hl2'
                        simp only [evalArgs] at hev
                        cases hb1 : b.eval ρ₁ with
                        | none => simp [hb1] at hev
                        | some w =>
                          cases hbs1 : evalArgs ρ₁ bs1 with
                          | none => simp [hb1, hbs1] at hev
                          | some ws1 =>
                            simp only [hb1, hbs1, Option.some.injEq] at hev; subst hev
                            simp only [List.map_cons, bindSpecParams, bindAll]
                            have hfNext : FEnvOk P guards initVals m
                                (match factOfArg fenv b with | some fa => fm0.insert p fa | none => fm0.erase p)
                                (ρe.insert p w) := by
                              cases hfa : factOfArg fenv b with
                              | none => exact hf0.erase_ok p w
                              | some fa =>
                                obtain ⟨v', hv', hok⟩ := factOfArg_ok hf hfa
                                rw [hb1] at hv'; cases hv'
                                exact hf0.insert_ok p w fa hok
                            exact ih hl1' hl2' hbs1 hfNext
                have hLenSub : as'.length = as.length := by
                  clear h hOff hf hJ hlu hlenNe hlen hvs1 hLenVs hfBind hrJ hfE
                  induction as generalizing as' with
                  | nil => simp only [substArgs?, Option.some.injEq] at hsub; subst hsub; rfl
                  | cons b bs ih =>
                    simp only [substArgs?] at hsub
                    cases hb1 : substArg? vmap b with
                    | none => simp [hb1] at hsub
                    | some b' =>
                      cases hbs1 : substArgs? vmap bs with
                      | none => simp [hb1, hbs1] at hsub
                      | some bs' =>
                        simp only [hb1, hbs1, Option.some.injEq] at hsub; subst hsub
                        simp [ih bs' hbs1]
                exact eval_specStep_stuck hb hmLt hgm hStuck kS h hOut hsm hOff
                  (hfBind hlen hLenSub hvs1 hfE) hrJ
    | case s alts d =>
      dsimp only at h
      split at h
      · next hsTrue =>
        simp only [beq_iff_eq] at hsTrue
        cases hfa : findAlt kT alts d with
        | none => simp [hfa] at h
        | some bT =>
          simp only [hfa] at h
          obtain ⟨vs, hvs, hbv⟩ := hf s .boolTrue hsTrue
          simp only [FactOk] at hbv
          rw [boolVal_true_of hb, Option.some.injEq] at hbv; subst hbv
          rw [eval, hvs]
          simp only [Val.asCtor, hb.hCiTKey]
          rw [eval_findAlt hfa]
          exact eval_specStep_stuck hb hmLt hgm hStuck kS h hOut hsm hOff hf hJ
      · cases h
    | bind x r k =>
      dsimp only at h
      have hneLen : (seen == guards.length) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [bne_self_eq_false, hneLen, Bool.false_or] at h
      split at h
      · cases h
      · next hsafe =>
        have hsafeT : rhsSafeBeforeGuard guards fenv seen r = true := by
          cases hsr : rhsSafeBeforeGuard guards fenv seen r <;> simp [hsr] at hsafe ⊢
        obtain ⟨hnc, hOkOrStuck⟩ := rhsSafe_ok_or_stuck hsm hf hsafeT
        rw [eval_bind_nonCall hnc]
        rcases hOkOrStuck with ⟨v, hev⟩ | hst
        · rw [hev]
          cases hcl : classifyBind 0 guards vmap fenv seen offDem x r with
          | none => simp [hcl] at h
          | some res =>
            simp only [hcl] at h
            -- Prove that `(fenv', seen', offDem')` preserves `seen' ≤ m`, `OffDemOk`, `FEnvOk`
            -- (or directly contradicts `hev`!).
            unfold classifyBind at hcl; dsimp only at hcl
            cases r with
            | call _ _ => exact absurd rfl (hnc _ _)
            | arg a =>
              cases ha : substArg? vmap a with
              | none => simp [ha] at hcl
              | some a' =>
                simp only [ha, Option.some.injEq] at hcl; subst hcl
                have hf' : FEnvOk P guards initVals m
                    (match factOfArg fenv a with | some fa => fenv.insert x fa | none => fenv.erase x)
                    (ρ₁.insert x v) := by
                  cases hfa : factOfArg fenv a with
                  | none => exact hf.erase_ok x v
                  | some fa =>
                    obtain ⟨v', hv', hok⟩ := factOfArg_ok hf hfa
                    simp only [evalRhs, hv', Result.ofOption, Result.ok.injEq] at hev; subst hev
                    exact hf.insert_ok x v' fa hok
                exact eval_specStep_stuck hb hmLt hgm hStuck kS h hOut hsm hOff hf' hJ
            | ctor ci as =>
              cases hsub : substRhs? vmap (.ctor ci as) with
              | none => simp [hsub] at hcl
              | some r' =>
                simp only [hsub, Option.map_some, Option.some.injEq] at hcl; subst hcl
                exact eval_specStep_stuck hb hmLt hgm hStuck kS h hOut hsm hOff (hf.erase_ok x v) hJ
            | proj y ck i =>
              cases hsub : substRhs? vmap (.proj y ck i) with
              | none => simp [hsub] at hcl
              | some r' =>
                simp only [hsub, Option.map_some, Option.some.injEq] at hcl; subst hcl
                exact eval_specStep_stuck hb hmLt hgm hStuck kS h hOut hsm hOff (hf.erase_ok x v) hJ
            | prim op as =>
              have hEmitStep : ∀ {r' : Rhs} {fenv' : Src.NatMap Fact} {od' : Src.NatSet},
                  res = .emit r' fenv' od' → OffDemOk od' initVals →
                  FEnvOk P guards initVals m fenv' (ρ₁.insert x v) →
                  eval P kS (ρ₁.insert x v) J₁ k = .stuck := by
                intro r' fenv' od' hres hOd' hF'
                subst hres
                exact eval_specStep_stuck hb hmLt hgm hStuck kS h hOut hsm hOd' hF' hJ
              have hPlain : (substRhs? vmap (.prim op as)).map (fun r' => StepBindRes.emit r' (fenv.erase x) offDem) = some res →
                  eval P kS (ρ₁.insert x v) J₁ k = .stuck := by
                intro hmap
                cases hsub : substRhs? vmap (.prim op as) with
                | none => simp [hsub] at hmap
                | some r' =>
                  simp only [hsub, Option.map_some, Option.some.injEq] at hmap
                  exact hEmitStep hmap.symm hOff (hf.erase_ok x v)
              cases op with
              | arr aop =>
                cases aop with
                | size =>
                  cases as with
                  | cons a rest =>
                    cases rest with
                    | nil =>
                      cases hfa : factOfArg fenv a with
                      | none => simp only [hfa] at hcl; exact hPlain hcl
                      | some fa =>
                        cases fa with
                        | arrWith gIdx =>
                          simp only [hfa] at hcl
                          split at hcl
                          · cases hcl
                          · next hleSeen =>
                            simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq, Nat.not_lt] at hleSeen
                            simp only [Option.some.injEq] at hcl; subst hcl
                            obtain ⟨va, hva, g, hg, hltM, hgeM⟩ := factOfArg_ok hf hfa
                            by_cases hgmEq : gIdx = m
                            · subst hgmEq
                              have hsmEq : seen = gIdx := by omega
                              rw [hgm] at hg; cases hg
                              have hInitA := hgeM (Nat.le_refl _)
                              rcases hStuck with ⟨v0, hv0, hNonArr⟩ | ⟨a0, o0, B0, v0, hgm0, hv0, hNonNat⟩
                              · rw [hv0] at hInitA; cases hInitA
                                simp only [evalRhs, evalArgs, hva] at hev
                                rw [evalPrim_arrSize_nonArr P va hNonArr] at hev; cases hev
                              · subst hgm0
                                have hOffFalse : offDem.contains o0 = false := by
                                  cases hc : offDem.contains o0 with
                                  | false => rfl
                                  | true =>
                                    obtain ⟨n, hn⟩ := hOff o0 hc
                                    rw [hv0] at hn; cases hn; exact absurd rfl (hNonNat n)
                                simp only [hsmEq, beq_self_eq_true, ↓reduceIte, hgm, hOffFalse, Bool.false_eq_true] at h
                                exact eval_specStep_stuck hb hmLt hgm (Or.inr ⟨a0, o0, B0, v0, rfl, hv0, hNonNat⟩) kS h hOut (Nat.le_refl _) hOff
                                  (hf.insert_ok x v (.arrLen gIdx) ⟨.offBound a0 o0 B0, hgm, fun hlt => absurd hlt (Nat.lt_irrefl _)⟩) hJ
                            · have hgLtM : gIdx < m := by omega
                              obtain ⟨c, xs, hck, rfl, hgb⟩ := hltM hgLtM
                              simp only [evalRhs, evalArgs, hva] at hev
                              rw [evalPrim_arrSize_arr P c xs hck, Result.ok.injEq] at hev; subst hev
                              have hSeen' : (if seen == gIdx then
                                  match guards[gIdx]? with
                                  | some (.constBound _ _) => seen + 1
                                  | some (.offBound _ oIdx _) => if offDem.contains oIdx then seen + 1 else seen
                                  | none => seen
                                else seen) ≤ m := by
                                split
                                · next hEq =>
                                  simp only [beq_iff_eq] at hEq; subst hEq
                                  cases hgg : guards[seen]? with
                                  | none => dsimp only; exact hsm
                                  | some g1 =>
                                    cases g1 with
                                    | constBound _ _ => exact Nat.succ_le_of_lt hgLtM
                                    | offBound _ oIdx _ =>
                                      dsimp only; split
                                      · exact Nat.succ_le_of_lt hgLtM
                                      · exact hsm
                                · exact hsm
                              exact eval_specStep_stuck hb hmLt hgm hStuck kS h hOut hSeen' hOff
                                (hf.insert_ok x _ (.arrLen gIdx) ⟨g, hg, fun _ => ⟨xs.length, rfl, hgb⟩⟩) hJ
                        | litNat _ | addOff _ _ | ltBound _ | arrLen _ | boolTrue | ofParam _ =>
                          simp only [hfa] at hcl; exact hPlain hcl
                    | cons _ _ => exact hPlain hcl
                  | nil => exact hPlain hcl
                | get => exact hPlain hcl
                | set | push | empty | pop | replicate | append | extract | copySlice | ofList | toList | toLimbs | ofLimbs =>
                  simp [rhsSafeBeforeGuard] at hsafe
              | natBlt =>
                cases as with
                | cons a1 r1 =>
                  cases r1 with
                  | cons a2 r2 =>
                    cases r2 with
                    | nil =>
                      cases hfa2 : factOfArg fenv a2 with
                      | none => simp only [hfa2] at hcl; exact hPlain hcl
                      | some fa2 =>
                        cases fa2 with
                        | arrLen gIdx =>
                          simp only [hfa2] at hcl
                          split at hcl
                          · next hcond =>
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                            simp only [Option.some.injEq] at hcl; subst hcl
                            obtain ⟨v2, hv2, g, hg, hlen2⟩ := factOfArg_ok hf hfa2
                            obtain ⟨len, rfl, hgb⟩ := hlen2 (Nat.lt_of_lt_of_le hcond.1 hsm)
                            cases hfa1 : factOfArg fenv a1 with
                            | none => simp [hfa1, idxLtGuard] at hcond
                            | some fa1 =>
                              rw [hfa1] at hcond
                              obtain ⟨v1, hv1, hok1⟩ := factOfArg_ok hf hfa1
                              obtain ⟨n, rfl, hlt⟩ := idxLtGuard_spec hg hgb hok1 hcond.2
                              simp only [evalRhs, evalArgs, hv1, hv2] at hev
                              rw [evalPrim_natBlt_ok hb n len] at hev
                              simp only [hlt, ↓reduceIte, Result.ok.injEq] at hev; subst hev
                              exact eval_specStep_stuck hb hmLt hgm hStuck kS h hOut hsm hOff
                                (hf.insert_ok x _ .boolTrue (boolVal_true_of hb)) hJ
                          · exact hPlain hcl
                        | litNat _ | addOff _ _ | ltBound _ | arrWith _ | boolTrue | ofParam _ =>
                          simp only [hfa2] at hcl; exact hPlain hcl
                    | cons _ _ => exact hPlain hcl
                  | nil => exact hPlain hcl
                | nil => exact hPlain hcl
              | natAdd =>
                cases as with
                | cons a1 r1 =>
                  cases r1 with
                  | cons a2 r2 =>
                    cases r2 with
                    | nil =>
                      cases h1 : factOfArg fenv a1 with
                      | none => simp only [h1] at hcl; exact hPlain hcl
                      | some fa1 =>
                        cases h2 : factOfArg fenv a2 with
                        | none => simp only [h1, h2] at hcl; exact hPlain hcl
                        | some fa2 =>
                          simp only [h1, h2] at hcl
                          cases fa1 with
                          | litNat a =>
                            cases fa2 with
                            | litNat b =>
                              simp only [Option.some.injEq] at hcl; subst hcl
                              obtain ⟨v1, hv1, rfl⟩ := factOfArg_ok hf h1
                              obtain ⟨v2, hv2, rfl⟩ := factOfArg_ok hf h2
                              simp only [evalRhs, evalArgs, hv1, hv2] at hev
                              rw [evalPrim_natAdd_ok, Result.ok.injEq] at hev; subst hev
                              exact eval_specStep_stuck hb hmLt hgm hStuck kS h hOut hsm hOff
                                (hf.insert_ok x _ (.litNat (a + b)) rfl) hJ
                            | ofParam oIdx =>
                              cases hsub : substRhs? vmap (.prim .natAdd [a1, a2]) with
                              | none => simp [hsub] at hcl
                              | some r' =>
                                simp only [hsub, Option.map_some, Option.some.injEq] at hcl
                                obtain ⟨v1, hv1, rfl⟩ := factOfArg_ok hf h1
                                obtain ⟨v2, hv2, ho2⟩ := factOfArg_ok hf h2
                                simp only [evalRhs, evalArgs, hv1, hv2] at hev
                                cases v2 with
                                | lit l =>
                                  cases l with
                                  | str _ => simp [primResult, natArgs, arrResult] at hev
                                  | nat p =>
                                    rw [evalPrim_natAdd_ok, Result.ok.injEq] at hev; subst hev
                                    have hOff' : OffDemOk (offDem.insert oIdx) initVals := by
                                      intro o' ho'
                                      by_cases heq : o' = oIdx
                                      · subst heq; exact ⟨p, ho2⟩
                                      · exact hOff o' (by simpa [Src.NatMap.contains, Src.NatSet.insert, nm_get?_insert_ne heq] using ho')
                                    exact hEmitStep hcl.symm hOff'
                                      (hf.insert_ok x _ (.addOff oIdx a) ⟨p, ho2, by rw [Nat.add_comm]⟩)
                                | ctor _ _ | erased => simp [primResult, natArgs, arrResult] at hev
                            | addOff _ _ | ltBound _ | arrWith _ | arrLen _ | boolTrue => exact hPlain hcl
                          | ofParam oIdx =>
                            cases fa2 with
                            | litNat b =>
                              cases hsub : substRhs? vmap (.prim .natAdd [a1, a2]) with
                              | none => simp [hsub] at hcl
                              | some r' =>
                                simp only [hsub, Option.map_some, Option.some.injEq] at hcl
                                obtain ⟨v1, hv1, ho1⟩ := factOfArg_ok hf h1
                                obtain ⟨v2, hv2, rfl⟩ := factOfArg_ok hf h2
                                simp only [evalRhs, evalArgs, hv1, hv2] at hev
                                cases v1 with
                                | lit l =>
                                  cases l with
                                  | str _ => simp [primResult, natArgs, arrResult] at hev
                                  | nat p =>
                                    rw [evalPrim_natAdd_ok, Result.ok.injEq] at hev; subst hev
                                    have hOff' : OffDemOk (offDem.insert oIdx) initVals := by
                                      intro o' ho'
                                      by_cases heq : o' = oIdx
                                      · subst heq; exact ⟨p, ho1⟩
                                      · exact hOff o' (by simpa [Src.NatMap.contains, Src.NatSet.insert, nm_get?_insert_ne heq] using ho')
                                    exact hEmitStep hcl.symm hOff'
                                      (hf.insert_ok x _ (.addOff oIdx b) ⟨p, ho1, rfl⟩)
                                | ctor _ _ | erased => simp [primResult, natArgs, arrResult] at hev
                            | ofParam _ | addOff _ _ | ltBound _ | arrWith _ | arrLen _ | boolTrue => exact hPlain hcl
                          | addOff _ _ | ltBound _ | arrWith _ | arrLen _ | boolTrue => exact hPlain hcl
                    | cons _ _ => exact hPlain hcl
                  | nil => exact hPlain hcl
                | nil => exact hPlain hcl
              | word w wop =>
                dsimp only at hcl
                split at hcl
                · next hcond =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  obtain ⟨⟨rfl, rfl⟩, _⟩ := hcond
                  cases hsub : substRhs? vmap (.prim (.word .w8 .toNat) as) with
                  | none => simp [hsub] at hcl
                  | some r' =>
                    simp only [hsub, Option.map_some, Option.some.injEq] at hcl
                    simp only [evalRhs] at hev
                    cases heva : evalArgs ρ₁ as with
                    | none => simp [heva] at hev
                    | some vs =>
                      rw [heva] at hev
                      exact hEmitStep hcl.symm hOff
                        (hf.insert_ok x v (.ltBound 256) (evalPrim_u8ToNat_bound P vs hev))
                · exact hPlain hcl
              | _ => exact hPlain hcl
        · rw [hst]

/-! ## Initialization, `unrollIters`, and `wrapGuards` -/

private theorem guardsOk_spec {nParams iIdx : Nat} :
    ∀ {guards : List ArrGuard} {seenA : List Nat},
      guardsOkAux nParams iIdx guards seenA = true →
      (∀ (i : Nat) g, guards[i]? = some g →
        guardArrIdx g < nParams ∧ guardArrIdx g ≠ iIdx ∧
        (∀ a o B, g = .offBound a o B → o < nParams ∧ o ≠ iIdx ∧ a ≠ o)) ∧
      (∀ (i j : Nat) gi gj, i < j → guards[i]? = some gi → guards[j]? = some gj → guardArrIdx gi ≠ guardArrIdx gj)
  | [], _, _ => ⟨fun _ _ h => by simp at h, fun _ _ _ _ _ h => by simp at h⟩
  | g :: rest, seenA, hok => by
    simp only [guardsOkAux, Bool.and_eq_true] at hok
    have hrest := guardsOk_spec hok.2
    have hg0 : guardArrIdx g < nParams ∧ guardArrIdx g ≠ iIdx ∧
        (∀ a o B, g = .offBound a o B → o < nParams ∧ o ≠ iIdx ∧ a ≠ o) := by
      cases g with
      | constBound a B =>
        have h1 := hok.1
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h1
        exact ⟨h1.1.1.1, h1.1.1.2, fun _ _ _ heq => by cases heq⟩
      | offBound a o B =>
        have h1 := hok.1
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h1
        exact ⟨h1.1.1.1.1.1.1, h1.1.1.1.1.2, fun a' o' B' heq => by
          cases heq; exact ⟨h1.1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2⟩⟩
    have hNotInRest : ∀ (j : Nat) gj, rest[j]? = some gj → guardArrIdx g ≠ guardArrIdx gj := by
      -- Every element in `rest` was checked against `guardArrIdx g :: seenA`.
      have hGen : ∀ (gs : List ArrGuard) (s : List Nat) (a : Nat),
          guardsOkAux nParams iIdx gs s = true → a ∈ s → ∀ (j : Nat) gj, gs[j]? = some gj → a ≠ guardArrIdx gj := by
        intro gs; induction gs with
        | nil => intro _ _ _ _ _ _ h; simp at h
        | cons g' gs' ih =>
          intro s a haux ha j gj hgj
          simp only [guardsOkAux, Bool.and_eq_true] at haux
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hgj; subst hgj
            intro heq; subst heq
            have hmem : s.contains (guardArrIdx g') = true := List.contains_iff_mem.mpr ha
            cases g' with
            | constBound a' B' => simp [guardArrIdx] at haux; exact haux.1.2 ha
            | offBound a' o' B' => simp [guardArrIdx] at haux; exact haux.1.2 ha
          | succ j' => exact ih (guardArrIdx g' :: s) a haux.2 (List.mem_cons_of_mem _ ha) j' gj hgj
      exact hGen rest (guardArrIdx g :: seenA) (guardArrIdx g) hok.2 (List.mem_cons_self ..)
    refine ⟨fun i gi hgi => ?_, fun i j gi gj hij hgi hgj => ?_⟩
    · cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hgi; subst hgi; exact hg0
      | succ i' => exact hrest.1 i' gi hgi
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hgi; subst hgi
        cases j with
        | zero => omega
        | succ j' => exact hNotInRest j' gj hgj
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' => exact hrest.2 i' j' gi gj (by omega) hgi hgj

private theorem initIterEnv_vmap_ok {pVars : List Var} {curArgs : List Arg} {curVals : List Val}
    {iIdx iter nextV : Nat} {guards : List ArrGuard} {ρ₂ : Env}
    (hdist : allDistinct pVars = true) (hLenA : curArgs.length = pVars.length)
    (hBnd : varBoundArgs curArgs ≤ nextV) (hEval : evalArgs ρ₂ curArgs = some curVals) :
    VMapOk (initIterEnv pVars curArgs iIdx iter guards).1 nextV (bindAll .leaf pVars curVals) ρ₂ := by
  have hLenV : curVals.length = pVars.length := by rw [← hLenA]; exact Fir.evalArgs_length ρ₂ hEval
  unfold initIterEnv; dsimp only
  -- Prove by induction on `(pVars.zip curArgs)` maintaining VMapOk for every inserted pair.
  have hZipMem : ∀ (ps : List Var) (as : List Arg) (vs : List Val) (m : Src.NatMap Arg),
      allDistinct ps = true → as.length = ps.length → evalArgs ρ₂ as = some vs →
      varBoundArgs as ≤ nextV →
      (∀ x a, m.get? x = some a → x ∉ ps →
        varBoundArg a ≤ nextV ∧ ∃ v, (bindAll .leaf pVars curVals).get? x = some v ∧ a.eval ρ₂ = some v) →
      (∀ (i : Nat) p v, ps[i]? = some p → vs[i]? = some v → (bindAll .leaf pVars curVals).get? p = some v) →
      VMapOk ((ps.zip as).foldl (fun vm (p, a) => vm.insert p a) m) nextV (bindAll .leaf pVars curVals) ρ₂ := by
    intro ps; induction ps with
    | nil =>
      intro as vs m _ hlen _ _ hm _
      cases as with
      | nil => exact fun x a hg => hm x a hg (by simp)
      | cons _ _ => simp at hlen
    | cons p ps' ih =>
      intro as vs m hd hlen hev hb hm hget
      cases as with
      | nil => simp at hlen
      | cons a as' =>
        simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hd
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [varBoundArgs, Nat.max_le] at hb
        simp only [evalArgs] at hev
        cases ha : a.eval ρ₂ with
        | none => simp [ha] at hev
        | some v =>
          cases has : evalArgs ρ₂ as' with
          | none => simp [ha, has] at hev
          | some vs' =>
            simp only [ha, has, Option.some.injEq] at hev; subst hev
            simp only [List.zip_cons_cons, List.foldl_cons]
            have hpNotIn : p ∉ ps' := fun h => by
              have h1 := List.contains_iff_mem.mpr h; rw [hd.1] at h1; cases h1
            refine ih as' vs' (m.insert p a) hd.2 hlen has hb.2 (fun x ax hgx hxnot => ?_)
              (fun i q w hq hw => hget (i + 1) q w hq hw)
            by_cases hxp : x = p
            · subst hxp; rw [nm_get?_insert_self] at hgx; cases hgx
              exact ⟨hb.1, v, hget 0 x v (by simp) (by simp), ha⟩
            · rw [nm_get?_insert_ne hxp] at hgx
              exact hm x ax hgx (by simp [hxp, hxnot])
  exact hZipMem pVars curArgs curVals .leaf hdist hLenA hEval hBnd
    (fun _ _ h => by simp [Src.NatMap.get?] at h)
    (fun i p v hp hv => bindAll_get?_of_distinct hdist hLenV hp hv)

private theorem initIterEnv_fenv_ok {P : Program} {pVars : List Var} {curArgs : List Arg}
    {curVals initVals : List Val} {iIdx iter m : Nat} {guards : List ArrGuard}
    (hdist : allDistinct pVars = true) (hLenV : curVals.length = pVars.length)
    (hGok : guardsOk pVars.length iIdx guards = true)
    (hIdxVal : iIdx < pVars.length → curVals[iIdx]? = some (.lit (.nat iter)))
    (hArrOk : ∀ i < m, ∀ g, guards[i]? = some g →
      ∃ c xs, c.key = .arr ∧ curVals[guardArrIdx g]? = some (.ctor c xs) ∧ GuardBound g initVals xs.length)
    (hArrGe : ∀ i g, m ≤ i → guards[i]? = some g → curVals[guardArrIdx g]? = initVals[guardArrIdx g]?)
    (hOffOk : ∀ (i : Nat) a o B, guards[i]? = some (ArrGuard.offBound a o B) → curVals[o]? = initVals[o]?) :
    FEnvOk P guards initVals m (initIterEnv pVars curArgs iIdx iter guards).2 (bindAll .leaf pVars curVals) := by
  unfold initIterEnv; dsimp only
  have hGs := guardsOk_spec hGok
  -- Step 1: `f0` holds `FEnvOk`
  have hf0 : FEnvOk P guards initVals m
      ((pVars.zipIdx).foldl (fun (fm : Src.NatMap Fact) (p, idx) =>
        if idx == iIdx then fm.insert p (.litNat iter)
        else if isOffParam guards idx then fm.insert p (.ofParam idx)
        else fm) .leaf)
      (bindAll .leaf pVars curVals) := by
    have hFold : ∀ (l : List (Var × Nat)) (fm : Src.NatMap Fact),
        FEnvOk P guards initVals m fm (bindAll .leaf pVars curVals) →
        (∀ p idx, (p, idx) ∈ l → pVars[idx]? = some p) →
        FEnvOk P guards initVals m
          (l.foldl (fun (fm : Src.NatMap Fact) (p, idx) =>
            if idx == iIdx then fm.insert p (.litNat iter)
            else if isOffParam guards idx then fm.insert p (.ofParam idx)
            else fm) fm)
          (bindAll .leaf pVars curVals) := by
      intro l; induction l with
      | nil => intro fm hfm _; exact hfm
      | cons pair rest ih =>
        obtain ⟨p, idx⟩ := pair
        intro fm hfm hmem
        simp only [List.foldl_cons]
        have hpIdx : pVars[idx]? = some p := hmem p idx (List.mem_cons_self ..)
        refine ih _ ?_ (fun q j hq => hmem q j (List.mem_cons_of_mem _ hq))
        by_cases hi : idx = iIdx
        · subst hi; simp only [beq_self_eq_true, ↓reduceIte]
          intro x fa hget
          by_cases hxp : x = p
          · subst hxp; rw [nm_get?_insert_self] at hget; cases hget
            exact ⟨.lit (.nat iter), bindAll_get?_of_distinct hdist hLenV hpIdx
              (hIdxVal (List.getElem?_eq_some_iff.mp hpIdx).1), rfl⟩
          · rw [nm_get?_insert_ne hxp] at hget; exact hfm x fa hget
        · have hbi : (idx == iIdx) = false := beq_eq_false_iff_ne.mpr hi
          simp only [hbi, Bool.false_eq_true, ↓reduceIte]
          cases hop : isOffParam guards idx with
          | false => exact hfm
          | true =>
            simp only [↓reduceIte]
            intro x fa hget
            by_cases hxp : x = p
            · subst hxp; rw [nm_get?_insert_self] at hget; cases hget
              unfold isOffParam at hop
              rw [List.any_eq_true] at hop
              rcases hop with ⟨g, hgMem, hgOff⟩
              obtain ⟨gi, hgi⟩ := List.mem_iff_getElem?.mp hgMem
              cases g with
              | constBound _ _ => simp at hgOff
              | offBound a o B =>
                simp only [beq_iff_eq] at hgOff; subst hgOff
                have hlt : o < curVals.length := by rw [hLenV]; exact (hGs.1 gi _ hgi).2.2 a o B rfl |>.1
                have hsome : ∃ v, curVals[o]? = some v := ⟨curVals[o], getElem?_pos curVals o hlt⟩
                rcases hsome with ⟨v, hv⟩
                have hinit : initVals[o]? = some v := by rw [← hOffOk gi a o B hgi, hv]
                exact ⟨v, bindAll_get?_of_distinct hdist hLenV hpIdx hv, hinit⟩
            · rw [nm_get?_insert_ne hxp] at hget; exact hfm x fa hget
    refine hFold (pVars.zipIdx) .leaf (fun _ _ h => by simp [Src.NatMap.get?] at h) ?_
    intro p idx hmem
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
    rw [List.getElem?_zipIdx] at hk
    cases hpk : pVars[k]? with
    | none => simp [hpk] at hk
    | some pk =>
      simp only [hpk, Option.map_some, Option.some.injEq, Prod.mk.injEq, Nat.zero_add] at hk
      obtain ⟨rfl, rfl⟩ := hk; exact hpk
  -- Step 2: `f1` (guard array facts) preserves `FEnvOk`
  have hFoldG : ∀ (l : List (ArrGuard × Nat)) (fm : Src.NatMap Fact),
      FEnvOk P guards initVals m fm (bindAll .leaf pVars curVals) →
      (∀ g gIdx, (g, gIdx) ∈ l → guards[gIdx]? = some g) →
      FEnvOk P guards initVals m
        (l.foldl (fun (fm : Src.NatMap Fact) (g, gIdx) =>
          match pVars[guardArrIdx g]? with
          | some p => fm.insert p (.arrWith gIdx)
          | none => fm) fm)
        (bindAll .leaf pVars curVals) := by
    intro l; induction l with
    | nil => intro fm hfm _; exact hfm
    | cons pair rest ih =>
      obtain ⟨g, gIdx⟩ := pair
      intro fm hfm hmem
      simp only [List.foldl_cons]
      have hg : guards[gIdx]? = some g := hmem g gIdx (List.mem_cons_self ..)
      refine ih _ ?_ (fun g' j hg' => hmem g' j (List.mem_cons_of_mem _ hg'))
      cases hp : pVars[guardArrIdx g]? with
      | none => exact hfm
      | some p =>
        intro x fa hget
        by_cases hxp : x = p
        · subst hxp; rw [nm_get?_insert_self] at hget; cases hget
          have hlt : guardArrIdx g < curVals.length := by rw [hLenV]; exact (hGs.1 gIdx g hg).1
          have hsome : ∃ v, curVals[guardArrIdx g]? = some v := ⟨curVals[guardArrIdx g], getElem?_pos curVals _ hlt⟩
          rcases hsome with ⟨v, hv⟩
          refine ⟨v, bindAll_get?_of_distinct hdist hLenV hp hv, g, hg, ?_, ?_⟩
          · intro hltM
            obtain ⟨c, xs, hck, hv2, hgb⟩ := hArrOk gIdx hltM g hg
            rw [hv] at hv2; cases hv2; exact ⟨c, xs, hck, rfl, hgb⟩
          · intro hgeM
            rw [← hArrGe gIdx g hgeM hg, hv]
        · rw [nm_get?_insert_ne hxp] at hget; exact hfm x fa hget
  refine hFoldG (guards.zipIdx) _ hf0 ?_
  intro g gIdx hmem
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
  rw [List.getElem?_zipIdx] at hk
  cases hgk : guards[k]? with
  | none => simp [hgk] at hk
  | some gk =>
    simp only [hgk, Option.map_some, Option.some.injEq, Prod.mk.injEq, Nat.zero_add] at hk
    obtain ⟨rfl, rfl⟩ := hk; exact hgk

private theorem initIterEnv_vmap_not_mem {pVars : List Var} {curArgs : List Arg}
    {iIdx iter : Nat} {guards : List ArrGuard} {vc : Var}
    (hNot : pVars.contains vc = false) :
    (initIterEnv pVars curArgs iIdx iter guards).1.get? vc = none := by
  unfold initIterEnv; dsimp only
  have hGen : ∀ (l : List (Var × Arg)) (m : Src.NatMap Arg),
      m.get? vc = none → (∀ p a, (p, a) ∈ l → p ≠ vc) →
      (l.foldl (fun (vm : Src.NatMap Arg) (p, a) => vm.insert p a) m).get? vc = none := by
    intro l; induction l with
    | nil => intro m hm _; exact hm
    | cons pa rest ih =>
      obtain ⟨p, a⟩ := pa; intro m hm hne
      simp only [List.foldl_cons]
      have hne0 : vc ≠ p := Ne.symm (hne p a (List.mem_cons_self ..))
      exact ih (m.insert p a) (by rw [nm_get?_insert_ne hne0]; exact hm)
        (fun q b hq => hne q b (List.mem_cons_of_mem _ hq))
  refine hGen (pVars.zip curArgs) .leaf rfl fun p a hmem heq => ?_
  subst heq
  have hpMem : p ∈ pVars := (List.of_mem_zip hmem).1
  have h1 := List.contains_iff_mem.mpr hpMem
  rw [hNot] at h1; cases h1

private theorem initIterEnv_fenv_not_mem {pVars : List Var} {curArgs : List Arg}
    {iIdx iter : Nat} {guards : List ArrGuard} {vc : Var}
    (hNot : pVars.contains vc = false) :
    (initIterEnv pVars curArgs iIdx iter guards).2.get? vc = none := by
  unfold initIterEnv; dsimp only
  have h0 : ((pVars.zipIdx).foldl (fun (fm : Src.NatMap Fact) (p, idx) =>
      if idx == iIdx then fm.insert p (.litNat iter)
      else if isOffParam guards idx then fm.insert p (.ofParam idx)
      else fm) .leaf).get? vc = none := by
    have hGen : ∀ (l : List (Var × Nat)) (m : Src.NatMap Fact),
        m.get? vc = none → (∀ p idx, (p, idx) ∈ l → p ≠ vc) →
        (l.foldl (fun (fm : Src.NatMap Fact) (p, idx) =>
          if idx == iIdx then fm.insert p (.litNat iter)
          else if isOffParam guards idx then fm.insert p (.ofParam idx)
          else fm) m).get? vc = none := by
      intro l; induction l with
      | nil => intro m hm _; exact hm
      | cons pair rest ih =>
        obtain ⟨p, idx⟩ := pair; intro m hm hne
        simp only [List.foldl_cons]
        have hne0 : vc ≠ p := Ne.symm (hne p idx (List.mem_cons_self ..))
        refine ih _ ?_ (fun q j hq => hne q j (List.mem_cons_of_mem _ hq))
        split
        · rw [nm_get?_insert_ne hne0]; exact hm
        · split
          · rw [nm_get?_insert_ne hne0]; exact hm
          · exact hm
    refine hGen (pVars.zipIdx) .leaf rfl fun p idx hmem heq => ?_
    subst heq
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
    rw [List.getElem?_zipIdx] at hk
    cases hpk : pVars[k]? with
    | none => simp [hpk] at hk
    | some pk =>
      simp only [hpk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, _⟩ := hk
      have hpMem : pk ∈ pVars := List.mem_of_getElem? hpk
      have h1 := List.contains_iff_mem.mpr hpMem
      rw [hNot] at h1; cases h1
  have hGenG : ∀ (l : List (ArrGuard × Nat)) (m : Src.NatMap Fact),
      m.get? vc = none →
      (l.foldl (fun (fm : Src.NatMap Fact) (g, gIdx) =>
        match pVars[guardArrIdx g]? with
        | some p => fm.insert p (.arrWith gIdx)
        | none => fm) m).get? vc = none := by
    intro l; induction l with
    | nil => intro m hm; exact hm
    | cons pair rest ih =>
      obtain ⟨g, gIdx⟩ := pair; intro m hm
      simp only [List.foldl_cons]
      refine ih _ ?_
      cases hp : pVars[guardArrIdx g]? with
      | none => exact hm
      | some p =>
        have hne : vc ≠ p := by
          intro heq; subst heq
          have h1 := List.contains_iff_mem.mpr (List.mem_of_getElem? hp)
          rw [hNot] at h1; cases h1
        rw [nm_get?_insert_ne hne]; exact hm
  exact hGenG (guards.zipIdx) _ h0

private theorem VMapOk.insert_unused_left {vmap : Src.NatMap Arg} {nextV : Nat} {ρ₁ ρ₂ : Env}
    (hv : VMapOk vmap nextV ρ₁ ρ₂) {vc : Var} (hnone : vmap.get? vc = none) (v : Val) :
    VMapOk vmap nextV (ρ₁.insert vc v) ρ₂ := by
  intro x a hget
  have hne : x ≠ vc := by intro heq; subst heq; rw [hnone] at hget; cases hget
  obtain ⟨hb, w, hw1, hw2⟩ := hv x a hget
  exact ⟨hb, w, by rw [nm_get?_insert_ne hne]; exact hw1, hw2⟩

private theorem FEnvOk.insert_unused_left {P : Program} {guards : List ArrGuard} {initVals : List Val}
    {m : Nat} {fenv : Src.NatMap Fact} {ρ₁ : Env}
    (hf : FEnvOk P guards initVals m fenv ρ₁) {vc : Var} (hnone : fenv.get? vc = none) (v : Val) :
    FEnvOk P guards initVals m fenv (ρ₁.insert vc v) := by
  intro x fa hget
  have hne : x ≠ vc := by intro heq; subst heq; rw [hnone] at hget; cases hget
  obtain ⟨w, hw, hok⟩ := hf x fa hget
  exact ⟨w, by rw [nm_get?_insert_ne hne]; exact hw, hok⟩

private theorem arrOp_eval_ne_timeout (P : Program) (op : Src.ArrOp) (vs : List Val) :
    op.eval (modelOf (listCtors P.ctors P.known)) vs ≠ .timeout := by
  let M := modelOf (listCtors P.ctors P.known)
  change op.eval M vs ≠ .timeout
  unfold Src.ArrOp.eval
  split
  · rename_i c; cases M.asNat c <;> simp
  · rename_i n v; cases M.asNat n <;> simp
  · rename_i a; cases M.asArr a <;> simp
  · rename_i a i; cases M.asArr a <;> simp; cases M.asNat i <;> simp; rename_i xs n; cases xs[n]? <;> simp
  · rename_i a i v; cases M.asArr a <;> simp; cases M.asNat i <;> simp; split <;> simp
  · rename_i a v; cases M.asArr a <;> simp
  · rename_i a; cases M.asArr a <;> simp
  · rename_i a b; cases M.asArr a <;> simp; cases M.asArr b <;> simp
  · rename_i a s t; cases M.asArr a with | none => simp | some _ => cases M.asNat s with | none => simp | some _ => cases M.asNat t <;> simp
  · rename_i s so d do_ l
    cases M.asArr s with | none => simp | some _ =>
      cases M.asNat so with | none => simp | some _ =>
        cases M.asArr d with | none => simp | some _ =>
          cases M.asNat do_ with | none => simp | some _ =>
            cases M.asNat l <;> simp
  · rename_i l; cases M.asList l <;> simp
  · rename_i a; cases M.asArr a <;> simp
  · rename_i n; cases M.asNat n <;> simp
  · rename_i a; cases M.asArr a with | none => simp | some xs => cases h1 : Src.ArrOp.limbVals M.asNat xs <;> simp [h1]
  · intro h; cases h

private theorem eval_wrapBinds_ne_timeout {P : Program} :
    ∀ (bs : List (Var × Rhs)) (tail : Code) (k : Nat) (ρ : Env),
      (∀ xr ∈ bs, ∀ f as, xr.2 ≠ .call f as) →
      (∀ ρ', eval P k ρ' [] tail ≠ .timeout) →
      eval P k ρ [] (wrapBinds bs tail) ≠ .timeout
  | [], tail, k, ρ, _, htail => htail ρ
  | (x, r) :: rest, tail, k, ρ, hnc, htail => by
    simp only [wrapBinds]
    have hnc0 := hnc (x, r) (List.mem_cons_self ..)
    rw [eval_bind_nonCall hnc0]
    cases hev : evalRhs P ρ r with
    | ok v => exact eval_wrapBinds_ne_timeout rest tail k (ρ.insert x v) (fun xr hm => hnc xr (List.mem_cons_of_mem _ hm)) htail
    | timeout =>
      -- `evalRhs` NEVER returns `.timeout`!
      cases r with
      | call _ _ => exact absurd rfl (hnc0 _ _)
      | arg a => simp only [evalRhs] at hev; cases h1 : a.eval ρ <;> simp [h1, Result.ofOption] at hev
      | ctor ci as =>
        simp only [evalRhs] at hev
        cases h1 : evalArgs ρ as with
        | none => simp [h1] at hev
        | some vs => simp only [h1] at hev; split at hev <;> cases hev
      | proj y ck i =>
        simp only [evalRhs] at hev
        cases h1 : ρ.get? y with
        | none => simp [h1] at hev
        | some v =>
          simp only [h1] at hev
          cases h2 : v.asCtor P.known with
          | none => simp [h2] at hev
          | some p =>
            simp only [h2] at hev
            split at hev
            · cases h3 : p.2[i]? <;> simp [h3, Result.ofOption] at hev
            · cases hev
      | prim op as =>
        simp only [evalRhs] at hev
        cases h1 : evalArgs ρ as with
        | none => simp [h1] at hev
        | some vs =>
          simp only [h1] at hev
          cases hArr : op.isArr with
          | true =>
            cases op with
            | arr aop =>
              rw [primResult_arr] at hev
              exact absurd hev (arrOp_eval_ne_timeout P aop vs)
            | _ => cases hArr
          | false =>
            rcases evalPrim_nonArr_ok_or_stuck P hArr vs with ⟨_, h⟩ | h <;> rw [h] at hev <;> cases hev
    | resource _ | trap | stuck => simp

private theorem option_map_emit_eq {α : Type} {o : Option α} {f0 : Src.NatMap Fact} {od0 : Src.NatSet}
    {r' : Rhs} {fenv' : Src.NatMap Fact} {offDem' : Src.NatSet} {g : α → Rhs}
    (h : o.map (fun r1 => StepBindRes.emit (g r1) f0 od0) = some (.emit r' fenv' offDem')) :
    ∃ a, o = some a ∧ g a = r' := by
  cases o with
  | none => cases h
  | some a => simp only [Option.map_some, Option.some.injEq, StepBindRes.emit.injEq] at h; exact ⟨a, rfl, h.1⟩

private theorem classifyBind_emit_eq_subst {iter : Nat} {guards : List ArrGuard}
    {vmap : Src.NatMap Arg} {fenv : Src.NatMap Fact} {seen : Nat} {offDem : Src.NatSet}
    {x : Var} {r r' : Rhs} {fenv' : Src.NatMap Fact} {offDem' : Src.NatSet}
    (hcl : classifyBind iter guards vmap fenv seen offDem x r = some (.emit r' fenv' offDem')) :
    substRhs? vmap r = some r' := by
  have hOf : ∀ {r0 : Rhs} {f0 : Src.NatMap Fact} {od0 : Src.NatSet},
      (substRhs? vmap r0).map (fun r1 => StepBindRes.emit r1 f0 od0) =
        some (.emit r' fenv' offDem') → substRhs? vmap r0 = some r' := by
    intro r0 _ _ hm
    obtain ⟨a, ha, rfl⟩ := option_map_emit_eq (g := id) hm; exact ha
  unfold classifyBind at hcl; dsimp only at hcl
  cases r with
  | arg a => dsimp only at hcl; cases h1 : substArg? vmap a <;> simp [h1] at hcl
  | ctor _ _ | proj _ _ _ | call _ _ => exact hOf hcl
  | prim op as =>
    dsimp only at hcl
    cases op with
    | arr aop =>
      dsimp only at hcl
      cases aop with
      | size =>
        dsimp only at hcl
        cases as with
        | nil => exact hOf hcl
        | cons a rest =>
          cases rest with
          | cons _ _ => exact hOf hcl
          | nil =>
            dsimp only at hcl
            cases h1 : factOfArg fenv a with
            | none => simp only [h1] at hcl; exact hOf hcl
            | some fa =>
              cases fa with
              | arrWith _ => simp only [h1] at hcl; split at hcl <;> simp at hcl
              | _ => simp only [h1] at hcl; exact hOf hcl
      | set =>
        dsimp only at hcl
        cases as with
        | nil => exact hOf hcl
        | cons _ r1 =>
          cases r1 with
          | nil => exact hOf hcl
          | cons _ r2 =>
            cases r2 with
            | nil => exact hOf hcl
            | cons _ r3 =>
              cases r3 with
              | nil => exact hOf hcl
              | cons _ _ => exact hOf hcl
      | push =>
        dsimp only at hcl
        cases as with
        | nil => exact hOf hcl
        | cons _ r1 =>
          cases r1 with
          | nil => exact hOf hcl
          | cons _ r2 =>
            cases r2 with
            | nil => exact hOf hcl
            | cons _ _ => exact hOf hcl
      | _ => exact hOf hcl
    | natBlt =>
      dsimp only at hcl
      cases as with
      | nil => exact hOf hcl
      | cons a1 r1 =>
        cases r1 with
        | nil => exact hOf hcl
        | cons a2 r2 =>
          cases r2 with
          | cons _ _ => exact hOf hcl
          | nil =>
            dsimp only at hcl
            cases h1 : factOfArg fenv a2 with
            | none => simp only [h1] at hcl; exact hOf hcl
            | some fa =>
              cases fa with
              | arrLen _ =>
                simp only [h1] at hcl; split at hcl
                · simp at hcl
                · exact hOf hcl
              | _ => simp only [h1] at hcl; exact hOf hcl
    | natAdd =>
      dsimp only at hcl
      cases as with
      | nil => exact hOf hcl
      | cons a1 r1 =>
        cases r1 with
        | nil => exact hOf hcl
        | cons a2 r2 =>
          cases r2 with
          | cons _ _ => exact hOf hcl
          | nil =>
            dsimp only at hcl
            split at hcl
            · simp at hcl
            · exact hOf hcl
            · exact hOf hcl
            · exact hOf hcl
    | word _ _ =>
      dsimp only at hcl
      split at hcl <;> exact hOf hcl
    | _ => exact hOf hcl

private theorem specStep_no_call {f nParams iIdx iter : Nat} {kT : Key.CtorKey}
    {guards : List ArrGuard} :
    ∀ {fuel : Nat} {c : Code} {vmap : Src.NatMap Arg} {fenv : Src.NatMap Fact}
      {jEnv : List SpecJ} {seen : Nat} {offDem : Src.NatSet} {nextV : Nat}
      {acc binds : List (Var × Rhs)} {nextArgs : List Arg} {seenOut nextVOut : Nat},
      specStep f nParams iIdx iter kT guards fuel c vmap fenv jEnv seen offDem nextV acc =
        some (binds, nextArgs, seenOut, nextVOut) →
      (∀ xr ∈ acc, ∀ g as, xr.2 ≠ .call g as) →
      (∀ xr ∈ binds, ∀ g as, xr.2 ≠ .call g as) ∧ nextArgs.length = nParams
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by unfold specStep at h; cases h
  | fuel + 1, c, vmap, fenv, jEnv, seen, offDem, nextV, acc, binds, nextArgs, seenOut, nextVOut, h, hacc => by
    unfold specStep at h
    cases c with
    | ret _ | trap => simp at h
    | tcall g as =>
      dsimp only at h
      cases hai : as[iIdx]? with
      | none => simp [hai] at h
      | some aI =>
        simp only [hai] at h
        split at h
        · next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          cases hsub : substArgs? vmap as with
          | none => simp [hsub] at h
          | some as' =>
            simp only [hsub, Option.some.injEq, Prod.mk.injEq] at h
            have hLen : as'.length = as.length := by
              clear h hcond hacc hai
              induction as generalizing as' with
              | nil => simp only [substArgs?, Option.some.injEq] at hsub; subst hsub; rfl
              | cons a r ih =>
                simp only [substArgs?] at hsub
                cases ha : substArg? vmap a with
                | none => simp [ha] at hsub
                | some a' =>
                  cases hr : substArgs? vmap r with
                  | none => simp [ha, hr] at hsub
                  | some r' => simp only [ha, hr, Option.some.injEq] at hsub; subst hsub; simp [ih r' hr]
            exact ⟨fun xr hm => hacc xr (List.mem_reverse.mp (h.1 ▸ hm)), h.2.1 ▸ (hLen.trans hcond.1.1.2)⟩
        · cases h
    | jp j ps rec b k =>
      dsimp only at h; cases rec with
      | true => simp at h
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact specStep_no_call h hacc
    | jmp j as =>
      dsimp only at h
      cases hl : lookupSpecJ j jEnv with
      | none => simp [hl] at h
      | some p =>
        simp only [hl] at h; split at h
        · cases h
        · cases hs : substArgs? vmap as with
          | none => simp [hs] at h
          | some as' => simp only [hs] at h; exact specStep_no_call h hacc
    | case s alts d =>
      dsimp only at h; split at h
      · cases hfa : findAlt kT alts d with
        | none => simp [hfa] at h
        | some bT => simp only [hfa] at h; exact specStep_no_call h hacc
      · cases h
    | bind x r k =>
      dsimp only at h; split at h
      · cases h
      · cases hcl : classifyBind iter guards vmap fenv seen offDem x r with
        | none => simp [hcl] at h
        | some res =>
          simp only [hcl] at h
          cases res with
          | skip _ _ _ => exact specStep_no_call h hacc
          | emit r' fenv' offDem' =>
            have hnc' : ∀ g as, r' ≠ .call g as := by
              have hsubNc : ∀ {r0 r1 : Rhs}, substRhs? vmap r0 = some r1 → ∀ g as, r1 ≠ .call g as := by
                intro r0 r1 hs
                cases r0 with
                | call _ _ => simp [substRhs?] at hs
                | arg a => cases h1 : substArg? vmap a <;> simp [substRhs?, h1] at hs; subst hs; intro _ _ hc; cases hc
                | ctor ci as => cases h1 : substArgs? vmap as <;> simp [substRhs?, h1] at hs; subst hs; intro _ _ hc; cases hc
                | proj y ck i =>
                  simp only [substRhs?] at hs
                  cases h1 : vmap.get? y with
                  | none => simp [h1] at hs
                  | some a => cases a <;> simp [h1] at hs; subst hs; intro _ _ hc; cases hc
                | prim op as => cases h1 : substArgs? vmap as <;> simp [substRhs?, h1] at hs; subst hs; intro _ _ hc; cases hc
              exact hsubNc (classifyBind_emit_eq_subst hcl)
            exact specStep_no_call h fun xr hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hnc'
              · exact hacc xr hm'

private theorem unrollIters_fast {P : Program} {f : FunId} {fd : Fun} {kT kF : Key.CtorKey}
    (hb : BoolKeysOk P kT kF) (hFun : P.fun? f = some fd)
    {vc pi : Var} {N iIdx : Nat} {alts : List Alt} {retArg : Arg} {stepBody : Code}
    (hBody : fd.body = .bind vc (.prim .natBlt [.var pi, .lit (.nat N)]) (.case vc alts none))
    (hdist : allDistinct (fd.params.map (·.1)) = true)
    (hVcFresh : (fd.params.map (·.1)).contains vc = false)
    (hPi : (fd.params.map (·.1))[iIdx]? = some pi)
    (hAltF : findAlt kF alts none = some (.ret retArg))
    (hAltT : findAlt kT alts none = some stepBody)
    {guards : List ArrGuard} {initVals : List Val} {sf : Nat}
    (hGok : guardsOk (fd.params.map (·.1)).length iIdx guards = true) :
    ∀ {rem iter nextV nextVOut : Nat} {curArgs : List Arg} {curVals : List Val}
      {fastCode : Code} {ρ₂ : Env} (kTgt : Nat),
      iter + rem = N →
      unrollIters f (fd.params.map (·.1)) iIdx kT guards sf stepBody retArg rem iter curArgs nextV =
        some (fastCode, nextVOut) →
      curArgs.length = (fd.params.map (·.1)).length →
      varBoundArgs curArgs ≤ nextV →
      evalArgs ρ₂ curArgs = some curVals →
      curVals[iIdx]? = some (.lit (.nat iter)) →
      (∀ i < guards.length, ∀ g, guards[i]? = some g →
        ∃ c xs, c.key = .arr ∧ curVals[guardArrIdx g]? = some (.ctor c xs) ∧ GuardBound g initVals xs.length) →
      (∀ (i : Nat) a o B, guards[i]? = some (ArrGuard.offBound a o B) → curVals[o]? = initVals[o]?) →
      nextV ≤ nextVOut ∧
      evalCall P (rem + 1) f curVals = eval P kTgt ρ₂ [] fastCode ∧
      eval P kTgt ρ₂ [] fastCode ≠ .timeout
  | 0, iter, nextV, nextVOut, curArgs, curVals, fastCode, ρ₂, kTgt, hSum, hUnr,
      hLenA, hBnd, hEvA, hIdxVal, hArrOk, hOffOk => by
    have hItN : iter = N := by omega
    subst iter
    unfold unrollIters at hUnr
    cases hsub : substArg? (initIterEnv (fd.params.map (·.1)) curArgs iIdx 0 guards).1 retArg with
    | none => simp [hsub] at hUnr
    | some a' =>
      simp only [hsub, Option.some.injEq, Prod.mk.injEq] at hUnr
      obtain ⟨rfl, rfl⟩ := hUnr
      have hLenV : curVals.length = fd.params.length := by
        have := Fir.evalArgs_length ρ₂ hEvA; simp only [List.length_map] at hLenA; omega
      have hVm := (initIterEnv_vmap_ok (iIdx := iIdx) (iter := 0) (guards := guards) hdist hLenA hBnd hEvA).insert_unused_left
        (initIterEnv_vmap_not_mem hVcFresh) (.ctor hb.ciF [])
      obtain ⟨_, vRet, hv1, hv2⟩ := substArg?_ok hVm hsub
      have hPiGet : (bindAll .leaf (fd.params.map (·.1)) curVals).get? pi = some (.lit (.nat N)) :=
        bindAll_get?_of_distinct hdist (by simp [hLenV]) hPi hIdxVal
      refine ⟨Nat.le_refl _, ?_, by rw [eval, hv2]; simp [Result.ofOption]⟩
      rw [evalCall, hFun]; simp only [hLenV, ↓reduceIte, hBody]
      rw [eval_bind_nonCall (by intro _ _ h; cases h)]
      simp only [evalRhs, evalArgs, Arg.eval, hPiGet]
      rw [evalPrim_natBlt_ok hb N N]
      simp only [Nat.lt_irrefl, ↓reduceIte]
      rw [eval, nm_get?_insert_self]
      simp only [Val.asCtor, hb.hCiFKey]
      rw [eval_findAlt hAltF]; simp only [eval, hv1, hv2]
  | rem + 1, iter, nextV, nextVOut, curArgs, curVals, fastCode, ρ₂, kTgt, hSum, hUnr,
      hLenA, hBnd, hEvA, hIdxVal, hArrOk, hOffOk => by
    unfold unrollIters at hUnr; dsimp only at hUnr
    split at hUnr
    · cases hUnr
    · next binds nextArgs seenOut nextV1 hsp =>
      split at hUnr
      · cases hUnr
      · split at hUnr
        · cases hUnr
        · next tailCode nextV2 htail =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hUnr
          obtain ⟨rfl, rfl⟩ := hUnr
          have hLenV : curVals.length = fd.params.length := by
            have := Fir.evalArgs_length ρ₂ hEvA; simp only [List.length_map] at hLenA; omega
          have hPiGet : (bindAll .leaf (fd.params.map (·.1)) curVals).get? pi = some (.lit (.nat iter)) :=
            bindAll_get?_of_distinct hdist (by simp [hLenV]) hPi hIdxVal
          have hItLt : iter < N := by omega
          have hVm := (initIterEnv_vmap_ok (iIdx := iIdx) (iter := iter) (guards := guards) hdist hLenA hBnd hEvA).insert_unused_left
            (initIterEnv_vmap_not_mem hVcFresh) (.ctor hb.ciT [])
          have hFm := (initIterEnv_fenv_ok (P := P) (curArgs := curArgs) (initVals := initVals) (m := guards.length)
            hdist (by simp [hLenV]) hGok (fun _ => hIdxVal) hArrOk
            (fun i g hge hg => absurd (List.getElem?_eq_some_iff.mp hg).1 (Nat.not_lt.mpr hge))
            hOffOk).insert_unused_left (initIterEnv_fenv_not_mem hVcFresh) (.ctor hb.ciT [])
          obtain ⟨_, _, hLe1⟩ := specStep_acc_prefix hsp
          obtain ⟨hNoCall, hLenNextA⟩ := specStep_no_call hsp (fun _ h => nomatch h)
          have hEqStep : eval P (rem + 1) ((bindAll .leaf (fd.params.map (·.1)) curVals).insert vc (.ctor hb.ciT [])) [] stepBody =
              eval P kTgt ρ₂ [] (wrapBinds binds tailCode) := by
            refine eval_specStep_fast hb (rem + 1) kTgt tailCode hsp hVm hFm .nil (AccOk.nil P ρ₂) ?_
            intro ρ₂_end nextVals hEvNext hBndNext _ hIdxNext hArrNext hOffNext _
            exact (unrollIters_fast hb hFun hBody hdist hVcFresh hPi hAltF hAltT hGok kTgt
              (by omega) htail hLenNextA hBndNext hEvNext hIdxNext hArrNext
              (fun i a o B hg => hOffNext i (List.getElem?_eq_some_iff.mp hg).1 a o B hg)).2.1
          -- Also `nextV1 ≤ nextV2` and `eval ... ≠ .timeout`
          have hLe2 : nextV1 ≤ nextV2 ∧ ∀ ρ', eval P kTgt ρ' [] tailCode ≠ .timeout := by
            have hAux : ∀ {r0 it0 nv0 nvOut0 : Nat} {ca0 : List Arg} {fc0 : Code},
                unrollIters f (fd.params.map (·.1)) iIdx kT guards sf stepBody retArg r0 it0 ca0 nv0 = some (fc0, nvOut0) →
                nv0 ≤ nvOut0 ∧ ∀ ρ', eval P kTgt ρ' [] fc0 ≠ .timeout := by
              intro r0; induction r0 with
              | zero =>
                intro it0 nv0 nvOut0 ca0 fc0 hu
                unfold unrollIters at hu
                cases hs0 : substArg? (initIterEnv (fd.params.map (·.1)) ca0 iIdx 0 guards).1 retArg with
                | none => simp [hs0] at hu
                | some a0 =>
                  simp only [hs0, Option.some.injEq, Prod.mk.injEq] at hu
                  obtain ⟨rfl, rfl⟩ := hu
                  exact ⟨Nat.le_refl _, fun ρ' => by
                    rw [eval]; cases a0.eval ρ' <;> simp [Result.ofOption]⟩
              | succ r1 ih =>
                intro it0 nv0 nvOut0 ca0 fc0 hu
                unfold unrollIters at hu; dsimp only at hu
                split at hu
                · cases hu
                · next bs0 na0 _ nv1 hs0 =>
                  split at hu
                  · cases hu
                  · split at hu
                    · cases hu
                    · next tc0 nv2 ht0 =>
                      simp only [Option.some.injEq, Prod.mk.injEq] at hu
                      obtain ⟨rfl, rfl⟩ := hu
                      obtain ⟨_, _, hle0⟩ := specStep_acc_prefix hs0
                      obtain ⟨hnc0, _⟩ := specStep_no_call hs0 (fun _ h => nomatch h)
                      obtain ⟨hle1, hnt1⟩ := ih ht0
                      exact ⟨Nat.le_trans hle0 hle1, fun ρ' => eval_wrapBinds_ne_timeout bs0 tc0 kTgt ρ' hnc0 hnt1⟩
            exact hAux htail
          refine ⟨Nat.le_trans hLe1 hLe2.1, ?_, eval_wrapBinds_ne_timeout binds tailCode kTgt ρ₂ hNoCall hLe2.2⟩
          rw [evalCall, hFun]; simp only [hLenV, ↓reduceIte, hBody]
          rw [eval_bind_nonCall (by intro _ _ h; cases h)]
          simp only [evalRhs, evalArgs, Arg.eval, hPiGet]
          rw [evalPrim_natBlt_ok hb iter N]
          simp only [hItLt, ↓reduceIte]
          rw [eval, nm_get?_insert_self]
          simp only [Val.asCtor, hb.hCiTKey]
          rw [eval_findAlt hAltT]
          exact hEqStep

private theorem eval_wrapGuards_cases {P : Program} {kT kF : Key.CtorKey}
    (hb : BoolKeysOk P kT kF) {pVars : List Var} {initVals : List Val}
    (hdist : allDistinct pVars = true) (hLenV : initVals.length = pVars.length) :
    ∀ {gs : List ArrGuard} {fastCode slowCode guarded : Code} {nextV nextVOut : Nat}
      (k : Nat) (ρ₀ ρ : Env) (J : List JEntry),
      wrapGuards pVars kT kF slowCode gs fastCode nextV = (guarded, nextVOut) →
      varBoundList pVars ≤ nextV →
      (∀ ρ', eval P k ρ' J slowCode = eval P k ρ₀ J slowCode) →
      EnvAgreeBelow nextV ρ₀ ρ →
      (∀ (i : Nat) p v, pVars[i]? = some p → initVals[i]? = some v → ρ₀.get? p = some v) →
      (∀ g ∈ gs, guardArrIdx g < pVars.length ∧ ∀ a o B, g = .offBound a o B → o < pVars.length) →
      nextV ≤ nextVOut ∧
      ((GuardsHoldPrefix gs initVals gs.length ∧
          ∃ ρ_f, EnvAgreeBelow nextV ρ₀ ρ_f ∧ eval P k ρ J guarded = eval P k ρ_f J fastCode) ∨
       (eval P k ρ J guarded = eval P k ρ₀ J slowCode) ∨
       (∃ m g, m < gs.length ∧ gs[m]? = some g ∧ GuardsHoldPrefix gs initVals m ∧
          GuardStuckAt g initVals ∧ eval P k ρ J guarded = .stuck))
  | [], fastCode, slowCode, guarded, nextV, nextVOut, k, ρ₀, ρ, J, hw, _, _, hAg, _, _ => by
    simp only [wrapGuards, Prod.mk.injEq] at hw; obtain ⟨rfl, rfl⟩ := hw
    exact ⟨Nat.le_refl _, Or.inl ⟨fun _ h _ _ => by simp at h, ⟨ρ, hAg, rfl⟩⟩⟩
  | g :: rest, fastCode, slowCode, guarded, nextV, nextVOut, k, ρ₀, ρ, J, hw, hBp, hSlowEq, hAg, hInit, hBounds => by
    simp only [wrapGuards] at hw
    cases hRec : wrapGuards pVars kT kF slowCode rest fastCode nextV with
    | mk inner nextV1 =>
      simp only [hRec] at hw
      have hRestB : ∀ g' ∈ rest, guardArrIdx g' < pVars.length ∧ ∀ a o B, g' = .offBound a o B → o < pVars.length :=
        fun g' hm => hBounds g' (List.mem_cons_of_mem _ hm)
      have hG0B := hBounds g (List.mem_cons_self ..)
      have hRecStep := eval_wrapGuards_cases hb hdist hLenV k ρ₀ ρ J hRec hBp hSlowEq hAg hInit hRestB
      have hLe1 : nextV ≤ nextV1 := hRecStep.1
      have hGetInit : ∀ idx, idx < pVars.length → ∃ p v, pVars[idx]? = some p ∧ initVals[idx]? = some v ∧ ρ.get? p = some v := by
        intro idx hlt
        have hp : pVars[idx]? = some pVars[idx] := getElem?_pos pVars idx hlt
        have hv : initVals[idx]? = some initVals[idx] := getElem?_pos initVals idx (by omega)
        have h0 := hInit idx _ _ hp hv
        have hpLt : pVars[idx] < nextV := Nat.lt_of_lt_of_le (varBoundList_get?_lt hp) hBp
        exact ⟨pVars[idx], initVals[idx], hp, hv, by rw [← hAg _ hpLt]; exact h0⟩
      cases g with
      | constBound aIdx B =>
        obtain ⟨aVar, va, haP, haV, haρ⟩ := hGetInit aIdx hG0B.1
        simp only [haP, Prod.mk.injEq] at hw; obtain ⟨rfl, rfl⟩ := hw
        refine ⟨by omega, ?_⟩
        rw [eval_bind_nonCall (by intro _ _ h; cases h)]
        simp only [evalRhs, evalArgs, Arg.eval, haρ]
        by_cases hArr : ∃ c xs, c.key = .arr ∧ va = .ctor c xs
        · rcases hArr with ⟨c, xs, hck, rfl⟩
          rw [evalPrim_arrSize_arr P c xs hck]; dsimp only
          rw [eval_bind_nonCall (by intro _ _ h; cases h)]
          simp only [evalRhs, evalArgs, Arg.eval, nm_get?_insert_self]
          rw [evalPrim_natBle_ok hb B xs.length]
          by_cases hBle : B ≤ xs.length
          · simp only [hBle, ↓reduceIte]
            rw [eval, nm_get?_insert_self]
            simp only [Val.asCtor, hb.hCiTKey]
            rw [evalAlts]; simp only [↓reduceIte]
            have hAg2 : EnvAgreeBelow nextV ρ₀ ((ρ.insert nextV1 (.lit (.nat xs.length))).insert (nextV1 + 1) (.ctor hb.ciT [])) :=
              (hAg.insert_above hLe1 _).insert_above (by omega) _
            have hSub := eval_wrapGuards_cases hb hdist hLenV k ρ₀ _ J hRec hBp hSlowEq hAg2 hInit hRestB
            rcases hSub.2 with ⟨hRestH, ρ_f, hAgf, hEvF⟩ | hSlow | ⟨m, gm, hmLt, hgm, hPre, hStk, hEvS⟩
            · left; refine ⟨fun i hi gi hgi => ?_, ρ_f, hAgf, hEvF⟩
              cases i with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hgi; subst hgi
                exact ⟨c, xs, hck, haV, hBle⟩
              | succ i' => simp only [List.length_cons] at hi; exact hRestH i' (by omega) gi hgi
            · right; left; exact hSlow
            · right; right
              refine ⟨m + 1, gm, by simpa [List.length_cons] using Nat.succ_lt_succ hmLt, hgm, fun i hi gi hgi => ?_, hStk, hEvS⟩
              cases i with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hgi; subst hgi
                exact ⟨c, xs, hck, haV, hBle⟩
              | succ i' => exact hPre i' (by omega) gi hgi
          · simp only [hBle, ↓reduceIte]
            rw [eval, nm_get?_insert_self]
            simp only [Val.asCtor, hb.hCiFKey]
            rw [evalAlts]; simp only [hb.hNe, ↓reduceIte]
            rw [evalAlts]; simp only [↓reduceIte]
            right; left
            exact hSlowEq _
        · have hNonArr : ∀ c xs, c.key = .arr → va ≠ .ctor c xs := fun c xs hck heq => hArr ⟨c, xs, hck, heq⟩
          rw [evalPrim_arrSize_nonArr P va hNonArr]; dsimp only
          right; right
          exact ⟨0, .constBound aIdx B, by simp, rfl, fun _ h _ _ => by omega, Or.inl ⟨va, haV, hNonArr⟩, rfl⟩
      | offBound aIdx oIdx B =>
        obtain ⟨aVar, va, haP, haV, haρ⟩ := hGetInit aIdx hG0B.1
        obtain ⟨oVar, vo, hoP, hoV, hoρ⟩ := hGetInit oIdx (hG0B.2 aIdx oIdx B rfl)
        simp only [haP, hoP, Prod.mk.injEq] at hw; obtain ⟨rfl, rfl⟩ := hw
        refine ⟨by omega, ?_⟩
        rw [eval_bind_nonCall (by intro _ _ h; cases h)]
        simp only [evalRhs, evalArgs, Arg.eval, haρ]
        by_cases hArr : ∃ c xs, c.key = .arr ∧ va = .ctor c xs
        · rcases hArr with ⟨c, xs, hck, rfl⟩
          rw [evalPrim_arrSize_arr P c xs hck]; dsimp only
          rw [eval_bind_nonCall (by intro _ _ h; cases h)]
          simp only [evalRhs, evalArgs, Arg.eval, nm_get?_insert_self]
          rw [evalPrim_natBle_ok hb B xs.length]
          by_cases hBle1 : B ≤ xs.length
          · simp only [hBle1, ↓reduceIte]
            rw [eval, nm_get?_insert_self]
            simp only [Val.asCtor, hb.hCiTKey]
            rw [evalAlts]; simp only [↓reduceIte]
            rw [eval_bind_nonCall (by intro _ _ h; cases h)]
            have hGetS : ((ρ.insert nextV1 (.lit (.nat xs.length))).insert (nextV1 + 1) (.ctor hb.ciT [])).get? nextV1 =
                some (.lit (.nat xs.length)) := by
              rw [nm_get?_insert_ne (by omega), nm_get?_insert_self]
            simp only [evalRhs, evalArgs, Arg.eval, hGetS]
            rw [evalPrim_natSub_ok P xs.length B]; dsimp only
            rw [eval_bind_nonCall (by intro _ _ h; cases h)]
            have hoLt : oVar < nextV1 := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (varBoundList_get?_lt hoP) hBp) hLe1
            have hne2 : oVar ≠ nextV1 + 2 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hoLt (by omega))
            have hne1 : oVar ≠ nextV1 + 1 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hoLt (by omega))
            have hne0 : oVar ≠ nextV1 := Nat.ne_of_lt hoLt
            have hGetO : (((ρ.insert nextV1 (.lit (.nat xs.length))).insert (nextV1 + 1) (.ctor hb.ciT [])).insert (nextV1 + 2)
                (.lit (.nat (xs.length - B)))).get? oVar = some vo := by
              rw [nm_get?_insert_ne hne2, nm_get?_insert_ne hne1, nm_get?_insert_ne hne0]; exact hoρ
            simp only [evalRhs, evalArgs, Arg.eval, hGetO, nm_get?_insert_self]
            by_cases hNat : ∃ m, vo = .lit (.nat m)
            · rcases hNat with ⟨m, rfl⟩
              rw [evalPrim_natBle_ok hb m (xs.length - B)]
              by_cases hBle2 : m ≤ xs.length - B
              · simp only [hBle2, ↓reduceIte]
                rw [eval, nm_get?_insert_self]
                simp only [Val.asCtor, hb.hCiTKey]
                rw [evalAlts]; simp only [↓reduceIte]
                have hAg4 : EnvAgreeBelow nextV ρ₀
                    ((((ρ.insert nextV1 (.lit (.nat xs.length))).insert (nextV1 + 1) (.ctor hb.ciT [])).insert (nextV1 + 2)
                      (.lit (.nat (xs.length - B)))).insert (nextV1 + 3) (.ctor hb.ciT [])) :=
                  (((hAg.insert_above hLe1 _).insert_above (by omega) _).insert_above (by omega) _).insert_above (by omega) _
                have hSub := eval_wrapGuards_cases hb hdist hLenV k ρ₀ _ J hRec hBp hSlowEq hAg4 hInit hRestB
                rcases hSub.2 with ⟨hRestH, ρ_f, hAgf, hEvF⟩ | hSlow | ⟨m', gm, hmLt, hgm, hPre, hStk, hEvS⟩
                · left; refine ⟨fun i hi gi hgi => ?_, ρ_f, hAgf, hEvF⟩
                  cases i with
                  | zero =>
                    simp only [List.getElem?_cons_zero, Option.some.injEq] at hgi; subst hgi
                    exact ⟨c, xs, hck, haV, m, hoV, by omega⟩
                  | succ i' => simp only [List.length_cons] at hi; exact hRestH i' (by omega) gi hgi
                · right; left; exact hSlow
                · right; right
                  refine ⟨m' + 1, gm, by simpa [List.length_cons] using Nat.succ_lt_succ hmLt, hgm, fun i hi gi hgi => ?_, hStk, hEvS⟩
                  cases i with
                  | zero =>
                    simp only [List.getElem?_cons_zero, Option.some.injEq] at hgi; subst hgi
                    exact ⟨c, xs, hck, haV, m, hoV, by omega⟩
                  | succ i' => exact hPre i' (by omega) gi hgi
              · simp only [hBle2, ↓reduceIte]
                rw [eval, nm_get?_insert_self]
                simp only [Val.asCtor, hb.hCiFKey]
                rw [evalAlts]; simp only [hb.hNe, ↓reduceIte]
                rw [evalAlts]; simp only [↓reduceIte]
                right; left
                exact hSlowEq _
            · have hNonNat : ∀ n, vo ≠ .lit (.nat n) := fun n heq => hNat ⟨n, heq⟩
              rw [evalPrim_natBin_nonNat P rfl (Or.inl hNonNat)]
              right; right
              exact ⟨0, .offBound aIdx oIdx B, by simp, rfl, fun _ h _ _ => by omega,
                Or.inr ⟨aIdx, oIdx, B, vo, rfl, hoV, hNonNat⟩, rfl⟩
          · simp only [hBle1, ↓reduceIte]
            rw [eval, nm_get?_insert_self]
            simp only [Val.asCtor, hb.hCiFKey]
            rw [evalAlts]; simp only [hb.hNe, ↓reduceIte]
            rw [evalAlts]; simp only [↓reduceIte]
            right; left
            exact hSlowEq _
        · have hNonArr : ∀ c xs, c.key = .arr → va ≠ .ctor c xs := fun c xs hck heq => hArr ⟨c, xs, hck, heq⟩
          rw [evalPrim_arrSize_nonArr P va hNonArr]; dsimp only
          right; right
          exact ⟨0, .offBound aIdx oIdx B, by simp, rfl, fun _ h _ _ => by omega, Or.inl ⟨va, haV, hNonArr⟩, rfl⟩

/-! ## Empty-accumulator push-chain proofs (`optEmptyPushCode`) -/

private theorem splitBinds_eq : ∀ {c : Code} {bs : List (Var × Rhs)} {a : Arg},
    splitBinds c = some (bs, a) → c = wrapBinds bs (.ret a)
  | .ret a0, bs, a, h => by
    simp only [splitBinds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | .bind x r k, bs, a, h => by
    simp only [splitBinds] at h
    cases hk : splitBinds k with
    | none => simp [hk] at h
    | some p =>
      obtain ⟨bs', a'⟩ := p
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [wrapBinds, splitBinds_eq hk]
  | .jp .., _, _, h | .jmp .., _, _, h | .case .., _, _, h | .tcall .., _, _, h | .trap, _, _, h => by
    simp [splitBinds] at h

private theorem matchPush?_spec {r : Rhs} {a : Var} {e : Arg}
    (h : matchPush? r = some (a, e)) : r = .prim (.arr .push) [.var a, e] := by
  unfold matchPush? at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  · cases h

private theorem findFirstPush_eq {pVars : List Var} :
    ∀ {bs pre tail : List (Var × Rhs)} {y0 accVar : Var} {e0 : Arg},
      findFirstPush pVars bs = some (pre, y0, accVar, e0, tail) →
      bs = pre ++ (y0, .prim (.arr .push) [.var accVar, e0]) :: tail ∧ pVars.contains accVar = true
  | [], _, _, _, _, _, h => by simp [findFirstPush] at h
  | (y, r) :: rest, pre, tail, y0, accVar, e0, h => by
    unfold findFirstPush at h
    cases hm : matchPush? r with
    | some p =>
      obtain ⟨a, e⟩ := p
      simp only [hm] at h
      split at h
      · next hc =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        exact ⟨by simp [matchPush?_spec hm], hc⟩
      · cases hf : findFirstPush pVars rest with
        | none => simp [hf] at h
        | some res =>
          simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          obtain ⟨heq, hc⟩ := findFirstPush_eq hf
          exact ⟨by simp [heq], hc⟩
    | none =>
      simp only [hm] at h
      cases hf : findFirstPush pVars rest with
      | none => simp [hf] at h
      | some res =>
        simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨heq, hc⟩ := findFirstPush_eq hf
        exact ⟨by simp [heq], hc⟩

private theorem varBoundCode_wrapBinds_le {v : Nat} :
    ∀ {bs : List (Var × Rhs)} {tail : Code},
      varBoundCode (wrapBinds bs tail) ≤ v →
      (∀ xr ∈ bs, xr.1 < v ∧ varBoundRhs xr.2 ≤ v) ∧ varBoundCode tail ≤ v
  | [], tail, h => ⟨(fun _ hm => nomatch hm), h⟩
  | (x, r) :: rest, tail, h => by
    simp only [wrapBinds, varBoundCode, Nat.max_le] at h
    obtain ⟨hx, hr, hrest⟩ := h
    obtain ⟨hBs, hT⟩ := varBoundCode_wrapBinds_le hrest
    exact ⟨fun xr hm => by
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact ⟨hx, hr⟩
      · exact hBs xr hm', hT⟩

private def AgreeOutside (nextV : Nat) (S : Src.NatSet) (ρ₁ ρ₂ : Env) : Prop :=
  ∀ x < nextV, S.contains x = false → ρ₁.get? x = ρ₂.get? x

private theorem nm_contains_insert_self (S : Src.NatSet) (x : Var) :
    (S.insert x).contains x = true := by
  simp only [Src.NatMap.contains, Src.NatSet.insert, Src.NatMap.get?_insert_self, Option.isSome_some]

private theorem nm_contains_insert_ne {S : Src.NatSet} {x y : Var} (h : y ≠ x) :
    (S.insert x).contains y = S.contains y := by
  simp only [Src.NatMap.contains, Src.NatSet.insert, Src.NatMap.get?_insert_ne _ _ h]

private theorem evalArg_agreeOutside {nextV : Nat} {S : Src.NatSet} {ρ₁ ρ₂ : Env}
    (h : AgreeOutside nextV S ρ₁ ρ₂) :
    ∀ {a : Arg}, varBoundArg a ≤ nextV → argMentions S a = false → a.eval ρ₁ = a.eval ρ₂
  | .var x, hb, hm => h x hb hm
  | .lit _, _, _ => rfl
  | .erased, _, _ => rfl

private theorem evalArgs_agreeOutside {nextV : Nat} {S : Src.NatSet} {ρ₁ ρ₂ : Env}
    (h : AgreeOutside nextV S ρ₁ ρ₂) :
    ∀ {as : List Arg}, varBoundArgs as ≤ nextV → argsMention S as = false → evalArgs ρ₁ as = evalArgs ρ₂ as
  | [], _, _ => rfl
  | a :: rest, hb, hm => by
    simp only [varBoundArgs, Nat.max_le] at hb
    simp only [argsMention, Bool.or_eq_false_iff] at hm
    simp only [evalArgs, evalArg_agreeOutside h hb.1 hm.1, evalArgs_agreeOutside h hb.2 hm.2]

private theorem evalRhs_agreeOutside {P : Program} {nextV : Nat} {S : Src.NatSet} {ρ₁ ρ₂ : Env}
    (h : AgreeOutside nextV S ρ₁ ρ₂) :
    ∀ {r : Rhs}, varBoundRhs r ≤ nextV → rhsMentions S r = false → evalRhs P ρ₁ r = evalRhs P ρ₂ r
  | .arg a, hb, hm => by simp only [evalRhs, evalArg_agreeOutside h hb hm]
  | .ctor ci as, hb, hm => by simp only [evalRhs, evalArgs_agreeOutside h hb hm]
  | .proj x ck i, hb, hm => by simp only [evalRhs, h x hb hm]
  | .prim op as, hb, hm => by simp only [evalRhs, evalArgs_agreeOutside h hb hm]
  | .call g as, _, _ => by simp only [evalRhs]

private theorem list_set_append_replicate {α : Type} (xs : List α) (v0 v : α) :
    ∀ {rem : Nat}, rem > 0 →
      (xs ++ List.replicate rem v0).set xs.length v = (xs ++ [v]) ++ List.replicate (rem - 1) v0 := by
  induction xs with
  | nil =>
    intro rem hpos
    cases rem with
    | zero => omega
    | succ r => simp [List.replicate]
  | cons a rest ih =>
    intro rem hpos
    simp only [List.cons_append, List.length_cons, List.set_cons_succ, ih hpos]

private theorem rewritePushTail_idx_le :
    ∀ {bs bs' : List (Var × Rhs)} {dead deadF : Src.NatSet} {cur fin : Var} {idx tot : Nat},
      rewritePushTail dead cur idx bs = some (bs', tot, fin, deadF) →
      idx ≤ tot
  | [], _, _, _, _, _, _, _, h => by
    simp only [rewritePushTail, Option.some.injEq, Prod.mk.injEq] at h
    omega
  | (y, r) :: rest, bs', dead, deadF, cur, fin, idx, tot, h => by
    unfold rewritePushTail at h; dsimp only at h
    split at h
    · cases h
    · cases hm : matchPush? r with
      | some p =>
        obtain ⟨av, e1⟩ := p
        simp only [hm] at h
        split at h
        · split at h
          · cases h
          · cases hr : rewritePushTail (dead.insert cur) y (idx + 1) rest with
            | none => simp [hr] at h
            | some q =>
              simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl, _, _⟩ := h
              have := rewritePushTail_idx_le hr; omega
        · split at h
          · cases h
          · cases hr : rewritePushTail dead cur idx rest with
            | none => simp [hr] at h
            | some q =>
              simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl, _, _⟩ := h
              exact rewritePushTail_idx_le hr
      | none =>
        simp only [hm] at h
        split at h
        · cases h
        · cases hr : rewritePushTail dead cur idx rest with
          | none => simp [hr] at h
          | some q =>
            simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl, _, _⟩ := h
            exact rewritePushTail_idx_le hr

private theorem eval_rewritePushTail {P : Program} {k : Nat} {J : List JEntry}
    {nextV tot : Nat} {v0 : Val} {retArg : Arg}
    (hRetBnd : varBoundArg retArg ≤ nextV) :
    ∀ {bs bs' : List (Var × Rhs)} {dead deadF : Src.NatSet} {cur fin : Var} {idx : Nat}
      {xs : List Val} {ρ₁ ρ₂ : Env},
      rewritePushTail dead cur idx bs = some (bs', tot, fin, deadF) →
      (∀ xr ∈ bs, xr.1 < nextV ∧ varBoundRhs xr.2 ≤ nextV) →
      argMentions deadF retArg = false →
      xs.length = idx →
      idx ≤ tot →
      cur < nextV →
      AgreeOutside nextV (dead.insert cur) ρ₁ ρ₂ →
      ρ₁.get? cur = some (.ctor (arrInfo xs.length) xs) →
      ρ₂.get? cur = some (.ctor (arrInfo tot) (xs ++ List.replicate (tot - idx) v0)) →
      eval P k ρ₂ J (wrapBinds bs' (.ret retArg)) = eval P k ρ₁ J (wrapBinds bs (.ret retArg))
  | [], bs', dead, deadF, cur, fin, idx, xs, ρ₁, ρ₂, h, _, hRetM, hLen, _, _, hAg, hC1, hC2 => by
    simp only [rewritePushTail, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp only [Nat.sub_self, List.replicate_zero, List.append_nil] at hC2
    have hAgF : AgreeOutside nextV dead ρ₁ ρ₂ := by
      intro x hx hnot
      by_cases hxc : x = cur
      · subst hxc; rw [hC1, hC2, hLen]
      · exact hAg x hx (by rw [nm_contains_insert_ne hxc]; exact hnot)
    simp only [wrapBinds, eval, evalArg_agreeOutside hAgF hRetBnd hRetM]
  | (y, r) :: rest, bs', dead, deadF, cur, fin, idx, xs, ρ₁, ρ₂, h, hBnd, hRetM, hLen, hLe, hCurLt, hAg, hC1, hC2 => by
    have hB0 := hBnd (y, r) (List.mem_cons_self ..)
    have hBrest : ∀ xr ∈ rest, xr.1 < nextV ∧ varBoundRhs xr.2 ≤ nextV :=
      fun xr hm => hBnd xr (List.mem_cons_of_mem _ hm)
    have hStepKeep : ∀ {rest' : List (Var × Rhs)},
        dead.contains y = false → y ≠ cur → isCallRhs r = false →
        rhsMentions (dead.insert cur) r = false →
        rewritePushTail dead cur idx rest = some (rest', tot, fin, deadF) →
        bs' = (y, r) :: rest' →
        eval P k ρ₂ J (wrapBinds bs' (.ret retArg)) = eval P k ρ₁ J (wrapBinds ((y, r) :: rest) (.ret retArg)) := by
      intro rest' hdy hync hnc hrm hrec hbs'
      subst hbs'
      have hncR : ∀ g as, r ≠ .call g as := by
        intro g as heq; subst heq; simp [isCallRhs] at hnc
      simp only [wrapBinds]
      rw [eval_bind_nonCall hncR, eval_bind_nonCall hncR]
      rw [evalRhs_agreeOutside hAg hB0.2 hrm]
      cases evalRhs P ρ₂ r with
      | ok v =>
        refine eval_rewritePushTail hRetBnd hrec hBrest hRetM hLen hLe hCurLt ?_
          (by rw [nm_get?_insert_ne hync.symm]; exact hC1)
          (by rw [nm_get?_insert_ne hync.symm]; exact hC2)
        intro x hx hnot
        by_cases hxy : x = y
        · subst hxy; rw [nm_get?_insert_self, nm_get?_insert_self]
        · rw [nm_get?_insert_ne hxy, nm_get?_insert_ne hxy]; exact hAg x hx hnot
      | timeout | resource _ | trap | stuck => rfl
    unfold rewritePushTail at h; dsimp only at h
    split at h
    · cases h
    · next hnotBad =>
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hnotBad
      have hdy : dead.contains y = false := by cases h1 : dead.contains y <;> simp_all
      have hync : y ≠ cur := hnotBad.1.2
      have hnc : isCallRhs r = false := by cases h1 : isCallRhs r <;> simp_all
      cases hm : matchPush? r with
      | some p =>
        obtain ⟨av, e1⟩ := p
        simp only [hm] at h
        split at h
        · next haEq =>
          simp only [beq_iff_eq] at haEq
          have hrEq : r = .prim (.arr .push) [.var cur, e1] := haEq ▸ matchPush?_spec hm
          split at h
          · cases h
          · next hEm =>
            have hEmF : argMentions (dead.insert cur) e1 = false := by
              cases h1 : argMentions (dead.insert cur) e1 <;> simp_all
            cases hr : rewritePushTail (dead.insert cur) y (idx + 1) rest with
            | none => simp [hr] at h
            | some q =>
              obtain ⟨rest', tot', fin', deadF'⟩ := q
              simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, hTotEq, rfl, rfl⟩ := h
              subst tot'
              have hIdxSuccLe : idx + 1 ≤ tot := rewritePushTail_idx_le hr
              have hE1Bnd : varBoundArg e1 ≤ nextV := by
                have h2 := hB0.2; rw [hrEq] at h2
                simp only [varBoundRhs, varBoundArgs, Nat.max_le] at h2; exact h2.2.1
              rw [hrEq]; simp only [wrapBinds]
              rw [eval_bind_nonCall (by intro _ _ hc; cases hc),
                  eval_bind_nonCall (by intro _ _ hc; cases hc)]
              simp only [evalRhs, evalArgs]
              have hEvCur1 : Arg.eval ρ₁ (.var cur) = some (.ctor (arrInfo xs.length) xs) := hC1
              have hEvCur2 : Arg.eval ρ₂ (.var cur) = some (.ctor (arrInfo tot) (xs ++ List.replicate (tot - idx) v0)) := hC2
              have hEvLit : Arg.eval ρ₂ (.lit (.nat idx)) = some (.lit (.nat idx)) := rfl
              rw [hEvCur1, hEvCur2, hEvLit, ← evalArg_agreeOutside hAg hE1Bnd hEmF]
              cases he1 : e1.eval ρ₁ with
              | none => rfl
              | some v1 =>
                dsimp only
                have hArr1 : primResult P (.arr .push) [.ctor (arrInfo xs.length) xs, v1] =
                    .ok (.ctor (arrInfo (xs.length + 1)) (xs ++ [v1])) := by
                  simp [primResult, natArgs, arrResult, Src.ArrOp.eval, modelOf, Val.asArr, arrInfo]
                have hArr2 : primResult P (.arr .set)
                    [.ctor (arrInfo tot) (xs ++ List.replicate (tot - idx) v0), .lit (.nat idx), v1] =
                    .ok (.ctor (arrInfo tot) ((xs ++ [v1]) ++ List.replicate (tot - (idx + 1)) v0)) := by
                  have hlt : idx < (xs ++ List.replicate (tot - idx) v0).length := by
                    simp [hLen]; omega
                  have hSet : (xs ++ List.replicate (tot - idx) v0).set idx v1 =
                      (xs ++ [v1]) ++ List.replicate (tot - idx - 1) v0 :=
                    hLen ▸ list_set_append_replicate xs v0 v1 (rem := tot - idx) (by omega)
                  have hSetLen : ((xs ++ List.replicate (tot - idx) v0).set idx v1).length = tot := by
                    simp [hLen]; omega
                  simp only [primResult, natArgs, arrResult, Src.ArrOp.eval, modelOf, Val.asArr,
                    Val.asNat, arrInfo, ↓reduceIte, hlt, hSetLen]
                  rw [hSet, Nat.sub_sub]
                rw [hArr1, hArr2]; dsimp only
                refine eval_rewritePushTail (xs := xs ++ [v1]) hRetBnd hr hBrest hRetM
                  (by simp [hLen]) hIdxSuccLe hB0.1 ?_
                  (by rw [nm_get?_insert_self]; simp)
                  (by rw [nm_get?_insert_self])
                intro x hx hnot
                by_cases hxy : x = y
                · subst hxy; rw [nm_contains_insert_self] at hnot; cases hnot
                · rw [nm_get?_insert_ne hxy, nm_get?_insert_ne hxy]
                  rw [nm_contains_insert_ne hxy] at hnot
                  exact hAg x hx hnot
        · split at h
          · cases h
          · next hrm =>
            have hrmF : rhsMentions (dead.insert cur) r = false := by
              cases h1 : rhsMentions (dead.insert cur) r <;> simp_all
            cases hr : rewritePushTail dead cur idx rest with
            | none => simp [hr] at h
            | some q =>
              simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              exact hStepKeep hdy hync hnc hrmF hr rfl
      | none =>
        simp only [hm] at h
        split at h
        · cases h
        · next hrm =>
          have hrmF : rhsMentions (dead.insert cur) r = false := by
            cases h1 : rhsMentions (dead.insert cur) r <;> simp_all
          cases hr : rewritePushTail dead cur idx rest with
          | none => simp [hr] at h
          | some q =>
            simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            exact hStepKeep hdy hync hnc hrmF hr rfl

private theorem optEmptyPushCode_nextV_le {pVars : List Var} {kT kF : Key.CtorKey} {jSlow : JoinId}
    {fastCode fastCode' : Code} {nextV nextV' : Nat}
    (h : optEmptyPushCode pVars kT kF jSlow fastCode nextV = (fastCode', nextV')) :
    nextV ≤ nextV' := by
  unfold optEmptyPushCode at h
  split at h
  · cases h; exact Nat.le_refl _
  · cases h1 : splitBinds fastCode with
    | none => simp only [h1, Prod.mk.injEq] at h; exact Nat.le_of_eq h.2
    | some p =>
      simp only [h1] at h
      cases h2 : findFirstPush pVars p.1 with
      | none => simp only [h2, Prod.mk.injEq] at h; exact Nat.le_of_eq h.2
      | some q =>
        simp only [h2] at h
        split at h
        · simp only [Prod.mk.injEq] at h; exact Nat.le_of_eq h.2
        · cases h3 : rewritePushTail (Src.NatSet.insert .leaf q.2.2.1) q.2.1 1 q.2.2.2.2 with
          | none => simp only [h3, Prod.mk.injEq] at h; exact Nat.le_of_eq h.2
          | some r =>
            simp only [h3] at h
            split at h
            · simp only [Prod.mk.injEq] at h; exact Nat.le_of_eq h.2
            · simp only [Prod.mk.injEq] at h; omega

private theorem eval_wrapBinds_prefix_or {P : Program} {k : Nat} {J : List JEntry}
    (bs : List (Var × Rhs)) (hnc : ∀ xr ∈ bs, isCallRhs xr.2 = false)
    (t₁ t₂ : Code) (target : Result Val) :
    ∀ {ρ : Env} {vars : List Var},
      (∀ x, vars.contains x = true → (ρ.get? x).isSome = true) →
      (∀ ρ', (∀ x, (vars ++ bs.map Prod.fst).contains x = true → (ρ'.get? x).isSome = true) →
        eval P k ρ' J t₁ = eval P k ρ' J t₂ ∨ eval P k ρ' J t₁ = target) →
      eval P k ρ J (wrapBinds bs t₁) = eval P k ρ J (wrapBinds bs t₂) ∨
        eval P k ρ J (wrapBinds bs t₁) = target := by
  induction bs with
  | nil =>
    intro ρ vars hV hT
    exact hT ρ (by simpa using hV)
  | cons xr rest ih =>
    obtain ⟨x, r⟩ := xr
    intro ρ vars hV hT
    have hnc0 : ∀ g as, r ≠ .call g as := by
      intro g as heq
      have h0 := hnc (x, r) (List.mem_cons_self ..)
      subst heq; simp [isCallRhs] at h0
    simp only [wrapBinds]
    rw [eval_bind_nonCall hnc0, eval_bind_nonCall hnc0]
    cases evalRhs P ρ r with
    | ok v =>
      refine ih (fun q hm => hnc q (List.mem_cons_of_mem _ hm)) (vars := vars ++ [x]) (ρ := ρ.insert x v) ?_ ?_
      · intro z hz
        simp only [List.contains_append, Bool.or_eq_true, List.contains_cons, List.contains_nil,
          Bool.or_false, beq_iff_eq] at hz
        rcases hz with hzV | rfl
        · by_cases hzx : z = x
          · subst hzx; rw [nm_get?_insert_self]; rfl
          · rw [nm_get?_insert_ne hzx]; exact hV z hzV
        · rw [nm_get?_insert_self]; rfl
      · intro ρ' hV'
        refine hT ρ' fun z hz => hV' z ?_
        simp only [List.map_cons, List.contains_append, List.contains_cons, Bool.or_eq_true,
          beq_iff_eq, List.contains_nil, Bool.or_false] at hz ⊢
        rcases hz with h1 | h2 | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h3
    | timeout | resource _ | trap | stuck => left; rfl

private theorem eval_case_step (P : Program) (k : Nat) (ρ : Env) (J : List JEntry)
    (s : Var) (alts : List Alt) (d : Option Code) :
    eval P k ρ J (.case s alts d) =
      match ρ.get? s with
      | some v =>
        match v.asCtor P.known with
        | some (key, _) => evalAlts P k ρ J key alts d
        | none => .stuck
      | none => .stuck := by
  simp only [eval]; rfl

private theorem eval_optEmptyPushCode {P : Program} {pVars : List Var} {kT kF : Key.CtorKey}
    {jSlow : JoinId} {fastCode fastCode' : Code} {nextV nextV' : Nat} {k : Nat}
    {ρ : Env} {J : List JEntry} {target : Result Val}
    (hb : BoolKeysOk P kT kF)
    (hJmp : ∀ ρ', eval P k ρ' J (.jmp jSlow []) = target)
    (hPVars : ∀ x, pVars.contains x = true → (ρ.get? x).isSome = true)
    (hOpt : optEmptyPushCode pVars kT kF jSlow fastCode nextV = (fastCode', nextV')) :
    eval P k ρ J fastCode' = eval P k ρ J fastCode ∨ eval P k ρ J fastCode' = target := by
  unfold optEmptyPushCode at hOpt
  split at hOpt
  · cases hOpt; left; rfl
  · next hBndNot =>
    have hBnd : varBoundCode fastCode ≤ nextV := Nat.le_of_not_lt hBndNot
    cases hSp : splitBinds fastCode with
    | none => simp [hSp] at hOpt; obtain ⟨rfl, _⟩ := hOpt; left; rfl
    | some p =>
      obtain ⟨binds, retArg⟩ := p
      simp only [hSp] at hOpt
      have hFastEq := splitBinds_eq hSp
      cases hFp : findFirstPush pVars binds with
      | none => simp [hFp] at hOpt; obtain ⟨rfl, _⟩ := hOpt; left; rfl
      | some q =>
        obtain ⟨preBinds, y0, accVar, e0, tailBinds⟩ := q
        simp only [hFp] at hOpt
        split at hOpt
        · obtain ⟨rfl, _⟩ := hOpt; left; rfl
        · next hPreOk =>
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hPreOk
          obtain ⟨⟨hY0NotDead, hPreNoCall⟩, hE0Bound⟩ := hPreOk
          have hE0B : argBoundIn (pVars ++ preBinds.map Prod.fst) e0 = true := by
            cases h1 : argBoundIn (pVars ++ preBinds.map Prod.fst) e0 <;> simp_all
          have hPreNc : ∀ xr ∈ preBinds, isCallRhs xr.2 = false := by
            intro xr hm
            cases h1 : isCallRhs xr.2 with
            | false => rfl
            | true =>
              exfalso; apply hPreNoCall
              exact List.any_eq_true.mpr ⟨xr, hm, h1⟩
          cases hRw : rewritePushTail (Src.NatSet.insert .leaf accVar) y0 1 tailBinds with
          | none => simp [hRw] at hOpt; obtain ⟨rfl, _⟩ := hOpt; left; rfl
          | some r =>
            obtain ⟨tailBinds', totalCount, fin, deadF⟩ := r
            simp only [hRw] at hOpt
            split at hOpt
            · obtain ⟨rfl, _⟩ := hOpt; left; rfl
            · next hTotOk =>
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hTotOk
              obtain ⟨hTotGe2, hRetNotM⟩ := hTotOk
              have hRetM : argMentions deadF retArg = false := by
                cases h1 : argMentions deadF retArg <;> simp_all
              simp only [Prod.mk.injEq] at hOpt
              obtain ⟨rfl, _⟩ := hOpt
              obtain ⟨hBindsEq, _⟩ := findFirstPush_eq hFp
              rw [hFastEq, hBindsEq, wrapBinds_append]
              simp only [wrapBinds]
              have hAllBnd := varBoundCode_wrapBinds_le (hFastEq ▸ hBnd)
              have hTailBnd : ∀ xr ∈ tailBinds, xr.1 < nextV ∧ varBoundRhs xr.2 ≤ nextV := fun xr hm =>
                hAllBnd.1 xr (by rw [hBindsEq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hm))
              have hY0Bnd : y0 < nextV ∧ varBoundRhs (.prim (.arr .push) [.var accVar, e0]) ≤ nextV :=
                hAllBnd.1 (y0, _) (by rw [hBindsEq]; exact List.mem_append_right _ (List.mem_cons_self ..))
              have hRetBnd : varBoundArg retArg ≤ nextV := hAllBnd.2
              have hAccLt : accVar < nextV := by
                have h2 := hY0Bnd.2; simp only [varBoundRhs, varBoundArgs, Nat.max_le] at h2; exact h2.1
              have hE0Lt : varBoundArg e0 ≤ nextV := by
                have h2 := hY0Bnd.2; simp only [varBoundRhs, varBoundArgs, Nat.max_le] at h2; exact h2.2.1
              refine eval_wrapBinds_prefix_or preBinds hPreNc _ _ target hPVars fun ρ' hV' => ?_
              rw [eval_bind_nonCall (by intro _ _ hc; cases hc)]
              simp only [evalRhs, evalArgs, Arg.eval]
              cases hAcc : ρ'.get? accVar with
              | none =>
                left
                rw [eval_bind_nonCall (by intro _ _ hc; cases hc)]
                simp [evalRhs, evalArgs, Arg.eval, hAcc]
              | some vAcc =>
                dsimp only
                by_cases hIsArr : ∃ c xs, c.key = .arr ∧ vAcc = .ctor c xs
                · rcases hIsArr with ⟨c, xs, hck, rfl⟩
                  rw [evalPrim_arrSize_arr P c xs hck]; dsimp only
                  rw [eval_bind_nonCall (by intro _ _ hc; cases hc)]
                  simp only [evalRhs, evalArgs, Arg.eval, nm_get?_insert_self]
                  rw [evalPrim_natBeq_ok hb xs.length 0]; dsimp only
                  cases xs with
                  | nil =>
                    left
                    simp only [List.length_nil, ↓reduceIte]
                    rw [eval_case_step, nm_get?_insert_self]
                    simp only [Val.asCtor, hb.hCiTKey, evalAlts, ↓reduceIte]
                    rw [eval_bind_nonCall (by intro _ _ hc; cases hc),
                        eval_bind_nonCall (by intro _ _ hc; cases hc)]
                    have hAgPre : AgreeOutside nextV .leaf ρ' ((ρ'.insert nextV (.lit (.nat 0))).insert (nextV + 1) (.ctor hb.ciT [])) := by
                      intro x hx _
                      rw [nm_get?_insert_ne (by omega), nm_get?_insert_ne (by omega)]
                    simp only [evalRhs, evalArgs]
                    have hEvAcc : Arg.eval ρ' (.var accVar) = some (.ctor c []) := hAcc
                    have hEvTot : Arg.eval ((ρ'.insert nextV (.lit (.nat 0))).insert (nextV + 1) (.ctor hb.ciT [])) (.lit (.nat totalCount)) = some (.lit (.nat totalCount)) := rfl
                    rw [hEvAcc, hEvTot, ← evalArg_agreeOutside hAgPre hE0Lt (by cases e0 <;> simp [argMentions, Src.NatMap.contains, Src.NatMap.get?])]
                    cases he0 : e0.eval ρ' with
                    | none => rfl
                    | some v0 =>
                      dsimp only
                      have hPush0 : primResult P (.arr .push) [.ctor c [], v0] =
                          .ok (.ctor (arrInfo 1) [v0]) := by
                        simp [primResult, natArgs, arrResult, Src.ArrOp.eval, modelOf, Val.asArr, hck, arrInfo]
                      have hRep0 : primResult P (.arr .replicate) [.lit (.nat totalCount), v0] =
                          .ok (.ctor (arrInfo totalCount) (List.replicate totalCount v0)) := by
                        simp only [primResult]
                        cases natArgs [.lit (.nat totalCount), v0] <;>
                          simp [Lam.Prim.sem, arrResult, Src.ArrOp.eval, modelOf, Val.asNat, arrInfo]
                      rw [hPush0, hRep0]; dsimp only
                      have hRepSplit : List.replicate totalCount v0 = [v0] ++ List.replicate (totalCount - 1) v0 := by
                        cases totalCount with
                        | zero => omega
                        | succ t => simp [List.replicate]
                      rw [hRepSplit]
                      refine eval_rewritePushTail (xs := [v0]) hRetBnd hRw hTailBnd hRetM rfl (by omega) hY0Bnd.1 ?_
                        (by rw [nm_get?_insert_self]; rfl)
                        (by rw [nm_get?_insert_self])
                      intro x hx hnot
                      by_cases hxy : x = y0
                      · subst hxy; rw [nm_contains_insert_self] at hnot; cases hnot
                      · rw [nm_get?_insert_ne hxy, nm_get?_insert_ne hxy]
                        exact hAgPre x hx (by simp [Src.NatMap.contains, Src.NatMap.get?])
                  | cons hd tl =>
                    right
                    simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceIte]
                    rw [eval_case_step, nm_get?_insert_self]
                    simp only [Val.asCtor, hb.hCiFKey, evalAlts, hb.hNe, ↓reduceIte]
                    exact hJmp _
                · have hNonArr : ∀ c xs, c.key = .arr → vAcc ≠ .ctor c xs :=
                    fun c xs hck heq => hIsArr ⟨c, xs, hck, heq⟩
                  rw [evalPrim_arrSize_nonArr P vAcc hNonArr]
                  left
                  rw [eval_bind_nonCall (by intro _ _ hc; cases hc)]
                  simp only [evalRhs, evalArgs]
                  have hEvAcc : Arg.eval ρ' (.var accVar) = some vAcc := hAcc
                  rw [hEvAcc]
                  have hE0Some : ∃ v0, e0.eval ρ' = some v0 := by
                    cases e0 with
                    | lit l => exact ⟨.lit l, rfl⟩
                    | erased => exact ⟨.erased, rfl⟩
                    | var z =>
                      simp only [argBoundIn] at hE0B
                      have hs := hV' z hE0B
                      cases hz : ρ'.get? z with
                      | none => simp [hz] at hs
                      | some v0 => exact ⟨v0, hz⟩
                  rcases hE0Some with ⟨v0, he0⟩
                  rw [he0]; dsimp only
                  have hAsArr : vAcc.asArr = none := by
                    cases vAcc with
                    | ctor c xs =>
                      simp only [Val.asArr]
                      split
                      · next hck => exact absurd rfl (hNonArr c xs hck)
                      · rfl
                    | lit _ | erased => rfl
                  simp only [primResult]
                  cases natArgs [vAcc, v0] <;>
                    simp [Lam.Prim.sem, arrResult, Src.ArrOp.eval, modelOf, hAsArr]

/-! ## Straight-line constant-index guard hoisting proofs (`specStraight` / `hoistStraightFun`) -/

private theorem specStraight_acc_prefix {kT : Key.CtorKey} {guards : List ArrGuard} :
    ∀ {fuel : Nat} {c : Code} {vmap : Src.NatMap Arg} {fenv : Src.NatMap Fact}
      {jEnv : List SpecJ} {seen : Nat} {offDem : Src.NatSet} {nextV : Nat}
      {acc binds : List (Var × Rhs)} {retArg' : Arg} {seenOut nextVOut : Nat},
      specStraight kT guards fuel c vmap fenv jEnv seen offDem nextV acc =
        some (binds, retArg', seenOut, nextVOut) →
      ∃ suf, binds = acc.reverse ++ suf ∧ nextV ≤ nextVOut
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [specStraight] at h
  | fuel + 1, c, vmap, fenv, jEnv, seen, offDem, nextV, acc, binds, retArg', seenOut, nextVOut, h => by
    unfold specStraight at h
    cases c with
    | tcall _ _ | trap => simp at h
    | ret a =>
      dsimp only at h
      cases hsub : substArg? vmap a with
      | none => simp [hsub] at h
      | some a' =>
        simp only [hsub, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨[], by simp, Nat.le_refl _⟩
    | jp j ps rec b k =>
      dsimp only at h; cases rec with
      | true => simp at h
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact specStraight_acc_prefix h
    | jmp j as =>
      dsimp only at h
      cases hl : lookupSpecJ j jEnv with
      | none => simp [hl] at h
      | some p =>
        simp only [hl] at h; split at h
        · cases h
        · cases hs : substArgs? vmap as with
          | none => simp [hs] at h
          | some as' => simp only [hs] at h; exact specStraight_acc_prefix h
    | case s alts d =>
      dsimp only at h; split at h
      · cases hfa : findAlt kT alts d with
        | none => simp [hfa] at h
        | some bT => simp only [hfa] at h; exact specStraight_acc_prefix h
      · cases h
    | bind x r k =>
      dsimp only at h; split at h
      · cases h
      · cases hcl : classifyBind 0 guards vmap fenv seen offDem x r with
        | none => simp [hcl] at h
        | some res =>
          simp only [hcl] at h
          cases res with
          | skip _ _ _ => exact specStraight_acc_prefix h
          | emit r' _ _ =>
            obtain ⟨suf, hb, hle⟩ := specStraight_acc_prefix h
            exact ⟨(nextV, r') :: suf, by simp [hb, List.append_assoc], Nat.le_trans (Nat.le_succ _) hle⟩

private theorem specStraight_no_call {kT : Key.CtorKey} {guards : List ArrGuard} :
    ∀ {fuel : Nat} {c : Code} {vmap : Src.NatMap Arg} {fenv : Src.NatMap Fact}
      {jEnv : List SpecJ} {seen : Nat} {offDem : Src.NatSet} {nextV : Nat}
      {acc binds : List (Var × Rhs)} {retArg' : Arg} {seenOut nextVOut : Nat},
      specStraight kT guards fuel c vmap fenv jEnv seen offDem nextV acc =
        some (binds, retArg', seenOut, nextVOut) →
      (∀ xr ∈ acc, ∀ g as, xr.2 ≠ .call g as) →
      ∀ xr ∈ binds, ∀ g as, xr.2 ≠ .call g as
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by unfold specStraight at h; cases h
  | fuel + 1, c, vmap, fenv, jEnv, seen, offDem, nextV, acc, binds, retArg', seenOut, nextVOut, h, hacc => by
    unfold specStraight at h
    cases c with
    | tcall _ _ | trap => simp at h
    | ret a =>
      dsimp only at h
      cases hsub : substArg? vmap a with
      | none => simp [hsub] at h
      | some a' =>
        simp only [hsub, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _, _, _⟩ := h
        exact fun xr hm => hacc xr (List.mem_reverse.mp hm)
    | jp j ps rec b k =>
      dsimp only at h; cases rec with
      | true => simp at h
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact specStraight_no_call h hacc
    | jmp j as =>
      dsimp only at h
      cases hl : lookupSpecJ j jEnv with
      | none => simp [hl] at h
      | some p =>
        simp only [hl] at h; split at h
        · cases h
        · cases hs : substArgs? vmap as with
          | none => simp [hs] at h
          | some as' => simp only [hs] at h; exact specStraight_no_call h hacc
    | case s alts d =>
      dsimp only at h; split at h
      · cases hfa : findAlt kT alts d with
        | none => simp [hfa] at h
        | some bT => simp only [hfa] at h; exact specStraight_no_call h hacc
      · cases h
    | bind x r k =>
      dsimp only at h; split at h
      · cases h
      · cases hcl : classifyBind 0 guards vmap fenv seen offDem x r with
        | none => simp [hcl] at h
        | some res =>
          simp only [hcl] at h
          cases res with
          | skip _ _ _ => exact specStraight_no_call h hacc
          | emit r' _ _ =>
            have hnc' : ∀ g as, r' ≠ .call g as := by
              have hsubNc : ∀ {r0 r1 : Rhs}, substRhs? vmap r0 = some r1 → ∀ g as, r1 ≠ .call g as := by
                intro r0 r1 hs
                cases r0 with
                | call _ _ => simp [substRhs?] at hs
                | arg a => cases h1 : substArg? vmap a <;> simp [substRhs?, h1] at hs; subst hs; intro _ _ hc; cases hc
                | ctor ci as => cases h1 : substArgs? vmap as <;> simp [substRhs?, h1] at hs; subst hs; intro _ _ hc; cases hc
                | proj y ck i =>
                  simp only [substRhs?] at hs
                  cases h1 : vmap.get? y with
                  | none => simp [h1] at hs
                  | some a => cases a <;> simp [h1] at hs; subst hs; intro _ _ hc; cases hc
                | prim op as => cases h1 : substArgs? vmap as <;> simp [substRhs?, h1] at hs; subst hs; intro _ _ hc; cases hc
              exact hsubNc (classifyBind_emit_eq_subst hcl)
            exact specStraight_no_call h fun xr hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hnc'
              · exact hacc xr hm'

private theorem eval_specStraight_fast {P : Program} {kT kF : Key.CtorKey}
    (hb : BoolKeysOk P kT kF) {guards : List ArrGuard} {initVals : List Val} :
    ∀ {fuel : Nat} {c : Code} {vmap : Src.NatMap Arg} {fenv : Src.NatMap Fact}
      {jEnv : List SpecJ} {seen : Nat} {offDem : Src.NatSet} {nextV : Nat}
      {acc binds : List (Var × Rhs)} {retArg' : Arg} {seenOut nextVOut : Nat}
      {ρ₁ ρ₂_start ρ₂ : Env} {J₁ : List JEntry} (kS kTgt : Nat),
      specStraight kT guards fuel c vmap fenv jEnv seen offDem nextV acc =
        some (binds, retArg', seenOut, nextVOut) →
      VMapOk vmap nextV ρ₁ ρ₂ →
      FEnvOk P guards initVals guards.length fenv ρ₁ →
      Forall2 (SpecJRel P guards initVals guards.length nextV ρ₂) J₁ jEnv →
      AccOk P ρ₂_start ρ₂ acc →
      eval P kS ρ₁ J₁ c = eval P kTgt ρ₂_start [] (wrapBinds binds (.ret retArg'))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _ => by simp [specStraight] at h
  | fuel + 1, c, vmap, fenv, jEnv, seen, offDem, nextV, acc, binds, retArg', seenOut, nextVOut,
      ρ₁, ρ₂_start, ρ₂, J₁, kS, kTgt, h, hv, hf, hJ, hAcc => by
    unfold specStraight at h
    cases c with
    | tcall _ _ | trap => simp at h
    | ret a =>
      dsimp only at h
      cases hsub : substArg? vmap a with
      | none => simp [hsub] at h
      | some a' =>
        simp only [hsub, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨_, v, hv1, hv2⟩ := substArg?_ok hv hsub
        rw [hAcc kTgt (.ret a')]
        simp only [eval, hv1, hv2]
    | jp j ps rec b k =>
      dsimp only at h; cases rec with
      | true => simp at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [eval]
        exact eval_specStraight_fast hb kS kTgt h hv hf
          (.cons ⟨rfl, rfl, rfl, rfl, rfl, hv, hf⟩ hJ) hAcc
    | jmp j as =>
      dsimp only at h
      have hlu := lookupSpecJ_rel j hJ
      cases hl2 : lookupSpecJ j jEnv with
      | none => simp [hl2] at h
      | some p2 =>
        obtain ⟨e₂, restJ⟩ := p2; simp only [hl2] at h; rw [hl2] at hlu
        cases hl1 : lookupJ j J₁ with
        | none => rw [hl1] at hlu; exact False.elim hlu
        | some p1 =>
          obtain ⟨e₁, r₁⟩ := p1; rw [hl1] at hlu
          obtain ⟨⟨_, hch, hrec, hps, hbody, hvE, hfE⟩, hrJ⟩ := hlu
          split at h
          · cases h
          · next hlenNe =>
            have hlen : as.length = e₂.params.length := by
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlenNe; exact hlenNe
            cases hsub : substArgs? vmap as with
            | none => simp [hsub] at h
            | some as' =>
              simp only [hsub] at h
              obtain ⟨hb', vs, hvs1, hvs2⟩ := substArgs?_ok hv hsub
              have hLenVs : vs.length = e₁.params.length := by
                rw [hps, ← hlen]; exact Fir.evalArgs_length ρ₁ hvs1
              have hBnd := bindSpecParams_ok hlen hvs1 hvs2 hb' hf hvE hfE
              rw [eval, hl1, hvs1]
              simp only [hLenVs, ↓reduceIte, hch, Bool.false_eq_true, JEntry.after, hrec, hps, hbody]
              exact eval_specStraight_fast hb kS kTgt h hBnd.1 hBnd.2 hrJ hAcc
    | case s alts d =>
      dsimp only at h
      split at h
      · next hsTrue =>
        simp only [beq_iff_eq] at hsTrue
        cases hfa : findAlt kT alts d with
        | none => simp [hfa] at h
        | some bT =>
          simp only [hfa] at h
          obtain ⟨vs, hvs, hbv⟩ := hf s .boolTrue hsTrue
          simp only [FactOk] at hbv
          rw [boolVal_true_of hb, Option.some.injEq] at hbv; subst hbv
          rw [eval, hvs]
          simp only [Val.asCtor, hb.hCiTKey]
          rw [eval_findAlt hfa]
          exact eval_specStraight_fast hb kS kTgt h hv hf hJ hAcc
      · cases h
    | bind x r k =>
      dsimp only at h
      split at h
      · cases h
      · cases hcl : classifyBind 0 guards vmap fenv seen offDem x r with
        | none => simp [hcl] at h
        | some res =>
          simp only [hcl] at h
          have hclOk := classifyBind_fast_sound hb hcl hv hf
          cases res with
          | skip vm' fm' s' =>
            obtain ⟨hnc, v, hev, hv', hf'⟩ := hclOk
            rw [eval_bind_nonCall hnc, hev]
            exact eval_specStraight_fast hb kS kTgt h hv' hf' hJ hAcc
          | emit r' fm' od' =>
            obtain ⟨hnc, hnc', heqR, hOk⟩ := hclOk
            rw [eval_bind_nonCall hnc]
            cases hev : evalRhs P ρ₁ r with
            | ok v =>
              obtain ⟨hv', hf'⟩ := hOk v hev
              have hAgStep : EnvAgreeBelow nextV ρ₂ (ρ₂.insert nextV v) :=
                (EnvAgreeBelow.refl nextV ρ₂).insert_above (Nat.le_refl _) v
              have hJ' := SpecJRel.mono_env hJ (Nat.le_succ _) hAgStep
              have hAcc' := hAcc.snoc (nextV := nextV) hnc' (heqR.trans hev)
              exact eval_specStraight_fast hb kS kTgt h hv' hf' hJ' hAcc'
            | timeout =>
              obtain ⟨suf, rfl, _⟩ := specStraight_acc_prefix h
              exact (eval_wrapBinds_err hAcc hnc' (heqR.trans hev) (by simp) kTgt suf (.ret retArg')).symm
            | resource e =>
              obtain ⟨suf, rfl, _⟩ := specStraight_acc_prefix h
              exact (eval_wrapBinds_err hAcc hnc' (heqR.trans hev) (by simp) kTgt suf (.ret retArg')).symm
            | trap =>
              obtain ⟨suf, rfl, _⟩ := specStraight_acc_prefix h
              exact (eval_wrapBinds_err hAcc hnc' (heqR.trans hev) (by simp) kTgt suf (.ret retArg')).symm
            | stuck =>
              obtain ⟨suf, rfl, _⟩ := specStraight_acc_prefix h
              exact (eval_wrapBinds_err hAcc hnc' (heqR.trans hev) (by simp) kTgt suf (.ret retArg')).symm

private theorem proposeStraightGuards_constOnly (pVars : List Var) (body : Code) :
    ∀ g ∈ proposeStraightGuards pVars body, ∃ a B, g = .constBound a B := by
  intro g hg
  unfold proposeStraightGuards at hg
  have hm := List.mem_of_mem_take hg
  rcases List.mem_filterMap.mp hm with ⟨⟨a, b, cnt⟩, _, hsome⟩
  by_cases hc : (decide (cnt ≥ minStraightChecks) && decide (b ≥ 1)) = true
  · simp [hc] at hsome; exact ⟨a, b, hsome.symm⟩
  · simp [hc] at hsome

private theorem eval_specStraight_stuck {P : Program} {kT kF : Key.CtorKey}
    (hb : BoolKeysOk P kT kF) {guards : List ArrGuard} {initVals : List Val}
    (hConst : ∀ g ∈ guards, ∃ a B, g = .constBound a B)
    {m : Nat} {gm : ArrGuard} (hmLt : m < guards.length) (hgm : guards[m]? = some gm)
    (hStuck : GuardStuckAt gm initVals) :
    ∀ {fuel : Nat} {c : Code} {vmap : Src.NatMap Arg} {fenv : Src.NatMap Fact}
      {jEnv : List SpecJ} {seen : Nat} {offDem : Src.NatSet} {nextV : Nat}
      {acc binds : List (Var × Rhs)} {retArg' : Arg} {seenOut nextVOut : Nat}
      {ρ₁ : Env} {J₁ : List JEntry} (kS : Nat),
      specStraight kT guards fuel c vmap fenv jEnv seen offDem nextV acc =
        some (binds, retArg', seenOut, nextVOut) →
      seenOut = guards.length →
      seen ≤ m →
      FEnvOk P guards initVals m fenv ρ₁ →
      Forall2 (fun e₁ e₂ => e₁.id = e₂.id ∧ e₁.charged = false ∧ e₁.isRec = false ∧
        e₁.params = e₂.params ∧ e₁.body = e₂.body ∧ FEnvOk P guards initVals m e₂.fenv e₁.env) J₁ jEnv →
      eval P kS ρ₁ J₁ c = .stuck
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _ => by simp [specStraight] at h
  | fuel + 1, c, vmap, fenv, jEnv, seen, offDem, nextV, acc, binds, retArg', seenOut, nextVOut,
      ρ₁, J₁, kS, h, hOut, hsm, hf, hJ => by
    unfold specStraight at h
    cases c with
    | tcall _ _ | trap => simp at h
    | ret a =>
      dsimp only at h
      cases hsub : substArg? vmap a with
      | none => simp [hsub] at h
      | some a' =>
        simp only [hsub, Option.some.injEq, Prod.mk.injEq] at h
        have hse := h.2.2.1; omega
    | jp j ps rec b k =>
      dsimp only at h; cases rec with
      | true => simp at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [eval]
        exact eval_specStraight_stuck hb hConst hmLt hgm hStuck kS h hOut hsm hf
          (.cons ⟨rfl, rfl, rfl, rfl, rfl, hf⟩ hJ)
    | jmp j as =>
      dsimp only at h
      have hlu : ∀ {J₁ J₂},
          Forall2 (fun e₁ e₂ => e₁.id = e₂.id ∧ e₁.charged = false ∧ e₁.isRec = false ∧
            e₁.params = e₂.params ∧ e₁.body = e₂.body ∧ FEnvOk P guards initVals m e₂.fenv e₁.env) J₁ J₂ →
          match lookupJ j J₁, lookupSpecJ j J₂ with
          | none, none => True
          | some (e₁, r₁), some (e₂, r₂) =>
            (e₁.id = e₂.id ∧ e₁.charged = false ∧ e₁.isRec = false ∧
              e₁.params = e₂.params ∧ e₁.body = e₂.body ∧ FEnvOk P guards initVals m e₂.fenv e₁.env) ∧
            Forall2 (fun e₁ e₂ => e₁.id = e₂.id ∧ e₁.charged = false ∧ e₁.isRec = false ∧
              e₁.params = e₂.params ∧ e₁.body = e₂.body ∧ FEnvOk P guards initVals m e₂.fenv e₁.env) r₁ r₂
          | _, _ => False := by
        intro J₁' J₂' hF; induction hF with
        | nil => trivial
        | cons he hr ih =>
          rename_i e₁' e₂' r₁' r₂'
          simp only [lookupJ, lookupSpecJ, he.1]
          by_cases hEq : e₂'.id = j
          · subst hEq; simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨he, hr⟩
          · have hbEq : (e₂'.id == j) = false := beq_eq_false_iff_ne.mpr hEq
            simp only [hEq, hbEq, Bool.false_eq_true, ↓reduceIte]; exact ih
      have hluJ := hlu hJ
      cases hl2 : lookupSpecJ j jEnv with
      | none => simp [hl2] at h
      | some p2 =>
        obtain ⟨e₂, restJ⟩ := p2; simp only [hl2] at h; rw [hl2] at hluJ
        cases hl1 : lookupJ j J₁ with
        | none => rw [hl1] at hluJ; exact False.elim hluJ
        | some p1 =>
          obtain ⟨e₁, r₁⟩ := p1; rw [hl1] at hluJ
          obtain ⟨⟨_, hch, hrec, hps, hbody, hfE⟩, hrJ⟩ := hluJ
          split at h
          · cases h
          · next hlenNe =>
            have hlen : as.length = e₂.params.length := by
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlenNe; exact hlenNe
            cases hsub : substArgs? vmap as with
            | none => simp [hsub] at h
            | some as' =>
              simp only [hsub] at h
              rw [eval, hl1]
              cases hvs1 : evalArgs ρ₁ as with
              | none => rfl
              | some vs =>
                have hLenVs : vs.length = e₁.params.length := by
                  rw [hps, ← hlen]; exact Fir.evalArgs_length ρ₁ hvs1
                simp only [hLenVs, ↓reduceIte, hch, Bool.false_eq_true, JEntry.after, hrec, hps, hbody]
                have hfBind : ∀ {ps : List Var} {bs bs' : List Arg} {ws : List Val}
                    {vm0 : Src.NatMap Arg} {fm0 : Src.NatMap Fact} {ρe : Env},
                    bs.length = ps.length → bs'.length = bs.length →
                    evalArgs ρ₁ bs = some ws →
                    FEnvOk P guards initVals m fm0 ρe →
                    FEnvOk P guards initVals m
                      (bindSpecParams ps bs' (bs.map (factOfArg fenv)) vm0 fm0).2 (bindAll ρe ps ws) := by
                  intro ps; induction ps with
                  | nil =>
                    intro bs bs' ws vm0 fm0 ρe hl1' hl2' hev hf0
                    cases bs with
                    | nil =>
                      cases bs' with
                      | nil => simp only [evalArgs, Option.some.injEq] at hev; subst hev; exact hf0
                      | cons _ _ => simp at hl2'
                    | cons _ _ => simp at hl1'
                  | cons p ps' ih =>
                    intro bs bs' ws vm0 fm0 ρe hl1' hl2' hev hf0
                    cases bs with
                    | nil => simp at hl1'
                    | cons b bs1 =>
                      cases bs' with
                      | nil => simp at hl2'
                      | cons b' bs1' =>
                        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl1' hl2'
                        simp only [evalArgs] at hev
                        cases hb1 : b.eval ρ₁ with
                        | none => simp [hb1] at hev
                        | some w =>
                          cases hbs1 : evalArgs ρ₁ bs1 with
                          | none => simp [hb1, hbs1] at hev
                          | some ws1 =>
                            simp only [hb1, hbs1, Option.some.injEq] at hev; subst hev
                            simp only [List.map_cons, bindSpecParams, bindAll]
                            have hfNext : FEnvOk P guards initVals m
                                (match factOfArg fenv b with | some fa => fm0.insert p fa | none => fm0.erase p)
                                (ρe.insert p w) := by
                              cases hfa : factOfArg fenv b with
                              | none => exact hf0.erase_ok p w
                              | some fa =>
                                obtain ⟨v', hv', hok⟩ := factOfArg_ok hf hfa
                                rw [hb1] at hv'; cases hv'
                                exact hf0.insert_ok p w fa hok
                            exact ih hl1' hl2' hbs1 hfNext
                have hLenSub : as'.length = as.length := by
                  clear h hf hJ hlu hlenNe hlen hvs1 hLenVs hfBind hrJ hfE
                  induction as generalizing as' with
                  | nil => simp only [substArgs?, Option.some.injEq] at hsub; subst hsub; rfl
                  | cons b bs ih =>
                    simp only [substArgs?] at hsub
                    cases hb1 : substArg? vmap b with
                    | none => simp [hb1] at hsub
                    | some b' =>
                      cases hbs1 : substArgs? vmap bs with
                      | none => simp [hb1, hbs1] at hsub
                      | some bs' =>
                        simp only [hb1, hbs1, Option.some.injEq] at hsub; subst hsub; simp [ih bs' hbs1]
                exact eval_specStraight_stuck hb hConst hmLt hgm hStuck kS h hOut hsm
                  (hfBind hlen hLenSub hvs1 hfE) hrJ
    | case s alts d =>
      dsimp only at h
      split at h
      · next hsTrue =>
        simp only [beq_iff_eq] at hsTrue
        cases hfa : findAlt kT alts d with
        | none => simp [hfa] at h
        | some bT =>
          simp only [hfa] at h
          obtain ⟨vs, hvs, hbv⟩ := hf s .boolTrue hsTrue
          simp only [FactOk] at hbv
          rw [boolVal_true_of hb, Option.some.injEq] at hbv; subst hbv
          rw [eval, hvs]
          simp only [Val.asCtor, hb.hCiTKey]
          rw [eval_findAlt hfa]
          exact eval_specStraight_stuck hb hConst hmLt hgm hStuck kS h hOut hsm hf hJ
      · cases h
    | bind x r k =>
      dsimp only at h
      have hneLen : (seen == guards.length) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [hneLen, Bool.false_or] at h
      split at h
      · cases h
      · next hsafe =>
        have hsafeT : rhsSafeBeforeGuard guards fenv seen r = true := by
          cases hsr : rhsSafeBeforeGuard guards fenv seen r <;> simp [hsr] at hsafe ⊢
        obtain ⟨hnc, hOkOrStuck⟩ := rhsSafe_ok_or_stuck hsm hf hsafeT
        rw [eval_bind_nonCall hnc]
        rcases hOkOrStuck with ⟨v, hev⟩ | hst
        · rw [hev]
          cases hcl : classifyBind 0 guards vmap fenv seen offDem x r with
          | none => simp [hcl] at h
          | some res =>
            simp only [hcl] at h
            unfold classifyBind at hcl; dsimp only at hcl
            cases r with
            | call _ _ => exact absurd rfl (hnc _ _)
            | arg a =>
              cases ha : substArg? vmap a with
              | none => simp [ha] at hcl
              | some a' =>
                simp only [ha, Option.some.injEq] at hcl; subst hcl
                have hf' : FEnvOk P guards initVals m
                    (match factOfArg fenv a with | some fa => fenv.insert x fa | none => fenv.erase x)
                    (ρ₁.insert x v) := by
                  cases hfa : factOfArg fenv a with
                  | none => exact hf.erase_ok x v
                  | some fa =>
                    obtain ⟨v', hv', hok⟩ := factOfArg_ok hf hfa
                    simp only [evalRhs, hv', Result.ofOption, Result.ok.injEq] at hev; subst hev
                    exact hf.insert_ok x v' fa hok
                exact eval_specStraight_stuck hb hConst hmLt hgm hStuck kS h hOut hsm hf' hJ
            | ctor ci as =>
              cases hsub : substRhs? vmap (.ctor ci as) with
              | none => simp [hsub] at hcl
              | some r' =>
                simp only [hsub, Option.map_some, Option.some.injEq] at hcl; subst hcl
                exact eval_specStraight_stuck hb hConst hmLt hgm hStuck kS h hOut hsm (hf.erase_ok x v) hJ
            | proj y ck i =>
              cases hsub : substRhs? vmap (.proj y ck i) with
              | none => simp [hsub] at hcl
              | some r' =>
                simp only [hsub, Option.map_some, Option.some.injEq] at hcl; subst hcl
                exact eval_specStraight_stuck hb hConst hmLt hgm hStuck kS h hOut hsm (hf.erase_ok x v) hJ
            | prim op as =>
              have hEmitPlain : ∀ {r' : Rhs} {od' : Src.NatSet},
                  res = .emit r' (fenv.erase x) od' →
                  eval P kS (ρ₁.insert x v) J₁ k = .stuck := by
                intro r' od' hres; subst hres
                exact eval_specStraight_stuck hb hConst hmLt hgm hStuck kS h hOut hsm (hf.erase_ok x v) hJ
              have hEmitPlainOf : ∀ (hmap : (substRhs? vmap (.prim op as)).map (fun r' => StepBindRes.emit r' (fenv.erase x) offDem) = some res),
                  eval P kS (ρ₁.insert x v) J₁ k = .stuck := by
                intro hmap
                cases hsub : substRhs? vmap (.prim op as) with
                | none => simp [hsub] at hmap
                | some r' =>
                  simp only [hsub, Option.map_some, Option.some.injEq] at hmap
                  exact hEmitPlain hmap.symm
              cases op with
              | arr aop =>
                cases aop with
                | size =>
                  cases as with
                  | cons a rest =>
                    cases rest with
                    | nil =>
                      dsimp only at hcl
                      cases hfa : factOfArg fenv a with
                      | none => simp only [hfa] at hcl; exact hEmitPlainOf hcl
                      | some fa =>
                        cases fa with
                        | arrWith gIdx =>
                          simp only [hfa] at hcl
                          split at hcl
                          · cases hcl
                          · next hNotGt =>
                            have hGLeSeen : gIdx ≤ seen := by
                              simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq] at hNotGt; omega
                            simp only [Option.some.injEq] at hcl; subst hcl
                            obtain ⟨vA, hvA, g, hg, hltM, hgeM⟩ := factOfArg_ok hf hfa
                            simp only [evalRhs, evalArgs, hvA] at hev
                            by_cases hgmEq : gIdx = m
                            · subst hgmEq
                              rw [hgm] at hg; cases hg
                              have hInitA := hgeM (Nat.le_refl _)
                              obtain ⟨aIdx, B, hgmC⟩ := hConst gm (List.mem_of_getElem? hgm)
                              rcases hStuck with ⟨v0, hv0, hNonArr⟩ | ⟨a0, o0, B0, v0, hgm0, _, _⟩
                              · rw [hv0] at hInitA; cases hInitA
                                rw [evalPrim_arrSize_nonArr P vA hNonArr] at hev; cases hev
                              · rw [hgmC] at hgm0; cases hgm0
                            · have hGLtM : gIdx < m := by omega
                              obtain ⟨c, xs, hck, rfl, hGB⟩ := hltM hGLtM
                              rw [evalPrim_arrSize_arr P c xs hck, Result.ok.injEq] at hev; subst hev
                              have hSeen'Le : (if seen == gIdx then
                                  match guards[gIdx]? with
                                  | some (.constBound _ _) => seen + 1
                                  | some (.offBound _ oIdx _) => if offDem.contains oIdx then seen + 1 else seen
                                  | none => seen
                                else seen) ≤ m := by
                                split
                                · next hEqS =>
                                  simp only [beq_iff_eq] at hEqS
                                  split
                                  · exact Nat.succ_le_of_lt (hEqS ▸ hGLtM)
                                  · split
                                    · exact Nat.succ_le_of_lt (hEqS ▸ hGLtM)
                                    · exact hsm
                                  · exact hsm
                                · exact hsm
                              exact eval_specStraight_stuck hb hConst hmLt hgm hStuck kS h hOut hSeen'Le
                                (hf.insert_ok x _ (.arrLen gIdx) ⟨g, hg, fun _ => ⟨xs.length, rfl, hGB⟩⟩) hJ
                        | _ => simp only [hfa] at hcl; exact hEmitPlainOf hcl
                    | cons _ _ => exact hEmitPlainOf hcl
                  | nil => exact hEmitPlainOf hcl
                | set | push =>
                  simp [rhsSafeBeforeGuard] at hsafeT
                | _ => exact hEmitPlainOf hcl
              | natBlt =>
                cases as with
                | cons a1 rest1 =>
                  cases rest1 with
                  | cons a2 rest2 =>
                    cases rest2 with
                    | nil =>
                      dsimp only at hcl
                      cases hfa2 : factOfArg fenv a2 with
                      | none => simp only [hfa2] at hcl; exact hEmitPlainOf hcl
                      | some fa2 =>
                        cases fa2 with
                        | arrLen gIdx =>
                          simp only [hfa2] at hcl
                          split at hcl
                          · next hcond =>
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                            simp only [Option.some.injEq] at hcl; subst hcl
                            have hGLtM : gIdx < m := by omega
                            obtain ⟨v2, hv2, g, hg, hOk2⟩ := factOfArg_ok hf hfa2
                            obtain ⟨len, rfl, hGB⟩ := hOk2 hGLtM
                            cases hfa1 : factOfArg fenv a1 with
                            | none => simp [idxLtGuard, hfa1] at hcond
                            | some fa1 =>
                              obtain ⟨v1, hv1, hOk1⟩ := factOfArg_ok hf hfa1
                              rw [hfa1] at hcond
                              obtain ⟨n1, rfl, hlt1⟩ := idxLtGuard_spec hg hGB hOk1 hcond.2
                              simp only [evalRhs, evalArgs, hv1, hv2] at hev
                              rw [evalPrim_natBlt_ok hb n1 len] at hev
                              simp only [hlt1, ↓reduceIte, Result.ok.injEq] at hev; subst hev
                              exact eval_specStraight_stuck hb hConst hmLt hgm hStuck kS h hOut hsm
                                (hf.insert_ok x _ .boolTrue (by simp [FactOk, boolVal_true_of hb])) hJ
                          · exact hEmitPlainOf hcl
                        | _ => simp only [hfa2] at hcl; exact hEmitPlainOf hcl
                    | cons _ _ => exact hEmitPlainOf hcl
                  | nil => exact hEmitPlainOf hcl
                | nil => exact hEmitPlainOf hcl
              | natAdd =>
                cases as with
                | cons a1 rest1 =>
                  cases rest1 with
                  | cons a2 rest2 =>
                    cases rest2 with
                    | nil =>
                      dsimp only at hcl
                      cases hfa1 : factOfArg fenv a1 with
                      | none => simp only [hfa1] at hcl; exact hEmitPlainOf hcl
                      | some fa1 =>
                        cases hfa2 : factOfArg fenv a2 with
                        | none => simp only [hfa1, hfa2] at hcl; exact hEmitPlainOf hcl
                        | some fa2 =>
                          simp only [hfa1, hfa2] at hcl
                          cases fa1 with
                          | litNat n1 =>
                            cases fa2 with
                            | litNat n2 =>
                              simp only [Option.some.injEq] at hcl; subst hcl
                              obtain ⟨v1, hv1, rfl⟩ := factOfArg_ok hf hfa1
                              obtain ⟨v2, hv2, rfl⟩ := factOfArg_ok hf hfa2
                              simp only [evalRhs, evalArgs, hv1, hv2, evalPrim_natAdd_ok, Result.ok.injEq] at hev; subst hev
                              exact eval_specStraight_stuck hb hConst hmLt hgm hStuck kS h hOut hsm
                                (hf.insert_ok x _ (.litNat (n1 + n2)) rfl) hJ
                            | ofParam oIdx =>
                              cases hsub : substRhs? vmap (.prim .natAdd [a1, a2]) with
                              | none => simp [hsub] at hcl
                              | some r' =>
                                simp only [hsub, Option.map_some, Option.some.injEq] at hcl; subst hcl
                                obtain ⟨v1, hv1, rfl⟩ := factOfArg_ok hf hfa1
                                obtain ⟨v2, hv2, ho2⟩ := factOfArg_ok hf hfa2
                                simp only [evalRhs, evalArgs, hv1, hv2] at hev
                                cases v2 with
                                | lit l =>
                                  cases l with
                                  | str _ => simp [primResult, natArgs, arrResult] at hev
                                  | nat p =>
                                    rw [evalPrim_natAdd_ok, Result.ok.injEq] at hev; subst hev
                                    exact eval_specStraight_stuck hb hConst hmLt hgm hStuck kS h hOut hsm
                                      (hf.insert_ok x _ (.addOff oIdx n1) ⟨p, ho2, by rw [Nat.add_comm]⟩) hJ
                                | ctor _ _ | erased => simp [primResult, natArgs, arrResult] at hev
                            | addOff _ _ | ltBound _ | arrWith _ | arrLen _ | boolTrue => exact hEmitPlainOf hcl
                          | ofParam oIdx =>
                            cases fa2 with
                            | litNat n2 =>
                              cases hsub : substRhs? vmap (.prim .natAdd [a1, a2]) with
                              | none => simp [hsub] at hcl
                              | some r' =>
                                simp only [hsub, Option.map_some, Option.some.injEq] at hcl; subst hcl
                                obtain ⟨v1, hv1, ho1⟩ := factOfArg_ok hf hfa1
                                obtain ⟨v2, hv2, rfl⟩ := factOfArg_ok hf hfa2
                                simp only [evalRhs, evalArgs, hv1, hv2] at hev
                                cases v1 with
                                | lit l =>
                                  cases l with
                                  | str _ => simp [primResult, natArgs, arrResult] at hev
                                  | nat p =>
                                    rw [evalPrim_natAdd_ok, Result.ok.injEq] at hev; subst hev
                                    exact eval_specStraight_stuck hb hConst hmLt hgm hStuck kS h hOut hsm
                                      (hf.insert_ok x _ (.addOff oIdx n2) ⟨p, ho1, rfl⟩) hJ
                                | ctor _ _ | erased => simp [primResult, natArgs, arrResult] at hev
                            | ofParam _ | addOff _ _ | ltBound _ | arrWith _ | arrLen _ | boolTrue => exact hEmitPlainOf hcl
                          | addOff _ _ | ltBound _ | arrWith _ | arrLen _ | boolTrue => exact hEmitPlainOf hcl
                    | cons _ _ => exact hEmitPlainOf hcl
                  | nil => exact hEmitPlainOf hcl
                | nil => exact hEmitPlainOf hcl
              | word w wop =>
                dsimp only at hcl
                split at hcl
                · next hU8 =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hU8
                  obtain ⟨⟨rfl, rfl⟩, _⟩ := hU8
                  cases hsub : substRhs? vmap (.prim (.word .w8 .toNat) as) with
                  | none => simp [hsub] at hcl
                  | some r' =>
                    simp only [hsub, Option.map_some, Option.some.injEq] at hcl; subst hcl
                    simp only [evalRhs] at hev
                    cases has : evalArgs ρ₁ as with
                    | none => simp [has] at hev
                    | some vs =>
                      simp only [has] at hev
                      obtain ⟨n, rfl, hlt⟩ := evalPrim_u8ToNat_bound P vs hev
                      exact eval_specStraight_stuck hb hConst hmLt hgm hStuck kS h hOut hsm
                        (hf.insert_ok x _ (.ltBound 256) ⟨n, rfl, hlt⟩) hJ
                · exact hEmitPlainOf hcl
              | _ => exact hEmitPlainOf hcl
        · rw [hst]

private theorem eval_hoistStraightFun_body {P : Program} {fid : FunId} {fd : Fun} {vs : List Val}
    (hFun : P.fun? fid = some fd) (hLen : vs.length = fd.params.length) (kTgt : Nat) :
    (eval (run P) kTgt (bindAll .leaf (fd.params.map (·.1)) vs) [] (hoistStraightFun P fd).body =
      eval (run P) kTgt (bindAll .leaf (fd.params.map (·.1)) vs) [] fd.body) ∨
    (∃ N ≤ maxUnroll,
      eval (run P) kTgt (bindAll .leaf (fd.params.map (·.1)) vs) [] (hoistStraightFun P fd).body =
        evalCall P (N + 1) fid vs ∧
      evalCall P (N + 1) fid vs ≠ .timeout) ∨
    (eval (run P) kTgt (bindAll .leaf (fd.params.map (·.1)) vs) [] (hoistStraightFun P fd).body = .stuck ∧
      ∀ kS, evalCall P (kS + 1) fid vs = .stuck) := by
  let pVars := fd.params.map (·.1)
  let ρ₀ := bindAll .leaf pVars vs
  have hLenP : vs.length = pVars.length := by simp [pVars, hLen]
  unfold hoistStraightFun
  cases hbk : boolKeys? P with
  | none => left; rfl
  | some kf =>
    obtain ⟨kT, kF⟩ := kf
    have hb := boolKeys?_spec hbk
    dsimp only
    split
    · left; rfl
    · next hCond0 =>
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hCond0
      have hdist : allDistinct pVars = true := by
        cases h1 : allDistinct pVars with
        | true => rfl
        | false => exact absurd h1 hCond0.1
      let guards := proposeStraightGuards pVars fd.body
      split
      · left; rfl
      · next hGCond =>
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hGCond
        have hGok : guardsOk pVars.length pVars.length guards = true := by
          cases h1 : guardsOk pVars.length pVars.length guards with
          | true => rfl
          | false => exact absurd h1 hGCond.2
        let initArgs := pVars.map Arg.var
        let vBase := max fd.vars (varBoundFun fd)
        cases hSp : specStraight kT guards maxStraightFuel fd.body
            (initIterEnv pVars initArgs pVars.length 0 guards).1
            (initIterEnv pVars initArgs pVars.length 0 guards).2 [] 0 .leaf vBase [] with
        | none => left; rfl
        | some r =>
          obtain ⟨binds, retArg', seen, v1⟩ := r
          dsimp only
          split
          · left; rfl
          · next hSeenNe =>
            have hSeenEq : seen = guards.length := by
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hSeenNe; exact hSeenNe
            let jSlow := max fd.joins (joinBoundCode fd.body)
            let fastCode := wrapBinds binds (.ret retArg')
            cases hWG : wrapGuards pVars kT kF (.jmp jSlow []) guards fastCode v1 with
            | mk guarded v2 =>
              dsimp only
              have hVBaseP : varBoundList pVars ≤ vBase :=
                Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
              obtain ⟨_, _, hVBaseLeV1⟩ := specStraight_acc_prefix hSp
              have hGs := guardsOk_spec hGok
              have hBoundsG : ∀ g ∈ guards, guardArrIdx g < pVars.length ∧ ∀ a o B, g = .offBound a o B → o < pVars.length := by
                intro g hm
                obtain ⟨gi, hgi⟩ := List.mem_iff_getElem?.mp hm
                exact ⟨(hGs.1 gi g hgi).1, fun a o B heq => ((hGs.1 gi g hgi).2.2 a o B heq).1⟩
              rw [eval]
              let J₁ : List JEntry := [{ id := jSlow, charged := false, env := ρ₀, params := [], body := fd.body, isRec := false }]
              have hJmpSlow : ∀ ρ', eval (run P) kTgt ρ' J₁ (.jmp jSlow []) = eval (run P) kTgt ρ₀ [] fd.body := by
                intro ρ'
                rw [eval]; simp only [evalArgs]
                cases hl : lookupJ jSlow J₁ with
                | none => simp [J₁, lookupJ] at hl
                | some p =>
                  simp only [J₁, lookupJ, ↓reduceIte, Option.some.injEq] at hl
                  subst hl; simp [bindAll, JEntry.after]
              have hWG0 := eval_wrapGuards_cases (P := run P) (pVars := pVars) (initVals := vs)
                hb.run hdist hLenP kTgt ρ₀ ρ₀ J₁ hWG
                (Nat.le_trans hVBaseP hVBaseLeV1)
                (fun ρ' => by rw [hJmpSlow ρ', hJmpSlow ρ₀])
                (EnvAgreeBelow.refl v1 ρ₀)
                (fun i p v hp hv => bindAll_get?_of_distinct hdist hLenP hp hv) hBoundsG
              rcases hWG0.2 with ⟨hAllG, ρ_f, hAgf, hEvFast⟩ | hSlow | ⟨m, gm, hmLt, hgm, hPreG, hStkG, hEvStuck⟩
              · right; left
                refine ⟨0, Nat.zero_le _, ?_⟩
                have hInitArgsSpec : initArgs.length = pVars.length ∧ varBoundArgs initArgs ≤ vBase := by
                  have hL : initArgs.length = pVars.length := by simp [initArgs]
                  have hBnd : varBoundArgs initArgs ≤ vBase := by
                    have hGen : ∀ l, varBoundList l ≤ vBase → varBoundArgs (l.map Arg.var) ≤ vBase := by
                      intro l; induction l with
                      | nil => intro _; exact Nat.zero_le _
                      | cons p ps ih =>
                        intro hle; simp only [varBoundList, Nat.max_le] at hle
                        simp only [List.map_cons, varBoundArgs, varBoundArg, Nat.max_le]
                        exact ⟨hle.1, ih hle.2⟩
                    exact hGen pVars hVBaseP
                  exact ⟨hL, hBnd⟩
                have hEvInitArgs : evalArgs ρ_f initArgs = some vs := by
                  have hGen : ∀ (k : Nat), k ≤ pVars.length →
                      evalArgs ρ_f ((pVars.drop k).map Arg.var) = some (vs.drop k) := by
                    intro k hk
                    have hInd : ∀ d, d + k = pVars.length →
                        evalArgs ρ_f ((pVars.drop k).map Arg.var) = some (vs.drop k) := by
                      intro d; induction d generalizing k with
                      | zero =>
                        intro hd; have hkEq : k = pVars.length := by omega
                        rw [hkEq, List.drop_of_length_le (Nat.le_refl _), List.drop_of_length_le (by omega)]; rfl
                      | succ d' ih =>
                        intro hd; have hkLt : k < pVars.length := by omega
                        have hkLtV : k < vs.length := hLenP.symm ▸ hkLt
                        rw [List.drop_eq_getElem_cons hkLt, List.drop_eq_getElem_cons hkLtV,
                            List.map_cons, evalArgs, ih (k + 1) (by omega) (by omega)]
                        have hpK : pVars[k]? = some pVars[k] := getElem?_pos pVars k hkLt
                        have hvK : vs[k]? = some vs[k] := getElem?_pos vs k hkLtV
                        have hpLt : pVars[k] < v1 := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (varBoundList_get?_lt hpK) hVBaseP) hVBaseLeV1
                        simp only [Arg.eval, ← hAgf _ hpLt, ρ₀, bindAll_get?_of_distinct hdist hLenP hpK hvK]
                    exact hInd (pVars.length - k) (by omega)
                  simpa [initArgs] using hGen 0 (Nat.zero_le _)
                have hVm := initIterEnv_vmap_ok (iIdx := pVars.length) (iter := 0) (guards := guards)
                  hdist hInitArgsSpec.1 hInitArgsSpec.2 hEvInitArgs
                have hFm := initIterEnv_fenv_ok (P := P) (curArgs := initArgs) (initVals := vs)
                  (iIdx := pVars.length) (iter := 0) (m := guards.length) hdist hLenP hGok
                  (fun hlt => absurd hlt (Nat.lt_irrefl _))
                  (fun i hi g hg => hAllG i hi g hg)
                  (fun i g hge hg => absurd (List.getElem?_eq_some_iff.mp hg).1 (Nat.not_lt.mpr hge))
                  (fun _ _ _ _ _ => rfl)
                have hFast := eval_specStraight_fast hb 0 kTgt hSp hVm hFm .nil (AccOk.nil P ρ_f)
                have hNc := specStraight_no_call hSp (fun _ hm => nomatch hm)
                have hRunEq : eval (run P) kTgt ρ_f J₁ fastCode = eval P kTgt ρ_f [] fastCode := by
                  have hGen : ∀ (bs : List (Var × Rhs)) (ρ : Env),
                      (∀ xr ∈ bs, ∀ g as, xr.2 ≠ .call g as) →
                      eval (run P) kTgt ρ J₁ (wrapBinds bs (.ret retArg')) =
                        eval P kTgt ρ [] (wrapBinds bs (.ret retArg')) := by
                    intro bs; induction bs with
                    | nil => intro ρ _; simp [wrapBinds, eval]
                    | cons xr rest ih =>
                      intro ρ hncB
                      have h0 := hncB xr (List.mem_cons_self ..)
                      simp only [wrapBinds]
                      rw [eval_bind_nonCall h0, eval_bind_nonCall h0, evalRhs_run]
                      cases evalRhs P ρ xr.2 with
                      | ok v => exact ih (ρ.insert xr.1 v) fun q hm => hncB q (List.mem_cons_of_mem _ hm)
                      | timeout | resource _ | trap | stuck => rfl
                  exact hGen binds ρ_f hNc
                have hNeTo : eval P kTgt ρ_f [] fastCode ≠ .timeout :=
                  eval_wrapBinds_ne_timeout binds (.ret retArg') kTgt ρ_f hNc (by
                    intro ρ' h; simp only [eval] at h
                    cases hret : retArg'.eval ρ' <;> simp [hret, Result.ofOption] at h)
                rw [hEvFast, hRunEq, ← hFast, evalCall, hFun]
                simp only [hLen, ↓reduceIte]
                exact ⟨rfl, hFast.symm ▸ hNeTo⟩
              · left; rw [hSlow, hJmpSlow]
              · right; right
                refine ⟨hEvStuck, fun kS => ?_⟩
                rw [evalCall, hFun]; simp only [hLen, ↓reduceIte]
                have hFm0 := initIterEnv_fenv_ok (P := P) (curArgs := initArgs) (initVals := vs)
                  (iIdx := pVars.length) (iter := 0) (m := m) hdist hLenP hGok
                  (fun hlt => absurd hlt (Nat.lt_irrefl _))
                  (fun i hi g hg => hPreG i hi g hg)
                  (fun _ _ _ _ => rfl)
                  (fun _ _ _ _ _ => rfl)
                exact eval_specStraight_stuck hb (proposeStraightGuards_constOnly pVars fd.body)
                  hmLt hgm hStkG kS hSp hSeenEq (Nat.zero_le m) hFm0 .nil

/-! ## Exact body comparison for `unrollFun` (one call step) -/

private theorem unrollIters_nextV_le {f : FunId} {pVars : List Var} {iIdx : Nat} {kT : Key.CtorKey}
    {guards : List ArrGuard} {sf : Nat} {stepBody : Code} {retArg : Arg} :
    ∀ {r0 it0 nv0 nvOut0 : Nat} {ca0 : List Arg} {fc0 : Code},
      unrollIters f pVars iIdx kT guards sf stepBody retArg r0 it0 ca0 nv0 = some (fc0, nvOut0) →
      nv0 ≤ nvOut0
  | 0, _, nv0, nvOut0, ca0, _, hu => by
    unfold unrollIters at hu; dsimp only at hu
    split at hu
    · simp only [Option.some.injEq, Prod.mk.injEq] at hu; exact hu.2 ▸ Nat.le_refl _
    · cases hu
  | r1 + 1, it0, nv0, nvOut0, ca0, _, hu => by
    unfold unrollIters at hu; dsimp only at hu
    split at hu
    · cases hu
    · next _ _ _ _ hs0 =>
      split at hu
      · cases hu
      · split at hu
        · cases hu
        · next _ _ ht0 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hu
          obtain ⟨_, _, hle0⟩ := specStep_acc_prefix hs0
          exact hu.2 ▸ Nat.le_trans hle0 (unrollIters_nextV_le ht0)

private theorem wrapGuards_nextV_le {pVars : List Var} {kT kF : Key.CtorKey} {sc : Code} :
    ∀ {gs : List ArrGuard} {fc gd : Code} {nv nvOut : Nat},
      wrapGuards pVars kT kF sc gs fc nv = (gd, nvOut) → nv ≤ nvOut := by
  have hSnd : ∀ (gs : List ArrGuard) (fc : Code) (nv : Nat),
      nv ≤ (wrapGuards pVars kT kF sc gs fc nv).2 := by
    intro gs; induction gs with
    | nil => intro _ _; exact Nat.le_refl _
    | cons g r ih =>
      intro fc nv
      have h1 := ih fc nv
      cases g with
      | constBound a B => simp only [wrapGuards]; split <;> dsimp only <;> omega
      | offBound a o B => simp only [wrapGuards]; split <;> dsimp only <;> omega
  intro gs fc gd nv nvOut hw
  have h := hSnd gs fc nv
  rw [hw] at h; exact h

private theorem unrollIters_eval_run {P : Program} {f : FunId} {pVars : List Var} {iIdx : Nat}
    {kT : Key.CtorKey} {guards : List ArrGuard} {sf : Nat} {stepBody : Code} {retArg : Arg} (kTgt : Nat) :
    ∀ {r0 it0 nv0 nvOut0 : Nat} {ca0 : List Arg} {fc0 : Code} (ρ : Env) (J : List JEntry),
      unrollIters f pVars iIdx kT guards sf stepBody retArg r0 it0 ca0 nv0 = some (fc0, nvOut0) →
      eval (run P) kTgt ρ J fc0 = eval P kTgt ρ [] fc0
  | 0, _, nv0, nvOut0, ca0, _, ρ, J, hu => by
    unfold unrollIters at hu; dsimp only at hu
    split at hu
    · simp only [Option.some.injEq, Prod.mk.injEq] at hu
      rw [← hu.1]; simp only [eval]
    · cases hu
  | r1 + 1, it0, nv0, nvOut0, ca0, _, ρ, J, hu => by
    unfold unrollIters at hu; dsimp only at hu
    split at hu
    · cases hu
    · next bs0 _ _ _ hs0 =>
      split at hu
      · cases hu
      · split at hu
        · cases hu
        · next tc0 _ ht0 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hu
          rw [← hu.1]
          have hnc0 := (specStep_no_call hs0 (fun _ h => nomatch h)).1
          have hWrapEq : ∀ (bs : List (Var × Rhs)) (ρ' : Env),
              (∀ xr ∈ bs, ∀ g as, xr.2 ≠ .call g as) →
              eval (run P) kTgt ρ' J (wrapBinds bs tc0) = eval P kTgt ρ' [] (wrapBinds bs tc0) := by
            intro bs; induction bs with
            | nil => intro ρ' _; exact unrollIters_eval_run kTgt ρ' J ht0
            | cons xr rbs ihb =>
              obtain ⟨x0, r0'⟩ := xr; intro ρ' hncb
              simp only [wrapBinds]
              have h0 := hncb (x0, r0') (List.mem_cons_self ..)
              rw [eval_bind_nonCall h0, eval_bind_nonCall h0, evalRhs_run]
              cases evalRhs P ρ' r0' with
              | ok v => exact ihb _ (fun y hm => hncb y (List.mem_cons_of_mem _ hm))
              | timeout | resource _ | trap | stuck => rfl
          exact hWrapEq bs0 ρ hnc0

private theorem eval_unrollFun_body {P : Program} {fid : FunId} {fd : Fun} {vs : List Val}
    (hFun : P.fun? fid = some fd) (hLen : vs.length = fd.params.length) (kTgt : Nat) :
    (eval (run P) kTgt (bindAll .leaf (fd.params.map (·.1)) vs) [] (unrollFun P fid fd).body =
      eval (run P) kTgt (bindAll .leaf (fd.params.map (·.1)) vs) [] fd.body) ∨
    (∃ N ≤ maxUnroll,
      eval (run P) kTgt (bindAll .leaf (fd.params.map (·.1)) vs) [] (unrollFun P fid fd).body =
        evalCall P (N + 1) fid vs ∧
      evalCall P (N + 1) fid vs ≠ .timeout) ∨
    (eval (run P) kTgt (bindAll .leaf (fd.params.map (·.1)) vs) [] (unrollFun P fid fd).body = .stuck ∧
      ∀ kS, evalCall P (kS + 1) fid vs = .stuck) := by
  let pVars := fd.params.map (·.1)
  let ρ₀ := bindAll .leaf pVars vs
  have hLenP : vs.length = pVars.length := by simp [pVars, hLen]
  change (eval (run P) kTgt ρ₀ [] (unrollFun P fid fd).body = eval (run P) kTgt ρ₀ [] fd.body) ∨
    (∃ N ≤ maxUnroll, eval (run P) kTgt ρ₀ [] (unrollFun P fid fd).body = evalCall P (N + 1) fid vs ∧
      evalCall P (N + 1) fid vs ≠ .timeout) ∨
    (eval (run P) kTgt ρ₀ [] (unrollFun P fid fd).body = .stuck ∧ ∀ kS, evalCall P (kS + 1) fid vs = .stuck)
  unfold unrollFun
  cases hbk : boolKeys? P with
  | none => left; rfl
  | some kf =>
    obtain ⟨kT, kF⟩ := kf
    have hb := boolKeys?_spec hbk
    dsimp only
    cases hdist : allDistinct pVars with
    | false => left; simp
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hmh : matchLoopHeader fd.body with
      | none => exact eval_hoistStraightFun_body hFun hLen kTgt
      | some hdr =>
        obtain ⟨vc, pi, N, alts⟩ := hdr
        have hB := matchLoopHeader_spec hmh
        dsimp only
        split
        · left; rfl
        · next hcond =>
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcond
          obtain ⟨⟨hVcNot, hNge2⟩, hNle⟩ := hcond
          have hVcF : pVars.contains vc = false := by
            cases hc : pVars.contains vc with
            | false => rfl
            | true => exact absurd hc hVcNot
          cases hIdx : indexOfVar pi pVars 0 with
          | none => left; rfl
          | some iIdx =>
            obtain ⟨_, hPi⟩ := indexOfVar_spec hIdx
            simp only [Nat.sub_zero] at hPi
            cases hAF : findAlt kF alts none with
            | none => left; rfl
            | some cF =>
              cases cF with
              | ret retArg =>
                cases hAT : findAlt kT alts none with
                | none => left; rfl
                | some stepBody =>
                  dsimp only
                  split
                  · left; rfl
                  · let guards := proposeGuards pVars iIdx N stepBody
                    cases hGok : guardsOk pVars.length iIdx guards with
                    | false => left; simp
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      let initArgs := (pVars.zipIdx).map fun (v, idx) =>
                        if idx == iIdx then Arg.lit (.nat 0) else Arg.var v
                      let vBase := max fd.vars (varBoundFun fd)
                      cases hUnr : unrollIters fid pVars iIdx kT guards maxSpecFuel stepBody retArg N 0 initArgs vBase with
                      | none => left; rfl
                      | some pU =>
                        obtain ⟨fastCode, v1⟩ := pU
                        let jSlow := max fd.joins (joinBoundCode fd.body)
                        cases hOpt : optEmptyPushCode pVars kT kF jSlow fastCode v1 with
                        | mk fastCode1 v1' =>
                          cases hWG : wrapGuards pVars kT kF (.jmp jSlow []) guards fastCode1 v1' with
                          | mk guarded v2 =>
                            dsimp only
                            rw [show optEmptyPushCode (fd.params.map (·.1)) kT kF jSlow fastCode v1 = (fastCode1, v1') from hOpt]
                            dsimp only
                            rw [show wrapGuards (fd.params.map (·.1)) kT kF (.jmp jSlow []) (proposeGuards (fd.params.map (·.1)) iIdx N stepBody) fastCode1 v1' = (guarded, v2) from hWG]
                            dsimp only
                            have hVBaseP : varBoundList pVars ≤ vBase :=
                              Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
                            have hInitArgsSpec : initArgs.length = pVars.length ∧ varBoundArgs initArgs ≤ vBase := by
                              have hL : initArgs.length = pVars.length := by simp [initArgs]
                              have hBnd : varBoundArgs initArgs ≤ vBase := by
                                have hGen : ∀ (l : List (Var × Nat)),
                                    (∀ v idx, (v, idx) ∈ l → v < vBase) →
                                    varBoundArgs (l.map fun (v, idx) => if idx == iIdx then Arg.lit (.nat 0) else Arg.var v) ≤ vBase := by
                                  intro l; induction l with
                                  | nil => intro _; exact Nat.zero_le _
                                  | cons pair rest ih =>
                                    obtain ⟨v, idx⟩ := pair; intro hmem
                                    simp only [List.map_cons, varBoundArgs, Nat.max_le]
                                    refine ⟨?_, ih (fun q j hq => hmem q j (List.mem_cons_of_mem _ hq))⟩
                                    split
                                    · exact Nat.zero_le _
                                    · exact hmem v idx (List.mem_cons_self ..)
                                refine hGen (pVars.zipIdx) fun v idx hmem => ?_
                                obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
                                rw [List.getElem?_zipIdx] at hk
                                cases hpk : pVars[k]? with
                                | none => simp [hpk] at hk
                                | some pk =>
                                  simp only [hpk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
                                  obtain ⟨rfl, _⟩ := hk
                                  exact Nat.lt_of_lt_of_le (varBoundList_get?_lt hpk) hVBaseP
                              exact ⟨hL, hBnd⟩
                            have hPiLt : iIdx < pVars.length := (List.getElem?_eq_some_iff.mp hPi).1
                            have hPiVal : ∃ vPi, vs[iIdx]? = some vPi := ⟨vs[iIdx], getElem?_pos vs iIdx (by omega)⟩
                            rcases hPiVal with ⟨vPi, hvPi⟩
                            have hPiρ : ρ₀.get? pi = some vPi :=
                              bindAll_get?_of_distinct hdist hLenP hPi hvPi
                            -- Unfold outer non-recursive `.jp jSlow [] false fd.body (...)`
                            rw [eval]
                            let J₁ : List JEntry := [{ id := jSlow, charged := false, env := ρ₀, params := [], body := fd.body, isRec := false }]
                            have hJmpSlow : ∀ ρ', eval (run P) kTgt ρ' J₁ (.jmp jSlow []) = eval (run P) kTgt ρ₀ [] fd.body := by
                              intro ρ'
                              rw [eval]; simp only [evalArgs]
                              cases hl : lookupJ jSlow J₁ with
                              | none => simp [J₁, lookupJ] at hl
                              | some p =>
                                simp only [J₁, lookupJ, ↓reduceIte, Option.some.injEq] at hl
                                subst hl
                                simp [bindAll, JEntry.after]
                            -- Evaluate outermost `natBeq pi 0`
                            rw [eval_bind_nonCall (by intro _ _ h; cases h)]
                            rw [evalRhs_run]
                            simp only [evalRhs, evalArgs, Arg.eval, hPiρ]
                            by_cases hPiNat : ∃ n, vPi = .lit (.nat n)
                            · rcases hPiNat with ⟨n, rfl⟩
                              rw [evalPrim_natBeq_ok hb n 0]; dsimp only
                              by_cases hn0 : n = 0
                              · subst hn0
                                simp only [↓reduceIte]
                                rw [eval, nm_get?_insert_self]
                                simp only [Val.asCtor, hb.hCiTKey]
                                rw [evalAlts]; simp only [↓reduceIte]
                                have hVBaseLeV1 : vBase ≤ v1 := unrollIters_nextV_le hUnr
                                have hV1LeV1' : v1 ≤ v1' := optEmptyPushCode_nextV_le hOpt
                                have hV1'LeV2 : v1' ≤ v2 := wrapGuards_nextV_le hWG
                                have hGs := guardsOk_spec hGok
                                have hBoundsG : ∀ g ∈ guards, guardArrIdx g < pVars.length ∧ ∀ a o B, g = .offBound a o B → o < pVars.length := by
                                  intro g hm
                                  obtain ⟨gi, hgi⟩ := List.mem_iff_getElem?.mp hm
                                  exact ⟨(hGs.1 gi g hgi).1, fun a o B heq => ((hGs.1 gi g hgi).2.2 a o B heq).1⟩
                                have hWG0 := eval_wrapGuards_cases (P := run P) (pVars := pVars) (initVals := vs)
                                  hb.run hdist hLenP kTgt ρ₀ (ρ₀.insert v2 (.ctor hb.ciT [])) J₁ hWG
                                  (Nat.le_trans hVBaseP (Nat.le_trans hVBaseLeV1 hV1LeV1'))
                                  (fun ρ' => by rw [hJmpSlow ρ', hJmpSlow ρ₀])
                                  ((EnvAgreeBelow.refl v1' ρ₀).insert_above hV1'LeV2 _)
                                  (fun i p v hp hv => bindAll_get?_of_distinct hdist hLenP hp hv) hBoundsG
                                rcases hWG0.2 with ⟨hAllG, ρ_f, hAgf, hEvFast⟩ | hSlow | ⟨m, gm, hmLt, hgm, hPreG, hStkG, hEvStuck⟩
                                · have hPVarsF : ∀ x, pVars.contains x = true → (ρ_f.get? x).isSome = true := by
                                    intro x hx
                                    have hmem := List.contains_iff_mem.mp hx
                                    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
                                    have hlt := (List.getElem?_eq_some_iff.mp hk).1
                                    have hvk : vs[k]? = some vs[k] := getElem?_pos vs k (by omega)
                                    have hxLt : x < v1' :=
                                      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (varBoundList_get?_lt hk) hVBaseP)
                                        (Nat.le_trans hVBaseLeV1 hV1LeV1')
                                    rw [← hAgf x hxLt, bindAll_get?_of_distinct hdist hLenP hk hvk]; rfl
                                  rcases eval_optEmptyPushCode hb.run hJmpSlow hPVarsF hOpt with hEqFast | hEqSlow
                                  · right; left
                                    refine ⟨N, Nat.le_of_not_lt hNle, ?_⟩
                                    have hEvInitArgs : evalArgs ρ_f initArgs = some vs := by
                                      have hGen : ∀ (k : Nat), k ≤ pVars.length →
                                          evalArgs ρ_f ((pVars.zipIdx).drop k |>.map fun (v, idx) =>
                                            if idx == iIdx then Arg.lit (.nat 0) else Arg.var v) = some (vs.drop k) := by
                                        intro k hk
                                        have hInd : ∀ d, d + k = pVars.length →
                                            evalArgs ρ_f ((pVars.zipIdx).drop k |>.map fun (v, idx) =>
                                              if idx == iIdx then Arg.lit (.nat 0) else Arg.var v) = some (vs.drop k) := by
                                          intro d; induction d generalizing k with
                                          | zero =>
                                            intro hd
                                            have hkEq : k = pVars.length := by omega
                                            rw [hkEq, List.drop_of_length_le (by simp), List.drop_of_length_le (by omega)]; rfl
                                          | succ d' ih =>
                                            intro hd
                                            have hkLt : k < pVars.length := by omega
                                            have hDropZ : (pVars.zipIdx).drop k = (pVars[k], k) :: (pVars.zipIdx).drop (k + 1) := by
                                              rw [List.drop_eq_getElem_cons (by simp; omega)]
                                              simp [List.getElem_zipIdx]
                                            have hDropV : vs.drop k = vs[k] :: vs.drop (k + 1) :=
                                              List.drop_eq_getElem_cons (by omega)
                                            rw [hDropZ, hDropV, List.map_cons, evalArgs, ih (k + 1) (by omega) (by omega)]
                                            have hpK : pVars[k]? = some pVars[k] := getElem?_pos pVars k hkLt
                                            have hvK : vs[k]? = some vs[k] := getElem?_pos vs k (by omega)
                                            by_cases hkI : k = iIdx
                                            · subst hkI; simp only [beq_self_eq_true, ↓reduceIte, Arg.eval]
                                              rw [hvPi] at hvK
                                              have hEqV : vs[k] = .lit (.nat 0) := Option.some.inj hvK.symm
                                              rw [hEqV]
                                            · have hbk : (k == iIdx) = false := beq_eq_false_iff_ne.mpr hkI
                                              simp only [hbk, Bool.false_eq_true, ↓reduceIte, Arg.eval]
                                              have hpLt : pVars[k] < v1' :=
                                                Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (varBoundList_get?_lt hpK) hVBaseP)
                                                  (Nat.le_trans hVBaseLeV1 hV1LeV1')
                                              rw [← hAgf _ hpLt, bindAll_get?_of_distinct hdist hLenP hpK hvK]
                                        exact hInd (pVars.length - k) (by omega)
                                      simpa [initArgs] using hGen 0 (Nat.zero_le _)
                                    have hFast := unrollIters_fast hb hFun hB hdist hVcF hPi hAF hAT hGok kTgt
                                      (Nat.zero_add N) hUnr hInitArgsSpec.1 hInitArgsSpec.2 hEvInitArgs hvPi
                                      (fun i hi g hg => hAllG i hi g hg)
                                      (fun _ _ _ _ _ => rfl)
                                    rw [hEvFast, hEqFast, unrollIters_eval_run kTgt ρ_f J₁ hUnr, ← hFast.2.1]
                                    exact ⟨rfl, hFast.2.1.symm ▸ hFast.2.2⟩
                                  · left; rw [hEvFast, hEqSlow]
                                · left; rw [hSlow, hJmpSlow]
                                · right; right
                                  refine ⟨hEvStuck, fun kS => ?_⟩
                                  have hNpos : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
                                  rcases hNpos with ⟨N', rfl⟩
                                  generalize maxSpecFuel = sf at hUnr
                                  unfold unrollIters at hUnr; dsimp only at hUnr
                                  split at hUnr
                                  · cases hUnr
                                  · next _ _ seenOut0 _ hsp0 =>
                                    split at hUnr
                                    · cases hUnr
                                    · next hSeenEq =>
                                      simp only [beq_self_eq_true, Bool.true_and, bne_iff_ne, ne_eq, Decidable.not_not] at hSeenEq
                                      rw [evalCall, hFun]; simp only [hLen, ↓reduceIte, hB]
                                      rw [eval_bind_nonCall (by intro _ _ h; cases h)]
                                      simp only [evalRhs, evalArgs, Arg.eval]
                                      rw [show (bindAll .leaf (fd.params.map (·.1)) vs).get? pi = some (.lit (.nat 0)) from hPiρ]
                                      dsimp only
                                      rw [evalPrim_natBlt_ok hb 0 (N' + 1)]
                                      simp only [Nat.zero_lt_succ, ↓reduceIte]
                                      rw [eval, nm_get?_insert_self]
                                      simp only [Val.asCtor, hb.hCiTKey]
                                      rw [eval_findAlt hAT]
                                      have hFm0 := (initIterEnv_fenv_ok (P := P) (curArgs := initArgs) (initVals := vs) (m := m)
                                        hdist hLenP hGok (fun _ => hvPi)
                                        (fun i hi g hg => hPreG i hi g hg)
                                        (fun _ _ _ _ => rfl)
                                        (fun _ _ _ _ _ => rfl)).insert_unused_left
                                        (initIterEnv_fenv_not_mem hVcF) (.ctor hb.ciT [])
                                      exact eval_specStep_stuck hb hmLt hgm hStkG kS hsp0 hSeenEq
                                        (Nat.zero_le m) (fun _ h => by simp [Src.NatMap.contains, Src.NatMap.get?] at h) hFm0 .nil
                              · simp only [hn0, ↓reduceIte]
                                rw [eval, nm_get?_insert_self]
                                simp only [Val.asCtor, hb.hCiFKey]
                                rw [evalAlts]; simp only [hb.hNe, ↓reduceIte]
                                rw [evalAlts]; simp only [↓reduceIte]
                                left
                                exact hJmpSlow _
                            · have hNonNat : ∀ n, vPi ≠ .lit (.nat n) := fun n heq => hPiNat ⟨n, heq⟩
                              rw [evalPrim_natBin_nonNat P (p := .natBeq) rfl (Or.inl hNonNat)]
                              right; right
                              refine ⟨rfl, fun kS => ?_⟩
                              rw [evalCall, hFun]; simp only [hLen, ↓reduceIte, hB]
                              rw [eval_bind_nonCall (by intro _ _ h; cases h)]
                              simp only [evalRhs, evalArgs, Arg.eval]
                              rw [show (bindAll .leaf (fd.params.map (·.1)) vs).get? pi = some vPi from hPiρ]
                              dsimp only
                              rw [evalPrim_natBin_nonNat P (p := .natBlt) rfl (Or.inl hNonNat)]
              | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | case _ _ _ | tcall _ _ | trap => left; rfl

/-! ## Backward (`Agrees`) and forward (`Fwd`) whole-program simulation -/

private def Agrees (r₁ r₂ : Result Val) : Prop :=
  r₂ ≠ .timeout → r₁ = r₂

private theorem Agrees.refl (r : Result Val) : Agrees r r := fun _ => rfl
private theorem Agrees.of_timeout {r₁ : Result Val} : Agrees r₁ .timeout := fun h => absurd rfl h

private theorem eval_backward_step {P : Program} (k₂ : Nat)
    (hCall : ∀ g vs, Agrees (evalCall P (clockMap k₂) g vs) (evalCall (run P) k₂ g vs))
    (hSmall : ∀ k', k' + 1 = k₂ → ∀ c ρ J,
      Agrees (eval P (clockMap k') ρ J c) (eval (run P) k' ρ J c)) :
    ∀ m (c : Code) (ρ : Env) (J : List JEntry),
      c.size + jweight J ≤ m →
      Agrees (eval P (clockMap k₂) ρ J c) (eval (run P) k₂ ρ J c) := by
  intro m; induction m with
  | zero => intro c _ _ hm; have := c.size_pos; omega
  | succ m ih =>
    intro c ρ J hm
    cases c with
    | bind x r k =>
      cases r with
      | call g as =>
        simp only [eval]
        cases evalArgs ρ as with
        | none => exact Agrees.refl .stuck
        | some vs =>
          dsimp only
          cases h2 : evalCall (run P) k₂ g vs with
          | timeout => exact Agrees.of_timeout
          | ok v =>
            have h1 := hCall g vs (by rw [h2]; simp); rw [h1, h2]
            exact ih k (ρ.insert x v) J (by simp [Code.size] at hm; omega)
          | resource e =>
            have h1 := hCall g vs (by rw [h2]; simp); rw [h1, h2]; exact Agrees.refl _
          | trap =>
            have h1 := hCall g vs (by rw [h2]; simp); rw [h1, h2]; exact Agrees.refl _
          | stuck =>
            have h1 := hCall g vs (by rw [h2]; simp); rw [h1, h2]; exact Agrees.refl _
      | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
        rw [eval_bind_nonCall (by intro _ _ h; cases h), eval_bind_nonCall (by intro _ _ h; cases h), evalRhs_run]
        cases evalRhs P ρ _ with
        | ok v => exact ih k (ρ.insert x v) J (by simp [Code.size] at hm; omega)
        | timeout | resource _ | trap | stuck => exact Agrees.refl _
    | jp j ps rec b k =>
      simp only [eval]
      exact ih k ρ _ (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega)
    | jmp j as =>
      simp only [eval]
      cases hl : lookupJ j J with
      | none => exact Agrees.refl .stuck
      | some p =>
        obtain ⟨e, rest⟩ := p
        cases evalArgs ρ as with
        | none => exact Agrees.refl .stuck
        | some vs =>
          dsimp only
          by_cases hlen : vs.length = e.params.length
          · simp only [hlen, ↓reduceIte]
            cases hch : e.charged with
            | false =>
              have hw := lookupJ_weight j hl
              have hwa : jweight (e.after rest) = jweight rest := e.jweight_after rest
              simp only [Bool.false_eq_true]
              exact ih e.body (bindAll e.env e.params vs) (e.after rest)
                (by simp [Code.size, JEntry.weight, hch] at hm hw ⊢; omega)
            | true =>
              cases k₂ with
              | zero => exact Agrees.of_timeout
              | succ k0 =>
                have hclk : clockMap (k0 + 1) = (clockMap (k0 + 1) - 1) + 1 := by unfold clockMap maxUnroll; omega
                rw [hclk]
                intro hne
                have h1 := hSmall k0 rfl e.body (bindAll e.env e.params vs) (e.after rest) hne
                have hmono := Fir.eval_mono P (bindAll e.env e.params vs) (e.after rest) e.body
                  (show clockMap k0 ≤ clockMap (k0 + 1) - 1 by unfold clockMap maxUnroll; omega)
                  (by dsimp only; rw [h1]; exact hne)
                exact hmono.trans h1
          · simp only [hlen, ↓reduceIte]; exact Agrees.refl .stuck
    | case s alts d =>
      simp only [eval, run_known]
      cases ρ.get? s with
      | none => exact Agrees.refl .stuck
      | some v =>
        dsimp only
        cases v.asCtor P.known with
        | none => exact Agrees.refl .stuck
        | some kv =>
          obtain ⟨key, _⟩ := kv; dsimp only
          have hA : ∀ (as' : List Alt), Code.altsSize as' + Code.optSize d + jweight J ≤ m →
              Agrees (evalAlts P (clockMap k₂) ρ J key as' d) (evalAlts (run P) k₂ ρ J key as' d) := by
            intro as'; induction as' with
            | nil =>
              intro hsz
              cases d with
              | none => rw [evalAlts, evalAlts]; exact Agrees.refl .stuck
              | some dc => rw [evalAlts, evalAlts]; exact ih dc ρ J (by simp [Code.optSize] at hsz; omega)
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro hsz; rw [evalAlts, evalAlts]
                by_cases hEq : ak = key
                · simp only [hEq, ↓reduceIte]
                  exact ih ab ρ J (by simp [Code.altsSize] at hsz; omega)
                · simp only [hEq, ↓reduceIte]
                  exact ihA (by simp [Code.altsSize] at hsz; omega)
          exact hA alts (by simp [Code.size] at hm; omega)
    | ret a => simp only [eval]; exact Agrees.refl _
    | tcall g as =>
      simp only [eval]
      cases evalArgs ρ as with
      | none => exact Agrees.refl .stuck
      | some vs => exact hCall g vs
    | trap => simp only [eval]; exact Agrees.refl .trap

private theorem eval_backward_all (P : Program) :
    ∀ k₂ : Nat,
      (∀ g vs, Agrees (evalCall P (clockMap k₂) g vs) (evalCall (run P) k₂ g vs)) ∧
      (∀ c ρ J, Agrees (eval P (clockMap k₂) ρ J c) (eval (run P) k₂ ρ J c)) := by
  intro k₂; induction k₂ with
  | zero =>
    have hCall0 : ∀ g vs, Agrees (evalCall P (clockMap 0) g vs) (evalCall (run P) 0 g vs) := by
      intro g vs; rw [evalCall, evalCall, run_fun?]
      cases P.fun? g with
      | none => exact Agrees.refl .stuck
      | some fd =>
        simp only [Option.map_some, unrollFun_params]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]; exact Agrees.of_timeout
        · simp only [hlen, ↓reduceIte]; exact Agrees.refl .stuck
    exact ⟨hCall0, fun c ρ J => eval_backward_step 0 hCall0 (fun _ h => nomatch h) (c.size + jweight J) c ρ J (Nat.le_refl _)⟩
  | succ k0 ih =>
    have hCallS : ∀ g vs, Agrees (evalCall P (clockMap (k0 + 1)) g vs) (evalCall (run P) (k0 + 1) g vs) := by
      intro g vs
      conv => arg 2; rw [evalCall, run_fun?]
      cases hfg : P.fun? g with
      | none =>
        rw [evalCall, hfg]; exact Agrees.refl .stuck
      | some fd =>
        simp only [Option.map_some, unrollFun_params]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          rcases eval_unrollFun_body hfg hlen k0 with hSame | ⟨N, hNle, hFastEq, hFastNt⟩ | ⟨hStk2, hStk1⟩
          · rw [hSame]
            have hclk : clockMap (k0 + 1) = (clockMap (k0 + 1) - 1) + 1 := by simp [clockMap, maxUnroll]
            rw [hclk, evalCall, hfg]; simp only [hlen, ↓reduceIte]
            intro hne
            have h1 := ih.2 fd.body (bindAll .leaf (fd.params.map (·.1)) vs) [] hne
            have hmono := Fir.eval_mono P (bindAll .leaf (fd.params.map (·.1)) vs) [] fd.body
              (show clockMap k0 ≤ clockMap (k0 + 1) - 1 by simp [clockMap, maxUnroll]; omega)
              (by dsimp only; rw [h1]; exact hne)
            exact hmono.trans h1
          · rw [hFastEq]
            intro _
            exact Fir.evalCall_mono P g vs (show N + 1 ≤ clockMap (k0 + 1) by simp [clockMap, maxUnroll] at *; omega) hFastNt
          · rw [hStk2]
            intro _
            have hclk : clockMap (k0 + 1) = (clockMap (k0 + 1) - 1) + 1 := by simp [clockMap, maxUnroll]
            rw [hclk]; exact hStk1 _
        · rw [evalCall, hfg]; simp only [hlen, ↓reduceIte]; exact Agrees.refl .stuck
    exact ⟨hCallS, fun c ρ J =>
      eval_backward_step (k0 + 1) hCallS (fun k' hk => by cases hk; exact ih.2) (c.size + jweight J) c ρ J (Nat.le_refl _)⟩

private def Fwd (r₁ : Result Val) (f₂ : Nat → Result Val) : Prop :=
  r₁ ≠ .timeout → ∃ k, f₂ k = r₁

private theorem Fwd.refl {r : Result Val} : Fwd r (fun _ => r) := fun _ => ⟨0, rfl⟩

private theorem Fwd.bind_mono {a₁ : Result Val} {fa₂ : Nat → Result Val}
    {b₁ : Val → Result Val} {fb₂ : Val → Nat → Result Val}
    (hmA : ∀ {a b}, a ≤ b → fa₂ a ≠ .timeout → fa₂ b = fa₂ a)
    (hmB : ∀ v {a b}, a ≤ b → fb₂ v a ≠ .timeout → fb₂ v b = fb₂ v a)
    (ha : Fwd a₁ fa₂) (hb : ∀ v, Fwd (b₁ v) (fb₂ v)) :
    Fwd (a₁.bind b₁) (fun k => (fa₂ k).bind fun v => fb₂ v k) := by
  intro hne
  cases a₁ with
  | timeout => exact absurd rfl hne
  | ok v =>
    simp only [Result.bind_ok] at hne
    rcases ha (by simp) with ⟨k1, hk1⟩
    rcases hb v hne with ⟨k2, hk2⟩
    refine ⟨max k1 k2, ?_⟩
    have hA : fa₂ (max k1 k2) = .ok v := by
      rw [hmA (Nat.le_max_left k1 k2) (by rw [hk1]; simp), hk1]
    have hB : fb₂ v (max k1 k2) = b₁ v := by
      rw [hmB v (Nat.le_max_right k1 k2) (by rw [hk2]; exact hne), hk2]
    dsimp only; rw [hA, Result.bind_ok, Result.bind_ok, hB]
  | trap => rcases ha (by simp) with ⟨k1, hk1⟩; exact ⟨k1, by dsimp only; rw [hk1]; rfl⟩
  | stuck => rcases ha (by simp) with ⟨k1, hk1⟩; exact ⟨k1, by dsimp only; rw [hk1]; rfl⟩
  | resource _ => rcases ha (by simp) with ⟨k1, hk1⟩; exact ⟨k1, by dsimp only; rw [hk1]; rfl⟩

private theorem eval_forward_step {P : Program} (k₁ : Nat)
    (hCall : ∀ g vs, Fwd (evalCall P k₁ g vs) (fun k₂ => evalCall (run P) k₂ g vs))
    (hSmall : ∀ k', k' + 1 = k₁ → ∀ c ρ J,
      Fwd (eval P k' ρ J c) (fun k₂ => eval (run P) k₂ ρ J c)) :
    ∀ m (c : Code) (ρ : Env) (J : List JEntry),
      c.size + jweight J ≤ m →
      Fwd (eval P k₁ ρ J c) (fun k₂ => eval (run P) k₂ ρ J c) := by
  intro m; induction m with
  | zero => intro c _ _ hm; have := c.size_pos; omega
  | succ m ih =>
    intro c ρ J hm
    cases c with
    | bind x r k =>
      cases r with
      | call g as =>
        intro hne
        simp only [eval] at hne ⊢
        cases hA : evalArgs ρ as with
        | none => simp only [hA] at hne ⊢; exact ⟨0, trivial⟩
        | some vs =>
          simp only [hA] at hne ⊢
          cases hC : evalCall P k₁ g vs with
          | timeout => simp only [hC] at hne; exact absurd rfl hne
          | ok v =>
            simp only [hC] at hne ⊢
            rcases hCall g vs (by rw [hC]; simp) with ⟨kA, hkA⟩
            rcases ih k (ρ.insert x v) J (by simp [Code.size] at hm; omega) hne with ⟨kB, hkB⟩
            refine ⟨max kA kB, ?_⟩
            dsimp only at hkA hkB ⊢
            have hA' : evalCall (run P) (max kA kB) g vs = .ok v := by
              have hm1 := Fir.evalCall_mono (run P) g vs (Nat.le_max_left kA kB) (by dsimp only; rw [hkA, hC]; simp)
              dsimp only at hm1; rw [hm1, hkA, hC]
            have hB' : eval (run P) (max kA kB) (ρ.insert x v) J k = eval P k₁ (ρ.insert x v) J k := by
              have hm2 := Fir.eval_mono (run P) (ρ.insert x v) J k (Nat.le_max_right kA kB) (by dsimp only; rw [hkB]; exact hne)
              dsimp only at hm2; rw [hm2, hkB]
            rw [hA']; exact hB'
          | resource e =>
            rcases hCall g vs (by rw [hC]; simp) with ⟨kA, hkA⟩
            exact ⟨kA, by dsimp only at hkA ⊢; simp only [hkA, hC]⟩
          | trap =>
            rcases hCall g vs (by rw [hC]; simp) with ⟨kA, hkA⟩
            exact ⟨kA, by dsimp only at hkA ⊢; simp only [hkA, hC]⟩
          | stuck =>
            rcases hCall g vs (by rw [hC]; simp) with ⟨kA, hkA⟩
            exact ⟨kA, by dsimp only at hkA ⊢; simp only [hkA, hC]⟩
      | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
        intro hne
        rw [eval_bind_nonCall (by intro _ _ h; cases h)] at hne ⊢
        cases hR : evalRhs P ρ _ with
        | ok v =>
          simp only [hR] at hne ⊢
          rcases ih k (ρ.insert x v) J (by simp [Code.size] at hm; omega) hne with ⟨k₂, hk₂⟩
          exact ⟨k₂, by dsimp only at hk₂ ⊢; rw [eval_bind_nonCall (by intro _ _ h; cases h), evalRhs_run, hR]; exact hk₂⟩
        | timeout => simp only [hR] at hne; exact absurd rfl hne
        | resource _ | trap | stuck =>
          simp only [hR] at hne ⊢
          exact ⟨0, by rw [eval_bind_nonCall (by intro _ _ h; cases h), evalRhs_run, hR]⟩
    | jp j ps rec b k =>
      intro hne
      simp only [eval] at hne ⊢
      rcases ih k ρ _ (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega) hne with ⟨k₂, hk₂⟩
      exact ⟨k₂, hk₂⟩
    | jmp j as =>
      simp only [eval]
      cases hl : lookupJ j J with
      | none => exact Fwd.refl
      | some p =>
        obtain ⟨e, rest⟩ := p
        cases hA : evalArgs ρ as with
        | none => exact Fwd.refl
        | some vs =>
          by_cases hlen : vs.length = e.params.length
          · simp only [hlen, ↓reduceIte]
            cases hch : e.charged with
            | false =>
              have hw := lookupJ_weight j hl
              have hwa : jweight (e.after rest) = jweight rest := e.jweight_after rest
              simp only [Bool.false_eq_true]
              exact ih e.body (bindAll e.env e.params vs) (e.after rest)
                (by simp [Code.size, JEntry.weight, hch] at hm hw ⊢; omega)
            | true =>
              cases k₁ with
              | zero => intro hne; exact absurd rfl hne
              | succ k0 =>
                intro hne
                rcases hSmall k0 rfl e.body (bindAll e.env e.params vs) (e.after rest) hne with ⟨k₂, hk₂⟩
                exact ⟨k₂ + 1, hk₂⟩
          · simp only [hlen, ↓reduceIte]; exact Fwd.refl
    | case s alts d =>
      intro hne
      simp only [eval] at hne ⊢
      cases hS : ρ.get? s with
      | none => simp only [hS] at hne ⊢; exact ⟨0, trivial⟩
      | some v =>
        simp only [hS] at hne ⊢
        cases hK : v.asCtor P.known with
        | none => simp only [hK] at hne ⊢; exact ⟨0, by simp only [run_known, hK]⟩
        | some kv =>
          obtain ⟨key, _⟩ := kv; simp only [hK] at hne ⊢
          have hA : ∀ (as' : List Alt), Code.altsSize as' + Code.optSize d + jweight J ≤ m →
              Fwd (evalAlts P k₁ ρ J key as' d) (fun k₂ => evalAlts (run P) k₂ ρ J key as' d) := by
            intro as'; induction as' with
            | nil =>
              intro hsz hneA
              cases d with
              | none => simp only [evalAlts] at hneA ⊢; exact ⟨0, trivial⟩
              | some dc =>
                simp only [evalAlts] at hneA ⊢
                rcases ih dc ρ J (by simp [Code.optSize] at hsz; omega) hneA with ⟨k₂, hk₂⟩
                exact ⟨k₂, hk₂⟩
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro hsz hneA; simp only [evalAlts] at hneA ⊢
                by_cases hEq : ak = key
                · simp only [hEq, ↓reduceIte] at hneA ⊢
                  rcases ih ab ρ J (by simp [Code.altsSize] at hsz; omega) hneA with ⟨k₂, hk₂⟩
                  exact ⟨k₂, hk₂⟩
                · simp only [hEq, ↓reduceIte] at hneA ⊢
                  rcases ihA (by simp [Code.altsSize] at hsz; omega) hneA with ⟨k₂, hk₂⟩
                  exact ⟨k₂, hk₂⟩
          rcases hA alts (by simp [Code.size] at hm; omega) hne with ⟨k₂, hk₂⟩
          exact ⟨k₂, by dsimp only at hk₂ ⊢; simp only [run_known, hK]; exact hk₂⟩
    | ret a => intro _; exact ⟨0, by simp only [eval]⟩
    | tcall g as =>
      intro hne
      simp only [eval] at hne ⊢
      cases hA : evalArgs ρ as with
      | none => simp only [hA] at hne ⊢; exact ⟨0, trivial⟩
      | some vs =>
        simp only [hA] at hne ⊢
        rcases hCall g vs hne with ⟨k₂, hk₂⟩
        exact ⟨k₂, hk₂⟩
    | trap => intro _; exact ⟨0, by simp only [eval]⟩

private theorem eval_forward_all (P : Program) :
    ∀ k₁ : Nat,
      (∀ g vs, Fwd (evalCall P k₁ g vs) (fun k₂ => evalCall (run P) k₂ g vs)) ∧
      (∀ c ρ J, Fwd (eval P k₁ ρ J c) (fun k₂ => eval (run P) k₂ ρ J c)) := by
  intro k₁; induction k₁ with
  | zero =>
    have hCall0 : ∀ g vs, Fwd (evalCall P 0 g vs) (fun k₂ => evalCall (run P) k₂ g vs) := by
      intro g vs hne
      simp only [evalCall] at hne ⊢
      cases hfg : P.fun? g with
      | none => simp only [hfg] at hne ⊢; exact ⟨0, by simp only [run_fun?, hfg, Option.map_none]⟩
      | some fd =>
        simp only [hfg] at hne ⊢
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte] at hne; exact absurd rfl hne
        · exact ⟨0, by simp only [run_fun?, hfg, Option.map_some, unrollFun_params, hlen, ↓reduceIte]⟩
    exact ⟨hCall0, fun c ρ J => eval_forward_step 0 hCall0 (fun _ h => nomatch h) (c.size + jweight J) c ρ J (Nat.le_refl _)⟩
  | succ k0 ih =>
    have hCallS : ∀ g vs, Fwd (evalCall P (k0 + 1) g vs) (fun k₂ => evalCall (run P) k₂ g vs) := by
      intro g vs hne
      cases hfg : P.fun? g with
      | none =>
        simp only [evalCall, hfg] at hne ⊢
        exact ⟨0, by simp only [run_fun?, hfg, Option.map_none]⟩
      | some fd =>
        by_cases hlen : vs.length = fd.params.length
        · rcases eval_unrollFun_body hfg hlen 0 with hSame0 | ⟨N, _, hFastEq, hFastNt⟩ | ⟨hStk2, hStk1⟩
          · -- Slow path / unchanged function: use IH on `fd.body`!
            have hneBody : eval P k0 (bindAll .leaf (fd.params.map (·.1)) vs) [] fd.body ≠ .timeout := by
              rw [evalCall, hfg] at hne; simpa [hlen] using hne
            rcases ih.2 fd.body (bindAll .leaf (fd.params.map (·.1)) vs) [] hneBody with ⟨k₂, hk₂⟩
            dsimp only at hk₂
            rcases eval_unrollFun_body hfg hlen k₂ with hSameK | ⟨N, _, hFastEqK, hFastNtK⟩ | ⟨hStk2K, hStk1K⟩
            · refine ⟨k₂ + 1, ?_⟩
              dsimp only
              simp only [evalCall, run_fun?, hfg, Option.map_some, unrollFun_params, hlen, ↓reduceIte]
              rw [hSameK, hk₂]
            · refine ⟨k₂ + 1, ?_⟩
              dsimp only
              simp only [evalCall, run_fun?, hfg, Option.map_some, unrollFun_params, hlen, ↓reduceIte, hFastEqK]
              have h1 := Fir.evalCall_mono P g vs (Nat.le_max_left (N + 1) (k0 + 1)) hFastNtK
              have h2 := Fir.evalCall_mono P g vs (Nat.le_max_right (N + 1) (k0 + 1)) hne
              have hEq : evalCall P (N + 1) g vs = evalCall P (k0 + 1) g vs := h1.symm.trans h2
              simpa only [evalCall, hfg, hlen, ↓reduceIte] using hEq
            · refine ⟨k₂ + 1, ?_⟩
              dsimp only
              simp only [evalCall, run_fun?, hfg, Option.map_some, unrollFun_params, hlen, ↓reduceIte, hStk2K]
              have hs := hStk1K k0; simp only [evalCall, hfg, hlen, ↓reduceIte] at hs; exact hs.symm
          · -- Fast path succeeded at target clock `1`!
            refine ⟨1, ?_⟩
            dsimp only
            simp only [evalCall, run_fun?, hfg, Option.map_some, unrollFun_params, hlen, ↓reduceIte, hFastEq]
            have h1 := Fir.evalCall_mono P g vs (Nat.le_max_left (N + 1) (k0 + 1)) hFastNt
            have h2 := Fir.evalCall_mono P g vs (Nat.le_max_right (N + 1) (k0 + 1)) hne
            have hEq : evalCall P (N + 1) g vs = evalCall P (k0 + 1) g vs := h1.symm.trans h2
            simpa only [evalCall, hfg, hlen, ↓reduceIte] using hEq
          · -- Guard failed with `.stuck`!
            refine ⟨1, ?_⟩
            dsimp only
            simp only [evalCall, run_fun?, hfg, Option.map_some, unrollFun_params, hlen, ↓reduceIte, hStk2]
            have hs := hStk1 k0; simp only [evalCall, hfg, hlen, ↓reduceIte] at hs; exact hs.symm
        · simp only [evalCall, hfg, hlen, ↓reduceIte] at hne ⊢
          exact ⟨0, by simp only [run_fun?, hfg, Option.map_some, unrollFun_params, hlen, ↓reduceIte]⟩
    exact ⟨hCallS, fun c ρ J =>
      eval_forward_step (k0 + 1) hCallS (fun k' hk => by cases hk; exact ih.2) (c.size + jweight J) c ρ J (Nat.le_refl _)⟩

/-! ## Top-level `Sim`, `Retained`, and `Refines` -/

theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq clockMap (firRun P i) (firRun (run P) i) := by
  let P' := run P
  have hCall : ∀ fid args, Sim Eq clockMap (fun k => Fir.run P k fid args) (fun k => Fir.run P' k fid args) := by
    intro fid args
    exact {
      forward := fun k hk => by
        rw [Fir.run_eq] at hk
        rcases (eval_forward_all P k).1 fid args hk with ⟨k', hk'⟩
        refine ⟨k', ?_⟩
        dsimp only at hk'
        rw [Fir.run_eq, Fir.run_eq, hk']
        exact Result.Refines.refl (fun _ => rfl)
      timeout := fun k' ht => by
        have hm := (eval_backward_all P k').1 fid args
        rw [Fir.run_eq] at ht
        cases hE : Fir.run P' k' fid args with
        | timeout => exact Or.inl rfl
        | resource f => exact Or.inr ⟨f, rfl⟩
        | ok v => rw [Fir.run_eq] at hE; simp only [P'] at hE; have := hm (by rw [hE]; simp); rw [ht, hE] at this; cases this
        | trap => rw [Fir.run_eq] at hE; simp only [P'] at hE; have := hm (by rw [hE]; simp); rw [ht, hE] at this; cases this
        | stuck => rw [Fir.run_eq] at hE; simp only [P'] at hE; have := hm (by rw [hE]; simp); rw [ht, hE] at this; cases this
    }
  obtain ⟨r, ns⟩ := i
  show Sim Eq clockMap (firRun P (r, ns)) (firRun P' (r, ns))
  unfold firRun; rw [run_exports]
  cases P.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    cases hf : P.fun? f with
    | none =>
      have hf' : P'.fun? f = none := by rw [run_fun?, hf]; rfl
      simp only [P', hf, hf']; exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      have hf' : P'.fun? f = some (unrollFun P f fd) := by rw [run_fun?, hf]; rfl
      simp only [P', hf, hf', unrollFun_params]
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]; exact hCall f (litArgs ns)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
          · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun _ h => by unfold clockMap maxUnroll at h; omega)
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (hCall f (litArgs (ns.take fd.params.length))) fun _ _ _ => rfl

theorem run_retained (P : Program) (i : Nat × List Nat) :
    Sem.Behaviour.Refines Eq (Lang.behaviour P i) (Lang.behaviour (run P) i) :=
  (run_sim P i).refines (Lang.mono P i) (Lang.mono (run P) i)

theorem run_refines (P : Program) : Sem.Refines P (run P) :=
  Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i =>
    ⟨clockMap, (run_sim P i).mono fun _ _ h => by rw [h]; rfl⟩

end IxCC.Own.Plain.LoopUnroll

