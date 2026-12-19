import IxCC.Own.Plain.ProjHoist
import IxCC.Own.Plain.Proof.SpecInline

/-! # Soundness proofs for Stage 1 of `IxCC.Own.Plain.ProjHoist` (`jpFoldProg`)

Proves exact-clock semantic equivalence `Sim Eq id` for:
- `hoistJpProg` (inner join-point hoisting out of non-recursive outer join points),
- `foldCaseJpProg` (top-down known-constructor `jp` case-inlining),
- `unpackTopJpProg` (top-down `cenv` single-constructor `jp` parameter unpacking),
- `jpFoldProg` (composition with `SpecInline.dropDeadCtorProg`). -/

set_option autoImplicit false

namespace IxCC.Own.Plain.ProjHoist

open IxCC.Fir
open IxCC.Sem (Result Sim Forall2 Lang)
open IxCC.Own.Plain.SpecInline

/-! ## Common helpers -/

private theorem nm_get?_insert_self {α : Type} (m : Src.NatMap α) (x : Nat) (v : α) :
    (m.insert x v).get? x = some v :=
  Src.NatMap.get?_insert_self m x v

private theorem nm_get?_insert_ne {α : Type} {m : Src.NatMap α} {x y : Nat} {v : α} (h : y ≠ x) :
    (m.insert x v).get? y = m.get? y :=
  Src.NatMap.get?_insert_ne m v h

private theorem nm_get?_erase_self {α : Type} (m : Src.NatMap α) (x : Nat) :
    (m.erase x).get? x = none := by
  unfold Src.NatMap.erase
  rw [Src.NatMap.get?_setF _ _ _ _ _ (Nat.lt_succ_self x)]
  simp

private theorem nm_get?_erase_ne {α : Type} {m : Src.NatMap α} {x y : Nat} (h : y ≠ x) :
    (m.erase x).get? y = m.get? y := by
  unfold Src.NatMap.erase
  rw [Src.NatMap.get?_setF _ _ _ _ _ (Nat.lt_succ_self x)]
  simp [h]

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

private theorem nm_contains_insert_self (s : Src.NatSet) (x : Nat) :
    (s.insert x).contains x = true := by
  unfold Src.NatSet.insert Src.NatMap.contains
  rw [nm_get?_insert_self]; rfl

private theorem nm_contains_insert_ne {s : Src.NatSet} {x y : Nat} (h : y ≠ x) :
    (s.insert x).contains y = s.contains y := by
  unfold Src.NatSet.insert Src.NatMap.contains
  rw [nm_get?_insert_ne h]

private theorem nm_contains_erase_self (s : Src.NatSet) (x : Nat) :
    (s.erase x).contains x = false := by
  unfold Src.NatMap.contains
  rw [nm_get?_erase_self]; rfl

private theorem nm_contains_erase_ne {s : Src.NatSet} {x y : Nat} (h : y ≠ x) :
    (s.erase x).contains y = s.contains y := by
  unfold Src.NatMap.contains
  rw [nm_get?_erase_ne h]

private theorem nm_contains_leaf (x : Nat) : (Src.NatMap.leaf : Src.NatSet).contains x = false := by
  simp [Src.NatMap.contains, Src.NatMap.get?]

private theorem contains_insertAllSet {s : Src.NatSet} :
    ∀ {xs : List Var} {y : Var},
      (insertAllSet s xs).contains y = (xs.contains y || s.contains y)
  | [], y => by simp [insertAllSet]
  | x :: xs, y => by
    simp only [insertAllSet, List.contains_cons]
    rw [contains_insertAllSet]
    by_cases hyx : y = x
    · subst hyx; simp [nm_contains_insert_self]
    · have hb : (y == x) = false := beq_eq_false_iff_ne.mpr hyx
      simp [hb, nm_contains_insert_ne hyx]

private theorem contains_eraseAllSet {s : Src.NatSet} :
    ∀ {xs : List Var} {y : Var},
      (eraseAllSet s xs).contains y = (!xs.contains y && s.contains y)
  | [], y => by simp [eraseAllSet]
  | x :: xs, y => by
    simp only [eraseAllSet, List.contains_cons]
    rw [contains_eraseAllSet]
    by_cases hyx : y = x
    · subst hyx; simp [nm_contains_erase_self]
    · have hb : (y == x) = false := beq_eq_false_iff_ne.mpr hyx
      simp [hb, nm_contains_erase_ne hyx]

private theorem bindAll_get?_not_mem {ρ : Env} :
    ∀ {ps : List Var} {vs : List Val} {x : Var},
      ps.contains x = false → (bindAll ρ ps vs).get? x = ρ.get? x
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | p :: ps, v :: vs, x, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [bindAll]
    rw [bindAll_get?_not_mem h.2, nm_get?_insert_ne h.1]

private theorem bindAll_get?_mem_eq {z : Var} :
    ∀ {ps : List Var} {ws : List Val} {ρa ρb : Env},
      ws.length = ps.length → ps.contains z = true →
      (bindAll ρa ps ws).get? z = (bindAll ρb ps ws).get? z
  | [], _, _, _, _, hm => by simp at hm
  | p :: ps, ws, ρa, ρb, hwl, hpc => by
    cases ws with
    | nil => simp at hwl
    | cons w ws =>
      simp only [bindAll]
      by_cases htail : ps.contains z = true
      · exact bindAll_get?_mem_eq (by simpa using hwl) htail
      · have htailF : ps.contains z = false := by cases h1 : ps.contains z <;> simp_all
        have hzp : z = p := by
          simp only [List.contains_cons, htailF, Bool.or_false, beq_iff_eq] at hpc; exact hpc
        subst hzp
        rw [bindAll_get?_not_mem htailF, bindAll_get?_not_mem htailF,
          nm_get?_insert_self, nm_get?_insert_self]

private theorem map_fun? (f : Fun → Fun) (P : Program) (fid : FunId) :
    ({ P with funs := P.funs.map f } : Program).fun? fid = (P.fun? fid).map f :=
  nm_map_get? f P.funs fid

private theorem sim_of_call_eq {P Q : Program}
    (hexp : Q.exports = P.exports)
    (hfun : ∀ f, match P.fun? f, Q.fun? f with
      | none, none => True
      | some fd, some fd' => fd'.params.length = fd.params.length
      | _, _ => False)
    (hcall : ∀ k f vs, evalCall Q k f vs = evalCall P k f vs)
    (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun Q i) := by
  have hCallSim : ∀ f vs, Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run Q k f vs) := by
    intro f vs
    exact {
      forward := fun k _ => ⟨k, by
        show Result.Refines Eq (evalCall P k f vs) (evalCall Q k f vs)
        rw [hcall k f vs]
        cases evalCall P k f vs with
        | ok _ => exact .ok rfl | trap => exact .trap | stuck => exact .stuck
        | timeout => exact .timeout | resource r => exact .resource r⟩
      timeout := fun k h => Or.inl (by
        show evalCall Q k f vs = .timeout
        rw [hcall k f vs]; exact h)
    }
  obtain ⟨r, ns⟩ := i
  show Sim Eq id (firRun P (r, ns)) (firRun Q (r, ns))
  unfold firRun; dsimp only; rw [hexp]
  cases hE : P.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    have hf := hfun f
    cases hfp : P.fun? f with
    | none =>
      rw [hfp] at hf
      cases hfq : Q.fun? f with
      | none => simp only [hfp, hfq]; exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
      | some _ => rw [hfq] at hf; exact False.elim hf
    | some fd =>
      rw [hfp] at hf
      cases hfq : Q.fun? f with
      | none => rw [hfq] at hf; exact False.elim hf
      | some fd' =>
        rw [hfq] at hf
        simp only [hfp, hfq]
        dsimp only at hf ⊢
        rw [hf]
        by_cases he : ns.length = fd.params.length
        · simp only [Sem.entryRun, he, ↓reduceIte]; exact hCallSim f (litArgs ns)
        · by_cases hlt : ns.length < fd.params.length
          · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
            by_cases hn : ns = []
            · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
            · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun _ h => h)
          · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
            exact Sim.bindStuck (hCallSim f (litArgs (ns.take fd.params.length))) fun _ _ _ => rfl

private theorem evalRhs_same_meta {P Q : Program}
    (hc : Q.ctors = P.ctors) (hk : Q.known = P.known) (ρ : Env) (r : Rhs) :
    evalRhs Q ρ r = evalRhs P ρ r := by
  cases r with
  | arg _ | ctor _ _ => rfl
  | proj _ _ _ => simp [evalRhs, hk]
  | prim op as =>
    simp only [evalRhs]
    cases evalArgs ρ as with
    | none => rfl
    | some vs => simp only [primResult, boolVal, Program.ctorInfo?, hc, hk]
  | call _ _ => rfl

private theorem lookupJ_none_not_mem {j : JoinId} :
    ∀ {L : List JEntry}, lookupJ j L = none → ∀ e ∈ L, e.id ≠ j
  | [], _, _, hm => nomatch hm
  | a :: l, h, e, hm => by
    simp only [lookupJ] at h
    split at h
    · cases h
    · next hne =>
      rcases List.mem_cons.mp hm with rfl | ht
      · exact beq_eq_false_iff_ne.mp (by cases h1 : (e.id == j) <;> simp_all)
      · exact lookupJ_none_not_mem h e ht

private theorem lookupJ_some_mem {j : JoinId} :
    ∀ {L : List JEntry} {e : JEntry} {rest : List JEntry},
      lookupJ j L = some (e, rest) → e ∈ L ∧ ∀ x ∈ rest, x ∈ L
  | [], _, _, h => by cases h
  | a :: l, e, rest, h => by
    simp only [lookupJ] at h; split at h
    · cases h; exact ⟨List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ hx⟩
    · obtain ⟨h1, h2⟩ := lookupJ_some_mem h
      exact ⟨List.mem_cons_of_mem _ h1, fun x hx => List.mem_cons_of_mem _ (h2 x hx)⟩

private theorem lookupJ_append_none {j : JoinId} :
    ∀ {K J : List JEntry}, (∀ e ∈ K, e.id ≠ j) → lookupJ j (K ++ J) = lookupJ j J
  | [], _, _ => rfl
  | e :: K, J, h => by
    have hne : e.id ≠ j := h e List.mem_cons_self
    simp only [List.cons_append, lookupJ, hne, ↓reduceIte]
    exact lookupJ_append_none (fun e' hm => h e' (List.mem_cons_of_mem _ hm))

private theorem lookupJ_append_some {j : JoinId} :
    ∀ {K J : List JEntry} {e : JEntry} {rest : List JEntry},
      lookupJ j K = some (e, rest) → lookupJ j (K ++ J) = some (e, rest ++ J)
  | [], _, _, _, h => by simp [lookupJ] at h
  | e' :: K, J, e, rest, h => by
    simp only [lookupJ] at h; simp only [List.cons_append, lookupJ]
    split at h
    · next heq =>
      simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
    · next hne =>
      simp only [hne, ↓reduceIte]; exact lookupJ_append_some h

private theorem jentry_after_append (e : JEntry) (K J : List JEntry) :
    e.after (K ++ J) = e.after K ++ J := by
  unfold JEntry.after; cases e.isRec <;> rfl

/-! ## Free-variable agreement lemma for `Fir.eval` -/

private def EnvAgreeFree (c : Code) (ρ₁ ρ₂ : Env) : Prop :=
  ∀ x, usesVar x c = true → ρ₁.get? x = ρ₂.get? x

private theorem evalArg_agree {ρ₁ ρ₂ : Env} {a : Arg}
    (h : ∀ x, argUsesVar x a = true → ρ₁.get? x = ρ₂.get? x) :
    a.eval ρ₁ = a.eval ρ₂ := by
  cases a with
  | var x => exact h x (by simp [argUsesVar])
  | lit _ | erased => rfl

private theorem evalArgs_agree {ρ₁ ρ₂ : Env} :
    ∀ {as : List Arg}, (∀ x, argsUseVar x as = true → ρ₁.get? x = ρ₂.get? x) →
      evalArgs ρ₁ as = evalArgs ρ₂ as
  | [], _ => rfl
  | a :: rest, h => by
    simp only [evalArgs,
      evalArg_agree (a := a) fun x hx => h x (by simp [argsUseVar, hx]),
      evalArgs_agree (as := rest) fun x hx => h x (by simp [argsUseVar, hx])]

private theorem evalRhs_agree {P : Program} {ρ₁ ρ₂ : Env} {r : Rhs}
    (h : ∀ x, rhsUsesVar x r = true → ρ₁.get? x = ρ₂.get? x) :
    evalRhs P ρ₁ r = evalRhs P ρ₂ r := by
  cases r with
  | arg a => simp only [evalRhs, evalArg_agree h]
  | ctor ci as => simp only [evalRhs, evalArgs_agree h]
  | prim op as => simp only [evalRhs, evalArgs_agree h]
  | proj y ck i => simp only [evalRhs, h y (by simp [rhsUsesVar])]
  | call _ _ => rfl

private def JEntryAgree (e₁ e₂ : JEntry) : Prop :=
  e₁.id = e₂.id ∧ e₁.charged = e₂.charged ∧ e₁.isRec = e₂.isRec ∧
    e₁.params = e₂.params ∧ e₁.body = e₂.body ∧
    ∀ x, !e₁.params.contains x = true → usesVar x e₁.body = true → e₁.env.get? x = e₂.env.get? x

private theorem jEntryAgree_refl (e : JEntry) : JEntryAgree e e :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

private theorem jEntryAgree_list_refl : ∀ L : List JEntry, Forall2 JEntryAgree L L
  | [] => .nil
  | a :: l => .cons (jEntryAgree_refl a) (jEntryAgree_list_refl l)

private theorem jEntryAgree_after {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JEntryAgree e₁ e₂) (hr : Forall2 JEntryAgree r₁ r₂) :
    Forall2 JEntryAgree (e₁.after r₁) (e₂.after r₂) := by
  unfold JEntry.after
  cases h1 : e₁.isRec with
  | false =>
    have h2 : e₂.isRec = false := he.2.2.1.symm.trans h1
    simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact hr
  | true =>
    have h2 : e₂.isRec = true := he.2.2.1.symm.trans h1
    simp only [h2, ↓reduceIte]
    exact .cons ⟨he.1, rfl, rfl, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2⟩ hr

private theorem lookupJ_forall2 {R : JEntry → JEntry → Prop}
    (hId : ∀ e₁ e₂, R e₁ e₂ → e₁.id = e₂.id) (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 R J₁ J₂ →
      match lookupJ j J₁, lookupJ j J₂ with
      | none, none => True
      | some (e₁, r₁), some (e₂, r₂) => R e₁ e₂ ∧ Forall2 R r₁ r₂
      | _, _ => False
  | [], [], .nil => trivial
  | e₁ :: r₁, e₂ :: r₂, .cons he hr => by
    simp only [lookupJ, hId e₁ e₂ he]
    by_cases heq : e₂.id = j
    · simp only [heq, ↓reduceIte]; exact ⟨he, hr⟩
    · simp only [heq, ↓reduceIte]; exact lookupJ_forall2 hId j hr

private theorem eval_agree_free_step (P : Program) (k : Nat)
    (hSmall : ∀ k0, k = k0 + 1 →
      ∀ (c : Code) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
        EnvAgreeFree c ρ₁ ρ₂ → Forall2 JEntryAgree J₁ J₂ →
        eval P k0 ρ₁ J₁ c = eval P k0 ρ₂ J₂ c) :
    ∀ (m : Nat) (c : Code) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m → EnvAgreeFree c ρ₁ ρ₂ → Forall2 JEntryAgree J₁ J₂ →
      eval P k ρ₁ J₁ c = eval P k ρ₂ J₂ c := by
  intro m; induction m with
  | zero => intro c _ _ J₁ _ hm _ _; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c ρ₁ ρ₂ J₁ J₂ hm hρ hJ
    cases c with
    | bind x r body =>
      have hbsz : body.size + jweight J₁ ≤ m := by simp [Code.size] at hm; omega
      have hNext : ∀ v, EnvAgreeFree body (ρ₁.insert x v) (ρ₂.insert x v) := by
        intro v z hz
        by_cases hzx : z = x
        · subst hzx; rw [nm_get?_insert_self, nm_get?_insert_self]
        · rw [nm_get?_insert_ne hzx, nm_get?_insert_ne hzx]
          exact hρ z (by simp [usesVar, bne_iff_ne.mpr (Ne.symm hzx), hz])
      cases r with
      | call g as =>
        have has := evalArgs_agree (ρ₁ := ρ₁) (ρ₂ := ρ₂) (as := as) fun z hz =>
          hρ z (by simp [usesVar, rhsUsesVar, hz])
        simp only [eval, has]
        cases evalArgs ρ₂ as with
        | none => rfl
        | some vs =>
          dsimp only
          cases evalCall P k g vs with
          | ok v => exact ih body _ _ J₁ J₂ hbsz (hNext v) hJ
          | timeout | resource _ | trap | stuck => rfl
      | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
        have hr := evalRhs_agree (P := P) (ρ₁ := ρ₁) (ρ₂ := ρ₂) fun z hz =>
          hρ z (by simp only [usesVar, Bool.or_eq_true]; exact Or.inl hz)
        simp only [eval, hr]
        cases evalRhs P ρ₂ _ with
        | ok v => exact ih body _ _ J₁ J₂ hbsz (hNext v) hJ
        | timeout | resource _ | trap | stuck => rfl
    | jp j ps rec b body =>
      simp only [eval]
      have hsz : body.size + jweight ({ id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec } :: J₁) ≤ m := by
        simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega
      refine ih body ρ₁ ρ₂ _ _ hsz (fun z hz => hρ z (by simp only [usesVar, Bool.or_eq_true]; exact Or.inr hz)) (.cons ?_ hJ)
      exact ⟨rfl, rfl, rfl, rfl, rfl, fun z hnp hzb => hρ z (by
        simp only [usesVar, Bool.or_eq_true, Bool.and_eq_true]; exact Or.inl ⟨by simpa using hnp, hzb⟩)⟩
    | jmp j as =>
      have has := evalArgs_agree (ρ₁ := ρ₁) (ρ₂ := ρ₂) (as := as) fun z hz =>
        hρ z (by simp [usesVar, hz])
      simp only [eval, has]
      have hlu := lookupJ_forall2 (fun _ _ h => h.1) j hJ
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
            dsimp only
            rw [← he.2.2.2.1, ← he.2.1, ← he.2.2.2.2.1]
            by_cases hlen : vs.length = e₁.params.length
            · simp only [hlen, ↓reduceIte]
              have hρB : EnvAgreeFree e₁.body (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs) := by
                intro z hz
                by_cases hmem : e₁.params.contains z = true
                · exact bindAll_get?_mem_eq hlen hmem
                · have hmF : e₁.params.contains z = false := by cases h1 : e₁.params.contains z <;> simp_all
                  rw [bindAll_get?_not_mem hmF, bindAll_get?_not_mem hmF]
                  exact he.2.2.2.2.2 z (by rw [hmF]; rfl) hz
              cases hch : e₁.charged with
              | true =>
                cases k with
                | zero => rfl
                | succ k0 => exact hSmall k0 rfl e₁.body _ _ (e₁.after r₁) (e₂.after r₂) hρB (jEntryAgree_after he hr)
              | false =>
                have hw := lookupJ_weight j hl1
                have hwa := e₁.jweight_after r₁
                exact ih e₁.body _ _ (e₁.after r₁) (e₂.after r₂)
                  (by simp [Code.size, JEntry.weight, hch] at hm hw hwa ⊢; omega) hρB (jEntryAgree_after he hr)
            · simp only [hlen, ↓reduceIte]
    | case s alts d =>
      have hs : ρ₁.get? s = ρ₂.get? s := hρ s (by simp [usesVar])
      simp only [eval, hs]
      cases ρ₂.get? s with
      | none => rfl
      | some v =>
        dsimp only
        cases v.asCtor P.known with
        | none => rfl
        | some kv =>
          obtain ⟨key, _⟩ := kv; dsimp only
          have hAlts : ∀ (as : List Alt),
              Code.altsSize as + Code.optSize d + jweight J₁ ≤ m →
              (∀ z, altsUseVar z as = true → ρ₁.get? z = ρ₂.get? z) →
              (∀ z, optUsesVar z d = true → ρ₁.get? z = ρ₂.get? z) →
              evalAlts P k ρ₁ J₁ key as d = evalAlts P k ρ₂ J₂ key as d := by
            intro as; induction as with
            | nil =>
              intro hsz _ hd
              cases d with
              | none => simp only [evalAlts]
              | some dc =>
                simp only [evalAlts]
                exact ih dc ρ₁ ρ₂ J₁ J₂ (by simp [Code.optSize] at hsz; omega) hd hJ
            | cons alt rest iha =>
              obtain ⟨ak, ab⟩ := alt
              intro hsz hal hd
              simp only [evalAlts]
              split
              · exact ih ab ρ₁ ρ₂ J₁ J₂ (by simp [Code.altsSize] at hsz; omega)
                  (fun z hz => hal z (by simp only [altsUseVar, hz, Bool.true_or])) hJ
              · exact iha (by simp [Code.altsSize] at hsz; omega)
                  (fun z hz => hal z (by simp only [altsUseVar, hz, Bool.or_true])) hd
          exact hAlts alts (by simp [Code.size] at hm; omega)
            (fun z hz => hρ z (by simp only [usesVar, hz, Bool.or_true, Bool.true_or]))
            (fun z hz => hρ z (by simp only [usesVar, hz, Bool.or_true]))
    | ret a => simp only [eval, evalArg_agree (a := a) fun z hz => hρ z (by simp only [usesVar, hz])]
    | tcall g as =>
      simp only [eval, evalArgs_agree (as := as) fun z hz => hρ z (by simp only [usesVar, hz])]
    | trap => simp only [eval]

private theorem eval_agree_free (P : Program) :
    ∀ (k : Nat) (c : Code) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
      EnvAgreeFree c ρ₁ ρ₂ → Forall2 JEntryAgree J₁ J₂ →
      eval P k ρ₁ J₁ c = eval P k ρ₂ J₂ c := by
  intro k; induction k with
  | zero =>
    intro c ρ₁ ρ₂ J₁ J₂ hρ hJ
    exact eval_agree_free_step P 0 (fun _ h => nomatch h) (c.size + jweight J₁) c ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hρ hJ
  | succ k ih =>
    intro c ρ₁ ρ₂ J₁ J₂ hρ hJ
    exact eval_agree_free_step P (k + 1) (fun k0 hk => by cases hk; exact ih)
      (c.size + jweight J₁) c ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hρ hJ

/-! ## Stage 1A: Soundness of `hoistJpProg` -/

theorem hoistJpProg_size (P : Program) : (hoistJpProg P).size = P.size := rfl
theorem hoistJpProg_exports (P : Program) : (hoistJpProg P).exports = P.exports := rfl
theorem hoistJpProg_ctors (P : Program) : (hoistJpProg P).ctors = P.ctors := rfl
theorem hoistJpProg_known (P : Program) : (hoistJpProg P).known = P.known := rfl

private theorem eval_hoistJp_swap_step (P : Program) (j1 j2 : JoinId) (ps1 ps2 : List Var) (rec2 : Bool)
    (b2 b1 : Code) (ρ₀ : Env) (J₀ : List JEntry)
    (hNoUse : ps1.any (fun p => usesVar p b2) = false) (k : Nat) :
    let e1 : JEntry := { id := j1, charged := false, env := ρ₀, params := ps1, body := .jp j2 ps2 rec2 b2 b1, isRec := false }
    let e1' : JEntry := { id := j1, charged := false, env := ρ₀, params := ps1, body := b1, isRec := false }
    let e2 : JEntry := { id := j2, charged := false, env := ρ₀, params := ps2, body := b2, isRec := rec2 }
    (∀ k0, k = k0 + 1 →
      ∀ (c : Code) (ρ : Env) (K : List JEntry),
        codeMentionsJoin j2 c = false →
        (∀ e ∈ K, e.id ≠ j2 ∧ codeMentionsJoin j2 e.body = false) →
        eval P k0 ρ (K ++ e1' :: e2 :: J₀) c = eval P k0 ρ (K ++ e1 :: J₀) c) →
    ∀ (m : Nat) (c : Code) (ρ : Env) (K : List JEntry),
      c.size + jweight K ≤ m →
      codeMentionsJoin j2 c = false →
      (∀ e ∈ K, e.id ≠ j2 ∧ codeMentionsJoin j2 e.body = false) →
      eval P k ρ (K ++ e1' :: e2 :: J₀) c = eval P k ρ (K ++ e1 :: J₀) c := by
  intro e1 e1' e2 hSmall m; induction m with
  | zero => intro c _ K hm _ _; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c ρ K hm hNoJ2 hK
    cases c with
    | bind x r body =>
      have hbsz : body.size + jweight K ≤ m := by simp [Code.size] at hm; omega
      simp only [codeMentionsJoin] at hNoJ2
      cases r with
      | call g as =>
        simp only [eval]
        cases evalArgs ρ as with
        | none => rfl
        | some vs =>
          dsimp only
          cases evalCall P k g vs with
          | ok v => exact ih body (ρ.insert x v) K hbsz hNoJ2 hK
          | timeout | resource _ | trap | stuck => rfl
      | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
        simp only [eval]
        cases evalRhs P ρ _ with
        | ok v => exact ih body (ρ.insert x v) K hbsz hNoJ2 hK
        | timeout | resource _ | trap | stuck => rfl
    | jp j ps rec b body =>
      simp only [codeMentionsJoin, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hNoJ2
      simp only [eval]
      have hsz : body.size + jweight ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: K) ≤ m := by
        simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega
      refine ih body ρ ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: K) hsz hNoJ2.2 ?_
      intro e he; rcases List.mem_cons.mp he with rfl | ht
      · exact ⟨hNoJ2.1.1, hNoJ2.1.2⟩
      · exact hK e ht
    | jmp j as =>
      simp only [codeMentionsJoin, beq_eq_false_iff_ne] at hNoJ2
      simp only [eval]
      cases hluK : lookupJ j K with
      | some pK =>
        obtain ⟨eK, restK⟩ := pK
        rw [lookupJ_append_some hluK, lookupJ_append_some hluK]
        cases evalArgs ρ as with
        | none => rfl
        | some vs =>
          dsimp only
          by_cases hlen : vs.length = eK.params.length
          · simp only [hlen, ↓reduceIte]
            obtain ⟨hmemK, hrestK⟩ := lookupJ_some_mem hluK
            have hafter : ∀ x ∈ eK.after restK, x.id ≠ j2 ∧ codeMentionsJoin j2 x.body = false := by
              unfold JEntry.after; cases eK.isRec with
              | false => exact fun x hx => hK x (hrestK x hx)
              | true =>
                intro x hx; rcases List.mem_cons.mp hx with rfl | ht
                · exact hK eK hmemK
                · exact hK x (hrestK x ht)
            rw [jentry_after_append, jentry_after_append]
            cases hch : eK.charged with
            | true =>
              cases k with
              | zero => rfl
              | succ k0 => exact hSmall k0 rfl eK.body (bindAll eK.env eK.params vs) (eK.after restK) (hK eK hmemK).2 hafter
            | false =>
              have hw := lookupJ_weight j hluK
              have hwa := eK.jweight_after restK
              exact ih eK.body (bindAll eK.env eK.params vs) (eK.after restK)
                (by simp [Code.size, JEntry.weight, hch] at hm hw hwa ⊢; omega) (hK eK hmemK).2 hafter
          · simp only [hlen, ↓reduceIte]
      | none =>
        have hNotK := lookupJ_none_not_mem hluK
        rw [lookupJ_append_none hNotK, lookupJ_append_none hNotK]
        by_cases hjj1 : j = j1
        · subst hjj1
          have hlu1 : lookupJ j (e1' :: e2 :: J₀) = some (e1', e2 :: J₀) := by simp [lookupJ, e1']
          have hlu2 : lookupJ j (e1 :: J₀) = some (e1, J₀) := by simp [lookupJ, e1]
          rw [hlu1, hlu2]
          cases evalArgs ρ as with
          | none => rfl
          | some vs =>
            dsimp only [e1', e1]
            by_cases hlen : vs.length = ps1.length
            · simp only [hlen, ↓reduceIte, JEntry.after, eval]
              have hAg : Forall2 JEntryAgree (e2 :: J₀)
                  ({ id := j2, charged := false, env := bindAll ρ₀ ps1 vs, params := ps2, body := b2, isRec := rec2 } :: J₀) := by
                refine .cons ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩ (jEntryAgree_list_refl J₀)
                intro z _ hzb
                have hnm : ps1.contains z = false := by
                  cases hpc : ps1.contains z with
                  | false => rfl
                  | true =>
                    exfalso
                    have hany : ps1.any (fun p => usesVar p b2) = true :=
                      List.any_eq_true.mpr ⟨z, List.contains_iff_mem.mp hpc, hzb⟩
                    rw [hNoUse] at hany; cases hany
                exact (bindAll_get?_not_mem hnm).symm
              exact eval_agree_free P k b1 (bindAll ρ₀ ps1 vs) (bindAll ρ₀ ps1 vs) _ _ (fun _ _ => rfl) hAg
            · simp only [hlen, ↓reduceIte]
        · have hlu1 : lookupJ j (e1' :: e2 :: J₀) = lookupJ j J₀ := by
            simp [lookupJ, e1', e2, Ne.symm hjj1, Ne.symm hNoJ2]
          have hlu2 : lookupJ j (e1 :: J₀) = lookupJ j J₀ := by
            simp [lookupJ, e1, Ne.symm hjj1]
          rw [hlu1, hlu2]
    | case s alts d =>
      simp only [codeMentionsJoin, Bool.or_eq_false_iff] at hNoJ2
      simp only [eval]
      cases ρ.get? s with
      | none => rfl
      | some v =>
        dsimp only
        cases v.asCtor P.known with
        | none => rfl
        | some kv =>
          obtain ⟨key, _⟩ := kv; dsimp only
          have hAlts : ∀ (as : List Alt),
              Code.altsSize as + Code.optSize d + jweight K ≤ m →
              altsMentionJoin j2 as = false → optMentionsJoin j2 d = false →
              evalAlts P k ρ (K ++ e1' :: e2 :: J₀) key as d =
                evalAlts P k ρ (K ++ e1 :: J₀) key as d := by
            intro as; induction as with
            | nil =>
              intro hsz _ hd
              cases d with
              | none => simp only [evalAlts]
              | some dc =>
                simp only [evalAlts]
                exact ih dc ρ K (by simp [Code.optSize] at hsz; omega) hd hK
            | cons alt rest iha =>
              obtain ⟨ak, ab⟩ := alt
              intro hsz ha hd
              simp only [altsMentionJoin, Bool.or_eq_false_iff] at ha
              simp only [evalAlts]
              split
              · exact ih ab ρ K (by simp [Code.altsSize] at hsz; omega) ha.1 hK
              · exact iha (by simp [Code.altsSize] at hsz; omega) ha.2 hd
          exact hAlts alts (by simp [Code.size] at hm; omega) hNoJ2.1 hNoJ2.2
    | ret _ | tcall _ _ | trap => simp only [eval]

private theorem eval_hoistJp_swap (P : Program) (j1 j2 : JoinId) (ps1 ps2 : List Var) (rec2 : Bool)
    (b2 b1 : Code) (ρ₀ : Env) (J₀ : List JEntry)
    (hNoUse : ps1.any (fun p => usesVar p b2) = false) :
    let e1 : JEntry := { id := j1, charged := false, env := ρ₀, params := ps1, body := .jp j2 ps2 rec2 b2 b1, isRec := false }
    let e1' : JEntry := { id := j1, charged := false, env := ρ₀, params := ps1, body := b1, isRec := false }
    let e2 : JEntry := { id := j2, charged := false, env := ρ₀, params := ps2, body := b2, isRec := rec2 }
    ∀ (k : Nat) (c : Code) (ρ : Env) (K : List JEntry),
      codeMentionsJoin j2 c = false →
      (∀ e ∈ K, e.id ≠ j2 ∧ codeMentionsJoin j2 e.body = false) →
      eval P k ρ (K ++ e1' :: e2 :: J₀) c = eval P k ρ (K ++ e1 :: J₀) c := by
  intro e1 e1' e2 k; induction k with
  | zero =>
    intro c ρ K hNo hK
    exact eval_hoistJp_swap_step P j1 j2 ps1 ps2 rec2 b2 b1 ρ₀ J₀ hNoUse 0 (fun _ h => nomatch h)
      (c.size + jweight K) c ρ K (Nat.le_refl _) hNo hK
  | succ k ih =>
    intro c ρ K hNo hK
    exact eval_hoistJp_swap_step P j1 j2 ps1 ps2 rec2 b2 b1 ρ₀ J₀ hNoUse (k + 1)
      (fun k0 hk => by cases hk; exact ih) (c.size + jweight K) c ρ K (Nat.le_refl _) hNo hK

private theorem eval_hoistJpOne (P : Program) (j1 : JoinId) (ps1 : List Var) (kCode : Code) :
    ∀ (b1 : Code) (k : Nat) (ρ : Env) (J : List JEntry),
      eval P k ρ J (hoistJpOne j1 ps1 kCode b1) = eval P k ρ J (.jp j1 ps1 false b1 kCode)
  | .jp j2 ps2 rec2 b2 b1, k, ρ, J => by
    simp only [hoistJpOne]
    split
    · next hcond =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hcond
      obtain ⟨⟨⟨_, hNoJ2⟩, _⟩, hNoUse⟩ := hcond
      simp only [eval]
      rw [eval_hoistJpOne P j1 ps1 kCode b1 k ρ _]
      simp only [eval]
      exact eval_hoistJp_swap P j1 j2 ps1 ps2 rec2 b2 b1 ρ J hNoUse k kCode ρ [] hNoJ2 (fun _ hm => nomatch hm)
    · rfl
  | .bind _ _ _, _, _, _ | .jmp _ _, _, _, _ | .case _ _ _, _, _, _ | .ret _, _, _, _
  | .tcall _ _, _, _, _ | .trap, _, _, _ => rfl

private def JHoist (e₁ e₂ : JEntry) : Prop :=
  e₁.id = e₂.id ∧ e₁.charged = e₂.charged ∧ e₁.isRec = e₂.isRec ∧
    e₁.params = e₂.params ∧ e₁.env = e₂.env ∧ e₂.body = hoistJpCode e₁.body

private theorem jHoist_after {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JHoist e₁ e₂) (hr : Forall2 JHoist r₁ r₂) :
    Forall2 JHoist (e₁.after r₁) (e₂.after r₂) := by
  unfold JEntry.after
  cases h1 : e₁.isRec with
  | false =>
    have h2 : e₂.isRec = false := he.2.2.1.symm.trans h1
    simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact hr
  | true =>
    have h2 : e₂.isRec = true := he.2.2.1.symm.trans h1
    simp only [h2, ↓reduceIte]
    exact .cons ⟨he.1, rfl, rfl, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2⟩ hr

private theorem hoistJpProg_step (P : Program) (k : Nat)
    (hCall : ∀ g vs, evalCall (hoistJpProg P) k g vs = evalCall P k g vs)
    (hSmall : ∀ k0, k = k0 + 1 →
      ∀ (c : Code) (ρ : Env) (J₁ J₂ : List JEntry),
        Forall2 JHoist J₁ J₂ →
        eval (hoistJpProg P) k0 ρ J₂ (hoistJpCode c) = eval P k0 ρ J₁ c) :
    ∀ (m : Nat) (c : Code) (ρ : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m → Forall2 JHoist J₁ J₂ →
      eval (hoistJpProg P) k ρ J₂ (hoistJpCode c) = eval P k ρ J₁ c := by
  intro m; induction m with
  | zero => intro c _ J₁ _ hm _; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c ρ J₁ J₂ hm hJ
    cases c with
    | bind x r body =>
      have hbsz : body.size + jweight J₁ ≤ m := by simp [Code.size] at hm; omega
      simp only [hoistJpCode]
      cases r with
      | call g as =>
        simp only [eval, hCall]
        cases evalArgs ρ as with
        | none => rfl
        | some vs =>
          dsimp only
          cases evalCall P k g vs with
          | ok v => exact ih body (ρ.insert x v) J₁ J₂ hbsz hJ
          | timeout | resource _ | trap | stuck => rfl
      | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
        simp only [eval, evalRhs_same_meta (hoistJpProg_ctors P) (hoistJpProg_known P)]
        cases evalRhs P ρ _ with
        | ok v => exact ih body (ρ.insert x v) J₁ J₂ hbsz hJ
        | timeout | resource _ | trap | stuck => rfl
    | jp j ps rec b body =>
      simp only [hoistJpCode]
      have hsz : body.size + jweight ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: J₁) ≤ m := by
        simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega
      have hPush : eval (hoistJpProg P) k ρ J₂ (.jp j ps rec (hoistJpCode b) (hoistJpCode body)) =
          eval P k ρ J₁ (.jp j ps rec b body) := by
        simp only [eval]
        exact ih body ρ _ _ hsz (.cons ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hJ)
      cases rec with
      | true => exact hPush
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        rw [eval_hoistJpOne, hPush]
    | jmp j as =>
      simp only [hoistJpCode, eval]
      have hlu := lookupJ_forall2 (fun _ _ h => h.1) j hJ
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
          cases evalArgs ρ as with
          | none => rfl
          | some vs =>
            dsimp only
            rw [← he.2.2.2.1, ← he.2.1, ← he.2.2.2.2.1, he.2.2.2.2.2]
            by_cases hlen : vs.length = e₁.params.length
            · simp only [hlen, ↓reduceIte]
              cases hch : e₁.charged with
              | true =>
                cases k with
                | zero => rfl
                | succ k0 => exact hSmall k0 rfl e₁.body _ (e₁.after r₁) (e₂.after r₂) (jHoist_after he hr)
              | false =>
                have hw := lookupJ_weight j hl1
                have hwa := e₁.jweight_after r₁
                exact ih e₁.body _ (e₁.after r₁) (e₂.after r₂)
                  (by simp [Code.size, JEntry.weight, hch] at hm hw hwa ⊢; omega) (jHoist_after he hr)
            · simp only [hlen, ↓reduceIte]
    | case s alts d =>
      simp only [hoistJpCode, eval, hoistJpProg_known]
      cases ρ.get? s with
      | none => rfl
      | some v =>
        dsimp only
        cases v.asCtor P.known with
        | none => rfl
        | some kv =>
          obtain ⟨key, _⟩ := kv; dsimp only
          have hAlts : ∀ (as : List Alt),
              Code.altsSize as + Code.optSize d + jweight J₁ ≤ m →
              evalAlts (hoistJpProg P) k ρ J₂ key (hoistJpAlts as) (hoistJpOpt d) =
                evalAlts P k ρ J₁ key as d := by
            intro as; induction as with
            | nil =>
              intro hsz
              cases d with
              | none => simp only [hoistJpAlts, hoistJpOpt, evalAlts]
              | some dc =>
                simp only [hoistJpAlts, hoistJpOpt, evalAlts]
                exact ih dc ρ J₁ J₂ (by simp [Code.optSize] at hsz; omega) hJ
            | cons alt rest iha =>
              obtain ⟨ak, ab⟩ := alt
              intro hsz
              simp only [hoistJpAlts, evalAlts]
              split
              · exact ih ab ρ J₁ J₂ (by simp [Code.altsSize] at hsz; omega) hJ
              · exact iha (by simp [Code.altsSize] at hsz; omega)
          exact hAlts alts (by simp [Code.size] at hm; omega)
    | ret _ => simp only [hoistJpCode, eval]
    | tcall g as => simp only [hoistJpCode, eval, hCall]
    | trap => simp only [hoistJpCode, eval]

private theorem hoistJpProg_ind (P : Program) :
    ∀ (k : Nat),
      (∀ (c : Code) (ρ : Env) (J₁ J₂ : List JEntry),
        Forall2 JHoist J₁ J₂ →
        eval (hoistJpProg P) k ρ J₂ (hoistJpCode c) = eval P k ρ J₁ c) ∧
      (∀ (g : FunId) (vs : List Val),
        evalCall (hoistJpProg P) k g vs = evalCall P k g vs) := by
  intro k; induction k with
  | zero =>
    have hCall : ∀ g vs, evalCall (hoistJpProg P) 0 g vs = evalCall P 0 g vs := by
      intro g vs; simp only [evalCall, hoistJpProg, map_fun?]
      cases P.fun? g with
      | none => rfl
      | some fd => simp [hoistJpFun]
    exact ⟨fun c ρ J₁ J₂ hJ =>
      hoistJpProg_step P 0 hCall (fun _ h => nomatch h) (c.size + jweight J₁) c ρ J₁ J₂ (Nat.le_refl _) hJ,
      hCall⟩
  | succ k ih =>
    have hCall : ∀ g vs, evalCall (hoistJpProg P) (k + 1) g vs = evalCall P (k + 1) g vs := by
      intro g vs
      simp only [evalCall, hoistJpProg, map_fun?]
      cases P.fun? g with
      | none => rfl
      | some fd =>
        simp only [Option.map_some, hoistJpFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          exact ih.1 fd.body (bindAll .leaf (fd.params.map (·.1)) vs) [] [] .nil
        · simp only [hlen, ↓reduceIte]
    exact ⟨fun c ρ J₁ J₂ hJ =>
      hoistJpProg_step P (k + 1) hCall (fun k0 hk => by cases hk; exact ih.1)
        (c.size + jweight J₁) c ρ J₁ J₂ (Nat.le_refl _) hJ,
      hCall⟩

theorem hoistJpProg_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (hoistJpProg P) i) :=
  sim_of_call_eq (hoistJpProg_exports P)
    (fun f => by simp only [hoistJpProg, map_fun?]; cases P.fun? f <;> simp [hoistJpFun])
    (fun k g vs => (hoistJpProg_ind P k).2 g vs) i

/-! ## Stage 1B: Soundness of `foldCaseJpProg` -/

theorem foldCaseJpProg_size (P : Program) : (foldCaseJpProg P).size = P.size := rfl
theorem foldCaseJpProg_exports (P : Program) : (foldCaseJpProg P).exports = P.exports := rfl
theorem foldCaseJpProg_ctors (P : Program) : (foldCaseJpProg P).ctors = P.ctors := rfl
theorem foldCaseJpProg_known (P : Program) : (foldCaseJpProg P).known = P.known := rfl

private def CenvAllOk (known : Lam.Known) (cenv : CtorEnv) (ρ : Env) : Prop :=
  ∀ w ci es, (w, ci, es) ∈ cenv →
    ci.key ≠ .arr ∧ isNonNatCtor known ci = true ∧ es.length = ci.arity ∧
      ∃ vs, evalArgs ρ es = some vs ∧ ρ.get? w = some (.ctor ci vs)

private theorem cenvAllOk_lookup {known : Lam.Known} {cenv : CtorEnv} {ρ : Env}
    (h : CenvAllOk known cenv ρ) {z : Var} {ci : CtorInfo} {es : List Arg}
    (hl : lookupCtor z cenv = some (ci, es)) :
    ci.key ≠ .arr ∧ isNonNatCtor known ci = true ∧ es.length = ci.arity ∧
      ∃ vs, evalArgs ρ es = some vs ∧ ρ.get? z = some (.ctor ci vs) := by
  have hmem : ∀ {ce : CtorEnv}, lookupCtor z ce = some (ci, es) → (z, ci, es) ∈ ce := by
    intro ce; induction ce with
    | nil => intro hl0; cases hl0
    | cons ent rest ih =>
      obtain ⟨w, ci0, es0⟩ := ent
      intro hl0; simp only [lookupCtor] at hl0
      split at hl0
      · next heq =>
        simp only [beq_iff_eq] at heq; subst heq
        injection hl0 with hp; cases hp; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hl0)
  exact h z ci es (hmem hl)

private theorem cenvAllOk_kill {known : Lam.Known} {cenv : CtorEnv} {ρ : Env}
    (h : CenvAllOk known cenv ρ) (x : Var) (v : Val) :
    CenvAllOk known (cenvKill cenv x) (ρ.insert x v) := by
  intro w ci es hm
  simp only [cenvKill, List.mem_filter, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hm
  obtain ⟨hm0, hwx, hno⟩ := hm
  obtain ⟨harr, hnn, hlen, vs, hvs, hw⟩ := h w ci es hm0
  refine ⟨harr, hnn, hlen, vs, ?_, by rw [nm_get?_insert_ne hwx]; exact hw⟩
  rw [evalArgs_agree (ρ₁ := ρ.insert x v) (ρ₂ := ρ) (fun y hy => nm_get?_insert_ne (by
    intro heq; subst heq; rw [hy] at hno; cases hno))]
  exact hvs

private theorem cenvAllOk_killAll {known : Lam.Known} {cenv : CtorEnv} {ρ : Env}
    (h : CenvAllOk known cenv ρ) (ps : List Var) (vs : List Val) :
    CenvAllOk known (cenvKillAll cenv ps) (bindAll ρ ps vs) := by
  intro w ci es hm
  simp only [cenvKillAll, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
  obtain ⟨hm0, hwp, hno⟩ := hm
  obtain ⟨harr, hnn, hlen, ws, hws, hw⟩ := h w ci es hm0
  refine ⟨harr, hnn, hlen, ws, ?_, by rw [bindAll_get?_not_mem hwp]; exact hw⟩
  rw [evalArgs_agree (ρ₁ := bindAll ρ ps vs) (ρ₂ := ρ) fun y hy => by
    apply bindAll_get?_not_mem
    cases hpc : ps.contains y with
    | false => rfl
    | true =>
      exfalso
      have hany : ps.any (fun p => argsUseVar p es) = true :=
        List.any_eq_true.mpr ⟨y, List.contains_iff_mem.mp hpc, hy⟩
      rw [hno] at hany; cases hany]
  exact hws

private theorem cenvAllOk_bindAny {known : Lam.Known} {cenv : CtorEnv} {ρ : Env}
    (h : CenvAllOk known cenv ρ) (x : Var) (ci : CtorInfo) (es : List Arg)
    {vs : List Val} (heval : evalArgs ρ es = some vs) :
    CenvAllOk known (cenvBindAny known cenv x ci es) (ρ.insert x (.ctor ci vs)) := by
  unfold cenvBindAny
  split
  · next hcond =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne] at hcond
    obtain ⟨⟨⟨⟨hno, helen⟩, _⟩, harr⟩, hnn⟩ := hcond
    intro w ci' es' hm
    rcases List.mem_cons.mp hm with heq | htail
    · cases heq
      refine ⟨harr, hnn, helen, vs, ?_, nm_get?_insert_self ρ x _⟩
      rw [evalArgs_agree (ρ₁ := ρ.insert x (.ctor ci vs)) (ρ₂ := ρ) fun y hy =>
        nm_get?_insert_ne (by intro hxy; subst hxy; rw [hy] at hno; cases hno)]
      exact heval
    · exact cenvAllOk_kill h x (.ctor ci vs) w ci' es' htail
  · exact cenvAllOk_kill h x (.ctor ci vs)

private theorem cenvAllOk_bind {known : Lam.Known} {cenv : CtorEnv} {ρ : Env}
    (h : CenvAllOk known cenv ρ) (x : Var) (ci : CtorInfo) (es : List Arg)
    {vs : List Val} (heval : evalArgs ρ es = some vs) :
    CenvAllOk known (cenvBind known cenv x ci es) (ρ.insert x (.ctor ci vs)) := by
  unfold cenvBind
  split
  · next hcond =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne] at hcond
    obtain ⟨⟨⟨⟨⟨hno, helen⟩, _⟩, _⟩, harr⟩, hnn⟩ := hcond
    intro w ci' es' hm
    rcases List.mem_cons.mp hm with heq | htail
    · cases heq
      refine ⟨harr, hnn, helen, vs, ?_, nm_get?_insert_self ρ x _⟩
      rw [evalArgs_agree (ρ₁ := ρ.insert x (.ctor ci vs)) (ρ₂ := ρ) fun y hy =>
        nm_get?_insert_ne (by intro hxy; subst hxy; rw [hy] at hno; cases hno)]
      exact heval
    · exact cenvAllOk_kill h x (.ctor ci vs) w ci' es' htail
  · exact cenvAllOk_kill h x (.ctor ci vs)

private theorem asCtor_nonNat {known : Lam.Known} {ci : CtorInfo} {vs : List Val}
    (_hnn : isNonNatCtor known ci = true) :
    (Val.ctor ci vs).asCtor known = some (ci.key, vs) := rfl

private theorem evalArgs_getD {ρ : Env} :
    ∀ {es : List Arg} {vs : List Val} {m : Nat},
      evalArgs ρ es = some vs → m < es.length → (es.getD m .erased).eval ρ = vs[m]?
  | [], _, _, _, hlt => by simp at hlt
  | a :: rest, vs, m, h, hlt => by
    simp only [evalArgs] at h
    cases ha : a.eval ρ with
    | none => simp [ha] at h
    | some v0 =>
      cases hr : evalArgs ρ rest with
      | none => simp [ha, hr] at h
      | some vr =>
        simp only [ha, hr, Option.some.injEq] at h; subst h
        cases m with
        | zero => simp [List.getD, ha]
        | succ m' =>
          simp only [List.getD, List.getElem?_cons_succ]
          exact evalArgs_getD hr (by simpa using hlt)

private theorem evalArgs_insert_not_bound {ρ : Env} {x : Var} {v : Val} :
    ∀ {es : List Arg} {vs : List Val},
      evalArgs ρ es = some vs →
      es.all (fun a => match a with | .var w => x != w | _ => true) = true →
      evalArgs (ρ.insert x v) es = some vs
  | [], vs, h, _ => h
  | a :: rest, vs, h, hnb => by
    simp only [List.all_cons, Bool.and_eq_true] at hnb
    simp only [evalArgs] at h ⊢
    have ha : a.eval (ρ.insert x v) = a.eval ρ := by
      cases a with
      | var w => simp only [bne_iff_ne] at hnb; exact nm_get?_insert_ne (Ne.symm hnb.1)
      | lit _ | erased => rfl
    rw [ha]
    cases h1 : a.eval ρ with
    | none => simp [h1] at h
    | some v0 =>
      cases h2 : evalArgs ρ rest with
      | none => simp [h1, h2] at h
      | some vr =>
        simp only [h1, h2, Option.some.injEq] at h; subst h
        rw [evalArgs_insert_not_bound h2 hnb.2]

private theorem evalArgs_bindAll_not_bound {ρ : Env} :
    ∀ {ps : List Var} {ws : List Val} {es : List Arg} {vs : List Val},
      evalArgs ρ es = some vs →
      es.all (fun a => match a with | .var w => !ps.contains w | _ => true) = true →
      evalArgs (bindAll ρ ps ws) es = some vs
  | [], _, _, _, h, _ => h
  | _ :: _, [], _, _, h, _ => h
  | p :: ps, w :: ws, es, vs, h, hnb => by
    simp only [bindAll]
    refine evalArgs_bindAll_not_bound (ps := ps) (ws := ws) (evalArgs_insert_not_bound h ?_) ?_
    · rw [List.all_eq_true] at hnb ⊢
      intro a ha; have h1 := hnb a ha
      cases a with
      | var u =>
        simp only [List.contains_cons, Bool.or_eq_false_iff, Bool.not_eq_true', beq_eq_false_iff_ne] at h1
        exact bne_iff_ne.mpr (Ne.symm h1.1)
      | lit _ | erased => rfl
    · rw [List.all_eq_true] at hnb ⊢
      intro a ha; have h1 := hnb a ha
      cases a with
      | var u =>
        simp only [List.contains_cons, Bool.or_eq_false_iff, Bool.not_eq_true'] at h1
        simpa using h1.2
      | lit _ | erased => rfl

private theorem argsNotBound_bind {x : Var} {r : Rhs} {k : Code} {es : List Arg}
    (h : argsNotBound es (.bind x r k) = true) :
    es.all (fun a => match a with | .var w => x != w | _ => true) = true ∧ argsNotBound es k = true := by
  simp only [argsNotBound, List.all_eq_true] at h ⊢
  exact ⟨fun a ha => by have h1 := h a ha; cases a with
      | var w => simp only [varNotBound, Bool.and_eq_true] at h1; exact h1.1
      | lit _ | erased => rfl,
    fun a ha => by have h1 := h a ha; cases a with
      | var w => simp only [varNotBound, Bool.and_eq_true] at h1; exact h1.2
      | lit _ | erased => rfl⟩

private theorem argsNotBound_jp {j : JoinId} {ps : List Var} {rec : Bool} {b k : Code} {es : List Arg}
    (h : argsNotBound es (.jp j ps rec b k) = true) :
    es.all (fun a => match a with | .var w => !ps.contains w | _ => true) = true ∧
      argsNotBound es b = true ∧ argsNotBound es k = true := by
  simp only [argsNotBound, List.all_eq_true] at h ⊢
  exact ⟨fun a ha => by have h1 := h a ha; cases a with
      | var w => simp only [varNotBound, Bool.and_eq_true] at h1; exact h1.1.1
      | lit _ | erased => rfl,
    fun a ha => by have h1 := h a ha; cases a with
      | var w => simp only [varNotBound, Bool.and_eq_true] at h1; exact h1.1.2
      | lit _ | erased => rfl,
    fun a ha => by have h1 := h a ha; cases a with
      | var w => simp only [varNotBound, Bool.and_eq_true] at h1; exact h1.2
      | lit _ | erased => rfl⟩

private theorem argsNotBound_case {s : Var} {alts : List Alt} {d : Option Code} {es : List Arg}
    (h : argsNotBound es (.case s alts d) = true) :
    (∀ ak ab, Alt.mk ak ab ∈ alts → argsNotBound es ab = true) ∧
      (∀ dc, d = some dc → argsNotBound es dc = true) := by
  simp only [argsNotBound, List.all_eq_true] at h
  have hAlts : ∀ {as : List Alt} {v : Var}, varNotBoundAlts v as = true →
      ∀ ak ab, Alt.mk ak ab ∈ as → varNotBound v ab = true := by
    intro as; induction as with
    | nil => intro _ _ _ _ hm; cases hm
    | cons a rest iha =>
      obtain ⟨ak0, ab0⟩ := a; intro v hv ak ab hm
      simp only [varNotBoundAlts, Bool.and_eq_true] at hv
      rcases List.mem_cons.mp hm with heq | ht
      · cases heq; exact hv.1
      · exact iha hv.2 ak ab ht
  exact ⟨fun ak ab hm => List.all_eq_true.mpr fun a ha => by
      have h1 := h a ha; cases a with
      | var w => simp only [varNotBound, Bool.and_eq_true] at h1; exact hAlts h1.1 ak ab hm
      | lit _ | erased => rfl,
    fun dc hd => List.all_eq_true.mpr fun a ha => by
      have h1 := h a ha; cases a with
      | var w => simp only [varNotBound, Bool.and_eq_true, hd, varNotBoundOpt] at h1; exact h1.2
      | lit _ | erased => rfl⟩

private theorem evalArg_disjoint {sv : Src.NatSet} {p : Var} {ρ₁ ρ₂ : Env} {a : Arg}
    (hAg : ∀ z, z ≠ p → sv.contains z = false → ρ₁.get? z = ρ₂.get? z)
    (hNoP : argUsesVar p a = false) (hDisj : argDisjoint sv p a = true) :
    a.eval ρ₁ = a.eval ρ₂ := by
  cases a with
  | lit _ | erased => rfl
  | var y =>
    simp only [argUsesVar, beq_eq_false_iff_ne] at hNoP
    simp only [argDisjoint, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hDisj
    rcases hDisj with rfl | hnot
    · exact absurd rfl hNoP
    · exact hAg y hNoP hnot

private theorem evalArgs_disjoint {sv : Src.NatSet} {p : Var} {ρ₁ ρ₂ : Env} :
    ∀ {as : List Arg},
      (∀ z, z ≠ p → sv.contains z = false → ρ₁.get? z = ρ₂.get? z) →
      argsUseVar p as = false → argsDisjoint sv p as = true →
      evalArgs ρ₁ as = evalArgs ρ₂ as
  | [], _, _, _ => rfl
  | a :: rest, hAg, hNoP, hDisj => by
    simp only [argsUseVar, Bool.or_eq_false_iff] at hNoP
    simp only [argsDisjoint, Bool.and_eq_true] at hDisj
    simp only [evalArgs, evalArg_disjoint hAg hNoP.1 hDisj.1,
      evalArgs_disjoint hAg hNoP.2 hDisj.2]

private theorem evalRhs_disjoint {P : Program} {sv : Src.NatSet} {p : Var} {ρ₁ ρ₂ : Env} {r : Rhs}
    (hAg : ∀ z, z ≠ p → sv.contains z = false → ρ₁.get? z = ρ₂.get? z)
    (hNoP : rhsUsesVar p r = false) (hDisj : rhsDisjoint sv p r = true) :
    evalRhs P ρ₁ r = evalRhs P ρ₂ r := by
  cases r with
  | arg a => simp only [evalRhs, evalArg_disjoint hAg hNoP hDisj]
  | ctor ci as => simp only [evalRhs, evalArgs_disjoint hAg hNoP hDisj]
  | prim op as => simp only [evalRhs, evalArgs_disjoint hAg hNoP hDisj]
  | proj y ck i =>
    simp only [rhsUsesVar, beq_eq_false_iff_ne] at hNoP
    simp only [rhsDisjoint, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hDisj
    have hy : ρ₁.get? y = ρ₂.get? y := by
      rcases hDisj with rfl | hnot
      · exact absurd rfl hNoP
      · exact hAg y hNoP hnot
    simp only [evalRhs, hy]
  | call _ _ => rfl

private theorem evalAlts_eq_findAlt (P : Program) (k : Nat) (ρ : Env) (J : List JEntry) (key : Key.CtorKey) :
    ∀ (alts : List Alt) (d : Option Code),
      evalAlts P k ρ J key alts d =
        match findAlt key alts d with
        | none => .stuck
        | some body => eval P k ρ J body
  | [], none => by simp [evalAlts, findAlt]
  | [], some _ => by simp [evalAlts, findAlt]
  | .mk ak ab :: rest, d => by
    simp only [evalAlts, findAlt]
    split
    · rfl
    · exact evalAlts_eq_findAlt P k ρ J key rest d

private def JArmEnt (p : Var) (ci : CtorInfo) (es : List Arg) (vs : List Val)
    (J₁_pre : List JEntry) (K₁_suf : List JEntry) (e₁ e₂ : JEntry) : Prop :=
  e₁.id = e₂.id ∧ e₁.charged = e₂.charged ∧ e₁.isRec = e₂.isRec ∧
    e₁.params = e₂.params ∧ (!e₁.params.contains p) = true ∧
    onlyDestructured p ci e₂.body = true ∧ argsNotBound es e₂.body = true ∧
    es.all (fun a => match a with | .var w => !e₁.params.contains w | _ => true) = true ∧
    e₁.body = substProjArm p ci es e₂.body ∧ evalArgs e₁.env es = some vs ∧
    ∃ sv' sj', armCaptureSafe (eraseAllSet sv' e₁.params) sj' p e₂.body = true ∧
      (∀ e ∈ J₁_pre, sj'.contains e.id = false → ∃ e' ∈ K₁_suf, e'.id = e.id) ∧
      (∀ z, z ≠ p → sv'.contains z = false → e₁.env.get? z = e₂.env.get? z) ∧
      e₂.env.get? p = some (.ctor ci vs)

private inductive JArmList (p : Var) (ci : CtorInfo) (es : List Arg) (vs : List Val)
    (J₁_pre : List JEntry) : List JEntry → List JEntry → Prop
  | nil : JArmList p ci es vs J₁_pre [] []
  | cons {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry} :
      JArmEnt p ci es vs J₁_pre (e₁.after r₁) e₁ e₂ →
      JArmList p ci es vs J₁_pre r₁ r₂ →
      JArmList p ci es vs J₁_pre (e₁ :: r₁) (e₂ :: r₂)

private theorem jArmList_lookup {p ci es vs J₁_pre} (j : JoinId) :
    ∀ {K₁ K₂ : List JEntry}, JArmList p ci es vs J₁_pre K₁ K₂ →
      match lookupJ j K₁, lookupJ j K₂ with
      | none, none => True
      | some (e₁, r₁), some (e₂, r₂) =>
        JArmEnt p ci es vs J₁_pre (e₁.after r₁) e₁ e₂ ∧ JArmList p ci es vs J₁_pre r₁ r₂
      | _, _ => False
  | [], [], .nil => trivial
  | e₁ :: r₁, e₂ :: r₂, .cons he hr => by
    simp only [lookupJ, he.1]
    by_cases heq : e₂.id = j
    · simp only [heq, ↓reduceIte]; exact ⟨he, hr⟩
    · simp only [heq, ↓reduceIte]; exact jArmList_lookup j hr

private theorem jArmList_after {p ci es vs J₁_pre} {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JArmEnt p ci es vs J₁_pre (e₁.after r₁) e₁ e₂) (hr : JArmList p ci es vs J₁_pre r₁ r₂) :
    JArmList p ci es vs J₁_pre (e₁.after r₁) (e₂.after r₂) := by
  unfold JEntry.after
  cases hrec1 : e₁.isRec with
  | false =>
    have hrec2 : e₂.isRec = false := he.2.2.1.symm.trans hrec1
    simp only [hrec2, Bool.false_eq_true, ↓reduceIte]; exact hr
  | true =>
    have hrec2 : e₂.isRec = true := he.2.2.1.symm.trans hrec1
    simp only [hrec2, ↓reduceIte]
    have hRest := he.2.2.2.2.2.2.2.2.2.2
    simp only [JEntry.after, hrec1, ↓reduceIte] at hRest ⊢
    refine .cons ?_ hr
    refine ⟨he.1, rfl, rfl, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1,
      he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.2.1, ?_⟩
    simpa [JEntry.after, hrec1] using hRest

private theorem eval_substProjArm_step (P : Program) (p : Var) (ci : CtorInfo) (es : List Arg) (vs : List Val)
    (hnn : isNonNatCtor P.known ci = true) (hlenE : es.length = ci.arity)
    (J₂_base J₁_pre : List JEntry) (k : Nat)
    (hSmall : ∀ k0, k = k0 + 1 →
      ∀ (arm : Code) (ρ₁ ρ₂ : Env) (K₁ K₂ : List JEntry) (sv sj : Src.NatSet),
        onlyDestructured p ci arm = true → argsNotBound es arm = true → armCaptureSafe sv sj p arm = true →
        (∀ e ∈ J₁_pre, sj.contains e.id = false → ∃ e' ∈ K₁, e'.id = e.id) →
        (∀ z, z ≠ p → sv.contains z = false → ρ₁.get? z = ρ₂.get? z) →
        ρ₂.get? p = some (.ctor ci vs) → evalArgs ρ₁ es = some vs →
        JArmList p ci es vs J₁_pre K₁ K₂ →
        eval P k0 ρ₁ (K₁ ++ J₁_pre ++ J₂_base) (substProjArm p ci es arm) =
          eval P k0 ρ₂ (K₂ ++ J₂_base) arm) :
    ∀ (m : Nat) (arm : Code) (ρ₁ ρ₂ : Env) (K₁ K₂ : List JEntry) (sv sj : Src.NatSet),
      arm.size + jweight K₂ ≤ m →
      onlyDestructured p ci arm = true → argsNotBound es arm = true → armCaptureSafe sv sj p arm = true →
      (∀ e ∈ J₁_pre, sj.contains e.id = false → ∃ e' ∈ K₁, e'.id = e.id) →
      (∀ z, z ≠ p → sv.contains z = false → ρ₁.get? z = ρ₂.get? z) →
      ρ₂.get? p = some (.ctor ci vs) → evalArgs ρ₁ es = some vs →
      JArmList p ci es vs J₁_pre K₁ K₂ →
      eval P k ρ₁ (K₁ ++ J₁_pre ++ J₂_base) (substProjArm p ci es arm) =
        eval P k ρ₂ (K₂ ++ J₂_base) arm := by
  intro m; induction m with
  | zero => intro arm _ _ _ K₂ _ _ hm; cases arm <;> simp [Code.size] at hm
  | succ m ih =>
    intro arm ρ₁ ρ₂ K₁ K₂ sv sj hm hOd hNb hCs hPre hAg hP hEs hK
    cases arm with
    | bind x r body =>
      have hbsz : body.size + jweight K₂ ≤ m := by simp [Code.size] at hm; omega
      obtain ⟨hNbX, hNbBody⟩ := argsNotBound_bind hNb
      simp only [armCaptureSafe, Bool.and_eq_true] at hCs
      have hNext : ∀ v, x ≠ p →
          (∀ z, z ≠ p → (sv.erase x).contains z = false → (ρ₁.insert x v).get? z = (ρ₂.insert x v).get? z) ∧
          (ρ₂.insert x v).get? p = some (.ctor ci vs) ∧
          evalArgs (ρ₁.insert x v) es = some vs := by
        intro v hxp
        refine ⟨fun z hzp hnot => ?_, by rw [nm_get?_insert_ne (Ne.symm hxp)]; exact hP,
          evalArgs_insert_not_bound hEs hNbX⟩
        by_cases hzx : z = x
        · subst hzx; rw [nm_get?_insert_self, nm_get?_insert_self]
        · rw [nm_get?_insert_ne hzx, nm_get?_insert_ne hzx]
          rw [nm_contains_erase_ne hzx] at hnot; exact hAg z hzp hnot
      cases r with
      | proj y ck idx =>
        simp only [onlyDestructured, Bool.and_eq_true, bne_iff_ne] at hOd
        obtain ⟨⟨hxp, hyOk⟩, hOdB⟩ := hOd
        simp only [substProjArm]
        by_cases hyp : y = p
        · subst hyp
          simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hyOk ⊢
          obtain ⟨rfl, hlt⟩ := hyOk
          simp only [eval, evalRhs, hP, asCtor_nonNat hnn, ↓reduceIte]
          rw [evalArgs_getD hEs (by omega)]
          cases vs[idx]? with
          | none => rfl
          | some v =>
            simp only [Result.ofOption]
            obtain ⟨hAg', hP', hEs'⟩ := hNext v hxp
            exact ih body _ _ K₁ K₂ (sv.erase x) sj hbsz hOdB hNbBody hCs.2 hPre hAg' hP' hEs' hK
        · have hne : (y == p) = false := beq_eq_false_iff_ne.mpr hyp
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          have hr : evalRhs P ρ₁ (.proj y ck idx) = evalRhs P ρ₂ (.proj y ck idx) :=
            evalRhs_disjoint hAg (by simp [rhsUsesVar, hyp]) hCs.1
          simp only [eval, hr]
          cases evalRhs P ρ₂ (.proj y ck idx) with
          | ok v =>
            obtain ⟨hAg', hP', hEs'⟩ := hNext v hxp
            exact ih body _ _ K₁ K₂ (sv.erase x) sj hbsz hOdB hNbBody hCs.2 hPre hAg' hP' hEs' hK
          | timeout | resource _ | trap | stuck => rfl
      | call g as =>
        simp only [onlyDestructured, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hOd
        obtain ⟨⟨hxp, hNoP⟩, hOdB⟩ := hOd
        simp only [substProjArm, eval, evalArgs_disjoint hAg hNoP hCs.1]
        cases evalArgs ρ₂ as with
        | none => rfl
        | some vsA =>
          dsimp only
          cases evalCall P k g vsA with
          | ok v =>
            obtain ⟨hAg', hP', hEs'⟩ := hNext v hxp
            exact ih body _ _ K₁ K₂ (sv.erase x) sj hbsz hOdB hNbBody hCs.2 hPre hAg' hP' hEs' hK
          | timeout | resource _ | trap | stuck => rfl
      | arg _ | ctor _ _ | prim _ _ =>
        simp only [onlyDestructured, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hOd
        obtain ⟨⟨hxp, hNoP⟩, hOdB⟩ := hOd
        have hr := evalRhs_disjoint (P := P) hAg hNoP hCs.1
        simp only [substProjArm, eval, hr]
        cases evalRhs P ρ₂ _ with
        | ok v =>
          obtain ⟨hAg', hP', hEs'⟩ := hNext v hxp
          exact ih body _ _ K₁ K₂ (sv.erase x) sj hbsz hOdB hNbBody hCs.2 hPre hAg' hP' hEs' hK
        | timeout | resource _ | trap | stuck => rfl
    | jp j ps rec b body =>
      simp only [onlyDestructured, Bool.and_eq_true] at hOd
      obtain ⟨⟨hNotP, hOdB⟩, hOdK⟩ := hOd
      obtain ⟨hNbPs, hNbB, hNbK⟩ := argsNotBound_jp hNb
      simp only [armCaptureSafe, Bool.and_eq_true] at hCs
      simp only [substProjArm, eval]
      let e₁ : JEntry := { id := j, charged := false, env := ρ₁, params := ps, body := substProjArm p ci es b, isRec := rec }
      let e₂ : JEntry := { id := j, charged := false, env := ρ₂, params := ps, body := b, isRec := rec }
      have hsz : body.size + jweight (e₂ :: K₂) ≤ m := by
        simp [Code.size, jweight, JEntry.weight, e₂] at hm ⊢; omega
      have hPreNew : ∀ e ∈ J₁_pre, (sj.erase j).contains e.id = false → ∃ e' ∈ e₁ :: K₁, e'.id = e.id := by
        intro e he hnot
        by_cases hej : e.id = j
        · exact ⟨e₁, List.mem_cons_self, hej.symm⟩
        · rw [nm_contains_erase_ne hej] at hnot
          obtain ⟨e', hm', hid⟩ := hPre e he hnot
          exact ⟨e', List.mem_cons_of_mem _ hm', hid⟩
      have hPreB : ∀ e ∈ J₁_pre, (if rec then sj.erase j else sj).contains e.id = false →
          ∃ e' ∈ e₁.after K₁, e'.id = e.id := by
        intro e he hnot
        cases rec with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hnot
          simp only [JEntry.after, e₁, Bool.false_eq_true, ↓reduceIte]
          exact hPre e he hnot
        | true =>
          simp only [↓reduceIte] at hnot
          simp only [JEntry.after, e₁, ↓reduceIte]
          by_cases hej : e.id = j
          · exact ⟨{ e₁ with charged := true }, List.mem_cons_self, hej.symm⟩
          · rw [nm_contains_erase_ne hej] at hnot
            obtain ⟨e', hm', hid⟩ := hPre e he hnot
            exact ⟨e', List.mem_cons_of_mem _ hm', hid⟩
      have hEnt : JArmEnt p ci es vs J₁_pre (e₁.after K₁) e₁ e₂ :=
        ⟨rfl, rfl, rfl, rfl, hNotP, hOdB, hNbB, hNbPs, rfl, hEs,
          sv, (if rec then sj.erase j else sj), hCs.1, hPreB, hAg, hP⟩
      exact ih body ρ₁ ρ₂ (e₁ :: K₁) (e₂ :: K₂) sv (sj.erase j) hsz hOdK hNbK hCs.2 hPreNew hAg hP hEs (.cons hEnt hK)
    | jmp j as =>
      simp only [onlyDestructured, Bool.not_eq_true'] at hOd
      simp only [armCaptureSafe, Bool.and_eq_true, Bool.not_eq_true'] at hCs
      simp only [substProjArm, eval, evalArgs_disjoint hAg hOd hCs.2]
      have hlu := jArmList_lookup j hK
      cases hl1 : lookupJ j K₁ with
      | some p1 =>
        obtain ⟨e₁, r₁⟩ := p1; rw [hl1] at hlu
        cases hl2 : lookupJ j K₂ with
        | none => rw [hl2] at hlu; exact False.elim hlu
        | some p2 =>
          obtain ⟨e₂, r₂⟩ := p2; rw [hl2] at hlu
          obtain ⟨he, hr⟩ := hlu
          rw [List.append_assoc, lookupJ_append_some hl1, lookupJ_append_some hl2]
          cases evalArgs ρ₂ as with
          | none => rfl
          | some vsA =>
            dsimp only
            rw [← he.2.2.2.1, ← he.2.1, he.2.2.2.2.2.2.2.2.1]
            by_cases hlen : vsA.length = e₁.params.length
            · simp only [hlen, ↓reduceIte]
              obtain ⟨sv', sj', hCsB, hPreB, hAgB, hPB⟩ := he.2.2.2.2.2.2.2.2.2.2
              have hAgBind : ∀ z, z ≠ p → (eraseAllSet sv' e₁.params).contains z = false →
                  (bindAll e₁.env e₁.params vsA).get? z = (bindAll e₂.env e₁.params vsA).get? z := by
                intro z hzp hnot
                rw [contains_eraseAllSet, Bool.and_eq_false_iff] at hnot
                by_cases hpc : e₁.params.contains z = true
                · exact bindAll_get?_mem_eq hlen hpc
                · have hpcF : e₁.params.contains z = false := by cases h1 : e₁.params.contains z <;> simp_all
                  rw [bindAll_get?_not_mem hpcF, bindAll_get?_not_mem hpcF]
                  have hsvF : sv'.contains z = false := by
                    rcases hnot with h1 | h2
                    · rw [hpcF] at h1; simp at h1
                    · exact h2
                  exact hAgB z hzp hsvF
              have hPBind : (bindAll e₂.env e₁.params vsA).get? p = some (.ctor ci vs) := by
                have hnp : e₁.params.contains p = false := by
                  have h1 := he.2.2.2.2.1; simp only [Bool.not_eq_true'] at h1; exact h1
                rw [bindAll_get?_not_mem hnp]; exact hPB
              have hEsBind : evalArgs (bindAll e₁.env e₁.params vsA) es = some vs :=
                evalArgs_bindAll_not_bound he.2.2.2.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.1
              rw [jentry_after_append, jentry_after_append, ← List.append_assoc]
              cases hch : e₁.charged with
              | true =>
                cases k with
                | zero => rfl
                | succ k0 =>
                  exact hSmall k0 rfl e₂.body _ _ (e₁.after r₁) (e₂.after r₂)
                    (eraseAllSet sv' e₁.params) sj' he.2.2.2.2.2.1 he.2.2.2.2.2.2.1 hCsB hPreB
                    hAgBind hPBind hEsBind (jArmList_after he hr)
              | false =>
                have hw := lookupJ_weight j hl2
                have hwa := e₂.jweight_after r₂
                have hch2 : e₂.charged = false := he.2.1.symm.trans hch
                exact ih e₂.body _ _ (e₁.after r₁) (e₂.after r₂)
                  (eraseAllSet sv' e₁.params) sj'
                  (by simp [Code.size, JEntry.weight, hch2] at hm hw hwa ⊢; omega)
                  he.2.2.2.2.2.1 he.2.2.2.2.2.2.1 hCsB hPreB hAgBind hPBind hEsBind (jArmList_after he hr)
            · simp only [hlen, ↓reduceIte]
      | none =>
        rw [hl1] at hlu
        cases hl2 : lookupJ j K₂ with
        | some _ => rw [hl2] at hlu; exact False.elim hlu
        | none =>
          have hNotK1 := lookupJ_none_not_mem hl1
          have hNotK2 := lookupJ_none_not_mem hl2
          have hNotPre : ∀ e ∈ J₁_pre, e.id ≠ j := by
            intro e he heq
            have hnot : sj.contains e.id = false := heq ▸ hCs.1
            obtain ⟨e', hm', hid⟩ := hPre e he hnot
            exact hNotK1 e' hm' (hid.trans heq)
          rw [List.append_assoc, lookupJ_append_none hNotK1, lookupJ_append_none hNotPre,
            lookupJ_append_none hNotK2]
    | case s alts d =>
      simp only [substProjArm]
      by_cases hsp : s = p
      · subst s
        simp only [beq_self_eq_true, ↓reduceIte]
        simp only [onlyDestructured, beq_self_eq_true, ↓reduceIte] at hOd
        simp only [armCaptureSafe, Bool.and_eq_true] at hCs
        obtain ⟨hNbAlts, hNbOpt⟩ := argsNotBound_case hNb
        simp only [eval, hP, asCtor_nonNat hnn]
        have hFind : ∀ (as : List Alt),
            Code.altsSize as + Code.optSize d + jweight K₂ ≤ m →
            onlyDestructuredFindAlt p ci as d = true →
            (∀ ak ab, Alt.mk ak ab ∈ as → argsNotBound es ab = true) →
            armCaptureSafeAlts sv sj p as = true →
            eval P k ρ₁ (K₁ ++ J₁_pre ++ J₂_base) (substProjArmFindAlt p ci es as d) =
              evalAlts P k ρ₂ (K₂ ++ J₂_base) ci.key as d := by
          intro as; induction as with
          | nil =>
            intro hsz hOdF _ _
            cases d with
            | none => simp [onlyDestructuredFindAlt] at hOdF
            | some dc =>
              simp only [onlyDestructuredFindAlt] at hOdF
              simp only [substProjArmFindAlt, evalAlts]
              exact ih dc ρ₁ ρ₂ K₁ K₂ sv sj (by simp [Code.optSize] at hsz; omega)
                hOdF (hNbOpt dc rfl) hCs.2 hPre hAg hP hEs hK
          | cons alt rest iha =>
            obtain ⟨ak, ab⟩ := alt
            intro hsz hOdF hNbA hCsA
            simp only [onlyDestructuredFindAlt] at hOdF
            simp only [armCaptureSafeAlts, Bool.and_eq_true] at hCsA
            simp only [substProjArmFindAlt, evalAlts]
            split
            · next heq =>
              simp only [heq, ↓reduceIte] at hOdF
              exact ih ab ρ₁ ρ₂ K₁ K₂ sv sj (by simp [Code.altsSize] at hsz; omega)
                hOdF (hNbA ak ab List.mem_cons_self) hCsA.1 hPre hAg hP hEs hK
            · next hne =>
              simp only [hne, ↓reduceIte] at hOdF
              exact iha (by simp [Code.altsSize] at hsz; omega) hOdF
                (fun ak' ab' hm' => hNbA ak' ab' (List.mem_cons_of_mem _ hm')) hCsA.2
        exact hFind alts (by simp [Code.size] at hm; omega) hOd hNbAlts hCs.1.2
      · have hne : (s == p) = false := beq_eq_false_iff_ne.mpr hsp
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        simp only [onlyDestructured, hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hOd
        simp only [armCaptureSafe, hne, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hCs
        obtain ⟨hNbAlts, hNbOpt⟩ := argsNotBound_case hNb
        have hsEq : ρ₁.get? s = ρ₂.get? s := hAg s hsp hCs.1.1
        simp only [eval, hsEq]
        cases ρ₂.get? s with
        | none => rfl
        | some v =>
          dsimp only
          cases v.asCtor P.known with
          | none => rfl
          | some kv =>
            obtain ⟨key, _⟩ := kv; dsimp only
            have hAlts : ∀ (as : List Alt),
                Code.altsSize as + Code.optSize d + jweight K₂ ≤ m →
                onlyDestructuredAlts p ci as = true →
                (∀ ak ab, Alt.mk ak ab ∈ as → argsNotBound es ab = true) →
                armCaptureSafeAlts sv sj p as = true →
                evalAlts P k ρ₁ (K₁ ++ J₁_pre ++ J₂_base) key (substProjArmAlts p ci es as) (substProjArmOpt p ci es d) =
                  evalAlts P k ρ₂ (K₂ ++ J₂_base) key as d := by
              intro as; induction as with
              | nil =>
                intro hsz _ _ _
                cases d with
                | none => simp only [substProjArmAlts, substProjArmOpt, evalAlts]
                | some dc =>
                  simp only [substProjArmAlts, substProjArmOpt, evalAlts]
                  simp only [onlyDestructuredOpt] at hOd
                  exact ih dc ρ₁ ρ₂ K₁ K₂ sv sj (by simp [Code.optSize] at hsz; omega)
                    hOd.2 (hNbOpt dc rfl) hCs.2 hPre hAg hP hEs hK
              | cons alt rest iha =>
                obtain ⟨ak, ab⟩ := alt
                intro hsz hOdA hNbA hCsA
                simp only [onlyDestructuredAlts, Bool.and_eq_true] at hOdA
                simp only [armCaptureSafeAlts, Bool.and_eq_true] at hCsA
                simp only [substProjArmAlts, evalAlts]
                split
                · exact ih ab ρ₁ ρ₂ K₁ K₂ sv sj (by simp [Code.altsSize] at hsz; omega)
                    hOdA.1 (hNbA ak ab List.mem_cons_self) hCsA.1 hPre hAg hP hEs hK
                · exact iha (by simp [Code.altsSize] at hsz; omega) hOdA.2
                    (fun ak' ab' hm' => hNbA ak' ab' (List.mem_cons_of_mem _ hm')) hCsA.2
            exact hAlts alts (by simp [Code.size] at hm; omega) hOd.1 hNbAlts hCs.1.2
    | ret a =>
      simp only [onlyDestructured, Bool.not_eq_true'] at hOd
      simp only [armCaptureSafe] at hCs
      simp only [substProjArm, eval, evalArg_disjoint hAg hOd hCs]
    | tcall g as =>
      simp only [onlyDestructured, Bool.not_eq_true'] at hOd
      simp only [armCaptureSafe] at hCs
      simp only [substProjArm, eval, evalArgs_disjoint hAg hOd hCs]
    | trap => simp only [substProjArm, eval]

private theorem eval_substProjArm (P : Program) (p : Var) (ci : CtorInfo) (es : List Arg) (vs : List Val)
    (hnn : isNonNatCtor P.known ci = true) (hlenE : es.length = ci.arity)
    (J₂_base J₁_pre : List JEntry) :
    ∀ (k : Nat) (arm : Code) (ρ₁ ρ₂ : Env) (K₁ K₂ : List JEntry) (sv sj : Src.NatSet),
      onlyDestructured p ci arm = true → argsNotBound es arm = true → armCaptureSafe sv sj p arm = true →
      (∀ e ∈ J₁_pre, sj.contains e.id = false → ∃ e' ∈ K₁, e'.id = e.id) →
      (∀ z, z ≠ p → sv.contains z = false → ρ₁.get? z = ρ₂.get? z) →
      ρ₂.get? p = some (.ctor ci vs) → evalArgs ρ₁ es = some vs →
      JArmList p ci es vs J₁_pre K₁ K₂ →
      eval P k ρ₁ (K₁ ++ J₁_pre ++ J₂_base) (substProjArm p ci es arm) =
        eval P k ρ₂ (K₂ ++ J₂_base) arm := by
  intro k; induction k with
  | zero =>
    intro arm ρ₁ ρ₂ K₁ K₂ sv sj hOd hNb hCs hPre hAg hP hEs hK
    exact eval_substProjArm_step P p ci es vs hnn hlenE J₂_base J₁_pre 0 (fun _ h => nomatch h)
      (arm.size + jweight K₂) arm ρ₁ ρ₂ K₁ K₂ sv sj (Nat.le_refl _) hOd hNb hCs hPre hAg hP hEs hK
  | succ k ih =>
    intro arm ρ₁ ρ₂ K₁ K₂ sv sj hOd hNb hCs hPre hAg hP hEs hK
    exact eval_substProjArm_step P p ci es vs hnn hlenE J₂_base J₁_pre (k + 1)
      (fun k0 hk => by cases hk; exact ih)
      (arm.size + jweight K₂) arm ρ₁ ρ₂ K₁ K₂ sv sj (Nat.le_refl _) hOd hNb hCs hPre hAg hP hEs hK

private theorem checkCaseJmps_isSome_monotone_aux {known : Lam.Known} {j : JoinId} {p : Var}
    {alts : List Alt} {d : Option Code} :
    ∀ (n : Nat) (c : Code) (cenv : CtorEnv) (sv sj : Src.NatSet) (c1 c2 : List (Key.CtorKey × Nat)),
      c.size ≤ n →
      (checkCaseJmps known j p alts d cenv sv sj c1 c).isSome = true →
      (checkCaseJmps known j p alts d cenv sv sj c2 c).isSome = true := by
  intro n; induction n with
  | zero => intro c _ _ _ _ _ hsz; cases c <;> simp [Code.size] at hsz
  | succ n ihn =>
    intro c cenv sv sj c1 c2 hsz h
    cases c with
    | bind x r k =>
      have hk : k.size ≤ n := by simp [Code.size] at hsz; omega
      cases r with
      | ctor ci es => exact ihn k _ _ _ c1 c2 hk h
      | arg _ | proj _ _ _ | prim _ _ | call _ _ => exact ihn k _ _ _ c1 c2 hk h
    | jp j' ps _ b k =>
      simp only [checkCaseJmps] at h ⊢
      by_cases hje : (j' == j) = true
      · simp [hje] at h
      · simp only [hje, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hb1 : checkCaseJmps known j p alts d (cenvKillAll cenv ps) (insertAllSet sv ps) (sj.insert j') c1 b with
        | none => simp [hb1] at h
        | some cnt1 =>
          simp only [hb1] at h
          have hb2 := ihn b _ _ _ c1 c2 (by simp [Code.size] at hsz; omega) (by rw [hb1]; rfl)
          cases h2 : checkCaseJmps known j p alts d (cenvKillAll cenv ps) (insertAllSet sv ps) (sj.insert j') c2 b with
          | none => simp [h2] at hb2
          | some cnt2 => exact ihn k _ _ _ cnt1 cnt2 (by simp [Code.size] at hsz; omega) h
    | jmp j' as =>
      simp only [checkCaseJmps] at h ⊢
      by_cases hje : (j' == j) = true
      · simp only [hje, ↓reduceIte] at h ⊢
        cases as with
        | nil => simp at h
        | cons a rest =>
          cases rest with
          | cons _ _ => simp at h
          | nil =>
            cases a with
            | lit _ | erased => simp at h
            | var z =>
              cases hl : lookupCtor z cenv with
              | none => simp [hl] at h
              | some ce =>
                obtain ⟨ci, es⟩ := ce; simp only [hl] at h ⊢
                cases hf : findAlt ci.key alts d with
                | none => simp [hf] at h
                | some arm =>
                  simp only [hf] at h ⊢
                  split at h <;> simp_all
      · simp only [hje, Bool.false_eq_true, ↓reduceIte]; rfl
    | case _ altsC dC =>
      simp only [checkCaseJmps] at h ⊢
      have hAlts : ∀ (as : List Alt) (a1 a2 : List (Key.CtorKey × Nat)),
          Code.altsSize as ≤ n →
          (checkCaseJmpsAlts known j p alts d cenv sv sj a1 as).isSome = true →
          (checkCaseJmpsAlts known j p alts d cenv sv sj a2 as).isSome = true := by
        intro as; induction as with
        | nil => intro _ _ _ _; rfl
        | cons alt rest iha =>
          obtain ⟨_, ab⟩ := alt
          intro a1 a2 hsza ha
          simp only [checkCaseJmpsAlts] at ha ⊢
          cases hb1 : checkCaseJmps known j p alts d cenv sv sj a1 ab with
          | none => simp [hb1] at ha
          | some cnt1 =>
            simp only [hb1] at ha
            have hb2 := ihn ab cenv sv sj a1 a2 (by simp [Code.altsSize] at hsza; omega) (by rw [hb1]; rfl)
            cases h2 : checkCaseJmps known j p alts d cenv sv sj a2 ab with
            | none => simp [h2] at hb2
            | some cnt2 => exact iha cnt1 cnt2 (by simp [Code.altsSize] at hsza; omega) ha
      cases ha1 : checkCaseJmpsAlts known j p alts d cenv sv sj c1 altsC with
      | none => simp [ha1] at h
      | some cnt1 =>
        simp only [ha1] at h
        have ha2 := hAlts altsC c1 c2 (by simp [Code.size] at hsz; omega) (by rw [ha1]; rfl)
        cases h2 : checkCaseJmpsAlts known j p alts d cenv sv sj c2 altsC with
        | none => simp [h2] at ha2
        | some cnt2 =>
          cases dC with
          | none => rfl
          | some dc => exact ihn dc cenv sv sj cnt1 cnt2 (by simp [Code.size, Code.optSize] at hsz; omega) h
    | ret _ | tcall _ _ | trap => rfl

private theorem checkCaseJmps_isSome_monotone {known : Lam.Known} {j : JoinId} {p : Var}
    {alts : List Alt} {d : Option Code} {c : Code} {cenv : CtorEnv} {sv sj : Src.NatSet}
    {c1 c2 : List (Key.CtorKey × Nat)}
    (h : (checkCaseJmps known j p alts d cenv sv sj c1 c).isSome = true) :
    (checkCaseJmps known j p alts d cenv sv sj c2 c).isSome = true :=
  checkCaseJmps_isSome_monotone_aux c.size c cenv sv sj c1 c2 (Nat.le_refl _) h

private def JCaseEnt (P : Program) (j : JoinId) (p : Var) (alts : List Alt) (d : Option Code)
    (ρ₀ : Env) (K₁_suf : List JEntry) (e₁ e₂ : JEntry) : Prop :=
  e₁.id = e₂.id ∧ e₁.id ≠ j ∧ e₁.charged = e₂.charged ∧ e₁.isRec = e₂.isRec ∧
    e₁.params = e₂.params ∧ e₁.env = e₂.env ∧
    ∃ cenv' sv' sj',
      CenvAllOk P.known cenv' e₁.env ∧
      (∀ z, sv'.contains z = false → e₁.env.get? z = ρ₀.get? z) ∧
      (∀ e ∈ K₁_suf, sj'.contains e.id = true) ∧
      (checkCaseJmps P.known j p alts d (cenvKillAll cenv' e₁.params)
        (insertAllSet sv' e₁.params) sj' [] e₂.body).isSome = true ∧
      e₁.body = rewriteCaseJmps P.known j p alts d (cenvKillAll cenv' e₁.params) e₂.body

private inductive JCaseList (P : Program) (j : JoinId) (p : Var) (alts : List Alt) (d : Option Code)
    (ρ₀ : Env) : List JEntry → List JEntry → Prop
  | nil : JCaseList P j p alts d ρ₀ [] []
  | cons {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry} :
      JCaseEnt P j p alts d ρ₀ (e₁.after r₁) e₁ e₂ →
      JCaseList P j p alts d ρ₀ r₁ r₂ →
      JCaseList P j p alts d ρ₀ (e₁ :: r₁) (e₂ :: r₂)

private theorem jCaseList_lookup {P j p alts d ρ₀} (j' : JoinId) :
    ∀ {K₁ K₂ : List JEntry}, JCaseList P j p alts d ρ₀ K₁ K₂ →
      match lookupJ j' K₁, lookupJ j' K₂ with
      | none, none => True
      | some (e₁, r₁), some (e₂, r₂) =>
        JCaseEnt P j p alts d ρ₀ (e₁.after r₁) e₁ e₂ ∧ JCaseList P j p alts d ρ₀ r₁ r₂
      | _, _ => False
  | [], [], .nil => trivial
  | e₁ :: r₁, e₂ :: r₂, .cons he hr => by
    simp only [lookupJ, he.1]
    by_cases heq : e₂.id = j'
    · simp only [heq, ↓reduceIte]; exact ⟨he, hr⟩
    · simp only [heq, ↓reduceIte]; exact jCaseList_lookup j' hr

private theorem jCaseList_ne_j {P j p alts d ρ₀} :
    ∀ {K₁ K₂ : List JEntry}, JCaseList P j p alts d ρ₀ K₁ K₂ →
      (∀ e ∈ K₁, e.id ≠ j) ∧ (∀ e ∈ K₂, e.id ≠ j)
  | [], [], .nil => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | e₁ :: r₁, e₂ :: r₂, .cons he hr => by
    obtain ⟨h1, h2⟩ := jCaseList_ne_j hr
    refine ⟨fun e hm => ?_, fun e hm => ?_⟩
    · rcases List.mem_cons.mp hm with rfl | ht; exact he.2.1; exact h1 e ht
    · rcases List.mem_cons.mp hm with rfl | ht; exact he.1 ▸ he.2.1; exact h2 e ht

private theorem jCaseList_after {P j p alts d ρ₀} {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JCaseEnt P j p alts d ρ₀ (e₁.after r₁) e₁ e₂) (hr : JCaseList P j p alts d ρ₀ r₁ r₂) :
    JCaseList P j p alts d ρ₀ (e₁.after r₁) (e₂.after r₂) := by
  unfold JEntry.after
  cases hrec1 : e₁.isRec with
  | false =>
    have hrec2 : e₂.isRec = false := he.2.2.2.1.symm.trans hrec1
    simp only [hrec2, Bool.false_eq_true, ↓reduceIte]; exact hr
  | true =>
    have hrec2 : e₂.isRec = true := he.2.2.2.1.symm.trans hrec1
    simp only [hrec2, ↓reduceIte]
    have hRest := he.2.2.2.2.2.2
    simp only [JEntry.after, hrec1, ↓reduceIte] at hRest ⊢
    refine .cons ?_ hr
    refine ⟨he.1, he.2.1, rfl, rfl, he.2.2.2.2.1, he.2.2.2.2.2.1, ?_⟩
    simpa [JEntry.after, hrec1] using hRest

private theorem eval_rewriteCaseJmps_step (P : Program) (j : JoinId) (p : Var)
    (alts : List Alt) (d : Option Code) (ρ₀ : Env) (J₀ : List JEntry) (k : Nat) :
    let eJ : JEntry := { id := j, charged := false, env := ρ₀, params := [p], body := .case p alts d, isRec := false }
    (∀ k0, k = k0 + 1 →
      ∀ (c : Code) (ρ : Env) (cenv : CtorEnv) (sv sj : Src.NatSet) (K₁ K₂ : List JEntry),
        CenvAllOk P.known cenv ρ →
        (∀ z, sv.contains z = false → ρ.get? z = ρ₀.get? z) →
        (∀ e ∈ K₁, sj.contains e.id = true) →
        (checkCaseJmps P.known j p alts d cenv sv sj [] c).isSome = true →
        JCaseList P j p alts d ρ₀ K₁ K₂ →
        eval P k0 ρ (K₁ ++ J₀) (rewriteCaseJmps P.known j p alts d cenv c) =
          eval P k0 ρ (K₂ ++ eJ :: J₀) c) →
    ∀ (m : Nat) (c : Code) (ρ : Env) (cenv : CtorEnv) (sv sj : Src.NatSet) (K₁ K₂ : List JEntry),
      c.size + jweight K₂ ≤ m →
      CenvAllOk P.known cenv ρ →
      (∀ z, sv.contains z = false → ρ.get? z = ρ₀.get? z) →
      (∀ e ∈ K₁, sj.contains e.id = true) →
      (checkCaseJmps P.known j p alts d cenv sv sj [] c).isSome = true →
      JCaseList P j p alts d ρ₀ K₁ K₂ →
      eval P k ρ (K₁ ++ J₀) (rewriteCaseJmps P.known j p alts d cenv c) =
        eval P k ρ (K₂ ++ eJ :: J₀) c := by
  intro eJ hSmall m; induction m with
  | zero => intro c _ _ _ _ _ K₂ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c ρ cenv sv sj K₁ K₂ hm hCenv hAg0 hSj hChk hK
    cases c with
    | bind x r body =>
      have hbsz : body.size + jweight K₂ ≤ m := by simp [Code.size] at hm; omega
      have hAgIns : ∀ v z, (sv.insert x).contains z = false → (ρ.insert x v).get? z = ρ₀.get? z := by
        intro v z hnot
        have hzx : z ≠ x := by intro heq; subst heq; rw [nm_contains_insert_self] at hnot; cases hnot
        rw [nm_get?_insert_ne hzx]; rw [nm_contains_insert_ne hzx] at hnot; exact hAg0 z hnot
      cases r with
      | ctor ci es =>
        simp only [rewriteCaseJmps, eval, evalRhs]
        cases hes : evalArgs ρ es with
        | none => rfl
        | some vs =>
          dsimp only
          by_cases hlen : vs.length = ci.arity
          · simp only [hlen, ↓reduceIte]
            simp only [checkCaseJmps] at hChk
            exact ih body (ρ.insert x (.ctor ci vs)) (cenvBindAny P.known cenv x ci es)
              (sv.insert x) sj K₁ K₂ hbsz (cenvAllOk_bindAny hCenv x ci es hes)
              (hAgIns (.ctor ci vs)) hSj hChk hK
          · simp only [hlen, ↓reduceIte]
      | call g as =>
        simp only [rewriteCaseJmps, eval]
        cases evalArgs ρ as with
        | none => rfl
        | some vs =>
          dsimp only
          cases evalCall P k g vs with
          | ok v =>
            simp only [checkCaseJmps] at hChk
            exact ih body (ρ.insert x v) (cenvKill cenv x) (sv.insert x) sj K₁ K₂ hbsz
              (cenvAllOk_kill hCenv x v) (hAgIns v) hSj hChk hK
          | timeout | resource _ | trap | stuck => rfl
      | arg _ | proj _ _ _ | prim _ _ =>
        simp only [rewriteCaseJmps, eval]
        cases evalRhs P ρ _ with
        | ok v =>
          simp only [checkCaseJmps] at hChk
          exact ih body (ρ.insert x v) (cenvKill cenv x) (sv.insert x) sj K₁ K₂ hbsz
            (cenvAllOk_kill hCenv x v) (hAgIns v) hSj hChk hK
        | timeout | resource _ | trap | stuck => rfl
    | jp j' ps rec b body =>
      simp only [checkCaseJmps] at hChk
      by_cases hjeq : j' = j
      · subst hjeq; simp at hChk
      · have hneB : (j' == j) = false := beq_eq_false_iff_ne.mpr hjeq
        simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hChk
        cases hcb : checkCaseJmps P.known j p alts d (cenvKillAll cenv ps) (insertAllSet sv ps) (sj.insert j') [] b with
        | none => simp [hcb] at hChk
        | some c1 =>
          simp only [hcb] at hChk
          have hck := checkCaseJmps_isSome_monotone (c1 := c1) (c2 := []) hChk
          simp only [rewriteCaseJmps, eval]
          let e₁ : JEntry := { id := j', charged := false, env := ρ, params := ps, body := rewriteCaseJmps P.known j p alts d (cenvKillAll cenv ps) b, isRec := rec }
          let e₂ : JEntry := { id := j', charged := false, env := ρ, params := ps, body := b, isRec := rec }
          have hsz : body.size + jweight (e₂ :: K₂) ≤ m := by
            simp [Code.size, jweight, JEntry.weight, e₂] at hm ⊢; omega
          have hSjNew : ∀ e ∈ e₁ :: K₁, (sj.insert j').contains e.id = true := by
            intro e he; rcases List.mem_cons.mp he with rfl | ht
            · exact nm_contains_insert_self sj j'
            · by_cases hej : e.id = j'
              · rw [hej]; exact nm_contains_insert_self sj j'
              · rw [nm_contains_insert_ne hej]; exact hSj e ht
          have hSjAfter : ∀ e ∈ e₁.after K₁, (sj.insert j').contains e.id = true := by
            unfold JEntry.after; cases rec with
            | false =>
              intro e he; by_cases hej : e.id = j'
              · rw [hej]; exact nm_contains_insert_self sj j'
              · rw [nm_contains_insert_ne hej]; exact hSj e he
            | true =>
              intro e he; rcases List.mem_cons.mp he with rfl | ht
              · exact nm_contains_insert_self sj j'
              · by_cases hej : e.id = j'
                · rw [hej]; exact nm_contains_insert_self sj j'
                · rw [nm_contains_insert_ne hej]; exact hSj e ht
          have hEnt : JCaseEnt P j p alts d ρ₀ (e₁.after K₁) e₁ e₂ :=
            ⟨rfl, hjeq, rfl, rfl, rfl, rfl, cenv, sv, sj.insert j', hCenv, hAg0, hSjAfter, by rw [hcb]; rfl, rfl⟩
          exact ih body ρ cenv sv (sj.insert j') (e₁ :: K₁) (e₂ :: K₂) hsz hCenv hAg0 hSjNew hck (.cons hEnt hK)
    | jmp j' as =>
      by_cases hjeq : j' = j
      · subst hjeq
        simp only [checkCaseJmps, beq_self_eq_true, ↓reduceIte] at hChk
        cases as with
        | nil => simp at hChk
        | cons a rest =>
          cases rest with
          | cons _ _ => simp at hChk
          | nil =>
            cases a with
            | lit _ | erased => simp at hChk
            | var z =>
              cases hl : lookupCtor z cenv with
              | none => simp [hl] at hChk
              | some ce =>
                obtain ⟨ci, es⟩ := ce
                simp only [hl] at hChk
                cases hf : findAlt ci.key alts d with
                | none => simp [hf] at hChk
                | some arm =>
                  simp only [hf] at hChk
                  split at hChk
                  · next hcond =>
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                    obtain ⟨⟨⟨hOd, hNb⟩, hCs⟩, _⟩ := hcond
                    obtain ⟨_, hnn, hlenE, vs, hEs, hz⟩ := cenvAllOk_lookup hCenv hl
                    simp only [rewriteCaseJmps, beq_self_eq_true, ↓reduceIte, hl, hf]
                    have hNotK2 := (jCaseList_ne_j hK).2
                    have hluEJ : lookupJ j' (eJ :: J₀) = some (eJ, J₀) := by simp [lookupJ, eJ]
                    rw [eval, lookupJ_append_none hNotK2, hluEJ]
                    simp only [eJ, evalArgs, Arg.eval, hz, List.length_singleton, ↓reduceIte,
                      JEntry.after, bindAll, eval, nm_get?_insert_self,
                      asCtor_nonNat hnn, evalAlts_eq_findAlt, hf]
                    have hPre : ∀ e ∈ K₁, sj.contains e.id = false → ∃ e' ∈ ([] : List JEntry), e'.id = e.id := by
                      intro e he hnot; rw [hSj e he] at hnot; cases hnot
                    have hAgArm : ∀ z, z ≠ p → sv.contains z = false →
                        ρ.get? z = (ρ₀.insert p (.ctor ci vs)).get? z := by
                      intro z hzp hnot; rw [nm_get?_insert_ne hzp]; exact hAg0 z hnot
                    simpa [List.nil_append] using eval_substProjArm P p ci es vs hnn hlenE J₀ K₁ k arm ρ
                      (ρ₀.insert p (.ctor ci vs)) [] [] sv sj hOd hNb hCs hPre hAgArm
                      (nm_get?_insert_self ρ₀ p _) hEs .nil
                  · simp at hChk
      · have hneB : (j' == j) = false := beq_eq_false_iff_ne.mpr hjeq
        simp only [rewriteCaseJmps, hneB, Bool.false_eq_true, ↓reduceIte, eval]
        have hlu := jCaseList_lookup j' hK
        cases hl1 : lookupJ j' K₁ with
        | some p1 =>
          obtain ⟨e₁, r₁⟩ := p1; rw [hl1] at hlu
          cases hl2 : lookupJ j' K₂ with
          | none => rw [hl2] at hlu; exact False.elim hlu
          | some p2 =>
            obtain ⟨e₂, r₂⟩ := p2; rw [hl2] at hlu
            obtain ⟨he, hr⟩ := hlu
            rw [lookupJ_append_some hl1, lookupJ_append_some hl2]
            cases evalArgs ρ as with
            | none => rfl
            | some vsA =>
              dsimp only
              rw [← he.2.2.2.2.1, ← he.2.2.1, ← he.2.2.2.2.2.1]
              by_cases hlen : vsA.length = e₁.params.length
              · simp only [hlen, ↓reduceIte]
                obtain ⟨cenv', sv', sj', hCenvB, hAgB0, hSjB, hChkB, hBodyB⟩ := he.2.2.2.2.2.2
                rw [hBodyB, jentry_after_append, jentry_after_append]
                have hAgB : ∀ z, (insertAllSet sv' e₁.params).contains z = false →
                    (bindAll e₁.env e₁.params vsA).get? z = ρ₀.get? z := by
                  intro z hnot
                  rw [contains_insertAllSet, Bool.or_eq_false_iff] at hnot
                  rw [bindAll_get?_not_mem hnot.1]; exact hAgB0 z hnot.2
                cases hch : e₁.charged with
                | true =>
                  cases k with
                  | zero => rfl
                  | succ k0 =>
                    exact hSmall k0 rfl e₂.body _ _ _ _ (e₁.after r₁) (e₂.after r₂)
                      (cenvAllOk_killAll hCenvB e₁.params vsA) hAgB hSjB hChkB (jCaseList_after he hr)
                | false =>
                  have hw := lookupJ_weight j' hl2
                  have hwa := e₂.jweight_after r₂
                  have hch2 : e₂.charged = false := he.2.2.1.symm.trans hch
                  exact ih e₂.body _ _ _ _ (e₁.after r₁) (e₂.after r₂)
                    (by simp [Code.size, JEntry.weight, hch2] at hm hw hwa ⊢; omega)
                    (cenvAllOk_killAll hCenvB e₁.params vsA) hAgB hSjB hChkB (jCaseList_after he hr)
              · simp only [hlen, ↓reduceIte]
        | none =>
          rw [hl1] at hlu
          cases hl2 : lookupJ j' K₂ with
          | some _ => rw [hl2] at hlu; exact False.elim hlu
          | none =>
            have hNotK1 := lookupJ_none_not_mem hl1
            have hNotK2 := lookupJ_none_not_mem hl2
            rw [lookupJ_append_none hNotK1, lookupJ_append_none hNotK2]
            have hluEJ : lookupJ j' (eJ :: J₀) = lookupJ j' J₀ := by simp [lookupJ, eJ, Ne.symm hjeq]
            rw [hluEJ]
    | case s altsC dC =>
      simp only [checkCaseJmps] at hChk
      cases ha1 : checkCaseJmpsAlts P.known j p alts d cenv sv sj [] altsC with
      | none => simp [ha1] at hChk
      | some c1 =>
        simp only [ha1] at hChk
        simp only [rewriteCaseJmps, eval]
        cases ρ.get? s with
        | none => rfl
        | some v =>
          dsimp only
          cases v.asCtor P.known with
          | none => rfl
          | some kv =>
            obtain ⟨key, _⟩ := kv; dsimp only
            have hAlts : ∀ (as : List Alt) (cnt0 : List (Key.CtorKey × Nat)),
                Code.altsSize as + Code.optSize dC + jweight K₂ ≤ m →
                (checkCaseJmpsAlts P.known j p alts d cenv sv sj cnt0 as).isSome = true →
                evalAlts P k ρ (K₁ ++ J₀) key (rewriteCaseJmpsAlts P.known j p alts d cenv as)
                  (rewriteCaseJmpsOpt P.known j p alts d cenv dC) =
                  evalAlts P k ρ (K₂ ++ eJ :: J₀) key as dC := by
              intro as; induction as with
              | nil =>
                intro _ hsz _
                cases dC with
                | none => simp only [rewriteCaseJmpsAlts, rewriteCaseJmpsOpt, evalAlts]
                | some dc =>
                  simp only [rewriteCaseJmpsAlts, rewriteCaseJmpsOpt, evalAlts]
                  have hdc := checkCaseJmps_isSome_monotone (c1 := c1) (c2 := []) hChk
                  exact ih dc ρ cenv sv sj K₁ K₂ (by simp [Code.optSize] at hsz; omega)
                    hCenv hAg0 hSj hdc hK
              | cons alt rest iha =>
                obtain ⟨ak, ab⟩ := alt
                intro cnt0 hsz ha
                simp only [checkCaseJmpsAlts] at ha
                cases hab : checkCaseJmps P.known j p alts d cenv sv sj cnt0 ab with
                | none => simp [hab] at ha
                | some cnt1 =>
                  simp only [hab] at ha
                  simp only [rewriteCaseJmpsAlts, evalAlts]
                  split
                  · have hab0 := checkCaseJmps_isSome_monotone (c1 := cnt0) (c2 := []) (by rw [hab]; rfl)
                    exact ih ab ρ cenv sv sj K₁ K₂ (by simp [Code.altsSize] at hsz; omega)
                      hCenv hAg0 hSj hab0 hK
                  · exact iha cnt1 (by simp [Code.altsSize] at hsz; omega) ha
            exact hAlts altsC [] (by simp [Code.size] at hm; omega) (by rw [ha1]; rfl)
    | ret _ | tcall _ _ | trap => simp only [rewriteCaseJmps, eval]

private theorem eval_rewriteCaseJmps (P : Program) (j : JoinId) (p : Var)
    (alts : List Alt) (d : Option Code) (ρ₀ : Env) (J₀ : List JEntry) :
    let eJ : JEntry := { id := j, charged := false, env := ρ₀, params := [p], body := .case p alts d, isRec := false }
    ∀ (k : Nat) (c : Code) (ρ : Env) (cenv : CtorEnv) (sv sj : Src.NatSet) (K₁ K₂ : List JEntry),
      CenvAllOk P.known cenv ρ →
      (∀ z, sv.contains z = false → ρ.get? z = ρ₀.get? z) →
      (∀ e ∈ K₁, sj.contains e.id = true) →
      (checkCaseJmps P.known j p alts d cenv sv sj [] c).isSome = true →
      JCaseList P j p alts d ρ₀ K₁ K₂ →
      eval P k ρ (K₁ ++ J₀) (rewriteCaseJmps P.known j p alts d cenv c) =
        eval P k ρ (K₂ ++ eJ :: J₀) c := by
  intro eJ k; induction k with
  | zero =>
    intro c ρ cenv sv sj K₁ K₂ hC hA hS hCk hK
    exact eval_rewriteCaseJmps_step P j p alts d ρ₀ J₀ 0 (fun _ h => nomatch h)
      (c.size + jweight K₂) c ρ cenv sv sj K₁ K₂ (Nat.le_refl _) hC hA hS hCk hK
  | succ k ih =>
    intro c ρ cenv sv sj K₁ K₂ hC hA hS hCk hK
    exact eval_rewriteCaseJmps_step P j p alts d ρ₀ J₀ (k + 1)
      (fun k0 hk => by cases hk; exact ih)
      (c.size + jweight K₂) c ρ cenv sv sj K₁ K₂ (Nat.le_refl _) hC hA hS hCk hK

private def JFoldCase (P : Program) (e₁ e₂ : JEntry) : Prop :=
  e₁.id = e₂.id ∧ e₁.charged = e₂.charged ∧ e₁.isRec = e₂.isRec ∧
    e₁.params = e₂.params ∧ e₁.env = e₂.env ∧
    ∃ cenv, CenvAllOk P.known cenv e₁.env ∧
      e₂.body = foldCaseJpCode P.known (cenvKillAll cenv e₁.params) e₁.body

private theorem jFoldCase_after {P : Program} {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JFoldCase P e₁ e₂) (hr : Forall2 (JFoldCase P) r₁ r₂) :
    Forall2 (JFoldCase P) (e₁.after r₁) (e₂.after r₂) := by
  unfold JEntry.after
  cases h1 : e₁.isRec with
  | false =>
    have h2 : e₂.isRec = false := he.2.2.1.symm.trans h1
    simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact hr
  | true =>
    have h2 : e₂.isRec = true := he.2.2.1.symm.trans h1
    simp only [h2, ↓reduceIte]
    exact .cons ⟨he.1, rfl, rfl, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2⟩ hr

private theorem foldCaseJpProg_step (P : Program) (k : Nat)
    (hCall : ∀ g vs, evalCall (foldCaseJpProg P) k g vs = evalCall P k g vs)
    (hSmall : ∀ k0, k = k0 + 1 →
      ∀ (c : Code) (ρ : Env) (cenv : CtorEnv) (J₁ J₂ : List JEntry),
        CenvAllOk P.known cenv ρ → Forall2 (JFoldCase P) J₁ J₂ →
        eval (foldCaseJpProg P) k0 ρ J₂ (foldCaseJpCode P.known cenv c) = eval P k0 ρ J₁ c) :
    ∀ (m : Nat) (c : Code) (ρ : Env) (cenv : CtorEnv) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      CenvAllOk P.known cenv ρ → Forall2 (JFoldCase P) J₁ J₂ →
      eval (foldCaseJpProg P) k ρ J₂ (foldCaseJpCode P.known cenv c) = eval P k ρ J₁ c := by
  intro m; induction m with
  | zero => intro c _ _ J₁ _ hm _ _; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c ρ cenv J₁ J₂ hm hCenv hJ
    cases c with
    | bind x r body =>
      have hbsz : body.size + jweight J₁ ≤ m := by simp [Code.size] at hm; omega
      cases r with
      | ctor ci es =>
        simp only [foldCaseJpCode, eval, evalRhs]
        cases hes : evalArgs ρ es with
        | none => rfl
        | some vs =>
          dsimp only
          by_cases hlen : vs.length = ci.arity
          · simp only [hlen, ↓reduceIte]
            exact ih body (ρ.insert x (.ctor ci vs)) (cenvBindAny P.known cenv x ci es)
              J₁ J₂ hbsz (cenvAllOk_bindAny hCenv x ci es hes) hJ
          · simp only [hlen, ↓reduceIte]
      | call g as =>
        simp only [foldCaseJpCode, eval, hCall]
        cases evalArgs ρ as with
        | none => rfl
        | some vs =>
          dsimp only
          cases evalCall P k g vs with
          | ok v => exact ih body (ρ.insert x v) (cenvKill cenv x) J₁ J₂ hbsz (cenvAllOk_kill hCenv x v) hJ
          | timeout | resource _ | trap | stuck => rfl
      | arg _ | proj _ _ _ | prim _ _ =>
        simp only [foldCaseJpCode, eval, evalRhs_same_meta (foldCaseJpProg_ctors P) (foldCaseJpProg_known P)]
        cases evalRhs P ρ _ with
        | ok v => exact ih body (ρ.insert x v) (cenvKill cenv x) J₁ J₂ hbsz (cenvAllOk_kill hCenv x v) hJ
        | timeout | resource _ | trap | stuck => rfl
    | jp j ps rec b body =>
      simp only [foldCaseJpCode]
      have hsz : body.size + jweight ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: J₁) ≤ m := by
        simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega
      have hBase : eval (foldCaseJpProg P) k ρ J₂
          (.jp j ps rec (foldCaseJpCode P.known (cenvKillAll cenv ps) b) (foldCaseJpCode P.known cenv body)) =
          eval P k ρ J₁ (.jp j ps rec b body) := by
        simp only [eval]
        exact ih body ρ cenv _ _ hsz hCenv (.cons ⟨rfl, rfl, rfl, rfl, rfl, cenv, hCenv, rfl⟩ hJ)
      cases rec with
      | true => exact hBase
      | false =>
        cases ps with
        | nil => exact hBase
        | cons p psRest =>
          cases psRest with
          | cons _ _ => exact hBase
          | nil =>
            cases hb1 : foldCaseJpCode P.known (cenvKillAll cenv [p]) b with
            | case s alts d =>
              dsimp only
              split
              · next hsp =>
                simp only [beq_iff_eq] at hsp; subst s
                cases hchk : checkCaseJmps P.known j p alts d cenv .leaf .leaf [] (foldCaseJpCode P.known cenv body) with
                | none => simpa [hb1] using hBase
                | some cnts =>
                  dsimp only
                  split
                  · have hRw := eval_rewriteCaseJmps (foldCaseJpProg P) j p alts d ρ J₂ k
                      (foldCaseJpCode P.known cenv body) ρ cenv .leaf .leaf [] []
                      hCenv (fun _ _ => rfl) (fun _ h => nomatch h) (by simp [foldCaseJpProg_known, hchk]) .nil
                    simp only [List.nil_append, foldCaseJpProg_known] at hRw
                    rw [hb1] at hBase
                    have hJp : eval (foldCaseJpProg P) k ρ
                        ({ id := j, charged := false, env := ρ, params := [p], body := .case p alts d, isRec := false } :: J₂)
                        (foldCaseJpCode P.known cenv body) =
                        eval (foldCaseJpProg P) k ρ J₂ (.jp j [p] false (.case p alts d) (foldCaseJpCode P.known cenv body)) := by
                      simp only [eval]
                    exact (hRw.trans hJp).trans hBase
                  · simpa [hb1] using hBase
              · simpa [hb1] using hBase
            | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap =>
              simpa [hb1] using hBase
    | jmp j as =>
      simp only [foldCaseJpCode, eval]
      have hlu := lookupJ_forall2 (fun _ _ h => h.1) j hJ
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
          cases evalArgs ρ as with
          | none => rfl
          | some vs =>
            dsimp only
            rw [← he.2.2.2.1, ← he.2.1, ← he.2.2.2.2.1]
            by_cases hlen : vs.length = e₁.params.length
            · simp only [hlen, ↓reduceIte]
              obtain ⟨ce, hCe, hBd⟩ := he.2.2.2.2.2
              rw [hBd]
              cases hch : e₁.charged with
              | true =>
                cases k with
                | zero => rfl
                | succ k0 =>
                  exact hSmall k0 rfl e₁.body _ _ (e₁.after r₁) (e₂.after r₂)
                    (cenvAllOk_killAll hCe e₁.params vs) (jFoldCase_after he hr)
              | false =>
                have hw := lookupJ_weight j hl1
                have hwa := e₁.jweight_after r₁
                exact ih e₁.body _ _ (e₁.after r₁) (e₂.after r₂)
                  (by simp [Code.size, JEntry.weight, hch] at hm hw hwa ⊢; omega)
                  (cenvAllOk_killAll hCe e₁.params vs) (jFoldCase_after he hr)
            · simp only [hlen, ↓reduceIte]
    | case s alts d =>
      simp only [foldCaseJpCode, eval, foldCaseJpProg_known]
      cases ρ.get? s with
      | none => rfl
      | some v =>
        dsimp only
        cases v.asCtor P.known with
        | none => rfl
        | some kv =>
          obtain ⟨key, _⟩ := kv; dsimp only
          have hAlts : ∀ (as : List Alt),
              Code.altsSize as + Code.optSize d + jweight J₁ ≤ m →
              evalAlts (foldCaseJpProg P) k ρ J₂ key (foldCaseJpAlts P.known cenv as) (foldCaseJpOpt P.known cenv d) =
                evalAlts P k ρ J₁ key as d := by
            intro as; induction as with
            | nil =>
              intro hsz
              cases d with
              | none => simp only [foldCaseJpAlts, foldCaseJpOpt, evalAlts]
              | some dc =>
                simp only [foldCaseJpAlts, foldCaseJpOpt, evalAlts]
                exact ih dc ρ cenv J₁ J₂ (by simp [Code.optSize] at hsz; omega) hCenv hJ
            | cons alt rest iha =>
              obtain ⟨ak, ab⟩ := alt
              intro hsz
              simp only [foldCaseJpAlts, evalAlts]
              split
              · exact ih ab ρ cenv J₁ J₂ (by simp [Code.altsSize] at hsz; omega) hCenv hJ
              · exact iha (by simp [Code.altsSize] at hsz; omega)
          exact hAlts alts (by simp [Code.size] at hm; omega)
    | ret _ => simp only [foldCaseJpCode, eval]
    | tcall g as => simp only [foldCaseJpCode, eval, hCall]
    | trap => simp only [foldCaseJpCode, eval]

private theorem foldCaseJpProg_ind (P : Program) :
    ∀ (k : Nat),
      (∀ (c : Code) (ρ : Env) (cenv : CtorEnv) (J₁ J₂ : List JEntry),
        CenvAllOk P.known cenv ρ → Forall2 (JFoldCase P) J₁ J₂ →
        eval (foldCaseJpProg P) k ρ J₂ (foldCaseJpCode P.known cenv c) = eval P k ρ J₁ c) ∧
      (∀ (g : FunId) (vs : List Val),
        evalCall (foldCaseJpProg P) k g vs = evalCall P k g vs) := by
  intro k; induction k with
  | zero =>
    have hCall : ∀ g vs, evalCall (foldCaseJpProg P) 0 g vs = evalCall P 0 g vs := by
      intro g vs; simp only [evalCall, foldCaseJpProg, map_fun?]
      cases P.fun? g with
      | none => rfl
      | some fd => simp [foldCaseJpFun]
    exact ⟨fun c ρ cenv J₁ J₂ hC hJ =>
      foldCaseJpProg_step P 0 hCall (fun _ h => nomatch h) (c.size + jweight J₁) c ρ cenv J₁ J₂ (Nat.le_refl _) hC hJ,
      hCall⟩
  | succ k ih =>
    have hCall : ∀ g vs, evalCall (foldCaseJpProg P) (k + 1) g vs = evalCall P (k + 1) g vs := by
      intro g vs
      simp only [evalCall, foldCaseJpProg, map_fun?]
      cases P.fun? g with
      | none => rfl
      | some fd =>
        simp only [Option.map_some, foldCaseJpFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          exact ih.1 fd.body (bindAll .leaf (fd.params.map (·.1)) vs) [] [] [] (fun _ _ _ h => nomatch h) .nil
        · simp only [hlen, ↓reduceIte]
    exact ⟨fun c ρ cenv J₁ J₂ hC hJ =>
      foldCaseJpProg_step P (k + 1) hCall (fun k0 hk => by cases hk; exact ih.1)
        (c.size + jweight J₁) c ρ cenv J₁ J₂ (Nat.le_refl _) hC hJ,
      hCall⟩

theorem foldCaseJpProg_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (foldCaseJpProg P) i) :=
  sim_of_call_eq (foldCaseJpProg_exports P)
    (fun f => by simp only [foldCaseJpProg, map_fun?]; cases P.fun? f <;> simp [foldCaseJpFun])
    (fun k g vs => (foldCaseJpProg_ind P k).2 g vs) i

/-! ## Stage 1C: Soundness of `unpackTopJpProg` -/

theorem unpackTopJpProg_size (P : Program) : (unpackTopJpProg P).size = P.size := rfl
theorem unpackTopJpProg_exports (P : Program) : (unpackTopJpProg P).exports = P.exports := rfl
theorem unpackTopJpProg_ctors (P : Program) : (unpackTopJpProg P).ctors = P.ctors := rfl
theorem unpackTopJpProg_known (P : Program) : (unpackTopJpProg P).known = P.known := rfl

private theorem unpackTopJpCode_nextV_le_aux {known : Lam.Known} :
    ∀ (n : Nat) (c : Code) (cenv : CtorEnv) (v0 v1 : Nat) (c' : Code),
      c.size ≤ n → unpackTopJpCode known cenv v0 c = (c', v1) → v0 ≤ v1 := by
  intro n; induction n with
  | zero => intro c _ _ _ _ hsz; cases c <;> simp [Code.size] at hsz
  | succ n ihn =>
    intro c cenv v0 v1 c' hsz h
    cases c with
    | bind x r k =>
      cases r with
      | ctor ci es =>
        simp only [unpackTopJpCode] at h
        cases h1 : unpackTopJpCode known (cenvBind known cenv x ci es) v0 k with
        | mk k' v' =>
          simp only [h1, Prod.mk.injEq] at h
          exact h.2 ▸ ihn k _ v0 v' k' (by simp [Code.size] at hsz; omega) h1
      | arg _ | proj _ _ _ | prim _ _ | call _ _ =>
        simp only [unpackTopJpCode] at h
        cases h1 : unpackTopJpCode known (cenvKill cenv x) v0 k with
        | mk k' v' =>
          simp only [h1, Prod.mk.injEq] at h
          exact h.2 ▸ ihn k _ v0 v' k' (by simp [Code.size] at hsz; omega) h1
    | jp j ps rec b k =>
      simp only [unpackTopJpCode] at h
      cases hb : unpackTopJpCode known (cenvKillAll cenv ps) v0 b with
      | mk b1 v1' =>
        cases hk : unpackTopJpCode known cenv v1' k with
        | mk k1 v2' =>
          simp only [hb, hk] at h
          have hle1 := ihn b _ v0 v1' b1 (by simp [Code.size] at hsz; omega) hb
          have hle2 := ihn k _ v1' v2' k1 (by simp [Code.size] at hsz; omega) hk
          cases rec with
          | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h; omega
          | false =>
            simp only [Bool.not_false, ↓reduceIte] at h
            cases hf : findTopUnpackParam known cenv j ps b1 k1 with
            | none => simp only [hf, Prod.mk.injEq] at h; omega
            | some r => obtain ⟨idx, p, ci⟩ := r; simp only [hf, Prod.mk.injEq] at h; omega
    | case s alts d =>
      simp only [unpackTopJpCode] at h
      have hAlts : ∀ (as : List Alt) (a0 a1 : Nat) (as' : List Alt),
          Code.altsSize as ≤ n → unpackTopJpAlts known cenv a0 as = (as', a1) → a0 ≤ a1 := by
        intro as; induction as with
        | nil => intro a0 a1 _ _ ha; simp only [unpackTopJpAlts, Prod.mk.injEq] at ha; omega
        | cons alt rest iha =>
          obtain ⟨ak, ab⟩ := alt
          intro a0 a1 _ hsza ha
          simp only [unpackTopJpAlts] at ha
          cases h1 : unpackTopJpCode known cenv a0 ab with
          | mk ab' va =>
            cases h2 : unpackTopJpAlts known cenv va rest with
            | mk r' vr =>
              simp only [h1, h2, Prod.mk.injEq] at ha
              exact Nat.le_trans (ihn ab cenv a0 va ab' (by simp [Code.altsSize] at hsza; omega) h1)
                (ha.2 ▸ iha va vr r' (by simp [Code.altsSize] at hsza; omega) h2)
      cases ha : unpackTopJpAlts known cenv v0 alts with
      | mk alts' va =>
        cases hd : unpackTopJpOpt known cenv va d with
        | mk d' vd =>
          simp only [ha, hd, Prod.mk.injEq] at h
          have h1 := hAlts alts v0 va alts' (by simp [Code.size] at hsz; omega) ha
          have h2 : va ≤ vd := by
            cases d with
            | none => simp only [unpackTopJpOpt, Prod.mk.injEq] at hd; omega
            | some dc =>
              simp only [unpackTopJpOpt] at hd
              cases h3 : unpackTopJpCode known cenv va dc with
              | mk dc' vdc =>
                simp only [h3, Prod.mk.injEq] at hd
                exact hd.2 ▸ ihn dc cenv va vdc dc' (by simp [Code.size, Code.optSize] at hsz; omega) h3
          omega
    | jmp _ _ | ret _ | tcall _ _ | trap =>
      simp only [unpackTopJpCode, Prod.mk.injEq] at h; omega

private theorem unpackTopJpCode_nextV_le {known : Lam.Known} {c : Code} {cenv : CtorEnv}
    {v0 v1 : Nat} {c' : Code} (h : unpackTopJpCode known cenv v0 c = (c', v1)) : v0 ≤ v1 :=
  unpackTopJpCode_nextV_le_aux c.size c cenv v0 v1 c' (Nat.le_refl _) h

private theorem jpVarBoundList_append {l1 l2 : List Var} {b : Nat}
    (h1 : jpVarBoundList l1 ≤ b) (h2 : jpVarBoundList l2 ≤ b) :
    jpVarBoundList (l1 ++ l2) ≤ b := by
  induction l1 with
  | nil => exact h2
  | cons a r ih =>
    simp only [List.cons_append, jpVarBoundList, Nat.max_le] at h1 ⊢
    exact ⟨h1.1, ih h1.2⟩

private theorem jpVarBoundArgs_append {l1 l2 : List Arg} {b : Nat}
    (h1 : jpVarBoundArgs l1 ≤ b) (h2 : jpVarBoundArgs l2 ≤ b) :
    jpVarBoundArgs (l1 ++ l2) ≤ b := by
  induction l1 with
  | nil => exact h2
  | cons a r ih =>
    simp only [List.cons_append, jpVarBoundArgs, Nat.max_le] at h1 ⊢
    exact ⟨h1.1, ih h1.2⟩

private theorem jpVarBoundList_freshVars (base ar : Nat) :
    jpVarBoundList (freshVars base ar) ≤ base + ar := by
  have hGen : ∀ (l : List Nat), (∀ n ∈ l, n < ar) → jpVarBoundList (l.map (base + ·)) ≤ base + ar := by
    intro l; induction l with
    | nil => intro _; exact Nat.zero_le _
    | cons a rest ih =>
      intro hm
      have ha : a < ar := hm a List.mem_cons_self
      simp only [List.map_cons, jpVarBoundList, Nat.max_le]
      exact ⟨by omega, ih (fun n hn => hm n (List.mem_cons_of_mem _ hn))⟩
  exact hGen (List.range ar) (fun n hn => List.mem_range.mp hn)

private theorem jpVarBoundList_replaceAt {idx : Nat} {repl ps : List Var} {b : Nat}
    (hr : jpVarBoundList repl ≤ b) (hp : jpVarBoundList ps ≤ b) :
    jpVarBoundList (replaceAt idx repl ps) ≤ b := by
  induction idx generalizing ps with
  | zero =>
    cases ps with
    | nil => exact Nat.zero_le _
    | cons _ rest =>
      simp only [jpVarBoundList, Nat.max_le] at hp
      exact jpVarBoundList_append hr hp.2
  | succ n ihn =>
    cases ps with
    | nil => exact Nat.zero_le _
    | cons a rest =>
      simp only [replaceAt, jpVarBoundList, Nat.max_le] at hp ⊢
      exact ⟨hp.1, ihn hp.2⟩

private theorem jpVarBoundArgs_replaceAt {idx : Nat} {repl xs : List Arg} {b : Nat}
    (hr : jpVarBoundArgs repl ≤ b) (hx : jpVarBoundArgs xs ≤ b) :
    jpVarBoundArgs (replaceAt idx repl xs) ≤ b := by
  induction idx generalizing xs with
  | zero =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons _ rest =>
      simp only [jpVarBoundArgs, Nat.max_le] at hx
      exact jpVarBoundArgs_append hr hx.2
  | succ n ihn =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons a rest =>
      simp only [replaceAt, jpVarBoundArgs, Nat.max_le] at hx ⊢
      exact ⟨hx.1, ihn hx.2⟩

private theorem jpVarBoundArg_subst {al : Src.NatMap Var} {a : Arg} {b : Nat}
    (hal : ∀ x v, al.get? x = some v → v < b) (ha : jpVarBoundArg a ≤ b) :
    jpVarBoundArg (substVarArg al a) ≤ b := by
  cases a with
  | lit _ | erased => exact Nat.zero_le _
  | var x =>
    simp only [substVarArg, Src.NatMap.getD]
    cases hg : al.get? x with
    | none => simpa using ha
    | some v => simp only [Option.getD_some, jpVarBoundArg]; exact hal x v hg

private theorem jpVarBoundArgs_subst {al : Src.NatMap Var} {as : List Arg} {b : Nat}
    (hal : ∀ x v, al.get? x = some v → v < b) (h : jpVarBoundArgs as ≤ b) :
    jpVarBoundArgs (substVarArgs al as) ≤ b := by
  induction as with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    simp only [substVarArgs, jpVarBoundArgs, Nat.max_le] at h ⊢
    exact ⟨jpVarBoundArg_subst hal h.1, ih h.2⟩

private theorem jpVarBoundRhs_subst {al : Src.NatMap Var} {r : Rhs} {b : Nat}
    (hal : ∀ x v, al.get? x = some v → v < b) (hr : jpVarBoundRhs r ≤ b) :
    jpVarBoundRhs (substVarRhs al r) ≤ b := by
  cases r with
  | arg a => exact jpVarBoundArg_subst hal hr
  | ctor _ as | call _ as | prim _ as => exact jpVarBoundArgs_subst hal hr
  | proj y _ _ =>
    simp only [substVarRhs, jpVarBoundRhs, Src.NatMap.getD]
    cases hg : al.get? y with
    | none => simpa [jpVarBoundRhs] using hr
    | some v => simp only [Option.getD_some]; exact hal y v hg

private theorem eraseAllVar_bound {al : Src.NatMap Var} {ps : List Var} {b : Nat}
    (hal : ∀ x v, al.get? x = some v → v < b) :
    ∀ x v, (eraseAllVar al ps).get? x = some v → v < b := by
  induction ps generalizing al with
  | nil => exact hal
  | cons q qs ihp =>
    apply ihp
    intro x v hg
    by_cases hxq : x = q
    · subst hxq; simp [nm_get?_erase_self] at hg
    · rw [nm_get?_erase_ne hxq] at hg; exact hal x v hg

private theorem jpVarBoundCode_unpackBody_aux {p : Var} {ci : CtorInfo} {v2 : Nat} :
    ∀ (n : Nat) (c : Code) (al : Src.NatMap Var),
      c.size ≤ n →
      onlyDestructured p ci c = true →
      (∀ x v, al.get? x = some v → v < v2 + ci.arity) →
      jpVarBoundCode c ≤ v2 + ci.arity →
      jpVarBoundCode (unpackBody p ci v2 al c) ≤ v2 + ci.arity := by
  intro n; induction n with
  | zero => intro c _ hsz; cases c <;> simp [Code.size] at hsz
  | succ n ihn =>
    intro c al hsz hOd hal hb
    cases c with
    | bind x r k =>
      simp only [jpVarBoundCode, Nat.max_le] at hb
      cases r with
      | proj y ck m =>
        simp only [onlyDestructured, Bool.and_eq_true, bne_iff_ne] at hOd
        simp only [unpackBody]
        by_cases hyp : y = p
        · subst hyp
          simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOd ⊢
          apply ihn k (al.insert x (v2 + m)) (by simp [Code.size] at hsz; omega) hOd.2 _ hb.2.2
          intro z v hg
          by_cases hzx : z = x
          · subst hzx; rw [nm_get?_insert_self] at hg; cases hg; exact Nat.add_lt_add_left hOd.1.2.2 v2
          · rw [nm_get?_insert_ne hzx] at hg; exact hal z v hg
        · have hne : (y == p) = false := beq_eq_false_iff_ne.mpr hyp
          simp only [hne, Bool.false_eq_true, ↓reduceIte, jpVarBoundCode, Nat.max_le]
          refine ⟨hb.1, ?_, ihn k (al.erase x) (by simp [Code.size] at hsz; omega) hOd.2 (fun z v hg => by
            by_cases hzx : z = x
            · subst hzx; simp [nm_get?_erase_self] at hg
            · rw [nm_get?_erase_ne hzx] at hg; exact hal z v hg) hb.2.2⟩
          simp only [jpVarBoundRhs, Src.NatMap.getD]
          cases hg : al.get? y with
          | none => simpa [jpVarBoundRhs] using hb.2.1
          | some v => simp only [Option.getD_some]; exact hal y v hg
      | arg _ | ctor _ _ | call _ _ | prim _ _ =>
        simp only [onlyDestructured, Bool.and_eq_true] at hOd
        simp only [unpackBody, jpVarBoundCode, Nat.max_le]
        exact ⟨hb.1, jpVarBoundRhs_subst hal hb.2.1, ihn k (al.erase x) (by simp [Code.size] at hsz; omega) hOd.2
          (fun z v hg => by
            by_cases hzx : z = x
            · subst hzx; simp [nm_get?_erase_self] at hg
            · rw [nm_get?_erase_ne hzx] at hg; exact hal z v hg) hb.2.2⟩
    | jp j ps rec b k =>
      simp only [onlyDestructured, Bool.and_eq_true] at hOd
      simp only [unpackBody, jpVarBoundCode, Nat.max_le] at hb ⊢
      exact ⟨hb.1,
        ihn b (eraseAllVar al ps) (by simp [Code.size] at hsz; omega) hOd.1.2 (eraseAllVar_bound hal) hb.2.1,
        ihn k al (by simp [Code.size] at hsz; omega) hOd.2 hal hb.2.2⟩
    | jmp _ as => simp only [unpackBody, jpVarBoundCode] at hb ⊢; exact jpVarBoundArgs_subst hal hb
    | ret a => simp only [unpackBody, jpVarBoundCode] at hb ⊢; exact jpVarBoundArg_subst hal hb
    | tcall _ as => simp only [unpackBody, jpVarBoundCode] at hb ⊢; exact jpVarBoundArgs_subst hal hb
    | trap => simp only [unpackBody, jpVarBoundCode]; exact Nat.zero_le _
    | case s alts d =>
      simp only [jpVarBoundCode, Nat.max_le] at hb
      simp only [unpackBody]
      by_cases hsp : s = p
      · subst s
        simp only [beq_self_eq_true, ↓reduceIte]
        simp only [onlyDestructured, beq_self_eq_true, ↓reduceIte] at hOd
        have hFind : ∀ (as : List Alt), Code.altsSize as + Code.optSize d ≤ n →
            onlyDestructuredFindAlt p ci as d = true →
            jpVarBoundAlts as ≤ v2 + ci.arity →
            jpVarBoundCode (unpackBodyFindAlt p ci v2 al as d) ≤ v2 + ci.arity := by
          intro as; induction as with
          | nil =>
            intro hsza hOdF _
            cases d with
            | none => simp [onlyDestructuredFindAlt] at hOdF
            | some dc =>
              simp only [onlyDestructuredFindAlt] at hOdF
              simp only [unpackBodyFindAlt]
              exact ihn dc al (by simp [Code.optSize] at hsza; omega) hOdF hal hb.2.2
          | cons alt rest iha =>
            obtain ⟨ak, ab⟩ := alt
            intro hsza hOdF hba
            simp only [onlyDestructuredFindAlt] at hOdF
            simp only [jpVarBoundAlts, Nat.max_le] at hba
            simp only [unpackBodyFindAlt]
            split
            · next heq =>
              simp only [heq, ↓reduceIte] at hOdF
              exact ihn ab al (by simp [Code.altsSize] at hsza; omega) hOdF hal hba.1
            · next hne =>
              simp only [hne, ↓reduceIte] at hOdF
              exact iha (by simp [Code.altsSize] at hsza; omega) hOdF hba.2
        exact hFind alts (by simp [Code.size] at hsz; omega) hOd hb.2.1
      · have hne : (s == p) = false := beq_eq_false_iff_ne.mpr hsp
        simp only [hne, Bool.false_eq_true, ↓reduceIte, jpVarBoundCode, Nat.max_le]
        simp only [onlyDestructured, hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hOd
        have hAlts : ∀ (as : List Alt), Code.altsSize as ≤ n →
            onlyDestructuredAlts p ci as = true → jpVarBoundAlts as ≤ v2 + ci.arity →
            jpVarBoundAlts (unpackBodyAlts p ci v2 al as) ≤ v2 + ci.arity := by
          intro as; induction as with
          | nil => intro _ _ _; simp only [unpackBodyAlts, jpVarBoundAlts]; exact Nat.zero_le _
          | cons alt rest iha =>
            obtain ⟨ak, ab⟩ := alt
            intro hsza hOdA hba
            simp only [onlyDestructuredAlts, Bool.and_eq_true] at hOdA
            simp only [jpVarBoundAlts, unpackBodyAlts, Nat.max_le] at hba ⊢
            exact ⟨ihn ab al (by simp [Code.altsSize] at hsza; omega) hOdA.1 hal hba.1,
              iha (by simp [Code.altsSize] at hsza; omega) hOdA.2 hba.2⟩
        refine ⟨?_, hAlts alts (by simp [Code.size] at hsz; omega) hOd.1 hb.2.1, ?_⟩
        · simp only [Src.NatMap.getD]
          cases hg : al.get? s with
          | none => simpa using hb.1
          | some v => simp only [Option.getD_some]; exact hal s v hg
        · cases d with
          | none => simp only [unpackBodyOpt, jpVarBoundOpt]; exact Nat.zero_le _
          | some dc =>
            simp only [unpackBodyOpt, jpVarBoundOpt]
            exact ihn dc al (by simp [Code.size, Code.optSize] at hsz; omega)
              (by simpa [onlyDestructuredOpt] using hOd.2) hal hb.2.2

private theorem jpVarBoundCode_unpackBody {p : Var} {ci : CtorInfo} {v2 : Nat} {al : Src.NatMap Var} {c : Code}
    (hOd : onlyDestructured p ci c = true)
    (hal : ∀ x v, al.get? x = some v → v < v2 + ci.arity)
    (hb : jpVarBoundCode c ≤ v2 + ci.arity) :
    jpVarBoundCode (unpackBody p ci v2 al c) ≤ v2 + ci.arity :=
  jpVarBoundCode_unpackBody_aux c.size c al (Nat.le_refl _) hOd hal hb

private theorem lookupCtor_mem {z : Var} {ci : CtorInfo} {es : List Arg} :
    ∀ {ce : CtorEnv}, lookupCtor z ce = some (ci, es) → (z, ci, es) ∈ ce
  | [], h => by cases h
  | (w, ci0, es0) :: t, h => by
    simp only [lookupCtor] at h
    split at h
    · next heq =>
      simp only [beq_iff_eq] at heq; subst heq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookupCtor_mem h)

private theorem jpVarBoundCode_rewriteJmp_aux {known : Lam.Known} {j idx : Nat} {ci : CtorInfo} {b : Nat} :
    ∀ (n : Nat) (c : Code) (cenv : CtorEnv),
      c.size ≤ n →
      (∀ w ci' es, (w, ci', es) ∈ cenv → jpVarBoundArgs es ≤ b) →
      jpVarBoundCode c ≤ b →
      jpVarBoundCode (rewriteJmp known j idx ci cenv c) ≤ b := by
  intro n; induction n with
  | zero => intro c _ hsz; cases c <;> simp [Code.size] at hsz
  | succ n ihn =>
    intro c cenv hsz hce hb
    cases c with
    | bind x r k =>
      simp only [jpVarBoundCode, Nat.max_le] at hb
      cases r with
      | ctor ci' es =>
        simp only [rewriteJmp, jpVarBoundCode, Nat.max_le]
        refine ⟨hb.1, hb.2.1, ihn k _ (by simp [Code.size] at hsz; omega) ?_ hb.2.2⟩
        intro w ci'' es'' hm
        unfold cenvBind at hm
        split at hm
        · rcases List.mem_cons.mp hm with heq | ht
          · cases heq; exact hb.2.1
          · exact hce w ci'' es'' (List.mem_filter.mp ht).1
        · exact hce w ci'' es'' (List.mem_filter.mp hm).1
      | arg _ | proj _ _ _ | prim _ _ | call _ _ =>
        simp only [rewriteJmp, jpVarBoundCode, Nat.max_le]
        exact ⟨hb.1, hb.2.1, ihn k _ (by simp [Code.size] at hsz; omega)
          (fun w ci'' es'' hm => hce w ci'' es'' (List.mem_filter.mp hm).1) hb.2.2⟩
    | jp j' ps rec body k =>
      simp only [rewriteJmp, jpVarBoundCode, Nat.max_le] at hb ⊢
      exact ⟨hb.1,
        ihn body _ (by simp [Code.size] at hsz; omega)
          (fun w ci'' es'' hm => hce w ci'' es'' (List.mem_filter.mp hm).1) hb.2.1,
        ihn k _ (by simp [Code.size] at hsz; omega) hce hb.2.2⟩
    | jmp j' as =>
      simp only [rewriteJmp]
      split
      · cases hidx : as[idx]? with
        | none => exact hb
        | some a =>
          cases a with
          | lit _ | erased => exact hb
          | var z =>
            dsimp only
            cases hl : lookupCtor z cenv with
            | none => exact hb
            | some r =>
              obtain ⟨ci', es⟩ := r
              dsimp only; split
              · simp only [jpVarBoundCode] at hb ⊢
                exact jpVarBoundArgs_replaceAt (hce z ci' es (lookupCtor_mem hl)) hb
              · exact hb
      · exact hb
    | case s alts d =>
      simp only [rewriteJmp, jpVarBoundCode, Nat.max_le] at hb ⊢
      have hAlts : ∀ (as : List Alt), Code.altsSize as ≤ n → jpVarBoundAlts as ≤ b →
          jpVarBoundAlts (rewriteJmpAlts known j idx ci cenv as) ≤ b := by
        intro as; induction as with
        | nil => intro _ _; exact Nat.zero_le _
        | cons alt rest iha =>
          obtain ⟨ak, ab⟩ := alt
          intro hsza hba; simp only [rewriteJmpAlts, jpVarBoundAlts, Nat.max_le] at hba ⊢
          exact ⟨ihn ab cenv (by simp [Code.altsSize] at hsza; omega) hce hba.1,
            iha (by simp [Code.altsSize] at hsza; omega) hba.2⟩
      refine ⟨hb.1, hAlts alts (by simp [Code.size] at hsz; omega) hb.2.1, ?_⟩
      cases d with
      | none => exact Nat.zero_le _
      | some dc => exact ihn dc cenv (by simp [Code.size, Code.optSize] at hsz; omega) hce hb.2.2
    | ret _ | tcall _ _ | trap => exact hb

private theorem jpVarBoundCode_rewriteJmp {known : Lam.Known} {j idx : Nat} {ci : CtorInfo}
    {cenv : CtorEnv} {b : Nat} {c : Code}
    (hce : ∀ w ci' es, (w, ci', es) ∈ cenv → jpVarBoundArgs es ≤ b)
    (hb : jpVarBoundCode c ≤ b) :
    jpVarBoundCode (rewriteJmp known j idx ci cenv c) ≤ b :=
  jpVarBoundCode_rewriteJmp_aux c.size c cenv (Nat.le_refl _) hce hb

private theorem findTopUnpackParam_spec {known : Lam.Known} {cenv : CtorEnv} {j : JoinId}
    {ps : List Var} {b k : Code} {idx : Nat} {p : Var} {ci : CtorInfo}
    (h : findTopUnpackParam known cenv j ps b k = some (idx, p, ci)) :
    allDistinct ps = true ∧ ps[idx]? = some p ∧ isNonNatCtor known ci = true ∧
      onlyDestructured p ci b = true ∧ checkJmps known j ps.length idx ci cenv k = true := by
  unfold findTopUnpackParam at h
  split at h
  · next hdist =>
    have hAux : ∀ {n : Nat} {l : List Var},
        findTopUnpackParamAux known cenv j ps.length b k n l = some (idx, p, ci) →
        n ≤ idx ∧ l[idx - n]? = some p ∧ isNonNatCtor known ci = true ∧
          onlyDestructured p ci b = true ∧ checkJmps known j ps.length idx ci cenv k = true := by
      intro n l; induction l generalizing n with
      | nil => intro ha; cases ha
      | cons q qs ihq =>
        intro ha; unfold findTopUnpackParamAux at ha
        split at ha
        · cases hin : inferJpCtor known j ps.length n cenv k with
          | none =>
            simp only [hin] at ha
            obtain ⟨hle, hget, hnn, hOd, hChk⟩ := ihq ha
            have hsub : idx - n = (idx - (n + 1)) + 1 := by omega
            exact ⟨by omega, by rw [hsub]; exact hget, hnn, hOd, hChk⟩
          | some ci0 =>
            simp only [hin] at ha; split at ha
            · next hcond =>
              simp only [Option.some.injEq, Prod.mk.injEq] at ha
              obtain ⟨rfl, rfl, rfl⟩ := ha
              simp only [Bool.and_eq_true] at hcond
              exact ⟨Nat.le_refl _, by simp, hcond.1.1.2, hcond.1.2, hcond.2⟩
            · obtain ⟨hle, hget, hnn, hOd, hChk⟩ := ihq ha
              have hsub : idx - n = (idx - (n + 1)) + 1 := by omega
              exact ⟨by omega, by rw [hsub]; exact hget, hnn, hOd, hChk⟩
        · obtain ⟨hle, hget, hnn, hOd, hChk⟩ := ihq ha
          have hsub : idx - n = (idx - (n + 1)) + 1 := by omega
          exact ⟨by omega, by rw [hsub]; exact hget, hnn, hOd, hChk⟩
    obtain ⟨_, hget, hnn, hOd, hChk⟩ := hAux h
    exact ⟨hdist, by simpa using hget, hnn, hOd, hChk⟩
  · cases h

private theorem jpVarBoundCode_unpackTopJp_aux {known : Lam.Known} :
    ∀ (n : Nat) (c : Code) (cenv : CtorEnv) (v0 v1 : Nat) (c' : Code),
      c.size ≤ n →
      (∀ w ci' es, (w, ci', es) ∈ cenv → jpVarBoundArgs es ≤ v0) →
      jpVarBoundCode c ≤ v0 →
      unpackTopJpCode known cenv v0 c = (c', v1) →
      jpVarBoundCode c' ≤ v1 := by
  intro n; induction n with
  | zero => intro c _ _ _ _ hsz; cases c <;> simp [Code.size] at hsz
  | succ n ihn =>
    intro c cenv v0 v1 c' hsz hce hb h
    cases c with
    | bind x r k =>
      simp only [jpVarBoundCode, Nat.max_le] at hb
      cases r with
      | ctor ci es =>
        simp only [unpackTopJpCode] at h
        cases h1 : unpackTopJpCode known (cenvBind known cenv x ci es) v0 k with
        | mk k' v' =>
          simp only [h1, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          have hle := unpackTopJpCode_nextV_le h1
          have hce' : ∀ w ci' es', (w, ci', es') ∈ cenvBind known cenv x ci es → jpVarBoundArgs es' ≤ v0 := by
            intro w ci' es' hm; unfold cenvBind at hm; split at hm
            · rcases List.mem_cons.mp hm with heq | ht
              · cases heq; exact hb.2.1
              · exact hce w ci' es' (List.mem_filter.mp ht).1
            · exact hce w ci' es' (List.mem_filter.mp hm).1
          simp only [jpVarBoundCode, Nat.max_le]
          exact ⟨Nat.le_trans hb.1 hle, Nat.le_trans hb.2.1 hle,
            ihn k _ v0 v' k' (by simp [Code.size] at hsz; omega) hce' hb.2.2 h1⟩
      | arg _ | proj _ _ _ | prim _ _ | call _ _ =>
        simp only [unpackTopJpCode] at h
        cases h1 : unpackTopJpCode known (cenvKill cenv x) v0 k with
        | mk k' v' =>
          simp only [h1, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          have hle := unpackTopJpCode_nextV_le h1
          simp only [jpVarBoundCode, Nat.max_le]
          exact ⟨Nat.le_trans hb.1 hle, Nat.le_trans hb.2.1 hle,
            ihn k _ v0 v' k' (by simp [Code.size] at hsz; omega)
              (fun w ci' es' hm => hce w ci' es' (List.mem_filter.mp hm).1) hb.2.2 h1⟩
    | jp j ps rec b k =>
      simp only [jpVarBoundCode, Nat.max_le] at hb
      simp only [unpackTopJpCode] at h
      cases h1 : unpackTopJpCode known (cenvKillAll cenv ps) v0 b with
      | mk b1 v1' =>
        cases h2 : unpackTopJpCode known cenv v1' k with
        | mk k1 v2' =>
          simp only [h1, h2] at h
          have hle1 := unpackTopJpCode_nextV_le h1
          have hle2 := unpackTopJpCode_nextV_le h2
          have hb1 := ihn b _ v0 v1' b1 (by simp [Code.size] at hsz; omega)
            (fun w ci' es' hm => hce w ci' es' (List.mem_filter.mp hm).1) hb.2.1 h1
          have hk1 := ihn k _ v1' v2' k1 (by simp [Code.size] at hsz; omega)
            (fun w ci' es' hm => Nat.le_trans (hce w ci' es' hm) hle1)
            (Nat.le_trans hb.2.2 hle1) h2
          cases rec with
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [jpVarBoundCode, Nat.max_le]
            exact ⟨Nat.le_trans hb.1 (Nat.le_trans hle1 hle2), Nat.le_trans hb1 hle2, hk1⟩
          | false =>
            simp only [Bool.not_false, ↓reduceIte] at h
            cases hf : findTopUnpackParam known cenv j ps b1 k1 with
            | none =>
              simp only [hf, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              simp only [jpVarBoundCode, Nat.max_le]
              exact ⟨Nat.le_trans hb.1 (Nat.le_trans hle1 hle2), Nat.le_trans hb1 hle2, hk1⟩
            | some r =>
              obtain ⟨idx, p, ci⟩ := r
              simp only [hf, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              obtain ⟨_, _, _, hOd, _⟩ := findTopUnpackParam_spec hf
              simp only [jpVarBoundCode, Nat.max_le]
              refine ⟨jpVarBoundList_replaceAt (jpVarBoundList_freshVars v2' ci.arity)
                  (Nat.le_trans hb.1 (by omega)),
                jpVarBoundCode_unpackBody hOd (fun _ _ hg => by simp [Src.NatMap.get?] at hg)
                  (Nat.le_trans hb1 (by omega)),
                jpVarBoundCode_rewriteJmp (fun w ci' es' hm => Nat.le_trans (hce w ci' es' hm) (by omega))
                  (Nat.le_trans hk1 (by omega))⟩
    | case s alts d =>
      simp only [jpVarBoundCode, Nat.max_le] at hb
      simp only [unpackTopJpCode] at h
      have hAlts : ∀ (as : List Alt) (a0 a1 : Nat) (as' : List Alt),
          Code.altsSize as ≤ n →
          (∀ w ci' es, (w, ci', es) ∈ cenv → jpVarBoundArgs es ≤ a0) →
          jpVarBoundAlts as ≤ a0 → unpackTopJpAlts known cenv a0 as = (as', a1) →
          jpVarBoundAlts as' ≤ a1 ∧ a0 ≤ a1 := by
        intro as; induction as with
        | nil =>
          intro a0 a1 _ _ _ _ ha; simp only [unpackTopJpAlts, Prod.mk.injEq] at ha
          obtain ⟨rfl, rfl⟩ := ha; exact ⟨Nat.zero_le _, Nat.le_refl _⟩
        | cons alt rest iha =>
          obtain ⟨ak, ab⟩ := alt
          intro a0 a1 _ hsza hceA hba ha
          simp only [jpVarBoundAlts, Nat.max_le] at hba
          simp only [unpackTopJpAlts] at ha
          cases h1 : unpackTopJpCode known cenv a0 ab with
          | mk ab' va =>
            cases h2 : unpackTopJpAlts known cenv va rest with
            | mk r' vr =>
              simp only [h1, h2, Prod.mk.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
              have hle1 := unpackTopJpCode_nextV_le h1
              have hb1 := ihn ab cenv a0 va ab' (by simp [Code.altsSize] at hsza; omega) hceA hba.1 h1
              obtain ⟨hb2, hle2⟩ := iha va vr r' (by simp [Code.altsSize] at hsza; omega)
                (fun w ci' es hm => Nat.le_trans (hceA w ci' es hm) hle1)
                (Nat.le_trans hba.2 hle1) h2
              exact ⟨Nat.max_le.mpr ⟨Nat.le_trans hb1 hle2, hb2⟩, Nat.le_trans hle1 hle2⟩
      cases ha : unpackTopJpAlts known cenv v0 alts with
      | mk alts' va =>
        cases hd : unpackTopJpOpt known cenv va d with
        | mk d' vd =>
          simp only [ha, hd, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hba', hleA⟩ := hAlts alts v0 va alts' (by simp [Code.size] at hsz; omega) hce hb.2.1 ha
          have ⟨hbd', hleD⟩ : jpVarBoundOpt d' ≤ vd ∧ va ≤ vd := by
            cases d with
            | none =>
              simp only [unpackTopJpOpt, Prod.mk.injEq] at hd; obtain ⟨rfl, rfl⟩ := hd
              exact ⟨Nat.zero_le _, Nat.le_refl _⟩
            | some dc =>
              simp only [unpackTopJpOpt] at hd
              cases h3 : unpackTopJpCode known cenv va dc with
              | mk dc' vdc =>
                simp only [h3, Prod.mk.injEq] at hd; obtain ⟨rfl, rfl⟩ := hd
                exact ⟨ihn dc cenv va vdc dc' (by simp [Code.size, Code.optSize] at hsz; omega)
                  (fun w ci' es hm => Nat.le_trans (hce w ci' es hm) hleA)
                  (Nat.le_trans hb.2.2 hleA) h3, unpackTopJpCode_nextV_le h3⟩
          simp only [jpVarBoundCode, Nat.max_le]
          exact ⟨Nat.le_trans hb.1 (Nat.le_trans hleA hleD), Nat.le_trans hba' hleD, hbd'⟩
    | jmp _ _ | ret _ | tcall _ _ | trap =>
      simp only [unpackTopJpCode, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hb

private theorem jpVarBoundCode_unpackTopJp {known : Lam.Known} {c : Code} {cenv : CtorEnv}
    {v0 v1 : Nat} {c' : Code}
    (hce : ∀ w ci' es, (w, ci', es) ∈ cenv → jpVarBoundArgs es ≤ v0)
    (hb : jpVarBoundCode c ≤ v0) (h : unpackTopJpCode known cenv v0 c = (c', v1)) :
    jpVarBoundCode c' ≤ v1 :=
  jpVarBoundCode_unpackTopJp_aux c.size c cenv v0 v1 c' (Nat.le_refl _) hce hb h

private def JUnpackBody (p : Var) (ci : CtorInfo) (base : Nat) (vs : List Val) (e₁ e₂ : JEntry) : Prop :=
  e₁.id = e₂.id ∧ e₁.charged = e₂.charged ∧ e₁.isRec = e₂.isRec ∧
  e₁.params = e₂.params ∧ e₁.params.contains p = false ∧
  jpVarBoundList e₁.params ≤ base ∧ jpVarBoundCode e₁.body ≤ base ∧
  onlyDestructured p ci e₁.body = true ∧
  ∃ al', e₂.body = unpackBody p ci base (eraseAllVar al' e₁.params) e₁.body ∧
    (∀ x, x < base → x ≠ p → e₁.env.get? x = e₂.env.get? (al'.getD x x)) ∧
    (∀ x v, al'.get? x = some v → base ≤ v ∧ v < base + ci.arity) ∧
    (∀ m < ci.arity, e₂.env.get? (base + m) = vs[m]?) ∧
    e₁.env.get? p = some (.ctor ci vs)

private theorem jUnpackBody_after {p : Var} {ci : CtorInfo} {base : Nat} {vs : List Val}
    {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JUnpackBody p ci base vs e₁ e₂) (hr : Forall2 (JUnpackBody p ci base vs) r₁ r₂) :
    Forall2 (JUnpackBody p ci base vs) (e₁.after r₁) (e₂.after r₂) := by
  unfold JEntry.after
  cases h1 : e₁.isRec with
  | false =>
    have h2 : e₂.isRec = false := he.2.2.1.symm.trans h1
    simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact hr
  | true =>
    have h2 : e₂.isRec = true := he.2.2.1.symm.trans h1
    simp only [h2, ↓reduceIte]
    exact .cons ⟨he.1, rfl, rfl, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1,
      he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2⟩ hr

private theorem eval_unpackBody_step (P : Program) (p : Var) (ci : CtorInfo) (base : Nat) (vs : List Val)
    (hnn : isNonNatCtor P.known ci = true) (hlenV : vs.length = ci.arity) (J₀ : List JEntry) (k : Nat)
    (hSmall : ∀ k0, k = k0 + 1 →
      ∀ (c : Code) (al : Src.NatMap Var) (ρ₁ ρ₂ : Env) (K₁ K₂ : List JEntry),
        jpVarBoundCode c ≤ base →
        onlyDestructured p ci c = true →
        (∀ x, x < base → x ≠ p → ρ₁.get? x = ρ₂.get? (al.getD x x)) →
        (∀ x v, al.get? x = some v → base ≤ v ∧ v < base + ci.arity) →
        (∀ m < ci.arity, ρ₂.get? (base + m) = vs[m]?) →
        ρ₁.get? p = some (.ctor ci vs) →
        Forall2 (JUnpackBody p ci base vs) K₁ K₂ →
        eval P k0 ρ₂ (K₂ ++ J₀) (unpackBody p ci base al c) = eval P k0 ρ₁ (K₁ ++ J₀) c) :
    ∀ (m : Nat) (c : Code) (al : Src.NatMap Var) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      jpVarBoundCode c ≤ base →
      onlyDestructured p ci c = true →
      (∀ x, x < base → x ≠ p → ρ₁.get? x = ρ₂.get? (al.getD x x)) →
      (∀ x v, al.get? x = some v → base ≤ v ∧ v < base + ci.arity) →
      (∀ m < ci.arity, ρ₂.get? (base + m) = vs[m]?) →
      ρ₁.get? p = some (.ctor ci vs) →
      Forall2 (JUnpackBody p ci base vs) J₁ J₂ →
      eval P k ρ₂ (J₂ ++ J₀) (unpackBody p ci base al c) = eval P k ρ₁ (J₁ ++ J₀) c := by
  have hEvArg : ∀ {al : Src.NatMap Var} {ρ₁ ρ₂ : Env} {a : Arg},
      (∀ x, x < base → x ≠ p → ρ₁.get? x = ρ₂.get? (al.getD x x)) →
      jpVarBoundArg a ≤ base → argUsesVar p a = false →
      (substVarArg al a).eval ρ₂ = a.eval ρ₁ := by
    intro al ρ₁ ρ₂ a hAg hb hnp
    cases a with
    | lit _ | erased => rfl
    | var x =>
      simp only [argUsesVar, beq_eq_false_iff_ne] at hnp
      simp only [jpVarBoundArg] at hb
      simp only [substVarArg, Arg.eval]
      exact (hAg x (by omega) hnp).symm
  have hEvArgs : ∀ {al : Src.NatMap Var} {ρ₁ ρ₂ : Env} {as : List Arg},
      (∀ x, x < base → x ≠ p → ρ₁.get? x = ρ₂.get? (al.getD x x)) →
      jpVarBoundArgs as ≤ base → argsUseVar p as = false →
      evalArgs ρ₂ (substVarArgs al as) = evalArgs ρ₁ as := by
    intro al ρ₁ ρ₂ as; induction as with
    | nil => intro _ _ _; rfl
    | cons a rest iha =>
      intro hAg hb hnp
      simp only [jpVarBoundArgs, Nat.max_le] at hb
      simp only [argsUseVar, Bool.or_eq_false_iff] at hnp
      simp only [substVarArgs, evalArgs, hEvArg hAg hb.1 hnp.1, iha hAg hb.2 hnp.2]
  have hEvRhs : ∀ {al : Src.NatMap Var} {ρ₁ ρ₂ : Env} {r : Rhs},
      (∀ x, x < base → x ≠ p → ρ₁.get? x = ρ₂.get? (al.getD x x)) →
      jpVarBoundRhs r ≤ base → rhsUsesVar p r = false →
      evalRhs P ρ₂ (substVarRhs al r) = evalRhs P ρ₁ r := by
    intro al ρ₁ ρ₂ r hAg hb hnp
    cases r with
    | arg a => simp only [substVarRhs, evalRhs, hEvArg hAg hb hnp]
    | ctor ci' as => simp only [substVarRhs, evalRhs, hEvArgs hAg hb hnp]
    | prim op as => simp only [substVarRhs, evalRhs, hEvArgs hAg hb hnp]
    | proj y ck idx =>
      simp only [rhsUsesVar, beq_eq_false_iff_ne] at hnp
      simp only [jpVarBoundRhs] at hb
      simp only [substVarRhs, evalRhs, (hAg y (by omega) hnp).symm]
    | call _ _ => rfl
  intro m; induction m with
  | zero => intro c _ _ _ J₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c al ρ₁ ρ₂ J₁ J₂ hm hBnd hOd hAg hAl hFields hP hJ
    cases c with
    | bind x r body =>
      have hbsz : body.size + jweight J₁ ≤ m := by simp [Code.size] at hm; omega
      simp only [jpVarBoundCode, Nat.max_le] at hBnd
      have hNextKeep : ∀ v, x ≠ p →
          (∀ z, z < base → z ≠ p → (ρ₁.insert x v).get? z = (ρ₂.insert x v).get? ((al.erase x).getD z z)) ∧
          (∀ z w, (al.erase x).get? z = some w → base ≤ w ∧ w < base + ci.arity) ∧
          (∀ m < ci.arity, (ρ₂.insert x v).get? (base + m) = vs[m]?) ∧
          (ρ₁.insert x v).get? p = some (.ctor ci vs) := by
        intro v hxp
        refine ⟨fun z hz hzp => ?_, fun z w hg => ?_, fun m hm => ?_, by rw [nm_get?_insert_ne (Ne.symm hxp)]; exact hP⟩
        · by_cases hzx : z = x
          · subst hzx
            simp only [Src.NatMap.getD, nm_get?_erase_self, Option.getD_none, nm_get?_insert_self]
          · rw [nm_get?_insert_ne hzx]
            have hge : (al.erase x).getD z z = al.getD z z := by
              simp only [Src.NatMap.getD, nm_get?_erase_ne hzx]
            rw [hge]
            have hneX : al.getD z z ≠ x := by
              simp only [Src.NatMap.getD]
              cases hg : al.get? z with
              | none => simp only [Option.getD_none]; exact hzx
              | some w =>
                have hw := hAl z w hg
                simp only [Option.getD_some]
                exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hBnd.1) hw.1)
            rw [nm_get?_insert_ne hneX]; exact hAg z hz hzp
        · by_cases hzx : z = x
          · subst hzx; simp [nm_get?_erase_self] at hg
          · rw [nm_get?_erase_ne hzx] at hg; exact hAl z w hg
        · rw [nm_get?_insert_ne (by omega)]; exact hFields m hm
      cases r with
      | proj y ck idx =>
        simp only [onlyDestructured, Bool.and_eq_true, bne_iff_ne] at hOd
        obtain ⟨⟨hxp, hyOk⟩, hOdB⟩ := hOd
        simp only [unpackBody]
        by_cases hyp : y = p
        · subst hyp
          simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hyOk ⊢
          obtain ⟨rfl, hlt⟩ := hyOk
          simp only [eval, evalRhs, hP, asCtor_nonNat hnn, ↓reduceIte]
          have hvi : ∃ v, vs[idx]? = some v := by
            have h1 : idx < vs.length := by omega
            exact ⟨vs[idx], getElem?_pos vs idx h1⟩
          obtain ⟨v, hvi⟩ := hvi
          rw [hvi]; simp only [Result.ofOption]
          refine ih body (al.insert x (base + idx)) (ρ₁.insert x v) ρ₂ J₁ J₂ hbsz hBnd.2.2 hOdB ?_ ?_ hFields
            (by rw [nm_get?_insert_ne (Ne.symm hxp)]; exact hP) hJ
          · intro z hz hzp
            by_cases hzx : z = x
            · subst hzx
              rw [nm_get?_insert_self]
              simp only [Src.NatMap.getD, nm_get?_insert_self, Option.getD_some, hFields idx hlt, hvi]
            · rw [nm_get?_insert_ne hzx]
              simp only [Src.NatMap.getD, nm_get?_insert_ne hzx]
              exact hAg z hz hzp
          · intro z w hg
            by_cases hzx : z = x
            · subst hzx; rw [nm_get?_insert_self] at hg; cases hg
              exact ⟨Nat.le_add_right base idx, Nat.add_lt_add_left hlt base⟩
            · rw [nm_get?_insert_ne hzx] at hg; exact hAl z w hg
        · have hne : (y == p) = false := beq_eq_false_iff_ne.mpr hyp
          simp only [hne, Bool.false_eq_true, ↓reduceIte, eval]
          have hr : evalRhs P ρ₂ (.proj (al.getD y y) ck idx) = evalRhs P ρ₁ (.proj y ck idx) :=
            hEvRhs hAg hBnd.2.1 (by simp [rhsUsesVar, hyp])
          rw [hr]
          cases evalRhs P ρ₁ (.proj y ck idx) with
          | ok v =>
            obtain ⟨hAg', hAl', hF', hP'⟩ := hNextKeep v hxp
            exact ih body (al.erase x) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ hbsz hBnd.2.2 hOdB hAg' hAl' hF' hP' hJ
          | timeout | resource _ | trap | stuck => rfl
      | call g as =>
        simp only [onlyDestructured, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hOd
        obtain ⟨⟨hxp, hNoP⟩, hOdB⟩ := hOd
        simp only [unpackBody, eval, substVarRhs, hEvArgs hAg hBnd.2.1 hNoP]
        cases evalArgs ρ₁ as with
        | none => rfl
        | some vsA =>
          dsimp only
          cases evalCall P k g vsA with
          | ok v =>
            obtain ⟨hAg', hAl', hF', hP'⟩ := hNextKeep v hxp
            exact ih body (al.erase x) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ hbsz hBnd.2.2 hOdB hAg' hAl' hF' hP' hJ
          | timeout | resource _ | trap | stuck => rfl
      | arg a =>
        simp only [onlyDestructured, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hOd
        obtain ⟨⟨hxp, hNoP⟩, hOdB⟩ := hOd
        simp only [unpackBody, substVarRhs, eval, evalRhs, hEvArg hAg hBnd.2.1 hNoP]
        cases a.eval ρ₁ with
        | none => rfl
        | some v =>
          dsimp only [Result.ofOption]
          obtain ⟨hAg', hAl', hF', hP'⟩ := hNextKeep v hxp
          exact ih body (al.erase x) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ hbsz hBnd.2.2 hOdB hAg' hAl' hF' hP' hJ
      | ctor ci' as =>
        simp only [onlyDestructured, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hOd
        obtain ⟨⟨hxp, hNoP⟩, hOdB⟩ := hOd
        have hr := hEvRhs (r := .ctor ci' as) hAg hBnd.2.1 hNoP
        simp only [unpackBody, substVarRhs, eval]
        simp only [substVarRhs] at hr
        rw [hr]
        cases evalRhs P ρ₁ (.ctor ci' as) with
        | ok v =>
          obtain ⟨hAg', hAl', hF', hP'⟩ := hNextKeep v hxp
          exact ih body (al.erase x) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ hbsz hBnd.2.2 hOdB hAg' hAl' hF' hP' hJ
        | timeout | resource _ | trap | stuck => rfl
      | prim op as =>
        simp only [onlyDestructured, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hOd
        obtain ⟨⟨hxp, hNoP⟩, hOdB⟩ := hOd
        have hr := hEvRhs (r := .prim op as) hAg hBnd.2.1 hNoP
        simp only [unpackBody, substVarRhs, eval]
        simp only [substVarRhs] at hr
        rw [hr]
        cases evalRhs P ρ₁ (.prim op as) with
        | ok v =>
          obtain ⟨hAg', hAl', hF', hP'⟩ := hNextKeep v hxp
          exact ih body (al.erase x) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂ hbsz hBnd.2.2 hOdB hAg' hAl' hF' hP' hJ
        | timeout | resource _ | trap | stuck => rfl
    | jp j ps rec b body =>
      simp only [jpVarBoundCode, Nat.max_le] at hBnd
      simp only [onlyDestructured, Bool.and_eq_true, Bool.not_eq_true'] at hOd
      obtain ⟨⟨hNotP, hOdB⟩, hOdK⟩ := hOd
      simp only [unpackBody, eval]
      have hsz : body.size + jweight ({ id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec } :: J₁) ≤ m := by
        simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega
      exact ih body al ρ₁ ρ₂
        ({ id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec } :: J₁)
        ({ id := j, charged := false, env := ρ₂, params := ps, body := unpackBody p ci base (eraseAllVar al ps) b, isRec := rec } :: J₂)
        hsz hBnd.2.2 hOdK hAg hAl hFields hP
        (.cons ⟨rfl, rfl, rfl, rfl, hNotP, hBnd.1, hBnd.2.1, hOdB, al, rfl, hAg, hAl, hFields, hP⟩ hJ)
    | jmp j as =>
      simp only [jpVarBoundCode] at hBnd
      simp only [onlyDestructured, Bool.not_eq_true'] at hOd
      simp only [unpackBody, eval, hEvArgs hAg hBnd hOd]
      have hlu := lookupJ_forall2 (fun _ _ h => h.1) j hJ
      cases hl1 : lookupJ j J₁ with
      | none =>
        rw [hl1] at hlu
        cases hl2 : lookupJ j J₂ with
        | none =>
          rw [lookupJ_append_none (lookupJ_none_not_mem hl1),
              lookupJ_append_none (lookupJ_none_not_mem hl2)]
        | some _ => rw [hl2] at hlu; exact False.elim hlu
      | some p1 =>
        obtain ⟨e₁, r₁⟩ := p1; rw [hl1] at hlu
        cases hl2 : lookupJ j J₂ with
        | none => rw [hl2] at hlu; exact False.elim hlu
        | some p2 =>
          obtain ⟨e₂, r₂⟩ := p2; rw [hl2] at hlu
          obtain ⟨he, hr⟩ := hlu
          rw [lookupJ_append_some hl1, lookupJ_append_some hl2]
          cases evalArgs ρ₁ as with
          | none => rfl
          | some vsA =>
            dsimp only
            rw [← he.2.2.2.1, ← he.2.1]
            by_cases hlen : vsA.length = e₁.params.length
            · simp only [hlen, ↓reduceIte]
              obtain ⟨al', hBd', hAg', hAl', hF', hP'⟩ := he.2.2.2.2.2.2.2.2
              rw [hBd', jentry_after_append, jentry_after_append]
              have hEraseBind : ∀ (ps : List Var) (ws : List Val) (al0 : Src.NatMap Var) (ρa ρb : Env),
                  ws.length = ps.length → jpVarBoundList ps ≤ base →
                  (∀ x, x < base → x ≠ p → ρa.get? x = ρb.get? (al0.getD x x)) →
                  (∀ x v, al0.get? x = some v → base ≤ v ∧ v < base + ci.arity) →
                  (∀ m < ci.arity, ρb.get? (base + m) = vs[m]?) →
                  (∀ x, x < base → x ≠ p → (bindAll ρa ps ws).get? x = (bindAll ρb ps ws).get? ((eraseAllVar al0 ps).getD x x)) ∧
                  (∀ x v, (eraseAllVar al0 ps).get? x = some v → base ≤ v ∧ v < base + ci.arity) ∧
                  (∀ m < ci.arity, (bindAll ρb ps ws).get? (base + m) = vs[m]?) := by
                intro ps; induction ps with
                | nil => intro _ _ _ _ _ _ h1 h2 h3; exact ⟨h1, h2, h3⟩
                | cons q qs ihq =>
                  intro ws al0 ρa ρb hwl hbp h1 h2 h3
                  cases ws with
                  | nil => simp at hwl
                  | cons w ws =>
                    simp only [jpVarBoundList, Nat.max_le] at hbp
                    simp only [bindAll, eraseAllVar]
                    apply ihq ws (al0.erase q) (ρa.insert q w) (ρb.insert q w) (by simpa using hwl) hbp.2
                    · intro x hx hxp
                      by_cases hxq : x = q
                      · subst hxq; simp only [Src.NatMap.getD, nm_get?_erase_self, Option.getD_none, nm_get?_insert_self]
                      · rw [nm_get?_insert_ne hxq]
                        have hge : (al0.erase q).getD x x = al0.getD x x := by
                          simp only [Src.NatMap.getD, nm_get?_erase_ne hxq]
                        rw [hge]
                        have hneq : al0.getD x x ≠ q := by
                          simp only [Src.NatMap.getD]
                          cases hg : al0.get? x with
                          | none => simp only [Option.getD_none]; exact hxq
                          | some v =>
                            have hv := h2 x v hg
                            simp only [Option.getD_some]
                            exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hbp.1) hv.1)
                        rw [nm_get?_insert_ne hneq]; exact h1 x hx hxp
                    · intro x v hg
                      by_cases hxq : x = q
                      · subst hxq; simp [nm_get?_erase_self] at hg
                      · rw [nm_get?_erase_ne hxq] at hg; exact h2 x v hg
                    · intro m hm; rw [nm_get?_insert_ne (by omega)]; exact h3 m hm
              obtain ⟨hAgB, hAlB, hFB⟩ := hEraseBind e₁.params vsA al' e₁.env e₂.env hlen he.2.2.2.2.2.1 hAg' hAl' hF'
              have hPB : (bindAll e₁.env e₁.params vsA).get? p = some (.ctor ci vs) := by
                rw [bindAll_get?_not_mem he.2.2.2.2.1]; exact hP'
              have hJAfter := jUnpackBody_after he hr
              cases hch : e₁.charged with
              | true =>
                cases k with
                | zero => rfl
                | succ k0 =>
                  exact hSmall k0 rfl e₁.body (eraseAllVar al' e₁.params) _ _ (e₁.after r₁) (e₂.after r₂)
                    he.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.1 hAgB hAlB hFB hPB hJAfter
              | false =>
                have hw := lookupJ_weight j hl1
                have hwa := e₁.jweight_after r₁
                exact ih e₁.body (eraseAllVar al' e₁.params) _ _ (e₁.after r₁) (e₂.after r₂)
                  (by simp [Code.size, JEntry.weight, hch] at hm hw hwa ⊢; omega)
                  he.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.1 hAgB hAlB hFB hPB hJAfter
            · simp only [hlen, ↓reduceIte]
    | case s alts d =>
      simp only [jpVarBoundCode, Nat.max_le] at hBnd
      simp only [unpackBody]
      by_cases hsp : s = p
      · subst s
        simp only [beq_self_eq_true, ↓reduceIte]
        simp only [onlyDestructured, beq_self_eq_true, ↓reduceIte] at hOd
        simp only [eval, hP, asCtor_nonNat hnn]
        have hFind : ∀ (as : List Alt),
            Code.altsSize as + Code.optSize d + jweight J₁ ≤ m →
            jpVarBoundAlts as ≤ base → onlyDestructuredFindAlt p ci as d = true →
            eval P k ρ₂ (J₂ ++ J₀) (unpackBodyFindAlt p ci base al as d) = evalAlts P k ρ₁ (J₁ ++ J₀) ci.key as d := by
          intro as; induction as with
          | nil =>
            intro hsz _ hOdF
            cases d with
            | none => simp [onlyDestructuredFindAlt] at hOdF
            | some dc =>
              simp only [onlyDestructuredFindAlt] at hOdF
              simp only [unpackBodyFindAlt, evalAlts]
              exact ih dc al ρ₁ ρ₂ J₁ J₂ (by simp [Code.optSize] at hsz; omega) hBnd.2.2 hOdF hAg hAl hFields hP hJ
          | cons alt rest iha =>
            obtain ⟨ak, ab⟩ := alt
            intro hsz hba hOdF
            simp only [jpVarBoundAlts, Nat.max_le] at hba
            simp only [onlyDestructuredFindAlt] at hOdF
            simp only [unpackBodyFindAlt, evalAlts]
            split
            · next heq =>
              simp only [heq, ↓reduceIte] at hOdF
              exact ih ab al ρ₁ ρ₂ J₁ J₂ (by simp [Code.altsSize] at hsz; omega) hba.1 hOdF hAg hAl hFields hP hJ
            · next hne =>
              simp only [hne, ↓reduceIte] at hOdF
              exact iha (by simp [Code.altsSize] at hsz; omega) hba.2 hOdF
        exact hFind alts (by simp [Code.size] at hm; omega) hBnd.2.1 hOd
      · have hne : (s == p) = false := beq_eq_false_iff_ne.mpr hsp
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        simp only [onlyDestructured, hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hOd
        simp only [eval, (hAg s (by omega) hsp).symm]
        cases ρ₁.get? s with
        | none => rfl
        | some v =>
          dsimp only
          cases v.asCtor P.known with
          | none => rfl
          | some kv =>
            obtain ⟨key, _⟩ := kv; dsimp only
            have hAlts : ∀ (as : List Alt),
                Code.altsSize as + Code.optSize d + jweight J₁ ≤ m →
                jpVarBoundAlts as ≤ base → onlyDestructuredAlts p ci as = true →
                evalAlts P k ρ₂ (J₂ ++ J₀) key (unpackBodyAlts p ci base al as) (unpackBodyOpt p ci base al d) =
                  evalAlts P k ρ₁ (J₁ ++ J₀) key as d := by
              intro as; induction as with
              | nil =>
                intro hsz _ _
                cases d with
                | none => simp only [unpackBodyAlts, unpackBodyOpt, evalAlts]
                | some dc =>
                  simp only [unpackBodyAlts, unpackBodyOpt, evalAlts]
                  exact ih dc al ρ₁ ρ₂ J₁ J₂ (by simp [Code.optSize] at hsz; omega) hBnd.2.2
                    (by simpa [onlyDestructuredOpt] using hOd.2) hAg hAl hFields hP hJ
              | cons alt rest iha =>
                obtain ⟨ak, ab⟩ := alt
                intro hsz hba hOdA
                simp only [jpVarBoundAlts, Nat.max_le] at hba
                simp only [onlyDestructuredAlts, Bool.and_eq_true] at hOdA
                simp only [unpackBodyAlts, evalAlts]
                split
                · exact ih ab al ρ₁ ρ₂ J₁ J₂ (by simp [Code.altsSize] at hsz; omega) hba.1 hOdA.1 hAg hAl hFields hP hJ
                · exact iha (by simp [Code.altsSize] at hsz; omega) hba.2 hOdA.2
            exact hAlts alts (by simp [Code.size] at hm; omega) hBnd.2.1 hOd.1
    | ret a =>
      simp only [jpVarBoundCode] at hBnd; simp only [onlyDestructured, Bool.not_eq_true'] at hOd
      simp only [unpackBody, eval, hEvArg hAg hBnd hOd]
    | tcall g as =>
      simp only [jpVarBoundCode] at hBnd; simp only [onlyDestructured, Bool.not_eq_true'] at hOd
      simp only [unpackBody, eval, hEvArgs hAg hBnd hOd]
    | trap => simp only [unpackBody, eval]

private theorem eval_unpackBody (P : Program) (p : Var) (ci : CtorInfo) (base : Nat) (vs : List Val)
    (hnn : isNonNatCtor P.known ci = true) (hlenV : vs.length = ci.arity) (J₀ : List JEntry) :
    ∀ (k : Nat) (c : Code) (al : Src.NatMap Var) (ρ₁ ρ₂ : Env) (K₁ K₂ : List JEntry),
      jpVarBoundCode c ≤ base → onlyDestructured p ci c = true →
      (∀ x, x < base → x ≠ p → ρ₁.get? x = ρ₂.get? (al.getD x x)) →
      (∀ x v, al.get? x = some v → base ≤ v ∧ v < base + ci.arity) →
      (∀ m < ci.arity, ρ₂.get? (base + m) = vs[m]?) →
      ρ₁.get? p = some (.ctor ci vs) →
      Forall2 (JUnpackBody p ci base vs) K₁ K₂ →
      eval P k ρ₂ (K₂ ++ J₀) (unpackBody p ci base al c) = eval P k ρ₁ (K₁ ++ J₀) c := by
  intro k; induction k with
  | zero =>
    intro c al ρ₁ ρ₂ K₁ K₂ hb hOd hAg hAl hF hP hJ
    exact eval_unpackBody_step P p ci base vs hnn hlenV J₀ 0 (fun _ h => nomatch h)
      (c.size + jweight K₁) c al ρ₁ ρ₂ K₁ K₂ (Nat.le_refl _) hb hOd hAg hAl hF hP hJ
  | succ k ih =>
    intro c al ρ₁ ρ₂ K₁ K₂ hb hOd hAg hAl hF hP hJ
    exact eval_unpackBody_step P p ci base vs hnn hlenV J₀ (k + 1) (fun k0 hk => by cases hk; exact ih)
      (c.size + jweight K₁) c al ρ₁ ρ₂ K₁ K₂ (Nat.le_refl _) hb hOd hAg hAl hF hP hJ

private theorem replaceAt_length {α : Type} :
    ∀ {idx : Nat} {repl xs : List α}, idx < xs.length →
      (replaceAt idx repl xs).length + 1 = xs.length + repl.length
  | 0, repl, _ :: rest, _ => by simp [replaceAt]; omega
  | n + 1, repl, _ :: rest, hlt => by
    simp only [replaceAt, List.length_cons] at hlt ⊢
    have ih := replaceAt_length (idx := n) (repl := repl) (xs := rest) (by omega)
    omega
  | _, _, [], hlt => by simp at hlt

private theorem evalArgs_append {ρ : Env} :
    ∀ {l1 l2 : List Arg} {w1 w2 : List Val},
      evalArgs ρ l1 = some w1 → evalArgs ρ l2 = some w2 → evalArgs ρ (l1 ++ l2) = some (w1 ++ w2)
  | [], _, _, _, h1, h2 => by simp only [evalArgs, Option.some.injEq] at h1; subst h1; exact h2
  | x :: xs, l2, w1, w2, h1, h2 => by
    simp only [evalArgs] at h1
    cases hx : x.eval ρ with
    | none => simp [hx] at h1
    | some vx =>
      cases hxs : evalArgs ρ xs with
      | none => simp [hx, hxs] at h1
      | some vxs =>
        simp only [hx, hxs, Option.some.injEq] at h1; subst h1
        simp only [List.cons_append, evalArgs, hx, evalArgs_append hxs h2]

private theorem evalArgs_replaceAt {ρ : Env} :
    ∀ {idx : Nat} {es as : List Arg} {vs ws : List Val},
      evalArgs ρ as = some vs → evalArgs ρ es = some ws →
      idx < as.length →
      evalArgs ρ (replaceAt idx es as) = some (replaceAt idx ws vs) := by
  intro idx; induction idx with
  | zero =>
    intro es as vs ws has hes hlt
    cases as with
    | nil => simp at hlt
    | cons a rest =>
      simp only [evalArgs] at has
      cases ha : a.eval ρ with
      | none => simp [ha] at has
      | some v0 =>
        cases hr : evalArgs ρ rest with
        | none => simp [ha, hr] at has
        | some vr =>
          simp only [ha, hr, Option.some.injEq] at has; subst has
          simp only [replaceAt]
          exact evalArgs_append hes hr
  | succ n ihn =>
    intro es as vs ws has hes hlt
    cases as with
    | nil => simp at hlt
    | cons a rest =>
      simp only [evalArgs] at has
      cases ha : a.eval ρ with
      | none => simp [ha] at has
      | some v0 =>
        cases hr : evalArgs ρ rest with
        | none => simp [ha, hr] at has
        | some vr =>
          simp only [ha, hr, Option.some.injEq] at has; subst has
          simp only [replaceAt, evalArgs, ha, ihn hr hes (by simp at hlt; omega)]

private theorem bindAll_replaceAt_fresh {ρ : Env} {base : Nat} {ci : CtorInfo} :
    ∀ {idx : Nat} {ps : List Var} {vs ws : List Val} {p : Var},
      allDistinct ps = true → jpVarBoundList ps ≤ base →
      vs.length = ps.length → ws.length = ci.arity →
      ps[idx]? = some p → vs[idx]? = some (.ctor ci ws) →
      (∀ x, x < base → x ≠ p →
        (bindAll ρ ps vs).get? x = (bindAll ρ (replaceAt idx (freshVars base ci.arity) ps) (replaceAt idx ws vs)).get? x) ∧
      (∀ m < ci.arity,
        (bindAll ρ (replaceAt idx (freshVars base ci.arity) ps) (replaceAt idx ws vs)).get? (base + m) = ws[m]?) ∧
      (bindAll ρ ps vs).get? p = some (.ctor ci ws) := by
  have hFreshBind : ∀ (ρ0 : Env) (b : Nat) (k : Nat) (ws : List Val),
      ws.length = k →
      (∀ x < b, (bindAll ρ0 (freshVars b k) ws).get? x = ρ0.get? x) ∧
      (∀ m < k, (bindAll ρ0 (freshVars b k) ws).get? (b + m) = ws[m]?) := by
    intro ρ0 b k ws hwl
    have hGen : ∀ (off : Nat) (l : List Val) (ρ1 : Env),
        (∀ x < off, (bindAll ρ1 ((List.range l.length).map (off + ·)) l).get? x = ρ1.get? x) ∧
        (∀ m < l.length, (bindAll ρ1 ((List.range l.length).map (off + ·)) l).get? (off + m) = l[m]?) := by
      intro off l; induction l generalizing off with
      | nil => intro ρ1; exact ⟨fun _ _ => rfl, fun _ hm => by simp at hm⟩
      | cons w rest ih =>
        intro ρ1
        have hRange : (List.range (rest.length + 1)).map (off + ·) =
            off :: (List.range rest.length).map ((off + 1) + ·) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          simp only [Nat.add_zero]
          congr 1; apply List.map_congr_left; intro a _; dsimp; omega
        simp only [List.length_cons, hRange, bindAll]
        obtain ⟨h1, h2⟩ := ih (off + 1) (ρ1.insert off w)
        refine ⟨fun x hx => ?_, fun m hm => ?_⟩
        · rw [h1 x (by omega), nm_get?_insert_ne (by omega)]
        · cases m with
          | zero => simpa using (h1 off (by omega)).trans (nm_get?_insert_self ρ1 off w)
          | succ m' =>
            have hEq : off + (m' + 1) = (off + 1) + m' := by omega
            rw [hEq, h2 m' (by omega)]; rfl
    simpa [freshVars, hwl] using hGen b ws ρ0
  have hBindApp : ∀ {ρ0 : Env} {p1 p2 : List Var} {v1 v2 : List Val},
      v1.length = p1.length →
      bindAll ρ0 (p1 ++ p2) (v1 ++ v2) = bindAll (bindAll ρ0 p1 v1) p2 v2 := by
    intro ρ0 p1; induction p1 generalizing ρ0 with
    | nil => intro p2 v1 v2 h; cases v1 with | nil => rfl | cons _ _ => simp at h
    | cons a r ihr =>
      intro p2 v1 v2 h; cases v1 with
      | nil => simp at h
      | cons w ws => simp only [List.cons_append, bindAll]; exact ihr (by simpa using h)
  have hNotMemOfGe : ∀ {qs : List Var} {y : Var}, jpVarBoundList qs ≤ y → qs.contains y = false := by
    intro qs; induction qs with
    | nil => intro _ _; rfl
    | cons q r ihr =>
      intro y hb; simp only [jpVarBoundList, Nat.max_le] at hb
      have hqy : q ≠ y := Nat.ne_of_lt (Nat.lt_of_succ_le hb.1)
      simp only [List.contains_cons, Bool.or_eq_false_iff]
      exact ⟨beq_eq_false_iff_ne.mpr (Ne.symm hqy), ihr hb.2⟩
  intro idx; induction idx generalizing ρ with
  | zero =>
    intro ps vs ws p hdist hb hvl hwl hp hv
    cases ps with
    | nil => simp at hp
    | cons q qs =>
      cases vs with
      | nil => simp at hv
      | cons v vs =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hv; subst hp; subst hv
        simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
        simp only [jpVarBoundList, Nat.max_le] at hb
        simp only [replaceAt, bindAll]
        have hFlen : ws.length = (freshVars base ci.arity).length := by simp [freshVars, hwl]
        rw [hBindApp hFlen]
        obtain ⟨hF1, hF2⟩ := hFreshBind ρ base ci.arity ws hwl
        refine ⟨fun x hx hxp => ?_, fun m hm => ?_, ?_⟩
        · by_cases hpc : qs.contains x = true
          · exact bindAll_get?_mem_eq (by simpa using hvl) hpc
          · have hpcF : qs.contains x = false := by cases h1 : qs.contains x <;> simp_all
            rw [bindAll_get?_not_mem hpcF, bindAll_get?_not_mem hpcF, nm_get?_insert_ne hxp, hF1 x hx]
        · rw [bindAll_get?_not_mem (hNotMemOfGe (Nat.le_trans hb.2 (by omega))), hF2 m hm]
        · rw [bindAll_get?_not_mem hdist.1, nm_get?_insert_self]
  | succ n ihn =>
    intro ps vs ws p hdist hb hvl hwl hp hv
    cases ps with
    | nil => simp at hp
    | cons q qs =>
      cases vs with
      | nil => simp at hv
      | cons v vs =>
        simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
        simp only [jpVarBoundList, Nat.max_le] at hb
        simp only [replaceAt, bindAll]
        exact ihn (ρ := ρ.insert q v) hdist.2 hb.2 (by simpa using hvl) hwl hp hv

private def JRwJmp (P : Program) (j : JoinId) (nParams idx : Nat) (ci : CtorInfo) (e₁ e₂ : JEntry) : Prop :=
  e₁.id = e₂.id ∧ e₁.id ≠ j ∧ e₁.charged = e₂.charged ∧ e₁.isRec = e₂.isRec ∧
  e₁.params = e₂.params ∧ e₁.env = e₂.env ∧
  ∃ ce, CenvAllOk P.known ce e₁.env ∧
    checkJmps P.known j nParams idx ci (cenvKillAll ce e₁.params) e₁.body = true ∧
    e₂.body = rewriteJmp P.known j idx ci (cenvKillAll ce e₁.params) e₁.body

private theorem jRwJmp_after {P : Program} {j : JoinId} {nParams idx : Nat} {ci : CtorInfo}
    {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JRwJmp P j nParams idx ci e₁ e₂) (hr : Forall2 (JRwJmp P j nParams idx ci) r₁ r₂) :
    Forall2 (JRwJmp P j nParams idx ci) (e₁.after r₁) (e₂.after r₂) := by
  unfold JEntry.after
  cases h1 : e₁.isRec with
  | false =>
    have h2 : e₂.isRec = false := he.2.2.2.1.symm.trans h1
    simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact hr
  | true =>
    have h2 : e₂.isRec = true := he.2.2.2.1.symm.trans h1
    simp only [h2, ↓reduceIte]
    exact .cons ⟨he.1, he.2.1, rfl, rfl, he.2.2.2.2.1, he.2.2.2.2.2.1, he.2.2.2.2.2.2⟩ hr

private theorem jRwJmp_not_mem {P : Program} {j : JoinId} {nParams idx : Nat} {ci : CtorInfo} :
    ∀ {A B}, Forall2 (JRwJmp P j nParams idx ci) A B → (∀ e ∈ A, e.id ≠ j) ∧ (∀ e ∈ B, e.id ≠ j) := by
  intro A B h; induction h with
  | nil => constructor <;> (intro _ hm; cases hm)
  | cons he _ ih =>
    constructor
    · intro e hm; rcases List.mem_cons.mp hm with rfl | ht; exact he.2.1; exact ih.1 e ht
    · intro e hm; rcases List.mem_cons.mp hm with rfl | ht; exact he.1 ▸ he.2.1; exact ih.2 e ht

private theorem eval_rewriteJmp_step (P : Program) (j : JoinId) (idx : Nat) (p : Var) (ci : CtorInfo)
    (base : Nat) (ps : List Var) (b : Code) (ρ₀ : Env) (J₀ : List JEntry)
    (hnn : isNonNatCtor P.known ci = true) (hdist : allDistinct ps = true)
    (hpAt : ps[idx]? = some p) (hBndPs : jpVarBoundList ps ≤ base)
    (hBndB : jpVarBoundCode b ≤ base) (hOdB : onlyDestructured p ci b = true) (k : Nat) :
    let eOld : JEntry := { id := j, charged := false, env := ρ₀, params := ps, body := b, isRec := false }
    let eNew : JEntry := { id := j, charged := false, env := ρ₀, params := replaceAt idx (freshVars base ci.arity) ps, body := unpackBody p ci base .leaf b, isRec := false }
    (∀ k0, k = k0 + 1 →
      ∀ (c : Code) (ρ : Env) (cenv : CtorEnv) (K₁ K₂ : List JEntry),
        CenvAllOk P.known cenv ρ →
        checkJmps P.known j ps.length idx ci cenv c = true →
        Forall2 (JRwJmp P j ps.length idx ci) K₁ K₂ →
        eval P k0 ρ (K₂ ++ eNew :: J₀) (rewriteJmp P.known j idx ci cenv c) =
          eval P k0 ρ (K₁ ++ eOld :: J₀) c) →
    ∀ (m : Nat) (c : Code) (ρ : Env) (cenv : CtorEnv) (K₁ K₂ : List JEntry),
      c.size + jweight K₁ ≤ m →
      CenvAllOk P.known cenv ρ →
      checkJmps P.known j ps.length idx ci cenv c = true →
      Forall2 (JRwJmp P j ps.length idx ci) K₁ K₂ →
      eval P k ρ (K₂ ++ eNew :: J₀) (rewriteJmp P.known j idx ci cenv c) =
        eval P k ρ (K₁ ++ eOld :: J₀) c := by
  intro eOld eNew hSmall m; induction m with
  | zero => intro c _ _ K₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c ρ cenv K₁ K₂ hm hCenv hChk hK
    cases c with
    | bind x r body =>
      have hbsz : body.size + jweight K₁ ≤ m := by simp [Code.size] at hm; omega
      cases r with
      | ctor ci' es =>
        simp only [rewriteJmp, eval, evalRhs]
        cases hes : evalArgs ρ es with
        | none => rfl
        | some vs =>
          dsimp only
          by_cases hlen : vs.length = ci'.arity
          · simp only [hlen, ↓reduceIte]
            simp only [checkJmps] at hChk
            exact ih body (ρ.insert x (.ctor ci' vs)) (cenvBind P.known cenv x ci' es) K₁ K₂ hbsz
              (cenvAllOk_bind hCenv x ci' es hes) hChk hK
          · simp only [hlen, ↓reduceIte]
      | call g as =>
        simp only [rewriteJmp, eval]
        cases evalArgs ρ as with
        | none => rfl
        | some vs =>
          dsimp only
          cases evalCall P k g vs with
          | ok v =>
            simp only [checkJmps] at hChk
            exact ih body (ρ.insert x v) (cenvKill cenv x) K₁ K₂ hbsz (cenvAllOk_kill hCenv x v) hChk hK
          | timeout | resource _ | trap | stuck => rfl
      | arg _ | proj _ _ _ | prim _ _ =>
        simp only [rewriteJmp, eval]
        cases evalRhs P ρ _ with
        | ok v =>
          simp only [checkJmps] at hChk
          exact ih body (ρ.insert x v) (cenvKill cenv x) K₁ K₂ hbsz (cenvAllOk_kill hCenv x v) hChk hK
        | timeout | resource _ | trap | stuck => rfl
    | jp j' ps' rec b' body =>
      simp only [checkJmps, Bool.and_eq_true, bne_iff_ne] at hChk
      obtain ⟨⟨hjeq, hChkB⟩, hChkK⟩ := hChk
      simp only [rewriteJmp, eval]
      have hsz : body.size + jweight ({ id := j', charged := false, env := ρ, params := ps', body := b', isRec := rec } :: K₁) ≤ m := by
        simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega
      exact ih body ρ cenv
        ({ id := j', charged := false, env := ρ, params := ps', body := b', isRec := rec } :: K₁)
        ({ id := j', charged := false, env := ρ, params := ps', body := rewriteJmp P.known j idx ci (cenvKillAll cenv ps') b', isRec := rec } :: K₂)
        hsz hCenv hChkK
        (.cons ⟨rfl, hjeq, rfl, rfl, rfl, rfl, cenv, hCenv, hChkB, rfl⟩ hK)
    | jmp j' as =>
      by_cases hjeq : j' = j
      · subst j'
        simp only [checkJmps, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hChk
        obtain ⟨hlenA, hIdxOk⟩ := hChk
        cases haIdx : as[idx]? with
        | none => simp [haIdx] at hIdxOk
        | some a =>
          cases a with
          | lit _ | erased => simp [haIdx] at hIdxOk
          | var z =>
            simp only [haIdx] at hIdxOk
            cases hl : lookupCtor z cenv with
            | none => simp [hl] at hIdxOk
            | some ce =>
              obtain ⟨ci', es⟩ := ce
              simp only [hl, beq_iff_eq] at hIdxOk; subst ci'
              obtain ⟨_, _, hlenE, ws, hEs, hz⟩ := cenvAllOk_lookup hCenv hl
              simp only [rewriteJmp, beq_self_eq_true, ↓reduceIte, haIdx, hl]
              have hNotK := jRwJmp_not_mem hK
              have hluOld : lookupJ j (eOld :: J₀) = some (eOld, J₀) := by simp [lookupJ, eOld]
              have hluNew : lookupJ j (eNew :: J₀) = some (eNew, J₀) := by simp [lookupJ, eNew]
              rw [eval, eval, lookupJ_append_none hNotK.1, lookupJ_append_none hNotK.2, hluOld, hluNew]
              dsimp only [eOld, eNew]
              have hIdxLt : idx < as.length := (List.getElem?_eq_some_iff.mp haIdx).1
              have hWsLen : ws.length = ci.arity := by
                have hGen : ∀ {l : List Arg} {r : List Val}, evalArgs ρ l = some r → r.length = l.length := by
                  intro l; induction l with
                  | nil => intro r h; simp only [evalArgs, Option.some.injEq] at h; subst h; rfl
                  | cons x xs ihx =>
                    intro r h; simp only [evalArgs] at h
                    cases hx : x.eval ρ with
                    | none => simp [hx] at h
                    | some vx =>
                      cases hxs : evalArgs ρ xs with
                      | none => simp [hx, hxs] at h
                      | some vxs => simp only [hx, hxs, Option.some.injEq] at h; subst h; simp [ihx hxs]
                exact (hGen hEs).trans hlenE
              cases has : evalArgs ρ as with
              | none =>
                have hNone : evalArgs ρ (replaceAt idx es as) = none := by
                  have hFail : ∀ {n : Nat} {l : List Arg}, evalArgs ρ l = none → l[n]? = some (.var z) →
                      evalArgs ρ (replaceAt n es l) = none := by
                    intro n; induction n with
                    | zero =>
                      intro l hl0 h0
                      cases l with
                      | nil => simp at h0
                      | cons x xs =>
                        simp only [List.getElem?_cons_zero, Option.some.injEq] at h0; subst h0
                        simp only [evalArgs, Arg.eval, hz] at hl0
                        have hxsN : evalArgs ρ xs = none := by
                          cases h1 : evalArgs ρ xs with | none => rfl | some _ => simp [h1] at hl0
                        simp only [replaceAt]
                        have hAppN : ∀ (l1 : List Arg), evalArgs ρ (l1 ++ xs) = none := by
                          intro l1; induction l1 with
                          | nil => exact hxsN
                          | cons u us ihu =>
                            simp only [List.cons_append, evalArgs]
                            cases u.eval ρ <;> simp [ihu]
                        exact hAppN es
                    | succ n ihn =>
                      intro l hl0 h0
                      cases l with
                      | nil => simp at h0
                      | cons x xs =>
                        simp only [evalArgs] at hl0
                        simp only [replaceAt, evalArgs]
                        cases hx : x.eval ρ with
                        | none => rfl
                        | some vx =>
                          simp only [hx] at hl0
                          have hxsN : evalArgs ρ xs = none := by
                            cases h1 : evalArgs ρ xs with | none => rfl | some _ => simp [h1] at hl0
                          rw [ihn hxsN h0]
                  exact hFail has haIdx
                rw [hNone]
              | some vs =>
                have hVsLen : vs.length = ps.length := by
                  have hGen : ∀ {l : List Arg} {r : List Val}, evalArgs ρ l = some r → r.length = l.length := by
                    intro l; induction l with
                    | nil => intro r h; simp only [evalArgs, Option.some.injEq] at h; subst h; rfl
                    | cons x xs ihx =>
                      intro r h; simp only [evalArgs] at h
                      cases hx : x.eval ρ with
                      | none => simp [hx] at h
                      | some vx =>
                        cases hxs : evalArgs ρ xs with
                        | none => simp [hx, hxs] at h
                        | some vxs => simp only [hx, hxs, Option.some.injEq] at h; subst h; simp [ihx hxs]
                  exact (hGen has).trans hlenA
                have hVsAt : vs[idx]? = some (.ctor ci ws) := by
                  have hGen : ∀ {n : Nat} {l : List Arg} {r : List Val},
                      evalArgs ρ l = some r → l[n]? = some (.var z) → r[n]? = some (.ctor ci ws) := by
                    intro n; induction n with
                    | zero =>
                      intro l r hr h0; cases l with
                      | nil => simp at h0
                      | cons x xs =>
                        simp only [List.getElem?_cons_zero, Option.some.injEq] at h0; subst h0
                        simp only [evalArgs, Arg.eval, hz] at hr
                        cases hxs : evalArgs ρ xs with
                        | none => simp [hxs] at hr
                        | some vxs => simp only [hxs, Option.some.injEq] at hr; subst hr; rfl
                    | succ n ihn =>
                      intro l r hr h0; cases l with
                      | nil => simp at h0
                      | cons x xs =>
                        simp only [evalArgs] at hr
                        cases hx : x.eval ρ with
                        | none => simp [hx] at hr
                        | some vx =>
                          cases hxs : evalArgs ρ xs with
                          | none => simp [hx, hxs] at hr
                          | some vxs =>
                            simp only [hx, hxs, Option.some.injEq] at hr; subst hr
                            exact ihn hxs h0
                  exact hGen has haIdx
                rw [evalArgs_replaceAt has hEs hIdxLt]
                have hRepLen : (replaceAt idx ws vs).length = (replaceAt idx (freshVars base ci.arity) ps).length := by
                  have h1 := replaceAt_length (idx := idx) (repl := ws) (xs := vs) (by omega)
                  have h2 := replaceAt_length (idx := idx) (repl := freshVars base ci.arity) (xs := ps) (by omega)
                  have hflen : (freshVars base ci.arity).length = ci.arity := by simp [freshVars]
                  omega
                simp only [hVsLen, hRepLen, ↓reduceIte, JEntry.after]
                obtain ⟨hAg, hF, hP⟩ := bindAll_replaceAt_fresh (ρ := ρ₀) hdist hBndPs hVsLen hWsLen hpAt hVsAt
                exact eval_unpackBody P p ci base ws hnn hWsLen J₀ k b .leaf _ _ [] [] hBndB hOdB
                  (fun x hx hxp => by simp only [Src.NatMap.getD, Src.NatMap.get?]; exact hAg x hx hxp)
                  (fun _ _ hg => by simp [Src.NatMap.get?] at hg) hF hP .nil
      · have hneB : (j' == j) = false := beq_eq_false_iff_ne.mpr hjeq
        simp only [rewriteJmp, hneB, Bool.false_eq_true, ↓reduceIte, eval]
        have hlu := lookupJ_forall2 (fun _ _ h => h.1) j' hK
        cases hl1 : lookupJ j' K₁ with
        | some p1 =>
          obtain ⟨e₁, r₁⟩ := p1; rw [hl1] at hlu
          cases hl2 : lookupJ j' K₂ with
          | none => rw [hl2] at hlu; exact False.elim hlu
          | some p2 =>
            obtain ⟨e₂, r₂⟩ := p2; rw [hl2] at hlu
            obtain ⟨he, hr⟩ := hlu
            rw [lookupJ_append_some hl1, lookupJ_append_some hl2]
            cases evalArgs ρ as with
            | none => rfl
            | some vsA =>
              dsimp only
              rw [← he.2.2.2.2.1, ← he.2.2.1, ← he.2.2.2.2.2.1]
              by_cases hlen : vsA.length = e₁.params.length
              · simp only [hlen, ↓reduceIte]
                obtain ⟨ce, hCe, hChkB, hBdB⟩ := he.2.2.2.2.2.2
                rw [hBdB, jentry_after_append, jentry_after_append]
                have hKAfter := jRwJmp_after he hr
                cases hch : e₁.charged with
                | true =>
                  cases k with
                  | zero => rfl
                  | succ k0 =>
                    exact hSmall k0 rfl e₁.body _ _ (e₁.after r₁) (e₂.after r₂)
                      (cenvAllOk_killAll hCe e₁.params vsA) hChkB hKAfter
                | false =>
                  have hw := lookupJ_weight j' hl1
                  have hwa := e₁.jweight_after r₁
                  exact ih e₁.body _ _ (e₁.after r₁) (e₂.after r₂)
                    (by simp [Code.size, JEntry.weight, hch] at hm hw hwa ⊢; omega)
                    (cenvAllOk_killAll hCe e₁.params vsA) hChkB hKAfter
              · simp only [hlen, ↓reduceIte]
        | none =>
          rw [hl1] at hlu
          cases hl2 : lookupJ j' K₂ with
          | some _ => rw [hl2] at hlu; exact False.elim hlu
          | none =>
            have hNotK1 := lookupJ_none_not_mem hl1
            have hNotK2 := lookupJ_none_not_mem hl2
            rw [lookupJ_append_none hNotK1, lookupJ_append_none hNotK2]
            have hluOld : lookupJ j' (eOld :: J₀) = lookupJ j' J₀ := by simp [lookupJ, eOld, Ne.symm hjeq]
            have hluNew : lookupJ j' (eNew :: J₀) = lookupJ j' J₀ := by simp [lookupJ, eNew, Ne.symm hjeq]
            rw [hluOld, hluNew]
    | case s alts d =>
      simp only [checkJmps, Bool.and_eq_true] at hChk
      simp only [rewriteJmp, eval]
      cases ρ.get? s with
      | none => rfl
      | some v =>
        dsimp only
        cases v.asCtor P.known with
        | none => rfl
        | some kv =>
          obtain ⟨key, _⟩ := kv; dsimp only
          have hAlts : ∀ (as : List Alt),
              Code.altsSize as + Code.optSize d + jweight K₁ ≤ m →
              checkJmpsAlts P.known j ps.length idx ci cenv as = true →
              evalAlts P k ρ (K₂ ++ eNew :: J₀) key (rewriteJmpAlts P.known j idx ci cenv as)
                (rewriteJmpOpt P.known j idx ci cenv d) =
                evalAlts P k ρ (K₁ ++ eOld :: J₀) key as d := by
            intro as; induction as with
            | nil =>
              intro hsz _
              cases d with
              | none => simp only [rewriteJmpAlts, rewriteJmpOpt, evalAlts]
              | some dc =>
                simp only [rewriteJmpAlts, rewriteJmpOpt, evalAlts]
                exact ih dc ρ cenv K₁ K₂ (by simp [Code.optSize] at hsz; omega) hCenv hChk.2 hK
            | cons alt rest iha =>
              obtain ⟨ak, ab⟩ := alt
              intro hsz ha
              simp only [checkJmpsAlts, Bool.and_eq_true] at ha
              simp only [rewriteJmpAlts, evalAlts]
              split
              · exact ih ab ρ cenv K₁ K₂ (by simp [Code.altsSize] at hsz; omega) hCenv ha.1 hK
              · exact iha (by simp [Code.altsSize] at hsz; omega) ha.2
          exact hAlts alts (by simp [Code.size] at hm; omega) hChk.1
    | ret _ | tcall _ _ | trap => simp only [rewriteJmp, eval]

private theorem eval_rewriteJmp (P : Program) (j : JoinId) (idx : Nat) (p : Var) (ci : CtorInfo)
    (base : Nat) (ps : List Var) (b : Code) (ρ₀ : Env) (J₀ : List JEntry)
    (hnn : isNonNatCtor P.known ci = true) (hdist : allDistinct ps = true)
    (hpAt : ps[idx]? = some p) (hBndPs : jpVarBoundList ps ≤ base)
    (hBndB : jpVarBoundCode b ≤ base) (hOdB : onlyDestructured p ci b = true) :
    let eOld : JEntry := { id := j, charged := false, env := ρ₀, params := ps, body := b, isRec := false }
    let eNew : JEntry := { id := j, charged := false, env := ρ₀, params := replaceAt idx (freshVars base ci.arity) ps, body := unpackBody p ci base .leaf b, isRec := false }
    ∀ (k : Nat) (c : Code) (ρ : Env) (cenv : CtorEnv),
      CenvAllOk P.known cenv ρ →
      checkJmps P.known j ps.length idx ci cenv c = true →
      eval P k ρ (eNew :: J₀) (rewriteJmp P.known j idx ci cenv c) =
        eval P k ρ (eOld :: J₀) c := by
  intro eOld eNew
  have hGen : ∀ (k : Nat) (c : Code) (ρ : Env) (cenv : CtorEnv) (K₁ K₂ : List JEntry),
      CenvAllOk P.known cenv ρ → checkJmps P.known j ps.length idx ci cenv c = true →
      Forall2 (JRwJmp P j ps.length idx ci) K₁ K₂ →
      eval P k ρ (K₂ ++ eNew :: J₀) (rewriteJmp P.known j idx ci cenv c) =
        eval P k ρ (K₁ ++ eOld :: J₀) c := by
    intro k; induction k with
    | zero =>
      intro c ρ cenv K₁ K₂ hC hCk hK
      exact eval_rewriteJmp_step P j idx p ci base ps b ρ₀ J₀ hnn hdist hpAt hBndPs hBndB hOdB 0
        (fun _ h => nomatch h) (c.size + jweight K₁) c ρ cenv K₁ K₂ (Nat.le_refl _) hC hCk hK
    | succ k ih =>
      intro c ρ cenv K₁ K₂ hC hCk hK
      exact eval_rewriteJmp_step P j idx p ci base ps b ρ₀ J₀ hnn hdist hpAt hBndPs hBndB hOdB (k + 1)
        (fun k0 hk => by cases hk; exact ih) (c.size + jweight K₁) c ρ cenv K₁ K₂ (Nat.le_refl _) hC hCk hK
  intro k c ρ cenv hC hCk
  exact hGen k c ρ cenv [] [] hC hCk .nil

private def JUnpackTop (P : Program) (e₁ e₂ : JEntry) : Prop :=
  e₁.id = e₂.id ∧ e₁.charged = e₂.charged ∧ e₁.isRec = e₂.isRec ∧
    e₁.params = e₂.params ∧ e₁.env = e₂.env ∧
    ∃ cenv v0 v1, CenvAllOk P.known cenv e₁.env ∧
      (∀ w ci' es, (w, ci', es) ∈ cenvKillAll cenv e₁.params → jpVarBoundArgs es ≤ v0) ∧
      jpVarBoundCode e₁.body ≤ v0 ∧
      unpackTopJpCode P.known (cenvKillAll cenv e₁.params) v0 e₁.body = (e₂.body, v1)

private theorem jUnpackTop_after {P : Program} {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JUnpackTop P e₁ e₂) (hr : Forall2 (JUnpackTop P) r₁ r₂) :
    Forall2 (JUnpackTop P) (e₁.after r₁) (e₂.after r₂) := by
  unfold JEntry.after
  cases h1 : e₁.isRec with
  | false =>
    have h2 : e₂.isRec = false := he.2.2.1.symm.trans h1
    simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact hr
  | true =>
    have h2 : e₂.isRec = true := he.2.2.1.symm.trans h1
    simp only [h2, ↓reduceIte]
    exact .cons ⟨he.1, rfl, rfl, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2⟩ hr

private theorem unpackTopJpProg_step (P : Program) (k : Nat)
    (hCall : ∀ g vs, evalCall (unpackTopJpProg P) k g vs = evalCall P k g vs)
    (hSmall : ∀ k0, k = k0 + 1 →
      ∀ (c c' : Code) (ρ : Env) (cenv : CtorEnv) (v0 v1 : Nat) (J₁ J₂ : List JEntry),
        CenvAllOk P.known cenv ρ →
        (∀ w ci' es, (w, ci', es) ∈ cenv → jpVarBoundArgs es ≤ v0) →
        jpVarBoundCode c ≤ v0 →
        unpackTopJpCode P.known cenv v0 c = (c', v1) →
        Forall2 (JUnpackTop P) J₁ J₂ →
        eval (unpackTopJpProg P) k0 ρ J₂ c' = eval P k0 ρ J₁ c) :
    ∀ (m : Nat) (c c' : Code) (ρ : Env) (cenv : CtorEnv) (v0 v1 : Nat) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      CenvAllOk P.known cenv ρ →
      (∀ w ci' es, (w, ci', es) ∈ cenv → jpVarBoundArgs es ≤ v0) →
      jpVarBoundCode c ≤ v0 →
      unpackTopJpCode P.known cenv v0 c = (c', v1) →
      Forall2 (JUnpackTop P) J₁ J₂ →
      eval (unpackTopJpProg P) k ρ J₂ c' = eval P k ρ J₁ c := by
  intro m; induction m with
  | zero => intro c _ _ _ _ _ J₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c c' ρ cenv v0 v1 J₁ J₂ hm hCenv hCeB hBnd hU hJ
    cases c with
    | bind x r body =>
      have hbsz : body.size + jweight J₁ ≤ m := by simp [Code.size] at hm; omega
      simp only [jpVarBoundCode, Nat.max_le] at hBnd
      cases r with
      | ctor ci es =>
        simp only [unpackTopJpCode] at hU
        cases h1 : unpackTopJpCode P.known (cenvBind P.known cenv x ci es) v0 body with
        | mk body' v' =>
          simp only [h1, Prod.mk.injEq] at hU; obtain ⟨rfl, rfl⟩ := hU
          simp only [eval, evalRhs]
          cases hes : evalArgs ρ es with
          | none => rfl
          | some vs =>
            dsimp only
            by_cases hlen : vs.length = ci.arity
            · simp only [hlen, ↓reduceIte]
              have hce' : ∀ w ci' es', (w, ci', es') ∈ cenvBind P.known cenv x ci es → jpVarBoundArgs es' ≤ v0 := by
                intro w ci' es' hm; unfold cenvBind at hm; split at hm
                · rcases List.mem_cons.mp hm with heq | ht
                  · cases heq; exact hBnd.2.1
                  · exact hCeB w ci' es' (List.mem_filter.mp ht).1
                · exact hCeB w ci' es' (List.mem_filter.mp hm).1
              exact ih body body' (ρ.insert x (.ctor ci vs)) _ v0 v' J₁ J₂ hbsz
                (cenvAllOk_bind hCenv x ci es hes) hce' hBnd.2.2 h1 hJ
            · simp only [hlen, ↓reduceIte]
      | call g as =>
        simp only [unpackTopJpCode] at hU
        cases h1 : unpackTopJpCode P.known (cenvKill cenv x) v0 body with
        | mk body' v' =>
          simp only [h1, Prod.mk.injEq] at hU; obtain ⟨rfl, rfl⟩ := hU
          simp only [eval, hCall]
          cases evalArgs ρ as with
          | none => rfl
          | some vs =>
            dsimp only
            cases evalCall P k g vs with
            | ok v =>
              exact ih body body' (ρ.insert x v) _ v0 v' J₁ J₂ hbsz (cenvAllOk_kill hCenv x v)
                (fun w ci' es' hm => hCeB w ci' es' (List.mem_filter.mp hm).1) hBnd.2.2 h1 hJ
            | timeout | resource _ | trap | stuck => rfl
      | arg _ | proj _ _ _ | prim _ _ =>
        simp only [unpackTopJpCode] at hU
        cases h1 : unpackTopJpCode P.known (cenvKill cenv x) v0 body with
        | mk body' v' =>
          simp only [h1, Prod.mk.injEq] at hU; obtain ⟨rfl, rfl⟩ := hU
          simp only [eval, evalRhs_same_meta (unpackTopJpProg_ctors P) (unpackTopJpProg_known P)]
          cases evalRhs P ρ _ with
          | ok v =>
            exact ih body body' (ρ.insert x v) _ v0 v' J₁ J₂ hbsz (cenvAllOk_kill hCenv x v)
              (fun w ci' es' hm => hCeB w ci' es' (List.mem_filter.mp hm).1) hBnd.2.2 h1 hJ
          | timeout | resource _ | trap | stuck => rfl
    | jp j ps rec b body =>
      simp only [jpVarBoundCode, Nat.max_le] at hBnd
      simp only [unpackTopJpCode] at hU
      cases h1 : unpackTopJpCode P.known (cenvKillAll cenv ps) v0 b with
      | mk b1 v1' =>
        cases h2 : unpackTopJpCode P.known cenv v1' body with
        | mk k1 v2' =>
          simp only [h1, h2] at hU
          have hle1 := unpackTopJpCode_nextV_le h1
          have hle2 := unpackTopJpCode_nextV_le h2
          have hCeKill : ∀ w ci' es', (w, ci', es') ∈ cenvKillAll cenv ps → jpVarBoundArgs es' ≤ v0 :=
            fun w ci' es' hm => hCeB w ci' es' (List.mem_filter.mp hm).1
          have hb1Bnd : jpVarBoundCode b1 ≤ v1' := jpVarBoundCode_unpackTopJp hCeKill hBnd.2.1 h1
          have hsz : body.size + jweight ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: J₁) ≤ m := by
            simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega
          have hBase : eval (unpackTopJpProg P) k ρ J₂ (.jp j ps rec b1 k1) = eval P k ρ J₁ (.jp j ps rec b body) := by
            simp only [eval]
            exact ih body k1 ρ cenv v1' v2' _ _ hsz hCenv
              (fun w ci' es' hm => Nat.le_trans (hCeB w ci' es' hm) hle1) (Nat.le_trans hBnd.2.2 hle1) h2
              (.cons ⟨rfl, rfl, rfl, rfl, rfl, cenv, v0, v1', hCenv, hCeKill, hBnd.2.1, h1⟩ hJ)
          cases rec with
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hU
            obtain ⟨rfl, rfl⟩ := hU; exact hBase
          | false =>
            simp only [Bool.not_false, ↓reduceIte] at hU
            cases hf : findTopUnpackParam P.known cenv j ps b1 k1 with
            | none =>
              simp only [hf, Prod.mk.injEq] at hU; obtain ⟨rfl, rfl⟩ := hU; exact hBase
            | some r =>
              obtain ⟨idx, p, ci⟩ := r
              simp only [hf, Prod.mk.injEq] at hU; obtain ⟨rfl, rfl⟩ := hU
              obtain ⟨hdist, hpAt, hnn, hOdB, hChkK⟩ := findTopUnpackParam_spec hf
              have hRw := eval_rewriteJmp (unpackTopJpProg P) j idx p ci v2' ps b1 ρ J₂
                hnn hdist hpAt (Nat.le_trans hBnd.1 (Nat.le_trans hle1 hle2))
                (Nat.le_trans hb1Bnd hle2) hOdB k k1 ρ cenv hCenv hChkK
              simp only [unpackTopJpProg_known] at hRw
              have hJp1 : eval (unpackTopJpProg P) k ρ J₂
                  (.jp j (replaceAt idx (freshVars v2' ci.arity) ps) false
                    (unpackBody p ci v2' .leaf b1) (rewriteJmp P.known j idx ci cenv k1)) =
                  eval (unpackTopJpProg P) k ρ
                    ({ id := j, charged := false, env := ρ, params := replaceAt idx (freshVars v2' ci.arity) ps,
                       body := unpackBody p ci v2' .leaf b1, isRec := false } :: J₂)
                    (rewriteJmp P.known j idx ci cenv k1) := by simp only [eval]
              have hJp2 : eval (unpackTopJpProg P) k ρ
                  ({ id := j, charged := false, env := ρ, params := ps, body := b1, isRec := false } :: J₂) k1 =
                  eval (unpackTopJpProg P) k ρ J₂ (.jp j ps false b1 k1) := by simp only [eval]
              exact (hJp1.trans (hRw.trans hJp2)).trans hBase
    | jmp j as =>
      simp only [unpackTopJpCode, Prod.mk.injEq] at hU; obtain ⟨rfl, rfl⟩ := hU
      simp only [eval]
      have hlu := lookupJ_forall2 (fun _ _ h => h.1) j hJ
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
          cases evalArgs ρ as with
          | none => rfl
          | some vs =>
            dsimp only
            rw [← he.2.2.2.1, ← he.2.1, ← he.2.2.2.2.1]
            by_cases hlen : vs.length = e₁.params.length
            · simp only [hlen, ↓reduceIte]
              obtain ⟨ce, va, vb, hCe, hCeBa, hBdBnd, hUb⟩ := he.2.2.2.2.2
              cases hch : e₁.charged with
              | true =>
                cases k with
                | zero => rfl
                | succ k0 =>
                  exact hSmall k0 rfl e₁.body e₂.body _ _ va vb (e₁.after r₁) (e₂.after r₂)
                    (cenvAllOk_killAll hCe e₁.params vs) hCeBa hBdBnd hUb (jUnpackTop_after he hr)
              | false =>
                have hw := lookupJ_weight j hl1
                have hwa := e₁.jweight_after r₁
                exact ih e₁.body e₂.body _ _ va vb (e₁.after r₁) (e₂.after r₂)
                  (by simp [Code.size, JEntry.weight, hch] at hm hw hwa ⊢; omega)
                  (cenvAllOk_killAll hCe e₁.params vs) hCeBa hBdBnd hUb (jUnpackTop_after he hr)
            · simp only [hlen, ↓reduceIte]
    | case s alts d =>
      simp only [jpVarBoundCode, Nat.max_le] at hBnd
      simp only [unpackTopJpCode] at hU
      cases ha : unpackTopJpAlts P.known cenv v0 alts with
      | mk alts' va =>
        cases hd : unpackTopJpOpt P.known cenv va d with
        | mk d' vd =>
          simp only [ha, hd, Prod.mk.injEq] at hU; obtain ⟨rfl, rfl⟩ := hU
          simp only [eval, unpackTopJpProg_known]
          cases ρ.get? s with
          | none => rfl
          | some v =>
            dsimp only
            cases v.asCtor P.known with
            | none => rfl
            | some kv =>
              obtain ⟨key, _⟩ := kv; dsimp only
              have hAlts : ∀ (as as' : List Alt) (a0 a1 : Nat),
                  Code.altsSize as + Code.optSize d + jweight J₁ ≤ m →
                  (∀ w ci' es, (w, ci', es) ∈ cenv → jpVarBoundArgs es ≤ a0) →
                  jpVarBoundAlts as ≤ a0 → jpVarBoundOpt d ≤ a0 →
                  unpackTopJpAlts P.known cenv a0 as = (as', a1) → a1 = va →
                  evalAlts (unpackTopJpProg P) k ρ J₂ key as' d' = evalAlts P k ρ J₁ key as d := by
                intro as; induction as with
                | nil =>
                  intro as' a0 a1 hsz hceA _ hbd hua hEq
                  simp only [unpackTopJpAlts, Prod.mk.injEq] at hua; obtain ⟨rfl, rfl⟩ := hua
                  subst hEq
                  cases d with
                  | none => simp only [unpackTopJpOpt, Prod.mk.injEq] at hd; obtain ⟨rfl, _⟩ := hd; simp only [evalAlts]
                  | some dc =>
                    simp only [unpackTopJpOpt] at hd
                    cases h3 : unpackTopJpCode P.known cenv a0 dc with
                    | mk dc' vdc =>
                      simp only [h3, Prod.mk.injEq] at hd; obtain ⟨rfl, _⟩ := hd
                      simp only [evalAlts]
                      exact ih dc dc' ρ cenv a0 vdc J₁ J₂ (by simp [Code.optSize] at hsz; omega) hCenv hceA hbd h3 hJ
                | cons alt rest iha =>
                  obtain ⟨ak, ab⟩ := alt
                  intro as' a0 a1 hsz hceA hba hbd hua hEq
                  simp only [jpVarBoundAlts, Nat.max_le] at hba
                  simp only [unpackTopJpAlts] at hua
                  cases h1 : unpackTopJpCode P.known cenv a0 ab with
                  | mk ab' vab =>
                    cases h2 : unpackTopJpAlts P.known cenv vab rest with
                    | mk r' vr =>
                      simp only [h1, h2, Prod.mk.injEq] at hua; obtain ⟨rfl, rfl⟩ := hua
                      have hle1 := unpackTopJpCode_nextV_le h1
                      simp only [evalAlts]
                      split
                      · exact ih ab ab' ρ cenv a0 vab J₁ J₂ (by simp [Code.altsSize] at hsz; omega) hCenv hceA hba.1 h1 hJ
                      · exact iha r' vab vr (by simp [Code.altsSize] at hsz; omega)
                          (fun w ci' es hm => Nat.le_trans (hceA w ci' es hm) hle1)
                          (Nat.le_trans hba.2 hle1) (Nat.le_trans hbd hle1) h2 hEq
              exact hAlts alts alts' v0 va (by simp [Code.size] at hm; omega) hCeB hBnd.2.1 hBnd.2.2 ha rfl
    | ret _ => simp only [unpackTopJpCode, Prod.mk.injEq] at hU; obtain ⟨rfl, rfl⟩ := hU; simp only [eval]
    | tcall g as => simp only [unpackTopJpCode, Prod.mk.injEq] at hU; obtain ⟨rfl, rfl⟩ := hU; simp only [eval, hCall]
    | trap => simp only [unpackTopJpCode, Prod.mk.injEq] at hU; obtain ⟨rfl, rfl⟩ := hU; simp only [eval]

private theorem unpackTopJpProg_ind (P : Program) :
    ∀ (k : Nat),
      (∀ (c c' : Code) (ρ : Env) (cenv : CtorEnv) (v0 v1 : Nat) (J₁ J₂ : List JEntry),
        CenvAllOk P.known cenv ρ →
        (∀ w ci' es, (w, ci', es) ∈ cenv → jpVarBoundArgs es ≤ v0) →
        jpVarBoundCode c ≤ v0 →
        unpackTopJpCode P.known cenv v0 c = (c', v1) →
        Forall2 (JUnpackTop P) J₁ J₂ →
        eval (unpackTopJpProg P) k ρ J₂ c' = eval P k ρ J₁ c) ∧
      (∀ (g : FunId) (vs : List Val),
        evalCall (unpackTopJpProg P) k g vs = evalCall P k g vs) := by
  intro k; induction k with
  | zero =>
    have hCall : ∀ g vs, evalCall (unpackTopJpProg P) 0 g vs = evalCall P 0 g vs := by
      intro g vs; simp only [evalCall, unpackTopJpProg, map_fun?]
      cases P.fun? g with
      | none => rfl
      | some fd => simp [unpackTopJpFun]
    exact ⟨fun c c' ρ cenv v0 v1 J₁ J₂ hC hCeB hBnd hU hJ =>
      unpackTopJpProg_step P 0 hCall (fun _ h => nomatch h) (c.size + jweight J₁) c c' ρ cenv v0 v1 J₁ J₂
        (Nat.le_refl _) hC hCeB hBnd hU hJ, hCall⟩
  | succ k ih =>
    have hCall : ∀ g vs, evalCall (unpackTopJpProg P) (k + 1) g vs = evalCall P (k + 1) g vs := by
      intro g vs
      simp only [evalCall, unpackTopJpProg, map_fun?]
      cases P.fun? g with
      | none => rfl
      | some fd =>
        simp only [Option.map_some, unpackTopJpFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          cases hu : unpackTopJpCode P.known [] (max fd.vars (jpVarBoundFun fd)) fd.body with
          | mk body' v1 =>
            have hBnd : jpVarBoundCode fd.body ≤ max fd.vars (jpVarBoundFun fd) :=
              Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
            exact ih.1 fd.body body' (bindAll .leaf (fd.params.map (·.1)) vs) []
              (max fd.vars (jpVarBoundFun fd)) v1 [] [] (fun _ _ _ h => nomatch h)
              (fun _ _ _ h => nomatch h) hBnd hu .nil
        · simp only [hlen, ↓reduceIte]
    exact ⟨fun c c' ρ cenv v0 v1 J₁ J₂ hC hCeB hBnd hU hJ =>
      unpackTopJpProg_step P (k + 1) hCall (fun k0 hk => by cases hk; exact ih.1)
        (c.size + jweight J₁) c c' ρ cenv v0 v1 J₁ J₂ (Nat.le_refl _) hC hCeB hBnd hU hJ, hCall⟩

theorem unpackTopJpProg_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (unpackTopJpProg P) i) :=
  sim_of_call_eq (unpackTopJpProg_exports P)
    (fun f => by simp only [unpackTopJpProg, map_fun?]; cases P.fun? f <;> simp [unpackTopJpFun])
    (fun k g vs => (unpackTopJpProg_ind P k).2 g vs) i

/-! ## Combined Stage 1 (`jpFoldProg`) -/

theorem jpFoldRound_size (P : Program) : (jpFoldRound P).size = P.size := rfl
theorem jpFoldRound_exports (P : Program) : (jpFoldRound P).exports = P.exports := rfl
theorem jpFoldRound_ctors (P : Program) : (jpFoldRound P).ctors = P.ctors := rfl
theorem jpFoldRound_known (P : Program) : (jpFoldRound P).known = P.known := rfl

theorem jpFoldProg_size (P : Program) : (jpFoldProg P).size = P.size := rfl
theorem jpFoldProg_exports (P : Program) : (jpFoldProg P).exports = P.exports := rfl
theorem jpFoldProg_ctors (P : Program) : (jpFoldProg P).ctors = P.ctors := rfl
theorem jpFoldProg_known (P : Program) : (jpFoldProg P).known = P.known := rfl

theorem jpFoldRound_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (jpFoldRound P) i) := by
  unfold jpFoldRound
  let P1 := hoistJpProg P
  let P2 := foldCaseJpProg P1
  have s12 : Sim Eq id (firRun P i) (firRun P2 i) :=
    (Sim.comp (Lang.mono P2 i) (hoistJpProg_sim P i) (foldCaseJpProg_sim P1 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  exact (Sim.comp (Lang.mono (dropDeadCtorProg P2) i) s12 (dropDeadCtorProg_sim P2 i)).mono
    fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

theorem jpFoldProg_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (jpFoldProg P) i) := by
  unfold jpFoldProg
  let P1 := jpFoldRound P
  let P2 := jpFoldRound P1
  let P3 := unpackTopJpProg P2
  have s12 : Sim Eq id (firRun P i) (firRun P2 i) :=
    (Sim.comp (Lang.mono P2 i) (jpFoldRound_sim P i) (jpFoldRound_sim P1 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s13 : Sim Eq id (firRun P i) (firRun P3 i) :=
    (Sim.comp (Lang.mono P3 i) s12 (unpackTopJpProg_sim P2 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  exact (Sim.comp (Lang.mono (dropDeadCtorProg P3) i) s13 (dropDeadCtorProg_sim P3 i)).mono
    fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

/-! ## Call-level simulation and parameter preservation for `jpFoldProg` -/

private theorem call_sim_of_eq {P Q : Program} {f : FunId} {vs : List Val}
    (hcall : ∀ k, evalCall Q k f vs = evalCall P k f vs) :
    Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run Q k f vs) where
  forward k _ := ⟨k, by
    show Result.Refines Eq (evalCall P k f vs) (evalCall Q k f vs)
    rw [hcall k]
    exact Result.Refines.refl (fun _ => rfl)⟩
  timeout k h := Or.inl (by
    show evalCall Q k f vs = .timeout
    rw [hcall k]; exact h)

theorem jpFoldRound_call_sim (P : Program) (f : FunId) (vs : List Val) :
    Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (jpFoldRound P) k f vs) := by
  unfold jpFoldRound
  let P1 := hoistJpProg P
  let P2 := foldCaseJpProg P1
  have s1 : Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run P1 k f vs) :=
    call_sim_of_eq fun k => (hoistJpProg_ind P k).2 f vs
  have s2 : Sim Eq id (fun k => Fir.run P1 k f vs) (fun k => Fir.run P2 k f vs) :=
    call_sim_of_eq fun k => (foldCaseJpProg_ind P1 k).2 f vs
  have s12 : Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run P2 k f vs) :=
    (Sim.comp (Fir.run_mono P2 f vs) s1 s2).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  exact (Sim.comp (Fir.run_mono (dropDeadCtorProg P2) f vs) s12
    (dropDeadCtorProg_call_sim P2 f vs)).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

/-- Call-level identity-clock simulation for `jpFoldProg` on every callee. -/
theorem jpFoldProg_call_sim (P : Program) (f : FunId) (vs : List Val) :
    Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (jpFoldProg P) k f vs) := by
  unfold jpFoldProg
  let P1 := jpFoldRound P
  let P2 := jpFoldRound P1
  let P3 := unpackTopJpProg P2
  have s12 : Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run P2 k f vs) :=
    (Sim.comp (Fir.run_mono P2 f vs) (jpFoldRound_call_sim P f vs)
      (jpFoldRound_call_sim P1 f vs)).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s3 : Sim Eq id (fun k => Fir.run P2 k f vs) (fun k => Fir.run P3 k f vs) :=
    call_sim_of_eq fun k => (unpackTopJpProg_ind P2 k).2 f vs
  have s13 : Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run P3 k f vs) :=
    (Sim.comp (Fir.run_mono P3 f vs) s12 s3).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  exact (Sim.comp (Fir.run_mono (dropDeadCtorProg P3) f vs) s13
    (dropDeadCtorProg_call_sim P3 f vs)).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

theorem jpFoldRound_fun_params (P : Program) {f : FunId} {fd : Fun} (hfd : P.fun? f = some fd) :
    ∃ fd', (jpFoldRound P).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  have h1 : (hoistJpProg P).fun? f = some (hoistJpFun fd) := by
    simp only [hoistJpProg, map_fun?, hfd, Option.map_some]
  have h2 : (foldCaseJpProg (hoistJpProg P)).fun? f =
      some (foldCaseJpFun (hoistJpProg P).known (hoistJpFun fd)) := by
    rw [show (foldCaseJpProg (hoistJpProg P)).fun? f =
      ((hoistJpProg P).fun? f).map (foldCaseJpFun (hoistJpProg P).known) from
      map_fun? (foldCaseJpFun (hoistJpProg P).known) (hoistJpProg P) f, h1]
    rfl
  obtain ⟨fd', h3, hp⟩ := dropDeadCtorProg_fun_params _ h2
  exact ⟨fd', h3, hp.trans rfl⟩

theorem jpFoldProg_fun_params (P : Program) {f : FunId} {fd : Fun} (hfd : P.fun? f = some fd) :
    ∃ fd', (jpFoldProg P).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  obtain ⟨fd1, h1, hp1⟩ := jpFoldRound_fun_params P hfd
  obtain ⟨fd2, h2, hp2⟩ := jpFoldRound_fun_params (jpFoldRound P) h1
  have h3 : (unpackTopJpProg (jpFoldRound (jpFoldRound P))).fun? f =
      some (unpackTopJpFun (jpFoldRound (jpFoldRound P)).known fd2) := by
    rw [show (unpackTopJpProg (jpFoldRound (jpFoldRound P))).fun? f =
      ((jpFoldRound (jpFoldRound P)).fun? f).map (unpackTopJpFun (jpFoldRound (jpFoldRound P)).known)
      from map_fun? (unpackTopJpFun (jpFoldRound (jpFoldRound P)).known)
        (jpFoldRound (jpFoldRound P)) f, h2]
    rfl
  obtain ⟨fd4, h4, hp4⟩ := dropDeadCtorProg_fun_params _ h3
  exact ⟨fd4, h4, hp4.trans (Eq.trans rfl (hp2.trans hp1))⟩

end IxCC.Own.Plain.ProjHoist
