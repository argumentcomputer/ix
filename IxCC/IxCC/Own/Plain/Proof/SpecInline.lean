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

/-! ## Equivalence of linear-time `simpCodeFV` and `simpCode` -/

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

mutual
private theorem simpCodeFV_spec (P : Program) (cenv : Src.NatMap CtorInfo) :
    ∀ (c : Code),
      (simpCodeFV P cenv c).1 = simpCode P cenv c ∧
      ∀ x, (simpCodeFV P cenv c).2.contains x = usesVar x (simpCode P cenv c)
  | .bind y r body => by
    have hstep : ∀ (r' : Rhs) (cenv' : Src.NatMap CtorInfo),
        let p := simpCodeFV P cenv' body
        let b := simpCode P cenv' body
        (p.1 = b ∧ ∀ x, p.2.contains x = usesVar x b) →
        (if isDroppableRhs r' && !p.2.contains y then (p.1, p.2) else (.bind y r' p.1, addRhsSet (p.2.erase y) r')).1 =
          (if isDroppableRhs r' && !usesVar y b then b else .bind y r' b) ∧
        ∀ x, (if isDroppableRhs r' && !p.2.contains y then (p.1, p.2) else (.bind y r' p.1, addRhsSet (p.2.erase y) r')).2.contains x =
          usesVar x (if isDroppableRhs r' && !usesVar y b then b else .bind y r' b) := by
      intro r' cenv' p b ⟨h1, h2⟩
      rw [h2 y]
      by_cases hd : (isDroppableRhs r' && !usesVar y b) = true
      · simp only [hd, ↓reduceIte]; exact ⟨h1, h2⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by rw [h1], fun x => ?_⟩
        simp only [usesVar, contains_addRhsSet, contains_erase, h2 x]
    cases r with
    | call g as =>
      simp only [simpCodeFV, simpCode]
      cases simplifyCall P cenv maxSteps g as with
      | none =>
        simp only [Option.getD_none]
        exact hstep (.call g as) (cenv.erase y) (simpCodeFV_spec P (cenv.erase y) body)
      | some r' =>
        simp only [Option.getD_some]
        cases r' with
        | ctor ci args => exact hstep (.ctor ci args) (cenv.insert y ci) (simpCodeFV_spec P (cenv.insert y ci) body)
        | arg a => exact hstep (.arg a) (cenv.erase y) (simpCodeFV_spec P (cenv.erase y) body)
        | proj z ck i => exact hstep (.proj z ck i) (cenv.erase y) (simpCodeFV_spec P (cenv.erase y) body)
        | prim op ps => exact hstep (.prim op ps) (cenv.erase y) (simpCodeFV_spec P (cenv.erase y) body)
        | call h bs => exact hstep (.call h bs) (cenv.erase y) (simpCodeFV_spec P (cenv.erase y) body)
    | ctor ci args =>
      simp only [simpCodeFV, simpCode]
      exact hstep (.ctor ci args) (cenv.insert y ci) (simpCodeFV_spec P (cenv.insert y ci) body)
    | arg a =>
      simp only [simpCodeFV, simpCode]
      exact hstep (.arg a) (cenv.erase y) (simpCodeFV_spec P (cenv.erase y) body)
    | proj z ck i =>
      simp only [simpCodeFV, simpCode]
      exact hstep (.proj z ck i) (cenv.erase y) (simpCodeFV_spec P (cenv.erase y) body)
    | prim op ps =>
      simp only [simpCodeFV, simpCode]
      exact hstep (.prim op ps) (cenv.erase y) (simpCodeFV_spec P (cenv.erase y) body)
  | .jp j ps rec b body => by
    simp only [simpCodeFV, simpCode]
    have ihb := simpCodeFV_spec P (eraseAll cenv ps) b
    have ihk := simpCodeFV_spec P cenv body
    rcases hfb : simpCodeFV P (eraseAll cenv ps) b with ⟨b', bFV⟩
    rcases hfk : simpCodeFV P cenv body with ⟨body', bodyFV⟩
    rw [hfb] at ihb; rw [hfk] at ihk
    obtain ⟨hb1, hb2⟩ := ihb
    obtain ⟨hk1, hk2⟩ := ihk
    dsimp only at hb1 hb2 hk1 hk2 ⊢
    refine ⟨by rw [hb1, hk1], fun x => ?_⟩
    simp only [usesVar, contains_unionSet, contains_eraseAllSet, hb2 x, hk2 x]
  | .jmp j as => by
    refine ⟨rfl, fun x => ?_⟩
    simp only [simpCodeFV, simpCode, usesVar, contains_addArgsSet, contains_leaf, Bool.or_false]
  | .case s alts d => by
    simp only [simpCodeFV, simpCode]
    have iha := simpAltsFV_spec P cenv alts
    have ihd := simpOptFV_spec P cenv d
    rcases hfa : simpAltsFV P cenv alts with ⟨alts', altsFV⟩
    rcases hfd : simpOptFV P cenv d with ⟨d', dFV⟩
    rw [hfa] at iha; rw [hfd] at ihd
    obtain ⟨ha1, ha2⟩ := iha
    obtain ⟨hd1, hd2⟩ := ihd
    dsimp only at ha1 ha2 hd1 hd2 ⊢
    refine ⟨by rw [ha1, hd1], fun x => ?_⟩
    simp only [usesVar, contains_insert, contains_unionSet, ha2 x, hd2 x, Bool.or_assoc]
  | .ret a => by
    refine ⟨rfl, fun x => ?_⟩
    simp only [simpCodeFV, simpCode, usesVar, contains_addArgSet, contains_leaf, Bool.or_false]
  | .tcall g as => by
    simp only [simpCodeFV, simpCode]
    cases simplifyCall P cenv maxSteps g as with
    | none =>
      refine ⟨rfl, fun x => ?_⟩
      simp only [usesVar, contains_addArgsSet, contains_leaf, Bool.or_false]
    | some r' =>
      cases r' with
      | call h as' =>
        refine ⟨rfl, fun x => ?_⟩
        simp only [usesVar, contains_addArgsSet, contains_leaf, Bool.or_false]
      | arg a' =>
        refine ⟨rfl, fun x => ?_⟩
        simp only [usesVar, contains_addArgSet, contains_leaf, Bool.or_false]
      | prim op as' =>
        refine ⟨rfl, fun x => ?_⟩
        simp only [usesVar, rhsUsesVar, argUsesVar, contains_addArgsSet, contains_leaf, Bool.or_false]
        by_cases hx : x = 0 <;> simp [hx]
      | ctor _ _ =>
        refine ⟨rfl, fun x => ?_⟩
        simp only [usesVar, contains_addArgsSet, contains_leaf, Bool.or_false]
      | proj _ _ _ =>
        refine ⟨rfl, fun x => ?_⟩
        simp only [usesVar, contains_addArgsSet, contains_leaf, Bool.or_false]
  | .trap => ⟨rfl, fun _ => rfl⟩

private theorem simpAltsFV_spec (P : Program) (cenv : Src.NatMap CtorInfo) :
    ∀ (alts : List Alt),
      (simpAltsFV P cenv alts).1 = simpAlts P cenv alts ∧
      ∀ x, (simpAltsFV P cenv alts).2.contains x = altsUseVar x (simpAlts P cenv alts)
  | [] => ⟨rfl, fun _ => rfl⟩
  | .mk k b :: rest => by
    simp only [simpAltsFV, simpAlts]
    have ihb := simpCodeFV_spec P cenv b
    have ihr := simpAltsFV_spec P cenv rest
    rcases hfb : simpCodeFV P cenv b with ⟨b', bFV⟩
    rcases hfr : simpAltsFV P cenv rest with ⟨rest', restFV⟩
    rw [hfb] at ihb; rw [hfr] at ihr
    obtain ⟨hb1, hb2⟩ := ihb
    obtain ⟨hr1, hr2⟩ := ihr
    dsimp only at hb1 hb2 hr1 hr2 ⊢
    refine ⟨by rw [hb1, hr1], fun x => ?_⟩
    simp only [altsUseVar, contains_unionSet, hb2 x, hr2 x]

private theorem simpOptFV_spec (P : Program) (cenv : Src.NatMap CtorInfo) :
    ∀ (d : Option Code),
      (simpOptFV P cenv d).1 = simpOpt P cenv d ∧
      ∀ x, (simpOptFV P cenv d).2.contains x = optUsesVar x (simpOpt P cenv d)
  | none => ⟨rfl, fun _ => rfl⟩
  | some c => by
    simp only [simpOptFV, simpOpt]
    have ih := simpCodeFV_spec P cenv c
    rcases hfc : simpCodeFV P cenv c with ⟨c', cFV⟩
    rw [hfc] at ih
    obtain ⟨h1, h2⟩ := ih
    dsimp only at h1 h2 ⊢
    exact ⟨by rw [h1], h2⟩
end

private theorem simpFun_eq (P : Program) (fd : Fun) :
    simpFun P fd = { fd with body := simpCode P .leaf fd.body } := by
  unfold simpFun
  rw [(simpCodeFV_spec P .leaf fd.body).1]

/-! ## Structural preservation -/

theorem simpProg_size (P : Program) : (simpProg P).size = P.size := rfl
theorem simpProg_exports (P : Program) : (simpProg P).exports = P.exports := rfl
theorem simpProg_ctors (P : Program) : (simpProg P).ctors = P.ctors := rfl
theorem simpProg_known (P : Program) : (simpProg P).known = P.known := rfl

theorem simpProg_fun? (P : Program) (f : FunId) :
    (simpProg P).fun? f = (P.fun? f).map (simpFun P) := by
  unfold simpProg Program.fun?; exact nm_map_get? (simpFun P) P.funs f

/-! ## Parameter substitution lemmas -/

private theorem bindAll_get?_of_not_mem {x : Var} {ρ : Env} :
    ∀ {ps : List Var} {vs : List Val}, ¬ x ∈ ps → (bindAll ρ ps vs).get? x = ρ.get? x
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, v :: vs, hmem => by
    have hne : x ≠ p := fun h => hmem (h ▸ List.mem_cons_self)
    have hmem' : ¬ x ∈ ps := fun h => hmem (List.mem_cons_of_mem _ h)
    rw [bindAll, bindAll_get?_of_not_mem hmem', nm_get?_insert_ne hne]

private theorem evalArgs_length {ρ : Env} :
    ∀ {as : List Arg} {vs : List Val}, evalArgs ρ as = some vs → as.length = vs.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [evalArgs] at h
  | a :: as, vs, h => by
    simp only [evalArgs] at h
    cases ha : Arg.eval ρ a with
    | none => rw [ha] at h; cases h
    | some v =>
      rw [ha] at h
      cases hr : evalArgs ρ as with
      | none => rw [hr] at h; cases h
      | some vs' =>
        rw [hr] at h; simp only [Option.some.injEq] at h; subst h
        simp [evalArgs_length hr]

private theorem not_mem_of_contains_false {x : Var} {xs : List Var}
    (h : xs.contains x = false) : ¬ x ∈ xs := by
  intro hm
  have hc : xs.contains x = true := List.contains_iff_mem.mpr hm
  rw [h] at hc; cases hc

private theorem bindAll_evalArg_subst {ρ : Env} :
    ∀ {ps : List Var} {as : List Arg} {vs : List Val},
      evalArgs ρ as = some vs →
      as.length = ps.length →
      allDistinct ps = true →
      ∀ {a : Arg}, argVarsIn ps a = true →
        Arg.eval (bindAll .leaf ps vs) a = Arg.eval ρ (substArg (zipParams ps as) a)
  | [], [], [], _, _, _, a, ha => by
    cases a with
    | var x => simp [argVarsIn] at ha
    | lit _ | erased => rfl
  | p :: ps, a0 :: as, v0 :: vs, hev, hlen, hdist, a, ha => by
    simp only [evalArgs] at hev
    cases ha0 : Arg.eval ρ a0 with
    | none => rw [ha0] at hev; cases hev
    | some v0' =>
      rw [ha0] at hev
      cases hrest : evalArgs ρ as with
      | none => rw [hrest] at hev; cases hev
      | some vs' =>
        rw [hrest] at hev
        simp only [Option.some.injEq, List.cons.injEq] at hev
        obtain ⟨hv0eq, hvseq⟩ := hev
        subst hv0eq; subst hvseq
        simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
        have hnotmem : ¬ p ∈ ps := not_mem_of_contains_false hdist.1
        cases a with
        | lit _ => rfl
        | erased => rfl
        | var x =>
          simp only [Arg.eval, substArg, zipParams, Src.NatMap.getD]
          by_cases hxp : x = p
          · subst hxp
            rw [bindAll, bindAll_get?_of_not_mem hnotmem, nm_get?_insert_self, nm_get?_insert_self]
            exact ha0.symm
          · have hmem : x ∈ ps := by
              have hm : x ∈ p :: ps := List.contains_iff_mem.mp ha
              rcases List.mem_cons.mp hm with rfl | h
              · exact absurd rfl hxp
              · exact h
            rw [nm_get?_insert_ne hxp]
            have ih := bindAll_evalArg_subst hrest (by simp at hlen; omega) hdist.2
              (a := .var x) (List.contains_iff_mem.mpr hmem)
            simp only [Arg.eval, substArg, Src.NatMap.getD] at ih
            rw [bindAll, ← ih]
            clear ih
            have hbind : ∀ (ρ₁ ρ₂ : Env) (qs : List Var) (ws : List Val),
                qs.length = ws.length → x ∈ qs →
                (bindAll ρ₁ qs ws).get? x = (bindAll ρ₂ qs ws).get? x := by
              intro ρ₁ ρ₂ qs; induction qs generalizing ρ₁ ρ₂ with
              | nil => intro _ _ hx; simp at hx
              | cons q qs ihq =>
                intro ws hql hx
                cases ws with
                | nil => simp at hql
                | cons w ws =>
                  by_cases hxq : x ∈ qs
                  · exact ihq (ρ₁.insert q w) (ρ₂.insert q w) ws (by simp at hql; omega) hxq
                  · have hxEq : x = q := by
                      rcases List.mem_cons.mp hx with rfl | h; exact rfl; exact absurd h hxq
                    subst hxEq
                    rw [bindAll, bindAll, bindAll_get?_of_not_mem hxq, bindAll_get?_of_not_mem hxq,
                      nm_get?_insert_self, nm_get?_insert_self]
            have hvlen : ps.length = vs'.length := by
              have := evalArgs_length hrest; simp at hlen; omega
            exact hbind (Src.NatMap.insert .leaf p v0') .leaf ps vs' hvlen hmem
  | [], _ :: _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, a0 :: as, [], hev, _, _, _, _ => by
    simp only [evalArgs] at hev
    cases ha0 : Arg.eval ρ a0 <;> rw [ha0] at hev
    · cases hev
    · cases hr : evalArgs ρ as <;> rw [hr] at hev <;> cases hev

private theorem bindAll_evalArgs_subst {ρ : Env} {ps : List Var} {as : List Arg} {vs : List Val}
    (hev : evalArgs ρ as = some vs) (hlen : as.length = ps.length) (hdist : allDistinct ps = true) :
    ∀ {args : List Arg}, argsVarsIn ps args = true →
      evalArgs (bindAll .leaf ps vs) args = evalArgs ρ (substArgs (zipParams ps as) args)
  | [], _ => rfl
  | a :: rest, h => by
    simp only [argsVarsIn, Bool.and_eq_true] at h
    simp only [evalArgs, substArgs, bindAll_evalArg_subst hev hlen hdist h.1,
      bindAll_evalArgs_subst hev hlen hdist h.2]

private theorem bindAll_get?_head {p : Var} {ps : List Var} {v : Val} {vs : List Val}
    (hdist : allDistinct (p :: ps) = true) :
    (bindAll .leaf (p :: ps) (v :: vs)).get? p = some v := by
  simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
  rw [bindAll, bindAll_get?_of_not_mem (not_mem_of_contains_false hdist.1), nm_get?_insert_self]

/-! ## Constructor environment invariant -/

private def CEnvOk (cenv : Src.NatMap CtorInfo) (ρ : Env) : Prop :=
  ∀ x ci, cenv.get? x = some ci → ∃ vs, ρ.get? x = some (.ctor ci vs)

private theorem cenvOk_leaf (ρ : Env) : CEnvOk .leaf ρ := by
  intro x ci h; simp [Src.NatMap.get?] at h

private theorem cenvOk_insert_ctor {cenv : Src.NatMap CtorInfo} {ρ : Env}
    (h : CEnvOk cenv ρ) (x : Var) (ci : CtorInfo) (vs : List Val) :
    CEnvOk (cenv.insert x ci) (ρ.insert x (.ctor ci vs)) := by
  intro y cy hy
  by_cases hyx : y = x
  · subst hyx
    rw [nm_get?_insert_self] at hy
    simp only [Option.some.injEq] at hy
    subst hy
    exact ⟨vs, nm_get?_insert_self ρ y (.ctor ci vs)⟩
  · rw [nm_get?_insert_ne hyx] at hy
    rw [nm_get?_insert_ne hyx]
    exact h y cy hy

private theorem cenvOk_erase {cenv : Src.NatMap CtorInfo} {ρ : Env}
    (h : CEnvOk cenv ρ) (x : Var) (v : Val) :
    CEnvOk (cenv.erase x) (ρ.insert x v) := by
  intro y cy hy
  by_cases hyx : y = x
  · subst hyx; rw [nm_get?_erase_self] at hy; cases hy
  · rw [nm_get?_erase_ne hyx] at hy
    rw [nm_get?_insert_ne hyx]
    exact h y cy hy

private theorem cenvOk_eraseAll_bindAll :
    ∀ {ps : List Var} {vs : List Val} {cenv : Src.NatMap CtorInfo} {ρ : Env},
      CEnvOk cenv ρ → CEnvOk (eraseAll cenv ps) (bindAll ρ ps vs)
  | [], _, _, _, h => h
  | _ :: _, [], cenv, ρ, h => by
    intro x ci hx
    have hsub : ∀ qs (m : Src.NatMap CtorInfo), (eraseAll m qs).get? x = some ci → m.get? x = some ci := by
      intro qs; induction qs with
      | nil => intro m hm; exact hm
      | cons q qs ih =>
        intro m hm
        have := ih (m.erase q) hm
        by_cases hxq : x = q
        · subst hxq; rw [nm_get?_erase_self] at this; cases this
        · rwa [nm_get?_erase_ne hxq] at this
    exact h x ci (hsub _ cenv hx)
  | p :: ps, v :: vs, cenv, ρ, h => by
    simp only [eraseAll, bindAll]
    exact cenvOk_eraseAll_bindAll (cenvOk_erase h p v)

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

/-! ## Call reduction specification (`stepCall` and `simplifyCall`) -/

private theorem evalAlts_findAlt (P : Program) (k : Nat) (ρ : Env) (J : List JEntry)
    (key : Key.CtorKey) :
    ∀ (alts : List Alt) (dflt : Option Code) (arm : Code),
      findAlt key alts dflt = some arm →
      evalAlts P k ρ J key alts dflt = eval P k ρ J arm
  | [], none, _, h => by simp [findAlt] at h
  | [], some d, arm, h => by simp only [findAlt, Option.some.injEq] at h; subst h; simp only [evalAlts]
  | .mk ak ab :: rest, dflt, arm, h => by
    simp only [findAlt] at h
    simp only [evalAlts]
    by_cases hkeq : ak = key
    · simp only [hkeq, ↓reduceIte, Option.some.injEq] at h ⊢; subst h; rfl
    · simp only [hkeq, ↓reduceIte] at h ⊢; exact evalAlts_findAlt P k ρ J key rest dflt arm h

private theorem asCtor_nonNat {known : Lam.Known} {ci : CtorInfo} {vs : List Val}
    (_h : isNonNatCtor known ci = true) :
    (Val.ctor ci vs).asCtor known = some (ci.key, vs) := by
  simp only [Val.asCtor]

private theorem eval_matchSimple (P : Program) (k : Nat) {ρ : Env} {ps : List Var} {as : List Arg}
    {vs : List Val} {c : Code} {sb : SimpleBody}
    (hev : evalArgs ρ as = some vs) (hlen : as.length = ps.length) (hdist : allDistinct ps = true)
    (hm : matchSimple ps c = some sb) :
    match sb with
    | .prim op pargs => eval P k (bindAll .leaf ps vs) [] c = evalRhs P ρ (.prim op (substArgs (zipParams ps as) pargs))
    | .ctor ci cargs => eval P k (bindAll .leaf ps vs) [] c = evalRhs P ρ (.ctor ci (substArgs (zipParams ps as) cargs))
    | .tcall h targs => eval P k (bindAll .leaf ps vs) [] c =
        match evalArgs ρ (substArgs (zipParams ps as) targs) with
        | some vs' => evalCall P k h vs'
        | none => .stuck
    | .ret a => eval P k (bindAll .leaf ps vs) [] c = evalRhs P ρ (.arg (substArg (zipParams ps as) a)) := by
  cases c with
  | bind r rhs body =>
    cases rhs with
    | prim op pargs =>
      cases body with
      | ret a =>
        cases a with
        | var r' =>
          simp only [matchSimple] at hm
          split at hm
          · rename_i hcond
            cases hm
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨rfl, hvars⟩ := hcond
            simp only [eval, evalRhs, bindAll_evalArgs_subst hev hlen hdist hvars]
            cases evalArgs ρ (substArgs (zipParams ps as) pargs) with
            | none => rfl
            | some pvs =>
              dsimp only
              cases primResult P op pvs with
              | ok v => simp [Arg.eval, nm_get?_insert_self, Result.ofOption]
              | timeout => rfl
              | resource _ => rfl
              | trap => rfl
              | stuck => rfl
          · cases hm
        | lit _ | erased => simp [matchSimple] at hm
      | _ => simp [matchSimple] at hm
    | ctor ci cargs =>
      cases body with
      | ret a =>
        cases a with
        | var r' =>
          simp only [matchSimple] at hm
          split at hm
          · rename_i hcond
            cases hm
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨rfl, hvars⟩ := hcond
            simp only [eval, evalRhs, bindAll_evalArgs_subst hev hlen hdist hvars]
            cases evalArgs ρ (substArgs (zipParams ps as) cargs) with
            | none => rfl
            | some cvs =>
              by_cases hlen' : cvs.length = ci.arity <;>
                simp [hlen', Arg.eval, nm_get?_insert_self, Result.ofOption]
          · cases hm
        | lit _ | erased => simp [matchSimple] at hm
      | _ => simp [matchSimple] at hm
    | _ => simp [matchSimple] at hm
  | tcall h targs =>
    simp only [matchSimple] at hm
    split at hm
    · rename_i hvars; cases hm
      simp only [eval, bindAll_evalArgs_subst hev hlen hdist hvars]
      rfl
    · cases hm
  | ret a =>
    simp only [matchSimple] at hm
    split at hm
    · rename_i hvar; cases hm
      simp only [eval, evalRhs, bindAll_evalArg_subst hev hlen hdist hvar]
    · cases hm
  | _ => simp [matchSimple] at hm

private theorem stepCall_spec (P : Program) {cenv : Src.NatMap CtorInfo} {ρ : Env}
    (hcenv : CEnvOk cenv ρ) {g : FunId} {as : List Arg} {vs : List Val} {rhs' : Rhs}
    (hev : evalArgs ρ as = some vs) (hstep : stepCall P cenv g as = some rhs') :
    ∀ k,
      match rhs' with
      | .prim op pargs => evalCall P (k + 1) g vs = evalRhs P ρ (.prim op pargs)
      | .ctor ci cargs => evalCall P (k + 1) g vs = evalRhs P ρ (.ctor ci cargs)
      | .arg a' => evalCall P (k + 1) g vs = evalRhs P ρ (.arg a')
      | .call h as' => evalCall P (k + 1) g vs =
          match evalArgs ρ as' with
          | some vs' => evalCall P k h vs'
          | none => .stuck
      | _ => False := by
  intro k
  unfold stepCall at hstep
  cases hfg : P.fun? g with
  | none => rw [hfg] at hstep; cases hstep
  | some fd =>
    rw [hfg] at hstep
    dsimp only at hstep
    split at hstep
    · rename_i hlenDist
      simp only [Bool.and_eq_true, beq_iff_eq] at hlenDist
      obtain ⟨hlen, hdist⟩ := hlenDist
      have hvlen : vs.length = fd.params.length := by
        have := evalArgs_length hev; simp at hlen; omega
      have hcallEq : evalCall P (k + 1) g vs =
          eval P k (bindAll .leaf (fd.params.map (·.1)) vs) [] fd.body := by
        simp [evalCall, hfg, hvlen]
      cases hms : matchSimple (fd.params.map (·.1)) fd.body with
      | some sb =>
        rw [hms] at hstep
        have hspec := eval_matchSimple P k hev hlen hdist hms
        cases sb with
        | prim op pargs => cases hstep; rw [hcallEq]; exact hspec
        | ctor ci cargs => cases hstep; rw [hcallEq]; exact hspec
        | tcall h targs => cases hstep; rw [hcallEq]; exact hspec
        | ret a => cases hstep; rw [hcallEq]; exact hspec
      | none =>
        rw [hms] at hstep
        cases hbd : fd.body with
        | case p0 alts dflt =>
          rw [hbd] at hstep
          cases hps : fd.params.map (·.1) with
          | nil => rw [hps] at hstep; cases hstep
          | cons p0' restPs =>
            rw [hps] at hstep
            cases has : as with
            | nil => rw [has] at hstep; cases hstep
            | cons a0 restAs =>
              rw [has] at hstep
              cases a0 with
              | lit _ | erased => cases hstep
              | var v0 =>
                dsimp only at hstep
                split at hstep
                · rename_i hp0eq
                  simp only [beq_iff_eq] at hp0eq; subst hp0eq
                  cases hci : cenv.get? v0 with
                  | none => rw [hci] at hstep; cases hstep
                  | some ci =>
                    rw [hci] at hstep
                    dsimp only at hstep
                    split at hstep
                    · rename_i hnn
                      cases hfa : findAlt ci.key alts dflt with
                      | none => rw [hfa] at hstep; cases hstep
                      | some arm =>
                        rw [hfa] at hstep
                        dsimp only [Bind.bind, Option.bind] at hstep
                        cases hms2 : matchSimple (p0 :: restPs) arm with
                        | none => rw [hms2] at hstep; cases hstep
                        | some sb =>
                          rw [hms2] at hstep
                          obtain ⟨fvs, hρv0⟩ := hcenv v0 ci hci
                          have hvs0 : ∃ restVs, vs = .ctor ci fvs :: restVs := by
                            rw [has] at hev
                            simp only [evalArgs, Arg.eval, hρv0] at hev
                            cases hr : evalArgs ρ restAs with
                            | none => rw [hr] at hev; cases hev
                            | some rvs =>
                              rw [hr] at hev; simp only [Option.some.injEq] at hev
                              exact ⟨rvs, hev.symm⟩
                          obtain ⟨restVs, rfl⟩ := hvs0
                          have hdist' : allDistinct (p0 :: restPs) = true := hps ▸ hdist
                          have hlen' : (Arg.var v0 :: restAs).length = (p0 :: restPs).length := by
                            rw [← has, ← hps]; exact hlen
                          have hev' : evalArgs ρ (Arg.var v0 :: restAs) = some (.ctor ci fvs :: restVs) :=
                            has ▸ hev
                          have hhead : (bindAll .leaf (p0 :: restPs) (.ctor ci fvs :: restVs)).get? p0 =
                              some (.ctor ci fvs) := bindAll_get?_head hdist'
                          have hcaseEq : eval P k (bindAll .leaf (fd.params.map (·.1)) (.ctor ci fvs :: restVs))
                              [] fd.body =
                              eval P k (bindAll .leaf (p0 :: restPs) (.ctor ci fvs :: restVs)) [] arm := by
                            rw [hbd, hps]
                            simp only [eval, hhead, asCtor_nonNat hnn]
                            exact evalAlts_findAlt P k _ [] ci.key alts dflt arm hfa
                          have hspec := eval_matchSimple P k hev' hlen' hdist' hms2
                          rw [hcallEq, hcaseEq]
                          cases sb with
                          | prim op pargs => cases hstep; exact hspec
                          | ctor ci' cargs => cases hstep; exact hspec
                          | tcall h targs => cases hstep; exact hspec
                          | ret a => cases hstep; exact hspec
                    · cases hstep
                · cases hstep
        | _ => rw [hbd] at hstep; cases hstep
    · cases hstep

private theorem evalCall_zero_timeout_or_stuck (P : Program) (g : FunId) (vs : List Val) :
    evalCall P 0 g vs = .timeout ∨ evalCall P 0 g vs = .stuck := by
  simp only [evalCall]
  cases P.fun? g with
  | none => exact Or.inr rfl
  | some fd => by_cases h : vs.length = fd.params.length <;> simp [h]

private theorem simplifyCall_spec (P : Program) {cenv : Src.NatMap CtorInfo} {ρ : Env}
    (hcenv : CEnvOk cenv ρ) :
    ∀ (fuel : Nat) {g : FunId} {as : List Arg} {vs : List Val} {rhs' : Rhs},
      evalArgs ρ as = some vs →
      simplifyCall P cenv fuel g as = some rhs' →
      ∃ d, 1 ≤ d ∧ d ≤ fuel ∧
        (∀ k, k < d → evalCall P k g vs = .timeout ∨ evalCall P k g vs = .stuck) ∧
        (∀ k,
          evalCall P (k + d) g vs = .stuck ∨
          match rhs' with
          | .prim op pargs => evalCall P (k + d) g vs = evalRhs P ρ (.prim op pargs)
          | .ctor ci cargs => evalCall P (k + d) g vs = evalRhs P ρ (.ctor ci cargs)
          | .arg a' => evalCall P (k + d) g vs = evalRhs P ρ (.arg a')
          | .call h as' => evalCall P (k + d) g vs =
              match evalArgs ρ as' with
              | some vs' => evalCall P k h vs'
              | none => .stuck
          | _ => False) := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ h; simp [simplifyCall] at h
  | succ fuel ih =>
    intro g as vs rhs' hev hsimp
    simp only [simplifyCall] at hsimp
    cases hst : stepCall P cenv g as with
    | none => rw [hst] at hsimp; cases hsimp
    | some r1 =>
      rw [hst] at hsimp
      have hs1 := stepCall_spec P hcenv hev hst
      cases r1 with
      | call h as1 =>
        dsimp only at hsimp
        cases hrec : simplifyCall P cenv fuel h as1 with
        | none =>
          rw [hrec] at hsimp; cases hsimp
          refine ⟨1, by omega, by omega, ?_, fun k => Or.inr (hs1 k)⟩
          intro k hk
          have hk0 : k = 0 := by omega
          subst hk0; exact evalCall_zero_timeout_or_stuck P g vs
        | some rhs2 =>
          rw [hrec] at hsimp; cases hsimp
          cases hev1 : evalArgs ρ as1 with
          | none =>
            refine ⟨1, by omega, by omega, ?_, ?_⟩
            · intro k hk
              have hk0 : k = 0 := by omega
              subst hk0; exact evalCall_zero_timeout_or_stuck P g vs
            · intro k; left; have h1 := hs1 k; dsimp only at h1; rwa [hev1] at h1
          | some vs1 =>
            obtain ⟨d2, hd2lo, hd2hi, hlt2, heq2⟩ := ih hev1 hrec
            refine ⟨d2 + 1, by omega, by omega, ?_, ?_⟩
            · intro k hk
              cases k with
              | zero => exact evalCall_zero_timeout_or_stuck P g vs
              | succ k0 =>
                have h1 := hs1 k0; dsimp only at h1; rw [hev1] at h1; rw [h1]; exact hlt2 k0 (by omega)
            · intro k
              have h1 := hs1 (k + d2); dsimp only at h1; rw [hev1] at h1
              rw [show k + (d2 + 1) = (k + d2) + 1 by omega, h1]
              exact heq2 k
      | prim op pargs =>
        cases hsimp
        exact ⟨1, by omega, by omega,
          fun k hk => by cases k with | zero => exact evalCall_zero_timeout_or_stuck P g vs | succ _ => omega,
          fun k => Or.inr (hs1 k)⟩
      | arg a' =>
        cases hsimp
        exact ⟨1, by omega, by omega,
          fun k hk => by cases k with | zero => exact evalCall_zero_timeout_or_stuck P g vs | succ _ => omega,
          fun k => Or.inr (hs1 k)⟩
      | ctor ci cargs =>
        cases hsimp
        exact ⟨1, by omega, by omega,
          fun k hk => by cases k with | zero => exact evalCall_zero_timeout_or_stuck P g vs | succ _ => omega,
          fun k => Or.inr (hs1 k)⟩
      | proj _ _ _ => exact False.elim (hs1 0)

/-! ## Droppable RHS and resource-freedom helpers -/

private theorem evalPrim_nonArr_ok_or_stuck (P : Program) {op : Lam.Prim} (hna : op.isArr = false)
    (vs : List Val) :
    primResult P op vs = .stuck ∨ ∃ v, primResult P op vs = .ok v := by
  unfold primResult
  cases natArgs vs with
  | none => dsimp only; rw [arrResult_of_not_arr hna]; exact Or.inl rfl
  | some ns =>
    dsimp only
    cases op.sem ns with
    | none => dsimp only; rw [arrResult_of_not_arr hna]; exact Or.inl rfl
    | some sr =>
      cases sr with
      | nat n => exact Or.inr ⟨.lit (.nat n), rfl⟩
      | bool b =>
        dsimp only
        cases boolVal P b with
        | none => exact Or.inl (by simp [Result.ofOption])
        | some v => exact Or.inr ⟨v, by simp [Result.ofOption]⟩

private theorem droppable_result (P : Program) (ρ : Env) {r : Rhs} (hd : isDroppableRhs r = true) :
    evalRhs P ρ r = .stuck ∨ ∃ v, evalRhs P ρ r = .ok v := by
  cases r with
  | arg a =>
    simp only [evalRhs, Result.ofOption]
    cases Arg.eval ρ a with
    | none => exact Or.inl rfl
    | some v => exact Or.inr ⟨v, rfl⟩
  | ctor ci as =>
    simp only [evalRhs]
    cases evalArgs ρ as with
    | none => exact Or.inl rfl
    | some vs =>
      dsimp only
      by_cases h : vs.length = ci.arity
      · simp only [h, ↓reduceIte]; exact Or.inr ⟨.ctor ci vs, rfl⟩
      · left; simp only [h, ↓reduceIte]
  | prim op as =>
    simp only [isDroppableRhs, Bool.not_eq_true'] at hd
    simp only [evalRhs]
    cases evalArgs ρ as with
    | none => exact Or.inl rfl
    | some vs => exact evalPrim_nonArr_ok_or_stuck P hd vs
  | proj _ _ _ => simp [isDroppableRhs] at hd
  | call _ _ => simp [isDroppableRhs] at hd

private theorem evalRhs_simpProg (P : Program) (ρ : Env) (r : Rhs) :
    evalRhs (simpProg P) ρ r = evalRhs P ρ r := by
  cases r with
  | prim op as =>
    simp only [evalRhs, primResult, boolVal, simpProg_ctors, simpProg_known, Program.ctorInfo?]
  | _ => simp [evalRhs, simpProg_known]

private theorem evalPrim_ne_resource (P : Program) (op : Lam.Prim) (vs : List Val) (res : Sem.Resource) :
    primResult P op vs ≠ .resource res := by
  have ofOpt : ∀ (o : Option Val), Result.ofOption o ≠ .resource res := by
    intro o; cases o <;> simp [Result.ofOption]
  have harr : ∀ (lc : Option (CtorInfo × CtorInfo)), arrResult lc op vs ≠ .resource res := by
    intro lc
    cases op with
    | arr aop =>
      cases aop <;> simp [arrResult, Src.ArrOp.eval] <;>
        repeat (first | split | exact ofOpt _ | intro h; cases h)
    | _ => simp [arrResult]
  unfold primResult
  cases natArgs vs with
  | none => exact harr _
  | some ns =>
    dsimp only
    cases op.sem ns with
    | none => exact harr _
    | some sr =>
      cases sr with
      | nat _ => intro h; cases h
      | bool b => exact ofOpt _

private theorem evalRhs_ne_resource (P : Program) (ρ : Env) (r : Rhs) (res : Sem.Resource) :
    evalRhs P ρ r ≠ .resource res := by
  cases r with
  | arg a => simp only [evalRhs]; cases Arg.eval ρ a <;> simp [Result.ofOption]
  | ctor ci as =>
    simp only [evalRhs]
    cases evalArgs ρ as with
    | none => simp
    | some vs => dsimp only; by_cases h : vs.length = ci.arity <;> simp [h]
  | proj y ck i =>
    simp only [evalRhs]
    cases ρ.get? y with
    | none => simp
    | some v =>
      dsimp only
      cases v.asCtor P.known with
      | none => simp
      | some p =>
        dsimp only; split
        · cases p.2[i]? <;> simp [Result.ofOption]
        · simp
  | prim op as =>
    simp only [evalRhs]
    cases evalArgs ρ as with
    | none => simp
    | some vs => exact evalPrim_ne_resource P op vs res
  | call _ _ => simp [evalRhs]

private theorem eval_ne_resource_step (P : Program) (res : Sem.Resource) (k : Nat)
    (hCall : ∀ g vs, evalCall P k g vs ≠ .resource res)
    (hSmall : ∀ k0, k = k0 + 1 → ∀ c ρ J, eval P k0 ρ J c ≠ .resource res) :
    ∀ m c ρ J, c.size + jweight J ≤ m → eval P k ρ J c ≠ .resource res := by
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
        | none => intro h; cases h
        | some vs =>
          dsimp only
          cases hcg : evalCall P k g vs with
          | ok v => exact ih body (ρ.insert x v) J (by simp [Code.size] at hm; omega)
          | resource r' => intro h; cases h; exact hCall g vs hcg
          | timeout | trap | stuck => intro h; cases h
      | arg a =>
        simp only [eval]
        cases hr : evalRhs P ρ (.arg a) with
        | ok v => exact ih body (ρ.insert x v) J (by simp [Code.size] at hm; omega)
        | resource _ => intro h; cases h; exact evalRhs_ne_resource P ρ (.arg a) res hr
        | timeout | trap | stuck => intro h; cases h
      | ctor ci as =>
        simp only [eval]
        cases hr : evalRhs P ρ (.ctor ci as) with
        | ok v => exact ih body (ρ.insert x v) J (by simp [Code.size] at hm; omega)
        | resource _ => intro h; cases h; exact evalRhs_ne_resource P ρ (.ctor ci as) res hr
        | timeout | trap | stuck => intro h; cases h
      | proj y ck i =>
        simp only [eval]
        cases hr : evalRhs P ρ (.proj y ck i) with
        | ok v => exact ih body (ρ.insert x v) J (by simp [Code.size] at hm; omega)
        | resource _ => intro h; cases h; exact evalRhs_ne_resource P ρ (.proj y ck i) res hr
        | timeout | trap | stuck => intro h; cases h
      | prim op as =>
        simp only [eval]
        cases hr : evalRhs P ρ (.prim op as) with
        | ok v => exact ih body (ρ.insert x v) J (by simp [Code.size] at hm; omega)
        | resource _ => intro h; cases h; exact evalRhs_ne_resource P ρ (.prim op as) res hr
        | timeout | trap | stuck => intro h; cases h
    | jp j ps rec b body =>
      simp only [eval]
      exact ih body ρ _ (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega)
    | jmp j as =>
      simp only [eval]
      cases hl : lookupJ j J with
      | none => intro h; cases h
      | some p =>
        obtain ⟨e, r⟩ := p
        cases evalArgs ρ as with
        | none => intro h; cases h
        | some vs =>
          dsimp only; split
          · cases hch : e.charged with
            | true =>
              cases k with
              | zero => intro h; cases h
              | succ k0 => exact hSmall k0 rfl e.body (bindAll e.env e.params vs) (e.after r)
            | false =>
              have hw := lookupJ_weight j hl
              have hwa : jweight (e.after r) = jweight r := e.jweight_after r
              exact ih e.body (bindAll e.env e.params vs) (e.after r)
                (by simp [Code.size, JEntry.weight, hch] at hm hw ⊢; omega)
          · intro h; cases h
    | case s alts d =>
      simp only [eval]
      cases ρ.get? s with
      | none => intro h; cases h
      | some v =>
        dsimp only
        cases v.asCtor P.known with
        | none => intro h; cases h
        | some p =>
          dsimp only
          have hAlts : ∀ as', Code.altsSize as' + Code.optSize d + jweight J ≤ m →
              evalAlts P k ρ J p.1 as' d ≠ .resource res := by
            intro as'; induction as' with
            | nil =>
              intro hsz; cases d with
              | none => simp only [evalAlts]; intro h; cases h
              | some dc => simp only [evalAlts]; exact ih dc ρ J (by simp [Code.optSize] at hsz; omega)
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro hsz; simp only [evalAlts]; split
                · exact ih ab ρ J (by simp [Code.altsSize] at hsz; omega)
                · exact ihA (by simp [Code.altsSize] at hsz; omega)
          exact hAlts alts (by simp [Code.size] at hm; omega)
    | ret a => simp only [eval]; cases Arg.eval ρ a <;> simp [Result.ofOption]
    | tcall g as =>
      simp only [eval]
      cases evalArgs ρ as with
      | none => intro h; cases h
      | some vs => exact hCall g vs
    | trap => simp only [eval]; intro h; cases h

private theorem eval_and_call_ne_resource (P : Program) (res : Sem.Resource) :
    ∀ k, (∀ g vs, evalCall P k g vs ≠ .resource res) ∧ (∀ c ρ J, eval P k ρ J c ≠ .resource res) := by
  intro k; induction k with
  | zero =>
    have hc : ∀ g vs, evalCall P 0 g vs ≠ .resource res := by
      intro g vs; rcases evalCall_zero_timeout_or_stuck P g vs with h | h <;> rw [h] <;> intro hc <;> cases hc
    exact ⟨hc, fun c ρ J => eval_ne_resource_step P res 0 hc (fun _ h => by omega)
      (c.size + jweight J) c ρ J (Nat.le_refl _)⟩
  | succ k ih =>
    have hc : ∀ g vs, evalCall P (k + 1) g vs ≠ .resource res := by
      intro g vs
      simp only [evalCall]
      cases P.fun? g with
      | none => intro h; cases h
      | some fd =>
        dsimp only; split
        · exact ih.2 fd.body _ []
        · intro h; cases h
    exact ⟨hc, fun c ρ J => eval_ne_resource_step P res (k + 1) hc (fun k0 hk => by cases hk; exact ih.2)
      (c.size + jweight J) c ρ J (Nat.le_refl _)⟩

/-! ## Join stack relation -/

private structure SimpJRel (P : Program) (e₁ e₂ : JEntry) : Prop where
  id_eq : e₁.id = e₂.id
  charged_eq : e₁.charged = e₂.charged
  isRec_eq : e₁.isRec = e₂.isRec
  env_eq : e₁.env = e₂.env
  params_eq : e₁.params = e₂.params
  body_eq : ∃ cenv, CEnvOk cenv e₁.env ∧ e₂.body = simpCode P (eraseAll cenv e₁.params) e₁.body

private theorem simpJRel_after {P : Program} {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : SimpJRel P e₁ e₂) (hr : Forall2 (SimpJRel P) r₁ r₂) :
    Forall2 (SimpJRel P) (e₁.after r₁) (e₂.after r₂) := by
  cases h1 : e₁.isRec with
  | false =>
    have h2 : e₂.isRec = false := he.isRec_eq.symm.trans h1
    simp only [JEntry.after, h1, h2]; exact hr
  | true =>
    have h2 : e₂.isRec = true := he.isRec_eq.symm.trans h1
    simp only [JEntry.after, h1, h2]
    exact .cons ⟨he.id_eq, rfl, rfl, he.env_eq, he.params_eq, he.body_eq⟩ hr

private theorem simpJRel_lookup {P : Program} (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 (SimpJRel P) J₁ J₂ →
      match lookupJ j J₁, lookupJ j J₂ with
      | none, none => True
      | some (e₁, r₁), some (e₂, r₂) => SimpJRel P e₁ e₂ ∧ Forall2 (SimpJRel P) r₁ r₂
      | _, _ => False
  | [], [], .nil => trivial
  | e₁ :: r₁, e₂ :: r₂, .cons he hr => by
    simp only [lookupJ, he.id_eq]
    by_cases hje : e₂.id = j
    · simp only [hje, ↓reduceIte]; exact ⟨he, hr⟩
    · simp only [hje, ↓reduceIte]; exact simpJRel_lookup j hr

/-! ## Part 1: Forward simulation (same clock `k`) -/

private theorem refines_of_ne_timeout_bind {r₁ r₂ : Result Val} {f₁ f₂ : Val → Result Val}
    (hnt : (match (generalizing := false) r₁ with
      | .ok v => f₁ v
      | .timeout => .timeout
      | .resource r => .resource r
      | .trap => .trap
      | .stuck => .stuck) ≠ .timeout)
    (hr : r₁ ≠ .timeout → Result.Refines Eq r₁ r₂)
    (hf : ∀ v, r₁ = .ok v → f₁ v ≠ .timeout → Result.Refines Eq (f₁ v) (f₂ v)) :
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
  cases r₁ with
  | timeout => exact absurd rfl hnt
  | stuck => exact .stuck
  | trap =>
    have h := hr (by intro hc; cases hc)
    cases h with
    | trap => exact .trap
    | resource _ => exact .resource _
  | resource res =>
    have h := hr (by intro hc; cases hc)
    cases h with
    | resource _ => exact .resource _
  | ok v =>
    have h := hr (by intro hc; cases hc)
    cases h with
    | ok heq =>
      subst heq
      exact hf v rfl hnt
    | resource _ => exact .resource _

private theorem refines_drop_rhs (P : Program) (k : Nat) (ρ : Env) (J₁ J₂ : List JEntry)
    (x : Var) (r' : Rhs) (body body' : Code) (hd : isDroppableRhs r' = true)
    (hu : usesVar x body' = false)
    (hbind : ∀ v, evalRhs P ρ r' = .ok v →
      eval P k (ρ.insert x v) J₁ body ≠ .timeout →
      Result.Refines Eq (eval P k (ρ.insert x v) J₁ body) (eval (simpProg P) k (ρ.insert x v) J₂ body'))
    (hnt : (match evalRhs P ρ r' with
      | .ok v => eval P k (ρ.insert x v) J₁ body
      | .timeout => .timeout
      | .resource r => .resource r
      | .trap => .trap
      | .stuck => .stuck) ≠ .timeout) :
    Result.Refines Eq
      (match evalRhs P ρ r' with
       | .ok v => eval P k (ρ.insert x v) J₁ body
       | .timeout => .timeout
       | .resource r => .resource r
       | .trap => .trap
       | .stuck => .stuck)
      (eval (simpProg P) k ρ J₂ body') := by
  rcases droppable_result P ρ hd with hst | ⟨v, hok⟩
  · rw [hst]; exact .stuck
  · rw [hok] at hnt ⊢
    rw [← eval_unused (simpProg P) k ρ J₂ x v body' hu]
    exact hbind v hok hnt

private theorem evalCall_refines_mono (P : Program) {k₁ k₂ : Nat} (hle : k₁ ≤ k₂)
    {g : FunId} {vs : List Val} {r₁ : Result Val}
    (hr : Result.Refines Eq r₁ (evalCall P k₁ g vs))
    (hnt : r₁ ≠ .timeout) :
    Result.Refines Eq r₁ (evalCall P k₂ g vs) := by
  have hmono : ClockMono fun k => evalCall P k g vs := evalCall_mono (P := P) g vs
  generalize heq : evalCall P k₁ g vs = r₂ at hr
  cases hr with
  | stuck => exact .stuck
  | timeout => exact absurd rfl hnt
  | ok hv =>
    have hne : evalCall P k₁ g vs ≠ .timeout := by rw [heq]; intro h; cases h
    have h2 := hmono hle hne
    dsimp only at h2; rw [heq] at h2; rw [h2]; exact .ok hv
  | trap =>
    have hne : evalCall P k₁ g vs ≠ .timeout := by rw [heq]; intro h; cases h
    have h2 := hmono hle hne
    dsimp only at h2; rw [heq] at h2; rw [h2]; exact .trap
  | resource f =>
    have hne : evalCall P k₁ g vs ≠ .timeout := by rw [heq]; intro h; cases h
    have h2 := hmono hle hne
    dsimp only at h2; rw [heq] at h2; rw [h2]; exact .resource f

private theorem eval_forward_step (P : Program) (k : Nat)
    (hCallLe : ∀ k' ≤ k, ∀ g vs, evalCall P k' g vs ≠ .timeout →
      Result.Refines Eq (evalCall P k' g vs) (evalCall (simpProg P) k' g vs))
    (hSmall : ∀ k0, k = k0 + 1 →
      ∀ (cenv : Src.NatMap CtorInfo) (c : Code) (ρ : Env) (J₁ J₂ : List JEntry),
        CEnvOk cenv ρ →
        Forall2 (SimpJRel P) J₁ J₂ →
        eval P k0 ρ J₁ c ≠ .timeout →
        Result.Refines Eq (eval P k0 ρ J₁ c) (eval (simpProg P) k0 ρ J₂ (simpCode P cenv c))) :
    ∀ (m : Nat) (cenv : Src.NatMap CtorInfo) (c : Code) (ρ : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      CEnvOk cenv ρ →
      Forall2 (SimpJRel P) J₁ J₂ →
      eval P k ρ J₁ c ≠ .timeout →
      Result.Refines Eq (eval P k ρ J₁ c) (eval (simpProg P) k ρ J₂ (simpCode P cenv c)) := by
  intro m; induction m with
  | zero => intro _ c _ J₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro cenv c ρ J₁ J₂ hm hcenv hJ hnt
    cases c with
    | bind x r body =>
      have hbodySz : body.size + jweight J₁ ≤ m := by simp [Code.size] at hm; omega
      have hCtorNext : ∀ (ci : CtorInfo) (as : List Arg) (v : Val),
          evalRhs P ρ (.ctor ci as) = .ok v → CEnvOk (cenv.insert x ci) (ρ.insert x v) := by
        intro ci as v hok
        simp only [evalRhs] at hok
        cases has : evalArgs ρ as with
        | none => rw [has] at hok; cases hok
        | some vs =>
          rw [has] at hok; dsimp only at hok
          split at hok
          · cases hok; exact cenvOk_insert_ctor hcenv x ci vs
          · cases hok
      cases r with
      | call g as =>
        simp only [simpCode]
        cases hsimp : simplifyCall P cenv maxSteps g as with
        | none =>
          simp only [Option.getD_none, isDroppableRhs, Bool.false_and, Bool.false_eq_true, ↓reduceIte, eval]
          simp only [eval] at hnt
          cases hev : evalArgs ρ as with
          | none => exact .stuck
          | some vs =>
            rw [hev] at hnt; dsimp only at hnt ⊢
            exact refines_of_ne_timeout_bind hnt
              (fun hcn => hCallLe k (Nat.le_refl k) g vs hcn)
              (fun v _ hbn => ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
                (cenvOk_erase hcenv x v) hJ hbn)
        | some rhs' =>
          simp only [Option.getD_some]
          simp only [eval] at hnt ⊢
          cases hev : evalArgs ρ as with
          | none => exact .stuck
          | some vs =>
            rw [hev] at hnt; dsimp only at hnt ⊢
            obtain ⟨d, hdlo, hdhi, hlt, heq⟩ := simplifyCall_spec P hcenv maxSteps hev hsimp
            have hnotTo : evalCall P k g vs ≠ .timeout := by
              intro hto; rw [hto] at hnt; exact hnt rfl
            have hdk : d ≤ k ∨ evalCall P k g vs = .stuck := by
              by_cases h : d ≤ k
              · exact Or.inl h
              · rcases hlt k (by omega) with hto | hst
                · exact absurd hto hnotTo
                · exact Or.inr hst
            rcases hdk with hdk | hst
            · have hkd : (k - d) + d = k := by omega
              have hspec := heq (k - d)
              rw [hkd] at hspec
              rcases hspec with hst | hspec
              · rw [hst]; exact .stuck
              · cases rhs' with
                | prim op pargs =>
                  dsimp only at hspec; rw [hspec] at hnt ⊢
                  by_cases hdrop : (isDroppableRhs (.prim op pargs) && !usesVar x (simpCode P (cenv.erase x) body)) = true
                  · simp only [hdrop, ↓reduceIte]
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
                    exact refines_drop_rhs P k ρ J₁ J₂ x (.prim op pargs) body _ hdrop.1 hdrop.2
                      (fun v _ hbn => ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
                        (cenvOk_erase hcenv x v) hJ hbn) hnt
                  · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_simpProg]
                    exact refines_of_ne_timeout_bind hnt
                      (fun _ => Result.Refines.refl (fun _ => rfl))
                      (fun v _ hbn => ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
                        (cenvOk_erase hcenv x v) hJ hbn)
                | arg a' =>
                  dsimp only at hspec; rw [hspec] at hnt ⊢
                  by_cases hdrop : (isDroppableRhs (.arg a') && !usesVar x (simpCode P (cenv.erase x) body)) = true
                  · simp only [hdrop, ↓reduceIte]
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
                    exact refines_drop_rhs P k ρ J₁ J₂ x (.arg a') body _ hdrop.1 hdrop.2
                      (fun v _ hbn => ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
                        (cenvOk_erase hcenv x v) hJ hbn) hnt
                  · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_simpProg]
                    exact refines_of_ne_timeout_bind hnt
                      (fun _ => Result.Refines.refl (fun _ => rfl))
                      (fun v _ hbn => ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
                        (cenvOk_erase hcenv x v) hJ hbn)
                | call h as' =>
                  dsimp only at hspec
                  simp only [isDroppableRhs, Bool.false_and, Bool.false_eq_true, ↓reduceIte, eval]
                  rw [hspec] at hnt ⊢
                  cases hev' : evalArgs ρ as' with
                  | none => exact .stuck
                  | some vs' =>
                    rw [hev'] at hnt; dsimp only at hnt ⊢
                    exact refines_of_ne_timeout_bind hnt
                      (fun hcn => evalCall_refines_mono (simpProg P) (by omega) (hCallLe (k - d) (by omega) h vs' hcn) hcn)
                      (fun v _ hbn => ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
                        (cenvOk_erase hcenv x v) hJ hbn)
                | ctor ci cargs =>
                  dsimp only at hspec; rw [hspec] at hnt ⊢
                  by_cases hdrop : (isDroppableRhs (.ctor ci cargs) && !usesVar x (simpCode P (cenv.insert x ci) body)) = true
                  · simp only [hdrop, ↓reduceIte]
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
                    exact refines_drop_rhs P k ρ J₁ J₂ x (.ctor ci cargs) body _ hdrop.1 hdrop.2
                      (fun v hok hbn => ih (cenv.insert x ci) body (ρ.insert x v) J₁ J₂ hbodySz
                        (hCtorNext ci cargs v hok) hJ hbn) hnt
                  · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_simpProg]
                    exact refines_of_ne_timeout_bind hnt
                      (fun _ => Result.Refines.refl (fun _ => rfl))
                      (fun v hok hbn => ih (cenv.insert x ci) body (ρ.insert x v) J₁ J₂ hbodySz
                        (hCtorNext ci cargs v hok) hJ hbn)
                | proj _ _ _ => exact False.elim hspec
            · rw [hst]; exact .stuck
      | ctor ci as =>
        simp only [simpCode]
        simp only [eval] at hnt ⊢
        by_cases hdrop : (isDroppableRhs (.ctor ci as) && !usesVar x (simpCode P (cenv.insert x ci) body)) = true
        · simp only [hdrop, ↓reduceIte]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
          exact refines_drop_rhs P k ρ J₁ J₂ x (.ctor ci as) body _ hdrop.1 hdrop.2
            (fun v hok hbn => ih (cenv.insert x ci) body (ρ.insert x v) J₁ J₂ hbodySz
              (hCtorNext ci as v hok) hJ hbn) hnt
        · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_simpProg]
          exact refines_of_ne_timeout_bind hnt
            (fun _ => Result.Refines.refl (fun _ => rfl))
            (fun v hok hbn => ih (cenv.insert x ci) body (ρ.insert x v) J₁ J₂ hbodySz
              (hCtorNext ci as v hok) hJ hbn)
      | arg a =>
        simp only [simpCode]
        simp only [eval] at hnt ⊢
        by_cases hdrop : (isDroppableRhs (.arg a) && !usesVar x (simpCode P (cenv.erase x) body)) = true
        · simp only [hdrop, ↓reduceIte]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
          exact refines_drop_rhs P k ρ J₁ J₂ x (.arg a) body _ hdrop.1 hdrop.2
            (fun v _ hbn => ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
              (cenvOk_erase hcenv x v) hJ hbn) hnt
        · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_simpProg]
          exact refines_of_ne_timeout_bind hnt
            (fun _ => Result.Refines.refl (fun _ => rfl))
            (fun v _ hbn => ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
              (cenvOk_erase hcenv x v) hJ hbn)
      | prim op as =>
        simp only [simpCode]
        simp only [eval] at hnt ⊢
        by_cases hdrop : (isDroppableRhs (.prim op as) && !usesVar x (simpCode P (cenv.erase x) body)) = true
        · simp only [hdrop, ↓reduceIte]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
          exact refines_drop_rhs P k ρ J₁ J₂ x (.prim op as) body _ hdrop.1 hdrop.2
            (fun v _ hbn => ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
              (cenvOk_erase hcenv x v) hJ hbn) hnt
        · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_simpProg]
          exact refines_of_ne_timeout_bind hnt
            (fun _ => Result.Refines.refl (fun _ => rfl))
            (fun v _ hbn => ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
              (cenvOk_erase hcenv x v) hJ hbn)
      | proj y ck i =>
        simp only [simpCode, isDroppableRhs, Bool.false_and, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_simpProg]
        simp only [eval] at hnt
        exact refines_of_ne_timeout_bind hnt
          (fun _ => Result.Refines.refl (fun _ => rfl))
          (fun v _ hbn => ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
            (cenvOk_erase hcenv x v) hJ hbn)
    | jp j ps rec b body =>
      simp only [simpCode, eval] at hnt ⊢
      have hje : SimpJRel P
          { id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec }
          { id := j, charged := false, env := ρ, params := ps, body := simpCode P (eraseAll cenv ps) b, isRec := rec } :=
        ⟨rfl, rfl, rfl, rfl, rfl, ⟨cenv, hcenv, rfl⟩⟩
      exact ih cenv body ρ _ _
        (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega) hcenv (.cons hje hJ) hnt
    | jmp j as =>
      simp only [simpCode, eval] at hnt ⊢
      have hlu := simpJRel_lookup j hJ
      cases hl1 : lookupJ j J₁ with
      | none =>
        rw [hl1] at hlu
        cases hl2 : lookupJ j J₂ with
        | none => exact .stuck
        | some _ => rw [hl2] at hlu; exact False.elim hlu
      | some p1 =>
        obtain ⟨e₁, r₁⟩ := p1; rw [hl1] at hlu
        cases hl2 : lookupJ j J₂ with
        | none => rw [hl2] at hlu; exact False.elim hlu
        | some p2 =>
          obtain ⟨e₂, r₂⟩ := p2; rw [hl2] at hlu
          obtain ⟨hje, hr⟩ := hlu
          rw [hl1] at hnt
          cases hev : evalArgs ρ as with
          | none => exact .stuck
          | some vs =>
            rw [hev] at hnt
            obtain ⟨cenvJ, hcenvJ, hbodyJ⟩ := hje.body_eq
            dsimp only at hnt ⊢
            rw [← hje.params_eq, ← hje.charged_eq, ← hje.env_eq, hbodyJ]
            by_cases hlen : vs.length = e₁.params.length
            · simp only [hlen, ↓reduceIte] at hnt ⊢
              cases hch : e₁.charged with
              | true =>
                rw [hch] at hnt
                cases k with
                | zero => exact absurd rfl hnt
                | succ k0 =>
                  exact hSmall k0 rfl (eraseAll cenvJ e₁.params) e₁.body
                    (bindAll e₁.env e₁.params vs) (e₁.after r₁) (e₂.after r₂)
                    (cenvOk_eraseAll_bindAll hcenvJ) (simpJRel_after hje hr) hnt
              | false =>
                rw [hch] at hnt
                have hw := lookupJ_weight j hl1
                have hwa : jweight (e₁.after r₁) = jweight r₁ := e₁.jweight_after r₁
                exact ih (eraseAll cenvJ e₁.params) e₁.body (bindAll e₁.env e₁.params vs)
                  (e₁.after r₁) (e₂.after r₂)
                  (by simp [Code.size, JEntry.weight, hch] at hm hw ⊢; omega)
                  (cenvOk_eraseAll_bindAll hcenvJ) (simpJRel_after hje hr) hnt
            · simp only [hlen, ↓reduceIte]; exact .stuck
    | case s alts d =>
      simp only [simpCode, eval, simpProg_known] at hnt ⊢
      cases hs : ρ.get? s with
      | none => exact .stuck
      | some v =>
        rw [hs] at hnt; dsimp only at hnt ⊢
        cases hac : v.asCtor P.known with
        | none => exact .stuck
        | some kv =>
          obtain ⟨key, _⟩ := kv; rw [hac] at hnt; dsimp only at hnt ⊢
          have hAlts : ∀ (as' : List Alt),
              Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              evalAlts P k ρ J₁ key as' d ≠ .timeout →
              Result.Refines Eq (evalAlts P k ρ J₁ key as' d)
                (evalAlts (simpProg P) k ρ J₂ key (simpAlts P cenv as') (simpOpt P cenv d)) := by
            intro as'; induction as' with
            | nil =>
              intro hsz hnt'
              cases d with
              | none => simp only [evalAlts, simpAlts, simpOpt]; exact .stuck
              | some dc =>
                simp only [evalAlts, simpAlts, simpOpt] at hnt' ⊢
                exact ih cenv dc ρ J₁ J₂ (by simp [Code.optSize] at hsz; omega) hcenv hJ hnt'
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro hsz hnt'
                simp only [simpAlts, evalAlts] at hnt' ⊢
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte] at hnt' ⊢
                  exact ih cenv ab ρ J₁ J₂ (by simp [Code.altsSize] at hsz; omega) hcenv hJ hnt'
                · simp only [hkeq, ↓reduceIte] at hnt' ⊢
                  exact ihA (by simp [Code.altsSize] at hsz; omega) hnt'
          exact hAlts alts (by simp [Code.size] at hm; omega) hnt
    | ret a =>
      simp only [simpCode, eval]; exact Result.Refines.refl (fun _ => rfl)
    | tcall g as =>
      simp only [simpCode]
      simp only [eval] at hnt
      cases hev : evalArgs ρ as with
      | none =>
        rw [eval, hev]; exact .stuck
      | some vs =>
        rw [hev] at hnt; dsimp only at hnt
        cases hsimp : simplifyCall P cenv maxSteps g as with
        | none =>
          simp only [eval, hev]
          exact hCallLe k (Nat.le_refl k) g vs hnt
        | some rhs' =>
          obtain ⟨d, hdlo, hdhi, hlt, heq⟩ := simplifyCall_spec P hcenv maxSteps hev hsimp
          have hdk : d ≤ k ∨ evalCall P k g vs = .stuck := by
            by_cases h : d ≤ k
            · exact Or.inl h
            · rcases hlt k (by omega) with hto | hst
              · exact absurd hto hnt
              · exact Or.inr hst
          rcases hdk with hdk | hst
          · have hkd : (k - d) + d = k := by omega
            have hspec := heq (k - d); rw [hkd] at hspec
            rcases hspec with hst | hspec
            · simp only [eval, hev, hst]; exact .stuck
            · cases rhs' with
              | call h as' =>
                dsimp only at hspec
                simp only [eval, hev]; rw [hspec]
                cases hev' : evalArgs ρ as' with
                | none => exact .stuck
                | some vs' =>
                  rw [hspec, hev'] at hnt; dsimp only at hnt ⊢
                  exact evalCall_refines_mono (simpProg P) (by omega) (hCallLe (k - d) (by omega) h vs' hnt) hnt
              | arg a' =>
                dsimp only at hspec
                simp only [eval, hev]; rw [hspec]; simp only [evalRhs]
                exact Result.Refines.refl (fun _ => rfl)
              | prim op pargs =>
                dsimp only at hspec
                simp only [eval, hev, evalRhs_simpProg]; rw [hspec]
                cases evalRhs P ρ (.prim op pargs) with
                | ok v => simp [Arg.eval, nm_get?_insert_self, Result.ofOption]; exact .ok rfl
                | stuck => exact .stuck
                | trap => exact .trap
                | timeout => exact .timeout
                | resource f => exact .resource f
              | ctor _ _ =>
                simp only [eval, hev]
                exact hCallLe k (Nat.le_refl k) g vs hnt
              | proj _ _ _ => exact False.elim hspec
          · simp only [eval, hev, hst]; exact .stuck
    | trap => simp only [simpCode, eval]; exact .trap

private theorem eval_and_call_forward (P : Program) :
    ∀ k,
      (∀ g vs, evalCall P k g vs ≠ .timeout →
        Result.Refines Eq (evalCall P k g vs) (evalCall (simpProg P) k g vs)) ∧
      (∀ cenv c ρ J₁ J₂, CEnvOk cenv ρ → Forall2 (SimpJRel P) J₁ J₂ →
        eval P k ρ J₁ c ≠ .timeout →
        Result.Refines Eq (eval P k ρ J₁ c) (eval (simpProg P) k ρ J₂ (simpCode P cenv c))) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    have hCall : ∀ g vs, evalCall P k g vs ≠ .timeout →
        Result.Refines Eq (evalCall P k g vs) (evalCall (simpProg P) k g vs) := by
      intro g vs hnt
      cases k with
      | zero =>
        rcases evalCall_zero_timeout_or_stuck P g vs with h | h
        · exact absurd h hnt
        · rw [h]; exact .stuck
      | succ k0 =>
        simp only [evalCall, simpProg_fun?] at hnt ⊢
        cases hf : P.fun? g with
        | none => exact .stuck
        | some fd =>
          rw [hf] at hnt
          simp only [Option.map_some, simpFun_eq] at hnt ⊢
          by_cases hlen : vs.length = fd.params.length
          · simp only [hlen, ↓reduceIte] at hnt ⊢
            exact (ihk k0 (by omega)).2 .leaf fd.body (bindAll .leaf (fd.params.map (·.1)) vs)
              [] [] (cenvOk_leaf _) .nil hnt
          · simp only [hlen, ↓reduceIte]; exact .stuck
    have hCallLe : ∀ k' ≤ k, ∀ g vs, evalCall P k' g vs ≠ .timeout →
        Result.Refines Eq (evalCall P k' g vs) (evalCall (simpProg P) k' g vs) := by
      intro k' hk'
      by_cases hlt : k' < k
      · exact (ihk k' hlt).1
      · have : k' = k := by omega
        subst this; exact hCall
    exact ⟨hCall, fun cenv c ρ J₁ J₂ hcenv hJ hnt =>
      eval_forward_step P k hCallLe (fun k0 hk0 => (ihk k0 (by omega)).2)
        (c.size + jweight J₁) cenv c ρ J₁ J₂ (Nat.le_refl _) hcenv hJ hnt⟩

/-! ## Part 2: Backward non-timeout simulation (for `Sim.timeout`) -/

/-- Maximum body size over a `NatMap Fun`. -/
def maxBodySzMap : Src.NatMap Fun → Nat
  | .leaf => 0
  | .node v z o =>
    Nat.max (match v with | some fd => fd.body.size | none => 0)
      (Nat.max (maxBodySzMap z) (maxBodySzMap o))

/-- Maximum body size across all functions of `P`. -/
def maxBodySz (P : Program) : Nat := maxBodySzMap P.funs

private theorem maxBodySzMap_ge :
    ∀ (m : Src.NatMap Fun) (g : FunId) (fd : Fun),
      m.get? g = some fd → fd.body.size ≤ maxBodySzMap m
  | .leaf, _, _, h => by simp [Src.NatMap.get?] at h
  | .node v z o, g, fd, h => by
    simp only [Src.NatMap.get?] at h
    simp only [maxBodySzMap]
    split at h
    · rw [h]; exact Nat.le_max_left _ _
    · split at h
      · have ih := maxBodySzMap_ge z (g / 2) fd h
        exact Nat.le_trans ih (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · have ih := maxBodySzMap_ge o (g / 2) fd h
        exact Nat.le_trans ih (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

private theorem fun_body_size_le (P : Program) {g : FunId} {fd : Fun} (h : P.fun? g = some fd) :
    fd.body.size ≤ maxBodySz P :=
  maxBodySzMap_ge P.funs g fd h

/-- Step multiplier per target clock tick. -/
def stepMul (P : Program) : Nat := (maxSteps + 1) * maxBodySz P + (maxSteps + 1)

/-- Source clock corresponding to target clock `k`. -/
def clockMap (P : Program) (k : Nat) : Nat :=
  stepMul P * k + (maxSteps + 1) * maxBodySz P + (maxSteps + 1)

private theorem mul_steps_le {a b : Nat} (h : a ≤ b) :
    (maxSteps + 1) * a ≤ (maxSteps + 1) * b :=
  Nat.mul_le_mul_left (maxSteps + 1) h

private theorem stepMul_mul_succ (P : Program) (k0 : Nat) :
    stepMul P * (k0 + 1) = stepMul P * k0 + (maxSteps + 1) * maxBodySz P + (maxSteps + 1) := by
  rw [Nat.mul_succ]; unfold stepMul; omega

private theorem maxSteps_le_mul_pos {n : Nat} (hn : 1 ≤ n) :
    maxSteps + 1 ≤ (maxSteps + 1) * n := by
  calc maxSteps + 1 = (maxSteps + 1) * 1 := (Nat.mul_one _).symm
    _ ≤ (maxSteps + 1) * n := Nat.mul_le_mul_left _ hn

private def JBounded (B : Nat) : List JEntry → Prop
  | [] => True
  | e :: r => e.body.size + jweight (e.after r) ≤ B ∧ JBounded B r

private theorem jBounded_lookup {B : Nat} (j : JoinId) :
    ∀ {J : List JEntry}, JBounded B J →
      match lookupJ j J with
      | none => True
      | some (e, r) => e.body.size + jweight (e.after r) ≤ B ∧ JBounded B (e.after r)
  | [], _ => trivial
  | e :: r, ⟨hbd, hrest⟩ => by
    simp only [lookupJ]
    by_cases hje : e.id = j
    · simp only [hje, ↓reduceIte]
      refine ⟨hbd, ?_⟩
      cases hr : e.isRec with
      | false => simp [JEntry.after, hr]; exact hrest
      | true =>
        simp only [JEntry.after, hr] at hbd ⊢
        refine ⟨?_, hrest⟩
        simpa [JEntry.after, hr] using hbd
    · simp only [hje, ↓reduceIte]; exact jBounded_lookup j hrest

private theorem eval_ne_timeout_mono (P : Program) (ρ : Env) (J : List JEntry) (c : Code)
    {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) (hne : eval P k₁ ρ J c ≠ .timeout) :
    eval P k₂ ρ J c ≠ .timeout := by
  intro hto
  have h := eval_mono (P := P) ρ J c hle hne
  dsimp only at h
  rw [hto] at h
  exact hne h.symm

private theorem eval_not_timeout_step (P : Program) (k : Nat)
    (hSmall : ∀ k0, k = k0 + 1 →
      ∀ (cenv : Src.NatMap CtorInfo) (c : Code) (ρ : Env) (J₁ J₂ : List JEntry),
        CEnvOk cenv ρ →
        Forall2 (SimpJRel P) J₁ J₂ →
        c.size + jweight J₁ ≤ maxBodySz P →
        JBounded (maxBodySz P) J₁ →
        eval (simpProg P) k0 ρ J₂ (simpCode P cenv c) ≠ .timeout →
        eval P (stepMul P * k0 + (maxSteps + 1) * (c.size + jweight J₁)) ρ J₁ c ≠ .timeout) :
    ∀ (m : Nat) (cenv : Src.NatMap CtorInfo) (c : Code) (ρ : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      CEnvOk cenv ρ →
      Forall2 (SimpJRel P) J₁ J₂ →
      c.size + jweight J₁ ≤ maxBodySz P →
      JBounded (maxBodySz P) J₁ →
      eval (simpProg P) k ρ J₂ (simpCode P cenv c) ≠ .timeout →
      eval P (stepMul P * k + (maxSteps + 1) * (c.size + jweight J₁)) ρ J₁ c ≠ .timeout := by
  intro m; induction m with
  | zero => intro _ c _ J₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro cenv c ρ J₁ J₂ hm hcenv hJ hbm hJb hnt
    let s := stepMul P * k + (maxSteps + 1) * (c.size + jweight J₁)
    show eval P s ρ J₁ c ≠ .timeout
    cases c with
    | bind x r body =>
      have hbodySz : body.size + jweight J₁ ≤ m := by simp [Code.size] at hm; omega
      have hbodyBm : body.size + jweight J₁ ≤ maxBodySz P := by simp [Code.size] at hbm; omega
      have hsBodyLe : stepMul P * k + (maxSteps + 1) * (body.size + jweight J₁) ≤ s := by
        have hmul := mul_steps_le (a := body.size + jweight J₁)
          (b := (Code.bind x r body).size + jweight J₁) (by simp [Code.size])
        simp only [s]; omega
      have hCtorNext : ∀ (ci : CtorInfo) (as : List Arg) (v : Val),
          evalRhs P ρ (.ctor ci as) = .ok v → CEnvOk (cenv.insert x ci) (ρ.insert x v) := by
        intro ci as v hok
        simp only [evalRhs] at hok
        cases has : evalArgs ρ as with
        | none => rw [has] at hok; cases hok
        | some vs =>
          rw [has] at hok; dsimp only at hok
          split at hok
          · cases hok; exact cenvOk_insert_ctor hcenv x ci vs
          · cases hok
      have hDropHelp : ∀ (r' : Rhs) (cenv' : Src.NatMap CtorInfo),
          isDroppableRhs r' = true →
          usesVar x (simpCode P cenv' body) = false →
          (∀ v, evalRhs P ρ r' = .ok v → CEnvOk cenv' (ρ.insert x v)) →
          eval (simpProg P) k ρ J₂ (simpCode P cenv' body) ≠ .timeout →
          (match evalRhs P ρ r' with
           | .ok v => eval P s (ρ.insert x v) J₁ body
           | .timeout => .timeout
           | .resource res => .resource res
           | .trap => .trap
           | .stuck => .stuck) ≠ .timeout := by
        intro r' cenv' hd hu hc' hnt'
        rcases droppable_result P ρ hd with hst | ⟨v, hok⟩
        · rw [hst]; intro hc; cases hc
        · rw [hok]
          have hnt2 : eval (simpProg P) k (ρ.insert x v) J₂ (simpCode P cenv' body) ≠ .timeout := by
            rwa [eval_unused (simpProg P) k ρ J₂ x v _ hu]
          exact eval_ne_timeout_mono P (ρ.insert x v) J₁ body hsBodyLe
            (ih cenv' body (ρ.insert x v) J₁ J₂ hbodySz (hc' v hok) hJ hbodyBm hJb hnt2)
      cases r with
      | call g as =>
        simp only [simpCode] at hnt
        simp only [eval]
        cases hev : evalArgs ρ as with
        | none => intro hc; cases hc
        | some vs =>
          dsimp only
          cases hsimp : simplifyCall P cenv maxSteps g as with
          | none =>
            simp only [hsimp, Option.getD_none, isDroppableRhs, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, eval, hev] at hnt
            have hcn : evalCall (simpProg P) k g vs ≠ .timeout := by
              intro hto; rw [hto] at hnt; exact hnt rfl
            cases k with
            | zero =>
              rcases evalCall_zero_timeout_or_stuck (simpProg P) g vs with h | h
              · exact absurd h hcn
              · simp only [evalCall, simpProg_fun?] at h
                cases hf : P.fun? g with
                | none => simp [evalCall, hf]
                | some fd =>
                  rw [hf] at h; simp only [Option.map_some, simpFun_eq] at h
                  by_cases hlen : vs.length = fd.params.length
                  · simp [hlen] at h
                  · simp [evalCall, hf, hlen]
            | succ k0 =>
              simp only [evalCall, simpProg_fun?] at hcn hnt
              cases hf : P.fun? g with
              | none => simp [evalCall, hf]
              | some fd =>
                rw [hf] at hcn hnt
                simp only [Option.map_some, simpFun_eq] at hcn hnt
                by_cases hlen : vs.length = fd.params.length
                · simp only [hlen, ↓reduceIte] at hcn hnt
                  have hfdSz : fd.body.size + jweight [] ≤ maxBodySz P := by
                    simpa [jweight] using fun_body_size_le P hf
                  have hsrcBody := hSmall k0 rfl .leaf fd.body
                    (bindAll .leaf (fd.params.map (·.1)) vs) [] [] (cenvOk_leaf _) .nil hfdSz trivial hcn
                  have hsPos : 1 ≤ s := by
                    have hmul := stepMul_mul_succ P k0
                    simp only [s]; omega
                  have hsrcCallN : evalCall P s g vs ≠ .timeout := by
                    cases hs : s with
                    | zero => omega
                    | succ s0 =>
                      simp only [evalCall, hf, hlen, ↓reduceIte]
                      have hmulLe := mul_steps_le hfdSz
                      have hmul := stepMul_mul_succ P k0
                      have hle : stepMul P * k0 + (maxSteps + 1) * (fd.body.size + jweight []) ≤ s0 := by
                        simp only [s] at hs; omega
                      exact eval_ne_timeout_mono P _ [] fd.body hle hsrcBody
                  cases hcg : evalCall P s g vs with
                  | timeout => exact absurd hcg hsrcCallN
                  | stuck | trap | resource _ => intro hc; cases hc
                  | ok v =>
                    have hfwd := (eval_and_call_forward P s).1 g vs hsrcCallN
                    rw [hcg] at hfwd
                    generalize htc : evalCall (simpProg P) s g vs = tr at hfwd
                    cases hfwd with
                    | ok hvEq =>
                      subst hvEq
                      have hmono := evalCall_mono (P := simpProg P) g vs
                      have hne1 : evalCall (simpProg P) (k0 + 1) g vs ≠ .timeout := by
                        simp [evalCall, simpProg_fun?, hf, simpFun_eq, hlen, hcn]
                      have hne2 : evalCall (simpProg P) s g vs ≠ .timeout := by rw [htc]; intro hc; cases hc
                      have htarget : evalCall (simpProg P) (k0 + 1) g vs = .ok v := by
                        rw [hmono.eq_of_ne_timeout hne1 hne2, htc]
                      have hbdEq : eval (simpProg P) k0 (bindAll .leaf (fd.params.map (·.1)) vs) []
                          (simpCode P .leaf fd.body) = .ok v := by
                        simpa [evalCall, simpProg_fun?, hf, simpFun_eq, hlen] using htarget
                      rw [hbdEq] at hnt
                      exact eval_ne_timeout_mono P (ρ.insert x v) J₁ body hsBodyLe
                        (ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
                          (cenvOk_erase hcenv x v) hJ hbodyBm hJb hnt)
                    | resource f =>
                      exact absurd htc ((eval_and_call_ne_resource (simpProg P) f s).1 g vs)
                · simp [evalCall, hf, hlen]
          | some rhs' =>
            simp only [hsimp, Option.getD_some] at hnt
            obtain ⟨d, hdlo, hdhi, _, heq⟩ := simplifyCall_spec P hcenv maxSteps hev hsimp
            have hsd : d ≤ s := by
              have h1 := maxSteps_le_mul_pos (n := (Code.bind x (.call g as) body).size + jweight J₁)
                (by simp [Code.size]; omega)
              simp only [s]; omega
            have hspec := heq (s - d)
            rw [Nat.sub_add_cancel hsd] at hspec
            rcases hspec with hst | hspec
            · rw [hst]; intro hc; cases hc
            · cases rhs' with
              | prim op pargs =>
                dsimp only at hspec; rw [hspec]
                by_cases hdrop : (isDroppableRhs (.prim op pargs) && !usesVar x (simpCode P (cenv.erase x) body)) = true
                · simp only [hdrop, ↓reduceIte] at hnt
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
                  exact hDropHelp (.prim op pargs) (cenv.erase x) hdrop.1 hdrop.2
                    (fun v _ => cenvOk_erase hcenv x v) hnt
                · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_simpProg] at hnt
                  cases hpr : evalRhs P ρ (.prim op pargs) with
                  | ok v =>
                    rw [hpr] at hnt
                    exact eval_ne_timeout_mono P (ρ.insert x v) J₁ body hsBodyLe
                      (ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
                        (cenvOk_erase hcenv x v) hJ hbodyBm hJb hnt)
                  | stuck | trap | resource _ => intro hc; cases hc
                  | timeout => rw [hpr] at hnt; exact absurd rfl hnt
              | arg a' =>
                dsimp only at hspec; rw [hspec]
                by_cases hdrop : (isDroppableRhs (.arg a') && !usesVar x (simpCode P (cenv.erase x) body)) = true
                · simp only [hdrop, ↓reduceIte] at hnt
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
                  exact hDropHelp (.arg a') (cenv.erase x) hdrop.1 hdrop.2
                    (fun v _ => cenvOk_erase hcenv x v) hnt
                · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_simpProg] at hnt
                  cases hpr : evalRhs P ρ (.arg a') with
                  | ok v =>
                    rw [hpr] at hnt
                    exact eval_ne_timeout_mono P (ρ.insert x v) J₁ body hsBodyLe
                      (ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
                        (cenvOk_erase hcenv x v) hJ hbodyBm hJb hnt)
                  | stuck | trap | resource _ => intro hc; cases hc
                  | timeout => rw [hpr] at hnt; exact absurd rfl hnt
              | call h as' =>
                dsimp only at hspec
                simp only [isDroppableRhs, Bool.false_and, Bool.false_eq_true, ↓reduceIte, eval] at hnt
                rw [hspec]
                cases hev' : evalArgs ρ as' with
                | none => intro hc; cases hc
                | some vs' =>
                  rw [hev'] at hnt; dsimp only at hnt ⊢
                  have hcn : evalCall (simpProg P) k h vs' ≠ .timeout := by
                    intro hto; rw [hto] at hnt; exact hnt rfl
                  cases k with
                  | zero =>
                    rcases evalCall_zero_timeout_or_stuck (simpProg P) h vs' with hz | hz
                    · exact absurd hz hcn
                    · simp only [evalCall, simpProg_fun?] at hz
                      cases hf : P.fun? h with
                      | none => simp [evalCall, hf]
                      | some fd =>
                        rw [hf] at hz; simp only [Option.map_some, simpFun_eq] at hz
                        by_cases hlen : vs'.length = fd.params.length
                        · simp [hlen] at hz
                        · simp [evalCall, hf, hlen]
                  | succ k0 =>
                    simp only [evalCall, simpProg_fun?] at hcn hnt
                    cases hf : P.fun? h with
                    | none => simp [evalCall, hf]
                    | some fd =>
                      rw [hf] at hcn hnt
                      simp only [Option.map_some, simpFun_eq] at hcn hnt
                      by_cases hlen : vs'.length = fd.params.length
                      · simp only [hlen, ↓reduceIte] at hcn hnt
                        have hfdSz : fd.body.size + jweight [] ≤ maxBodySz P := by
                          simpa [jweight] using fun_body_size_le P hf
                        have hsrcBody := hSmall k0 rfl .leaf fd.body
                          (bindAll .leaf (fd.params.map (·.1)) vs') [] [] (cenvOk_leaf _) .nil hfdSz trivial hcn
                        have hsdPos : 1 ≤ s - d := by
                          have hmul := stepMul_mul_succ P k0
                          simp only [s]; omega
                        have hsrcCallN : evalCall P (s - d) h vs' ≠ .timeout := by
                          cases hsd' : s - d with
                          | zero => omega
                          | succ s0 =>
                            simp only [evalCall, hf, hlen, ↓reduceIte]
                            have hmulLe := mul_steps_le hfdSz
                            have hmul := stepMul_mul_succ P k0
                            have h1 := maxSteps_le_mul_pos (n := (Code.bind x (.call g as) body).size + jweight J₁)
                              (by simp [Code.size]; omega)
                            have hle : stepMul P * k0 + (maxSteps + 1) * (fd.body.size + jweight []) ≤ s0 := by
                              simp only [s] at hsd'; omega
                            exact eval_ne_timeout_mono P _ [] fd.body hle hsrcBody
                        cases hch : evalCall P (s - d) h vs' with
                        | timeout => exact absurd hch hsrcCallN
                        | stuck | trap | resource _ => intro hc; cases hc
                        | ok v =>
                          have hfwd := (eval_and_call_forward P (s - d)).1 h vs' hsrcCallN
                          rw [hch] at hfwd
                          generalize htc : evalCall (simpProg P) (s - d) h vs' = tr at hfwd
                          cases hfwd with
                          | ok hvEq =>
                            subst hvEq
                            have hmono := evalCall_mono (P := simpProg P) h vs'
                            have hne1 : evalCall (simpProg P) (k0 + 1) h vs' ≠ .timeout := by
                              simp [evalCall, simpProg_fun?, hf, simpFun_eq, hlen, hcn]
                            have hne2 : evalCall (simpProg P) (s - d) h vs' ≠ .timeout := by rw [htc]; intro hc; cases hc
                            have htarget : evalCall (simpProg P) (k0 + 1) h vs' = .ok v := by
                              rw [hmono.eq_of_ne_timeout hne1 hne2, htc]
                            have hbdEq : eval (simpProg P) k0 (bindAll .leaf (fd.params.map (·.1)) vs') []
                                (simpCode P .leaf fd.body) = .ok v := by
                              simpa [evalCall, simpProg_fun?, hf, simpFun_eq, hlen] using htarget
                            rw [hbdEq] at hnt
                            exact eval_ne_timeout_mono P (ρ.insert x v) J₁ body hsBodyLe
                              (ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
                                (cenvOk_erase hcenv x v) hJ hbodyBm hJb hnt)
                          | resource f =>
                            exact absurd htc ((eval_and_call_ne_resource (simpProg P) f (s - d)).1 h vs')
                      · simp [evalCall, hf, hlen]
              | ctor ci cargs =>
                dsimp only at hspec; rw [hspec]
                by_cases hdrop : (isDroppableRhs (.ctor ci cargs) && !usesVar x (simpCode P (cenv.insert x ci) body)) = true
                · simp only [hdrop, ↓reduceIte] at hnt
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
                  exact hDropHelp (.ctor ci cargs) (cenv.insert x ci) hdrop.1 hdrop.2 (hCtorNext ci cargs) hnt
                · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_simpProg] at hnt
                  cases hpr : evalRhs P ρ (.ctor ci cargs) with
                  | ok v =>
                    rw [hpr] at hnt
                    exact eval_ne_timeout_mono P (ρ.insert x v) J₁ body hsBodyLe
                      (ih (cenv.insert x ci) body (ρ.insert x v) J₁ J₂ hbodySz
                        (hCtorNext ci cargs v hpr) hJ hbodyBm hJb hnt)
                  | stuck | trap | resource _ => intro hc; cases hc
                  | timeout => rw [hpr] at hnt; exact absurd rfl hnt
              | proj _ _ _ => exact False.elim hspec
      | ctor ci as =>
        simp only [simpCode] at hnt
        simp only [eval]
        by_cases hdrop : (isDroppableRhs (.ctor ci as) && !usesVar x (simpCode P (cenv.insert x ci) body)) = true
        · simp only [hdrop, ↓reduceIte] at hnt
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
          exact hDropHelp (.ctor ci as) (cenv.insert x ci) hdrop.1 hdrop.2 (hCtorNext ci as) hnt
        · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_simpProg] at hnt
          cases hr : evalRhs P ρ (.ctor ci as) with
          | ok v =>
            rw [hr] at hnt
            exact eval_ne_timeout_mono P (ρ.insert x v) J₁ body hsBodyLe
              (ih (cenv.insert x ci) body (ρ.insert x v) J₁ J₂ hbodySz
                (hCtorNext ci as v hr) hJ hbodyBm hJb hnt)
          | stuck | trap | resource _ => intro hc; cases hc
          | timeout => rw [hr] at hnt; exact absurd rfl hnt
      | arg a =>
        simp only [simpCode] at hnt
        simp only [eval]
        by_cases hdrop : (isDroppableRhs (.arg a) && !usesVar x (simpCode P (cenv.erase x) body)) = true
        · simp only [hdrop, ↓reduceIte] at hnt
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
          exact hDropHelp (.arg a) (cenv.erase x) hdrop.1 hdrop.2 (fun v _ => cenvOk_erase hcenv x v) hnt
        · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_simpProg] at hnt
          cases hr : evalRhs P ρ (.arg a) with
          | ok v =>
            rw [hr] at hnt
            exact eval_ne_timeout_mono P (ρ.insert x v) J₁ body hsBodyLe
              (ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
                (cenvOk_erase hcenv x v) hJ hbodyBm hJb hnt)
          | stuck | trap | resource _ => intro hc; cases hc
          | timeout => rw [hr] at hnt; exact absurd rfl hnt
      | prim op as =>
        simp only [simpCode] at hnt
        simp only [eval]
        by_cases hdrop : (isDroppableRhs (.prim op as) && !usesVar x (simpCode P (cenv.erase x) body)) = true
        · simp only [hdrop, ↓reduceIte] at hnt
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
          exact hDropHelp (.prim op as) (cenv.erase x) hdrop.1 hdrop.2 (fun v _ => cenvOk_erase hcenv x v) hnt
        · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_simpProg] at hnt
          cases hr : evalRhs P ρ (.prim op as) with
          | ok v =>
            rw [hr] at hnt
            exact eval_ne_timeout_mono P (ρ.insert x v) J₁ body hsBodyLe
              (ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
                (cenvOk_erase hcenv x v) hJ hbodyBm hJb hnt)
          | stuck | trap | resource _ => intro hc; cases hc
          | timeout => rw [hr] at hnt; exact absurd rfl hnt
      | proj y ck i =>
        simp only [simpCode, isDroppableRhs, Bool.false_and, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_simpProg] at hnt
        simp only [eval]
        cases hr : evalRhs P ρ (.proj y ck i) with
        | ok v =>
          rw [hr] at hnt
          exact eval_ne_timeout_mono P (ρ.insert x v) J₁ body hsBodyLe
            (ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
              (cenvOk_erase hcenv x v) hJ hbodyBm hJb hnt)
        | stuck | trap | resource _ => intro hc; cases hc
        | timeout => rw [hr] at hnt; exact absurd rfl hnt
    | jp j ps rec b body =>
      simp only [simpCode, eval] at hnt ⊢
      let e₁ : JEntry := { id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec }
      let e₂ : JEntry := { id := j, charged := false, env := ρ, params := ps, body := simpCode P (eraseAll cenv ps) b, isRec := rec }
      have hje : SimpJRel P e₁ e₂ := ⟨rfl, rfl, rfl, rfl, rfl, ⟨cenv, hcenv, rfl⟩⟩
      have hsz : body.size + jweight (e₁ :: J₁) ≤ m := by
        simp [Code.size, jweight, JEntry.weight, e₁] at hm ⊢; omega
      have hbm' : body.size + jweight (e₁ :: J₁) ≤ maxBodySz P := by
        simp [Code.size, jweight, JEntry.weight, e₁] at hbm ⊢; omega
      have hJb' : JBounded (maxBodySz P) (e₁ :: J₁) := by
        refine ⟨?_, hJb⟩
        have hwa : jweight (e₁.after J₁) = jweight J₁ := e₁.jweight_after J₁
        rw [hwa]; simp [Code.size, e₁] at hbm ⊢; omega
      exact eval_ne_timeout_mono P ρ (e₁ :: J₁) body
        (by
          have hmul := mul_steps_le (a := body.size + jweight (e₁ :: J₁))
            (b := (Code.jp j ps rec b body).size + jweight J₁)
            (by simp [Code.size, jweight, JEntry.weight, e₁]; omega)
          simp only [s]; omega)
        (ih cenv body ρ (e₁ :: J₁) (e₂ :: J₂) hsz hcenv (.cons hje hJ) hbm' hJb' hnt)
    | jmp j as =>
      simp only [simpCode, eval] at hnt ⊢
      have hlu := simpJRel_lookup j hJ
      have hjbl := jBounded_lookup j hJb
      cases hl1 : lookupJ j J₁ with
      | none => intro hc; cases hc
      | some p1 =>
        obtain ⟨e₁, r₁⟩ := p1; rw [hl1] at hlu hjbl
        cases hl2 : lookupJ j J₂ with
        | none => rw [hl2] at hlu; exact False.elim hlu
        | some p2 =>
          obtain ⟨e₂, r₂⟩ := p2; rw [hl2] at hlu
          obtain ⟨hje, hr⟩ := hlu
          rw [hl2] at hnt
          cases hev : evalArgs ρ as with
          | none => intro hc; cases hc
          | some vs =>
            rw [hev] at hnt
            obtain ⟨cenvJ, hcenvJ, hbodyJ⟩ := hje.body_eq
            dsimp only at hnt ⊢
            rw [← hje.params_eq, ← hje.charged_eq, ← hje.env_eq, hbodyJ] at hnt
            by_cases hlen : vs.length = e₁.params.length
            · simp only [hlen, ↓reduceIte] at hnt ⊢
              cases hch : e₁.charged with
              | true =>
                rw [hch] at hnt
                cases k with
                | zero => exact absurd rfl hnt
                | succ k0 =>
                  have hsub := hSmall k0 rfl (eraseAll cenvJ e₁.params) e₁.body
                    (bindAll e₁.env e₁.params vs) (e₁.after r₁) (e₂.after r₂)
                    (cenvOk_eraseAll_bindAll hcenvJ) (simpJRel_after hje hr) hjbl.1 hjbl.2 hnt
                  have hsPos : 1 ≤ s := by
                    have hmul := stepMul_mul_succ P k0
                    simp only [s]; omega
                  cases hs : s with
                  | zero => omega
                  | succ s0 =>
                    have hmulLe := mul_steps_le hjbl.1
                    have hmul := stepMul_mul_succ P k0
                    have hle : stepMul P * k0 + (maxSteps + 1) * (e₁.body.size + jweight (e₁.after r₁)) ≤ s0 := by
                      simp only [s] at hs; omega
                    exact eval_ne_timeout_mono P _ (e₁.after r₁) e₁.body hle hsub
              | false =>
                rw [hch] at hnt
                have hw := lookupJ_weight j hl1
                have hwa : jweight (e₁.after r₁) = jweight r₁ := e₁.jweight_after r₁
                exact eval_ne_timeout_mono P (bindAll e₁.env e₁.params vs) (e₁.after r₁) e₁.body
                  (by
                    have hmul := mul_steps_le (a := e₁.body.size + jweight (e₁.after r₁))
                      (b := (Code.jmp j as).size + jweight J₁)
                      (by simp [Code.size, JEntry.weight, hch] at hw ⊢; omega)
                    simp only [s]; omega)
                  (ih (eraseAll cenvJ e₁.params) e₁.body (bindAll e₁.env e₁.params vs)
                    (e₁.after r₁) (e₂.after r₂)
                    (by simp [Code.size, JEntry.weight, hch] at hm hw ⊢; omega)
                    (cenvOk_eraseAll_bindAll hcenvJ) (simpJRel_after hje hr) hjbl.1 hjbl.2 hnt)
            · simp only [hlen, ↓reduceIte]; intro hc; cases hc
    | case s' alts d =>
      simp only [simpCode, eval, simpProg_known] at hnt ⊢
      cases hs : ρ.get? s' with
      | none => intro hc; cases hc
      | some v =>
        rw [hs] at hnt; dsimp only at hnt ⊢
        cases hac : v.asCtor P.known with
        | none => intro hc; cases hc
        | some kv =>
          obtain ⟨key, _⟩ := kv; rw [hac] at hnt; dsimp only at hnt ⊢
          have hAlts : ∀ (as' : List Alt),
              Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              Code.altsSize as' + Code.optSize d + jweight J₁ ≤ maxBodySz P →
              Code.altsSize as' + Code.optSize d + jweight J₁ ≤ (Code.case s' alts d).size + jweight J₁ →
              evalAlts (simpProg P) k ρ J₂ key (simpAlts P cenv as') (simpOpt P cenv d) ≠ .timeout →
              evalAlts P s ρ J₁ key as' d ≠ .timeout := by
            intro as'; induction as' with
            | nil =>
              intro hsz hbm' hle hnt'
              cases d with
              | none => simp only [evalAlts]; intro hc; cases hc
              | some dc =>
                simp only [evalAlts, simpAlts, simpOpt] at hnt' ⊢
                exact eval_ne_timeout_mono P ρ J₁ dc
                  (by
                    have hmul := mul_steps_le (a := dc.size + jweight J₁)
                      (b := (Code.case s' alts (some dc)).size + jweight J₁)
                      (by simp [Code.optSize] at hle; omega)
                    simp only [s]; omega)
                  (ih cenv dc ρ J₁ J₂ (by simp [Code.optSize] at hsz; omega)
                    hcenv hJ (by simp [Code.optSize] at hbm'; omega) hJb hnt')
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro hsz hbm' hle hnt'
                simp only [simpAlts, evalAlts] at hnt' ⊢
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte] at hnt' ⊢
                  exact eval_ne_timeout_mono P ρ J₁ ab
                    (by
                      have hmul := mul_steps_le (a := ab.size + jweight J₁)
                        (b := (Code.case s' alts d).size + jweight J₁)
                        (by simp [Code.altsSize] at hle; omega)
                      simp only [s]; omega)
                    (ih cenv ab ρ J₁ J₂ (by simp [Code.altsSize] at hsz; omega)
                      hcenv hJ (by simp [Code.altsSize] at hbm'; omega) hJb hnt')
                · simp only [hkeq, ↓reduceIte] at hnt' ⊢
                  exact ihA (by simp [Code.altsSize] at hsz; omega)
                    (by simp [Code.altsSize] at hbm'; omega)
                    (by simp [Code.altsSize] at hle; omega) hnt'
          exact hAlts alts (by simp [Code.size] at hm; omega)
            (by simp [Code.size] at hbm; omega) (by simp [Code.size]) hnt
    | ret a =>
      simp only [eval]; cases Arg.eval ρ a <;> simp [Result.ofOption]
    | tcall g as =>
      simp only [simpCode] at hnt
      simp only [eval]
      cases hev : evalArgs ρ as with
      | none => intro hc; cases hc
      | some vs =>
        dsimp only
        cases hsimp : simplifyCall P cenv maxSteps g as with
        | none =>
          simp only [hsimp, eval, hev] at hnt
          cases k with
          | zero =>
            rcases evalCall_zero_timeout_or_stuck (simpProg P) g vs with hz | hz
            · exact absurd hz hnt
            · simp only [evalCall, simpProg_fun?] at hz
              cases hf : P.fun? g with
              | none => simp [evalCall, hf]
              | some fd =>
                rw [hf] at hz; simp only [Option.map_some, simpFun_eq] at hz
                by_cases hlen : vs.length = fd.params.length
                · simp [hlen] at hz
                · simp [evalCall, hf, hlen]
          | succ k0 =>
            simp only [evalCall, simpProg_fun?] at hnt
            cases hf : P.fun? g with
            | none => simp [evalCall, hf]
            | some fd =>
              rw [hf] at hnt
              simp only [Option.map_some, simpFun_eq] at hnt
              by_cases hlen : vs.length = fd.params.length
              · simp only [hlen, ↓reduceIte] at hnt
                have hfdSz : fd.body.size + jweight [] ≤ maxBodySz P := by
                  simpa [jweight] using fun_body_size_le P hf
                have hsrcBody := hSmall k0 rfl .leaf fd.body
                  (bindAll .leaf (fd.params.map (·.1)) vs) [] [] (cenvOk_leaf _) .nil hfdSz trivial hnt
                have hsPos : 1 ≤ s := by
                  have hmul := stepMul_mul_succ P k0
                  simp only [s]; omega
                cases hs : s with
                | zero => omega
                | succ s0 =>
                  simp only [evalCall, hf, hlen, ↓reduceIte]
                  have hmulLe := mul_steps_le hfdSz
                  have hmul := stepMul_mul_succ P k0
                  have hle : stepMul P * k0 + (maxSteps + 1) * (fd.body.size + jweight []) ≤ s0 := by
                    simp only [s] at hs; omega
                  exact eval_ne_timeout_mono P _ [] fd.body hle hsrcBody
              · simp [evalCall, hf, hlen]
        | some rhs' =>
          simp only [hsimp] at hnt
          obtain ⟨d, hdlo, hdhi, _, heq⟩ := simplifyCall_spec P hcenv maxSteps hev hsimp
          have hsd : d ≤ s := by
            have h1 := maxSteps_le_mul_pos (n := (Code.tcall g as).size + jweight J₁)
              (by simp [Code.size])
            simp only [s]; omega
          have hspec := heq (s - d)
          rw [Nat.sub_add_cancel hsd] at hspec
          rcases hspec with hst | hspec
          · rw [hst]; intro hc; cases hc
          · cases rhs' with
            | call h as' =>
              dsimp only at hspec
              simp only [eval] at hnt
              rw [hspec]
              cases hev' : evalArgs ρ as' with
              | none => intro hc; cases hc
              | some vs' =>
                rw [hev'] at hnt; dsimp only at hnt ⊢
                cases k with
                | zero =>
                  rcases evalCall_zero_timeout_or_stuck (simpProg P) h vs' with hz | hz
                  · exact absurd hz hnt
                  · simp only [evalCall, simpProg_fun?] at hz
                    cases hf : P.fun? h with
                    | none => simp [evalCall, hf]
                    | some fd =>
                      rw [hf] at hz; simp only [Option.map_some, simpFun_eq] at hz
                      by_cases hlen : vs'.length = fd.params.length
                      · simp [hlen] at hz
                      · simp [evalCall, hf, hlen]
                | succ k0 =>
                  simp only [evalCall, simpProg_fun?] at hnt
                  cases hf : P.fun? h with
                  | none => simp [evalCall, hf]
                  | some fd =>
                    rw [hf] at hnt
                    simp only [Option.map_some, simpFun_eq] at hnt
                    by_cases hlen : vs'.length = fd.params.length
                    · simp only [hlen, ↓reduceIte] at hnt
                      have hfdSz : fd.body.size + jweight [] ≤ maxBodySz P := by
                        simpa [jweight] using fun_body_size_le P hf
                      have hsrcBody := hSmall k0 rfl .leaf fd.body
                        (bindAll .leaf (fd.params.map (·.1)) vs') [] [] (cenvOk_leaf _) .nil hfdSz trivial hnt
                      have hsdPos : 1 ≤ s - d := by
                        have hmul := stepMul_mul_succ P k0
                        simp only [s]; omega
                      cases hsd' : s - d with
                      | zero => omega
                      | succ s0 =>
                        simp only [evalCall, hf, hlen, ↓reduceIte]
                        have hmulLe := mul_steps_le hfdSz
                        have hmul := stepMul_mul_succ P k0
                        have h1 := maxSteps_le_mul_pos (n := (Code.tcall g as).size + jweight J₁)
                          (by simp [Code.size])
                        have hle : stepMul P * k0 + (maxSteps + 1) * (fd.body.size + jweight []) ≤ s0 := by
                          simp only [s] at hsd'; omega
                        exact eval_ne_timeout_mono P _ [] fd.body hle hsrcBody
                    · simp [evalCall, hf, hlen]
            | arg a' =>
              dsimp only at hspec
              rw [hspec]; simp only [evalRhs, Result.ofOption]
              cases Arg.eval ρ a' <;> intro hc <;> cases hc
            | prim op pargs =>
              dsimp only at hspec
              simp only [eval, evalRhs_simpProg] at hnt
              rw [hspec]
              cases hpr : evalRhs P ρ (.prim op pargs) with
              | timeout => rw [hpr] at hnt; exact absurd rfl hnt
              | _ => intro hc; cases hc
            | ctor ci cargs =>
              dsimp only at hspec
              rw [hspec]
              simp only [evalRhs]
              cases evalArgs ρ cargs with
              | none => intro hc; cases hc
              | some cvs => by_cases hlen : cvs.length = ci.arity <;> simp [hlen]
            | proj _ _ _ => exact False.elim hspec
    | trap => simp only [eval]; intro hc; cases hc

private theorem eval_not_timeout (P : Program) :
    ∀ k cenv c ρ J₁ J₂,
      CEnvOk cenv ρ →
      Forall2 (SimpJRel P) J₁ J₂ →
      c.size + jweight J₁ ≤ maxBodySz P →
      JBounded (maxBodySz P) J₁ →
      eval (simpProg P) k ρ J₂ (simpCode P cenv c) ≠ .timeout →
      eval P (stepMul P * k + (maxSteps + 1) * (c.size + jweight J₁)) ρ J₁ c ≠ .timeout := by
  intro k; induction k with
  | zero =>
    intro cenv c ρ J₁ J₂ hcenv hJ hbm hJb hnt
    exact eval_not_timeout_step P 0 (fun _ h => by omega) (c.size + jweight J₁)
      cenv c ρ J₁ J₂ (Nat.le_refl _) hcenv hJ hbm hJb hnt
  | succ k ih =>
    intro cenv c ρ J₁ J₂ hcenv hJ hbm hJb hnt
    exact eval_not_timeout_step P (k + 1) (fun k0 hk => by cases hk; exact ih) (c.size + jweight J₁)
      cenv c ρ J₁ J₂ (Nat.le_refl _) hcenv hJ hbm hJb hnt

private theorem evalCall_not_timeout (P : Program) (k : Nat) (g : FunId) (vs : List Val)
    (hnt : evalCall (simpProg P) k g vs ≠ .timeout) :
    evalCall P (clockMap P k) g vs ≠ .timeout := by
  cases k with
  | zero =>
    rcases evalCall_zero_timeout_or_stuck (simpProg P) g vs with hz | hz
    · exact absurd hz hnt
    · simp only [evalCall, simpProg_fun?] at hz
      cases hf : P.fun? g with
      | none =>
        cases hc : clockMap P 0 with
        | zero => simp [evalCall, hf]
        | succ _ => simp [evalCall, hf]
      | some fd =>
        rw [hf] at hz; simp only [Option.map_some, simpFun_eq] at hz
        by_cases hlen : vs.length = fd.params.length
        · simp [hlen] at hz
        · simp [evalCall, hf, hlen]
  | succ k0 =>
    simp only [evalCall, simpProg_fun?] at hnt
    cases hf : P.fun? g with
    | none => simp [evalCall, hf]
    | some fd =>
      rw [hf] at hnt
      simp only [Option.map_some, simpFun_eq] at hnt
      have hpos : 1 ≤ clockMap P (k0 + 1) := by unfold clockMap; omega
      cases hc : clockMap P (k0 + 1) with
      | zero => omega
      | succ c0 =>
        simp only [evalCall, hf]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte] at hnt ⊢
          have hfdSz : fd.body.size + jweight [] ≤ maxBodySz P := by
            simpa [jweight] using fun_body_size_le P hf
          have hsub := eval_not_timeout P k0 .leaf fd.body
            (bindAll .leaf (fd.params.map (·.1)) vs) [] [] (cenvOk_leaf _) .nil hfdSz trivial hnt
          have hmulLe := mul_steps_le hfdSz
          have hmul := stepMul_mul_succ P k0
          have hle : stepMul P * k0 + (maxSteps + 1) * (fd.body.size + jweight []) ≤ c0 := by
            unfold clockMap at hc; omega
          exact eval_ne_timeout_mono P _ [] fd.body hle hsub
        · simp only [hlen, ↓reduceIte]; intro h; cases h

private theorem simpProg_call_sim (P : Program) (f : FunId) (args : List Val) :
    Sim Eq (clockMap P) (fun k => evalCall P k f args) (fun k => evalCall (simpProg P) k f args) where
  forward k hk := ⟨k, (eval_and_call_forward P k).1 f args hk⟩
  timeout k hto := by
    left
    by_cases hnt : evalCall (simpProg P) k f args = .timeout
    · exact hnt
    · exact absurd hto (evalCall_not_timeout P k f args hnt)

theorem simpProg_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq (clockMap P) (firRun P i) (firRun (simpProg P) i) := by
  obtain ⟨r, ns⟩ := i
  show Sim Eq (clockMap P) (firRun P (r, ns)) (firRun (simpProg P) (r, ns))
  unfold firRun
  rw [simpProg_exports]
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
      rw [simpProg_fun?, hfd, Option.map_some]
      simp only [simpFun_eq]
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]
        exact simpProg_call_sim P f (litArgs ns)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
          · simp only [hn, ↓reduceIte]
            exact Sim.laterConst rfl (fun k hk => by
              cases k with
              | zero => rfl
              | succ _ => simp only [clockMap, stepMul, maxSteps] at hk; omega)
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (simpProg_call_sim P f (litArgs (ns.take fd.params.length)))
            fun _ _ _ => rfl

/-! ## Soundness of exact-clock constructor reconstruction elision (`elideCtorProg`) -/

theorem elideCtorProg_size (P : Program) : (elideCtorProg P).size = P.size := by
  unfold elideCtorProg; split <;> rfl

theorem elideCtorProg_exports (P : Program) : (elideCtorProg P).exports = P.exports := by
  unfold elideCtorProg; split <;> rfl

theorem elideCtorProg_ctors (P : Program) : (elideCtorProg P).ctors = P.ctors := by
  unfold elideCtorProg; split <;> rfl

theorem elideCtorProg_known (P : Program) : (elideCtorProg P).known = P.known := by
  unfold elideCtorProg; split <;> rfl

private theorem elideCtorProg_fun? {P : Program} (hcan : allCtorsCanonical P = true) (f : FunId) :
    (elideCtorProg P).fun? f = (P.fun? f).map (elideCtorFun P) := by
  unfold elideCtorProg Program.fun?
  simp only [hcan, ↓reduceIte]
  exact nm_map_get? (elideCtorFun P) P.funs f

private theorem ctorInfo?_key {P : Program} {k : Key.CtorKey} {ci : CtorInfo}
    (h : P.ctorInfo? k = some ci) : ci.key = k := by
  unfold Program.ctorInfo? CtorInfo.ofKey at h
  cases hf : P.ctors.find? (·.key == k) with
  | none => simp [hf] at h
  | some r =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    rw [← h]

private inductive ValCanonical (P : Program) : Val → Prop
  | lit (l : Lam.Lit) : ValCanonical P (.lit l)
  | erased : ValCanonical P .erased
  | ctor {c : CtorInfo} {fs : List Val} :
      fs.length = c.arity →
      (c.key = .arr ∨ P.ctorInfo? c.key = some c) →
      (∀ f ∈ fs, ValCanonical P f) →
      ValCanonical P (.ctor c fs)

private def EnvCanonical (P : Program) (ρ : Env) : Prop :=
  ∀ x v, ρ.get? x = some v → ValCanonical P v

private def ArgsCanonical (P : Program) (vs : List Val) : Prop :=
  ∀ v ∈ vs, ValCanonical P v

private theorem envCanonical_leaf (P : Program) : EnvCanonical P .leaf := by
  intro x v h; simp [Src.NatMap.get?] at h

private theorem envCanonical_insert {P : Program} {ρ : Env} {x : Var} {v : Val}
    (hρ : EnvCanonical P ρ) (hv : ValCanonical P v) : EnvCanonical P (ρ.insert x v) := by
  intro z w h
  by_cases hzx : z = x
  · subst hzx; rw [nm_get?_insert_self] at h; cases h; exact hv
  · rw [nm_get?_insert_ne hzx] at h; exact hρ z w h

private theorem bindAll_canonical {P : Program} :
    ∀ {ps : List Var} {vs : List Val} {ρ : Env},
      EnvCanonical P ρ → ArgsCanonical P vs → EnvCanonical P (bindAll ρ ps vs)
  | [], _, _, hρ, _ => hρ
  | _ :: _, [], _, hρ, _ => hρ
  | p :: ps, v :: vs, ρ, hρ, hvs => by
    simp only [bindAll]
    exact bindAll_canonical
      (envCanonical_insert hρ (hvs v List.mem_cons_self))
      (fun w hw => hvs w (List.mem_cons_of_mem _ hw))

private theorem evalArg_canonical {P : Program} {ρ : Env} (hρ : EnvCanonical P ρ)
    {a : Arg} {v : Val} (h : a.eval ρ = some v) : ValCanonical P v := by
  cases a with
  | var x => exact hρ x v h
  | lit l => simp only [Arg.eval, Option.some.injEq] at h; subst h; exact .lit l
  | erased => simp only [Arg.eval, Option.some.injEq] at h; subst h; exact .erased

private theorem evalArgs_canonical {P : Program} {ρ : Env} (hρ : EnvCanonical P ρ) :
    ∀ {as : List Arg} {vs : List Val}, evalArgs ρ as = some vs → ArgsCanonical P vs
  | [], vs, h => by
    simp only [evalArgs, Option.some.injEq] at h; subst h; intro _ hm; cases hm
  | a :: rest, vs, h => by
    simp only [evalArgs] at h
    cases ha : a.eval ρ with
    | none => simp [ha] at h
    | some v0 =>
      cases hr : evalArgs ρ rest with
      | none => simp [ha, hr] at h
      | some vr =>
        simp only [ha, hr, Option.some.injEq] at h; subst h
        intro w hw
        rcases List.mem_cons.mp hw with rfl | htail
        · exact evalArg_canonical hρ ha
        · exact evalArgs_canonical hρ hr w htail

private theorem litArgs_canonical (P : Program) : ∀ ns : List Nat, ArgsCanonical P (litArgs ns)
  | [], _, hm => nomatch hm
  | _ :: ns, v, hm => by
    rcases List.mem_cons.mp hm with rfl | htail
    · exact .lit _
    · exact litArgs_canonical P ns v htail

private theorem mem_set_of {α : Type} :
    ∀ {xs : List α} {i : Nat} {v x : α}, x ∈ xs.set i v → x = v ∨ x ∈ xs
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, _, h => by
    simp only [List.set_cons_zero, List.mem_cons] at h
    rcases h with rfl | ht
    · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ ht)
  | a :: rest, i + 1, v, x, h => by
    simp only [List.set_cons_succ, List.mem_cons] at h
    rcases h with rfl | ht
    · exact Or.inr List.mem_cons_self
    · rcases mem_set_of ht with rfl | hr
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hr)

private theorem mem_dropLast_of {α : Type} :
    ∀ {xs : List α} {x : α}, x ∈ xs.dropLast → x ∈ xs
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: rest, x, h => by
    simp only [List.dropLast, List.mem_cons] at h
    rcases h with rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_dropLast_of ht)

private theorem mem_extractList_of {α : Type} {xs : List α} {s e : Nat} {x : α}
    (h : x ∈ Src.ArraySpec.extractList xs s e) : x ∈ xs :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

private theorem mem_copySliceList_of {α : Type} {src dest : List α} {so doff len : Nat} {x : α}
    (h : x ∈ Src.ArraySpec.copySliceList src so dest doff len) : x ∈ src ∨ x ∈ dest := by
  unfold Src.ArraySpec.copySliceList at h
  simp only [List.mem_append] at h
  rcases h with (h1 | h2) | h3
  · exact Or.inr (mem_extractList_of h1)
  · exact Or.inl (mem_extractList_of h2)
  · exact Or.inr (mem_extractList_of h3)

private theorem asList_canonical {P : Program} {nilC consC : CtorInfo} :
    ∀ {v : Val} {xs : List Val}, ValCanonical P v →
      Val.asList nilC consC v = some xs → ArgsCanonical P xs
  | .lit _, _, _, h => by simp [Val.asList] at h
  | .erased, _, _, h => by simp [Val.asList] at h
  | .ctor c [], xs, _, h => by
    simp only [Val.asList] at h
    split at h
    · cases h; intro _ hm; cases hm
    · cases h
  | .ctor c [hd, tl], xs, hv, h => by
    simp only [Val.asList] at h
    split at h
    · cases htl : Val.asList nilC consC tl with
      | none => simp [htl] at h
      | some rest =>
        simp only [htl, Option.map_some, Option.some.injEq] at h
        subst h
        cases hv with
        | ctor _ _ hfs =>
          have hhd : ValCanonical P hd := hfs hd (List.mem_cons_self)
          have htlc : ValCanonical P tl := hfs tl (List.mem_cons_of_mem _ List.mem_cons_self)
          have hrest := asList_canonical htlc htl
          intro w hw
          rcases List.mem_cons.mp hw with rfl | ht
          · exact hhd
          · exact hrest w ht
    · cases h
  | .ctor c [_], _, _, h => by simp [Val.asList] at h
  | .ctor c (_ :: _ :: _ :: _), _, _, h => by simp [Val.asList] at h

private theorem ofList_canonical {P : Program} {nilC consC : CtorInfo}
    (hspec : listCtors P.ctors P.known = some (nilC, consC)) :
    ∀ {xs : List Val}, ArgsCanonical P xs → ValCanonical P (Val.ofList nilC consC xs)
  | [], _ => by
    obtain ⟨hnAr, _, _, _, hnKey, _⟩ := listCtors_spec hspec
    exact .ctor (by simpa using hnAr.symm) (Or.inr hnKey) (fun _ hm => nomatch hm)
  | x :: rest, hxs => by
    obtain ⟨_, hcAr, _, _, _, hcKey⟩ := listCtors_spec hspec
    have hx : ValCanonical P x := hxs x List.mem_cons_self
    have hr := ofList_canonical hspec (fun w hw => hxs w (List.mem_cons_of_mem _ hw))
    refine .ctor (by simpa using hcAr.symm) (Or.inr hcKey) ?_
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf1
    · exact hx
    · rcases List.mem_cons.mp hf1 with rfl | hf2
      · exact hr
      · cases hf2

private theorem arrInfo_arity (n : Nat) : (arrInfo n).arity = n := by
  simp [arrInfo, CtorInfo.arity]

private theorem mkArr_canonical {P : Program} {xs : List Val} (hxs : ArgsCanonical P xs) :
    ValCanonical P (.ctor (arrInfo xs.length) xs) :=
  .ctor (arrInfo_arity xs.length).symm (Or.inl rfl) hxs

private theorem asArr_canonical {P : Program} {v : Val} {xs : List Val}
    (hv : ValCanonical P v) (h : Val.asArr v = some xs) : ArgsCanonical P xs := by
  cases v with
  | lit _ | erased => simp [Val.asArr] at h
  | ctor c fs =>
    simp only [Val.asArr] at h
    split at h
    · cases h
      cases hv with
      | ctor _ _ hfs => exact hfs
    · cases h

private theorem boolVal_canonical {P : Program} (hcan : allCtorsCanonical P = true) (b : Bool)
    {v : Val} (h : boolVal P b = some v) : ValCanonical P v := by
  simp only [allCtorsCanonical, Bool.and_eq_true] at hcan
  unfold boolVal at h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    cases hk : P.known.boolTrue with
    | none => simp [hk] at h
    | some k =>
      rw [hk] at h
      cases hc : P.ctorInfo? k with
      | none => simp [hc] at h
      | some ci =>
        simp only [hc, Option.map_some, Option.some.injEq] at h
        subst h
        have har : ci.arity = 0 := by
          have hb := hcan.1.1
          simp only [hk, Option.bind_some, hc, beq_iff_eq] at hb
          exact hb
        have hkey := ctorInfo?_key hc
        exact .ctor (by simpa using har.symm) (Or.inr (by rwa [hkey])) (fun _ hm => nomatch hm)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hk : P.known.boolFalse with
    | none => simp [hk] at h
    | some k =>
      rw [hk] at h
      cases hc : P.ctorInfo? k with
      | none => simp [hc] at h
      | some ci =>
        simp only [hc, Option.map_some, Option.some.injEq] at h
        subst h
        have har : ci.arity = 0 := by
          have hb := hcan.1.2
          simp only [hk, Option.bind_some, hc, beq_iff_eq] at hb
          exact hb
        have hkey := ctorInfo?_key hc
        exact .ctor (by simpa using har.symm) (Or.inr (by rwa [hkey])) (fun _ hm => nomatch hm)

private theorem arrResult_canonical {P : Program} {p : Lam.Prim} {vs : List Val} {v : Val}
    (hvs : ArgsCanonical P vs) (h : arrResult (listCtors P.ctors P.known) p vs = .ok v) :
    ValCanonical P v := by
  cases p with
  | arr op =>
    simp only [arrResult, Src.ArrOp.eval, modelOf] at h
    cases op with
    | empty =>
      cases vs with
      | cons c rest =>
        cases rest with
        | nil =>
          cases hc : Val.asNat c with
          | none => simp [hc] at h
          | some _ =>
            simp only [hc, Result.ok.injEq] at h; subst h
            exact mkArr_canonical (fun _ hm => nomatch hm)
        | cons _ _ => simp at h
      | nil => simp at h
    | replicate =>
      cases vs with
      | cons n rest =>
        cases rest with
        | cons val rest2 =>
          cases rest2 with
          | nil =>
            cases hn : Val.asNat n with
            | none => simp [hn] at h
            | some k =>
              simp only [hn, Result.ok.injEq] at h; subst h
              refine mkArr_canonical (fun w hw => ?_)
              have heq : w = val := (List.mem_replicate.mp hw).2
              rw [heq]
              exact hvs val (List.mem_cons_of_mem _ List.mem_cons_self)
          | cons _ _ => simp at h
        | nil => simp at h
      | nil => simp at h
    | size =>
      cases vs with
      | cons a rest =>
        cases rest with
        | nil =>
          cases ha : Val.asArr a with
          | none => simp [ha] at h
          | some xs => simp only [ha, Result.ok.injEq] at h; subst h; exact .lit _
        | cons _ _ => simp at h
      | nil => simp at h
    | get =>
      cases vs with
      | cons a rest =>
        cases rest with
        | cons idx rest2 =>
          cases rest2 with
          | nil =>
            cases ha : Val.asArr a with
            | none => simp [ha] at h
            | some xs =>
              cases hi : Val.asNat idx with
              | none => simp [ha, hi] at h
              | some i =>
                simp only [ha, hi] at h
                cases hxi : xs[i]? with
                | none => simp [hxi] at h
                | some x =>
                  simp only [hxi, Result.ok.injEq] at h; subst h
                  exact asArr_canonical (hvs a List.mem_cons_self) ha x (List.mem_of_getElem? hxi)
          | cons _ _ => simp at h
        | nil => simp at h
      | nil => simp at h
    | set =>
      cases vs with
      | cons a rest =>
        cases rest with
        | cons idx rest2 =>
          cases rest2 with
          | cons val rest3 =>
            cases rest3 with
            | nil =>
              cases ha : Val.asArr a with
              | none => simp [ha] at h
              | some xs =>
                cases hi : Val.asNat idx with
                | none => simp [ha, hi] at h
                | some i =>
                  simp only [ha, hi] at h
                  split at h
                  · simp only [Result.ok.injEq] at h; subst h
                    refine mkArr_canonical (fun w hw => ?_)
                    rcases mem_set_of hw with hEq | hmem
                    · rw [hEq]
                      exact hvs val (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                    · exact asArr_canonical (hvs a List.mem_cons_self) ha w hmem
                  · cases h
            | cons _ _ => simp at h
          | nil => simp at h
        | nil => simp at h
      | nil => simp at h
    | push =>
      cases vs with
      | cons a rest =>
        cases rest with
        | cons val rest2 =>
          cases rest2 with
          | nil =>
            cases ha : Val.asArr a with
            | none => simp [ha] at h
            | some xs =>
              simp only [ha, Result.ok.injEq] at h; subst h
              refine mkArr_canonical (fun w hw => ?_)
              simp only [List.mem_append, List.mem_singleton] at hw
              rcases hw with hxs | hEq
              · exact asArr_canonical (hvs a List.mem_cons_self) ha w hxs
              · rw [hEq]
                exact hvs val (List.mem_cons_of_mem _ List.mem_cons_self)
          | cons _ _ => simp at h
        | nil => simp at h
      | nil => simp at h
    | pop =>
      cases vs with
      | cons a rest =>
        cases rest with
        | nil =>
          cases ha : Val.asArr a with
          | none => simp [ha] at h
          | some xs =>
            simp only [ha, Result.ok.injEq] at h; subst h
            exact mkArr_canonical (fun w hw =>
              asArr_canonical (hvs a List.mem_cons_self) ha w (mem_dropLast_of hw))
        | cons _ _ => simp at h
      | nil => simp at h
    | append =>
      cases vs with
      | cons a rest =>
        cases rest with
        | cons b rest2 =>
          cases rest2 with
          | nil =>
            cases ha : Val.asArr a with
            | none => simp [ha] at h
            | some xs =>
              cases hb : Val.asArr b with
              | none => simp [ha, hb] at h
              | some ys =>
                simp only [ha, hb, Result.ok.injEq] at h; subst h
                refine mkArr_canonical (fun w hw => ?_)
                rcases List.mem_append.mp hw with h1 | h2
                · exact asArr_canonical (hvs a List.mem_cons_self) ha w h1
                · exact asArr_canonical (hvs b (List.mem_cons_of_mem _ List.mem_cons_self)) hb w h2
          | cons _ _ => simp at h
        | nil => simp at h
      | nil => simp at h
    | extract =>
      cases vs with
      | cons a rest =>
        cases rest with
        | cons st rest2 =>
          cases rest2 with
          | cons sp rest3 =>
            cases rest3 with
            | nil =>
              cases ha : Val.asArr a with
              | none => simp [ha] at h
              | some xs =>
                cases hst : Val.asNat st with
                | none => simp [ha, hst] at h
                | some s =>
                  cases hsp : Val.asNat sp with
                  | none => simp [ha, hst, hsp] at h
                  | some e =>
                    simp only [ha, hst, hsp, Result.ok.injEq] at h; subst h
                    exact mkArr_canonical (fun w hw =>
                      asArr_canonical (hvs a List.mem_cons_self) ha w (mem_extractList_of hw))
            | cons _ _ => simp at h
          | nil => simp at h
        | nil => simp at h
      | nil => simp at h
    | copySlice =>
      cases vs with
      | cons src rest =>
        cases rest with
        | cons so rest2 =>
          cases rest2 with
          | cons dst rest3 =>
            cases rest3 with
            | cons doff rest4 =>
              cases rest4 with
              | cons len rest5 =>
                cases rest5 with
                | nil =>
                  cases hs : Val.asArr src with
                  | none => simp [hs] at h
                  | some xs =>
                    cases hso : Val.asNat so with
                    | none => simp [hs, hso] at h
                    | some so' =>
                      cases hd : Val.asArr dst with
                      | none => simp [hs, hso, hd] at h
                      | some ys =>
                        cases hdo : Val.asNat doff with
                        | none => simp [hs, hso, hd, hdo] at h
                        | some do' =>
                          cases hl : Val.asNat len with
                          | none => simp [hs, hso, hd, hdo, hl] at h
                          | some l' =>
                            simp only [hs, hso, hd, hdo, hl, Result.ok.injEq] at h; subst h
                            refine mkArr_canonical (fun w hw => ?_)
                            rcases mem_copySliceList_of hw with h1 | h2
                            · exact asArr_canonical (hvs src List.mem_cons_self) hs w h1
                            · exact asArr_canonical (hvs dst (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hd w h2
                | cons _ _ => simp at h
              | nil => simp at h
            | nil => simp at h
          | nil => simp at h
        | nil => simp at h
      | nil => simp at h
    | ofList =>
      cases vs with
      | cons l rest =>
        cases rest with
        | nil =>
          cases hlc : listCtors P.ctors P.known with
          | none => simp [hlc] at h
          | some nc =>
            obtain ⟨nilC, consC⟩ := nc
            simp only [hlc] at h
            cases hal : Val.asList nilC consC l with
            | none => simp [hal] at h
            | some xs =>
              simp only [hal, Result.ok.injEq] at h; subst h
              exact mkArr_canonical (asList_canonical (hvs l List.mem_cons_self) hal)
        | cons _ _ => simp at h
      | nil => simp at h
    | toList =>
      cases vs with
      | cons a rest =>
        cases rest with
        | nil =>
          cases ha : Val.asArr a with
          | none => simp [ha] at h
          | some xs =>
            simp only [ha, Result.ok.injEq] at h; subst h
            cases hlc : listCtors P.ctors P.known with
            | none => exact .erased
            | some nc =>
              obtain ⟨nilC, consC⟩ := nc
              exact ofList_canonical hlc (asArr_canonical (hvs a List.mem_cons_self) ha)
        | cons _ _ => simp at h
      | nil => simp at h
    | toLimbs =>
      cases vs with
      | cons n rest =>
        cases rest with
        | nil =>
          cases hn : Val.asNat n with
          | none => simp [hn] at h
          | some k =>
            simp only [hn, Result.ok.injEq] at h; subst h
            refine mkArr_canonical (fun w hw => ?_)
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw
            exact .lit _
        | cons _ _ => simp at h
      | nil => simp at h
    | ofLimbs =>
      cases vs with
      | cons a rest =>
        cases rest with
        | nil =>
          cases ha : Val.asArr a with
          | none => simp [ha] at h
          | some xs =>
            simp only [ha] at h
            cases hlv : Src.ArrOp.limbVals Val.asNat xs with
            | none => simp [hlv] at h
            | some ls => simp only [hlv, Result.ok.injEq] at h; subst h; exact .lit _
        | cons _ _ => simp at h
      | nil => simp at h
  | _ => simp [arrResult] at h

private theorem primResult_canonical {P : Program} (hcan : allCtorsCanonical P = true)
    {op : Lam.Prim} {vs : List Val} {v : Val}
    (hvs : ArgsCanonical P vs) (h : primResult P op vs = .ok v) : ValCanonical P v := by
  unfold primResult at h
  cases hna : natArgs vs with
  | none => simp only [hna] at h; exact arrResult_canonical hvs h
  | some ns =>
    simp only [hna] at h
    cases hsem : op.sem ns with
    | none => simp only [hsem] at h; exact arrResult_canonical hvs h
    | some sv =>
      simp only [hsem] at h
      cases sv with
      | nat n => simp only [Result.ok.injEq] at h; subst h; exact .lit _
      | bool b =>
        simp only [Result.ofOption] at h
        cases hbv : boolVal P b with
        | none => simp [hbv] at h
        | some bv =>
          simp only [hbv, Result.ok.injEq] at h; subst h
          exact boolVal_canonical hcan b hbv

private theorem evalRhs_canonical {P : Program} (hcan : allCtorsCanonical P = true)
    {ρ : Env} (hρ : EnvCanonical P ρ) {r : Rhs}
    (hrc : ∀ c as, r = .ctor c as → ctorCanonical P c = true)
    {v : Val} (hev : evalRhs P ρ r = .ok v) : ValCanonical P v := by
  cases r with
  | arg a =>
    simp only [evalRhs, Result.ofOption] at hev
    cases ha : a.eval ρ with
    | none => simp [ha] at hev
    | some w => simp only [ha, Result.ok.injEq] at hev; subst hev; exact evalArg_canonical hρ ha
  | ctor c as =>
    simp only [evalRhs] at hev
    cases has : evalArgs ρ as with
    | none => simp [has] at hev
    | some vs =>
      simp only [has] at hev
      split at hev
      · next hlen =>
        simp only [Result.ok.injEq] at hev; subst hev
        have hcc := hrc c as rfl
        simp only [ctorCanonical, Bool.or_eq_true, beq_iff_eq] at hcc
        exact .ctor hlen hcc (evalArgs_canonical hρ has)
      · cases hev
  | proj y ck idx =>
    simp only [evalRhs] at hev
    cases hy : ρ.get? y with
    | none => simp [hy] at hev
    | some vy =>
      simp only [hy] at hev
      cases vy with
      | lit l =>
        cases l with
        | str _ => simp [Val.asCtor] at hev
        | nat n =>
          cases n with
          | zero =>
            simp only [Val.asCtor] at hev
            cases hnz : P.known.natZero with
            | none => simp [hnz] at hev
            | some zk =>
              simp only [hnz, Option.map_some] at hev
              split at hev <;> simp [Result.ofOption] at hev
          | succ n' =>
            simp only [Val.asCtor] at hev
            cases hns : P.known.natSucc with
            | none => simp [hns] at hev
            | some sk =>
              simp only [hns, Option.map_some] at hev
              split at hev
              · cases idx with
                | zero => simp only [List.getElem?_cons_zero, Result.ofOption, Result.ok.injEq] at hev; subst hev; exact .lit _
                | succ _ => simp [Result.ofOption] at hev
              · cases hev
      | erased => simp [Val.asCtor] at hev
      | ctor cy fs =>
        simp only [Val.asCtor] at hev
        split at hev
        · simp only [Result.ofOption] at hev
          cases hf : fs[idx]? with
          | none => simp [hf] at hev
          | some w =>
            simp only [hf, Result.ok.injEq] at hev; subst hev
            have hvc := hρ y (.ctor cy fs) hy
            cases hvc with
            | ctor _ _ hfs => exact hfs w (List.mem_of_getElem? hf)
        · cases hev
  | prim op as =>
    simp only [evalRhs] at hev
    cases has : evalArgs ρ as with
    | none => simp [has] at hev
    | some vs =>
      simp only [has] at hev
      exact primResult_canonical hcan (evalArgs_canonical hρ has) hev
  | call _ _ => simp [evalRhs] at hev

private theorem funsCtorsCanonical_get? {P : Program} :
    ∀ {m : Src.NatMap Fun} {f : FunId} {fd : Fun},
      funsCtorsCanonical P m = true → m.get? f = some fd → codeCtorsCanonical P fd.body = true
  | .leaf, _, _, _, h => by simp [Src.NatMap.get?] at h
  | .node v z o, f, fd, hcan, hget => by
    simp only [funsCtorsCanonical, Bool.and_eq_true] at hcan
    simp only [Src.NatMap.get?] at hget
    split at hget
    · rw [hget] at hcan; exact hcan.1.1
    · split at hget
      · exact funsCtorsCanonical_get? hcan.1.2 hget
      · exact funsCtorsCanonical_get? hcan.2 hget

private def PEnvOk (P : Program) (penv : ProjEnv) (ρ₂ : Env) : Prop :=
  ∀ z y ck j, (z, y, ck, j) ∈ penv →
    ∃ cy fs v,
      ρ₂.get? y = some (.ctor cy fs) ∧
      cy.key = ck ∧
      fs.length = cy.arity ∧
      P.ctorInfo? ck = some cy ∧
      ck ≠ .arr ∧
      isNonNatCtor P.known cy = true ∧
      fs[j]? = some v ∧
      ρ₂.get? z = some v

private theorem lookupProj_mem {z y : Var} {ck : Key.CtorKey} {j : Nat} {penv : ProjEnv}
    (h : lookupProj z penv = some (y, ck, j)) : (z, y, ck, j) ∈ penv := by
  induction penv with
  | nil => simp [lookupProj] at h
  | cons e rest ih =>
    obtain ⟨w, y0, ck0, j0⟩ := e
    simp only [lookupProj] at h
    by_cases hwz : w = z
    · subst hwz; simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact List.mem_cons_self
    · have hbf : (w == z) = false := beq_false_of_ne hwz
      rw [hbf] at h; exact List.mem_cons_of_mem _ (ih h)

private theorem penvOk_kill {P : Program} {penv : ProjEnv} {ρ₂ : Env}
    (h : PEnvOk P penv ρ₂) (x : Var) (v : Val) :
    PEnvOk P (penvKill penv x) (ρ₂.insert x v) := by
  intro z y ck j hm
  simp only [penvKill, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hm
  obtain ⟨hmem, hzx, hyx⟩ := hm
  obtain ⟨cy, fs, w, hρy, hkey, hlen, hci, hneArr, hnn, hfj, hρz⟩ := h z y ck j hmem
  exact ⟨cy, fs, w, by rwa [nm_get?_insert_ne hyx], hkey, hlen, hci, hneArr, hnn, hfj,
    by rwa [nm_get?_insert_ne hzx]⟩

private theorem penvOk_killAll_bindAll {P : Program} {penv : ProjEnv} :
    ∀ {ps : List Var} {vs : List Val} {ρ₂ : Env},
      PEnvOk P penv ρ₂ → PEnvOk P (penvKillAll penv ps) (bindAll ρ₂ ps vs)
  | [], _, _, h => fun z y ck j hm => by
    simp only [penvKillAll, List.mem_filter] at hm
    cases ‹List Val› <;> exact h z y ck j hm.1
  | _ :: _, [], _, h => fun z y ck j hm => by
    simp only [penvKillAll, List.mem_filter] at hm
    exact h z y ck j hm.1
  | p :: ps, v :: vs, ρ₂, h => by
    intro z y ck j hm
    simp only [penvKillAll, List.mem_filter, List.contains_cons, Bool.and_eq_true,
      Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hm
    obtain ⟨hmem, ⟨hzp, hzp'⟩, ⟨hyp, hyp'⟩⟩ := hm
    have h1 : PEnvOk P (penvKill penv p) (ρ₂.insert p v) := penvOk_kill h p v
    have h2 := penvOk_killAll_bindAll (ps := ps) (vs := vs) h1
    simp only [bindAll]
    exact h2 z y ck j (by
      simp only [penvKillAll, penvKill, List.mem_filter, Bool.and_eq_true, bne_iff_ne,
        Bool.not_eq_true']
      exact ⟨⟨hmem, hzp, hyp⟩, hzp', hyp'⟩)

private def AlOk (al : Src.NatMap Var) (ρ₁ ρ₂ : Env) : Prop :=
  ∀ x, ρ₁.get? x = ρ₂.get? (al.getD x x)

private def AlTargetsFresh (al : Src.NatMap Var) (c : Code) : Prop :=
  ∀ w t, al.get? w = some t → varNotBound t c = true

private theorem alOk_arg {al : Src.NatMap Var} {ρ₁ ρ₂ : Env} (h : AlOk al ρ₁ ρ₂) (a : Arg) :
    (substVarArg al a).eval ρ₂ = a.eval ρ₁ := by
  cases a with
  | var x => exact (h x).symm
  | lit _ | erased => rfl

private theorem alOk_args {al : Src.NatMap Var} {ρ₁ ρ₂ : Env} (h : AlOk al ρ₁ ρ₂) :
    ∀ as : List Arg, evalArgs ρ₂ (substVarArgs al as) = evalArgs ρ₁ as
  | [] => rfl
  | a :: rest => by simp only [substVarArgs, evalArgs, alOk_arg h a, alOk_args h rest]

private theorem alOk_rhs {P : Program} {al : Src.NatMap Var} {ρ₁ ρ₂ : Env}
    (h : AlOk al ρ₁ ρ₂) (r : Rhs) :
    evalRhs (elideCtorProg P) ρ₂ (substVarRhs al r) = evalRhs P ρ₁ r := by
  cases r with
  | arg a => simp only [substVarRhs, evalRhs, alOk_arg h a]
  | ctor c as => simp only [substVarRhs, evalRhs, alOk_args h as]
  | proj y ck i => simp only [substVarRhs, evalRhs, elideCtorProg_known, h y]
  | prim op as =>
    simp only [substVarRhs, evalRhs, alOk_args h as, primResult, boolVal,
      elideCtorProg_ctors, elideCtorProg_known, Program.ctorInfo?]
  | call _ _ => rfl

private theorem alOk_bind_same {al : Src.NatMap Var} {ρ₁ ρ₂ : Env} {x : Var} {r : Rhs} {k : Code}
    (hal : AlOk al ρ₁ ρ₂) (hfr : AlTargetsFresh al (.bind x r k)) (v : Val) :
    AlOk (al.erase x) (ρ₁.insert x v) (ρ₂.insert x v) := by
  intro z
  by_cases hzx : z = x
  · subst hzx
    have hgd : (al.erase z).getD z z = z := by simp [Src.NatMap.getD, nm_get?_erase_self]
    rw [hgd, nm_get?_insert_self, nm_get?_insert_self]
  · have hgd : (al.erase x).getD z z = al.getD z z := by
      simp [Src.NatMap.getD, nm_get?_erase_ne hzx]
    rw [hgd, nm_get?_insert_ne hzx]
    have hne : al.getD z z ≠ x := by
      unfold Src.NatMap.getD
      cases hget : al.get? z with
      | none => exact hzx
      | some t =>
        have hnb := hfr z t hget
        simp only [varNotBound, Bool.and_eq_true, bne_iff_ne] at hnb
        exact Ne.symm hnb.1
    rw [nm_get?_insert_ne hne]
    exact hal z

private theorem eraseAllVar_get?_mem :
    ∀ {ps : List Var} {al : Src.NatMap Var} {z : Var},
      z ∈ ps → (eraseAllVar al ps).get? z = none
  | [], _, _, h => nomatch h
  | p :: ps, al, z, h => by
    simp only [eraseAllVar]
    rcases List.mem_cons.mp h with rfl | ht
    · by_cases hm : z ∈ ps
      · exact eraseAllVar_get?_mem hm
      · have hnot : ∀ {qs : List Var} {m : Src.NatMap Var}, z ∉ qs → (eraseAllVar m qs).get? z = m.get? z := by
          intro qs; induction qs with
          | nil => intro _ _; rfl
          | cons q qr ih =>
            intro m hnq
            have hzq : z ≠ q := fun h => hnq (h ▸ List.mem_cons_self)
            rw [eraseAllVar, ih (fun h => hnq (List.mem_cons_of_mem _ h)), nm_get?_erase_ne hzq]
        rw [hnot hm, nm_get?_erase_self]
    · exact eraseAllVar_get?_mem ht

private theorem eraseAllVar_get?_not_mem :
    ∀ {ps : List Var} {al : Src.NatMap Var} {z : Var},
      z ∉ ps → (eraseAllVar al ps).get? z = al.get? z
  | [], _, _, _ => rfl
  | p :: ps, al, z, h => by
    have hzp : z ≠ p := fun heq => h (heq ▸ List.mem_cons_self)
    have hnot : z ∉ ps := fun hm => h (List.mem_cons_of_mem _ hm)
    rw [eraseAllVar, eraseAllVar_get?_not_mem hnot, nm_get?_erase_ne hzp]

private theorem bindAll_get?_mem_eq :
    ∀ {ps : List Var} {vs : List Val} {ρ₁ ρ₂ : Env} {z : Var},
      vs.length = ps.length → z ∈ ps →
      (bindAll ρ₁ ps vs).get? z = (bindAll ρ₂ ps vs).get? z
  | [], _, _, _, _, _, h => nomatch h
  | _ :: _, [], _, _, _, hlen, _ => by simp at hlen
  | p :: ps, v :: vs, ρ₁, ρ₂, z, hlen, h => by
    by_cases hm : z ∈ ps
    · rw [bindAll, bindAll]
      exact bindAll_get?_mem_eq (by simp at hlen; omega) hm
    · have hzp : z = p := by
        rcases List.mem_cons.mp h with rfl | ht
        · rfl
        · exact absurd ht hm
      subst hzp
      rw [bindAll, bindAll, bindAll_get?_of_not_mem hm, bindAll_get?_of_not_mem hm,
        nm_get?_insert_self, nm_get?_insert_self]

private theorem alOk_jp_body {al : Src.NatMap Var} {ρ₁ ρ₂ : Env} {j : JoinId} {ps : List Var}
    {rec : Bool} {b k : Code} {vs : List Val}
    (hal : AlOk al ρ₁ ρ₂) (hfr : AlTargetsFresh al (.jp j ps rec b k))
    (hlen : vs.length = ps.length) :
    AlOk (eraseAllVar al ps) (bindAll ρ₁ ps vs) (bindAll ρ₂ ps vs) := by
  intro z
  by_cases hm : z ∈ ps
  · have hgd : (eraseAllVar al ps).getD z z = z := by
      simp [Src.NatMap.getD, eraseAllVar_get?_mem hm]
    rw [hgd]
    exact bindAll_get?_mem_eq hlen hm
  · have hgd : (eraseAllVar al ps).getD z z = al.getD z z := by
      simp [Src.NatMap.getD, eraseAllVar_get?_not_mem hm]
    rw [hgd, bindAll_get?_of_not_mem hm]
    have htnot : al.getD z z ∉ ps := by
      unfold Src.NatMap.getD
      cases hget : al.get? z with
      | none => exact hm
      | some t =>
        have hnb := hfr z t hget
        simp only [varNotBound, Bool.and_eq_true, Bool.not_eq_true'] at hnb
        exact not_mem_of_contains_false hnb.1.1
    rw [bindAll_get?_of_not_mem htnot]
    exact hal z

private theorem matchReconstructArgs_spec {P : Program} {penv : ProjEnv} {ρ₂ : Env}
    (hpenv : PEnvOk P penv ρ₂) {y : Var} {ci : CtorInfo} {fs : List Val}
    (hρy : ρ₂.get? y = some (.ctor ci fs)) :
    ∀ (idx : Nat) (as : List Arg),
      matchReconstructArgs penv y ci.key idx as = true →
      idx + as.length = fs.length →
      evalArgs ρ₂ as = some (fs.drop idx)
  | idx, [], _, hlen => by
    have hge : fs.length ≤ idx := by simp at hlen; omega
    rw [List.drop_of_length_le hge]; rfl
  | idx, a :: rest, hm, hlen => by
    cases a with
    | lit _ | erased => simp [matchReconstructArgs] at hm
    | var z =>
      simp only [matchReconstructArgs] at hm
      cases hlu : lookupProj z penv with
      | none => simp [hlu] at hm
      | some t =>
        obtain ⟨y', ck', j'⟩ := t
        rw [hlu] at hm
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        obtain ⟨⟨⟨hyEq, hckEq⟩, hjEq⟩, hrest⟩ := hm
        rw [hyEq, hckEq, hjEq] at hlu
        obtain ⟨cy, fs', v, hρy', _, _, _, _, _, hfj, hρz⟩ :=
          hpenv z y ci.key idx (lookupProj_mem hlu)
        rw [hρy] at hρy'
        simp only [Option.some.injEq, Val.ctor.injEq] at hρy'
        obtain ⟨_, rfl⟩ := hρy'
        have hih := matchReconstructArgs_spec hpenv hρy (idx + 1) rest hrest
          (by simp at hlen; omega)
        have hlt : idx < fs.length := by simp at hlen; omega
        have hvEq : fs[idx]'hlt = v := by
          rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hfj; exact hfj
        have hdrop : fs.drop idx = v :: fs.drop (idx + 1) := by
          rw [← hvEq]; exact List.drop_eq_getElem_cons hlt
        simp only [evalArgs, Arg.eval, hρz, hih, hdrop]

private theorem matchReconstruct_spec {P : Program} {penv : ProjEnv} {ρ₂ : Env}
    (hpenv : PEnvOk P penv ρ₂) {ci : CtorInfo} {as : List Arg} {y : Var}
    (hm : matchReconstruct P penv ci as = some y) :
    ∃ fs, ρ₂.get? y = some (.ctor ci fs) ∧ fs.length = ci.arity ∧ evalArgs ρ₂ as = some fs := by
  unfold matchReconstruct at hm
  split at hm
  · next hcond =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hcond
    obtain ⟨⟨⟨⟨har, hasLen⟩, _⟩, _⟩, hciTable⟩ := hcond
    cases as with
    | nil => cases hm
    | cons a0 rest =>
      cases a0 with
      | lit _ | erased => cases hm
      | var z0 =>
        dsimp only at hm
        cases hlu : lookupProj z0 penv with
        | none => simp [hlu] at hm
        | some t =>
          obtain ⟨y0, ck0, j0⟩ := t
          simp only [hlu] at hm
          cases j0 with
          | succ _ => cases hm
          | zero =>
            simp only at hm
            split at hm
            · next hok =>
              simp only [Option.some.injEq] at hm
              simp only [Bool.and_eq_true, beq_iff_eq] at hok
              obtain ⟨hck, hrest⟩ := hok
              rw [hm, hck] at hlu
              obtain ⟨cy, fs, v0, hρy, hcyKey, hfsLen, hcyTable, _, _, hf0, hρz0⟩ :=
                hpenv z0 y ci.key 0 (lookupProj_mem hlu)
              rw [hciTable] at hcyTable
              simp only [Option.some.injEq] at hcyTable
              subst hcyTable
              have hrestEv := matchReconstructArgs_spec hpenv hρy 1 rest (hm ▸ hrest)
                (by simp at hasLen; omega)
              have hpos : 0 < fs.length := by omega
              have hv0Eq : fs[0]'hpos = v0 := by
                rw [List.getElem?_eq_getElem hpos, Option.some.injEq] at hf0; exact hf0
              have hfsEq : v0 :: fs.drop 1 = fs := by
                rw [← hv0Eq]; exact (List.drop_eq_getElem_cons hpos).symm
              refine ⟨fs, hρy, hfsLen, ?_⟩
              simp only [evalArgs, Arg.eval, hρz0, hrestEv, hfsEq]
            · cases hm
  · cases hm

private structure ElideJRel (P : Program) (e₁ e₂ : JEntry) : Prop where
  id_eq : e₁.id = e₂.id
  charged_eq : e₁.charged = e₂.charged
  params_eq : e₁.params = e₂.params
  isRec_eq : e₁.isRec = e₂.isRec
  env_can : EnvCanonical P e₁.env
  body_can : codeCtorsCanonical P e₁.body = true
  body_rel : ∃ blocked penv al,
    PEnvOk P penv e₂.env ∧
    AlOk al e₁.env e₂.env ∧
    AlTargetsFresh al (.jp e₁.id e₁.params e₁.isRec e₁.body .trap) ∧
    elideCtorCode P (eraseAllSet blocked e₁.params) (penvKillAll penv e₁.params) (eraseAllVar al e₁.params) e₁.body = e₂.body

private theorem elideJRel_lookup {P : Program} (jid : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 (ElideJRel P) J₁ J₂ →
      match lookupJ jid J₁, lookupJ jid J₂ with
      | none, none => True
      | some (e₁, r₁), some (e₂, r₂) => ElideJRel P e₁ e₂ ∧ Forall2 (ElideJRel P) r₁ r₂
      | _, _ => False
  | [], [], .nil => trivial
  | e₁ :: r₁, e₂ :: r₂, .cons he hr => by
    simp only [lookupJ, he.id_eq]
    by_cases h : e₂.id = jid
    · simp only [h, ↓reduceIte]; exact ⟨he, hr⟩
    · simp only [h, ↓reduceIte]; exact elideJRel_lookup jid hr

private theorem elideJRel_after {P : Program} {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : ElideJRel P e₁ e₂) (hr : Forall2 (ElideJRel P) r₁ r₂) :
    Forall2 (ElideJRel P) (e₁.after r₁) (e₂.after r₂) := by
  unfold JEntry.after
  rw [he.isRec_eq]
  cases e₂.isRec with
  | true => exact .cons ⟨he.id_eq, rfl, he.params_eq, rfl, he.env_can, he.body_can, he.body_rel⟩ hr
  | false => exact hr

private theorem alTargetsFresh_bind_tail {al : Src.NatMap Var} {x : Var} {r : Rhs} {k : Code}
    (h : AlTargetsFresh al (.bind x r k)) : AlTargetsFresh (al.erase x) k := by
  intro w t hget
  by_cases hwx : w = x
  · subst hwx; rw [nm_get?_erase_self] at hget; cases hget
  · rw [nm_get?_erase_ne hwx] at hget
    have hnb := h w t hget
    simp only [varNotBound, Bool.and_eq_true] at hnb
    exact hnb.2

private theorem alTargetsFresh_insert {al : Src.NatMap Var} {x y : Var} {r : Rhs} {k : Code}
    (h : AlTargetsFresh al (.bind x r k)) (hnbY : varNotBound y k = true) :
    AlTargetsFresh (al.insert x y) k := by
  intro w t hget
  by_cases hwx : w = x
  · subst hwx; rw [nm_get?_insert_self] at hget; cases hget; exact hnbY
  · rw [nm_get?_insert_ne hwx] at hget
    have hnb := h w t hget
    simp only [varNotBound, Bool.and_eq_true] at hnb
    exact hnb.2

private theorem alTargetsFresh_jp_body {al : Src.NatMap Var} {j : JoinId} {ps : List Var}
    {rec : Bool} {b k : Code} (h : AlTargetsFresh al (.jp j ps rec b k)) :
    AlTargetsFresh (eraseAllVar al ps) b := by
  intro w t hget
  by_cases hm : w ∈ ps
  · rw [eraseAllVar_get?_mem hm] at hget; cases hget
  · rw [eraseAllVar_get?_not_mem hm] at hget
    have hnb := h w t hget
    simp only [varNotBound, Bool.and_eq_true] at hnb
    exact hnb.1.2

private theorem alTargetsFresh_jp_cont {al : Src.NatMap Var} {j : JoinId} {ps : List Var}
    {rec : Bool} {b k : Code} (h : AlTargetsFresh al (.jp j ps rec b k)) :
    AlTargetsFresh al k := by
  intro w t hget
  have hnb := h w t hget
  simp only [varNotBound, Bool.and_eq_true] at hnb
  exact hnb.2

private theorem penvOk_kill_same {P : Program} {penv : ProjEnv} {ρ : Env}
    (h : PEnvOk P penv ρ) (x : Var) : PEnvOk P (penvKill penv x) ρ :=
  fun z w ck j hm => h z w ck j (List.mem_filter.mp hm).1

private theorem eval_elideCtor_step (P : Program) (hcan : allCtorsCanonical P = true) (k : Nat)
    (hCall : ∀ g vs, ArgsCanonical P vs →
      Result.Refines Eq (evalCall P k g vs) (evalCall (elideCtorProg P) k g vs) ∧
      (∀ v, evalCall P k g vs = .ok v → ValCanonical P v))
    (hSmall : ∀ k', k' + 1 = k → ∀ blocked penv al ρ₁ ρ₂ J₁ J₂ code,
      EnvCanonical P ρ₁ → codeCtorsCanonical P code = true →
      PEnvOk P penv ρ₂ → AlOk al ρ₁ ρ₂ → AlTargetsFresh al code →
      Forall2 (ElideJRel P) J₁ J₂ →
      Result.Refines Eq (eval P k' ρ₁ J₁ code)
        (eval (elideCtorProg P) k' ρ₂ J₂ (elideCtorCode P blocked penv al code)) ∧
      (∀ v, eval P k' ρ₁ J₁ code = .ok v → ValCanonical P v)) :
    ∀ m (code : Code) blocked penv al ρ₁ ρ₂ J₁ J₂,
      code.size + jweight J₁ ≤ m →
      EnvCanonical P ρ₁ → codeCtorsCanonical P code = true →
      PEnvOk P penv ρ₂ → AlOk al ρ₁ ρ₂ → AlTargetsFresh al code →
      Forall2 (ElideJRel P) J₁ J₂ →
      Result.Refines Eq (eval P k ρ₁ J₁ code)
        (eval (elideCtorProg P) k ρ₂ J₂ (elideCtorCode P blocked penv al code)) ∧
      (∀ v, eval P k ρ₁ J₁ code = .ok v → ValCanonical P v) := by
  let R := elideCtorProg P
  intro m; induction m with
  | zero => intro code _ _ _ _ _ _ _ hm; have := code.size_pos; omega
  | succ m ih =>
    intro code blocked penv al ρ₁ ρ₂ J₁ J₂ hm hρcan hccan hpenv hal hfr hJ
    cases code with
    | bind x r rest =>
      cases r with
      | call g as =>
        simp only [codeCtorsCanonical] at hccan
        simp only [elideCtorCode, substVarRhs, eval, alOk_args hal as]
        cases has : evalArgs ρ₁ as with
        | none => exact ⟨.stuck, fun _ h => nomatch h⟩
        | some vs =>
          dsimp only
          have ⟨hCref, hCcan⟩ := hCall g vs (evalArgs_canonical hρcan has)
          generalize hsrc : evalCall P k g vs = r1 at hCref ⊢
          generalize htgt : evalCall R k g vs = r2 at hCref ⊢
          cases hCref with
          | ok hEq =>
            subst hEq
            dsimp only
            exact ih rest (blocked.erase x) (penvKill penv x) (al.erase x) (ρ₁.insert x _) (ρ₂.insert x _) J₁ J₂
              (by simp [Code.size] at hm; omega)
              (envCanonical_insert hρcan (hCcan _ hsrc)) hccan
              (penvOk_kill hpenv x _) (alOk_bind_same hal hfr _) (alTargetsFresh_bind_tail hfr) hJ
          | timeout => exact ⟨.timeout, fun _ h => by cases h⟩
          | resource e =>
            refine ⟨.resource e, fun w hw => ?_⟩
            cases r1 with
            | ok v => exact (ih rest (blocked.erase x) (penvKill penv x) (al.erase x) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
                (by simp [Code.size] at hm; omega)
                (envCanonical_insert hρcan (hCcan v hsrc)) hccan
                (penvOk_kill hpenv x v) (alOk_bind_same hal hfr v) (alTargetsFresh_bind_tail hfr) hJ).2 w hw
            | timeout | resource _ | trap | stuck => cases hw
          | trap => exact ⟨.trap, fun _ h => by cases h⟩
          | stuck => exact ⟨.stuck, fun _ h => by cases h⟩
      | ctor ci as =>
        simp only [codeCtorsCanonical, Bool.and_eq_true] at hccan
        obtain ⟨hcc, hckRest⟩ := hccan
        simp only [elideCtorCode]
        cases hmr : matchReconstruct P penv ci (substVarArgs al as) with
        | none =>
          simp only [eval]
          have hrEq : evalRhs R ρ₂ (.ctor ci (substVarArgs al as)) = evalRhs P ρ₁ (.ctor ci as) :=
            alOk_rhs hal (.ctor ci as)
          rw [hrEq]
          cases hev : evalRhs P ρ₁ (.ctor ci as) with
          | ok v =>
            have hvcan := evalRhs_canonical hcan hρcan (fun _ _ h => by cases h; exact hcc) hev
            exact ih rest (blocked.erase x) (penvKill penv x) (al.erase x) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
              (by simp [Code.size] at hm; omega)
              (envCanonical_insert hρcan hvcan) hckRest
              (penvOk_kill hpenv x v) (alOk_bind_same hal hfr v) (alTargetsFresh_bind_tail hfr) hJ
          | timeout => exact ⟨.timeout, fun _ h => nomatch h⟩
          | resource e => exact ⟨.resource e, fun _ h => nomatch h⟩
          | trap => exact ⟨.trap, fun _ h => nomatch h⟩
          | stuck => exact ⟨.stuck, fun _ h => nomatch h⟩
        | some y =>
          obtain ⟨fs, hρy, hfsLen, hargsEq⟩ := matchReconstruct_spec hpenv hmr
          have hargs1 : evalArgs ρ₁ as = some fs := by rw [← alOk_args hal as, hargsEq]
          have hr1 : evalRhs P ρ₁ (.ctor ci as) = .ok (.ctor ci fs) := by
            simp only [evalRhs, hargs1, hfsLen, ↓reduceIte]
          have hvcan := evalRhs_canonical hcan hρcan (fun _ _ h => by cases h; exact hcc) hr1
          by_cases hnb : varNotBound y rest = true
          · simp only [hnb, ↓reduceIte, eval, hr1]
            have hal' : AlOk (al.insert x y) (ρ₁.insert x (.ctor ci fs)) ρ₂ := by
              intro z
              by_cases hzx : z = x
              · subst hzx
                have hgd : (al.insert z y).getD z z = y := by simp [Src.NatMap.getD, nm_get?_insert_self]
                rw [hgd, nm_get?_insert_self, hρy]
              · have hgd : (al.insert x y).getD z z = al.getD z z := by
                  simp [Src.NatMap.getD, nm_get?_insert_ne hzx]
                rw [hgd, nm_get?_insert_ne hzx]; exact hal z
            exact ih rest blocked penv (al.insert x y) (ρ₁.insert x (.ctor ci fs)) ρ₂ J₁ J₂
              (by simp [Code.size] at hm; omega)
              (envCanonical_insert hρcan hvcan) hckRest hpenv hal'
              (alTargetsFresh_insert hfr hnb) hJ
          · simp only [hnb, Bool.false_eq_true, ↓reduceIte, eval, hr1]
            have hr2 : evalRhs R ρ₂ (.arg (.var y)) = .ok (.ctor ci fs) := by
              simp only [evalRhs, Arg.eval, hρy, Result.ofOption]
            rw [hr2]
            exact ih rest (blocked.erase x) (penvKill penv x) (al.erase x) (ρ₁.insert x (.ctor ci fs))
              (ρ₂.insert x (.ctor ci fs)) J₁ J₂
              (by simp [Code.size] at hm; omega)
              (envCanonical_insert hρcan hvcan) hckRest
              (penvOk_kill hpenv x (.ctor ci fs)) (alOk_bind_same hal hfr (.ctor ci fs))
              (alTargetsFresh_bind_tail hfr) hJ
      | proj y ck idx =>
        simp only [codeCtorsCanonical] at hccan
        simp only [elideCtorCode, eval]
        have hrEq : evalRhs R ρ₂ (.proj (al.getD y y) ck idx) = evalRhs P ρ₁ (.proj y ck idx) :=
          alOk_rhs hal (.proj y ck idx)
        rw [hrEq]
        cases hev : evalRhs P ρ₁ (.proj y ck idx) with
        | ok v =>
          have hvcan := evalRhs_canonical hcan hρcan (fun _ _ h => by cases h) hev
          have hpenv' : PEnvOk P
              (if !blocked.contains (al.getD y y) && x != al.getD y y && ck != .arr && P.known.natZero != some ck && P.known.natSucc != some ck then
                (x, al.getD y y, ck, idx) :: penvKill penv x
              else penvKill penv x) (ρ₂.insert x v) := by
            split
            · next hcond =>
              simp only [Bool.and_eq_true, bne_iff_ne] at hcond
              obtain ⟨⟨⟨⟨_, hxy⟩, hneArr⟩, hnz⟩, hns⟩ := hcond
              intro z w ck' j' hm'
              rcases List.mem_cons.mp hm' with heq | htail
              · cases heq
                simp only [evalRhs] at hev
                cases hy1 : ρ₁.get? y with
                | none => simp [hy1] at hev
                | some vy =>
                  rw [hy1] at hev
                  have hvyCan := hρcan y vy hy1
                  have hρ2y : ρ₂.get? (al.getD y y) = some vy := by rw [← hal y, hy1]
                  cases vy with
                  | lit l =>
                    cases l with
                    | str _ => simp [Val.asCtor] at hev
                    | nat n =>
                      cases n with
                      | zero =>
                        simp only [Val.asCtor] at hev
                        cases hkz : P.known.natZero with
                        | none => simp [hkz] at hev
                        | some zk =>
                          simp only [hkz, Option.map_some] at hev
                          split at hev
                          · next hkeq => exact absurd (by rw [hkz, hkeq]) hnz
                          · cases hev
                      | succ n' =>
                        simp only [Val.asCtor] at hev
                        cases hks : P.known.natSucc with
                        | none => simp [hks] at hev
                        | some sk =>
                          simp only [hks, Option.map_some] at hev
                          split at hev
                          · next hkeq => exact absurd (by rw [hks, hkeq]) hns
                          · cases hev
                  | erased => simp [Val.asCtor] at hev
                  | ctor cy fs =>
                    simp only [Val.asCtor] at hev
                    split at hev
                    · next hkeq =>
                      simp only [Result.ofOption] at hev
                      cases hf : fs[idx]? with
                      | none => simp [hf] at hev
                      | some fv =>
                        simp only [hf, Result.ok.injEq] at hev; subst hev
                        cases hvyCan with
                        | ctor hlen hci _ =>
                          have hciSome : P.ctorInfo? ck = some cy := by
                            rcases hci with harr | hsome
                            · exact absurd (hkeq.symm.trans harr) hneArr
                            · rwa [← hkeq]
                          have hnn : isNonNatCtor P.known cy = true := by
                            simp only [isNonNatCtor, Bool.and_eq_true, bne_iff_ne, hkeq]
                            exact ⟨hnz, hns⟩
                          exact ⟨cy, fs, fv, by rw [nm_get?_insert_ne (Ne.symm hxy), hρ2y],
                            hkeq, hlen, hciSome, hneArr, hnn, hf, nm_get?_insert_self _ _ _⟩
                    · cases hev
              · exact penvOk_kill hpenv x v z w ck' j' htail
            · exact penvOk_kill hpenv x v
          exact ih rest (blocked.erase x) _ (al.erase x) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
            (by simp [Code.size] at hm; omega)
            (envCanonical_insert hρcan hvcan) hccan
            hpenv' (alOk_bind_same hal hfr v) (alTargetsFresh_bind_tail hfr) hJ
        | timeout => exact ⟨.timeout, fun _ h => nomatch h⟩
        | resource e => exact ⟨.resource e, fun _ h => nomatch h⟩
        | trap => exact ⟨.trap, fun _ h => nomatch h⟩
        | stuck => exact ⟨.stuck, fun _ h => nomatch h⟩
      | arg a =>
        simp only [codeCtorsCanonical] at hccan
        simp only [elideCtorCode, substVarRhs, eval]
        have hrEq : evalRhs R ρ₂ (.arg (substVarArg al a)) = evalRhs P ρ₁ (.arg a) :=
          alOk_rhs hal (.arg a)
        rw [hrEq]
        cases hev : evalRhs P ρ₁ (.arg a) with
        | ok v =>
          have hvcan := evalRhs_canonical hcan hρcan (fun _ _ h => by cases h) hev
          exact ih rest (blocked.erase x) (penvKill penv x) (al.erase x) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
            (by simp [Code.size] at hm; omega)
            (envCanonical_insert hρcan hvcan) hccan
            (penvOk_kill hpenv x v) (alOk_bind_same hal hfr v) (alTargetsFresh_bind_tail hfr) hJ
        | timeout => exact ⟨.timeout, fun _ h => nomatch h⟩
        | resource e => exact ⟨.resource e, fun _ h => nomatch h⟩
        | trap => exact ⟨.trap, fun _ h => nomatch h⟩
        | stuck => exact ⟨.stuck, fun _ h => nomatch h⟩
      | prim op as =>
        simp only [codeCtorsCanonical] at hccan
        simp only [elideCtorCode, substVarRhs, eval]
        have hrEq : evalRhs R ρ₂ (.prim op (substVarArgs al as)) = evalRhs P ρ₁ (.prim op as) :=
          alOk_rhs hal (.prim op as)
        rw [hrEq]
        cases hev : evalRhs P ρ₁ (.prim op as) with
        | ok v =>
          have hvcan := evalRhs_canonical hcan hρcan (fun _ _ h => by cases h) hev
          exact ih rest (blocked.erase x) (penvKill penv x) (al.erase x) (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
            (by simp [Code.size] at hm; omega)
            (envCanonical_insert hρcan hvcan) hccan
            (penvOk_kill hpenv x v) (alOk_bind_same hal hfr v) (alTargetsFresh_bind_tail hfr) hJ
        | timeout => exact ⟨.timeout, fun _ h => nomatch h⟩
        | resource e => exact ⟨.resource e, fun _ h => nomatch h⟩
        | trap => exact ⟨.trap, fun _ h => nomatch h⟩
        | stuck => exact ⟨.stuck, fun _ h => nomatch h⟩
    | jp jid ps rec b rest =>
      simp only [codeCtorsCanonical, Bool.and_eq_true] at hccan
      simp only [elideCtorCode, eval]
      have hfrTrap : AlTargetsFresh al (.jp jid ps rec b .trap) := by
        intro w t hget
        have hnb := hfr w t hget
        simp only [varNotBound, Bool.and_eq_true] at hnb ⊢
        exact ⟨hnb.1, trivial⟩
      have hje : ElideJRel P
          { id := jid, charged := false, env := ρ₁, params := ps, body := b, isRec := rec }
          { id := jid, charged := false, env := ρ₂, params := ps,
            body := elideCtorCode P (eraseAllSet blocked ps) (penvKillAll penv ps) (eraseAllVar al ps) b, isRec := rec } :=
        ⟨rfl, rfl, rfl, rfl, hρcan, hccan.1, ⟨blocked, penv, al, hpenv, hal, hfrTrap, rfl⟩⟩
      exact ih rest blocked penv al ρ₁ ρ₂ _ _
        (by simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega)
        hρcan hccan.2 hpenv hal (alTargetsFresh_jp_cont hfr) (.cons hje hJ)
    | jmp jid as =>
      simp only [elideCtorCode, eval, alOk_args hal as]
      have hlu := elideJRel_lookup jid hJ
      cases hl1 : lookupJ jid J₁ with
      | none =>
        rw [hl1] at hlu
        cases hl2 : lookupJ jid J₂ with
        | none => exact ⟨.stuck, fun _ h => nomatch h⟩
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
          cases has : evalArgs ρ₁ as with
          | none => exact ⟨.stuck, fun _ h => nomatch h⟩
          | some vs =>
            dsimp only
            simp only [hje.params_eq, hje.charged_eq]
            by_cases hlen : vs.length = e₂.params.length
            · simp only [hlen, ↓reduceIte]
              have hlen1 : vs.length = e₁.params.length := hlen.trans (congrArg List.length hje.params_eq.symm)
              obtain ⟨blockedJ, penvJ, alJ, hpenvJ, halJ, hfrJ, hbodyEq⟩ := hje.body_rel
              rw [← hbodyEq]
              have hρcan' := bindAll_canonical (ps := e₁.params) hje.env_can (evalArgs_canonical hρcan has)
              have hpenv' := penvOk_killAll_bindAll (ps := e₁.params) (vs := vs) hpenvJ
              have hal' := alOk_jp_body halJ hfrJ hlen1
              have hfr' := alTargetsFresh_jp_body hfrJ
              cases hch : e₂.charged with
              | true =>
                cases k with
                | zero => exact ⟨.timeout, fun _ h => nomatch h⟩
                | succ k0 =>
                  rw [← hje.params_eq]
                  exact hSmall k0 rfl _ _ _ (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                    (e₁.after r₁) (e₂.after r₂) e₁.body hρcan' hje.body_can hpenv' hal' hfr'
                    (elideJRel_after hje hr)
              | false =>
                have hch1 : e₁.charged = false := hje.charged_eq.trans hch
                have hw := lookupJ_weight jid hl1
                have hwa : jweight (e₁.after r₁) = jweight r₁ := e₁.jweight_after r₁
                rw [← hje.params_eq]
                exact ih e₁.body _ _ _ (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                  (e₁.after r₁) (e₂.after r₂)
                  (by simp [Code.size, JEntry.weight, hch1] at hm hw ⊢; omega)
                  hρcan' hje.body_can hpenv' hal' hfr' (elideJRel_after hje hr)
            · simp only [hlen, ↓reduceIte]; exact ⟨.stuck, fun _ h => nomatch h⟩
    | case s alts d =>
      simp only [codeCtorsCanonical, Bool.and_eq_true] at hccan
      simp only [elideCtorCode, eval, elideCtorProg_known, ← hal s]
      cases ρ₁.get? s with
      | none => exact ⟨.stuck, fun _ h => nomatch h⟩
      | some v =>
        dsimp only
        cases v.asCtor P.known with
        | none => exact ⟨.stuck, fun _ h => nomatch h⟩
        | some kv =>
          obtain ⟨key, _⟩ := kv
          dsimp only
          have hA : ∀ (as' : List Alt),
              altsCtorsCanonical P as' = true →
              optCtorsCanonical P d = true →
              (∀ w t, al.get? w = some t → varNotBoundAlts t as' = true ∧ varNotBoundOpt t d = true) →
              Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              Result.Refines Eq (evalAlts P k ρ₁ J₁ key as' d)
                (evalAlts R k ρ₂ J₂ key (elideCtorAlts P s (al.getD s s) blocked penv al as') (elideCtorOpt P blocked penv al d)) ∧
              (∀ v, evalAlts P k ρ₁ J₁ key as' d = .ok v → ValCanonical P v) := by
            intro as'; induction as' with
            | nil =>
              intro _ hcd hfrA hsz
              simp only [elideCtorAlts]
              cases d with
              | none => simp only [elideCtorOpt, evalAlts]; exact ⟨.stuck, fun _ h => nomatch h⟩
              | some dc =>
                simp only [elideCtorOpt, evalAlts]
                exact ih dc blocked penv al ρ₁ ρ₂ J₁ J₂ (by simp [Code.optSize] at hsz; omega)
                  hρcan hcd hpenv hal (fun w t hg => (hfrA w t hg).2) hJ
            | cons alt rA ihA =>
              cases alt with
              | mk ak ab =>
                intro hca hcd hfrA hsz
                simp only [altsCtorsCanonical, Bool.and_eq_true] at hca
                simp only [elideCtorAlts, evalAlts]
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte]
                  split
                  · exact ih ab (blocked.insert (al.getD s s)) (penvKill penv (al.getD s s)) al ρ₁ ρ₂ J₁ J₂
                      (by simp [Code.altsSize] at hsz; omega)
                      hρcan hca.1 (penvOk_kill_same hpenv _) hal
                      (fun w t hg => by
                        have h1 := (hfrA w t hg).1
                        simp only [varNotBoundAlts, Bool.and_eq_true] at h1
                        exact h1.1) hJ
                  · exact ih ab blocked penv al ρ₁ ρ₂ J₁ J₂ (by simp [Code.altsSize] at hsz; omega)
                      hρcan hca.1 hpenv hal
                      (fun w t hg => by
                        have h1 := (hfrA w t hg).1
                        simp only [varNotBoundAlts, Bool.and_eq_true] at h1
                        exact h1.1) hJ
                · simp only [hkeq, ↓reduceIte]
                  exact ihA hca.2 hcd
                    (fun w t hg => by
                      have ⟨h1, h2⟩ := hfrA w t hg
                      simp only [varNotBoundAlts, Bool.and_eq_true] at h1
                      exact ⟨h1.2, h2⟩)
                    (by simp [Code.altsSize] at hsz; omega)
          exact hA alts hccan.1 hccan.2
            (fun w t hg => by
              have hnb := hfr w t hg
              simp only [varNotBound, Bool.and_eq_true] at hnb
              exact hnb)
            (by simp [Code.size] at hm; omega)
    | ret a =>
      simp only [elideCtorCode, eval, alOk_arg hal a]
      refine ⟨Result.Refines.refl (fun _ => rfl), fun v hv => ?_⟩
      simp only [Result.ofOption] at hv
      cases ha : a.eval ρ₁ with
      | none => simp [ha] at hv
      | some w => simp only [ha, Result.ok.injEq] at hv; subst hv; exact evalArg_canonical hρcan ha
    | tcall g as =>
      simp only [elideCtorCode, eval, alOk_args hal as]
      cases has : evalArgs ρ₁ as with
      | none => exact ⟨.stuck, fun _ h => nomatch h⟩
      | some vs => exact hCall g vs (evalArgs_canonical hρcan has)
    | trap => simp only [elideCtorCode, eval]; exact ⟨.trap, fun _ h => nomatch h⟩

private theorem elideCtorProg_ind (P : Program) (hcan : allCtorsCanonical P = true) :
    ∀ k : Nat,
      (∀ g vs, ArgsCanonical P vs →
        Result.Refines Eq (evalCall P k g vs) (evalCall (elideCtorProg P) k g vs) ∧
        (∀ v, evalCall P k g vs = .ok v → ValCanonical P v)) ∧
      (∀ blocked penv al ρ₁ ρ₂ J₁ J₂ c,
        EnvCanonical P ρ₁ → codeCtorsCanonical P c = true →
        PEnvOk P penv ρ₂ → AlOk al ρ₁ ρ₂ → AlTargetsFresh al c →
        Forall2 (ElideJRel P) J₁ J₂ →
        Result.Refines Eq (eval P k ρ₁ J₁ c)
          (eval (elideCtorProg P) k ρ₂ J₂ (elideCtorCode P blocked penv al c)) ∧
        (∀ v, eval P k ρ₁ J₁ c = .ok v → ValCanonical P v)) := by
  have hFunsCan : funsCtorsCanonical P P.funs = true :=
    (Bool.and_eq_true .. |>.mp hcan).2
  intro k; induction k with
  | zero =>
    have hCall0 : ∀ g vs, ArgsCanonical P vs →
        Result.Refines Eq (evalCall P 0 g vs) (evalCall (elideCtorProg P) 0 g vs) ∧
        (∀ v, evalCall P 0 g vs = .ok v → ValCanonical P v) := by
      intro g vs _; simp only [evalCall, elideCtorProg_fun? hcan]
      cases hfd : P.fun? g with
      | none => exact ⟨.stuck, fun _ h => nomatch h⟩
      | some fd =>
        simp only [Option.map_some, elideCtorFun]
        by_cases hlen : vs.length = fd.params.length <;> simp [hlen]
        · exact .timeout
        · exact .stuck
    exact ⟨hCall0, fun blocked penv al ρ₁ ρ₂ J₁ J₂ c hρcan hccan hpenv hal hfr hJ =>
      eval_elideCtor_step P hcan 0 hCall0 (fun _ h => nomatch h)
        (c.size + jweight J₁) c blocked penv al ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hρcan hccan hpenv hal hfr hJ⟩
  | succ k0 ih =>
    have hCallS : ∀ g vs, ArgsCanonical P vs →
        Result.Refines Eq (evalCall P (k0 + 1) g vs) (evalCall (elideCtorProg P) (k0 + 1) g vs) ∧
        (∀ v, evalCall P (k0 + 1) g vs = .ok v → ValCanonical P v) := by
      intro g vs hvs; simp only [evalCall, elideCtorProg_fun? hcan]
      cases hfd : P.fun? g with
      | none => exact ⟨.stuck, fun _ h => nomatch h⟩
      | some fd =>
        simp only [Option.map_some, elideCtorFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          have hBodyCan := funsCtorsCanonical_get? hFunsCan hfd
          have hρcan := bindAll_canonical (ps := fd.params.map (·.1)) (envCanonical_leaf P) hvs
          exact ih.2 .leaf [] .leaf _ _ [] [] fd.body hρcan hBodyCan
            (fun _ _ _ _ hm => nomatch hm) (fun _ => rfl)
            (fun _ _ h => by simp [Src.NatMap.get?] at h) .nil
        · simp only [hlen, ↓reduceIte]; exact ⟨.stuck, fun _ h => nomatch h⟩
    exact ⟨hCallS, fun blocked penv al ρ₁ ρ₂ J₁ J₂ c hρcan hccan hpenv hal hfr hJ =>
      eval_elideCtor_step P hcan (k0 + 1) hCallS (fun k' hk => by cases hk; exact ih.2)
        (c.size + jweight J₁) c blocked penv al ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hρcan hccan hpenv hal hfr hJ⟩

private theorem elideCtorProg_call_sim {P : Program} (hcan : allCtorsCanonical P = true)
    (f : FunId) (vs : List Val) (hvs : ArgsCanonical P vs) :
    Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (elideCtorProg P) k f vs) where
  forward k _ := ⟨k, (elideCtorProg_ind P hcan k).1 f vs hvs |>.1⟩
  timeout k h := by
    have hr := (elideCtorProg_ind P hcan k).1 f vs hvs |>.1
    change evalCall P k f vs = .timeout at h
    rw [h] at hr
    exact Result.Refines.timeout_iff.mp hr

theorem elideCtorProg_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (elideCtorProg P) i) := by
  by_cases hcan : allCtorsCanonical P = true
  · obtain ⟨r, ns⟩ := i
    show Sim Eq id (firRun P (r, ns)) (firRun (elideCtorProg P) (r, ns))
    unfold firRun
    rw [elideCtorProg_exports]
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
        rw [elideCtorProg_fun? hcan, hfd]
        dsimp only [Option.map_some, elideCtorFun]
        by_cases he : ns.length = fd.params.length
        · simp only [Sem.entryRun, he, ↓reduceIte]
          exact elideCtorProg_call_sim hcan f (litArgs ns) (litArgs_canonical P ns)
        · by_cases hlt : ns.length < fd.params.length
          · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
            by_cases hn : ns = []
            · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
            · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun k h => h)
          · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
            exact Sim.bindStuck
              (elideCtorProg_call_sim hcan f (litArgs (ns.take fd.params.length))
                (litArgs_canonical P _))
              fun _ _ _ => rfl
  · have heq : elideCtorProg P = P := by unfold elideCtorProg; simp [hcan]
    rw [heq]
    exact { forward := fun k _ => ⟨k, Result.Refines.refl (fun _ => rfl)⟩, timeout := fun _ h => Or.inl h }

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
    ci.arity ≥ 1 ∧ ci.arity ≤ 4 ∧ ci.key ≠ .arr ∧ isNonNatCtor known ci = true ∧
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
    ci.arity ≥ 1 ∧ ci.arity ≤ 4 ∧ ci.key ≠ .arr ∧ isNonNatCtor known ci = true ∧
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

private theorem dropDeadCtorProg_call_sim (P : Program) (f : FunId) (vs : List Val) :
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

theorem run_size (P : Program) : (run P).size = P.size := by
  unfold run; rw [elideCtorProg_size, unpackJpProg_size, simpProg_size]

theorem run_exports (P : Program) : (run P).exports = P.exports := by
  unfold run; rw [elideCtorProg_exports, unpackJpProg_exports, simpProg_exports]

theorem run_ctors (P : Program) : (run P).ctors = P.ctors := by
  unfold run; rw [elideCtorProg_ctors, unpackJpProg_ctors, simpProg_ctors]

theorem run_known (P : Program) : (run P).known = P.known := by
  unfold run; rw [elideCtorProg_known, unpackJpProg_known, simpProg_known]

theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq (clockMap P) (firRun P i) (firRun (run P) i) := by
  let P1 := simpProg P
  let P2 := unpackJpProg P1
  have s12 : Sim Eq (clockMap P) (firRun P i) (firRun P2 i) :=
    (Sim.comp (Lang.mono P2 i) (simpProg_sim P i) (unpackJpProg_sim P1 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  exact (Sim.comp (Lang.mono (run P) i) s12 (elideCtorProg_sim P2 i)).mono
    fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

theorem run_retained (P : Program) (i : Nat × List Nat) :
    Sem.Behaviour.Refines Eq (Lang.behaviour P i) (Lang.behaviour (run P) i) :=
  (run_sim P i).refines (Lang.mono P i) (Lang.mono (run P) i)

theorem run_refines (P : Program) : Sem.Refines P (run P) :=
  Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i =>
    ⟨clockMap P, (run_sim P i).mono fun _ _ h => by rw [h]; rfl⟩

end IxCC.Own.Plain.SpecInline
