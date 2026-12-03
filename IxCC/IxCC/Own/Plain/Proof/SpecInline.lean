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
        simp only [Option.getD_none, nextCEnv]
        exact hstep (.call g as) (cenv.erase y) (simpCodeFV_spec P (cenv.erase y) body)
      | some r' =>
        simp only [Option.getD_some]
        exact hstep r' (nextCEnv cenv y r') (simpCodeFV_spec P (nextCEnv cenv y r') body)
    | ctor ci args =>
      simp only [simpCodeFV, simpCode]
      exact hstep (.ctor ci args) (nextCEnv cenv y (.ctor ci args))
        (simpCodeFV_spec P (nextCEnv cenv y (.ctor ci args)) body)
    | arg a =>
      simp only [simpCodeFV, simpCode]
      exact hstep (.arg a) (nextCEnv cenv y (.arg a))
        (simpCodeFV_spec P (nextCEnv cenv y (.arg a)) body)
    | proj z ck i =>
      simp only [simpCodeFV, simpCode]
      exact hstep (.proj z ck i) (nextCEnv cenv y (.proj z ck i))
        (simpCodeFV_spec P (nextCEnv cenv y (.proj z ck i)) body)
    | prim op ps =>
      simp only [simpCodeFV, simpCode]
      exact hstep (.prim op ps) (nextCEnv cenv y (.prim op ps))
        (simpCodeFV_spec P (nextCEnv cenv y (.prim op ps)) body)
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
    have hfallback :
        (let (alts', altsFV) := simpAltsFV P cenv alts
         let (d', dFV) := simpOptFV P cenv d
         (Code.case s alts' d', (unionSet altsFV dFV).insert s)).1 =
          Code.case s (simpAlts P cenv alts) (simpOpt P cenv d) ∧
        ∀ x,
          (let (alts', altsFV) := simpAltsFV P cenv alts
           let (d', dFV) := simpOptFV P cenv d
           (Code.case s alts' d', (unionSet altsFV dFV).insert s)).2.contains x =
            usesVar x (Code.case s (simpAlts P cenv alts) (simpOpt P cenv d)) := by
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
    simp only [simpCodeFV, simpCode]
    cases cenv.get? s with
    | none => exact hfallback
    | some ci =>
      dsimp only
      by_cases hnn : isNonNatCtor P.known ci = true
      · simp only [hnn, ↓reduceIte]
        have hkn := simpCaseAltsFV_spec P cenv ci.key alts
        cases hfk : simpCaseAltsFV P cenv ci.key alts with
        | none =>
          rw [hfk] at hkn
          cases hk2 : simpCaseAlts P cenv ci.key alts with
          | none =>
            have ihd := simpOptFV_spec P cenv d
            rcases hfd : simpOptFV P cenv d with ⟨d', dFV⟩
            rw [hfd] at ihd
            obtain ⟨hd1, hd2⟩ := ihd
            dsimp only at hd1 hd2 ⊢
            cases d' with
            | some dc' =>
              rw [← hd1] at hd2 ⊢; dsimp only
              refine ⟨rfl, fun x => ?_⟩
              simpa [optUsesVar] using hd2 x
            | none =>
              rw [← hd1]; dsimp only
              have iha := simpAltsFV_spec P cenv alts
              rcases hfa : simpAltsFV P cenv alts with ⟨alts', altsFV⟩
              rw [hfa] at iha
              obtain ⟨ha1, ha2⟩ := iha
              dsimp only at ha1 ha2 ⊢
              refine ⟨by rw [ha1], fun x => ?_⟩
              simp only [usesVar, optUsesVar, contains_insert, ha2 x, Bool.or_false]
          | some _ => rw [hk2] at hkn; cases hkn
        | some res =>
          rw [hfk] at hkn
          cases hk2 : simpCaseAlts P cenv ci.key alts with
          | none => rw [hk2] at hkn; cases hkn
          | some b' => rw [hk2] at hkn; exact hkn
      · simp only [hnn, Bool.false_eq_true, ↓reduceIte]
        exact hfallback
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
      | ctor ci as' =>
        refine ⟨rfl, fun x => ?_⟩
        simp only [usesVar, rhsUsesVar, argUsesVar, contains_addArgsSet, contains_leaf, Bool.or_false]
        by_cases hx : x = 0 <;> simp [hx]
      | proj _ _ _ =>
        refine ⟨rfl, fun x => ?_⟩
        simp only [usesVar, contains_addArgsSet, contains_leaf, Bool.or_false]
  | .trap => ⟨rfl, fun _ => rfl⟩

private theorem simpCaseAltsFV_spec (P : Program) (cenv : Src.NatMap CtorInfo) (key : Key.CtorKey) :
    ∀ (alts : List Alt),
      match simpCaseAltsFV P cenv key alts, simpCaseAlts P cenv key alts with
      | none, none => True
      | some res, some b' => res.1 = b' ∧ ∀ x, res.2.contains x = usesVar x b'
      | _, _ => False
  | [] => trivial
  | .mk ak ab :: rest => by
    simp only [simpCaseAltsFV, simpCaseAlts]
    by_cases h : ak = key
    · simp only [h, ↓reduceIte]; exact simpCodeFV_spec P cenv ab
    · simp only [h, ↓reduceIte]; exact simpCaseAltsFV_spec P cenv key rest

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

theorem run_size (P : Program) : (run P).size = P.size := rfl
theorem run_exports (P : Program) : (run P).exports = P.exports := rfl
theorem run_ctors (P : Program) : (run P).ctors = P.ctors := rfl
theorem run_known (P : Program) : (run P).known = P.known := rfl

theorem run_fun? (P : Program) (f : FunId) :
    (run P).fun? f = (P.fun? f).map (simpFun P) := by
  unfold run Program.fun?; exact nm_map_get? (simpFun P) P.funs f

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

private theorem cenvOk_nextCEnv_arg {P : Program} {cenv : Src.NatMap CtorInfo} {ρ : Env}
    (h : CEnvOk cenv ρ) (x : Var) (a : Arg) {v : Val}
    (hok : evalRhs P ρ (.arg a) = .ok v) :
    CEnvOk (nextCEnv cenv x (.arg a)) (ρ.insert x v) := by
  cases a with
  | lit _ | erased => exact cenvOk_erase h x v
  | var y =>
    simp only [nextCEnv]
    cases hcy : cenv.get? y with
    | none => exact cenvOk_erase h x v
    | some ci =>
      obtain ⟨vs, hρy⟩ := h y ci hcy
      simp only [evalRhs, Arg.eval, hρy, Result.ofOption, Result.ok.injEq] at hok
      subst hok
      exact cenvOk_insert_ctor h x ci vs

@[simp] private theorem nextCEnv_ctor (cenv : Src.NatMap CtorInfo) (x : Var) (ci : CtorInfo) (as : List Arg) :
    nextCEnv cenv x (.ctor ci as) = cenv.insert x ci := rfl
@[simp] private theorem nextCEnv_prim (cenv : Src.NatMap CtorInfo) (x : Var) (op : Lam.Prim) (as : List Arg) :
    nextCEnv cenv x (.prim op as) = cenv.erase x := rfl
@[simp] private theorem nextCEnv_call (cenv : Src.NatMap CtorInfo) (x : Var) (g : FunId) (as : List Arg) :
    nextCEnv cenv x (.call g as) = cenv.erase x := rfl
@[simp] private theorem nextCEnv_proj (cenv : Src.NatMap CtorInfo) (x y : Var) (ck : Key.CtorKey) (i : Nat) :
    nextCEnv cenv x (.proj y ck i) = cenv.erase x := rfl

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

private theorem simpCaseAlts_eq (P : Program) (cenv : Src.NatMap CtorInfo) (key : Key.CtorKey) :
    ∀ (alts : List Alt),
      simpCaseAlts P cenv key alts = (findAlt key alts none).map (simpCode P cenv)
  | [] => rfl
  | .mk ak ab :: rest => by
    simp only [simpCaseAlts, findAlt]
    by_cases h : ak = key
    · simp [h]
    · simp [h, simpCaseAlts_eq P cenv key rest]

private theorem simpOpt_eq (P : Program) (cenv : Src.NatMap CtorInfo) :
    ∀ (d : Option Code), simpOpt P cenv d = d.map (simpCode P cenv)
  | none => rfl
  | some _ => rfl

private theorem findAlt_split (key : Key.CtorKey) :
    ∀ (alts : List Alt) (d : Option Code),
      findAlt key alts d = match findAlt key alts none with
        | some arm => some arm
        | none => d
  | [], _ => rfl
  | .mk ak ab :: rest, d => by
    simp only [findAlt]
    by_cases h : ak = key
    · simp [h]
    · simp [h, findAlt_split key rest d]

private theorem findAlt_size_le (key : Key.CtorKey) :
    ∀ {alts : List Alt} {d : Option Code} {arm : Code},
      findAlt key alts d = some arm →
      arm.size ≤ Code.altsSize alts + Code.optSize d
  | [], none, _, h => by simp [findAlt] at h
  | [], some c, arm, h => by
    simp only [findAlt, Option.some.injEq] at h; subst h; simp [Code.altsSize, Code.optSize]
  | .mk ak ab :: rest, d, arm, h => by
    simp only [findAlt] at h
    by_cases hkeq : ak = key
    · simp only [hkeq, ↓reduceIte, Option.some.injEq] at h; subst h
      simp [Code.altsSize]; omega
    · simp only [hkeq, ↓reduceIte] at h
      have ih := findAlt_size_le key h
      simp [Code.altsSize]; omega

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

private theorem evalRhs_run (P : Program) (ρ : Env) (r : Rhs) :
    evalRhs (run P) ρ r = evalRhs P ρ r := by
  cases r with
  | prim op as =>
    simp only [evalRhs, primResult, boolVal, run_ctors, run_known, Program.ctorInfo?]
  | _ => simp [evalRhs, run_known]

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
      Result.Refines Eq (eval P k (ρ.insert x v) J₁ body) (eval (run P) k (ρ.insert x v) J₂ body'))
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
      (eval (run P) k ρ J₂ body') := by
  rcases droppable_result P ρ hd with hst | ⟨v, hok⟩
  · rw [hst]; exact .stuck
  · rw [hok] at hnt ⊢
    rw [← eval_unused (run P) k ρ J₂ x v body' hu]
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
      Result.Refines Eq (evalCall P k' g vs) (evalCall (run P) k' g vs))
    (hSmall : ∀ k0, k = k0 + 1 →
      ∀ (cenv : Src.NatMap CtorInfo) (c : Code) (ρ : Env) (J₁ J₂ : List JEntry),
        CEnvOk cenv ρ →
        Forall2 (SimpJRel P) J₁ J₂ →
        eval P k0 ρ J₁ c ≠ .timeout →
        Result.Refines Eq (eval P k0 ρ J₁ c) (eval (run P) k0 ρ J₂ (simpCode P cenv c))) :
    ∀ (m : Nat) (cenv : Src.NatMap CtorInfo) (c : Code) (ρ : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      CEnvOk cenv ρ →
      Forall2 (SimpJRel P) J₁ J₂ →
      eval P k ρ J₁ c ≠ .timeout →
      Result.Refines Eq (eval P k ρ J₁ c) (eval (run P) k ρ J₂ (simpCode P cenv c)) := by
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
          simp only [Option.getD_none, nextCEnv_call, isDroppableRhs, Bool.false_and, Bool.false_eq_true, ↓reduceIte, eval]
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
                  dsimp only [nextCEnv] at hspec ⊢; rw [hspec] at hnt ⊢
                  by_cases hdrop : (isDroppableRhs (.prim op pargs) && !usesVar x (simpCode P (cenv.erase x) body)) = true
                  · simp only [hdrop, ↓reduceIte]
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
                    exact refines_drop_rhs P k ρ J₁ J₂ x (.prim op pargs) body _ hdrop.1 hdrop.2
                      (fun v _ hbn => ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
                        (cenvOk_erase hcenv x v) hJ hbn) hnt
                  · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_run]
                    exact refines_of_ne_timeout_bind hnt
                      (fun _ => Result.Refines.refl (fun _ => rfl))
                      (fun v _ hbn => ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
                        (cenvOk_erase hcenv x v) hJ hbn)
                | arg a' =>
                  dsimp only at hspec; rw [hspec] at hnt ⊢
                  by_cases hdrop : (isDroppableRhs (.arg a') && !usesVar x (simpCode P (nextCEnv cenv x (.arg a')) body)) = true
                  · simp only [hdrop, ↓reduceIte]
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
                    exact refines_drop_rhs P k ρ J₁ J₂ x (.arg a') body _ hdrop.1 hdrop.2
                      (fun v hok hbn => ih (nextCEnv cenv x (.arg a')) body (ρ.insert x v) J₁ J₂ hbodySz
                        (cenvOk_nextCEnv_arg hcenv x a' hok) hJ hbn) hnt
                  · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_run]
                    exact refines_of_ne_timeout_bind hnt
                      (fun _ => Result.Refines.refl (fun _ => rfl))
                      (fun v hok hbn => ih (nextCEnv cenv x (.arg a')) body (ρ.insert x v) J₁ J₂ hbodySz
                        (cenvOk_nextCEnv_arg hcenv x a' hok) hJ hbn)
                | call h as' =>
                  dsimp only at hspec
                  simp only [nextCEnv_call, isDroppableRhs, Bool.false_and, Bool.false_eq_true, ↓reduceIte, eval]
                  rw [hspec] at hnt ⊢
                  cases hev' : evalArgs ρ as' with
                  | none => exact .stuck
                  | some vs' =>
                    rw [hev'] at hnt; dsimp only at hnt ⊢
                    exact refines_of_ne_timeout_bind hnt
                      (fun hcn => evalCall_refines_mono (run P) (by omega) (hCallLe (k - d) (by omega) h vs' hcn) hcn)
                      (fun v _ hbn => ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
                        (cenvOk_erase hcenv x v) hJ hbn)
                | ctor ci cargs =>
                  dsimp only [nextCEnv] at hspec ⊢; rw [hspec] at hnt ⊢
                  by_cases hdrop : (isDroppableRhs (.ctor ci cargs) && !usesVar x (simpCode P (cenv.insert x ci) body)) = true
                  · simp only [hdrop, ↓reduceIte]
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
                    exact refines_drop_rhs P k ρ J₁ J₂ x (.ctor ci cargs) body _ hdrop.1 hdrop.2
                      (fun v hok hbn => ih (cenv.insert x ci) body (ρ.insert x v) J₁ J₂ hbodySz
                        (hCtorNext ci cargs v hok) hJ hbn) hnt
                  · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_run]
                    exact refines_of_ne_timeout_bind hnt
                      (fun _ => Result.Refines.refl (fun _ => rfl))
                      (fun v hok hbn => ih (cenv.insert x ci) body (ρ.insert x v) J₁ J₂ hbodySz
                        (hCtorNext ci cargs v hok) hJ hbn)
                | proj _ _ _ => exact False.elim hspec
            · rw [hst]; exact .stuck
      | ctor ci as =>
        simp only [simpCode, nextCEnv_ctor]
        simp only [eval] at hnt ⊢
        by_cases hdrop : (isDroppableRhs (.ctor ci as) && !usesVar x (simpCode P (cenv.insert x ci) body)) = true
        · simp only [hdrop, ↓reduceIte]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
          exact refines_drop_rhs P k ρ J₁ J₂ x (.ctor ci as) body _ hdrop.1 hdrop.2
            (fun v hok hbn => ih (cenv.insert x ci) body (ρ.insert x v) J₁ J₂ hbodySz
              (hCtorNext ci as v hok) hJ hbn) hnt
        · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_run]
          exact refines_of_ne_timeout_bind hnt
            (fun _ => Result.Refines.refl (fun _ => rfl))
            (fun v hok hbn => ih (cenv.insert x ci) body (ρ.insert x v) J₁ J₂ hbodySz
              (hCtorNext ci as v hok) hJ hbn)
      | arg a =>
        simp only [simpCode]
        simp only [eval] at hnt ⊢
        by_cases hdrop : (isDroppableRhs (.arg a) && !usesVar x (simpCode P (nextCEnv cenv x (.arg a)) body)) = true
        · simp only [hdrop, ↓reduceIte]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
          exact refines_drop_rhs P k ρ J₁ J₂ x (.arg a) body _ hdrop.1 hdrop.2
            (fun v hok hbn => ih (nextCEnv cenv x (.arg a)) body (ρ.insert x v) J₁ J₂ hbodySz
              (cenvOk_nextCEnv_arg hcenv x a hok) hJ hbn) hnt
        · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_run]
          exact refines_of_ne_timeout_bind hnt
            (fun _ => Result.Refines.refl (fun _ => rfl))
            (fun v hok hbn => ih (nextCEnv cenv x (.arg a)) body (ρ.insert x v) J₁ J₂ hbodySz
              (cenvOk_nextCEnv_arg hcenv x a hok) hJ hbn)
      | prim op as =>
        simp only [simpCode, nextCEnv_prim]
        simp only [eval] at hnt ⊢
        by_cases hdrop : (isDroppableRhs (.prim op as) && !usesVar x (simpCode P (cenv.erase x) body)) = true
        · simp only [hdrop, ↓reduceIte]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
          exact refines_drop_rhs P k ρ J₁ J₂ x (.prim op as) body _ hdrop.1 hdrop.2
            (fun v _ hbn => ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
              (cenvOk_erase hcenv x v) hJ hbn) hnt
        · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_run]
          exact refines_of_ne_timeout_bind hnt
            (fun _ => Result.Refines.refl (fun _ => rfl))
            (fun v _ hbn => ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
              (cenvOk_erase hcenv x v) hJ hbn)
      | proj y ck i =>
        simp only [simpCode, nextCEnv_proj, isDroppableRhs, Bool.false_and, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_run]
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
      have hCaseFallback :
          Result.Refines Eq (eval P k ρ J₁ (.case s alts d))
            (eval (run P) k ρ J₂ (.case s (simpAlts P cenv alts) (simpOpt P cenv d))) := by
        simp only [eval, run_known] at hnt ⊢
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
                  (evalAlts (run P) k ρ J₂ key (simpAlts P cenv as') (simpOpt P cenv d)) := by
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
      simp only [simpCode]
      cases hcs : cenv.get? s with
      | none => exact hCaseFallback
      | some ci =>
        dsimp only
        by_cases hnn : isNonNatCtor P.known ci = true
        · simp only [hnn, ↓reduceIte]
          rw [simpCaseAlts_eq, simpOpt_eq]
          have hfold : ∀ arm, findAlt ci.key alts d = some arm →
              Result.Refines Eq (eval P k ρ J₁ (.case s alts d))
                (eval (run P) k ρ J₂ (simpCode P cenv arm)) := by
            intro arm hfa
            obtain ⟨fvs, hρs⟩ := hcenv s ci hcs
            have hsrcEq : eval P k ρ J₁ (.case s alts d) = eval P k ρ J₁ arm := by
              simp only [eval, hρs, asCtor_nonNat hnn]
              exact evalAlts_findAlt P k ρ J₁ ci.key alts d arm hfa
            rw [hsrcEq] at hnt ⊢
            have harmSz := findAlt_size_le ci.key hfa
            exact ih cenv arm ρ J₁ J₂ (by simp [Code.size] at hm; omega) hcenv hJ hnt
          cases hfa : findAlt ci.key alts none with
          | some arm =>
            simp only [Option.map_some]
            exact hfold arm (by rw [findAlt_split, hfa])
          | none =>
            simp only [Option.map_none]
            cases hd : d with
            | some arm =>
              simp only [Option.map_some]
              rw [← hd]
              exact hfold arm (by rw [findAlt_split, hfa, hd])
            | none =>
              simp only [Option.map_none]
              rw [← hd]
              simpa [hd, simpOpt] using hCaseFallback
        · simp only [hnn, Bool.false_eq_true, ↓reduceIte]
          exact hCaseFallback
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
                  exact evalCall_refines_mono (run P) (by omega) (hCallLe (k - d) (by omega) h vs' hnt) hnt
              | arg a' =>
                dsimp only at hspec
                simp only [eval, hev]; rw [hspec]; simp only [evalRhs]
                exact Result.Refines.refl (fun _ => rfl)
              | prim op pargs =>
                dsimp only at hspec
                simp only [eval, hev, evalRhs_run]; rw [hspec]
                cases evalRhs P ρ (.prim op pargs) with
                | ok v => simp [Arg.eval, nm_get?_insert_self, Result.ofOption]; exact .ok rfl
                | stuck => exact .stuck
                | trap => exact .trap
                | timeout => exact .timeout
                | resource f => exact .resource f
              | ctor ci cargs =>
                dsimp only at hspec
                simp only [eval, hev, evalRhs_run]; rw [hspec]
                cases evalRhs P ρ (.ctor ci cargs) with
                | ok v => simp [Arg.eval, nm_get?_insert_self, Result.ofOption]; exact .ok rfl
                | stuck => exact .stuck
                | trap => exact .trap
                | timeout => exact .timeout
                | resource f => exact .resource f
              | proj _ _ _ => exact False.elim hspec
          · simp only [eval, hev, hst]; exact .stuck
    | trap => simp only [simpCode, eval]; exact .trap

private theorem eval_and_call_forward (P : Program) :
    ∀ k,
      (∀ g vs, evalCall P k g vs ≠ .timeout →
        Result.Refines Eq (evalCall P k g vs) (evalCall (run P) k g vs)) ∧
      (∀ cenv c ρ J₁ J₂, CEnvOk cenv ρ → Forall2 (SimpJRel P) J₁ J₂ →
        eval P k ρ J₁ c ≠ .timeout →
        Result.Refines Eq (eval P k ρ J₁ c) (eval (run P) k ρ J₂ (simpCode P cenv c))) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    have hCall : ∀ g vs, evalCall P k g vs ≠ .timeout →
        Result.Refines Eq (evalCall P k g vs) (evalCall (run P) k g vs) := by
      intro g vs hnt
      cases k with
      | zero =>
        rcases evalCall_zero_timeout_or_stuck P g vs with h | h
        · exact absurd h hnt
        · rw [h]; exact .stuck
      | succ k0 =>
        simp only [evalCall, run_fun?] at hnt ⊢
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
        Result.Refines Eq (evalCall P k' g vs) (evalCall (run P) k' g vs) := by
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
        eval (run P) k0 ρ J₂ (simpCode P cenv c) ≠ .timeout →
        eval P (stepMul P * k0 + (maxSteps + 1) * (c.size + jweight J₁)) ρ J₁ c ≠ .timeout) :
    ∀ (m : Nat) (cenv : Src.NatMap CtorInfo) (c : Code) (ρ : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      CEnvOk cenv ρ →
      Forall2 (SimpJRel P) J₁ J₂ →
      c.size + jweight J₁ ≤ maxBodySz P →
      JBounded (maxBodySz P) J₁ →
      eval (run P) k ρ J₂ (simpCode P cenv c) ≠ .timeout →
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
          eval (run P) k ρ J₂ (simpCode P cenv' body) ≠ .timeout →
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
          have hnt2 : eval (run P) k (ρ.insert x v) J₂ (simpCode P cenv' body) ≠ .timeout := by
            rwa [eval_unused (run P) k ρ J₂ x v _ hu]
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
            simp only [hsimp, Option.getD_none, nextCEnv_call, isDroppableRhs, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, eval, hev] at hnt
            have hcn : evalCall (run P) k g vs ≠ .timeout := by
              intro hto; rw [hto] at hnt; exact hnt rfl
            cases k with
            | zero =>
              rcases evalCall_zero_timeout_or_stuck (run P) g vs with h | h
              · exact absurd h hcn
              · simp only [evalCall, run_fun?] at h
                cases hf : P.fun? g with
                | none => simp [evalCall, hf]
                | some fd =>
                  rw [hf] at h; simp only [Option.map_some, simpFun_eq] at h
                  by_cases hlen : vs.length = fd.params.length
                  · simp [hlen] at h
                  · simp [evalCall, hf, hlen]
            | succ k0 =>
              simp only [evalCall, run_fun?] at hcn hnt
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
                    generalize htc : evalCall (run P) s g vs = tr at hfwd
                    cases hfwd with
                    | ok hvEq =>
                      subst hvEq
                      have hmono := evalCall_mono (P := run P) g vs
                      have hne1 : evalCall (run P) (k0 + 1) g vs ≠ .timeout := by
                        simp [evalCall, run_fun?, hf, simpFun_eq, hlen, hcn]
                      have hne2 : evalCall (run P) s g vs ≠ .timeout := by rw [htc]; intro hc; cases hc
                      have htarget : evalCall (run P) (k0 + 1) g vs = .ok v := by
                        rw [hmono.eq_of_ne_timeout hne1 hne2, htc]
                      have hbdEq : eval (run P) k0 (bindAll .leaf (fd.params.map (·.1)) vs) []
                          (simpCode P .leaf fd.body) = .ok v := by
                        simpa [evalCall, run_fun?, hf, simpFun_eq, hlen] using htarget
                      rw [hbdEq] at hnt
                      exact eval_ne_timeout_mono P (ρ.insert x v) J₁ body hsBodyLe
                        (ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
                          (cenvOk_erase hcenv x v) hJ hbodyBm hJb hnt)
                    | resource f =>
                      exact absurd htc ((eval_and_call_ne_resource (run P) f s).1 g vs)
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
                dsimp only [nextCEnv] at hspec hnt; rw [hspec]
                by_cases hdrop : (isDroppableRhs (.prim op pargs) && !usesVar x (simpCode P (cenv.erase x) body)) = true
                · simp only [hdrop, ↓reduceIte] at hnt
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
                  exact hDropHelp (.prim op pargs) (cenv.erase x) hdrop.1 hdrop.2
                    (fun v _ => cenvOk_erase hcenv x v) hnt
                · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_run] at hnt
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
                by_cases hdrop : (isDroppableRhs (.arg a') && !usesVar x (simpCode P (nextCEnv cenv x (.arg a')) body)) = true
                · simp only [hdrop, ↓reduceIte] at hnt
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
                  exact hDropHelp (.arg a') (nextCEnv cenv x (.arg a')) hdrop.1 hdrop.2
                    (fun v hok => cenvOk_nextCEnv_arg hcenv x a' hok) hnt
                · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_run] at hnt
                  cases hpr : evalRhs P ρ (.arg a') with
                  | ok v =>
                    rw [hpr] at hnt
                    exact eval_ne_timeout_mono P (ρ.insert x v) J₁ body hsBodyLe
                      (ih (nextCEnv cenv x (.arg a')) body (ρ.insert x v) J₁ J₂ hbodySz
                        (cenvOk_nextCEnv_arg hcenv x a' hpr) hJ hbodyBm hJb hnt)
                  | stuck | trap | resource _ => intro hc; cases hc
                  | timeout => rw [hpr] at hnt; exact absurd rfl hnt
              | call h as' =>
                dsimp only at hspec
                simp only [nextCEnv_call, isDroppableRhs, Bool.false_and, Bool.false_eq_true, ↓reduceIte, eval] at hnt
                rw [hspec]
                cases hev' : evalArgs ρ as' with
                | none => intro hc; cases hc
                | some vs' =>
                  rw [hev'] at hnt; dsimp only at hnt ⊢
                  have hcn : evalCall (run P) k h vs' ≠ .timeout := by
                    intro hto; rw [hto] at hnt; exact hnt rfl
                  cases k with
                  | zero =>
                    rcases evalCall_zero_timeout_or_stuck (run P) h vs' with hz | hz
                    · exact absurd hz hcn
                    · simp only [evalCall, run_fun?] at hz
                      cases hf : P.fun? h with
                      | none => simp [evalCall, hf]
                      | some fd =>
                        rw [hf] at hz; simp only [Option.map_some, simpFun_eq] at hz
                        by_cases hlen : vs'.length = fd.params.length
                        · simp [hlen] at hz
                        · simp [evalCall, hf, hlen]
                  | succ k0 =>
                    simp only [evalCall, run_fun?] at hcn hnt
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
                          generalize htc : evalCall (run P) (s - d) h vs' = tr at hfwd
                          cases hfwd with
                          | ok hvEq =>
                            subst hvEq
                            have hmono := evalCall_mono (P := run P) h vs'
                            have hne1 : evalCall (run P) (k0 + 1) h vs' ≠ .timeout := by
                              simp [evalCall, run_fun?, hf, simpFun_eq, hlen, hcn]
                            have hne2 : evalCall (run P) (s - d) h vs' ≠ .timeout := by rw [htc]; intro hc; cases hc
                            have htarget : evalCall (run P) (k0 + 1) h vs' = .ok v := by
                              rw [hmono.eq_of_ne_timeout hne1 hne2, htc]
                            have hbdEq : eval (run P) k0 (bindAll .leaf (fd.params.map (·.1)) vs') []
                                (simpCode P .leaf fd.body) = .ok v := by
                              simpa [evalCall, run_fun?, hf, simpFun_eq, hlen] using htarget
                            rw [hbdEq] at hnt
                            exact eval_ne_timeout_mono P (ρ.insert x v) J₁ body hsBodyLe
                              (ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
                                (cenvOk_erase hcenv x v) hJ hbodyBm hJb hnt)
                          | resource f =>
                            exact absurd htc ((eval_and_call_ne_resource (run P) f (s - d)).1 h vs')
                      · simp [evalCall, hf, hlen]
              | ctor ci cargs =>
                dsimp only [nextCEnv] at hspec hnt; rw [hspec]
                by_cases hdrop : (isDroppableRhs (.ctor ci cargs) && !usesVar x (simpCode P (cenv.insert x ci) body)) = true
                · simp only [hdrop, ↓reduceIte] at hnt
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
                  exact hDropHelp (.ctor ci cargs) (cenv.insert x ci) hdrop.1 hdrop.2 (hCtorNext ci cargs) hnt
                · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_run] at hnt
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
        simp only [simpCode, nextCEnv_ctor] at hnt
        simp only [eval]
        by_cases hdrop : (isDroppableRhs (.ctor ci as) && !usesVar x (simpCode P (cenv.insert x ci) body)) = true
        · simp only [hdrop, ↓reduceIte] at hnt
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
          exact hDropHelp (.ctor ci as) (cenv.insert x ci) hdrop.1 hdrop.2 (hCtorNext ci as) hnt
        · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_run] at hnt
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
        by_cases hdrop : (isDroppableRhs (.arg a) && !usesVar x (simpCode P (nextCEnv cenv x (.arg a)) body)) = true
        · simp only [hdrop, ↓reduceIte] at hnt
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
          exact hDropHelp (.arg a) (nextCEnv cenv x (.arg a)) hdrop.1 hdrop.2 (fun v hok => cenvOk_nextCEnv_arg hcenv x a hok) hnt
        · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_run] at hnt
          cases hr : evalRhs P ρ (.arg a) with
          | ok v =>
            rw [hr] at hnt
            exact eval_ne_timeout_mono P (ρ.insert x v) J₁ body hsBodyLe
              (ih (nextCEnv cenv x (.arg a)) body (ρ.insert x v) J₁ J₂ hbodySz
                (cenvOk_nextCEnv_arg hcenv x a hr) hJ hbodyBm hJb hnt)
          | stuck | trap | resource _ => intro hc; cases hc
          | timeout => rw [hr] at hnt; exact absurd rfl hnt
      | prim op as =>
        simp only [simpCode, nextCEnv_prim] at hnt
        simp only [eval]
        by_cases hdrop : (isDroppableRhs (.prim op as) && !usesVar x (simpCode P (cenv.erase x) body)) = true
        · simp only [hdrop, ↓reduceIte] at hnt
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
          exact hDropHelp (.prim op as) (cenv.erase x) hdrop.1 hdrop.2 (fun v _ => cenvOk_erase hcenv x v) hnt
        · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_run] at hnt
          cases hr : evalRhs P ρ (.prim op as) with
          | ok v =>
            rw [hr] at hnt
            exact eval_ne_timeout_mono P (ρ.insert x v) J₁ body hsBodyLe
              (ih (cenv.erase x) body (ρ.insert x v) J₁ J₂ hbodySz
                (cenvOk_erase hcenv x v) hJ hbodyBm hJb hnt)
          | stuck | trap | resource _ => intro hc; cases hc
          | timeout => rw [hr] at hnt; exact absurd rfl hnt
      | proj y ck i =>
        simp only [simpCode, nextCEnv_proj, isDroppableRhs, Bool.false_and, Bool.false_eq_true, ↓reduceIte, eval, evalRhs_run] at hnt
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
      have hCaseFallback :
          eval (run P) k ρ J₂ (.case s' (simpAlts P cenv alts) (simpOpt P cenv d)) ≠ .timeout →
          eval P s ρ J₁ (.case s' alts d) ≠ .timeout := by
        intro hntF
        simp only [eval, run_known] at hntF ⊢
        cases hs : ρ.get? s' with
        | none => intro hc; cases hc
        | some v =>
          rw [hs] at hntF; dsimp only at hntF ⊢
          cases hac : v.asCtor P.known with
          | none => intro hc; cases hc
          | some kv =>
            obtain ⟨key, _⟩ := kv; rw [hac] at hntF; dsimp only at hntF ⊢
            have hAlts : ∀ (as' : List Alt),
                Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
                Code.altsSize as' + Code.optSize d + jweight J₁ ≤ maxBodySz P →
                Code.altsSize as' + Code.optSize d + jweight J₁ ≤ (Code.case s' alts d).size + jweight J₁ →
                evalAlts (run P) k ρ J₂ key (simpAlts P cenv as') (simpOpt P cenv d) ≠ .timeout →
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
              (by simp [Code.size] at hbm; omega) (by simp [Code.size]) hntF
      simp only [simpCode] at hnt
      cases hcs : cenv.get? s' with
      | none => rw [hcs] at hnt; exact hCaseFallback hnt
      | some ci =>
        rw [hcs] at hnt; dsimp only at hnt
        by_cases hnn : isNonNatCtor P.known ci = true
        · simp only [hnn, ↓reduceIte] at hnt
          rw [simpCaseAlts_eq, simpOpt_eq] at hnt
          have hfold : ∀ arm, findAlt ci.key alts d = some arm →
              eval (run P) k ρ J₂ (simpCode P cenv arm) ≠ .timeout →
              eval P s ρ J₁ (.case s' alts d) ≠ .timeout := by
            intro arm hfa hntA
            obtain ⟨fvs, hρs⟩ := hcenv s' ci hcs
            have hsrcEq : eval P s ρ J₁ (.case s' alts d) = eval P s ρ J₁ arm := by
              simp only [eval, hρs, asCtor_nonNat hnn]
              exact evalAlts_findAlt P s ρ J₁ ci.key alts d arm hfa
            rw [hsrcEq]
            have harmSz := findAlt_size_le ci.key hfa
            exact eval_ne_timeout_mono P ρ J₁ arm
              (by
                have hmul := mul_steps_le (a := arm.size + jweight J₁)
                  (b := (Code.case s' alts d).size + jweight J₁)
                  (by simp [Code.size]; omega)
                simp only [s]; omega)
              (ih cenv arm ρ J₁ J₂ (by simp [Code.size] at hm; omega)
                hcenv hJ (by simp [Code.size] at hbm; omega) hJb hntA)
          cases hfa : findAlt ci.key alts none with
          | some arm =>
            rw [hfa] at hnt; simp only [Option.map_some] at hnt
            exact hfold arm (by rw [findAlt_split, hfa]) hnt
          | none =>
            rw [hfa] at hnt; simp only [Option.map_none] at hnt
            cases hd : d with
            | some arm =>
              rw [hd] at hnt; simp only [Option.map_some] at hnt
              rw [← hd]
              exact hfold arm (by rw [findAlt_split, hfa, hd]) hnt
            | none =>
              rw [hd] at hnt; simp only [Option.map_none] at hnt
              rw [← hd]
              exact hCaseFallback (by simpa [hd, simpOpt] using hnt)
        · simp only [hnn, Bool.false_eq_true, ↓reduceIte] at hnt
          exact hCaseFallback hnt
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
            rcases evalCall_zero_timeout_or_stuck (run P) g vs with hz | hz
            · exact absurd hz hnt
            · simp only [evalCall, run_fun?] at hz
              cases hf : P.fun? g with
              | none => simp [evalCall, hf]
              | some fd =>
                rw [hf] at hz; simp only [Option.map_some, simpFun_eq] at hz
                by_cases hlen : vs.length = fd.params.length
                · simp [hlen] at hz
                · simp [evalCall, hf, hlen]
          | succ k0 =>
            simp only [evalCall, run_fun?] at hnt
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
                  rcases evalCall_zero_timeout_or_stuck (run P) h vs' with hz | hz
                  · exact absurd hz hnt
                  · simp only [evalCall, run_fun?] at hz
                    cases hf : P.fun? h with
                    | none => simp [evalCall, hf]
                    | some fd =>
                      rw [hf] at hz; simp only [Option.map_some, simpFun_eq] at hz
                      by_cases hlen : vs'.length = fd.params.length
                      · simp [hlen] at hz
                      · simp [evalCall, hf, hlen]
                | succ k0 =>
                  simp only [evalCall, run_fun?] at hnt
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
              simp only [eval, evalRhs_run] at hnt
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
      eval (run P) k ρ J₂ (simpCode P cenv c) ≠ .timeout →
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
    (hnt : evalCall (run P) k g vs ≠ .timeout) :
    evalCall P (clockMap P k) g vs ≠ .timeout := by
  cases k with
  | zero =>
    rcases evalCall_zero_timeout_or_stuck (run P) g vs with hz | hz
    · exact absurd hz hnt
    · simp only [evalCall, run_fun?] at hz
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
    simp only [evalCall, run_fun?] at hnt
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

private theorem run_call_sim (P : Program) (f : FunId) (args : List Val) :
    Sim Eq (clockMap P) (fun k => evalCall P k f args) (fun k => evalCall (run P) k f args) where
  forward k hk := ⟨k, (eval_and_call_forward P k).1 f args hk⟩
  timeout k hto := by
    left
    by_cases hnt : evalCall (run P) k f args = .timeout
    · exact hnt
    · exact absurd hto (evalCall_not_timeout P k f args hnt)

theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq (clockMap P) (firRun P i) (firRun (run P) i) := by
  obtain ⟨r, ns⟩ := i
  show Sim Eq (clockMap P) (firRun P (r, ns)) (firRun (run P) (r, ns))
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
      simp only [simpFun_eq]
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]
        exact run_call_sim P f (litArgs ns)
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
          exact Sim.bindStuck (run_call_sim P f (litArgs (ns.take fd.params.length)))
            fun _ _ _ => rfl

theorem run_retained (P : Program) (i : Nat × List Nat) :
    Sem.Behaviour.Refines Eq (Lang.behaviour P i) (Lang.behaviour (run P) i) :=
  (run_sim P i).refines (Lang.mono P i) (Lang.mono (run P) i)

theorem run_refines (P : Program) : Sem.Refines P (run P) :=
  Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i =>
    ⟨clockMap P, (run_sim P i).mono fun _ _ h => by rw [h]; rfl⟩

end IxCC.Own.Plain.SpecInline
