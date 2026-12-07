import IxCC.Own.Plain.NatDemand
import IxCC.Own.Plain.Proof.Sink

/-! # Simulation proof for `IxCC.Own.Plain.NatDemand`

Proves `Sim Eq id (firRun P i) (firRun (NatDemand.run P) i)` (exact clock preservation, zero
`sorry`, zero new axioms), plus metadata preservation (`run_size`, `run_exports`, `run_ctors`,
`run_known`, `run_retained`, `run_refines`). -/

set_option autoImplicit false

namespace IxCC.Own.Plain.NatDemand

open IxCC.Fir
open IxCC.Sem (Result Sim Forall2 Lang)

/-! ## Metadata preservation -/

theorem run_size (P : Program) : (run P).size = P.size := rfl
theorem run_exports (P : Program) : (run P).exports = P.exports := rfl
theorem run_ctors (P : Program) : (run P).ctors = P.ctors := rfl
theorem run_known (P : Program) : (run P).known = P.known := rfl

private theorem nm_get?_map {α β : Type} (f : α → β) :
    ∀ (m : Src.NatMap α) (k : Nat), (m.map f).get? k = (m.get? k).map f
  | .leaf, _ => rfl
  | .node v z o, k => by
    simp only [Src.NatMap.map, Src.NatMap.get?]
    split
    · rfl
    · split
      · exact nm_get?_map f z (k / 2)
      · exact nm_get?_map f o (k / 2)

theorem run_fun? (P : Program) (f : FunId) :
    (run P).fun? f = (P.fun? f).map transformFun :=
  nm_get?_map transformFun P.funs f

/-! ## `NatMap` and `List` helpers -/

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

private theorem beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hbeq : (a == b) with
  | false => rfl
  | true => exact False.elim (h (beq_iff_eq.mp hbeq))

private theorem foldl_max_ge_init :
    ∀ (xs : List Nat) (acc : Nat), acc ≤ xs.foldl Nat.max acc
  | [], acc => Nat.le_refl acc
  | x :: xs, acc => Nat.le_trans (Nat.le_max_left acc x) (foldl_max_ge_init xs (Nat.max acc x))

private theorem foldl_max_mem :
    ∀ {xs : List Nat} {acc x : Nat}, x ∈ xs → x ≤ xs.foldl Nat.max acc
  | [], _, _, h => nomatch h
  | y :: ys, acc, x, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | htail
    · exact Nat.le_trans (Nat.le_max_right acc x) (foldl_max_ge_init ys (Nat.max acc x))
    · exact foldl_max_mem htail

private theorem foldl_max_param_ge_init :
    ∀ (ps : List (Var × Rep)) (acc : Nat), acc ≤ ps.foldl (fun a p => Nat.max a p.1) acc
  | [], acc => Nat.le_refl acc
  | p :: ps, acc =>
    Nat.le_trans (Nat.le_max_left acc p.1) (foldl_max_param_ge_init ps (Nat.max acc p.1))

private theorem foldl_max_param_mem :
    ∀ {ps : List (Var × Rep)} {acc : Nat} {p : Var × Rep},
      p ∈ ps → p.1 ≤ ps.foldl (fun a q => Nat.max a q.1) acc
  | [], _, _, h => nomatch h
  | q :: qs, acc, p, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | htail
    · exact Nat.le_trans (Nat.le_max_right acc p.1) (foldl_max_param_ge_init qs (Nat.max acc p.1))
    · exact foldl_max_param_mem htail

private theorem freshBase_gt_body (fd : Fun) : maxCodeVar fd.body < freshBase fd :=
  Nat.lt_succ_of_le (Nat.le_max_right _ _)

private theorem freshBase_gt_param (fd : Fun) {p : Var × Rep} (hp : p ∈ fd.params) :
    p.1 < freshBase fd :=
  Nat.lt_succ_of_le (Nat.le_trans (foldl_max_param_mem (acc := 0) hp) (Nat.le_max_left _ _))

private theorem bindAll_get?_not_mem :
    ∀ {ps : List Nat} {vs : List Val} {ρ : Env} {y : Nat},
      y ∉ ps → (bindAll ρ ps vs).get? y = ρ.get? y
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | p :: ps, v :: vs, ρ, y, hnot => by
    simp only [bindAll]
    rw [bindAll_get?_not_mem (fun h => hnot (List.mem_cons_of_mem p h))]
    exact nm_get?_insert_ne (fun h => hnot (h ▸ List.mem_cons_self ..))

private theorem bindAll_get?_distinct :
    ∀ {ps : List Nat} {vs : List Val} {ρ : Env} {i p : Nat},
      allDistinct ps = true →
      vs.length = ps.length →
      ps[i]? = some p →
      (bindAll ρ ps vs).get? p = vs[i]?
  | [], _, _, _, _, _, _, hpi => by simp at hpi
  | _ :: _, [], _, _, _, _, hlen, _ => by simp at hlen
  | q :: qs, v :: vs, ρ, 0, p, hd, _, hpi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hpi
    subst hpi
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hd
    have hnot : q ∉ qs := fun hm => by
      have := List.contains_iff_mem.mpr hm; rw [this] at hd; cases hd.1
    simp only [bindAll, List.getElem?_cons_zero]
    rw [bindAll_get?_not_mem hnot, nm_get?_insert_self]
  | q :: qs, v :: vs, ρ, i + 1, p, hd, hlen, hpi => by
    simp only [allDistinct, Bool.and_eq_true] at hd
    simp only [List.getElem?_cons_succ] at hpi ⊢
    exact bindAll_get?_distinct hd.2 (by simpa using hlen) hpi

private theorem bindAll_agree_lt (base : Nat) :
    ∀ {ps : List Nat} {vs : List Val} {ρ₁ ρ₂ : Env},
      (∀ y < base, ρ₁.get? y = ρ₂.get? y) →
      ∀ y < base, (bindAll ρ₁ ps vs).get? y = (bindAll ρ₂ ps vs).get? y
  | [], _, _, _, hag, y, hy => hag y hy
  | _ :: _, [], _, _, hag, y, hy => hag y hy
  | p :: ps, v :: vs, ρ₁, ρ₂, hag, y, hy => by
    simp only [bindAll]
    apply bindAll_agree_lt base _ y hy
    intro z hz
    by_cases hzp : z = p
    · subst hzp; rw [nm_get?_insert_self, nm_get?_insert_self]
    · rw [nm_get?_insert_ne hzp, nm_get?_insert_ne hzp]; exact hag z hz

private theorem arg_eval_agree_lt {base : Nat} {ρ₁ ρ₂ : Env}
    (hag : ∀ y < base, ρ₁.get? y = ρ₂.get? y) {a : Arg} (hmax : maxArgVar a < base) :
    a.eval ρ₁ = a.eval ρ₂ := by
  cases a with
  | lit _ | erased => rfl
  | var x => exact hag x hmax

private theorem evalArgs_agree_lt {base : Nat} {ρ₁ ρ₂ : Env}
    (hag : ∀ y < base, ρ₁.get? y = ρ₂.get? y) :
    ∀ {as : List Arg}, maxArgsVar as < base → evalArgs ρ₁ as = evalArgs ρ₂ as
  | [], _ => rfl
  | a :: rest, hmax => by
    simp only [maxArgsVar] at hmax
    simp only [evalArgs,
      arg_eval_agree_lt hag (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmax),
      evalArgs_agree_lt hag (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmax)]

private theorem evalRhs_run_agree_lt {P : Program} {base : Nat} {ρ₁ ρ₂ : Env}
    (hag : ∀ y < base, ρ₁.get? y = ρ₂.get? y) {r : Rhs} (hmax : maxRhsVar r < base) :
    evalRhs P ρ₁ r = evalRhs (run P) ρ₂ r := by
  cases r with
  | arg a => simp only [evalRhs, arg_eval_agree_lt hag hmax]
  | ctor ci as => simp only [evalRhs, evalArgs_agree_lt hag hmax]
  | proj x ck i => simp only [evalRhs, run_known, hag x hmax]
  | prim op as =>
    simp only [evalRhs, evalArgs_agree_lt hag hmax]
    cases evalArgs ρ₂ as with
    | none => rfl
    | some vs =>
      simp only [primResult, boolVal, Program.ctorInfo?, run_ctors, run_known]
  | call _ _ => rfl

private theorem wrapNatGuards_ge :
    ∀ (ps : List Var) (ms : List Bool) (origBody body' : Code) (nv : Nat),
      nv ≤ (wrapNatGuards ps ms origBody body' nv).2
  | [], _, _, _, nv => Nat.le_refl nv
  | _ :: _, [], _, _, nv => Nat.le_refl nv
  | p :: ps, m :: ms, origBody, body', nv => by
    simp only [wrapNatGuards]
    have ih := wrapNatGuards_ge ps ms origBody body' nv
    split <;> omega

private theorem insertGuards_ge :
    ∀ (J : Src.NatMap (List Bool)) (nv : Nat) (c : Code),
      nv ≤ (insertGuards J nv c).2
  | J, nv, .bind x r body => by
    simp only [insertGuards]
    have ih := insertGuards_ge J nv body
    split <;> omega
  | J, nv, .jp j ps rec b body => by
    simp only [insertGuards]
    have h1 := insertGuards_ge (if rec then J.erase j else J) nv b
    split
    · have h2 := wrapNatGuards_ge ps (ps.map fun p => demandsNat J p b) b
        (insertGuards (if rec then J.erase j else J) nv b).1
        (insertGuards (if rec then J.erase j else J) nv b).2
      have h3 := insertGuards_ge (J.insert j (ps.map fun p => demandsNat J p b))
        (wrapNatGuards ps (ps.map fun p => demandsNat J p b) b
          (insertGuards (if rec then J.erase j else J) nv b).1
          (insertGuards (if rec then J.erase j else J) nv b).2).2 body
      omega
    · have h2 := insertGuards_ge (J.erase j)
        (insertGuards (if rec then J.erase j else J) nv b).2 body
      omega
  | J, nv, .case s alts d => by
    simp only [insertGuards]
    have h1 := insertGuardsAlts_ge J nv alts
    have h2 := insertGuardsOpt_ge J (insertGuardsAlts J nv alts).2 d
    omega
  | _, nv, .jmp _ _ | _, nv, .ret _ | _, nv, .tcall _ _ | _, nv, .trap => Nat.le_refl nv
where
  insertGuardsAlts_ge : ∀ (J : Src.NatMap (List Bool)) (nv : Nat) (alts : List Alt),
      nv ≤ (insertGuardsAlts J nv alts).2
    | _, nv, [] => Nat.le_refl nv
    | J, nv, .mk _ b :: rest => by
      simp only [insertGuardsAlts]
      have h1 := insertGuards_ge J nv b
      have h2 := insertGuardsAlts_ge J (insertGuards J nv b).2 rest
      omega
  insertGuardsOpt_ge : ∀ (J : Src.NatMap (List Bool)) (nv : Nat) (d : Option Code),
      nv ≤ (insertGuardsOpt J nv d).2
    | _, nv, none => Nat.le_refl nv
    | J, nv, some c => by
      simp only [insertGuardsOpt]
      exact insertGuards_ge J nv c

/-! ## `demandsNat_stuck` -/

private theorem evalArgs_has_mem {ρ : Env} {x : Nat} :
    ∀ {as : List Arg} {vs : List Val},
      argsHas x as = true → evalArgs ρ as = some vs →
      ∃ v ∈ vs, ρ.get? x = some v
  | [], _, h, _ => by simp [argsHas] at h
  | a :: rest, vs, h, hev => by
    simp only [evalArgs] at hev
    cases ha : Arg.eval ρ a with
    | none => simp [ha] at hev
    | some v =>
      cases hr : evalArgs ρ rest with
      | none => simp [ha, hr] at hev
      | some vrest =>
        simp only [ha, hr, Option.some.injEq] at hev
        subst hev
        simp only [argsHas, Bool.or_eq_true] at h
        rcases h with h1 | h2
        · cases a with
          | lit _ | erased => simp [argHas] at h1
          | var y =>
            simp only [argHas, beq_iff_eq] at h1
            subst h1
            exact ⟨v, List.mem_cons_self .., ha⟩
        · obtain ⟨w, hw, hget⟩ := evalArgs_has_mem h2 hr
          exact ⟨w, List.mem_cons_of_mem v hw, hget⟩

private theorem natArgs_none_of_mem_not_nat :
    ∀ {vs : List Val} {v : Val},
      v ∈ vs → (∀ n, v ≠ .lit (.nat n)) → natArgs vs = none
  | [], _, hm, _ => nomatch hm
  | w :: ws, v, hm, hnn => by
    rcases List.mem_cons.mp hm with rfl | htail
    · cases v with
      | lit l =>
        cases l with
        | nat n => exact False.elim (hnn n rfl)
        | str _ => rfl
      | ctor _ _ | erased => rfl
    · have ih := natArgs_none_of_mem_not_nat htail hnn
      cases w with
      | lit l =>
        cases l with
        | nat n => simp [natArgs, ih]
        | str _ => rfl
      | ctor _ _ | erased => rfl

private theorem evalRhs_scalar_stuck {P : Program} {ρ : Env} {x : Nat} {op : Lam.Prim}
    {as : List Arg} (hnotArr : op.isArr = false) (hhas : argsHas x as = true)
    (hnn : ∀ n, ρ.get? x ≠ some (.lit (.nat n))) :
    evalRhs P ρ (.prim op as) = .stuck := by
  simp only [evalRhs]
  cases hev : evalArgs ρ as with
  | none => rfl
  | some vs =>
    obtain ⟨v, hvMem, hvGet⟩ := evalArgs_has_mem hhas hev
    have hna : natArgs vs = none := natArgs_none_of_mem_not_nat hvMem fun n heq =>
      hnn n (hvGet.trans (congrArg some heq))
    simp only [primResult, hna]
    exact arrResult_of_not_arr hnotArr vs

private theorem evalRhs_pureNoTrap {P : Program} {ρ : Env} {r : Rhs}
    (hp : rhsPureNoTrap r = true) :
    evalRhs P ρ r = .stuck ∨ ∃ v, evalRhs P ρ r = .ok v := by
  cases r with
  | arg a =>
    simp only [evalRhs]
    cases Arg.eval ρ a with
    | none => exact .inl rfl
    | some v => exact .inr ⟨v, rfl⟩
  | ctor ci as =>
    simp only [evalRhs]
    cases evalArgs ρ as with
    | none => exact .inl rfl
    | some vs =>
      by_cases hlen : vs.length = ci.arity
      · exact .inr ⟨.ctor ci vs, by simp [hlen]⟩
      · exact .inl (by simp [hlen])
  | proj y ck i =>
    simp only [evalRhs]
    cases ρ.get? y with
    | none => exact .inl rfl
    | some v =>
      dsimp only
      cases v.asCtor P.known with
      | none => exact .inl rfl
      | some p =>
        dsimp only
        by_cases hk : p.1 = ck
        · simp only [hk, ↓reduceIte]
          cases hpi : p.2[i]? with
          | none => exact .inl (by simp [hpi, Result.ofOption])
          | some w => exact .inr ⟨w, by simp [hpi, Result.ofOption]⟩
        · simp only [hk, ↓reduceIte]; exact .inl (by simp [Result.ofOption])
  | prim op as =>
    simp only [evalRhs]
    cases evalArgs ρ as with
    | none => exact .inl rfl
    | some vs =>
      simp only [rhsPureNoTrap, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hp
      rcases hp with hnotArr | rfl
      · simp only [primResult]
        cases natArgs vs with
        | none => exact .inl (arrResult_of_not_arr hnotArr vs)
        | some ns =>
          dsimp only
          cases op.sem ns with
          | none => exact .inl (arrResult_of_not_arr hnotArr vs)
          | some sr =>
            cases sr with
            | nat n => exact .inr ⟨.lit (.nat n), rfl⟩
            | bool b =>
              cases hbv : boolVal P b with
              | none => exact .inl (by simp [hbv, Result.ofOption])
              | some bv => exact .inr ⟨bv, by simp [hbv, Result.ofOption]⟩
      · simp only [primResult, Lam.Prim.sem]
        have hsz : arrResult (listCtors P.ctors P.known) (.arr .size) vs = .stuck ∨
            ∃ v, arrResult (listCtors P.ctors P.known) (.arr .size) vs = .ok v := by
          simp only [arrResult, Src.ArrOp.eval]
          cases vs with
          | cons a rest =>
            cases rest with
            | nil =>
              cases h : (modelOf (listCtors P.ctors P.known)).asArr a with
              | none => exact .inl (by simp [h])
              | some xs => exact .inr ⟨(modelOf (listCtors P.ctors P.known)).nat xs.length, by simp [h]⟩
            | cons _ _ => exact .inl rfl
          | nil => exact .inl rfl
        cases natArgs vs <;> exact hsz
  | call _ _ => simp [rhsPureNoTrap] at hp

private theorem maskArgHas_witness {x : Nat} :
    ∀ {mask : List Bool} {as : List Arg},
      maskArgHas x mask as = true →
      ∃ i : Nat, mask[i]? = some true ∧ as[i]? = some (Arg.var x)
  | [], _, h => by simp [maskArgHas] at h
  | _ :: _, [], h => by simp [maskArgHas] at h
  | false :: ms, _ :: as, h => by
    simp only [maskArgHas] at h
    obtain ⟨i, hm, ha⟩ := maskArgHas_witness h
    exact ⟨i + 1, hm, ha⟩
  | true :: ms, .lit _ :: as, h => by
    simp only [maskArgHas] at h
    obtain ⟨i, hm, ha⟩ := maskArgHas_witness h
    exact ⟨i + 1, hm, ha⟩
  | true :: ms, .erased :: as, h => by
    simp only [maskArgHas] at h
    obtain ⟨i, hm, ha⟩ := maskArgHas_witness h
    exact ⟨i + 1, hm, ha⟩
  | true :: ms, .var y :: as, h => by
    simp only [maskArgHas, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | htail
    · exact ⟨0, rfl, rfl⟩
    · obtain ⟨i, hm, ha⟩ := maskArgHas_witness htail
      exact ⟨i + 1, hm, ha⟩

private theorem evalArgs_getElem? {ρ : Env} :
    ∀ {as : List Arg} {vs : List Val} {i : Nat} {x : Nat},
      evalArgs ρ as = some vs → as[i]? = some (.var x) → vs[i]? = ρ.get? x
  | [], _, _, _, _, ha => by simp at ha
  | a :: rest, vs, i, x, hev, ha => by
    simp only [evalArgs] at hev
    cases h1 : Arg.eval ρ a with
    | none => simp [h1] at hev
    | some v =>
      cases h2 : evalArgs ρ rest with
      | none => simp [h1, h2] at hev
      | some vrest =>
        simp only [h1, h2, Option.some.injEq] at hev
        subst hev
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
          subst ha
          simpa [Arg.eval] using h1.symm
        | succ i' =>
          simp only [List.getElem?_cons_succ] at ha ⊢
          exact evalArgs_getElem? h2 ha

/-- Semantic invariant on the static join-demand map `JM` relative to runtime join stack `J`. -/
private abbrev DemandJOk (P : Program) (k : Nat) (JM : Src.NatMap (List Bool)) (J : List JEntry) : Prop :=
  ∀ j mask, JM.get? j = some mask →
    ∀ e rest, lookupJ j J = some (e, rest) →
      e.charged = false ∧ e.params.length = mask.length ∧
      ∀ (i : Nat) p vs, e.params[i]? = some p → mask[i]? = some true → vs.length = e.params.length →
        (∀ n, vs[i]? ≠ some (Val.lit (.nat n))) →
        eval P k (bindAll e.env e.params vs) (e.after rest) e.body = .stuck

private abbrev DemandJOkAll (P : Program) (JM : Src.NatMap (List Bool)) (J : List JEntry) : Prop :=
  ∀ k, DemandJOk P k JM J

private theorem isArr_false_of_demandsTagged {op : Lam.Prim} (h : demandsTagged op = true) :
    op.isArr = false := by
  cases op <;> simp_all [demandsTagged, Lam.Prim.isArr]

private theorem demandsNat_stuck (P : Program) (k : Nat) :
    ∀ (m : Nat) (c : Code) (JM : Src.NatMap (List Bool)) (x : Nat) (ρ : Env) (J : List JEntry),
      c.size + jweight J ≤ m →
      DemandJOk P k JM J →
      demandsNat JM x c = true →
      (∀ n, ρ.get? x ≠ some (.lit (.nat n))) →
      eval P k ρ J c = .stuck := by
  intro m; induction m with
  | zero => intro c _ _ _ J hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c JM x ρ J hm hJM hdem hnn
    cases c with
    | bind y r body =>
      cases r with
      | prim op as =>
        simp only [demandsNat] at hdem
        by_cases hsc : (demandsTagged op && argsHas x as) = true
        · simp only [Bool.and_eq_true] at hsc
          simp only [eval]
          rw [evalRhs_scalar_stuck (isArr_false_of_demandsTagged hsc.1) hsc.2 hnn]
        · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hdem
          split at hdem
          · next hcond =>
            simp only [Bool.and_eq_true, bne_iff_ne] at hcond
            simp only [eval]
            rcases evalRhs_pureNoTrap (P := P) (ρ := ρ) hcond.2 with hst | ⟨v, hok⟩
            · rw [hst]
            · rw [hok]; dsimp only
              exact ih body JM x (ρ.insert y v) J (by simp [Code.size] at hm; omega) hJM hdem
                (fun n => by rw [nm_get?_insert_ne (Ne.symm hcond.1)]; exact hnn n)
          · cases hdem
      | call _ _ =>
        simp only [demandsNat, rhsPureNoTrap, Bool.and_false] at hdem; cases hdem
      | arg a =>
        simp only [demandsNat] at hdem
        split at hdem
        · next hcond =>
          simp only [Bool.and_eq_true, bne_iff_ne] at hcond
          simp only [eval]
          rcases evalRhs_pureNoTrap (P := P) (ρ := ρ) hcond.2 with hst | ⟨v, hok⟩
          · rw [hst]
          · rw [hok]; dsimp only
            exact ih body JM x (ρ.insert y v) J (by simp [Code.size] at hm; omega) hJM hdem
              (fun n => by rw [nm_get?_insert_ne (Ne.symm hcond.1)]; exact hnn n)
        · cases hdem
      | ctor ci as =>
        simp only [demandsNat] at hdem
        split at hdem
        · next hcond =>
          simp only [Bool.and_eq_true, bne_iff_ne] at hcond
          simp only [eval]
          rcases evalRhs_pureNoTrap (P := P) (ρ := ρ) hcond.2 with hst | ⟨v, hok⟩
          · rw [hst]
          · rw [hok]; dsimp only
            exact ih body JM x (ρ.insert y v) J (by simp [Code.size] at hm; omega) hJM hdem
              (fun n => by rw [nm_get?_insert_ne (Ne.symm hcond.1)]; exact hnn n)
        · cases hdem
      | proj z ck i =>
        simp only [demandsNat] at hdem
        split at hdem
        · next hcond =>
          simp only [Bool.and_eq_true, bne_iff_ne] at hcond
          simp only [eval]
          rcases evalRhs_pureNoTrap (P := P) (ρ := ρ) hcond.2 with hst | ⟨v, hok⟩
          · rw [hst]
          · rw [hok]; dsimp only
            exact ih body JM x (ρ.insert y v) J (by simp [Code.size] at hm; omega) hJM hdem
              (fun n => by rw [nm_get?_insert_ne (Ne.symm hcond.1)]; exact hnn n)
        · cases hdem
    | jp j ps rec b body =>
      simp only [demandsNat] at hdem
      simp only [eval]
      let e : JEntry := { id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec }
      by_cases hnr : (!rec && allDistinct ps) = true
      · simp only [hnr, ↓reduceIte] at hdem
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnr
        obtain ⟨hrec, hdist⟩ := hnr
        let mask := ps.map (fun p => demandsNat JM p b)
        have hJM' : DemandJOk P k (JM.insert j mask) (e :: J) := by
          intro j' mask' hget e' rest' hlu
          by_cases hjeq : j' = j
          · subst hjeq
            rw [nm_get?_insert_self] at hget
            cases hget
            simp only [lookupJ, e, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlu
            obtain ⟨rfl, rfl⟩ := hlu
            refine ⟨rfl, by simp [mask], ?_⟩
            intro i p vs hpi hmi hlen hvs
            simp only [JEntry.after, hrec, ↓reduceIte]
            have hdemP : demandsNat JM p b = true := by
              simp only [mask, List.getElem?_map, hpi, Option.map_some, Option.some.injEq] at hmi
              exact hmi
            have hgetP : (bindAll ρ ps vs).get? p = vs[i]? :=
              bindAll_get?_distinct hdist hlen hpi
            exact ih b JM p (bindAll ρ ps vs) J
              (by simp [Code.size] at hm; omega) hJM hdemP (fun n => by rw [hgetP]; exact hvs n)
          · rw [nm_get?_insert_ne hjeq] at hget
            simp only [lookupJ, e, Ne.symm hjeq, ↓reduceIte] at hlu
            exact hJM j' mask' hget e' rest' hlu
        exact ih body (JM.insert j mask) x ρ (e :: J)
          (by simp [Code.size, jweight, JEntry.weight, e] at hm ⊢; omega) hJM' hdem hnn
      · simp only [hnr, Bool.false_eq_true, ↓reduceIte] at hdem
        have hJM' : DemandJOk P k (JM.erase j) (e :: J) := by
          intro j' mask' hget e' rest' hlu
          by_cases hjeq : j' = j
          · subst hjeq; rw [nm_get?_erase_self] at hget; cases hget
          · rw [nm_get?_erase_ne hjeq] at hget
            simp only [lookupJ, e, Ne.symm hjeq, ↓reduceIte] at hlu
            exact hJM j' mask' hget e' rest' hlu
        exact ih body (JM.erase j) x ρ (e :: J)
          (by simp [Code.size, jweight, JEntry.weight, e] at hm ⊢; omega) hJM' hdem hnn
    | jmp j as =>
      simp only [demandsNat] at hdem
      cases hget : JM.get? j with
      | none => simp [hget] at hdem
      | some mask =>
        rw [hget] at hdem
        obtain ⟨i, hmi, hai⟩ := maskArgHas_witness hdem
        simp only [eval]
        cases hlu : lookupJ j J with
        | none => rfl
        | some er =>
          obtain ⟨e, rest⟩ := er
          obtain ⟨hch, hmlen, hbody⟩ := hJM j mask hget e rest hlu
          cases hev : evalArgs ρ as with
          | none => rfl
          | some vs =>
            dsimp only
            by_cases hlen : vs.length = e.params.length
            · simp only [hlen, ↓reduceIte, hch]
              have hi_lt : i < e.params.length := by
                have : i < mask.length := by
                  by_cases hlt : i < mask.length
                  · exact hlt
                  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hmi; cases hmi
                omega
              have hpi : e.params[i]? = some e.params[i] := List.getElem?_eq_getElem hi_lt
              have hvsi : vs[i]? = ρ.get? x := evalArgs_getElem? hev hai
              exact hbody i e.params[i] vs hpi hmi hlen (fun n => by rw [hvsi]; exact hnn n)
            · simp only [hlen, ↓reduceIte]
    | case s alts d =>
      simp only [demandsNat, Bool.and_eq_true] at hdem
      simp only [eval]
      cases ρ.get? s with
      | none => rfl
      | some v =>
        dsimp only
        cases v.asCtor P.known with
        | none => rfl
        | some kv =>
          obtain ⟨key, _⟩ := kv
          dsimp only
          have hAlts : ∀ (as' : List Alt),
              demandsNatAlts JM x as' = true →
              Code.altsSize as' + Code.optSize d + jweight J ≤ m →
              evalAlts P k ρ J key as' d = .stuck := by
            intro as'; induction as' with
            | nil =>
              intro _ hsz
              cases d with
              | none => simp only [evalAlts]
              | some dc =>
                simp only [evalAlts]
                exact ih dc JM x ρ J (by simp [Code.optSize] at hsz; omega) hJM hdem.2 hnn
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro ha hsz
                simp only [demandsNatAlts, Bool.and_eq_true] at ha
                simp only [evalAlts]
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte]
                  exact ih ab JM x ρ J (by simp [Code.altsSize] at hsz; omega) hJM ha.1 hnn
                · simp only [hkeq, ↓reduceIte]
                  exact ihA ha.2 (by simp [Code.altsSize] at hsz; omega)
          exact hAlts alts hdem.1 (by simp [Code.size] at hm; omega)
    | ret _ | tcall _ _ | trap => simp [demandsNat] at hdem

/-! ## Simulation proof for `insertGuards` -/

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

private theorem eval_natLor_zero (P : Program) (k : Nat) (ρ : Env) (J : List JEntry)
    (nv x n : Nat) (body : Code) (hx : ρ.get? x = some (.lit (.nat n))) :
    eval P k ρ J (.bind nv (.prim .natLor [.var x, .lit (.nat 0)]) body) =
      eval P k (ρ.insert nv (.lit (.nat n))) J body := by
  simp only [eval, evalRhs, evalArgs, Arg.eval, hx, primResult, natArgs, Option.map_some,
    Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Nat.or_zero]

/-- Join-stack relation parameterized by the exact `J₁` tail at the join's definition site. -/
private inductive GuardJStack (P : Program) (base : Nat) : List JEntry → List JEntry → Prop where
  | nil : GuardJStack P base [] []
  | cons {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
      (hid : e₁.id = e₂.id)
      (hch : e₁.charged = e₂.charged)
      (hps : e₁.params = e₂.params)
      (hrec : e₁.isRec = e₂.isRec)
      (hmaxP : ∀ p ∈ e₁.params, p < base)
      (hmax : maxCodeVar e₁.body < base)
      (henv : ∀ y < base, e₁.env.get? y = e₂.env.get? y)
      (JM : Src.NatMap (List Bool))
      (nv : Nat)
      (hnv : base ≤ nv)
      (hJM : DemandJOkAll P (if e₁.isRec then JM.erase e₁.id else JM) (e₁.after r₁))
      (hbody :
        (e₁.isRec = false ∧ allDistinct e₁.params = true ∧
          DemandJOkAll P JM r₁ ∧
          e₂.body = (wrapNatGuards e₁.params (e₁.params.map fun p => demandsNat JM p e₁.body)
            e₁.body (insertGuards JM nv e₁.body).1 (insertGuards JM nv e₁.body).2).1) ∨
        e₂.body = (insertGuards (if e₁.isRec then JM.erase e₁.id else JM) nv e₁.body).1)
      (hrest : GuardJStack P base r₁ r₂) :
      GuardJStack P base (e₁ :: r₁) (e₂ :: r₂)

private theorem guardJStack_after {P : Program} {base : Nat}
    {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (hid : e₁.id = e₂.id) (hps : e₁.params = e₂.params) (hrec : e₁.isRec = e₂.isRec)
    (hmaxP : ∀ p ∈ e₁.params, p < base) (hmax : maxCodeVar e₁.body < base)
    (henv : ∀ y < base, e₁.env.get? y = e₂.env.get? y)
    (JM : Src.NatMap (List Bool)) (nv : Nat) (hnv : base ≤ nv)
    (hJM : DemandJOkAll P (if e₁.isRec then JM.erase e₁.id else JM) (e₁.after r₁))
    (hbody :
      (e₁.isRec = false ∧ allDistinct e₁.params = true ∧
        DemandJOkAll P JM r₁ ∧
        e₂.body = (wrapNatGuards e₁.params (e₁.params.map fun p => demandsNat JM p e₁.body)
          e₁.body (insertGuards JM nv e₁.body).1 (insertGuards JM nv e₁.body).2).1) ∨
      e₂.body = (insertGuards (if e₁.isRec then JM.erase e₁.id else JM) nv e₁.body).1)
    (hrest : GuardJStack P base r₁ r₂) :
    GuardJStack P base (e₁.after r₁) (e₂.after r₂) := by
  cases hr1 : e₁.isRec with
  | false =>
    have hr2 : e₂.isRec = false := hrec.symm.trans hr1
    simp only [JEntry.after, hr1, hr2, ↓reduceIte]
    exact hrest
  | true =>
    have hr2 : e₂.isRec = true := hrec.symm.trans hr1
    simp only [JEntry.after, hr1, hr2]
    have hJM' : DemandJOkAll P (if true then JM.erase e₁.id else JM)
        ({ e₁ with charged := true, isRec := true }.after r₁) := by
      intro k j' mask' hget e' rest' hlu
      have h1 := hJM k j' mask' (by simpa [hr1] using hget) e' rest'
      simp only [JEntry.after, hr1] at h1 hlu ⊢
      by_cases hjeq : j' = e₁.id
      · subst hjeq; simp only [↓reduceIte, nm_get?_erase_self] at hget; cases hget
      · simp only [lookupJ, beq_false_of_ne (Ne.symm hjeq), Bool.false_eq_true, ↓reduceIte] at h1 hlu
        exact h1 hlu
    exact .cons hid rfl hps rfl hmaxP hmax henv JM nv hnv hJM'
      (by rcases hbody with ⟨hfalse, _⟩ | hplain
          · rw [hr1] at hfalse; cases hfalse
          · exact .inr (by simpa [hr1] using hplain)) hrest

private theorem eval_wrapNatGuards (P : Program) (base k : Nat) (J₁ J₂ : List JEntry)
    (JM : Src.NatMap (List Bool)) (hJM : DemandJOk P k JM J₁)
    (origBody body' : Code) :
    ∀ (ps : List Var) (ms : List Bool) (nv : Nat) (ρ₁ ρ₂ : Env),
      base ≤ nv →
      (∀ y < base, ρ₁.get? y = ρ₂.get? y) →
      (∀ (i : Nat) p, ps[i]? = some p → p < base) →
      (∀ (i : Nat) p, ps[i]? = some p → ms[i]? = some true → demandsNat JM p origBody = true) →
      (∀ ρ₂', (∀ y < base, ρ₁.get? y = ρ₂'.get? y) →
        Result.Refines Eq (eval P k ρ₁ J₁ origBody) (eval (run P) k ρ₂' J₂ body')) →
      Result.Refines Eq (eval P k ρ₁ J₁ origBody)
        (eval (run P) k ρ₂ J₂ (wrapNatGuards ps ms origBody body' nv).1)
  | [], _, nv, ρ₁, ρ₂, _, hag, _, _, hinner => hinner ρ₂ hag
  | _ :: _, [], nv, ρ₁, ρ₂, _, hag, _, _, hinner => hinner ρ₂ hag
  | p :: ps, m :: ms, nv, ρ₁, ρ₂, hnv, hag, hps, hms, hinner => by
    simp only [wrapNatGuards]
    have hge := wrapNatGuards_ge ps ms origBody body' nv
    have hsub : ∀ ρ₂', (∀ y < base, ρ₁.get? y = ρ₂'.get? y) →
        Result.Refines Eq (eval P k ρ₁ J₁ origBody)
          (eval (run P) k ρ₂' J₂ (wrapNatGuards ps ms origBody body' nv).1) :=
      fun ρ₂' hag' => eval_wrapNatGuards P base k J₁ J₂ JM hJM origBody body' ps ms nv ρ₁ ρ₂'
        hnv hag' (fun i q hq => hps (i + 1) q hq) (fun i q hq hmq => hms (i + 1) q hq hmq) hinner
    by_cases hcond : (m && !alreadyScalarUse p origBody) = true
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true] at hcond
      have hp_lt : p < base := hps 0 p rfl
      have hdem : demandsNat JM p origBody = true := hms 0 p rfl (by simp [hcond.1])
      cases hpv : ρ₁.get? p with
      | none =>
        rw [demandsNat_stuck P k (origBody.size + jweight J₁) origBody JM p ρ₁ J₁
          (Nat.le_refl _) hJM hdem (fun n => by rw [hpv]; intro h; cases h)]
        exact .stuck
      | some v =>
        cases v with
        | lit l =>
          cases l with
          | nat n =>
            have hp2 : ρ₂.get? p = some (.lit (.nat n)) := (hag p hp_lt).symm.trans hpv
            rw [eval_natLor_zero (run P) k ρ₂ J₂ _ p n _ hp2]
            apply hsub
            intro y hy
            have hne : y ≠ (wrapNatGuards ps ms origBody body' nv).2 := by omega
            rw [nm_get?_insert_ne hne]; exact hag y hy
          | str s =>
            rw [demandsNat_stuck P k (origBody.size + jweight J₁) origBody JM p ρ₁ J₁
              (Nat.le_refl _) hJM hdem (fun n => by rw [hpv]; intro h; cases h)]
            exact .stuck
        | ctor _ _ | erased =>
          rw [demandsNat_stuck P k (origBody.size + jweight J₁) origBody JM p ρ₁ J₁
            (Nat.le_refl _) hJM hdem (fun n => by rw [hpv]; intro h; cases h)]
          exact .stuck
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact hsub ρ₂ hag

private theorem eval_insertGuards_step (P : Program) (k : Nat)
    (hCall : ∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (run P) k g vs))
    (hSmall : ∀ k0, k = k0 + 1 →
      ∀ (base nv : Nat) (JM : Src.NatMap (List Bool)) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry) (c : Code),
      maxCodeVar c < base →
      base ≤ nv →
      (∀ y < base, ρ₁.get? y = ρ₂.get? y) →
      DemandJOkAll P JM J₁ →
      GuardJStack P base J₁ J₂ →
      Result.Refines Eq (eval P k0 ρ₁ J₁ c)
        (eval (run P) k0 ρ₂ J₂ (insertGuards JM nv c).1)) :
    ∀ (m : Nat) (base nv : Nat) (JM : Src.NatMap (List Bool))
      (c : Code) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      maxCodeVar c < base →
      base ≤ nv →
      (∀ y < base, ρ₁.get? y = ρ₂.get? y) →
      DemandJOkAll P JM J₁ →
      GuardJStack P base J₁ J₂ →
      Result.Refines Eq (eval P k ρ₁ J₁ c)
        (eval (run P) k ρ₂ J₂ (insertGuards JM nv c).1) := by
  intro m; induction m with
  | zero => intro _ _ _ c _ _ J₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro base nv JM c ρ₁ ρ₂ J₁ J₂ hm hmax hnv hag hJM hJ
    cases c with
    | bind x r body =>
      simp only [maxCodeVar] at hmax
      have hx_lt : x < base := (Nat.max_lt.mp hmax).1
      have hr_lt : maxRhsVar r < base := (Nat.max_lt.mp (Nat.max_lt.mp hmax).2).1
      have hb_lt : maxCodeVar body < base := (Nat.max_lt.mp (Nat.max_lt.mp hmax).2).2
      cases r with
      | call g as =>
        simp only [insertGuards, rhsIsBorrowFor, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        simp only [eval]
        rw [evalArgs_agree_lt hag hr_lt]
        cases evalArgs ρ₂ as with
        | none => exact .stuck
        | some vs =>
          apply refines_match (hCall g vs)
          intro v _ _
          apply ih base nv JM body (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
            (by simp [Code.size] at hm; omega) hb_lt hnv _ hJM hJ
          intro y hy
          by_cases hyx : y = x
          · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
          · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]; exact hag y hy
      | arg a =>
        simp only [insertGuards, rhsIsBorrowFor, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        simp only [eval]
        rw [evalRhs_run_agree_lt hag hr_lt]
        apply refines_match (Result.Refines.refl (fun _ => rfl))
        intro v _ _
        apply ih base nv JM body (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
          (by simp [Code.size] at hm; omega) hb_lt hnv _ hJM hJ
        intro y hy
        by_cases hyx : y = x
        · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
        · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]; exact hag y hy
      | ctor ci as =>
        simp only [insertGuards, rhsIsBorrowFor, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        simp only [eval]
        rw [evalRhs_run_agree_lt hag hr_lt]
        apply refines_match (Result.Refines.refl (fun _ => rfl))
        intro v _ _
        apply ih base nv JM body (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
          (by simp [Code.size] at hm; omega) hb_lt hnv _ hJM hJ
        intro y hy
        by_cases hyx : y = x
        · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
        · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]; exact hag y hy
      | proj z ck i =>
        simp only [insertGuards]
        by_cases hins : (rhsIsBorrowFor (.proj z ck i) body && !alreadyScalarUse x body && demandsNat JM x body) = true
        · simp only [hins, ↓reduceIte]
          simp only [Bool.and_eq_true] at hins
          have hdem := hins.2
          have hge := insertGuards_ge JM nv body
          simp only [eval]
          rw [evalRhs_run_agree_lt hag hr_lt]
          apply refines_match (Result.Refines.refl (fun _ => rfl))
          intro v _ _
          cases v with
          | lit l =>
            cases l with
            | nat n =>
              simp only [evalRhs, evalArgs, Arg.eval, nm_get?_insert_self, primResult, natArgs,
                Option.map_some, Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Nat.or_zero]
              apply ih base nv JM body (ρ₁.insert x (.lit (.nat n)))
                ((ρ₂.insert x (.lit (.nat n))).insert (insertGuards JM nv body).2 (.lit (.nat n)))
                J₁ J₂ (by simp [Code.size] at hm; omega) hb_lt hnv _ hJM hJ
              intro y hy
              have hne : y ≠ (insertGuards JM nv body).2 := by omega
              rw [nm_get?_insert_ne hne]
              by_cases hyx : y = x
              · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
              · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]; exact hag y hy
            | str s =>
              rw [demandsNat_stuck P k (body.size + jweight J₁) body JM x (ρ₁.insert x (.lit (.str s))) J₁
                (Nat.le_refl _) (hJM k) hdem (fun n => by rw [nm_get?_insert_self]; intro h; cases h)]
              exact .stuck
          | ctor _ _ | erased =>
            rw [demandsNat_stuck P k (body.size + jweight J₁) body JM x (ρ₁.insert x _) J₁
              (Nat.le_refl _) (hJM k) hdem (fun n => by rw [nm_get?_insert_self]; intro h; cases h)]
            exact .stuck
        · simp only [hins, Bool.false_eq_true, ↓reduceIte]
          simp only [eval]
          rw [evalRhs_run_agree_lt hag hr_lt]
          apply refines_match (Result.Refines.refl (fun _ => rfl))
          intro v _ _
          apply ih base nv JM body (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
            (by simp [Code.size] at hm; omega) hb_lt hnv _ hJM hJ
          intro y hy
          by_cases hyx : y = x
          · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
          · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]; exact hag y hy
      | prim op as =>
        simp only [insertGuards]
        by_cases hins : (rhsIsBorrowFor (.prim op as) body && !alreadyScalarUse x body && demandsNat JM x body) = true
        · simp only [hins, ↓reduceIte]
          simp only [Bool.and_eq_true] at hins
          have hdem := hins.2
          have hge := insertGuards_ge JM nv body
          simp only [eval]
          rw [evalRhs_run_agree_lt hag hr_lt]
          apply refines_match (Result.Refines.refl (fun _ => rfl))
          intro v _ _
          cases v with
          | lit l =>
            cases l with
            | nat n =>
              simp only [evalRhs, evalArgs, Arg.eval, nm_get?_insert_self, primResult, natArgs,
                Option.map_some, Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Nat.or_zero]
              apply ih base nv JM body (ρ₁.insert x (.lit (.nat n)))
                ((ρ₂.insert x (.lit (.nat n))).insert (insertGuards JM nv body).2 (.lit (.nat n)))
                J₁ J₂ (by simp [Code.size] at hm; omega) hb_lt hnv _ hJM hJ
              intro y hy
              have hne : y ≠ (insertGuards JM nv body).2 := by omega
              rw [nm_get?_insert_ne hne]
              by_cases hyx : y = x
              · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
              · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]; exact hag y hy
            | str s =>
              rw [demandsNat_stuck P k (body.size + jweight J₁) body JM x (ρ₁.insert x (.lit (.str s))) J₁
                (Nat.le_refl _) (hJM k) hdem (fun n => by rw [nm_get?_insert_self]; intro h; cases h)]
              exact .stuck
          | ctor _ _ | erased =>
            rw [demandsNat_stuck P k (body.size + jweight J₁) body JM x (ρ₁.insert x _) J₁
              (Nat.le_refl _) (hJM k) hdem (fun n => by rw [nm_get?_insert_self]; intro h; cases h)]
            exact .stuck
        · simp only [hins, Bool.false_eq_true, ↓reduceIte]
          simp only [eval]
          rw [evalRhs_run_agree_lt hag hr_lt]
          apply refines_match (Result.Refines.refl (fun _ => rfl))
          intro v _ _
          apply ih base nv JM body (ρ₁.insert x v) (ρ₂.insert x v) J₁ J₂
            (by simp [Code.size] at hm; omega) hb_lt hnv _ hJM hJ
          intro y hy
          by_cases hyx : y = x
          · subst hyx; rw [nm_get?_insert_self, nm_get?_insert_self]
          · rw [nm_get?_insert_ne hyx, nm_get?_insert_ne hyx]; exact hag y hy
    | jp j ps rec b body =>
      simp only [maxCodeVar] at hmax
      have hps_lt : ∀ p ∈ ps, p < base := fun p hp =>
        Nat.lt_of_le_of_lt (foldl_max_mem (xs := ps) (acc := 0) hp) (Nat.max_lt.mp hmax).1
      have hb_lt : maxCodeVar b < base := (Nat.max_lt.mp (Nat.max_lt.mp hmax).2).1
      have hk_lt : maxCodeVar body < base := (Nat.max_lt.mp (Nat.max_lt.mp hmax).2).2
      simp only [insertGuards]
      let e₁ : JEntry := { id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec }
      have hnv1 : base ≤ (insertGuards (if rec then JM.erase j else JM) nv b).2 :=
        Nat.le_trans hnv (insertGuards_ge _ nv b)
      have hJMe : DemandJOkAll P (if rec then JM.erase j else JM) (e₁.after J₁) := by
        intro k' j' mask' hget e' rest' hlu
        cases hrec : rec with
        | false =>
          simp only [JEntry.after, e₁, hrec, ↓reduceIte] at hget hlu ⊢
          exact hJM k' j' mask' hget e' rest' hlu
        | true =>
          simp only [hrec, ↓reduceIte] at hget
          by_cases hjeq : j' = j
          · subst hjeq; rw [nm_get?_erase_self] at hget; cases hget
          · rw [nm_get?_erase_ne hjeq] at hget
            simp only [JEntry.after, e₁, hrec, ↓reduceIte, lookupJ, Ne.symm hjeq] at hlu
            exact hJM k' j' mask' hget e' rest' hlu
      by_cases hnr : (!rec && allDistinct ps) = true
      · simp only [hnr, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnr
        obtain ⟨hrec, hdist⟩ := hnr
        let mask := ps.map (fun p => demandsNat JM p b)
        have hJM' : DemandJOkAll P (JM.insert j mask) (e₁ :: J₁) := by
          intro k' j' mask' hget e' rest' hlu
          by_cases hjeq : j' = j
          · subst hjeq
            rw [nm_get?_insert_self] at hget; cases hget
            simp only [lookupJ, e₁, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlu
            obtain ⟨rfl, rfl⟩ := hlu
            refine ⟨rfl, by simp [mask], ?_⟩
            intro i p vs hpi hmi hlen hvs
            simp only [JEntry.after, hrec]
            have hdemP : demandsNat JM p b = true := by
              simp only [mask, List.getElem?_map, hpi, Option.map_some, Option.some.injEq] at hmi
              exact hmi
            have hgetP : (bindAll ρ₁ ps vs).get? p = vs[i]? :=
              bindAll_get?_distinct hdist hlen hpi
            exact demandsNat_stuck P k' (b.size + jweight J₁) b JM p (bindAll ρ₁ ps vs) J₁
              (Nat.le_refl _) (hJM k') hdemP (fun n => by rw [hgetP]; exact hvs n)
          · rw [nm_get?_insert_ne hjeq] at hget
            simp only [lookupJ, e₁, Ne.symm hjeq, ↓reduceIte] at hlu
            exact hJM k' j' mask' hget e' rest' hlu
        have hnv2 : base ≤ (wrapNatGuards ps mask b
            (insertGuards (if rec then JM.erase j else JM) nv b).1
            (insertGuards (if rec then JM.erase j else JM) nv b).2).2 :=
          Nat.le_trans hnv1 (wrapNatGuards_ge ps mask b _ _)
        simp only [eval]
        have hJ' : GuardJStack P base (e₁ :: J₁)
            ({ id := j, charged := false, env := ρ₂, params := ps,
               body := (wrapNatGuards ps mask b
                 (insertGuards (if rec then JM.erase j else JM) nv b).1
                 (insertGuards (if rec then JM.erase j else JM) nv b).2).1,
               isRec := rec } :: J₂) :=
          .cons rfl rfl rfl rfl hps_lt hb_lt hag JM nv hnv hJMe
            (.inl ⟨hrec, hdist, hJM, by simp only [hrec, Bool.false_eq_true, ↓reduceIte, mask, e₁]⟩) hJ
        exact ih base _ (JM.insert j mask) body ρ₁ ρ₂ (e₁ :: J₁) _
          (by simp [Code.size, jweight, JEntry.weight, e₁] at hm ⊢; omega)
          hk_lt hnv2 hag hJM' hJ'
      · simp only [hnr, Bool.false_eq_true, ↓reduceIte]
        have hJM' : DemandJOkAll P (JM.erase j) (e₁ :: J₁) := by
          intro k' j' mask' hget e' rest' hlu
          by_cases hjeq : j' = j
          · subst hjeq; rw [nm_get?_erase_self] at hget; cases hget
          · rw [nm_get?_erase_ne hjeq] at hget
            simp only [lookupJ, e₁, Ne.symm hjeq, ↓reduceIte] at hlu
            exact hJM k' j' mask' hget e' rest' hlu
        simp only [eval]
        have hJ' : GuardJStack P base (e₁ :: J₁)
            ({ id := j, charged := false, env := ρ₂, params := ps,
               body := (insertGuards (if rec then JM.erase j else JM) nv b).1,
               isRec := rec } :: J₂) :=
          .cons rfl rfl rfl rfl hps_lt hb_lt hag JM nv hnv hJMe (.inr rfl) hJ
        exact ih base _ (JM.erase j) body ρ₁ ρ₂ (e₁ :: J₁) _
          (by simp [Code.size, jweight, JEntry.weight, e₁] at hm ⊢; omega)
          hk_lt hnv1 hag hJM' hJ'
    | jmp j as =>
      simp only [maxCodeVar] at hmax
      simp only [insertGuards, eval]
      rw [evalArgs_agree_lt hag hmax]
      have hWalk : ∀ {S₁ S₂ : List JEntry},
          GuardJStack P base S₁ S₂ →
          (lookupJ j S₁ = none ∧ lookupJ j S₂ = none) ∨
          ∃ e₁ e₂ r₁ r₂ JM_j nv_j,
            lookupJ j S₁ = some (e₁, r₁) ∧ lookupJ j S₂ = some (e₂, r₂) ∧
            e₁.charged = e₂.charged ∧ e₁.params = e₂.params ∧ e₁.isRec = e₂.isRec ∧
            (∀ p ∈ e₁.params, p < base) ∧
            maxCodeVar e₁.body < base ∧
            (∀ y < base, e₁.env.get? y = e₂.env.get? y) ∧
            base ≤ nv_j ∧
            DemandJOkAll P (if e₁.isRec then JM_j.erase e₁.id else JM_j) (e₁.after r₁) ∧
            GuardJStack P base (e₁.after r₁) (e₂.after r₂) ∧
            ((e₁.isRec = false ∧ allDistinct e₁.params = true ∧
              DemandJOkAll P JM_j r₁ ∧
              e₂.body = (wrapNatGuards e₁.params (e₁.params.map fun p => demandsNat JM_j p e₁.body)
                e₁.body (insertGuards JM_j nv_j e₁.body).1 (insertGuards JM_j nv_j e₁.body).2).1) ∨
             e₂.body = (insertGuards (if e₁.isRec then JM_j.erase e₁.id else JM_j) nv_j e₁.body).1) := by
        intro S₁ S₂ hS; induction hS with
        | nil => exact .inl ⟨rfl, rfl⟩
        | cons hid hch hps hrec hmaxP hmaxE henv JM_e nv_e hnvE hJMe hbodyE hrest ihS =>
          rename_i e₁ e₂ r₁ r₂
          simp only [lookupJ, hid]
          by_cases hje : e₂.id = j
          · simp only [hje, ↓reduceIte]
            exact .inr ⟨e₁, e₂, r₁, r₂, JM_e, nv_e, rfl, rfl, hch, hps, hrec, hmaxP, hmaxE, henv, hnvE,
              hJMe, guardJStack_after hid hps hrec hmaxP hmaxE henv JM_e nv_e hnvE hJMe hbodyE hrest, hbodyE⟩
          · simp only [hje, ↓reduceIte]
            exact ihS
      rcases hWalk hJ with ⟨hl1, hl2⟩ | ⟨e₁, e₂, r₁, r₂, JM_j, nv_j, hl1, hl2, hch, hps, hrec,
          hmaxP, hmaxE, henv, hnvE, hJMe, hAfter, hbodyE⟩
      · rw [hl1, hl2]; exact .stuck
      · rw [hl1, hl2]
        cases evalArgs ρ₂ as with
        | none => exact .stuck
        | some vs =>
          dsimp only
          simp only [← hps, ← hch]
          by_cases hlen : vs.length = e₁.params.length
          · simp only [hlen, ↓reduceIte]
            have hagB : ∀ y < base, (bindAll e₁.env e₁.params vs).get? y =
                (bindAll e₂.env e₁.params vs).get? y := bindAll_agree_lt base henv
            have hps_lt : ∀ (i : Nat) p, e₁.params[i]? = some p → p < base :=
              fun _ p hpi => hmaxP p (List.mem_of_getElem? hpi)
            cases hc : e₁.charged with
            | true =>
              cases k with
              | zero => exact .timeout
              | succ k0 =>
                rcases hbodyE with ⟨hfalse, _, _, hbw⟩ | hbp
                · have hJMe' : DemandJOkAll P JM_j (e₁.after r₁) := by
                    simpa [hfalse] using hJMe
                  rw [hbw]
                  exact eval_wrapNatGuards P base k0 (e₁.after r₁) (e₂.after r₂) JM_j (hJMe' k0)
                    e₁.body (insertGuards JM_j nv_j e₁.body).1
                    e₁.params (e₁.params.map fun p => demandsNat JM_j p e₁.body)
                    (insertGuards JM_j nv_j e₁.body).2
                    (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                    (Nat.le_trans hnvE (insertGuards_ge _ nv_j e₁.body)) hagB hps_lt
                    (by intro i p hpi hmi
                        simp only [List.getElem?_map, hpi, Option.map_some, Option.some.injEq] at hmi
                        exact hmi)
                    (fun ρ₂' hag' => hSmall k0 rfl base nv_j JM_j
                      (bindAll e₁.env e₁.params vs) ρ₂' (e₁.after r₁) (e₂.after r₂)
                      e₁.body hmaxE hnvE hag' hJMe' hAfter)
                · rw [hbp]
                  exact hSmall k0 rfl base nv_j (if e₁.isRec then JM_j.erase e₁.id else JM_j)
                    (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                    (e₁.after r₁) (e₂.after r₂) e₁.body hmaxE hnvE hagB hJMe hAfter
            | false =>
              have hw := lookupJ_weight j hl1
              have hwa : jweight (e₁.after r₁) = jweight r₁ := e₁.jweight_after r₁
              have hsz : e₁.body.size + jweight (e₁.after r₁) ≤ m := by
                simp [Code.size, JEntry.weight, hc] at hm hw ⊢; omega
              rcases hbodyE with ⟨hfalse, _, _, hbw⟩ | hbp
              · have hJMe' : DemandJOkAll P JM_j (e₁.after r₁) := by
                  simpa [hfalse] using hJMe
                rw [hbw]
                exact eval_wrapNatGuards P base k (e₁.after r₁) (e₂.after r₂) JM_j (hJMe' k)
                  e₁.body (insertGuards JM_j nv_j e₁.body).1
                  e₁.params (e₁.params.map fun p => demandsNat JM_j p e₁.body)
                  (insertGuards JM_j nv_j e₁.body).2
                  (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                  (Nat.le_trans hnvE (insertGuards_ge _ nv_j e₁.body)) hagB hps_lt
                  (by intro i p hpi hmi
                      simp only [List.getElem?_map, hpi, Option.map_some, Option.some.injEq] at hmi
                      exact hmi)
                  (fun ρ₂' hag' => ih base nv_j JM_j e₁.body (bindAll e₁.env e₁.params vs) ρ₂'
                    (e₁.after r₁) (e₂.after r₂) hsz hmaxE hnvE hag' hJMe' hAfter)
              · rw [hbp]
                exact ih base nv_j (if e₁.isRec then JM_j.erase e₁.id else JM_j) e₁.body
                  (bindAll e₁.env e₁.params vs) (bindAll e₂.env e₁.params vs)
                  (e₁.after r₁) (e₂.after r₂) hsz hmaxE hnvE hagB hJMe hAfter
          · simp only [hlen, ↓reduceIte]; exact .stuck
    | case s alts d =>
      simp only [maxCodeVar] at hmax
      have hs_lt : s < base := (Nat.max_lt.mp hmax).1
      have ha_lt : maxAltsVar alts < base := (Nat.max_lt.mp (Nat.max_lt.mp hmax).2).1
      have hd_lt : maxOptVar d < base := (Nat.max_lt.mp (Nat.max_lt.mp hmax).2).2
      simp only [insertGuards, eval, run_known, hag s hs_lt]
      cases ρ₂.get? s with
      | none => exact .stuck
      | some v =>
        dsimp only
        cases v.asCtor P.known with
        | none => exact .stuck
        | some kv =>
          obtain ⟨key, _⟩ := kv
          dsimp only
          have hAlts : ∀ (as' : List Alt) (nv' : Nat),
              base ≤ nv' →
              maxAltsVar as' < base →
              Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              Result.Refines Eq (evalAlts P k ρ₁ J₁ key as' d)
                (evalAlts (run P) k ρ₂ J₂ key (insertGuardsAlts JM nv' as').1
                  (insertGuardsOpt JM (insertGuardsAlts JM nv' as').2 d).1) := by
            intro as'; induction as' with
            | nil =>
              intro nv' hnv' _ hsz
              cases d with
              | none => simp only [evalAlts, insertGuardsAlts, insertGuardsOpt]; exact .stuck
              | some dc =>
                simp only [evalAlts, insertGuardsAlts, insertGuardsOpt]
                exact ih base nv' JM dc ρ₁ ρ₂ J₁ J₂
                  (by simp [Code.optSize] at hsz; omega) hd_lt hnv' hag hJM hJ
            | cons alt rest ihA =>
              cases alt with
              | mk ak ab =>
                intro nv' hnv' hma hsz
                simp only [insertGuardsAlts, evalAlts]
                by_cases hkeq : ak = key
                · simp only [hkeq, ↓reduceIte]
                  exact ih base nv' JM ab ρ₁ ρ₂ J₁ J₂
                    (by simp [Code.altsSize] at hsz; omega)
                    (Nat.max_lt.mp hma).1 hnv' hag hJM hJ
                · simp only [hkeq, ↓reduceIte]
                  exact ihA (insertGuards JM nv' ab).2 (Nat.le_trans hnv' (insertGuards_ge JM nv' ab))
                    (Nat.max_lt.mp hma).2
                    (by simp [Code.altsSize] at hsz; omega)
          exact hAlts alts nv hnv ha_lt (by simp [Code.size] at hm; omega)
    | ret a =>
      simp only [maxCodeVar] at hmax
      simp only [insertGuards, eval, arg_eval_agree_lt hag hmax]
      exact Result.Refines.refl (fun _ => rfl)
    | tcall g as =>
      simp only [maxCodeVar] at hmax
      simp only [insertGuards, eval, evalArgs_agree_lt hag hmax]
      cases evalArgs ρ₂ as with
      | none => exact .stuck
      | some vs => exact hCall g vs
    | trap => simp only [insertGuards, eval]; exact .trap

private theorem run_joint (P : Program) :
    ∀ (k : Nat),
      (∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (run P) k g vs)) ∧
      (∀ (base nv : Nat) (JM : Src.NatMap (List Bool)) (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry) (c : Code),
        maxCodeVar c < base → base ≤ nv →
        (∀ y < base, ρ₁.get? y = ρ₂.get? y) →
        DemandJOkAll P JM J₁ → GuardJStack P base J₁ J₂ →
        Result.Refines Eq (eval P k ρ₁ J₁ c)
          (eval (run P) k ρ₂ J₂ (insertGuards JM nv c).1)) := by
  intro k; induction k with
  | zero =>
    have hCall : ∀ g vs, Result.Refines Eq (evalCall P 0 g vs) (evalCall (run P) 0 g vs) := by
      intro g vs
      simp only [evalCall, run_fun?]
      cases P.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some, transformFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]; exact .timeout
        · simp only [hlen, ↓reduceIte]; exact .stuck
    refine ⟨hCall, fun base nv JM ρ₁ ρ₂ J₁ J₂ c hmax hnv hag hJM hJ => ?_⟩
    exact eval_insertGuards_step P 0 hCall (fun _ h => nomatch h)
      (c.size + jweight J₁) base nv JM c ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hmax hnv hag hJM hJ
  | succ k ih =>
    obtain ⟨_, ihCode⟩ := ih
    have hCall : ∀ g vs, Result.Refines Eq (evalCall P (k + 1) g vs) (evalCall (run P) (k + 1) g vs) := by
      intro g vs
      simp only [evalCall, run_fun?]
      cases P.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some, transformFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          have hJM0 : DemandJOkAll P .leaf [] := fun _ _ _ h => by simp [Src.NatMap.get?] at h
          exact ihCode (freshBase fd) (freshBase fd) .leaf
            (bindAll .leaf (fd.params.map (·.1)) vs) (bindAll .leaf (fd.params.map (·.1)) vs)
            [] [] fd.body (freshBase_gt_body fd) (Nat.le_refl _) (fun _ _ => rfl) hJM0 .nil
        · simp only [hlen, ↓reduceIte]; exact .stuck
    refine ⟨hCall, fun base nv JM ρ₁ ρ₂ J₁ J₂ c hmax hnv hag hJM hJ => ?_⟩
    exact eval_insertGuards_step P (k + 1) hCall (fun k0 hk => by cases hk; exact ihCode)
      (c.size + jweight J₁) base nv JM c ρ₁ ρ₂ J₁ J₂ (Nat.le_refl _) hmax hnv hag hJM hJ

private theorem run_call_sim (P : Program) (f : FunId) (args : List Val) :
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

/-- `NatDemand.run` satisfies exact forward simulation `Sim Eq id`. -/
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
      dsimp only [transformFun]
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]
        exact run_call_sim P f (litArgs ns)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
          · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun k h => h)
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (run_call_sim P f (litArgs (ns.take fd.params.length)))
            fun _ _ _ => rfl

/-- `NatDemand.run` preserves all retained observables. -/
theorem run_retained (P : Program) (i : Nat × List Nat) :
    Sem.Behaviour.Refines Eq (Lang.behaviour P i) (Lang.behaviour (run P) i) :=
  (run_sim P i).refines (Lang.mono P i) (Lang.mono (run P) i)

/-- `NatDemand.run` refines the source program on every function and argument list. -/
theorem run_refines (P : Program) : Sem.Refines P (run P) :=
  Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i =>
    ⟨id, (run_sim P i).mono fun _ _ h => by rw [h]; rfl⟩

end IxCC.Own.Plain.NatDemand
