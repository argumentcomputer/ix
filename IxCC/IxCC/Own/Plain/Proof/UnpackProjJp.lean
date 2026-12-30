import IxCC.Own.Plain.UnpackProjJp
import IxCC.Fir.Proof.Unfold
import IxCC.Fir.Proof.Lang
import IxCC.Src.Proof.NatMap

/-! # Soundness of `Own.Plain.UnpackProjJp`

Proves exact-clock refinement `Sim Eq id (firRun P i) (firRun (UnpackProjJp.run P) i)` and
call-level `Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (UnpackProjJp.run P) k f vs)`,
plus metadata preservation (`run_size`, `run_exports`, `run_ctors`, `run_known`, `run_fun_params`). -/

set_option autoImplicit false

namespace IxCC.Own.Plain.UnpackProjJp

open IxCC.Fir
open IxCC.Sem (Result Sim Forall2 Lang)
open IxCC.Own.Plain.SpecInline (varNotBound argUsesVar argsUseVar rhsUsesVar isNonNatCtor
  CtorEnv lookupCtor cenvKill cenvKillAll)

/-! ## 1. Metadata & helper lemmas -/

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

theorem run_size (P : Program) : (run P).size = P.size := rfl
theorem run_exports (P : Program) : (run P).exports = P.exports := rfl
theorem run_ctors (P : Program) : (run P).ctors = P.ctors := rfl
theorem run_known (P : Program) : (run P).known = P.known := rfl

theorem unpackProg_fun? (P : Program) (f : FunId) :
    (unpackProg P).fun? f = (P.fun? f).map (unpackFun P.known) :=
  natMap_get?_map (unpackFun P.known) P.funs f

theorem hoistProg_fun? (P : Program) (f : FunId) :
    (hoistProg P).fun? f = (P.fun? f).map (hoistFun P.ctors P.known) :=
  natMap_get?_map (hoistFun P.ctors P.known) P.funs f

theorem run_fun? (P : Program) (f : FunId) :
    (run P).fun? f = (P.fun? f).map (fun fd => hoistFun P.ctors P.known (unpackFun P.known fd)) := by
  unfold run
  rw [hoistProg_fun?, unpackProg_fun?, Option.map_map]
  rfl

theorem run_fun_params (P : Program) {f : FunId} {fd : Fun} (hfd : P.fun? f = some fd) :
    ∃ fd', (run P).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  refine ⟨hoistFun P.ctors P.known (unpackFun P.known fd), ?_, rfl⟩
  rw [run_fun?, hfd]
  rfl

private theorem evalRhs_unpackProg (P : Program) (ρ : Env) (r : Rhs) :
    evalRhs (unpackProg P) ρ r = evalRhs P ρ r := by
  cases r <;> rfl

private theorem evalRhs_hoistProg (P : Program) (ρ : Env) (r : Rhs) :
    evalRhs (hoistProg P) ρ r = evalRhs P ρ r := by
  cases r <;> rfl

private theorem refines_eq_trans {r₁ r₂ r₃ : Result Val}
    (h12 : Result.Refines Eq r₁ r₂) (h23 : Result.Refines Eq r₂ r₃) :
    Result.Refines Eq r₁ r₃ := by
  cases h23 with
  | resource e => exact .resource e
  | ok h =>
    cases h12 with
    | ok h' => exact .ok (h'.trans h)
    | stuck => exact .stuck
  | timeout =>
    cases h12 with
    | timeout => exact .timeout
    | stuck => exact .stuck
  | trap =>
    cases h12 with
    | trap => exact .trap
    | stuck => exact .stuck
  | stuck =>
    cases h12 with
    | stuck => exact .stuck

private theorem fieldVars_length (base arity : Nat) : (fieldVars base arity).length = arity := by
  simp [fieldVars]

private theorem bindAll_get?_of_not_mem :
    ∀ {ps : List Var} {vs : List Val} {ρ : Env} {y : Var},
      y ∉ ps → (bindAll ρ ps vs).get? y = ρ.get? y
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | p :: ps, v :: vs, ρ, y, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [bindAll]
    rw [bindAll_get?_of_not_mem h.2, Src.NatMap.get?_insert_ne ρ v h.1]

private theorem bindAll_fieldVars_get?_lt (ρ : Env) (base arity : Nat) (vs : List Val)
    {y : Var} (hy : y < base) :
    (bindAll ρ (fieldVars base arity) vs).get? y = ρ.get? y := by
  apply bindAll_get?_of_not_mem
  intro hm
  simp only [fieldVars, List.mem_map, List.mem_range] at hm
  obtain ⟨i, _, hi⟩ := hm
  dsimp only [Var] at hy hi
  omega

private theorem bindAll_map_add_get? :
    ∀ (k base : Nat) (vs : List Val) (ρ : Env) (i : Nat),
      i < k → vs.length = k →
      (bindAll ρ ((List.range k).map (base + ·)) vs).get? (base + i) = vs[i]?
  | 0, _, _, _, i, hi, _ => by omega
  | k + 1, base, vs, ρ, i, hi, hlen => by
    cases vs with
    | nil => simp at hlen
    | cons v0 rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hrange : (List.range (k + 1)).map (base + ·) =
          base :: (List.range k).map ((base + 1) + ·) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        · apply List.map_congr_left
          intro x _
          simp only [Function.comp_apply]
          omega
      rw [hrange, bindAll]
      cases i with
      | zero =>
        rw [Nat.add_zero, bindAll_get?_of_not_mem]
        · exact Src.NatMap.get?_insert_self ρ base v0
        · intro hm
          simp only [List.mem_map, List.mem_range] at hm
          obtain ⟨j, _, hj⟩ := hm
          dsimp only [Var] at hj
          omega
      | succ i' =>
        have heq : base + (i' + 1) = (base + 1) + i' := by omega
        rw [heq, bindAll_map_add_get? k (base + 1) rest _ i' (by omega) hlen]
        rfl

private theorem evalArgs_length {ρ : Env} :
    ∀ {as : List Arg} {vs : List Val}, evalArgs ρ as = some vs → vs.length = as.length
  | [], _, h => by simp [evalArgs] at h; subst h; rfl
  | a :: rest, vs, h => by
    simp only [evalArgs] at h
    cases ha : a.eval ρ with
    | none => simp [ha] at h
    | some v0 =>
      cases hr : evalArgs ρ rest with
      | none => simp [ha, hr] at h
      | some vs' =>
        simp only [ha, hr, Option.some.injEq] at h
        subst h; simp [evalArgs_length hr]

/-! ## 2. `strictlyProjects_stuck` -/

private theorem evalRhs_pureNoFail (P : Program) (ρ : Env) {r : Rhs}
    (hr : isPureNoFailRhs r = true) :
    (∀ g as, r ≠ .call g as) ∧ (evalRhs P ρ r = .stuck ∨ ∃ v, evalRhs P ρ r = .ok v) := by
  cases r with
  | call _ _ => simp [isPureNoFailRhs] at hr
  | arg a =>
    refine ⟨(fun _ _ h => by cases h), ?_⟩
    simp only [evalRhs]
    cases a.eval ρ with
    | none => exact .inl rfl
    | some v => exact .inr ⟨v, rfl⟩
  | ctor ci as =>
    refine ⟨(fun _ _ h => by cases h), ?_⟩
    simp only [evalRhs]
    cases evalArgs ρ as with
    | none => exact .inl rfl
    | some vs =>
      dsimp only
      split
      · exact .inr ⟨.ctor ci vs, rfl⟩
      · exact .inl rfl
  | proj y ck i =>
    refine ⟨(fun _ _ h => by cases h), ?_⟩
    simp only [evalRhs]
    cases ρ.get? y with
    | none => exact .inl rfl
    | some v =>
      dsimp only
      cases v.asCtor P.known with
      | none => exact .inl rfl
      | some p =>
        dsimp only
        split
        · cases p.2[i]? with
          | none => exact .inl rfl
          | some w => exact .inr ⟨w, rfl⟩
        · exact .inl rfl
  | prim op as =>
    simp only [isPureNoFailRhs, Bool.not_eq_true'] at hr
    refine ⟨(fun _ _ h => by cases h), ?_⟩
    simp only [evalRhs]
    cases evalArgs ρ as with
    | none => exact .inl rfl
    | some vs =>
      dsimp only
      unfold primResult
      cases natArgs vs with
      | none => dsimp only; rw [arrResult_of_not_arr hr]; exact .inl rfl
      | some ns =>
        dsimp only
        cases op.sem ns with
        | none => dsimp only; rw [arrResult_of_not_arr hr]; exact .inl rfl
        | some sr =>
          cases sr with
          | nat n => exact .inr ⟨.lit (.nat n), rfl⟩
          | bool b =>
            dsimp only
            cases boolVal P b with
            | none => exact .inl rfl
            | some w => exact .inr ⟨w, rfl⟩

private inductive JpsMatch (p : Var) (v : Val) :
    List (JoinId × Option (List Var × Code)) → List JEntry → Prop
  | nil (J : List JEntry) : JpsMatch p v [] J
  | consNone {j : JoinId} {e : JEntry} {jps : List (JoinId × Option (List Var × Code))}
      {J : List JEntry} :
      e.id = j → JpsMatch p v jps J → JpsMatch p v ((j, none) :: jps) (e :: J)
  | consSome {j : JoinId} {ps : List Var} {b : Code} {e : JEntry}
      {jps : List (JoinId × Option (List Var × Code))} {J : List JEntry} :
      e.id = j → e.charged = false → e.isRec = false → e.params = ps → e.body = b →
      e.env.get? p = some v → p ∉ ps → JpsMatch p v jps J →
      JpsMatch p v ((j, some (ps, b)) :: jps) (e :: J)

private theorem lookupPop_match {p : Var} {v : Val} {j : JoinId} :
    ∀ {jps : List (JoinId × Option (List Var × Code))} {J : List JEntry}
      {ps : List Var} {b : Code} {restJps : List (JoinId × Option (List Var × Code))},
      JpsMatch p v jps J → lookupPop j jps = some (ps, b, restJps) →
      ∃ e restJ, lookupJ j J = some (e, restJ) ∧ e.charged = false ∧ e.isRec = false ∧
        e.params = ps ∧ e.body = b ∧ e.env.get? p = some v ∧ p ∉ ps ∧
        JpsMatch p v restJps restJ
  | [], _, _, _, _, .nil _, h => by simp [lookupPop] at h
  | (j', none) :: jps, e :: J, ps, b, restJps, .consNone hid hm, h => by
    simp only [lookupPop] at h
    by_cases hj : j' = j
    · subst hj; simp at h
    · simp only [beq_eq_false_iff_ne.mpr hj, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨e', restJ, hlk, hrest⟩ := lookupPop_match hm h
      refine ⟨e', restJ, ?_, hrest⟩
      simp only [lookupJ, hid, hj, ↓reduceIte]
      exact hlk
  | (j', some (ps0, b0)) :: jps, e :: J, ps, b, restJps,
      .consSome hid hch hrec hps hb henv hnp hm, h => by
    simp only [lookupPop] at h
    by_cases hj : j' = j
    · subst hj
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨e, J, by simp [lookupJ, hid], hch, hrec, hps, hb, henv, hnp, hm⟩
    · simp only [beq_eq_false_iff_ne.mpr hj, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨e', restJ, hlk, hrest⟩ := lookupPop_match hm h
      refine ⟨e', restJ, ?_, hrest⟩
      simp only [lookupJ, hid, hj, ↓reduceIte]
      exact hlk

private theorem strictlyProjects_stuck (P : Program) (k : Nat) (p : Var) (ck : Key.CtorKey)
    (needIdx : Nat) (v : Val)
    (hbad : ∀ fs, v.asCtor P.known = some (ck, fs) → fs.length ≤ needIdx) :
    ∀ (fuel : Nat) (jps : List (JoinId × Option (List Var × Code))) (c : Code) (ρ : Env)
      (J : List JEntry),
      strictlyProjects p ck needIdx fuel jps c = true →
      ρ.get? p = some v → JpsMatch p v jps J →
      eval P k ρ J c = .stuck
  | 0, _, _, _, _, h, _, _ => by simp [strictlyProjects] at h
  | fuel + 1, jps, c, ρ, J, h, hρ, hM => by
    cases c with
    | bind x r body =>
      cases r with
      | proj y ck' i =>
        simp only [strictlyProjects] at h
        split at h
        · next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          obtain ⟨⟨rfl, rfl⟩, hle⟩ := hcond
          rw [eval_bind_proj]
          simp only [evalRhs, hρ]
          cases hasc : v.asCtor P.known with
          | none => rfl
          | some pair =>
            obtain ⟨ck0, fs⟩ := pair
            by_cases hck : ck0 = ck'
            · subst hck
              have hlen := hbad fs hasc
              have hnone : fs[i]? = none := List.getElem?_eq_none (by omega)
              simp [hnone, Result.ofOption]
              rfl
            · simp [hck]; rfl
        · simp only [Bool.and_eq_true, bne_iff_ne] at h
          rw [eval_bind_proj]
          rcases (evalRhs_pureNoFail P ρ (r := .proj y ck' i) rfl).2 with hs | ⟨w, ho⟩
          · rw [hs]; rfl
          · rw [ho]; simp only [Result.bind_ok]
            exact strictlyProjects_stuck P k p ck needIdx v hbad fuel jps body (ρ.insert x w) J
              h.2 (by rw [Src.NatMap.get?_insert_ne ρ w h.1.symm]; exact hρ) hM
      | arg _ | ctor _ _ | prim _ _ | call _ _ =>
        simp only [strictlyProjects, Bool.and_eq_true, bne_iff_ne] at h
        obtain ⟨⟨hpure, hne⟩, hrec⟩ := h
        obtain ⟨hnc, hres⟩ := evalRhs_pureNoFail P ρ hpure
        rw [eval_bindRhs _ _ _ _ _ _ _ hnc]
        rcases hres with hs | ⟨w, ho⟩
        · rw [hs]; rfl
        · rw [ho]; simp only [Result.bind_ok]
          exact strictlyProjects_stuck P k p ck needIdx v hbad fuel jps body (ρ.insert x w) J
            hrec (by rw [Src.NatMap.get?_insert_ne ρ w hne.symm]; exact hρ) hM
    | jp j ps rec b body =>
      cases rec with
      | true => simp [strictlyProjects] at h
      | false =>
        simp only [strictlyProjects] at h
        rw [eval_jp]
        by_cases hmem : ps.contains p = true
        · simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          exact strictlyProjects_stuck P k p ck needIdx v hbad fuel _ body ρ _ h hρ
            (.consNone rfl hM)
        · have hnf : ps.contains p = false := Bool.eq_false_iff.mpr hmem
          have hnp : p ∉ ps := fun hm => hmem (List.contains_iff_mem.mpr hm)
          simp only [hnf, Bool.not_false, ↓reduceIte] at h
          exact strictlyProjects_stuck P k p ck needIdx v hbad fuel _ body ρ _ h hρ
            (.consSome rfl rfl rfl rfl rfl hρ hnp hM)
    | jmp j as =>
      simp only [strictlyProjects] at h
      cases hl : lookupPop j jps with
      | none => simp [hl] at h
      | some triple =>
        obtain ⟨ps, b, restJps⟩ := triple
        simp only [hl, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨e, restJ, hlk, hch, hrec, hps, hb, henv, hnp, hsub⟩ := lookupPop_match hM hl
        rw [eval_jmp, hlk]
        cases has : evalArgs ρ as with
        | none => rfl
        | some ws =>
          have hlen : ws.length = as.length := evalArgs_length has
          simp only [Result.ofOption, Result.bind_ok, jumpTo, hps, hlen, h.1, ↓reduceIte, hch,
            Bool.false_eq_true, hb]
          have hJ' : e.after restJ = restJ := by simp [JEntry.after, hrec]
          rw [hJ']
          exact strictlyProjects_stuck P k p ck needIdx v hbad fuel restJps b (bindAll e.env ps ws)
            restJ h.2 (by rw [bindAll_get?_of_not_mem hnp]; exact henv) hsub
    | case _ _ _ | ret _ | tcall _ _ | trap => simp [strictlyProjects] at h

/-! ## 3. Exact equality of `substProjBody` under `EnvUnpack` -/

private def EnvUnpack (Q : Program) (p : Var) (ck : Key.CtorKey) (base arity : Nat)
    (vs : List Val) (ρs ρt : Env) : Prop :=
  (∃ v, ρs.get? p = some v ∧ v.asCtor Q.known = some (ck, vs)) ∧
  arity ≤ vs.length ∧
  (∀ i, i < arity → ρt.get? (base + i) = vs[i]?) ∧
  (∀ y, y ≠ p → y < base → ρt.get? y = ρs.get? y)

private theorem envUnpack_arg {Q : Program} {p : Var} {ck : Key.CtorKey} {base arity : Nat}
    {vs : List Val} {ρs ρt : Env} (hU : EnvUnpack Q p ck base arity vs ρs ρt)
    {a : Arg} (hn : argUsesVar p a = false) (hb : varBoundArg a ≤ base) :
    a.eval ρt = a.eval ρs := by
  cases a with
  | lit _ | erased => rfl
  | var y =>
    simp only [argUsesVar, beq_eq_false_iff_ne] at hn
    simp only [varBoundArg] at hb
    exact hU.2.2.2 y hn (Nat.lt_of_succ_le hb)

private theorem envUnpack_args {Q : Program} {p : Var} {ck : Key.CtorKey} {base arity : Nat}
    {vs : List Val} {ρs ρt : Env} (hU : EnvUnpack Q p ck base arity vs ρs ρt) :
    ∀ {as : List Arg}, argsUseVar p as = false → varBoundArgs as ≤ base →
      evalArgs ρt as = evalArgs ρs as
  | [], _, _ => rfl
  | a :: rest, hn, hb => by
    simp only [argsUseVar, Bool.or_eq_false_iff] at hn
    simp only [varBoundArgs, Nat.max_le] at hb
    simp only [evalArgs, envUnpack_arg hU hn.1 hb.1, envUnpack_args hU hn.2 hb.2]

private theorem envUnpack_rhs {Q : Program} {p : Var} {ck : Key.CtorKey} {base arity : Nat}
    {vs : List Val} {ρs ρt : Env} (hU : EnvUnpack Q p ck base arity vs ρs ρt)
    {r : Rhs} (hn : rhsUsesVar p r = false) (hb : varBoundRhs r ≤ base) :
    evalRhs Q ρt r = evalRhs Q ρs r := by
  cases r with
  | arg a => simp only [evalRhs, envUnpack_arg hU hn hb]
  | ctor ci as => simp only [evalRhs, envUnpack_args hU hn hb]
  | proj y ck' i =>
    simp only [rhsUsesVar, beq_eq_false_iff_ne] at hn
    simp only [varBoundRhs] at hb
    simp only [evalRhs, hU.2.2.2 y hn (Nat.lt_of_succ_le hb)]
  | prim op as => simp only [evalRhs, envUnpack_args hU hn hb]
  | call _ _ => rfl

private theorem envUnpack_insert {Q : Program} {p : Var} {ck : Key.CtorKey} {base arity : Nat}
    {vs : List Val} {ρs ρt : Env} (hU : EnvUnpack Q p ck base arity vs ρs ρt)
    {x : Var} (hne : x ≠ p) (hlt : x < base) (w : Val) :
    EnvUnpack Q p ck base arity vs (ρs.insert x w) (ρt.insert x w) := by
  obtain ⟨⟨v, hv, hasc⟩, hlen, hfld, hag⟩ := hU
  refine ⟨⟨v, by rw [Src.NatMap.get?_insert_ne ρs w hne.symm]; exact hv, hasc⟩, hlen, ?_, ?_⟩
  · intro i hi
    have hne' : base + i ≠ x := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt (Nat.le_add_right base i))
    rw [Src.NatMap.get?_insert_ne ρt w hne']
    exact hfld i hi
  · intro y hyp hyb
    rw [Src.NatMap.get?_insert, Src.NatMap.get?_insert]
    split
    · rfl
    · exact hag y hyp hyb

private theorem envUnpack_bindAll {Q : Program} {p : Var} {ck : Key.CtorKey} {base arity : Nat}
    {vs : List Val} :
    ∀ {ps : List Var} {ws : List Val} {ρs ρt : Env},
      EnvUnpack Q p ck base arity vs ρs ρt →
      ps.contains p = false → varBoundList ps ≤ base →
      EnvUnpack Q p ck base arity vs (bindAll ρs ps ws) (bindAll ρt ps ws)
  | [], _, _, _, hU, _, _ => hU
  | _ :: _, [], _, _, hU, _, _ => hU
  | q :: ps, w :: ws, ρs, ρt, hU, hnp, hb => by
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnp
    simp only [varBoundList, Nat.max_le] at hb
    simp only [bindAll]
    exact envUnpack_bindAll (envUnpack_insert hU hnp.1.symm (Nat.lt_of_succ_le hb.1) w) hnp.2 hb.2

private structure JEntryUnpack (Q : Program) (p : Var) (ci : CtorInfo) (base : Nat)
    (vs : List Val) (e₁ e₂ : JEntry) : Prop where
  id : e₂.id = e₁.id
  charged : e₂.charged = e₁.charged
  params : e₂.params = e₁.params
  isRec : e₂.isRec = e₁.isRec
  env : EnvUnpack Q p ci.key base ci.arity vs e₁.env e₂.env
  noP : e₁.params.contains p = false
  paramsB : varBoundList e₁.params ≤ base
  bodyO : onlyProjUse p ci e₁.body = true
  bodyB : varBoundCode e₁.body ≤ base
  body : e₂.body = substProjBody p ci.key ci.arity base e₁.body

private inductive StackUnpack (Q : Program) (p : Var) (ci : CtorInfo) (base : Nat) (vs : List Val) :
    List JEntry → List JEntry → Prop
  | same (J : List JEntry) : StackUnpack Q p ci base vs J J
  | cons {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry} :
      JEntryUnpack Q p ci base vs e₁ e₂ →
      StackUnpack Q p ci base vs r₁ r₂ →
      StackUnpack Q p ci base vs (e₁ :: r₁) (e₂ :: r₂)

private theorem StackUnpack.after {Q : Program} {p : Var} {ci : CtorInfo} {base : Nat}
    {vs : List Val} {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JEntryUnpack Q p ci base vs e₁ e₂) (hr : StackUnpack Q p ci base vs r₁ r₂) :
    StackUnpack Q p ci base vs (e₁.after r₁) (e₂.after r₂) := by
  simp only [JEntry.after, he.isRec]
  cases e₁.isRec with
  | false => exact hr
  | true =>
    exact .cons ⟨he.id, rfl, he.params, rfl, he.env, he.noP, he.paramsB, he.bodyO, he.bodyB,
      he.body⟩ hr

private theorem lookupJ_unpack {Q : Program} {p : Var} {ci : CtorInfo} {base : Nat} {vs : List Val}
    (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, StackUnpack Q p ci base vs J₁ J₂ →
      (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
      (∃ e r, lookupJ j J₁ = some (e, r) ∧ lookupJ j J₂ = some (e, r)) ∨
      (∃ e₁ r₁ e₂ r₂, lookupJ j J₁ = some (e₁, r₁) ∧ lookupJ j J₂ = some (e₂, r₂) ∧
        JEntryUnpack Q p ci base vs e₁ e₂ ∧ StackUnpack Q p ci base vs r₁ r₂)
  | _, _, .same J => by
    cases h : lookupJ j J with
    | none => exact .inl ⟨rfl, rfl⟩
    | some pair => exact .inr (.inl ⟨pair.1, pair.2, rfl, rfl⟩)
  | e₁ :: r₁, e₂ :: r₂, .cons he hrest => by
    simp only [lookupJ, he.id]
    split
    · exact .inr (.inr ⟨e₁, r₁, e₂, r₂, rfl, rfl, he, hrest⟩)
    · exact lookupJ_unpack j hrest

private theorem eval_substProjBody (Q : Program) (p : Var) (ci : CtorInfo) (base : Nat)
    (vs : List Val) :
    ∀ (k m : Nat) (c : Code) (ρs ρt : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      EnvUnpack Q p ci.key base ci.arity vs ρs ρt →
      onlyProjUse p ci c = true → varBoundCode c ≤ base →
      StackUnpack Q p ci base vs J₁ J₂ →
      eval Q k ρs J₁ c = eval Q k ρt J₂ (substProjBody p ci.key ci.arity base c) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
  intro m
  induction m using Nat.strongRecOn with
  | ind m ihm =>
  intro c ρs ρt J₁ J₂ hm hU hO hB hJ
  cases c with
  | trap => simp [substProjBody, eval_trap]
  | ret a =>
    simp only [onlyProjUse, Bool.not_eq_true'] at hO
    simp only [varBoundCode] at hB
    simp only [substProjBody, eval_ret, envUnpack_arg hU hO hB]
  | tcall g as =>
    simp only [onlyProjUse, Bool.not_eq_true'] at hO
    simp only [varBoundCode] at hB
    simp only [substProjBody, eval_tcall, envUnpack_args hU hO hB]
  | bind x r body =>
    simp only [varBoundCode, Nat.max_le] at hB
    have hxb : x < base := Nat.lt_of_succ_le hB.1
    have hSz : body.size + jweight J₁ < m := by simp [Code.size] at hm; omega
    cases r with
    | call g as =>
      simp only [onlyProjUse, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hO
      simp only [substProjBody, eval_bindCall, envUnpack_args hU hO.1.2 hB.2.1]
      cases evalArgs ρs as with
      | none => rfl
      | some ws =>
        simp only [Result.ofOption, Result.bind_ok]
        cases evalCall Q k g ws with
        | ok w =>
          simp only [Result.bind_ok]
          exact ihm _ hSz body (ρs.insert x w) (ρt.insert x w) J₁ J₂ (Nat.le_refl _)
            (envUnpack_insert hU hO.1.1 hxb w) hO.2 hB.2.2 hJ
        | timeout | resource _ | trap | stuck => rfl
    | proj y ck' i =>
      simp only [onlyProjUse, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hO
      simp only [substProjBody]
      by_cases hyp : y = p
      · subst hyp
        have hci : ck' = ci.key ∧ i < ci.arity := by
          rcases hO.1.2 with hne | hok
          · exact absurd rfl hne
          · exact hok
        simp only [beq_self_eq_true, hci.1, hci.2, decide_true, Bool.and_self, ↓reduceIte]
        rw [eval_bind_proj, eval_bind_arg]
        have ⟨⟨v, hv, hasc⟩, hlen, hfld, _⟩ := hU
        have hilt : i < vs.length := Nat.lt_of_lt_of_le hci.2 hlen
        have hget : vs[i]? = some vs[i] := List.getElem?_eq_getElem hilt
        simp only [evalRhs, hv, hasc, ↓reduceIte, hfld i hci.2, hget, Arg.eval,
          Result.ofOption, Result.bind_ok]
        exact ihm _ hSz body (ρs.insert x vs[i]) (ρt.insert x vs[i]) J₁ J₂ (Nat.le_refl _)
          (envUnpack_insert hU hO.1.1 hxb vs[i]) hO.2 hB.2.2 hJ
      · simp only [beq_eq_false_iff_ne.mpr hyp, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [eval_bind_proj, eval_bind_proj]
        have heq : evalRhs Q ρt (.proj y ck' i) = evalRhs Q ρs (.proj y ck' i) :=
          envUnpack_rhs hU (by simp [rhsUsesVar, hyp]) hB.2.1
        rw [heq]
        cases evalRhs Q ρs (.proj y ck' i) with
        | ok w =>
          simp only [Result.bind_ok]
          exact ihm _ hSz body (ρs.insert x w) (ρt.insert x w) J₁ J₂ (Nat.le_refl _)
            (envUnpack_insert hU hO.1.1 hxb w) hO.2 hB.2.2 hJ
        | timeout | resource _ | trap | stuck => rfl
    | arg _ | ctor _ _ | prim _ _ =>
      simp only [onlyProjUse, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hO
      simp only [substProjBody]
      rw [eval_bindRhs _ _ _ _ _ _ _ (fun _ _ h => by cases h),
          eval_bindRhs _ _ _ _ _ _ _ (fun _ _ h => by cases h),
          envUnpack_rhs hU hO.1.2 hB.2.1]
      cases evalRhs Q ρs _ with
      | ok w =>
        simp only [Result.bind_ok]
        exact ihm _ hSz body (ρs.insert x w) (ρt.insert x w) J₁ J₂ (Nat.le_refl _)
          (envUnpack_insert hU hO.1.1 hxb w) hO.2 hB.2.2 hJ
      | timeout | resource _ | trap | stuck => rfl
  | jp j ps rec b body =>
    simp only [onlyProjUse, Bool.and_eq_true, Bool.not_eq_true'] at hO
    simp only [varBoundCode, Nat.max_le] at hB
    simp only [substProjBody]
    rw [eval_jp, eval_jp]
    have hSz : body.size + jweight (⟨j, false, ρs, ps, b, rec⟩ :: J₁) < m := by
      simp only [Code.size] at hm
      simp only [jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega
    exact ihm _ hSz body ρs ρt _ _ (Nat.le_refl _) hU hO.2 hB.2.2
      (.cons ⟨rfl, rfl, rfl, rfl, hU, hO.1.1, hB.1, hO.1.2, hB.2.1, rfl⟩ hJ)
  | jmp j as =>
    simp only [onlyProjUse, Bool.not_eq_true'] at hO
    simp only [varBoundCode] at hB
    simp only [substProjBody]
    rw [eval_jmp, eval_jmp, envUnpack_args hU hO hB]
    rcases lookupJ_unpack j hJ with ⟨h1, h2⟩ | ⟨e, r, h1, h2⟩ | ⟨e₁, r₁, e₂, r₂, h1, h2, he, hr⟩
    · rw [h1, h2]
    · rw [h1, h2]
    · rw [h1, h2]
      cases evalArgs ρs as with
      | none => rfl
      | some ws =>
        simp only [Result.ofOption, Result.bind_ok, jumpTo, he.params, he.charged]
        by_cases hlen : ws.length = e₁.params.length
        · simp only [hlen, ↓reduceIte, he.body]
          have hUe' := envUnpack_bindAll (ws := ws) he.env he.noP he.paramsB
          have hJ' := StackUnpack.after he hr
          cases hch : e₁.charged with
          | true =>
            cases k with
            | zero => rfl
            | succ k0 =>
              simp only [Sem.later_succ]
              exact ihk k0 (Nat.lt_succ_self _) _ e₁.body _ _ _ _ (Nat.le_refl _) hUe' he.bodyO
                he.bodyB hJ'
          | false =>
            have hlw := lookupJ_weight j h1
            have haf := JEntry.jweight_after e₁ r₁
            have hlt : e₁.body.size + jweight (e₁.after r₁) < m := by
              simp only [Code.size] at hm
              simp only [JEntry.weight, hch, Bool.false_eq_true, ↓reduceIte] at hlw
              omega
            exact ihm _ hlt e₁.body _ _ _ _ (Nat.le_refl _) hUe' he.bodyO he.bodyB hJ'
        · simp only [hlen, ↓reduceIte]
  | case y alts d =>
    simp only [onlyProjUse, Bool.and_eq_true, bne_iff_ne] at hO
    simp only [varBoundCode, Nat.max_le] at hB
    simp only [substProjBody]
    rw [eval_case, eval_case, hU.2.2.2 y hO.1.1 (Nat.lt_of_succ_le hB.1)]
    cases ρs.get? y with
    | none => rfl
    | some w =>
      simp only [Result.ofOption, Result.bind_ok]
      cases w.asCtor Q.known with
      | none => rfl
      | some pair =>
        simp only
        have hAlts : ∀ as', onlyProjUseAlts p ci as' = true → varBoundAlts as' ≤ base →
            Code.altsSize as' + Code.optSize d + jweight J₁ < m →
            evalAlts Q k ρs J₁ pair.1 as' d =
              evalAlts Q k ρt J₂ pair.1 (substProjBodyAlts p ci.key ci.arity base as')
                (substProjBodyOpt p ci.key ci.arity base d) := by
          intro as'
          induction as' with
          | nil =>
            intro _ _ hsz
            simp only [substProjBodyAlts]; rw [evalAlts_nil, evalAlts_nil]
            cases d with
            | none => rfl
            | some dc =>
              simp only [substProjBodyOpt]
              exact ihm _ (by simp [Code.optSize] at hsz; omega) dc ρs ρt J₁ J₂ (Nat.le_refl _)
                hU hO.2 hB.2.2 hJ
          | cons a rest ihR =>
            intro hOa hBa hsz
            cases a with
            | mk ak ab =>
              simp only [onlyProjUseAlts, Bool.and_eq_true] at hOa
              simp only [varBoundAlts, Nat.max_le] at hBa
              simp only [substProjBodyAlts]; rw [evalAlts_cons, evalAlts_cons]
              split
              · exact ihm _ (by simp [Code.altsSize] at hsz; omega) ab ρs ρt J₁ J₂ (Nat.le_refl _)
                  hU hOa.1 hBa.1 hJ
              · exact ihR hOa.2 hBa.2 (by simp [Code.altsSize] at hsz; omega)
        exact hAlts alts hO.1.2 hB.2.1 (by simp [Code.size] at hm; omega)

/-! ## 4. Single-join unpacking (`eval_rewriteProjJmp` & `eval_tryUnpackOne`) -/

private def CenvOk (_Q : Program) (cenv : CtorEnv) (ρ : Env) : Prop :=
  ∀ w ci es, (w, ci, es) ∈ cenv →
    1 ≤ ci.arity ∧ ci.key ≠ .arr ∧ es.length = ci.arity ∧
    ∃ vs, evalArgs ρ es = some vs ∧ ρ.get? w = some (.ctor ci vs)

private theorem lookupCtor_mem :
    ∀ {cenv : CtorEnv} {x : Var} {ci : CtorInfo} {es : List Arg},
      lookupCtor x cenv = some (ci, es) → (x, ci, es) ∈ cenv
  | [], _, _, _, h => by simp [lookupCtor] at h
  | (w, ci', es') :: rest, x, ci, es, h => by
    simp only [lookupCtor] at h
    split at h
    · next hwx =>
      simp only [beq_iff_eq] at hwx
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; subst hwx; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookupCtor_mem h)

private theorem arg_eval_insert_ne {ρ : Env} {x : Var} {v : Val} {a : Arg}
    (h : argUsesVar x a = false) : a.eval (ρ.insert x v) = a.eval ρ := by
  cases a with
  | lit _ | erased => rfl
  | var y =>
    simp only [argUsesVar, beq_eq_false_iff_ne] at h
    exact Src.NatMap.get?_insert_ne ρ v h

private theorem evalArgs_insert_ne {ρ : Env} {x : Var} {v : Val} :
    ∀ {as : List Arg}, argsUseVar x as = false → evalArgs (ρ.insert x v) as = evalArgs ρ as
  | [], _ => rfl
  | a :: rest, h => by
    simp only [argsUseVar, Bool.or_eq_false_iff] at h
    simp only [evalArgs, arg_eval_insert_ne h.1, evalArgs_insert_ne h.2]

private theorem evalArgs_bindAll_not_mem {ps : List Var} {vs : List Val} {ρ : Env} :
    ∀ {es : List Arg}, ps.any (fun p => argsUseVar p es) = false →
      evalArgs (bindAll ρ ps vs) es = evalArgs ρ es
  | [], _ => rfl
  | a :: rest, h => by
    have ha : ps.any (fun p => argUsesVar p a) = false := by
      cases h1 : ps.any (fun p => argUsesVar p a) with
      | false => rfl
      | true =>
        obtain ⟨q, hq, hqa⟩ := List.any_eq_true.mp h1
        have : ps.any (fun r => argsUseVar r (a :: rest)) = true :=
          List.any_eq_true.mpr ⟨q, hq, by simp [argsUseVar, hqa]⟩
        rw [this] at h; cases h
    have hr : ps.any (fun p => argsUseVar p rest) = false := by
      cases h1 : ps.any (fun p => argsUseVar p rest) with
      | false => rfl
      | true =>
        obtain ⟨q, hq, hqr⟩ := List.any_eq_true.mp h1
        have : ps.any (fun r => argsUseVar r (a :: rest)) = true :=
          List.any_eq_true.mpr ⟨q, hq, by simp [argsUseVar, hqr]⟩
        rw [this] at h; cases h
    have haEq : a.eval (bindAll ρ ps vs) = a.eval ρ := by
      cases a with
      | lit _ | erased => rfl
      | var y =>
        apply bindAll_get?_of_not_mem
        intro hm
        have : ps.any (fun q => argUsesVar q (.var y)) = true :=
          List.any_eq_true.mpr ⟨y, hm, by simp [argUsesVar]⟩
        rw [this] at ha; cases ha
    simp only [evalArgs, haEq, evalArgs_bindAll_not_mem hr]

private theorem cenvOk_kill {Q : Program} {cenv : CtorEnv} {ρ : Env} (hC : CenvOk Q cenv ρ)
    (x : Var) (v : Val) : CenvOk Q (cenvKill cenv x) (ρ.insert x v) := by
  intro w ci es hm
  simp only [cenvKill, List.mem_filter, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hm
  obtain ⟨hmem, hne, hnu⟩ := hm
  obtain ⟨ha, harr, hlen, vs, hev, hget⟩ := hC w ci es hmem
  exact ⟨ha, harr, hlen, vs, by rw [evalArgs_insert_ne hnu]; exact hev,
    by rw [Src.NatMap.get?_insert_ne ρ v hne]; exact hget⟩

private theorem cenvOk_bindProj {Q : Program} {cenv : CtorEnv} {ρ : Env} (hC : CenvOk Q cenv ρ)
    (x : Var) (ci : CtorInfo) (es : List Arg) {vs : List Val} (hev : evalArgs ρ es = some vs) :
    CenvOk Q (cenvBindProj Q.known cenv x ci es) (ρ.insert x (.ctor ci vs)) := by
  unfold cenvBindProj
  split
  · next hcond =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne,
      decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨⟨⟨hnu, hlen⟩, ha1⟩, _⟩, harr⟩, _⟩ := hcond
    intro w ci' es' hm
    rcases List.mem_cons.mp hm with heq | htail
    · cases heq
      exact ⟨ha1, harr, hlen, vs, by rw [evalArgs_insert_ne hnu]; exact hev,
        Src.NatMap.get?_insert_self ρ x _⟩
    · exact cenvOk_kill hC x (.ctor ci vs) w ci' es' htail
  · exact cenvOk_kill hC x (.ctor ci vs)

private theorem eval_emitProjJmp (Q : Program) (k : Nat) (y : Var) (ck : Key.CtorKey) (base : Nat)
    (j : JoinId) (v : Val) (vs : List Val) (J : List JEntry)
    (hy : y < base) (hasc : v.asCtor Q.known = some (ck, vs)) :
    ∀ (rem idx : Nat) (acc : List Arg) (ρ : Env),
      ρ.get? y = some v →
      idx + rem ≤ vs.length →
      evalArgs ρ acc.reverse = some (vs.take idx) →
      (∀ a ∈ acc, ∀ z, a = .var z → z < base + idx) →
      eval Q k ρ J (emitProjJmp y ck base j rem idx acc) =
        match lookupJ j J with
        | some (e, rest) => jumpTo Q k e rest (vs.take (idx + rem))
        | none => .stuck
  | 0, idx, acc, ρ, _, _, hacc, _ => by
    simp only [emitProjJmp, Nat.add_zero]
    rw [eval_jmp, hacc]
    cases lookupJ j J <;> rfl
  | rem + 1, idx, acc, ρ, hρy, hle, hacc, hlt => by
    simp only [emitProjJmp]
    rw [eval_bind_proj]
    have hget : vs[idx]? = some vs[idx] := List.getElem?_eq_getElem (by omega)
    simp only [evalRhs, hρy, hasc, ↓reduceIte, hget, Result.ofOption, Result.bind_ok]
    have hneY : y ≠ base + idx := Nat.ne_of_lt (Nat.lt_of_lt_of_le hy (Nat.le_add_right base idx))
    have hρy' : (ρ.insert (base + idx) vs[idx]).get? y = some v := by
      rw [Src.NatMap.get?_insert_ne ρ _ hneY]; exact hρy
    have hacc_ne : evalArgs (ρ.insert (base + idx) vs[idx]) acc.reverse = some (vs.take idx) := by
      rw [← hacc]
      have harg : ∀ l : List Arg, (∀ a ∈ l, ∀ z, a = .var z → z < base + idx) →
          evalArgs (ρ.insert (base + idx) vs[idx]) l = evalArgs ρ l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a rest ih =>
          have ha : a.eval (ρ.insert (base + idx) vs[idx]) = a.eval ρ := by
            cases a with
            | lit _ | erased => rfl
            | var z =>
              have hz := hl (.var z) List.mem_cons_self z rfl
              have hnez : z ≠ base + idx := Nat.ne_of_lt hz
              exact Src.NatMap.get?_insert_ne ρ _ hnez
          simp only [evalArgs, ha, ih (fun a' ha' => hl a' (List.mem_cons_of_mem _ ha'))]
      exact harg acc.reverse fun a ha => hlt a (List.mem_reverse.mp ha)
    have hacc' : evalArgs (ρ.insert (base + idx) vs[idx])
        ((.var (base + idx) :: acc).reverse) = some (vs.take (idx + 1)) := by
      rw [List.reverse_cons]
      have happ : ∀ (l : List Arg) (ws : List Val) (a : Arg) (w : Val) (ρ' : Env),
          evalArgs ρ' l = some ws → a.eval ρ' = some w →
          evalArgs ρ' (l ++ [a]) = some (ws ++ [w]) := by
        intro l
        induction l with
        | nil => intro ws a w ρ' hl ha; simp [evalArgs] at hl; subst hl; simp [evalArgs, ha]
        | cons hd tl ih =>
          intro ws a w ρ' hl ha
          simp only [List.cons_append, evalArgs] at hl ⊢
          cases hhd : hd.eval ρ' with
          | none => simp [hhd] at hl
          | some w0 =>
            cases htl : evalArgs ρ' tl with
            | none => simp [hhd, htl] at hl
            | some ws0 =>
              simp only [hhd, htl, Option.some.injEq] at hl
              subst hl
              rw [ih ws0 a w ρ' htl ha]
              rfl
      rw [happ _ _ _ vs[idx] _ hacc_ne (by simp [Arg.eval, Src.NatMap.get?_insert_self]),
        List.take_add_one, hget, Option.toList_some]
    have hlt' : ∀ a ∈ (.var (base + idx) :: acc), ∀ z, a = .var z → z < base + (idx + 1) := by
      intro a ha z hz
      rcases List.mem_cons.mp ha with rfl | hmem
      · injection hz with hz; subst hz; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hlt a hmem z hz)
    have hsum : idx + 1 + rem = idx + (rem + 1) := by omega
    rw [← hsum]
    exact eval_emitProjJmp Q k y ck base j v vs J hy hasc rem (idx + 1)
      (.var (base + idx) :: acc) (ρ.insert (base + idx) vs[idx]) hρy' (by omega) hacc' hlt'

private def JEntryRew (Q : Program) (jTarget : JoinId) (ci : CtorInfo) (base : Nat)
    (e₁ e₂ : JEntry) : Prop :=
  e₂.id = e₁.id ∧ e₁.id ≠ jTarget ∧ e₂.charged = e₁.charged ∧ e₂.env = e₁.env ∧
  e₂.params = e₁.params ∧ e₂.isRec = e₁.isRec ∧
  ∃ cenv, CenvOk Q cenv e₁.env ∧
    (∀ w ci' es, (w, ci', es) ∈ cenv →
      e₁.params.contains w = false ∧ e₁.params.any (fun q => argsUseVar q es) = false) ∧
    checkProjJmps jTarget e₁.body = true ∧ varBoundCode e₁.body ≤ base ∧
    e₂.body = rewriteProjJmp Q.known jTarget ci base cenv e₁.body

private inductive StackRew (Q : Program) (jTarget : JoinId) (p : Var) (ci : CtorInfo)
    (base : Nat) (ρ₀ : Env) (b : Code) (J₀ : List JEntry) : List JEntry → List JEntry → Prop
  | head :
      StackRew Q jTarget p ci base ρ₀ b J₀
        (⟨jTarget, false, ρ₀, [p], b, false⟩ :: J₀)
        (⟨jTarget, false, ρ₀, fieldVars base ci.arity,
          substProjBody p ci.key ci.arity base b, false⟩ :: J₀)
  | cons {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry} :
      JEntryRew Q jTarget ci base e₁ e₂ →
      StackRew Q jTarget p ci base ρ₀ b J₀ r₁ r₂ →
      StackRew Q jTarget p ci base ρ₀ b J₀ (e₁ :: r₁) (e₂ :: r₂)

private theorem StackRew.after {Q : Program} {jTarget : JoinId} {p : Var} {ci : CtorInfo}
    {base : Nat} {ρ₀ : Env} {b : Code} {J₀ : List JEntry}
    {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JEntryRew Q jTarget ci base e₁ e₂)
    (hr : StackRew Q jTarget p ci base ρ₀ b J₀ r₁ r₂) :
    StackRew Q jTarget p ci base ρ₀ b J₀ (e₁.after r₁) (e₂.after r₂) := by
  obtain ⟨hid, hne, _, henv, hps, hrec, hrest⟩ := he
  simp only [JEntry.after, hrec]
  cases e₁.isRec with
  | false => exact hr
  | true => exact .cons ⟨hid, hne, rfl, henv, hps, rfl, hrest⟩ hr

private theorem lookupJ_rew {Q : Program} {jTarget : JoinId} {p : Var} {ci : CtorInfo}
    {base : Nat} {ρ₀ : Env} {b : Code} {J₀ : List JEntry} (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, StackRew Q jTarget p ci base ρ₀ b J₀ J₁ J₂ →
      (j = jTarget ∧
        lookupJ j J₁ = some (⟨jTarget, false, ρ₀, [p], b, false⟩, J₀) ∧
        lookupJ j J₂ = some (⟨jTarget, false, ρ₀, fieldVars base ci.arity,
          substProjBody p ci.key ci.arity base b, false⟩, J₀)) ∨
      (j ≠ jTarget ∧
        ((lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
         (∃ e r, lookupJ j J₁ = some (e, r) ∧ lookupJ j J₂ = some (e, r)) ∨
         (∃ e₁ r₁ e₂ r₂, lookupJ j J₁ = some (e₁, r₁) ∧ lookupJ j J₂ = some (e₂, r₂) ∧
           JEntryRew Q jTarget ci base e₁ e₂ ∧
           StackRew Q jTarget p ci base ρ₀ b J₀ r₁ r₂)))
  | _, _, .head => by
    by_cases hj : j = jTarget
    · subst hj; exact .inl ⟨rfl, by simp [lookupJ], by simp [lookupJ]⟩
    · right
      refine ⟨hj, ?_⟩
      simp only [lookupJ, Ne.symm hj, ↓reduceIte]
      cases lookupJ j J₀ with
      | none => exact .inl ⟨rfl, rfl⟩
      | some pair => exact .inr (.inl ⟨pair.1, pair.2, rfl, rfl⟩)
  | e₁ :: r₁, e₂ :: r₂, .cons he hrest => by
    by_cases hje : j = e₁.id
    · subst hje
      right
      refine ⟨he.2.1, .inr (.inr ⟨e₁, r₁, e₂, r₂, ?_, ?_, he, hrest⟩)⟩
      · simp [lookupJ]
      · simp [lookupJ, he.1]
    · simp only [lookupJ, he.1, Ne.symm hje, ↓reduceIte]
      exact lookupJ_rew j hrest

private theorem eval_rewriteProjJmp (Q : Program) (jTarget : JoinId) (p : Var) (ci : CtorInfo)
    (base : Nat) (ρ₀ : Env) (b : Code) (J₀ : List JEntry)
    (ha1 : 1 ≤ ci.arity) (hbO : onlyProjUse p ci b = true)
    (hbS : strictlyProjects p ci.key (ci.arity - 1) (b.size + 1) [] b = true)
    (hbB : varBoundCode b ≤ base) :
    ∀ (k m : Nat) (c : Code) (ρ : Env) (cenv : CtorEnv) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      CenvOk Q cenv ρ → checkProjJmps jTarget c = true → varBoundCode c ≤ base →
      StackRew Q jTarget p ci base ρ₀ b J₀ J₁ J₂ →
      Result.Refines Eq (eval Q k ρ J₁ c)
        (eval Q k ρ J₂ (rewriteProjJmp Q.known jTarget ci base cenv c)) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
  intro m
  induction m using Nat.strongRecOn with
  | ind m ihm =>
  intro c ρ cenv J₁ J₂ hm hC hChk hB hJ
  have hjumpVal : ∀ (v : Val) (vs : List Val), v.asCtor Q.known = some (ci.key, vs) →
      ci.arity ≤ vs.length →
      eval Q k (ρ₀.insert p v) J₀ b =
        eval Q k (bindAll ρ₀ (fieldVars base ci.arity) (vs.take ci.arity)) J₀
          (substProjBody p ci.key ci.arity base b) := by
    intro v vs hasc hlen
    have hU : EnvUnpack Q p ci.key base ci.arity vs (ρ₀.insert p v)
        (bindAll ρ₀ (fieldVars base ci.arity) (vs.take ci.arity)) := by
      refine ⟨⟨v, Src.NatMap.get?_insert_self ρ₀ p v, hasc⟩, hlen, ?_, ?_⟩
      · intro i hi
        rw [fieldVars, bindAll_map_add_get? ci.arity base (vs.take ci.arity) ρ₀ i hi
          (by simp [hlen]), List.getElem?_take_of_lt hi]
      · intro y hyp hyb
        rw [bindAll_fieldVars_get?_lt ρ₀ base ci.arity (vs.take ci.arity) hyb,
          Src.NatMap.get?_insert_ne ρ₀ v hyp]
    exact eval_substProjBody Q p ci base vs k _ b _ _ J₀ J₀ (Nat.le_refl _) hU hbO hbB (.same J₀)
  cases c with
  | trap => simp [rewriteProjJmp, eval_trap]; exact .trap
  | ret a => simp [rewriteProjJmp, eval_ret]; exact Result.Refines.refl fun _ => rfl
  | tcall g as => simp [rewriteProjJmp, eval_tcall]; exact Result.Refines.refl fun _ => rfl
  | bind x r body =>
    simp only [checkProjJmps] at hChk
    simp only [varBoundCode, Nat.max_le] at hB
    have hSz : body.size + jweight J₁ < m := by simp [Code.size] at hm; omega
    cases r with
    | call g as =>
      simp only [rewriteProjJmp, eval_bindCall]
      cases evalArgs ρ as with
      | none => exact .stuck
      | some ws =>
        simp only [Result.ofOption, Result.bind_ok]
        cases evalCall Q k g ws with
        | ok w =>
          simp only [Result.bind_ok]
          exact ihm _ hSz body (ρ.insert x w) (cenvKill cenv x) J₁ J₂ (Nat.le_refl _)
            (cenvOk_kill hC x w) hChk hB.2.2 hJ
        | timeout => exact .timeout
        | resource e => exact .resource e
        | trap => exact .trap
        | stuck => exact .stuck
    | ctor ci' es =>
      simp only [rewriteProjJmp]
      rw [eval_bind_ctor, eval_bind_ctor]
      cases hev : evalArgs ρ es with
      | none => simp [evalRhs, hev]; exact .stuck
      | some ws =>
        simp only [evalRhs, hev]
        split
        · simp only [Result.bind_ok]
          exact ihm _ hSz body (ρ.insert x (.ctor ci' ws))
            (cenvBindProj Q.known cenv x ci' es) J₁ J₂ (Nat.le_refl _)
            (cenvOk_bindProj hC x ci' es hev) hChk hB.2.2 hJ
        · exact .stuck
    | arg _ | proj _ _ _ | prim _ _ =>
      simp only [rewriteProjJmp]
      rw [eval_bindRhs _ _ _ _ _ _ _ (fun _ _ h => by cases h),
          eval_bindRhs _ _ _ _ _ _ _ (fun _ _ h => by cases h)]
      cases evalRhs Q ρ _ with
      | ok w =>
        simp only [Result.bind_ok]
        exact ihm _ hSz body (ρ.insert x w) (cenvKill cenv x) J₁ J₂ (Nat.le_refl _)
          (cenvOk_kill hC x w) hChk hB.2.2 hJ
      | timeout => exact .timeout
      | resource e => exact .resource e
      | trap => exact .trap
      | stuck => exact .stuck
  | jp j ps rec b' body =>
    simp only [checkProjJmps, Bool.and_eq_true, bne_iff_ne] at hChk
    simp only [varBoundCode, Nat.max_le] at hB
    simp only [rewriteProjJmp]
    rw [eval_jp, eval_jp]
    have hSz : body.size + jweight (⟨j, false, ρ, ps, b', rec⟩ :: J₁) < m := by
      simp only [Code.size] at hm
      simp only [jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega
    have hCD : ∀ w ci' es, (w, ci', es) ∈ cenvKillAll cenv ps →
        ps.contains w = false ∧ ps.any (fun q => argsUseVar q es) = false := by
      intro w ci' es hm'
      simp only [cenvKillAll, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm'
      exact hm'.2
    have hCOk' : CenvOk Q (cenvKillAll cenv ps) ρ := by
      intro w ci' es hm'
      simp only [cenvKillAll, List.mem_filter] at hm'
      exact hC w ci' es hm'.1
    exact ihm _ hSz body ρ cenv _ _ (Nat.le_refl _) hC hChk.2 hB.2.2
      (.cons ⟨rfl, hChk.1.1, rfl, rfl, rfl, rfl, cenvKillAll cenv ps, hCOk', hCD,
        hChk.1.2, hB.2.1, rfl⟩ hJ)
  | jmp j as =>
    simp only [rewriteProjJmp]
    rcases lookupJ_rew j hJ with ⟨rfl, h1, h2⟩ | ⟨hne, hrest⟩
    · simp only [checkProjJmps, beq_self_eq_true, ↓reduceIte] at hChk ⊢
      cases as with
      | nil => simp at hChk
      | cons a rest =>
        cases rest with
        | cons _ _ => simp at hChk
        | nil =>
          cases a with
          | lit _ | erased => simp at hChk
          | var y =>
            have hyB : y < base := by
              simp only [varBoundCode, varBoundArgs, varBoundArg, Nat.max_le] at hB
              exact Nat.lt_of_succ_le hB.1
            have hFallback : Result.Refines Eq (eval Q k ρ J₁ (.jmp j [.var y]))
                (eval Q k ρ J₂ (emitProjJmp y ci.key base j ci.arity 0 [])) := by
              rw [eval_jmp, h1]
              cases hρy : ρ.get? y with
              | none => simp [evalArgs, Arg.eval, hρy]; exact .stuck
              | some v =>
                simp only [evalArgs, Arg.eval, hρy, Result.ofOption, Result.bind_ok, jumpTo,
                  List.length_cons, List.length_nil, ↓reduceIte, Bool.false_eq_true, bindAll,
                  JEntry.after]
                cases hasc : v.asCtor Q.known with
                | none =>
                  rw [strictlyProjects_stuck Q k p ci.key (ci.arity - 1) v
                    (fun _ hc => by rw [hasc] at hc; cases hc)
                    (b.size + 1) [] b (ρ₀.insert p v) J₀ hbS
                    (Src.NatMap.get?_insert_self ρ₀ p v) (.nil J₀)]
                  exact .stuck
                | some pair =>
                  obtain ⟨ck', vs⟩ := pair
                  by_cases hgood : ck' = ci.key ∧ ci.arity ≤ vs.length
                  · obtain ⟨rfl, hlen⟩ := hgood
                    rw [eval_emitProjJmp Q k y ci.key base j v vs J₂ hyB hasc ci.arity 0 [] ρ hρy
                      (by omega) rfl (fun _ hm => by cases hm), h2]
                    simp only [jumpTo, fieldVars_length, Nat.zero_add, List.length_take,
                      Nat.min_eq_left hlen, ↓reduceIte, Bool.false_eq_true, JEntry.after]
                    rw [hjumpVal v vs hasc hlen]
                    exact Result.Refines.refl fun _ => rfl
                  · rw [strictlyProjects_stuck Q k p ci.key (ci.arity - 1) v
                      (fun fs hc => by
                        rw [hasc] at hc; injection hc with hpair
                        have hck : ck' = ci.key := congrArg Prod.fst hpair
                        have hfs : vs = fs := congrArg Prod.snd hpair
                        subst hfs
                        by_cases hlt : ci.arity ≤ vs.length
                        · exact absurd ⟨hck, hlt⟩ hgood
                        · omega)
                      (b.size + 1) [] b (ρ₀.insert p v) J₀ hbS
                      (Src.NatMap.get?_insert_self ρ₀ p v) (.nil J₀)]
                    exact .stuck
            dsimp only
            cases hl : lookupCtor y cenv with
            | none => exact hFallback
            | some pair =>
              obtain ⟨ci', es⟩ := pair
              dsimp only
              by_cases hci : ci' = ci
              · subst hci
                simp only [beq_self_eq_true, ↓reduceIte]
                obtain ⟨_, _, hlen, vs, hev, hget⟩ := hC y ci' es (lookupCtor_mem hl)
                have hvlen : vs.length = ci'.arity := (evalArgs_length hev).trans hlen
                rw [eval_jmp, eval_jmp, h1, h2]
                simp only [evalArgs, Arg.eval, hget, hev, Result.ofOption, Result.bind_ok,
                  jumpTo, fieldVars_length, List.length_cons, List.length_nil, hvlen, ↓reduceIte,
                  Bool.false_eq_true, bindAll, JEntry.after]
                have htake : vs.take ci'.arity = vs := List.take_of_length_le (by omega)
                rw [hjumpVal (.ctor ci' vs) vs rfl (by omega), htake]
                exact Result.Refines.refl fun _ => rfl
              · simp only [beq_eq_false_iff_ne.mpr hci, Bool.false_eq_true, ↓reduceIte]
                exact hFallback
    · simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
      rw [eval_jmp, eval_jmp]
      rcases hrest with ⟨h1, h2⟩ | ⟨e, r, h1, h2⟩ | ⟨e₁, r₁, e₂, r₂, h1, h2, he, hr⟩
      · rw [h1, h2]; exact .stuck
      · rw [h1, h2]; exact Result.Refines.refl fun _ => rfl
      · rw [h1, h2]
        cases evalArgs ρ as with
        | none => exact .stuck
        | some ws =>
          have hJ' := StackRew.after he hr
          obtain ⟨_, _, hch, henv, hps, _, cenvE, hCOkE, hCDisjE, hChkE, hBE, hbodyE⟩ := he
          simp only [Result.ofOption, Result.bind_ok, jumpTo, hps, hch, henv]
          by_cases hlen : ws.length = e₁.params.length
          · simp only [hlen, ↓reduceIte, hbodyE]
            have hCOk' : CenvOk Q cenvE (bindAll e₁.env e₁.params ws) := by
              intro w ci' es hm'
              obtain ⟨ha, harr, hle, vs, hev, hget⟩ := hCOkE w ci' es hm'
              obtain ⟨hnw, hnu⟩ := hCDisjE w ci' es hm'
              have hnm : w ∉ e₁.params := fun h => by
                have := List.contains_iff_mem.mpr h; rw [this] at hnw; cases hnw
              exact ⟨ha, harr, hle, vs, by rw [evalArgs_bindAll_not_mem hnu]; exact hev,
                by rw [bindAll_get?_of_not_mem hnm]; exact hget⟩
            cases hc : e₁.charged with
            | true =>
              cases k with
              | zero => exact .timeout
              | succ k0 =>
                simp only [Sem.later_succ]
                exact ihk k0 (Nat.lt_succ_self _) _ e₁.body _ cenvE _ _ (Nat.le_refl _)
                  hCOk' hChkE hBE hJ'
            | false =>
              have hlw := lookupJ_weight j h1
              have haf := JEntry.jweight_after e₁ r₁
              have hlt : e₁.body.size + jweight (e₁.after r₁) < m := by
                simp only [Code.size] at hm
                simp only [JEntry.weight, hc, Bool.false_eq_true, ↓reduceIte] at hlw
                omega
              exact ihm _ hlt e₁.body _ cenvE _ _ (Nat.le_refl _) hCOk' hChkE hBE hJ'
          · simp only [hlen, ↓reduceIte]; exact .stuck
  | case y alts d =>
    simp only [checkProjJmps, Bool.and_eq_true] at hChk
    simp only [varBoundCode, Nat.max_le] at hB
    simp only [rewriteProjJmp]
    rw [eval_case, eval_case]
    cases ρ.get? y with
    | none => exact .stuck
    | some w =>
      simp only [Result.ofOption, Result.bind_ok]
      cases w.asCtor Q.known with
      | none => exact .stuck
      | some pair =>
        simp only
        have hAlts : ∀ as', checkProjJmpsAlts jTarget as' = true → varBoundAlts as' ≤ base →
            Code.altsSize as' + Code.optSize d + jweight J₁ < m →
            Result.Refines Eq (evalAlts Q k ρ J₁ pair.1 as' d)
              (evalAlts Q k ρ J₂ pair.1
                (rewriteProjJmpAlts Q.known jTarget ci base cenv as')
                (rewriteProjJmpOpt Q.known jTarget ci base cenv d)) := by
          intro as'
          induction as' with
          | nil =>
            intro _ _ hsz
            simp only [rewriteProjJmpAlts]; rw [evalAlts_nil, evalAlts_nil]
            cases d with
            | none => exact .stuck
            | some dc =>
              simp only [rewriteProjJmpOpt]
              exact ihm _ (by simp [Code.optSize] at hsz; omega) dc ρ cenv J₁ J₂ (Nat.le_refl _)
                hC hChk.2 hB.2.2 hJ
          | cons a rest ihR =>
            intro hCa hBa hsz
            cases a with
            | mk ak ab =>
              simp only [checkProjJmpsAlts, Bool.and_eq_true] at hCa
              simp only [varBoundAlts, Nat.max_le] at hBa
              simp only [rewriteProjJmpAlts]; rw [evalAlts_cons, evalAlts_cons]
              split
              · exact ihm _ (by simp [Code.altsSize] at hsz; omega) ab ρ cenv J₁ J₂ (Nat.le_refl _)
                  hC hCa.1 hBa.1 hJ
              · exact ihR hCa.2 hBa.2 (by simp [Code.altsSize] at hsz; omega)
        exact hAlts alts hChk.1 hB.2.1 (by simp [Code.size] at hm; omega)

private theorem eval_tryUnpackOne (Q : Program) (k : Nat) (j : JoinId) (p : Var) (b c : Code)
    (nextV : Nat) (ρ : Env) (J : List JEntry) :
    Result.Refines Eq (eval Q k ρ J (.jp j [p] false b c))
      (eval Q k ρ J (tryUnpackOne Q.known j p b c nextV).1) := by
  unfold tryUnpackOne
  cases hi : inferProjCtor Q.known j [] c with
  | none => exact Result.Refines.refl fun _ => rfl
  | some ci =>
    dsimp only
    split
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
      obtain ⟨⟨⟨⟨⟨⟨ha1, _⟩, _⟩, _⟩, hbO⟩, hbS⟩, hcChk⟩ := hcond
      rw [eval_jp, eval_jp]
      have hbB : varBoundCode b ≤ max nextV (max (p + 1) (max (varBoundCode b) (varBoundCode c))) :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      have hcB : varBoundCode c ≤ max nextV (max (p + 1) (max (varBoundCode b) (varBoundCode c))) :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      exact eval_rewriteProjJmp Q j p ci _ ρ b J ha1 hbO hbS hbB k _ c ρ [] _ _
        (Nat.le_refl _) (fun _ _ _ hm => by cases hm) hcChk hcB .head
    · exact Result.Refines.refl fun _ => rfl

/-! ## 5. Bottom-up pass soundness (`unpackCode`, `run_call_sim`, `run_sim`) -/

private def JEntryPass (known : Lam.Known) (e₁ e₂ : JEntry) : Prop :=
  e₂.id = e₁.id ∧ e₂.charged = e₁.charged ∧ e₂.env = e₁.env ∧
  e₂.params = e₁.params ∧ e₂.isRec = e₁.isRec ∧
  ∃ nextV, e₂.body = (unpackCode known nextV e₁.body).1

private theorem JEntryPass.after {known : Lam.Known} {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JEntryPass known e₁ e₂) (hr : Forall2 (JEntryPass known) r₁ r₂) :
    Forall2 (JEntryPass known) (e₁.after r₁) (e₂.after r₂) := by
  obtain ⟨hid, _, henv, hps, hrec, nextV, hbody⟩ := he
  simp only [JEntry.after, hrec]
  cases e₁.isRec with
  | false => exact hr
  | true => exact .cons ⟨hid, rfl, henv, hps, rfl, nextV, hbody⟩ hr

private theorem lookupJ_pass {known : Lam.Known} (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 (JEntryPass known) J₁ J₂ →
      (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
      ∃ e₁ r₁ e₂ r₂, lookupJ j J₁ = some (e₁, r₁) ∧ lookupJ j J₂ = some (e₂, r₂) ∧
        JEntryPass known e₁ e₂ ∧ Forall2 (JEntryPass known) r₁ r₂
  | [], [], .nil => .inl ⟨rfl, rfl⟩
  | e₁ :: J₁, e₂ :: J₂, .cons he hrest => by
    simp only [lookupJ, he.1]
    split
    · exact .inr ⟨e₁, J₁, e₂, J₂, rfl, rfl, he, hrest⟩
    · exact lookupJ_pass j hrest

private theorem eval_unpackCode_step (P : Program) (k : Nat)
    (hCall : ∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (unpackProg P) k g vs))
    (hSmall : ∀ k0, k = k0 + 1 → ∀ c nextV ρ J₁ J₂,
      Forall2 (JEntryPass P.known) J₁ J₂ →
      Result.Refines Eq (eval P k0 ρ J₁ c)
        (eval (unpackProg P) k0 ρ J₂ (unpackCode P.known nextV c).1)) :
    ∀ m c nextV ρ J₁ J₂, c.size + jweight J₁ ≤ m →
      Forall2 (JEntryPass P.known) J₁ J₂ →
      Result.Refines Eq (eval P k ρ J₁ c)
        (eval (unpackProg P) k ρ J₂ (unpackCode P.known nextV c).1) := by
  let Q := unpackProg P
  intro m
  induction m with
  | zero => intro c _ _ J₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c nextV ρ J₁ J₂ hm hJ
    cases c with
    | bind x r body =>
      have hSz : body.size + jweight J₁ ≤ m := by simp [Code.size] at hm; omega
      simp only [unpackCode]
      cases r with
      | call g as =>
        rw [eval_bindCall, eval_bindCall]
        cases evalArgs ρ as with
        | none => exact .stuck
        | some ws =>
          simp only [Result.ofOption, Result.bind_ok]
          have hcr := hCall g ws
          generalize evalCall P k g ws = r1 at hcr ⊢
          generalize evalCall Q k g ws = r2 at hcr ⊢
          cases hcr with
          | stuck => exact .stuck
          | timeout => exact .timeout
          | resource e => exact .resource e
          | trap => exact .trap
          | ok hv =>
            subst hv
            simp only [Result.bind_ok]
            exact ih body nextV (ρ.insert x _) J₁ J₂ hSz hJ
      | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
        rw [eval_bindRhs _ _ _ _ _ _ _ (fun _ _ h => by cases h),
            eval_bindRhs _ _ _ _ _ _ _ (fun _ _ h => by cases h), evalRhs_unpackProg]
        cases evalRhs P ρ _ with
        | ok w =>
          simp only [Result.bind_ok]
          exact ih body nextV (ρ.insert x w) J₁ J₂ hSz hJ
        | timeout => exact .timeout
        | resource e => exact .resource e
        | trap => exact .trap
        | stuck => exact .stuck
    | jp j ps rec b body =>
      have hSz : body.size + jweight (⟨j, false, ρ, ps, b, rec⟩ :: J₁) ≤ m := by
        simp only [Code.size] at hm
        simp only [jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega
      have hRec : Result.Refines Eq (eval P k ρ J₁ (.jp j ps rec b body))
          (eval Q k ρ J₂ (.jp j ps rec (unpackCode P.known nextV b).1
            (unpackCode P.known (unpackCode P.known nextV b).2 body).1)) := by
        rw [eval_jp, eval_jp]
        exact ih body (unpackCode P.known nextV b).2 ρ _ _ hSz
          (.cons ⟨rfl, rfl, rfl, rfl, rfl, nextV, rfl⟩ hJ)
      simp only [unpackCode]
      cases rec with
      | true => exact hRec
      | false =>
        cases ps with
        | nil => exact hRec
        | cons p rest =>
          cases rest with
          | cons _ _ => exact hRec
          | nil =>
            exact refines_eq_trans hRec
              (eval_tryUnpackOne Q k j p (unpackCode P.known nextV b).1
                (unpackCode P.known (unpackCode P.known nextV b).2 body).1
                (unpackCode P.known (unpackCode P.known nextV b).2 body).2 ρ J₂)
    | jmp j as =>
      simp only [unpackCode]
      rw [eval_jmp, eval_jmp]
      rcases lookupJ_pass j hJ with ⟨h1, h2⟩ | ⟨e₁, r₁, e₂, r₂, h1, h2, he, hr⟩
      · rw [h1, h2]; exact .stuck
      · rw [h1, h2]
        cases evalArgs ρ as with
        | none => exact .stuck
        | some ws =>
          have hJ' := JEntryPass.after he hr
          obtain ⟨_, hch, henv, hps, _, nextV', hbody⟩ := he
          simp only [Result.ofOption, Result.bind_ok, jumpTo, hps, hch, henv]
          by_cases hlen : ws.length = e₁.params.length
          · simp only [hlen, ↓reduceIte, hbody]
            cases hc : e₁.charged with
            | true =>
              cases k with
              | zero => exact .timeout
              | succ k0 =>
                simp only [Sem.later_succ]
                exact hSmall k0 rfl e₁.body nextV' (bindAll e₁.env e₁.params ws) _ _ hJ'
            | false =>
              have hlw := lookupJ_weight j h1
              have haf := JEntry.jweight_after e₁ r₁
              have hSz : e₁.body.size + jweight (e₁.after r₁) ≤ m := by
                simp only [Code.size] at hm
                simp only [JEntry.weight, hc, Bool.false_eq_true, ↓reduceIte] at hlw
                omega
              exact ih e₁.body nextV' (bindAll e₁.env e₁.params ws) _ _ hSz hJ'
          · simp only [hlen, ↓reduceIte]; exact .stuck
    | case y alts d =>
      simp only [unpackCode]
      rw [eval_case, eval_case, show Q.known = P.known from rfl]
      cases ρ.get? y with
      | none => exact .stuck
      | some w =>
        simp only [Result.ofOption, Result.bind_ok]
        cases w.asCtor P.known with
        | none => exact .stuck
        | some pair =>
          simp only
          have hAlts : ∀ as' nV, Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
              Result.Refines Eq (evalAlts P k ρ J₁ pair.1 as' d)
                (evalAlts Q k ρ J₂ pair.1 (unpackAlts P.known nV as').1
                  (unpackOpt P.known (unpackAlts P.known nV as').2 d).1) := by
            intro as'
            induction as' with
            | nil =>
              intro nV hsz
              simp only [unpackAlts]; rw [evalAlts_nil, evalAlts_nil]
              cases d with
              | none => exact .stuck
              | some dc =>
                simp only [unpackOpt]
                exact ih dc nV ρ J₁ J₂ (by simp [Code.optSize] at hsz; omega) hJ
            | cons a rest ihR =>
              intro nV hsz
              cases a with
              | mk ak ab =>
                simp only [unpackAlts]; rw [evalAlts_cons, evalAlts_cons]
                split
                · exact ih ab nV ρ J₁ J₂ (by simp [Code.altsSize] at hsz; omega) hJ
                · exact ihR (unpackCode P.known nV ab).2 (by simp [Code.altsSize] at hsz; omega)
          exact hAlts alts nextV (by simp [Code.size] at hm; omega)
    | ret a => simp only [unpackCode]; rw [eval_ret, eval_ret]; exact Result.Refines.refl fun _ => rfl
    | tcall g as =>
      simp only [unpackCode]; rw [eval_tcall, eval_tcall]
      cases evalArgs ρ as with
      | none => exact .stuck
      | some ws => exact hCall g ws
    | trap => simp only [unpackCode]; rw [eval_trap, eval_trap]; exact .trap

private theorem unpackProg_ind (P : Program) :
    ∀ k, (∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (unpackProg P) k g vs)) ∧
      (∀ c nextV ρ J₁ J₂, Forall2 (JEntryPass P.known) J₁ J₂ →
        Result.Refines Eq (eval P k ρ J₁ c)
          (eval (unpackProg P) k ρ J₂ (unpackCode P.known nextV c).1)) := by
  intro k
  induction k with
  | zero =>
    have hC : ∀ g vs, Result.Refines Eq (evalCall P 0 g vs) (evalCall (unpackProg P) 0 g vs) := by
      intro g vs; rw [evalCall_eq, evalCall_eq, unpackProg_fun?]
      cases P.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun, unpackFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]; exact .timeout
        · simp only [hlen, ↓reduceIte]; exact .stuck
    exact ⟨hC, fun c nextV ρ J₁ J₂ hJ =>
      eval_unpackCode_step P 0 hC (fun _ h => nomatch h) (c.size + jweight J₁)
        c nextV ρ J₁ J₂ (Nat.le_refl _) hJ⟩
  | succ k0 ih =>
    have hC : ∀ g vs, Result.Refines Eq (evalCall P (k0 + 1) g vs)
        (evalCall (unpackProg P) (k0 + 1) g vs) := by
      intro g vs; rw [evalCall_eq, evalCall_eq, unpackProg_fun?]
      cases P.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun, unpackFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte, Sem.later_succ]; exact ih.2 fd.body _ _ [] [] .nil
        · simp only [hlen, ↓reduceIte]; exact .stuck
    exact ⟨hC, fun c nextV ρ J₁ J₂ hJ =>
      eval_unpackCode_step P (k0 + 1) hC (fun k' hk => by cases hk; exact ih.2)
        (c.size + jweight J₁) c nextV ρ J₁ J₂ (Nat.le_refl _) hJ⟩

/-! ## 6. Soundness of `hoistProg` (`strictlyProjectsAll`, `tryHoistCase`, `hoistCode`) -/

private inductive JpsMatchOpt (p : Var) (ov : Option Val) :
    List (JoinId × Option (List Var × Code)) → List JEntry → Prop
  | nil (J : List JEntry) : JpsMatchOpt p ov [] J
  | consNone {j : JoinId} {e : JEntry} {jps : List (JoinId × Option (List Var × Code))}
      {J : List JEntry} :
      e.id = j → JpsMatchOpt p ov jps J → JpsMatchOpt p ov ((j, none) :: jps) (e :: J)
  | consSome {j : JoinId} {ps : List Var} {b : Code} {e : JEntry}
      {jps : List (JoinId × Option (List Var × Code))} {J : List JEntry} :
      e.id = j → e.charged = false → e.isRec = false → e.params = ps → e.body = b →
      e.env.get? p = ov → p ∉ ps → JpsMatchOpt p ov jps J →
      JpsMatchOpt p ov ((j, some (ps, b)) :: jps) (e :: J)

private theorem lookupPop_matchOpt {p : Var} {ov : Option Val} {j : JoinId} :
    ∀ {jps : List (JoinId × Option (List Var × Code))} {J : List JEntry}
      {ps : List Var} {b : Code} {restJps : List (JoinId × Option (List Var × Code))},
      JpsMatchOpt p ov jps J → lookupPop j jps = some (ps, b, restJps) →
      ∃ e restJ, lookupJ j J = some (e, restJ) ∧ e.charged = false ∧ e.isRec = false ∧
        e.params = ps ∧ e.body = b ∧ e.env.get? p = ov ∧ p ∉ ps ∧
        JpsMatchOpt p ov restJps restJ
  | [], _, _, _, _, .nil _, h => by simp [lookupPop] at h
  | (j', none) :: jps, e :: J, ps, b, restJps, .consNone hid hm, h => by
    simp only [lookupPop] at h
    by_cases hj : j' = j
    · subst hj; simp at h
    · simp only [beq_eq_false_iff_ne.mpr hj, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨e', restJ, hlk, hrest⟩ := lookupPop_matchOpt hm h
      refine ⟨e', restJ, ?_, hrest⟩
      simp only [lookupJ, hid, hj, ↓reduceIte]
      exact hlk
  | (j', some (ps0, b0)) :: jps, e :: J, ps, b, restJps,
      .consSome hid hch hrec hps hb henv hnp hm, h => by
    simp only [lookupPop] at h
    by_cases hj : j' = j
    · subst hj
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨e, J, by simp [lookupJ, hid], hch, hrec, hps, hb, henv, hnp, hm⟩
    · simp only [beq_eq_false_iff_ne.mpr hj, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨e', restJ, hlk, hrest⟩ := lookupPop_matchOpt hm h
      refine ⟨e', restJ, ?_, hrest⟩
      simp only [lookupJ, hid, hj, ↓reduceIte]
      exact hlk

private theorem strictlyProjectsAll_stuck (P : Program) (k : Nat) (p : Var) (ck : Key.CtorKey)
    (needIdx : Nat) (ov : Option Val)
    (hbad : ∀ v fs, ov = some v → v.asCtor P.known = some (ck, fs) → fs.length ≤ needIdx) :
    ∀ (fuel : Nat) (jps : List (JoinId × Option (List Var × Code))) (c : Code) (ρ : Env)
      (J : List JEntry),
      strictlyProjectsAll p ck needIdx fuel jps c = true →
      ρ.get? p = ov → JpsMatchOpt p ov jps J →
      eval P k ρ J c = .stuck
  | 0, _, _, _, _, h, _, _ => by simp [strictlyProjectsAll] at h
  | fuel + 1, jps, c, ρ, J, h, hρ, hM => by
    cases c with
    | bind x r body =>
      cases r with
      | proj y ck' i =>
        simp only [strictlyProjectsAll] at h
        split at h
        · next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          obtain ⟨⟨rfl, rfl⟩, hle⟩ := hcond
          rw [eval_bind_proj]
          simp only [evalRhs, hρ]
          cases hov : ov with
          | none => rfl
          | some v =>
            dsimp only
            cases hasc : v.asCtor P.known with
            | none => rfl
            | some pair =>
              obtain ⟨ck0, fs⟩ := pair
              by_cases hck : ck0 = ck'
              · subst hck
                have hlen := hbad v fs hov hasc
                have hnone : fs[i]? = none := List.getElem?_eq_none (by omega)
                simp [hnone, Result.ofOption]
                rfl
              · simp [hck]; rfl
        · simp only [Bool.and_eq_true, bne_iff_ne] at h
          rw [eval_bind_proj]
          rcases (evalRhs_pureNoFail P ρ (r := .proj y ck' i) rfl).2 with hs | ⟨w, ho⟩
          · rw [hs]; rfl
          · rw [ho]; simp only [Result.bind_ok]
            exact strictlyProjectsAll_stuck P k p ck needIdx ov hbad fuel jps body (ρ.insert x w) J
              h.2 (by rw [Src.NatMap.get?_insert_ne ρ w h.1.symm]; exact hρ) hM
      | arg _ | ctor _ _ | prim _ _ | call _ _ =>
        simp only [strictlyProjectsAll, Bool.and_eq_true, bne_iff_ne] at h
        obtain ⟨⟨hpure, hne⟩, hrec⟩ := h
        obtain ⟨hnc, hres⟩ := evalRhs_pureNoFail P ρ hpure
        rw [eval_bindRhs _ _ _ _ _ _ _ hnc]
        rcases hres with hs | ⟨w, ho⟩
        · rw [hs]; rfl
        · rw [ho]; simp only [Result.bind_ok]
          exact strictlyProjectsAll_stuck P k p ck needIdx ov hbad fuel jps body (ρ.insert x w) J
            hrec (by rw [Src.NatMap.get?_insert_ne ρ w hne.symm]; exact hρ) hM
    | jp j ps rec b body =>
      cases rec with
      | true => simp [strictlyProjectsAll] at h
      | false =>
        simp only [strictlyProjectsAll] at h
        rw [eval_jp]
        by_cases hmem : ps.contains p = true
        · simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          exact strictlyProjectsAll_stuck P k p ck needIdx ov hbad fuel _ body ρ _ h hρ
            (.consNone rfl hM)
        · have hnf : ps.contains p = false := Bool.eq_false_iff.mpr hmem
          have hnp : p ∉ ps := fun hm => hmem (List.contains_iff_mem.mpr hm)
          simp only [hnf, Bool.not_false, ↓reduceIte] at h
          exact strictlyProjectsAll_stuck P k p ck needIdx ov hbad fuel _ body ρ _ h hρ
            (.consSome rfl rfl rfl rfl rfl hρ hnp hM)
    | jmp j as =>
      simp only [strictlyProjectsAll] at h
      cases hl : lookupPop j jps with
      | none => simp [hl] at h
      | some triple =>
        obtain ⟨ps, b, restJps⟩ := triple
        simp only [hl, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨e, restJ, hlk, hch, hrec, hps, hb, henv, hnp, hsub⟩ := lookupPop_matchOpt hM hl
        rw [eval_jmp, hlk]
        cases has : evalArgs ρ as with
        | none => rfl
        | some ws =>
          have hlen : ws.length = as.length := evalArgs_length has
          simp only [Result.ofOption, Result.bind_ok, jumpTo, hps, hlen, h.1, ↓reduceIte, hch,
            Bool.false_eq_true, hb]
          have hJ' : e.after restJ = restJ := by simp [JEntry.after, hrec]
          rw [hJ']
          exact strictlyProjectsAll_stuck P k p ck needIdx ov hbad fuel restJps b
            (bindAll e.env ps ws) restJ h.2 (by rw [bindAll_get?_of_not_mem hnp]; exact henv) hsub
    | case s alts d =>
      simp only [strictlyProjectsAll, Bool.and_eq_true, List.all_eq_true] at h
      rw [eval_case]
      cases ρ.get? s with
      | none => rfl
      | some w =>
        simp only [Result.ofOption, Result.bind_ok]
        cases w.asCtor P.known with
        | none => rfl
        | some pair =>
          dsimp only
          have hAlts : ∀ as', (∀ a ∈ as', strictlyProjectsAll p ck needIdx fuel jps a.body = true) →
              evalAlts P k ρ J pair.1 as' d = .stuck := by
            intro as'
            induction as' with
            | nil =>
              intro _
              rw [evalAlts_nil]
              cases d with
              | none => rfl
              | some dc =>
                exact strictlyProjectsAll_stuck P k p ck needIdx ov hbad fuel jps dc ρ J h.2 hρ hM
            | cons a rest ihR =>
              intro hall
              cases a with
              | mk ak ab =>
                rw [evalAlts_cons]
                split
                · exact strictlyProjectsAll_stuck P k p ck needIdx ov hbad fuel jps ab ρ J
                    (hall (.mk ak ab) List.mem_cons_self) hρ hM
                · exact ihR fun a' ha' => hall a' (List.mem_cons_of_mem _ ha')
          exact hAlts alts h.1
    | ret _ | tcall _ _ | trap => simp [strictlyProjectsAll] at h

private def EnvHoist (Q : Program) (p : Var) (ck : Key.CtorKey) (base arity : Nat)
    (vs : List Val) (ρs ρt : Env) : Prop :=
  (∃ v, ρs.get? p = some v ∧ v.asCtor Q.known = some (ck, vs)) ∧
  arity ≤ vs.length ∧
  (∀ i, i < arity → ρt.get? (base + i) = vs[i]?) ∧
  (∀ y, y < base → ρt.get? y = ρs.get? y)

private theorem envHoist_arg {Q : Program} {p : Var} {ck : Key.CtorKey} {base arity : Nat}
    {vs : List Val} {ρs ρt : Env} (hU : EnvHoist Q p ck base arity vs ρs ρt)
    {a : Arg} (hb : varBoundArg a ≤ base) : a.eval ρt = a.eval ρs := by
  cases a with
  | lit _ | erased => rfl
  | var y => exact hU.2.2.2 y (Nat.lt_of_succ_le hb)

private theorem envHoist_args {Q : Program} {p : Var} {ck : Key.CtorKey} {base arity : Nat}
    {vs : List Val} {ρs ρt : Env} (hU : EnvHoist Q p ck base arity vs ρs ρt) :
    ∀ {as : List Arg}, varBoundArgs as ≤ base → evalArgs ρt as = evalArgs ρs as
  | [], _ => rfl
  | a :: rest, hb => by
    simp only [varBoundArgs, Nat.max_le] at hb
    simp only [evalArgs, envHoist_arg hU hb.1, envHoist_args hU hb.2]

private theorem envHoist_rhs {Q : Program} {p : Var} {ck : Key.CtorKey} {base arity : Nat}
    {vs : List Val} {ρs ρt : Env} (hU : EnvHoist Q p ck base arity vs ρs ρt)
    {r : Rhs} (hb : varBoundRhs r ≤ base) : evalRhs Q ρt r = evalRhs Q ρs r := by
  cases r with
  | arg a => simp only [evalRhs, envHoist_arg hU hb]
  | ctor ci as => simp only [evalRhs, envHoist_args hU hb]
  | proj y ck' i => simp only [evalRhs, hU.2.2.2 y (Nat.lt_of_succ_le hb)]
  | prim op as => simp only [evalRhs, envHoist_args hU hb]
  | call _ _ => rfl

private theorem envHoist_insert {Q : Program} {p : Var} {ck : Key.CtorKey} {base arity : Nat}
    {vs : List Val} {ρs ρt : Env} (hU : EnvHoist Q p ck base arity vs ρs ρt)
    {x : Var} (hne : x ≠ p) (hlt : x < base) (w : Val) :
    EnvHoist Q p ck base arity vs (ρs.insert x w) (ρt.insert x w) := by
  obtain ⟨⟨v, hv, hasc⟩, hlen, hfld, hag⟩ := hU
  refine ⟨⟨v, by rw [Src.NatMap.get?_insert_ne ρs w hne.symm]; exact hv, hasc⟩, hlen, ?_, ?_⟩
  · intro i hi
    have hne' : base + i ≠ x := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt (Nat.le_add_right base i))
    rw [Src.NatMap.get?_insert_ne ρt w hne']
    exact hfld i hi
  · intro y hyb
    rw [Src.NatMap.get?_insert, Src.NatMap.get?_insert]
    split
    · rfl
    · exact hag y hyb

private theorem envHoist_bindAll {Q : Program} {p : Var} {ck : Key.CtorKey} {base arity : Nat}
    {vs : List Val} :
    ∀ {ps : List Var} {ws : List Val} {ρs ρt : Env},
      EnvHoist Q p ck base arity vs ρs ρt →
      ps.contains p = false → varBoundList ps ≤ base →
      EnvHoist Q p ck base arity vs (bindAll ρs ps ws) (bindAll ρt ps ws)
  | [], _, _, _, hU, _, _ => hU
  | _ :: _, [], _, _, hU, _, _ => hU
  | q :: ps, w :: ws, ρs, ρt, hU, hnp, hb => by
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnp
    simp only [varBoundList, Nat.max_le] at hb
    simp only [bindAll]
    exact envHoist_bindAll (envHoist_insert hU hnp.1.symm (Nat.lt_of_succ_le hb.1) w) hnp.2 hb.2

private structure JEntryHoist (Q : Program) (p : Var) (ck : Key.CtorKey) (arity base : Nat)
    (vs : List Val) (e₁ e₂ : JEntry) : Prop where
  id : e₂.id = e₁.id
  charged : e₂.charged = e₁.charged
  params : e₂.params = e₁.params
  isRec : e₂.isRec = e₁.isRec
  env : EnvHoist Q p ck base arity vs e₁.env e₂.env
  noP : e₁.params.contains p = false
  paramsB : varBoundList e₁.params ≤ base
  bodyNB : varNotBound p e₁.body = true
  bodyB : varBoundCode e₁.body ≤ base
  body : e₂.body = substProjBody p ck arity base e₁.body

private inductive StackHoist (Q : Program) (p : Var) (ck : Key.CtorKey) (arity base : Nat)
    (vs : List Val) : List JEntry → List JEntry → Prop
  | same (J : List JEntry) : StackHoist Q p ck arity base vs J J
  | cons {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry} :
      JEntryHoist Q p ck arity base vs e₁ e₂ →
      StackHoist Q p ck arity base vs r₁ r₂ →
      StackHoist Q p ck arity base vs (e₁ :: r₁) (e₂ :: r₂)

private theorem StackHoist.after {Q : Program} {p : Var} {ck : Key.CtorKey} {arity base : Nat}
    {vs : List Val} {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JEntryHoist Q p ck arity base vs e₁ e₂) (hr : StackHoist Q p ck arity base vs r₁ r₂) :
    StackHoist Q p ck arity base vs (e₁.after r₁) (e₂.after r₂) := by
  simp only [JEntry.after, he.isRec]
  cases e₁.isRec with
  | false => exact hr
  | true =>
    exact .cons ⟨he.id, rfl, he.params, rfl, he.env, he.noP, he.paramsB, he.bodyNB, he.bodyB,
      he.body⟩ hr

private theorem lookupJ_hoist {Q : Program} {p : Var} {ck : Key.CtorKey} {arity base : Nat}
    {vs : List Val} (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, StackHoist Q p ck arity base vs J₁ J₂ →
      (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
      (∃ e r, lookupJ j J₁ = some (e, r) ∧ lookupJ j J₂ = some (e, r)) ∨
      (∃ e₁ r₁ e₂ r₂, lookupJ j J₁ = some (e₁, r₁) ∧ lookupJ j J₂ = some (e₂, r₂) ∧
        JEntryHoist Q p ck arity base vs e₁ e₂ ∧ StackHoist Q p ck arity base vs r₁ r₂)
  | _, _, .same J => by
    cases h : lookupJ j J with
    | none => exact .inl ⟨rfl, rfl⟩
    | some pair => exact .inr (.inl ⟨pair.1, pair.2, rfl, rfl⟩)
  | e₁ :: r₁, e₂ :: r₂, .cons he hrest => by
    simp only [lookupJ, he.id]
    split
    · exact .inr (.inr ⟨e₁, r₁, e₂, r₂, rfl, rfl, he, hrest⟩)
    · exact lookupJ_hoist j hrest

private theorem eval_substProjBody_hoist (Q : Program) (p : Var) (ck : Key.CtorKey)
    (arity base : Nat) (vs : List Val) :
    ∀ (k m : Nat) (c : Code) (ρs ρt : Env) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      EnvHoist Q p ck base arity vs ρs ρt →
      varNotBound p c = true → varBoundCode c ≤ base →
      StackHoist Q p ck arity base vs J₁ J₂ →
      eval Q k ρs J₁ c = eval Q k ρt J₂ (substProjBody p ck arity base c) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
  intro m
  induction m using Nat.strongRecOn with
  | ind m ihm =>
  intro c ρs ρt J₁ J₂ hm hU hNB hB hJ
  cases c with
  | trap => simp [substProjBody, eval_trap]
  | ret a =>
    simp only [varBoundCode] at hB
    simp only [substProjBody, eval_ret, envHoist_arg hU hB]
  | tcall g as =>
    simp only [varBoundCode] at hB
    simp only [substProjBody, eval_tcall, envHoist_args hU hB]
  | bind x r body =>
    simp only [varNotBound, Bool.and_eq_true, bne_iff_ne] at hNB
    simp only [varBoundCode, Nat.max_le] at hB
    have hxb : x < base := Nat.lt_of_succ_le hB.1
    have hSz : body.size + jweight J₁ < m := by simp [Code.size] at hm; omega
    cases r with
    | call g as =>
      simp only [substProjBody, eval_bindCall, envHoist_args hU hB.2.1]
      cases evalArgs ρs as with
      | none => rfl
      | some ws =>
        simp only [Result.ofOption, Result.bind_ok]
        cases evalCall Q k g ws with
        | ok w =>
          simp only [Result.bind_ok]
          exact ihm _ hSz body (ρs.insert x w) (ρt.insert x w) J₁ J₂ (Nat.le_refl _)
            (envHoist_insert hU hNB.1 hxb w) hNB.2 hB.2.2 hJ
        | timeout | resource _ | trap | stuck => rfl
    | proj y ck' i =>
      simp only [substProjBody]
      by_cases hhit : y = p ∧ ck' = ck ∧ i < arity
      · obtain ⟨rfl, rfl, hi⟩ := hhit
        simp only [beq_self_eq_true, hi, decide_true, Bool.and_self, ↓reduceIte]
        rw [eval_bind_proj, eval_bind_arg]
        have ⟨⟨v, hv, hasc⟩, hlen, hfld, _⟩ := hU
        have hilt : i < vs.length := Nat.lt_of_lt_of_le hi hlen
        have hget : vs[i]? = some vs[i] := List.getElem?_eq_getElem hilt
        simp only [evalRhs, hv, hasc, ↓reduceIte, hfld i hi, hget, Arg.eval,
          Result.ofOption, Result.bind_ok]
        exact ihm _ hSz body (ρs.insert x vs[i]) (ρt.insert x vs[i]) J₁ J₂ (Nat.le_refl _)
          (envHoist_insert hU hNB.1 hxb vs[i]) hNB.2 hB.2.2 hJ
      · have hfalse : ((y == p) && (ck' == ck) && decide (i < arity)) = false := by
          cases hy : (y == p) <;> cases hck : (ck' == ck) <;> cases hi : decide (i < arity)
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · rfl
          · exact absurd ⟨beq_iff_eq.mp hy, beq_iff_eq.mp hck, of_decide_eq_true hi⟩ hhit
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        rw [eval_bind_proj, eval_bind_proj, envHoist_rhs hU hB.2.1]
        cases evalRhs Q ρs (.proj y ck' i) with
        | ok w =>
          simp only [Result.bind_ok]
          exact ihm _ hSz body (ρs.insert x w) (ρt.insert x w) J₁ J₂ (Nat.le_refl _)
            (envHoist_insert hU hNB.1 hxb w) hNB.2 hB.2.2 hJ
        | timeout | resource _ | trap | stuck => rfl
    | arg _ | ctor _ _ | prim _ _ =>
      simp only [substProjBody]
      rw [eval_bindRhs _ _ _ _ _ _ _ (fun _ _ h => by cases h),
          eval_bindRhs _ _ _ _ _ _ _ (fun _ _ h => by cases h),
          envHoist_rhs hU hB.2.1]
      cases evalRhs Q ρs _ with
      | ok w =>
        simp only [Result.bind_ok]
        exact ihm _ hSz body (ρs.insert x w) (ρt.insert x w) J₁ J₂ (Nat.le_refl _)
          (envHoist_insert hU hNB.1 hxb w) hNB.2 hB.2.2 hJ
      | timeout | resource _ | trap | stuck => rfl
  | jp j ps rec b body =>
    simp only [varNotBound, Bool.and_eq_true, Bool.not_eq_true'] at hNB
    simp only [varBoundCode, Nat.max_le] at hB
    simp only [substProjBody]
    rw [eval_jp, eval_jp]
    have hSz : body.size + jweight (⟨j, false, ρs, ps, b, rec⟩ :: J₁) < m := by
      simp only [Code.size] at hm
      simp only [jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega
    exact ihm _ hSz body ρs ρt _ _ (Nat.le_refl _) hU hNB.2 hB.2.2
      (.cons ⟨rfl, rfl, rfl, rfl, hU, hNB.1.1, hB.1, hNB.1.2, hB.2.1, rfl⟩ hJ)
  | jmp j as =>
    simp only [varBoundCode] at hB
    simp only [substProjBody]
    rw [eval_jmp, eval_jmp, envHoist_args hU hB]
    rcases lookupJ_hoist j hJ with ⟨h1, h2⟩ | ⟨e, r, h1, h2⟩ | ⟨e₁, r₁, e₂, r₂, h1, h2, he, hr⟩
    · rw [h1, h2]
    · rw [h1, h2]
    · rw [h1, h2]
      cases evalArgs ρs as with
      | none => rfl
      | some ws =>
        simp only [Result.ofOption, Result.bind_ok, jumpTo, he.params, he.charged]
        by_cases hlen : ws.length = e₁.params.length
        · simp only [hlen, ↓reduceIte, he.body]
          have hUe' := envHoist_bindAll (ws := ws) he.env he.noP he.paramsB
          have hJ' := StackHoist.after he hr
          cases hch : e₁.charged with
          | true =>
            cases k with
            | zero => rfl
            | succ k0 =>
              simp only [Sem.later_succ]
              exact ihk k0 (Nat.lt_succ_self _) _ e₁.body _ _ _ _ (Nat.le_refl _) hUe' he.bodyNB
                he.bodyB hJ'
          | false =>
            have hlw := lookupJ_weight j h1
            have haf := JEntry.jweight_after e₁ r₁
            have hlt : e₁.body.size + jweight (e₁.after r₁) < m := by
              simp only [Code.size] at hm
              simp only [JEntry.weight, hch, Bool.false_eq_true, ↓reduceIte] at hlw
              omega
            exact ihm _ hlt e₁.body _ _ _ _ (Nat.le_refl _) hUe' he.bodyNB he.bodyB hJ'
        · simp only [hlen, ↓reduceIte]
  | case y alts d =>
    simp only [varNotBound, Bool.and_eq_true] at hNB
    simp only [varBoundCode, Nat.max_le] at hB
    simp only [substProjBody]
    rw [eval_case, eval_case, hU.2.2.2 y (Nat.lt_of_succ_le hB.1)]
    cases ρs.get? y with
    | none => rfl
    | some w =>
      simp only [Result.ofOption, Result.bind_ok]
      cases w.asCtor Q.known with
      | none => rfl
      | some pair =>
        simp only
        have hAlts : ∀ as', SpecInline.varNotBoundAlts p as' = true → varBoundAlts as' ≤ base →
            Code.altsSize as' + Code.optSize d + jweight J₁ < m →
            evalAlts Q k ρs J₁ pair.1 as' d =
              evalAlts Q k ρt J₂ pair.1 (substProjBodyAlts p ck arity base as')
                (substProjBodyOpt p ck arity base d) := by
          intro as'
          induction as' with
          | nil =>
            intro _ _ hsz
            simp only [substProjBodyAlts]; rw [evalAlts_nil, evalAlts_nil]
            cases d with
            | none => rfl
            | some dc =>
              simp only [substProjBodyOpt]
              exact ihm _ (by simp [Code.optSize] at hsz; omega) dc ρs ρt J₁ J₂ (Nat.le_refl _)
                hU hNB.2 hB.2.2 hJ
          | cons a rest ihR =>
            intro hNBa hBa hsz
            cases a with
            | mk ak ab =>
              simp only [SpecInline.varNotBoundAlts, Bool.and_eq_true] at hNBa
              simp only [varBoundAlts, Nat.max_le] at hBa
              simp only [substProjBodyAlts]; rw [evalAlts_cons, evalAlts_cons]
              split
              · exact ihm _ (by simp [Code.altsSize] at hsz; omega) ab ρs ρt J₁ J₂ (Nat.le_refl _)
                  hU hNBa.1 hBa.1 hJ
              · exact ihR hNBa.2 hBa.2 (by simp [Code.altsSize] at hsz; omega)
        exact hAlts alts hNB.1 hB.2.1 (by simp [Code.size] at hm; omega)

private theorem eval_emitHoistProjs_good (Q : Program) (k : Nat) (y : Var) (ck : Key.CtorKey)
    (base : Nat) (v : Val) (vs : List Val) (J : List JEntry) (cont : Code)
    (hy : y < base) (hasc : v.asCtor Q.known = some (ck, vs)) :
    ∀ (rem idx : Nat) (ρs ρt : Env),
      ρs.get? y = some v →
      idx + rem ≤ vs.length →
      (∀ z, z < base → ρt.get? z = ρs.get? z) →
      (∀ i, i < idx → ρt.get? (base + i) = vs[i]?) →
      ∃ ρf,
        eval Q k ρt J (emitHoistProjs y ck base rem idx cont) = eval Q k ρf J cont ∧
        (∀ z, z < base → ρf.get? z = ρs.get? z) ∧
        (∀ i, i < idx + rem → ρf.get? (base + i) = vs[i]?)
  | 0, idx, ρs, ρt, _, _, hag, hfld => ⟨ρt, rfl, hag, hfld⟩
  | rem + 1, idx, ρs, ρt, hρy, hle, hag, hfld => by
    simp only [emitHoistProjs]
    rw [eval_bind_proj]
    have hρty : ρt.get? y = some v := (hag y hy).trans hρy
    have hget : vs[idx]? = some vs[idx] := List.getElem?_eq_getElem (by omega)
    simp only [evalRhs, hρty, hasc, ↓reduceIte, hget, Result.ofOption, Result.bind_ok]
    have hag' : ∀ z, z < base → (ρt.insert (base + idx) vs[idx]).get? z = ρs.get? z := by
      intro z hz
      have hne : z ≠ base + idx := Nat.ne_of_lt (Nat.lt_of_lt_of_le hz (Nat.le_add_right base idx))
      rw [Src.NatMap.get?_insert_ne ρt _ hne]
      exact hag z hz
    have hfld' : ∀ i, i < idx + 1 → (ρt.insert (base + idx) vs[idx]).get? (base + i) = vs[i]? := by
      intro i hi
      by_cases heq : i = idx
      · subst heq; rw [Src.NatMap.get?_insert_self, hget]
      · have hne : base + i ≠ base + idx := by omega
        rw [Src.NatMap.get?_insert_ne ρt _ hne]
        exact hfld i (by omega)
    have hsum : idx + 1 + rem = idx + (rem + 1) := by omega
    obtain ⟨ρf, hev, hagf, hfldf⟩ :=
      eval_emitHoistProjs_good Q k y ck base v vs J cont hy hasc rem (idx + 1) ρs
        (ρt.insert (base + idx) vs[idx]) hρy (by omega) hag' hfld'
    exact ⟨ρf, hev, hagf, by simpa [hsum] using hfldf⟩

private theorem findSome?_eq_some_mem {α β : Type} {f : α → Option β} {r : β} :
    ∀ {l : List α}, l.findSome? f = some r → ∃ a ∈ l, f a = some r
  | [], h => by simp at h
  | a :: rest, h => by
    simp only [List.findSome?] at h
    cases hf : f a with
    | some b =>
      simp only [hf, Option.some.injEq] at h
      subst h
      exact ⟨a, List.mem_cons_self, hf⟩
    | none =>
      simp only [hf] at h
      obtain ⟨x, hx, hfx⟩ := findSome?_eq_some_mem h
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

private theorem eval_tryHoistCase (Q : Program) (k : Nat) (s : Var) (alts : List Alt)
    (d : Option Code) (nextV : Nat) (ρ : Env) (J : List JEntry)
    {res : Code × Nat} (h : tryHoistCase Q.ctors Q.known s alts d nextV = some res) :
    Result.Refines Eq (eval Q k ρ J (.case s alts d)) (eval Q k ρ J res.1) := by
  unfold tryHoistCase at h
  obtain ⟨⟨y, ck⟩, _, hhit⟩ := findSome?_eq_some_mem h
  dsimp only at hhit
  cases hci : CtorInfo.ofKey Q.ctors ck with
  | none => simp [hci] at hhit
  | some ci =>
    simp only [hci] at hhit
    split at hhit
    · next hcond =>
      simp only [Option.some.injEq] at hhit
      subst hhit
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
      obtain ⟨⟨⟨⟨⟨⟨ha2, _⟩, _⟩, _⟩, _⟩, hNB⟩, hSA⟩ := hcond
      let c := Code.case s alts d
      let base := max nextV (max (y + 1) (varBoundCode c))
      have hyB : y < base := Nat.lt_of_succ_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      have hcB : varBoundCode c ≤ base :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      cases hρy : ρ.get? y with
      | none =>
        rw [strictlyProjectsAll_stuck Q k y ci.key (ci.arity - 1) none
          (fun _ _ h => by cases h) (c.size + 1) [] c ρ J hSA hρy (.nil J)]
        exact .stuck
      | some v =>
        cases hasc : v.asCtor Q.known with
        | none =>
          rw [strictlyProjectsAll_stuck Q k y ci.key (ci.arity - 1) (some v)
            (fun v' _ heq hc => by injection heq with heq; subst heq; rw [hasc] at hc; cases hc)
            (c.size + 1) [] c ρ J hSA hρy (.nil J)]
          exact .stuck
        | some vp =>
          obtain ⟨ck', vs⟩ := vp
          by_cases hgood : ck' = ci.key ∧ ci.arity ≤ vs.length
          · obtain ⟨rfl, hlen⟩ := hgood
            obtain ⟨ρf, hev, hagf, hfldf⟩ :=
              eval_emitHoistProjs_good Q k y ci.key base v vs J
                (substProjBody y ci.key ci.arity base c) hyB hasc ci.arity 0 ρ ρ hρy
                (by omega) (fun _ _ => rfl) (fun _ hi => by omega)
            rw [hev]
            have hU : EnvHoist Q y ci.key base ci.arity vs ρ ρf :=
              ⟨⟨v, hρy, hasc⟩, hlen, fun i hi => hfldf i (by omega), hagf⟩
            rw [eval_substProjBody_hoist Q y ci.key ci.arity base vs k _ c ρ ρf J J
              (Nat.le_refl _) hU hNB hcB (.same J)]
            exact Result.Refines.refl fun _ => rfl
          · rw [strictlyProjectsAll_stuck Q k y ci.key (ci.arity - 1) (some v)
              (fun v' fs heq hc => by
                injection heq with heq; subst heq
                rw [hasc] at hc; injection hc with hpair
                have hck : ck' = ci.key := congrArg Prod.fst hpair
                have hfs : vs = fs := congrArg Prod.snd hpair
                subst hfs
                by_cases hlt : ci.arity ≤ vs.length
                · exact absurd ⟨hck, hlt⟩ hgood
                · omega)
              (c.size + 1) [] c ρ J hSA hρy (.nil J)]
            exact .stuck
    · simp at hhit

private def JEntryHoistPass (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (e₁ e₂ : JEntry) : Prop :=
  e₂.id = e₁.id ∧ e₂.charged = e₁.charged ∧ e₂.env = e₁.env ∧
  e₂.params = e₁.params ∧ e₂.isRec = e₁.isRec ∧
  ∃ nextV, e₂.body = (hoistCode ctors known nextV e₁.body).1

private theorem JEntryHoistPass.after {ctors : List Lam.CtorInfo} {known : Lam.Known}
    {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JEntryHoistPass ctors known e₁ e₂) (hr : Forall2 (JEntryHoistPass ctors known) r₁ r₂) :
    Forall2 (JEntryHoistPass ctors known) (e₁.after r₁) (e₂.after r₂) := by
  obtain ⟨hid, _, henv, hps, hrec, nextV, hbody⟩ := he
  simp only [JEntry.after, hrec]
  cases e₁.isRec with
  | false => exact hr
  | true => exact .cons ⟨hid, rfl, henv, hps, rfl, nextV, hbody⟩ hr

private theorem lookupJ_hoistPass {ctors : List Lam.CtorInfo} {known : Lam.Known} (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 (JEntryHoistPass ctors known) J₁ J₂ →
      (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
      ∃ e₁ r₁ e₂ r₂, lookupJ j J₁ = some (e₁, r₁) ∧ lookupJ j J₂ = some (e₂, r₂) ∧
        JEntryHoistPass ctors known e₁ e₂ ∧ Forall2 (JEntryHoistPass ctors known) r₁ r₂
  | [], [], .nil => .inl ⟨rfl, rfl⟩
  | e₁ :: J₁, e₂ :: J₂, .cons he hrest => by
    simp only [lookupJ, he.1]
    split
    · exact .inr ⟨e₁, J₁, e₂, J₂, rfl, rfl, he, hrest⟩
    · exact lookupJ_hoistPass j hrest

private theorem eval_hoistCode_step (P : Program) (k : Nat)
    (hCall : ∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (hoistProg P) k g vs))
    (hSmall : ∀ k0, k = k0 + 1 → ∀ c nextV ρ J₁ J₂,
      Forall2 (JEntryHoistPass P.ctors P.known) J₁ J₂ →
      Result.Refines Eq (eval P k0 ρ J₁ c)
        (eval (hoistProg P) k0 ρ J₂ (hoistCode P.ctors P.known nextV c).1)) :
    ∀ m c nextV ρ J₁ J₂, c.size + jweight J₁ ≤ m →
      Forall2 (JEntryHoistPass P.ctors P.known) J₁ J₂ →
      Result.Refines Eq (eval P k ρ J₁ c)
        (eval (hoistProg P) k ρ J₂ (hoistCode P.ctors P.known nextV c).1) := by
  let Q := hoistProg P
  intro m
  induction m with
  | zero => intro c _ _ J₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c nextV ρ J₁ J₂ hm hJ
    cases c with
    | bind x r body =>
      have hSz : body.size + jweight J₁ ≤ m := by simp [Code.size] at hm; omega
      simp only [hoistCode]
      cases r with
      | call g as =>
        rw [eval_bindCall, eval_bindCall]
        cases evalArgs ρ as with
        | none => exact .stuck
        | some ws =>
          simp only [Result.ofOption, Result.bind_ok]
          have hcr := hCall g ws
          generalize evalCall P k g ws = r1 at hcr ⊢
          generalize evalCall Q k g ws = r2 at hcr ⊢
          cases hcr with
          | stuck => exact .stuck
          | timeout => exact .timeout
          | resource e => exact .resource e
          | trap => exact .trap
          | ok hv =>
            subst hv
            simp only [Result.bind_ok]
            exact ih body nextV (ρ.insert x _) J₁ J₂ hSz hJ
      | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
        rw [eval_bindRhs _ _ _ _ _ _ _ (fun _ _ h => by cases h),
            eval_bindRhs _ _ _ _ _ _ _ (fun _ _ h => by cases h), evalRhs_hoistProg]
        cases evalRhs P ρ _ with
        | ok w =>
          simp only [Result.bind_ok]
          exact ih body nextV (ρ.insert x w) J₁ J₂ hSz hJ
        | timeout => exact .timeout
        | resource e => exact .resource e
        | trap => exact .trap
        | stuck => exact .stuck
    | jp j ps rec b body =>
      have hSz : body.size + jweight (⟨j, false, ρ, ps, b, rec⟩ :: J₁) ≤ m := by
        simp only [Code.size] at hm
        simp only [jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega
      simp only [hoistCode]
      rw [eval_jp, eval_jp]
      exact ih body (hoistCode P.ctors P.known nextV b).2 ρ _ _ hSz
        (.cons ⟨rfl, rfl, rfl, rfl, rfl, nextV, rfl⟩ hJ)
    | jmp j as =>
      simp only [hoistCode]
      rw [eval_jmp, eval_jmp]
      rcases lookupJ_hoistPass j hJ with ⟨h1, h2⟩ | ⟨e₁, r₁, e₂, r₂, h1, h2, he, hr⟩
      · rw [h1, h2]; exact .stuck
      · rw [h1, h2]
        cases evalArgs ρ as with
        | none => exact .stuck
        | some ws =>
          have hJ' := JEntryHoistPass.after he hr
          obtain ⟨_, hch, henv, hps, _, nextV', hbody⟩ := he
          simp only [Result.ofOption, Result.bind_ok, jumpTo, hps, hch, henv]
          by_cases hlen : ws.length = e₁.params.length
          · simp only [hlen, ↓reduceIte, hbody]
            cases hc : e₁.charged with
            | true =>
              cases k with
              | zero => exact .timeout
              | succ k0 =>
                simp only [Sem.later_succ]
                exact hSmall k0 rfl e₁.body nextV' (bindAll e₁.env e₁.params ws) _ _ hJ'
            | false =>
              have hlw := lookupJ_weight j h1
              have haf := JEntry.jweight_after e₁ r₁
              have hSz : e₁.body.size + jweight (e₁.after r₁) ≤ m := by
                simp only [Code.size] at hm
                simp only [JEntry.weight, hc, Bool.false_eq_true, ↓reduceIte] at hlw
                omega
              exact ih e₁.body nextV' (bindAll e₁.env e₁.params ws) _ _ hSz hJ'
          · simp only [hlen, ↓reduceIte]; exact .stuck
    | case y alts d =>
      simp only [hoistCode]
      have hSame : Result.Refines Eq (eval P k ρ J₁ (.case y alts d))
          (eval Q k ρ J₂ (.case y (hoistAlts P.ctors P.known nextV alts).1
            (hoistOpt P.ctors P.known (hoistAlts P.ctors P.known nextV alts).2 d).1)) := by
        rw [eval_case, eval_case, show Q.known = P.known from rfl]
        cases ρ.get? y with
        | none => exact .stuck
        | some w =>
          simp only [Result.ofOption, Result.bind_ok]
          cases w.asCtor P.known with
          | none => exact .stuck
          | some pair =>
            simp only
            have hAlts : ∀ as' nV, Code.altsSize as' + Code.optSize d + jweight J₁ ≤ m →
                Result.Refines Eq (evalAlts P k ρ J₁ pair.1 as' d)
                  (evalAlts Q k ρ J₂ pair.1 (hoistAlts P.ctors P.known nV as').1
                    (hoistOpt P.ctors P.known (hoistAlts P.ctors P.known nV as').2 d).1) := by
              intro as'
              induction as' with
              | nil =>
                intro nV hsz
                simp only [hoistAlts]; rw [evalAlts_nil, evalAlts_nil]
                cases d with
                | none => exact .stuck
                | some dc =>
                  simp only [hoistOpt]
                  exact ih dc nV ρ J₁ J₂ (by simp [Code.optSize] at hsz; omega) hJ
              | cons a rest ihR =>
                intro nV hsz
                cases a with
                | mk ak ab =>
                  simp only [hoistAlts]; rw [evalAlts_cons, evalAlts_cons]
                  split
                  · exact ih ab nV ρ J₁ J₂ (by simp [Code.altsSize] at hsz; omega) hJ
                  · exact ihR (hoistCode P.ctors P.known nV ab).2
                      (by simp [Code.altsSize] at hsz; omega)
            exact hAlts alts nextV (by simp [Code.size] at hm; omega)
      cases htc : tryHoistCase P.ctors P.known y (hoistAlts P.ctors P.known nextV alts).1
          (hoistOpt P.ctors P.known (hoistAlts P.ctors P.known nextV alts).2 d).1
          (hoistOpt P.ctors P.known (hoistAlts P.ctors P.known nextV alts).2 d).2 with
      | none => exact hSame
      | some res => exact refines_eq_trans hSame (eval_tryHoistCase Q k y _ _ _ ρ J₂ htc)
    | ret a => simp only [hoistCode]; rw [eval_ret, eval_ret]; exact Result.Refines.refl fun _ => rfl
    | tcall g as =>
      simp only [hoistCode]; rw [eval_tcall, eval_tcall]
      cases evalArgs ρ as with
      | none => exact .stuck
      | some ws => exact hCall g ws
    | trap => simp only [hoistCode]; rw [eval_trap, eval_trap]; exact .trap

private theorem hoistProg_ind (P : Program) :
    ∀ k, (∀ g vs, Result.Refines Eq (evalCall P k g vs) (evalCall (hoistProg P) k g vs)) ∧
      (∀ c nextV ρ J₁ J₂, Forall2 (JEntryHoistPass P.ctors P.known) J₁ J₂ →
        Result.Refines Eq (eval P k ρ J₁ c)
          (eval (hoistProg P) k ρ J₂ (hoistCode P.ctors P.known nextV c).1)) := by
  intro k
  induction k with
  | zero =>
    have hC : ∀ g vs, Result.Refines Eq (evalCall P 0 g vs) (evalCall (hoistProg P) 0 g vs) := by
      intro g vs; rw [evalCall_eq, evalCall_eq, hoistProg_fun?]
      cases P.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun, hoistFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]; exact .timeout
        · simp only [hlen, ↓reduceIte]; exact .stuck
    exact ⟨hC, fun c nextV ρ J₁ J₂ hJ =>
      eval_hoistCode_step P 0 hC (fun _ h => nomatch h) (c.size + jweight J₁)
        c nextV ρ J₁ J₂ (Nat.le_refl _) hJ⟩
  | succ k0 ih =>
    have hC : ∀ g vs, Result.Refines Eq (evalCall P (k0 + 1) g vs)
        (evalCall (hoistProg P) (k0 + 1) g vs) := by
      intro g vs; rw [evalCall_eq, evalCall_eq, hoistProg_fun?]
      cases P.fun? g with
      | none => exact .stuck
      | some fd =>
        simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun, hoistFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte, Sem.later_succ]; exact ih.2 fd.body _ _ [] [] .nil
        · simp only [hlen, ↓reduceIte]; exact .stuck
    exact ⟨hC, fun c nextV ρ J₁ J₂ hJ =>
      eval_hoistCode_step P (k0 + 1) hC (fun k' hk => by cases hk; exact ih.2)
        (c.size + jweight J₁) c nextV ρ J₁ J₂ (Nat.le_refl _) hJ⟩

theorem run_call_sim (P : Program) (f : FunId) (vs : List Val) :
    Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (run P) k f vs) where
  forward k _ :=
    ⟨k, refines_eq_trans ((unpackProg_ind P k).1 f vs) ((hoistProg_ind (unpackProg P) k).1 f vs)⟩
  timeout k h := by
    have hr := refines_eq_trans ((unpackProg_ind P k).1 f vs)
      ((hoistProg_ind (unpackProg P) k).1 f vs)
    change evalCall P k f vs = .timeout at h
    rw [h] at hr
    exact Result.Refines.timeout_iff.mp hr

theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (run P) i) := by
  obtain ⟨r, ns⟩ := i
  show Sim Eq id (firRun P (r, ns)) (firRun (run P) (r, ns))
  unfold firRun; rw [run_exports]
  cases P.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    simp only [run_fun?]
    cases P.fun? f with
    | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      simp only [Option.map_some, hoistFun, unpackFun]
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]; exact run_call_sim P f (litArgs ns)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
          · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun _ h => h)
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (run_call_sim P f (litArgs (ns.take fd.params.length))) fun _ _ _ => rfl

end IxCC.Own.Plain.UnpackProjJp
