import IxCC.Cfg.Rc.Proof.NatCells.BoxSim

/-! # Big literals bound before their use: the simulation (`Box.litCode`)

`litCode` replaces a big literal operand `n` by a fresh variable bound to `n + 0` (`litOf`), which
evaluates to `n` in every environment. So a body rewritten by `litCode` evaluates as the original
one (`SoE`) with no hypothesis on the values or on a certificate: `lit_sim`. The induction is
`eval_sim`'s: on the clock, then on the size of the code plus the uncharged join bodies on the
stack. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.NatCells.Box

open IxCC.Fir (Var FunId JoinId Arg Rhs Code Alt Env Val JEntry evalRhs evalArgs eval evalCall
  evalAlts lookupJ jweight)
open IxCC.Sem (Result later)
open IxCC.Own.Plain.NatDemand (maxArgVar maxArgsVar maxRhsVar maxCodeVar maxAltsVar maxOptVar)

/-! ## `litOf` is a copy -/

theorem evalRhs_litRhs (P : Fir.Program) (ρ : Env) (n : Nat) :
    evalRhs P ρ (litRhs n) = .ok (.lit (.nat n)) := by
  simp [litRhs, Fir.evalRhs, Fir.evalArgs, Fir.Arg.eval, Fir.primResult, Fir.natArgs,
    Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2]

theorem litOf_ne_call (a : Arg) (g : FunId) (as : List Arg) : litOf a ≠ .call g as := by
  unfold litOf litRhs
  split <;> (intro h; cases h)

theorem evalRhs_litOf (P : Fir.Program) (ρ : Env) (a : Arg) :
    evalRhs P ρ (litOf a) = Result.ofOption (a.eval ρ) := by
  unfold litOf
  split
  · rw [evalRhs_litRhs]; rfl
  · rfl

/-! ## The fresh-variable counter only grows -/

theorem litArgs_ge : ∀ {ts : List Bool} {as : List Arg} {n : Nat}
    {bs : List (Var × Rhs)} {as' : List Arg} {n' : Nat}, litArgs ts as n = (bs, as', n') → n ≤ n'
  | _, [], _, _, _, _, h => by simp only [litArgs, Prod.mk.injEq] at h; omega
  | ts, a :: as, n, bs, as', n', h => by
    simp only [litArgs] at h
    rcases h1 : coerceIf (ts.headD false && bigLit a) litOf a n with ⟨b1, a1, n1⟩
    rcases h2 : litArgs ts.tail as n1 with ⟨b2, a2, n2⟩
    rw [h1] at h
    simp only [h2, Prod.mk.injEq] at h
    have := coerceIf_ge h1
    have := litArgs_ge h2
    omega

theorem litArgs_le (ts : List Bool) (as : List Arg) (n : Nat) : n ≤ (litArgs ts as n).2.2 :=
  litArgs_ge (n' := (litArgs ts as n).2.2) rfl

theorem litBind_ge {c : Ctx} {x : Var} {rhs : Rhs} {n : Nat} {bs : List (Var × Rhs)} {n' : Nat}
    (h : litBind c x rhs n = (bs, n')) : n ≤ n' := by
  unfold litBind at h
  repeat' split at h
  all_goals (try simp only at h)
  all_goals (try split at h)
  all_goals (try simp only [Prod.mk.injEq] at h)
  all_goals obtain ⟨-, rfl⟩ := h
  all_goals first
    | exact Nat.le_refl _
    | exact litArgs_le ..
    | exact coerceIf_le ..
    | exact litArgs_ge (by assumption)
    | exact coerceIf_ge (by assumption)

theorem litBind_le (c : Ctx) (x : Var) (rhs : Rhs) (n : Nat) : n ≤ (litBind c x rhs n).2 :=
  litBind_ge (n' := (litBind c x rhs n).2) rfl

mutual
theorem litCode_le (c : Ctx) (jps : List (JoinId × List Var)) :
    ∀ (code : Code) (n : Nat), n ≤ (litCode c jps code n).2
  | .bind x rhs k, n => by
    simp only [litCode]
    have := litBind_le c x rhs n
    have := litCode_le c jps k (litBind c x rhs n).2
    omega
  | .jp j ps r b k, n => by
    simp only [litCode]
    have := litCode_le c ((j, ps) :: jps) b n
    have := litCode_le c ((j, ps) :: jps) k (litCode c ((j, ps) :: jps) b n).2
    omega
  | .jmp j as, n => by
    simp only [litCode]
    exact litArgs_le _ as n
  | .case x alts d, n => by
    simp only [litCode]
    have := litAlts_le c jps alts n
    have := litOpt_le c jps d (litAlts c jps alts n).2
    omega
  | .ret a, n => by
    simp only [litCode]
    exact coerceIf_le _ _ a n
  | .tcall g as, n => by
    simp only [litCode]
    exact litArgs_le _ as n
  | .trap, n => by simp [litCode]
theorem litAlts_le (c : Ctx) (jps : List (JoinId × List Var)) :
    ∀ (alts : List Alt) (n : Nat), n ≤ (litAlts c jps alts n).2
  | [], n => by simp [litAlts]
  | .mk key b :: rest, n => by
    simp only [litAlts]
    have := litCode_le c jps b n
    have := litAlts_le c jps rest (litCode c jps b n).2
    omega
theorem litOpt_le (c : Ctx) (jps : List (JoinId × List Var)) :
    ∀ (d : Option Code) (n : Nat), n ≤ (litOpt c jps d n).2
  | none, n => by simp [litOpt]
  | some b, n => by
    simp only [litOpt]
    exact litCode_le c jps b n
end

/-! ## Evaluating the emitted bindings -/

section
variable (T : Fir.Program) (k : Nat) (J : List JEntry)

theorem coerceIf_lit_eval {need : Bool} {a : Arg} {n : Nat} {ρs ρt : Env} (hv : VarsLt n a)
    (ha : a.eval ρt = a.eval ρs) :
    a.eval ρs = none ∨ ∃ ρt', Frame n ρt ρt' ∧ (coerceIf need litOf a n).2.1.eval ρt' = a.eval ρs ∧
      VarsLt (coerceIf need litOf a n).2.2 (coerceIf need litOf a n).2.1 ∧
      ∀ K, eval T k ρt J (wrap (coerceIf need litOf a n).1 K) = eval T k ρt' J K := by
  cases hs : a.eval ρs with
  | none => exact .inl rfl
  | some v =>
    right
    cases need with
    | false =>
      refine ⟨ρt, Frame.refl n ρt, by simp [coerceIf, ha, hs], ?_, fun K => rfl⟩
      simpa [coerceIf] using hv
    | true =>
      refine ⟨ρt.insert n v, fun y hy => ?_, ?_, ?_, fun K => ?_⟩
      · exact Src.NatMap.get?_insert_ne _ _ (by omega)
      · simp [coerceIf, Fir.Arg.eval, Src.NatMap.get?_insert_self]
      · intro y hy
        have e : y = n := by
          simp only [coerceIf, ↓reduceIte] at hy
          injection hy with hy
          exact hy.symm
        subst e
        simp [coerceIf]
      · simp only [coerceIf, ↓reduceIte, wrap_cons, wrap_nil]
        rw [Fir.eval_bindRhs T k ρt J n _ K (litOf_ne_call a), evalRhs_litOf, ha, hs]
        rfl

theorem litArgs_eval : ∀ (ts : List Bool) (as : List Arg) (n : Nat) {ρs ρt : Env},
    (∀ a ∈ as, VarsLt n a) → (∀ a ∈ as, a.eval ρt = a.eval ρs) →
    evalArgs ρs as = none ∨ ∃ ρt', Frame n ρt ρt' ∧
      evalArgs ρt' (litArgs ts as n).2.1 = evalArgs ρs as ∧
      ∀ K, eval T k ρt J (wrap (litArgs ts as n).1 K) = eval T k ρt' J K
  | _, [], n, _, ρt, _, _ => .inr ⟨ρt, Frame.refl n ρt, rfl, fun _ => rfl⟩
  | ts, a :: as, n, ρs, ρt, hv, ha => by
    rcases coerceIf_lit_eval T k J (need := ts.headD false && bigLit a) (n := n)
        (hv a List.mem_cons_self) (ha a List.mem_cons_self) with hn | ⟨ρ1, hf1, he1, hv1, hw1⟩
    · left; rw [Fir.evalArgs_cons, hn]; rfl
    · have hle := coerceIf_le (ts.headD false && bigLit a) litOf a n
      rcases litArgs_eval ts.tail as _
          (fun a' h' => (hv a' (List.mem_cons_of_mem _ h')).mono hle)
          (fun a' h' => (arg_eval_frame hf1 (hv a' (List.mem_cons_of_mem _ h'))).trans
            (ha a' (List.mem_cons_of_mem _ h')))
        with hn | ⟨ρ2, hf2, he2, hw2⟩
      · left; rw [Fir.evalArgs_cons, hn]; cases a.eval ρs <;> rfl
      · right
        refine ⟨ρ2, hf1.trans hf2 hle, ?_, fun K => ?_⟩
        · simp only [litArgs]
          rw [Fir.evalArgs_cons, Fir.evalArgs_cons, he2, arg_eval_frame hf2 hv1, he1]
        · simp only [litArgs, wrap_append, hw1, hw2]

end

/-! ## One rewritten binding -/

section
variable {S T : Fir.Program} (hR : ∀ ρ r, evalRhs T ρ r = evalRhs S ρ r) (k : Nat)
  (Js Jt : List JEntry)
include hR

theorem litArgs_sim {x : Var} {kk K : Code} {ρs ρt : Env} {b n : Nat}
    (mk : List Arg → Rhs) (ts : List Bool) (as : List Arg)
    (hbn : b ≤ n) (hag : Agree b ρs ρt) (has : maxArgsVar as < b)
    (hnc : ∀ as g bs, mk as ≠ .call g bs)
    (hmk : ∀ ρ ρ' as as', evalArgs ρ' as' = evalArgs ρ as →
      evalRhs S ρ' (mk as') = evalRhs S ρ (mk as))
    (hnone : ∀ ρ as, evalArgs ρ as = none → evalRhs S ρ (mk as) = .stuck)
    (hk : ∀ v ρt', RhsStep S k ρs (mk as) v → Agree b (ρs.insert x v) ρt' →
      SoE (eval S k (ρs.insert x v) Js kk) (eval T k ρt' Jt K)) :
    SoE (eval S k ρs Js (.bind x (mk as) kk))
      (eval T k ρt Jt (wrap ((litArgs ts as n).1 ++ [(x, mk (litArgs ts as n).2.1)]) K)) := by
  rcases litArgs_eval T k Jt ts as n
      (fun a ha => (varsLt_of_max (maxArgsVar_lt has a ha)).mono hbn)
      (fun a ha => arg_eval_agree hag (maxArgsVar_lt has a ha)) with hn | ⟨ρ1, hf1, he1, hw1⟩
  · left
    rw [Fir.eval_bindRhs _ _ _ _ _ _ _ (hnc as), hnone _ _ hn]
    rfl
  · rw [wrap_append, hw1, wrap_cons, wrap_nil]
    exact bind_sink hR k Js Jt (hnc as) (hnc _) (hmk _ _ _ _ he1) (hag.frame hbn hf1) hk

/-- **One binding with its big literals bound simulates the original one**, when the calls
simulate (`hcall`). -/
theorem litBind_sim (c : Ctx) {x : Var} {rhs : Rhs} {kk K : Code} {ρs ρt : Env} {b n : Nat}
    (hbn : b ≤ n) (hag : Agree b ρs ρt) (hr : maxRhsVar rhs < b)
    (hcall : ∀ g as vs, rhs = .call g as → evalArgs ρs as = some vs →
      SoE (evalCall S k g vs) (evalCall T k g vs))
    (hk : ∀ v ρt', RhsStep S k ρs rhs v → Agree b (ρs.insert x v) ρt' →
      SoE (eval S k (ρs.insert x v) Js kk) (eval T k ρt' Jt K)) :
    SoE (eval S k ρs Js (.bind x rhs kk)) (eval T k ρt Jt (wrap (litBind c x rhs n).1 K)) := by
  have same : ∀ r, maxRhsVar r < b → (∀ g as, r ≠ .call g as) →
      (∀ v ρt', RhsStep S k ρs r v → Agree b (ρs.insert x v) ρt' →
        SoE (eval S k (ρs.insert x v) Js kk) (eval T k ρt' Jt K)) →
      SoE (eval S k ρs Js (.bind x r kk)) (eval T k ρt Jt (wrap [(x, r)] K)) :=
    fun r hr hnc hk => bind_sink hR k Js Jt hnc hnc ((hR ρt r).symm.trans (evalRhs_agree hR hag hr))
      hag hk
  have hprim : ∀ (op : Lam.Prim) ρ ρ' as as', evalArgs ρ' as' = evalArgs ρ as →
      evalRhs S ρ' (.prim op as') = evalRhs S ρ (.prim op as) := by
    intro op ρ ρ' as as' h; simp only [Fir.evalRhs_prim, h]
  have hprimNone : ∀ (op : Lam.Prim) ρ as, evalArgs ρ as = none →
      evalRhs S ρ (.prim op as) = .stuck := by
    intro op ρ as h; simp only [Fir.evalRhs_prim, h]; rfl
  unfold litBind
  split
  · next ci as =>
    exact litArgs_sim hR k Js Jt (.ctor ci) _ as hbn hag hr (fun _ _ _ h => by cases h)
      (fun ρ ρ' as as' h => by simp only [Fir.evalRhs_ctor, h])
      (fun ρ as h => by simp only [Fir.evalRhs_ctor, h]; rfl) hk
  · next o as =>
    exact litArgs_sim hR k Js Jt (.prim (.arr o)) _ as hbn hag hr (fun _ _ _ h => by cases h)
      (hprim (.arr o)) (hprimNone (.arr o)) hk
  · exact same _ hr (fun _ _ h => by cases h) hk
  · next op as _ _ =>
    split
    · exact same _ hr (fun _ _ h => by cases h) hk
    · exact litArgs_sim hR k Js Jt (.prim op) _ as hbn hag hr (fun _ _ _ h => by cases h)
        (hprim op) (hprimNone op) hk
  · next a =>
    have ha : maxArgVar a < b := hr
    rcases coerceIf_lit_eval T k Jt (n := n) (need := c.tagged x && bigLit a)
        ((varsLt_of_max ha).mono hbn) (arg_eval_agree hag ha) with hn | ⟨ρ1, hf1, he1, _, hw1⟩
    · left
      rw [Fir.eval_bind_arg, Fir.evalRhs_arg, hn]
      rfl
    · rw [wrap_append, hw1, wrap_cons, wrap_nil]
      exact bind_sink hR k Js Jt (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (by simp only [Fir.evalRhs_arg, he1]) (hag.frame hbn hf1) hk
  · next g as =>
    have has : maxArgsVar as < b := hr
    rcases litArgs_eval T k Jt (c.paramsTagged g) as n
        (fun a ha => (varsLt_of_max (maxArgsVar_lt has a ha)).mono hbn)
        (fun a ha => arg_eval_agree hag (maxArgsVar_lt has a ha)) with hn | ⟨ρ1, hf1, he1, hw1⟩
    · left
      rw [Fir.eval_bindCall, hn]
      rfl
    · have hag1 := hag.frame hbn hf1
      dsimp only
      rw [wrap_append, hw1, wrap_cons, wrap_nil, Fir.eval_bindCall, Fir.eval_bindCall, he1]
      cases hvs : evalArgs ρs as with
      | none => left; rfl
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok]
        exact SoE.bind (hcall g as vs rfl hvs) fun v hv => hk _ _ ⟨vs, hvs, hv⟩ (hag1.insert x v)
  · exact same _ hr (fun _ _ h => by cases h) hk

end

/-! ## The setting -/

/-- What the simulation of `T` against `S` reads: `T` evaluates right-hand sides as `S` does,
and each function of `S` has one in `T` with the same parameters whose body is the rewrite
(`litCode`, context `ctx g`, fresh variables from at least `base g`, above every variable of the
original) of the original body. -/
structure LitEnv (S T : Fir.Program) where
  hR : ∀ ρ r, evalRhs T ρ r = evalRhs S ρ r
  known : T.known = S.known
  ctx : FunId → Ctx
  base : FunId → Nat
  funs : ∀ g fdS, S.fun? g = some fdS → ∃ fdT, T.fun? g = some fdT ∧ fdT.params = fdS.params ∧
    (∀ p ∈ fdS.params, p.1 < base g) ∧ maxCodeVar fdS.body < base g ∧
    ∃ n, base g ≤ n ∧ fdT.body = (litCode (ctx g) [] fdS.body n).1

variable {S T : Fir.Program}

/-- A join-point entry of `S` and its rewrite in `T`. -/
structure LitEntry (E : LitEnv S T) (f : FunId) (es et : JEntry) : Prop where
  id : et.id = es.id
  charged : et.charged = es.charged
  isRec : et.isRec = es.isRec
  params : et.params = es.params
  env : Agree (E.base f) es.env et.env
  paramsLt : ∀ p ∈ es.params, p < E.base f
  bodyLt : maxCodeVar es.body < E.base f
  body : ∃ jps n, E.base f ≤ n ∧ et.body = (litCode (E.ctx f) jps es.body n).1

inductive LitStack (E : LitEnv S T) (f : FunId) : List JEntry → List JEntry → Prop
  | nil : LitStack E f [] []
  | cons {es et : JEntry} {rs rt : List JEntry} :
      LitEntry E f es et → LitStack E f rs rt → LitStack E f (es :: rs) (et :: rt)

theorem LitStack.lookup {E : LitEnv S T} {f : FunId} {j : JoinId} :
    ∀ {Js Jt : List JEntry} {es : JEntry} {rs : List JEntry}, LitStack E f Js Jt →
      lookupJ j Js = some (es, rs) →
      ∃ et rt, lookupJ j Jt = some (et, rt) ∧ es.id = j ∧ LitEntry E f es et ∧ LitStack E f rs rt
  | [], _, _, _, _, h => by cases h
  | es' :: rs', _, es, rs, .cons (et := et') (rt := rt') he hr, h => by
    simp only [Fir.lookupJ] at h ⊢
    rw [he.id]
    split at h
    · next hid =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨et', rt', by simp [hid], hid, he, hr⟩
    · next hid =>
      simp only [hid, ↓reduceIte]
      exact LitStack.lookup hr h

theorem LitStack.after {E : LitEnv S T} {f : FunId} {es et : JEntry} {rs rt : List JEntry}
    (he : LitEntry E f es et) (hr : LitStack E f rs rt) :
    LitStack E f (es.after rs) (et.after rt) := by
  unfold JEntry.after
  rw [he.isRec]
  split
  · exact .cons ⟨he.id, rfl, rfl, he.params, he.env, he.paramsLt, he.bodyLt, he.body⟩ hr
  · exact hr

theorem evalAlts_lit {k : Nat} {ρs ρt : Env} {Js Jt : List JEntry} {key : Key.CtorKey} (c : Ctx)
    (jps : List (JoinId × List Var)) {b : Nat} {d : Option Code}
    (hd : ∀ dc, d = some dc → ∀ n, b ≤ n →
      SoE (eval S k ρs Js dc) (eval T k ρt Jt (litCode c jps dc n).1)) :
    ∀ (alts : List Alt) (n m : Nat), b ≤ n → b ≤ m →
      (∀ body, Alt.mk key body ∈ alts → ∀ n, b ≤ n →
        SoE (eval S k ρs Js body) (eval T k ρt Jt (litCode c jps body n).1)) →
      SoE (evalAlts S k ρs Js key alts d)
        (evalAlts T k ρt Jt key (litAlts c jps alts n).1 (litOpt c jps d m).1)
  | [], _, m, _, hm, _ => by
    simp only [litAlts]
    rw [Fir.evalAlts_nil, Fir.evalAlts_nil]
    cases d with
    | none => exact SoE.stuck _
    | some dc => exact hd dc rfl m hm
  | .mk key' body :: rest, n, m, hn, hm, harms => by
    simp only [litAlts]
    rw [Fir.evalAlts_cons, Fir.evalAlts_cons]
    split
    · next h =>
      subst h
      exact harms body List.mem_cons_self n hn
    · exact evalAlts_lit c jps hd rest _ m (Nat.le_trans hn (litCode_le c jps body n)) hm
        fun body' hb n' hn' => harms body' (List.mem_cons_of_mem _ hb) n' hn'

/-! ## The simulation -/

/-- **A body with its big literals bound simulates the original one.** -/
theorem lit_sim (E : LitEnv S T) :
    ∀ (k w : Nat) (f : FunId) (ρs ρt : Env) (Js Jt : List JEntry) (c : Code)
      (jps : List (JoinId × List Var)) (n : Nat),
      c.size + jweight Js ≤ w → maxCodeVar c < E.base f → E.base f ≤ n →
      Agree (E.base f) ρs ρt → LitStack E f Js Jt →
      SoE (eval S k ρs Js c) (eval T k ρt Jt (litCode (E.ctx f) jps c n).1) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
  have hcallk : ∀ g vs, SoE (evalCall S k g vs) (evalCall T k g vs) := by
    intro g vs
    rw [Fir.evalCall_eq, Fir.evalCall_eq]
    cases hS : S.fun? g with
    | none => exact SoE.stuck _
    | some fdS =>
      obtain ⟨fdT, hT, hps, _, hbl, n0, hn0, hbody⟩ := E.funs g fdS hS
      rw [hT]
      simp only [Result.ofOption, Result.bind_ok, Fir.callFun, hps]
      split
      · cases k with
        | zero => exact SoE.refl _
        | succ k0 =>
          simp only [later]
          rw [hbody]
          exact ihk k0 (Nat.lt_succ_self _) _ g _ _ [] [] fdS.body [] n0
            (Nat.le_refl _) hbl hn0 (fun _ _ => rfl) .nil
      · exact SoE.stuck _
  intro w
  induction w using Nat.strongRecOn with
  | ind w ihw =>
  intro f ρs ρt Js Jt c jps n hle hmax hbn hag hJ
  cases c with
  | trap =>
    simp only [litCode]
    rw [Fir.eval_trap, Fir.eval_trap]
    exact SoE.refl _
  | ret a =>
    simp only [litCode]
    have ha : maxArgVar a < E.base f := hmax
    rcases coerceIf_lit_eval T k Jt (n := n)
        (need := ((E.ctx f).L.retWidth (E.ctx f).f).isNone && bigLit a)
        ((varsLt_of_max ha).mono hbn) (arg_eval_agree hag ha) with hn | ⟨ρ1, _, he1, _, hw1⟩
    · left
      rw [Fir.eval_ret, hn]
      rfl
    · rw [hw1, Fir.eval_ret, Fir.eval_ret, he1]
      exact SoE.refl _
  | tcall g as =>
    have has : maxArgsVar as < E.base f := hmax
    simp only [litCode]
    rcases litArgs_eval T k Jt ((E.ctx f).paramsTagged g) as n
        (fun a ha => (varsLt_of_max (maxArgsVar_lt has a ha)).mono hbn)
        (fun a ha => arg_eval_agree hag (maxArgsVar_lt has a ha)) with hn | ⟨ρ1, _, he1, hw1⟩
    · left
      rw [Fir.eval_tcall, hn]
      rfl
    · rw [hw1, Fir.eval_tcall, Fir.eval_tcall, he1]
      cases hvs : evalArgs ρs as with
      | none => left; rfl
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok]
        exact hcallk g vs
  | bind x rhs k' =>
    have hmx : x < E.base f ∧ maxRhsVar rhs < E.base f ∧ maxCodeVar k' < E.base f := by
      simp only [maxCodeVar, Nat.max_lt] at hmax
      exact ⟨hmax.1, hmax.2.1, hmax.2.2⟩
    have hlt : k'.size + jweight Js < w := by
      simp only [Fir.Code.size] at hle
      omega
    simp only [litCode]
    refine litBind_sim E.hR k Js Jt (E.ctx f) hbn hag hmx.2.1 (fun g _ vs _ _ => hcallk g vs) ?_
    intro v ρt' _ hag'
    exact ihw _ hlt f (ρs.insert x v) ρt' Js Jt k' jps _ (Nat.le_refl _) hmx.2.2
      (Nat.le_trans hbn (litBind_le _ _ _ _)) hag' hJ
  | jp j ps r body k' =>
    have hm : ps.foldl Nat.max 0 < E.base f ∧ maxCodeVar body < E.base f ∧
        maxCodeVar k' < E.base f := by
      simp only [maxCodeVar, Nat.max_lt] at hmax
      exact ⟨hmax.1, hmax.2.1, hmax.2.2⟩
    simp only [litCode]
    rw [Fir.eval_jp, Fir.eval_jp]
    have hlt : k'.size + jweight ((⟨j, false, ρs, ps, body, r⟩ : JEntry) :: Js) < w := by
      simp only [Fir.Code.size] at hle
      simp only [Fir.jweight, Fir.JEntry.weight, Bool.false_eq_true, ↓reduceIte]
      omega
    exact ihw _ hlt f ρs ρt _ _ k' _ _ (Nat.le_refl _) hm.2.2
      (Nat.le_trans hbn (litCode_le _ _ body n)) hag
      (.cons ⟨rfl, rfl, rfl, rfl, hag, fun p hp => Nat.lt_of_le_of_lt (foldl_max_ge_mem 0 hp) hm.1,
        hm.2.1, ⟨_, n, hbn, rfl⟩⟩ hJ)
  | jmp j as =>
    have has : maxArgsVar as < E.base f := hmax
    simp only [litCode]
    rcases litArgs_eval T k Jt _ as n
        (fun a ha => (varsLt_of_max (maxArgsVar_lt has a ha)).mono hbn)
        (fun a ha => arg_eval_agree hag (maxArgsVar_lt has a ha)) with hn | ⟨ρ1, _, he1, hw1⟩
    · left
      rw [Fir.eval_jmp, hn]
      cases lookupJ j Js <;> rfl
    · rw [hw1, Fir.eval_jmp, Fir.eval_jmp]
      cases hl : lookupJ j Js with
      | none => left; rfl
      | some p =>
        obtain ⟨es, rs⟩ := p
        obtain ⟨et, rt, hlt, _, her, hrs⟩ := hJ.lookup hl
        rw [hlt, he1]
        cases hvs : evalArgs ρs as with
        | none => left; rfl
        | some vs =>
          simp only [Result.ofOption, Result.bind_ok, Fir.jumpTo, her.params, her.charged]
          obtain ⟨jps_e, n_e, hn_e, hbody_e⟩ := her.body
          have hag' := bindAll_agree es.params vs her.env her.paramsLt
          have hJ' : LitStack E f (es.after rs) (et.after rt) := LitStack.after her hrs
          rw [hbody_e]
          by_cases hlen : vs.length = es.params.length
          · simp only [hlen, ↓reduceIte]
            cases hch : es.charged with
            | true =>
              simp only [↓reduceIte]
              cases k with
              | zero => exact SoE.refl _
              | succ k0 =>
                simp only [later]
                exact ihk k0 (Nat.lt_succ_self _) _ f _ _ _ _ es.body jps_e n_e
                  (Nat.le_refl _) her.bodyLt hn_e hag' hJ'
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hw := Fir.lookupJ_weight j hl
              have hafter := Fir.JEntry.jweight_after es rs
              have hlt2 : es.body.size + jweight (es.after rs) < w := by
                simp only [Fir.Code.size] at hle
                simp only [Fir.JEntry.weight, hch, Bool.false_eq_true, ↓reduceIte] at hw
                omega
              exact ihw _ hlt2 f _ _ _ _ es.body jps_e n_e (Nat.le_refl _) her.bodyLt hn_e
                hag' hJ'
          · simp only [hlen, ↓reduceIte]
            exact SoE.stuck _
  | case x alts d =>
    have hm : x < E.base f ∧ maxAltsVar alts < E.base f ∧ maxOptVar d < E.base f := by
      simp only [maxCodeVar, Nat.max_lt] at hmax
      exact ⟨hmax.1, hmax.2.1, hmax.2.2⟩
    simp only [litCode]
    rw [Fir.eval_case, Fir.eval_case, hag x hm.1, E.known]
    cases hx : ρs.get? x with
    | none => exact SoE.stuck _
    | some v =>
      simp only [Result.ofOption, Result.bind_ok]
      cases hasc : v.asCtor S.known with
      | none => exact SoE.refl _
      | some p =>
        obtain ⟨key, flds⟩ := p
        simp only
        refine evalAlts_lit (E.ctx f) jps (b := E.base f) ?_ alts n _ hbn
          (Nat.le_trans hbn (litAlts_le _ _ _ _)) ?_
        · intro dc e n' hn'
          subst e
          exact ihw _ (by simp only [Fir.Code.size, Fir.Code.optSize] at hle; omega) f ρs ρt
            Js Jt dc jps n' (Nat.le_refl _) hm.2.2 hn' hag hJ
        · intro body hmem n' hn'
          exact ihw _ (by have := altsSize_mem hmem; simp only [Fir.Code.size] at hle; omega) f
            ρs ρt Js Jt body jps n' (Nat.le_refl _)
            (Nat.lt_of_le_of_lt (maxAltsVar_mem hmem) hm.2.1) hn' hag hJ

/-- The calls of `T` simulate those of `S`. -/
theorem litCall_sim (E : LitEnv S T) (k : Nat) (g : FunId) (vs : List Val) :
    SoE (evalCall S k g vs) (evalCall T k g vs) := by
  rw [Fir.evalCall_eq, Fir.evalCall_eq]
  cases hS : S.fun? g with
  | none => exact SoE.stuck _
  | some fdS =>
    obtain ⟨fdT, hT, hps, _, hbl, n0, hn0, hbody⟩ := E.funs g fdS hS
    rw [hT]
    simp only [Result.ofOption, Result.bind_ok, Fir.callFun, hps]
    split
    · cases k with
      | zero => exact SoE.refl _
      | succ k0 =>
        simp only [later]
        rw [hbody]
        exact lit_sim E k0 _ g _ _ [] [] fdS.body [] n0 (Nat.le_refl _) hbl hn0
          (fun _ _ => rfl) .nil
    · exact SoE.stuck _

/-- **Every run of `T` is one of `S`**, when they export the same roots. -/
theorem litRun_soe (E : LitEnv S T) (hex : T.exports = S.exports) (i : Nat × List Nat)
    (k : Nat) : SoE (Fir.firRun S i k) (Fir.firRun T i k) := by
  obtain ⟨r, ns⟩ := i
  unfold Fir.firRun
  rw [hex]
  cases hr : S.exports[r]? with
  | none => exact SoE.refl _
  | some f =>
    dsimp only
    cases hS : S.fun? f with
    | none => exact SoE.stuck _
    | some fdS =>
      obtain ⟨fdT, hT, hps, -⟩ := E.funs f fdS hS
      rw [hT]
      dsimp only
      rw [hps]
      unfold Sem.entryRun
      split
      · exact litCall_sim E k f _
      · split
        · exact SoE.refl _
        · exact SoE.bind (litCall_sim E k f _) (fun _ _ => SoE.refl _)

end IxCC.Cfg.Rc.NatCells.Box
