import IxCC.Own.Plain.UntailBorrow
import IxCC.Fir.Proof.Lang
import IxCC.Src.Proof.NatMap
import IxCC.Sem.Forall2

/-! # Soundness of non-self tail-call borrow untailing (`Own.Plain.UntailBorrow`)

Proves exact `Fir.eval` equality at the exact same clock (`Sim Eq id`) for
`Own.Plain.UntailBorrow.run`, plus metadata preservation (`run_size`, `run_exports`,
`run_ctors`, `run_known`, `run_fun?`, `run_fun_params`). -/

set_option autoImplicit false

namespace IxCC.Own.Plain.UntailBorrow

open IxCC.Fir
open IxCC.Sem (Result Sim Forall2 Lang)

/-! ## Metadata preservation -/

theorem run_size (P : Program) : (run P).size = P.size := rfl
theorem run_exports (P : Program) : (run P).exports = P.exports := rfl
theorem run_ctors (P : Program) : (run P).ctors = P.ctors := rfl
theorem run_known (P : Program) : (run P).known = P.known := rfl

private theorem mapWithKeyAux_get? {α β : Type} (fn : Nat → α → β) :
    ∀ (m : Src.NatMap α) (k w x : Nat),
      (mapWithKeyAux fn k w m).get? x = (m.get? x).map (fn (k + x * w))
  | .leaf, _, _, _ => rfl
  | .node v z o, k, w, x => by
    simp only [mapWithKeyAux, Src.NatMap.get?_node_eq]
    by_cases hx0 : x == 0
    · have hx : x = 0 := beq_iff_eq.mp hx0
      subst hx
      simp
    · simp only [hx0, Bool.false_eq_true, ↓reduceIte]
      by_cases hmod : x % 2 == 0
      · simp only [hmod, ↓reduceIte]
        rw [mapWithKeyAux_get? fn z k (2 * w) (x / 2)]
        have h : k + x / 2 * (2 * w) = k + x * w := by
          have hm : x % 2 = 0 := beq_iff_eq.mp hmod
          have hmul : x / 2 * 2 = x := by omega
          calc k + x / 2 * (2 * w) = k + (x / 2 * 2) * w := by rw [Nat.mul_assoc]
            _ = k + x * w := by rw [hmul]
        rw [h]
      · simp only [hmod, Bool.false_eq_true, ↓reduceIte]
        rw [mapWithKeyAux_get? fn o (k + w) (2 * w) (x / 2)]
        have h : k + w + x / 2 * (2 * w) = k + x * w := by
          have hm : x % 2 = 1 := by
            have hne : x % 2 ≠ 0 := fun h0 => by simp [h0] at hmod
            omega
          have hmul : x / 2 * 2 + 1 = x := by omega
          calc k + w + x / 2 * (2 * w)
              = k + (1 * w + (x / 2 * 2) * w) := by
                  rw [Nat.one_mul, Nat.mul_assoc, Nat.add_assoc]
            _ = k + (1 + x / 2 * 2) * w := by rw [Nat.add_mul]
            _ = k + x * w := by rw [Nat.add_comm 1, hmul]
        rw [h]

theorem run_fun? (P : Program) (f : FunId) :
    (run P).fun? f =
      (P.fun? f).map (rewriteFun P (buildAdj P)
        (P.exports.foldl (fun s g => s.insert g) .leaf)
        (inferOptBorrows P (buildAdj P) (P.exports.foldl (fun s g => s.insert g) .leaf) false)
        (inferOptBorrows P (buildAdj P) (P.exports.foldl (fun s g => s.insert g) .leaf) true) f) := by
  unfold run Program.fun?
  dsimp only
  rw [mapWithKeyAux_get?]
  simp

theorem run_fun_params (P : Program) {f : FunId} {fd : Fun} (hfd : P.fun? f = some fd) :
    ∃ fd', (run P).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  rw [run_fun?, hfd]
  exact ⟨_, rfl, rfl⟩

theorem evalRhs_run (P : Program) (ρ : Env) (r : Rhs) :
    evalRhs (run P) ρ r = evalRhs P ρ r := by
  cases r <;> rfl

/-! ## Structural untailing relation -/

mutual
private inductive UntailRel : Code → Code → Prop
  | bind {x : Var} {r : Rhs} {k₁ k₂ : Code} :
      UntailRel k₁ k₂ → UntailRel (.bind x r k₁) (.bind x r k₂)
  | jp {j : JoinId} {ps : List Var} {rec : Bool} {b₁ b₂ k₁ k₂ : Code} :
      UntailRel b₁ b₂ → UntailRel k₁ k₂ → UntailRel (.jp j ps rec b₁ k₁) (.jp j ps rec b₂ k₂)
  | jmp {j : JoinId} {as : List Arg} : UntailRel (.jmp j as) (.jmp j as)
  | case {x : Var} {alts₁ alts₂ : List Alt} {d₁ d₂ : Option Code} :
      UntailAltsRel alts₁ alts₂ → UntailOptRel d₁ d₂ →
      UntailRel (.case x alts₁ d₁) (.case x alts₂ d₂)
  | ret {a : Arg} : UntailRel (.ret a) (.ret a)
  | tcall_same {g : FunId} {as : List Arg} : UntailRel (.tcall g as) (.tcall g as)
  | tcall_untail {x : Var} {g : FunId} {as : List Arg} :
      UntailRel (.tcall g as) (.bind x (.call g as) (.ret (.var x)))
  | trap : UntailRel .trap .trap

private inductive UntailAltsRel : List Alt → List Alt → Prop
  | nil : UntailAltsRel [] []
  | cons {key : Key.CtorKey} {b₁ b₂ : Code} {r₁ r₂ : List Alt} :
      UntailRel b₁ b₂ → UntailAltsRel r₁ r₂ →
      UntailAltsRel (.mk key b₁ :: r₁) (.mk key b₂ :: r₂)

private inductive UntailOptRel : Option Code → Option Code → Prop
  | none : UntailOptRel none none
  | some {c₁ c₂ : Code} : UntailRel c₁ c₂ → UntailOptRel (some c₁) (some c₂)
end

mutual
private theorem rewriteCode_rel (P : Program) (adj : Src.NatMap (List FunId)) (expSet : Src.NatSet)
    (optBorrows : Src.NatMap (List Bool)) (f : FunId) (imm pbrw : Src.NatSet) (next : Nat) :
    ∀ c, UntailRel c (rewriteCode P adj expSet optBorrows f imm pbrw next c).1
  | .bind x r k => by
    simp only [rewriteCode]
    exact .bind (rewriteCode_rel P adj expSet optBorrows f _ _ next k)
  | .jp j ps rec b k => by
    simp only [rewriteCode]
    exact .jp (rewriteCode_rel P adj expSet optBorrows f _ _ next b)
      (rewriteCode_rel P adj expSet optBorrows f imm pbrw _ k)
  | .jmp j as => .jmp
  | .case x alts d => by
    simp only [rewriteCode]
    exact .case (rewriteAlts_rel P adj expSet optBorrows f imm pbrw next alts)
      (rewriteOpt_rel P adj expSet optBorrows f imm pbrw _ d)
  | .ret a => .ret
  | .tcall g as => by
    simp only [rewriteCode]
    split
    · exact .tcall_untail
    · exact .tcall_same
  | .trap => .trap

private theorem rewriteAlts_rel (P : Program) (adj : Src.NatMap (List FunId)) (expSet : Src.NatSet)
    (optBorrows : Src.NatMap (List Bool)) (f : FunId) (imm pbrw : Src.NatSet) (next : Nat) :
    ∀ alts, UntailAltsRel alts (rewriteAlts P adj expSet optBorrows f imm pbrw next alts).1
  | [] => .nil
  | .mk _ b :: rest => by
    simp only [rewriteAlts]
    exact .cons (rewriteCode_rel P adj expSet optBorrows f imm pbrw next b)
      (rewriteAlts_rel P adj expSet optBorrows f imm pbrw _ rest)

private theorem rewriteOpt_rel (P : Program) (adj : Src.NatMap (List FunId)) (expSet : Src.NatSet)
    (optBorrows : Src.NatMap (List Bool)) (f : FunId) (imm pbrw : Src.NatSet) (next : Nat) :
    ∀ d, UntailOptRel d (rewriteOpt P adj expSet optBorrows f imm pbrw next d).1
  | none => .none
  | some c => by
    simp only [rewriteOpt]
    exact .some (rewriteCode_rel P adj expSet optBorrows f imm pbrw next c)
end

/-! ## Exact semantic equality at the same clock -/

private def JEntryUntail (e₁ e₂ : JEntry) : Prop :=
  e₁.id = e₂.id ∧ e₁.charged = e₂.charged ∧ e₁.env = e₂.env ∧ e₁.params = e₂.params ∧
  e₁.isRec = e₂.isRec ∧ UntailRel e₁.body e₂.body

private theorem JEntryUntail.after {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JEntryUntail e₁ e₂) (hr : Forall2 JEntryUntail r₁ r₂) :
    Forall2 JEntryUntail (e₁.after r₁) (e₂.after r₂) := by
  obtain ⟨hid, _, henv, hps, hrec, hbody⟩ := he
  unfold JEntry.after
  rw [← hrec]
  cases e₁.isRec with
  | false => simpa using hr
  | true =>
    simp only [↓reduceIte]
    exact Forall2.cons ⟨hid, rfl, henv, hps, rfl, hbody⟩ hr

private theorem lookupJ_untail (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 JEntryUntail J₁ J₂ →
      (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
      ∃ e₁ rest₁ e₂ rest₂,
        lookupJ j J₁ = some (e₁, rest₁) ∧ lookupJ j J₂ = some (e₂, rest₂) ∧
        JEntryUntail e₁ e₂ ∧ Forall2 JEntryUntail rest₁ rest₂
  | [], [], .nil => Or.inl ⟨rfl, rfl⟩
  | e₁ :: r₁, e₂ :: r₂, .cons he hr => by
    simp only [lookupJ, ← he.1]
    split
    · exact Or.inr ⟨e₁, r₁, e₂, r₂, rfl, rfl, he, hr⟩
    · exact lookupJ_untail j hr

mutual
private theorem eval_untail_eq (P : Program) (k : Nat) (ρ : Env)
    {J₁ J₂ : List JEntry} (c₁ c₂ : Code)
    (hr : UntailRel c₁ c₂) (hJ : Forall2 JEntryUntail J₁ J₂) :
    eval P k ρ J₁ c₁ = eval (run P) k ρ J₂ c₂ := by
  match c₁, c₂, hr with
  | .bind x r k₁, .bind _ _ k₂, .bind hk =>
    cases r with
    | call g as =>
      rw [eval_bindCall, eval_bindCall]
      cases evalArgs ρ as with
      | none => rfl
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok, evalCall_untail_eq P k g vs]
        cases evalCall (run P) k g vs with
        | ok v => simp only [Result.bind_ok]; exact eval_untail_eq P k (ρ.insert x v) k₁ k₂ hk hJ
        | timeout | resource _ | trap | stuck => rfl
    | arg a =>
      rw [eval_bind_arg, eval_bind_arg, evalRhs_run]
      cases evalRhs P ρ (.arg a) with
      | ok v => simp only [Result.bind_ok]; exact eval_untail_eq P k (ρ.insert x v) k₁ k₂ hk hJ
      | timeout | resource _ | trap | stuck => rfl
    | ctor ci as =>
      rw [eval_bind_ctor, eval_bind_ctor, evalRhs_run]
      cases evalRhs P ρ (.ctor ci as) with
      | ok v => simp only [Result.bind_ok]; exact eval_untail_eq P k (ρ.insert x v) k₁ k₂ hk hJ
      | timeout | resource _ | trap | stuck => rfl
    | proj z ci i =>
      rw [eval_bind_proj, eval_bind_proj, evalRhs_run]
      cases evalRhs P ρ (.proj z ci i) with
      | ok v => simp only [Result.bind_ok]; exact eval_untail_eq P k (ρ.insert x v) k₁ k₂ hk hJ
      | timeout | resource _ | trap | stuck => rfl
    | prim op as =>
      rw [eval_bind_prim, eval_bind_prim, evalRhs_run]
      cases evalRhs P ρ (.prim op as) with
      | ok v => simp only [Result.bind_ok]; exact eval_untail_eq P k (ρ.insert x v) k₁ k₂ hk hJ
      | timeout | resource _ | trap | stuck => rfl
  | .jp j ps rec b₁ k₁, .jp _ _ _ b₂ k₂, .jp hb hk =>
    rw [eval_jp, eval_jp]
    exact eval_untail_eq P k ρ k₁ k₂ hk (Forall2.cons ⟨rfl, rfl, rfl, rfl, rfl, hb⟩ hJ)
  | .jmp j as, .jmp _ _, .jmp =>
    rw [eval_jmp, eval_jmp]
    rcases lookupJ_untail j hJ with ⟨h1, h2⟩ | ⟨e₁, rest₁, e₂, rest₂, h1, h2, he, hrest⟩
    · rw [h1, h2]; rfl
    · rw [h1, h2]
      cases evalArgs ρ as with
      | none => rfl
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok, jumpTo]
        have hafter := he.after hrest
        obtain ⟨_, hchg, henv, hps, _, hbody⟩ := he
        rw [← hps, ← hchg, ← henv]
        by_cases hlen : vs.length = e₁.params.length
        · simp only [hlen, ↓reduceIte]
          cases hc : e₁.charged with
          | true =>
            simp only [↓reduceIte]
            cases k with
            | zero => rfl
            | succ k =>
              simp only [Sem.later_succ]
              exact eval_untail_eq P k (bindAll e₁.env e₁.params vs) e₁.body e₂.body hbody hafter
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact eval_untail_eq P k (bindAll e₁.env e₁.params vs) e₁.body e₂.body hbody hafter
        · simp [hlen]
  | .case x alts₁ d₁, .case _ alts₂ d₂, .case halts hd =>
    rw [eval_case, eval_case, run_known]
    cases ρ.get? x with
    | none => rfl
    | some v =>
      simp only [Result.ofOption, Result.bind_ok]
      cases v.asCtor P.known with
      | none => rfl
      | some p => exact evalAlts_untail_eq P k ρ p.1 alts₁ alts₂ d₁ d₂ halts hd hJ
  | .ret a, .ret _, .ret => rw [eval_ret, eval_ret]
  | .tcall g as, .tcall _ _, .tcall_same =>
    rw [eval_tcall, eval_tcall]
    cases evalArgs ρ as with
    | none => rfl
    | some vs => simp only [Result.ofOption, Result.bind_ok, evalCall_untail_eq P k g vs]
  | .tcall g as, .bind x (.call _ _) (.ret (.var _)), .tcall_untail =>
    rw [eval_tcall, eval_bindCall]
    cases evalArgs ρ as with
    | none => rfl
    | some vs =>
      simp only [Result.ofOption, Result.bind_ok, evalCall_untail_eq P k g vs]
      cases evalCall (run P) k g vs with
      | ok v =>
        simp [Result.bind_ok, eval_ret, Arg.eval, Src.NatMap.get?_insert_self, Result.ofOption]
      | timeout | resource _ | trap | stuck => rfl
  | .trap, .trap, .trap => rw [eval_trap, eval_trap]
termination_by (k, c₁.size + jweight J₁)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right
       have hw := lookupJ_weight j h1
       rw [JEntry.jweight_after]
       simp only [JEntry.weight, hc, Bool.false_eq_true, ↓reduceIte] at hw
       simp only [Code.size]
       omega)
    | (apply Prod.Lex.right
       simp only [jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]
       try simp only [Code.size]
       omega)
    | (apply Prod.Lex.right
       try simp only [Code.size]
       omega)

private theorem evalAlts_untail_eq (P : Program) (k : Nat) (ρ : Env)
    {J₁ J₂ : List JEntry} (key : Key.CtorKey)
    (alts₁ alts₂ : List Alt) (d₁ d₂ : Option Code)
    (halts : UntailAltsRel alts₁ alts₂) (hd : UntailOptRel d₁ d₂)
    (hJ : Forall2 JEntryUntail J₁ J₂) :
    evalAlts P k ρ J₁ key alts₁ d₁ = evalAlts (run P) k ρ J₂ key alts₂ d₂ := by
  match alts₁, alts₂, halts with
  | [], [], .nil =>
    rw [evalAlts_nil, evalAlts_nil]
    match d₁, d₂, hd with
    | none, none, .none => rfl
    | some c₁, some c₂, .some hc => exact eval_untail_eq P k ρ c₁ c₂ hc hJ
  | .mk key' b₁ :: r₁, .mk _ b₂ :: r₂, .cons hb hr =>
    rw [evalAlts_cons, evalAlts_cons]
    split
    · exact eval_untail_eq P k ρ b₁ b₂ hb hJ
    · exact evalAlts_untail_eq P k ρ key r₁ r₂ d₁ d₂ hr hd hJ
termination_by (k, Code.altsSize alts₁ + Code.optSize d₁ + jweight J₁ + 1)
decreasing_by
  all_goals simp_wf
  all_goals apply Prod.Lex.right
  all_goals try simp only [Code.altsSize]
  all_goals try simp only [Code.optSize]
  all_goals first
    | omega
    | (have := Code.size_pos b₁; omega)

theorem evalCall_untail_eq (P : Program) (k : Nat) (f : FunId) (vs : List Val) :
    evalCall P k f vs = evalCall (run P) k f vs := by
  rw [evalCall_eq, evalCall_eq, run_fun?]
  cases P.fun? f with
  | none => rfl
  | some fd =>
    simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun, rewriteFun]
    by_cases hlen : vs.length = fd.params.length
    · simp only [hlen, ↓reduceIte]
      cases k with
      | zero => rfl
      | succ k =>
        simp only [Sem.later_succ]
        exact eval_untail_eq P k (bindAll .leaf (fd.params.map (·.1)) vs) fd.body _
          (rewriteCode_rel P _ _ _ f _ _ _ fd.body) .nil
    · simp [hlen]
termination_by (k, 0)
decreasing_by
  all_goals simp_wf
  all_goals apply Prod.Lex.left; omega
end

/-! ## Clocked simulation and language refinement -/

theorem run_call_sim (P : Program) (f : FunId) (vs : List Val) :
    Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (run P) k f vs) where
  forward k _ := ⟨k, by
    show Result.Refines Eq (evalCall P k f vs) (evalCall (run P) k f vs)
    rw [evalCall_untail_eq]
    exact Result.Refines.refl fun _ => rfl⟩
  timeout k h := Or.inl (by
    change evalCall P k f vs = .timeout at h
    change evalCall (run P) k f vs = .timeout
    rw [← evalCall_untail_eq]; exact h)

theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (run P) i) := by
  obtain ⟨r, ns⟩ := i
  show Sim Eq id (firRun P (r, ns)) (firRun (run P) (r, ns))
  unfold firRun
  rw [run_exports]
  cases P.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    simp only [run_fun?]
    cases P.fun? f with
    | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      simp only [Option.map_some, rewriteFun]
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]
        exact run_call_sim P f (litArgs ns)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]
            exact Sim.okConst rfl
          · simp only [hn, ↓reduceIte]
            exact Sim.laterConst rfl (fun k h => h)
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (run_call_sim P f (litArgs (ns.take fd.params.length)))
            fun _ _ _ => rfl

theorem run_retained (P : Program) (i : Nat × List Nat) :
    Sem.Behaviour.Refines Eq (Lang.behaviour P i) (Lang.behaviour (run P) i) :=
  (run_sim P i).refines (Lang.mono P i) (Lang.mono (run P) i)

theorem run_refines (P : Program) : Sem.Refines P (run P) :=
  Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i =>
    ⟨id, (run_sim P i).mono fun _ _ h => by rw [h]; rfl⟩

end IxCC.Own.Plain.UntailBorrow
