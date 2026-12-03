import IxCC.Own.Plain.FirOpt
import IxCC.Own.Plain.Proof.Sink
import IxCC.Own.Plain.Proof.CafHoist
import IxCC.Own.Plain.Proof.UnboxProd
import IxCC.Own.Plain.Proof.SpecInline
import IxCC.Own.Plain.Proof.NatDemand
import IxCC.Own.Plain.Proof.AlphaRename

/-! # Combined soundness proof for `IxCC.Own.Plain.FirOpt` -/

set_option autoImplicit false

namespace IxCC.Own.Plain.FirOpt

open IxCC.Fir
open IxCC.Sem (Result Sim Lang Forall2)

/-! ## Soundness of `unTailBorrow` (`Sim Eq id`) -/

private theorem unTailBorrow_size (P : Program) : (unTailBorrow P).size = P.size := rfl
private theorem unTailBorrow_exports (P : Program) : (unTailBorrow P).exports = P.exports := rfl
private theorem unTailBorrow_ctors (P : Program) : (unTailBorrow P).ctors = P.ctors := rfl
private theorem unTailBorrow_known (P : Program) : (unTailBorrow P).known = P.known := rfl

private theorem evalRhs_unTailBorrow (P : Program) (ρ : Env) (r : Rhs) :
    evalRhs (unTailBorrow P) ρ r = evalRhs P ρ r := by
  cases r <;> rfl

private def JEntryUT (pred : FunId → List Arg → Bool) (fresh : Var) (e₁ e₂ : JEntry) : Prop :=
  e₁.id = e₂.id ∧
  e₁.charged = e₂.charged ∧
  e₁.env = e₂.env ∧
  e₁.params = e₂.params ∧
  e₂.body = unTailCode pred fresh e₁.body ∧
  e₁.isRec = e₂.isRec

private theorem JEntryUT.after {pred : FunId → List Arg → Bool} {fresh : Var}
    {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JEntryUT pred fresh e₁ e₂) (hr : Forall2 (JEntryUT pred fresh) r₁ r₂) :
    Forall2 (JEntryUT pred fresh) (e₁.after r₁) (e₂.after r₂) := by
  obtain ⟨hid, _, henv, hp, hb, hrec⟩ := he
  unfold JEntry.after; rw [← hrec]
  split
  · exact .cons ⟨hid, rfl, henv, hp, hb, rfl⟩ hr
  · exact hr

private theorem lookupJ_UT {pred : FunId → List Arg → Bool} {fresh : Var} (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 (JEntryUT pred fresh) J₁ J₂ →
      (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
      ∃ e₁ r₁ e₂ r₂,
        lookupJ j J₁ = some (e₁, r₁) ∧ lookupJ j J₂ = some (e₂, r₂) ∧
        JEntryUT pred fresh e₁ e₂ ∧ Forall2 (JEntryUT pred fresh) r₁ r₂
  | [], [], .nil => .inl ⟨rfl, rfl⟩
  | e₁ :: J₁, e₂ :: J₂, .cons he hrest => by
    simp only [lookupJ, ← he.1]
    split
    · exact .inr ⟨e₁, J₁, e₂, J₂, rfl, rfl, he, hrest⟩
    · exact lookupJ_UT j hrest

private theorem unTailBorrow_fun? (P : Program) (f : FunId) :
    ∃ pred fresh, (unTailBorrow P).fun? f =
      (P.fun? f).map (fun fd => { fd with body := unTailCode pred fresh fd.body }) := by
  unfold unTailBorrow Fir.Program.fun?
  dsimp only
  rw [CafHoist.mapWithKeyAux_get? _ P.funs 0 1 f]
  simp only [Nat.zero_add, Nat.one_mul]
  cases h : P.funs.get? f with
  | none => exact ⟨fun _ _ => false, 0, rfl⟩
  | some fd => exact ⟨_, _, rfl⟩

mutual
private theorem eval_unTailCode_eq (P : Program) (k : Nat) (pred : FunId → List Arg → Bool)
    (fresh : Var) (ρ : Env) {J₁ J₂ : List JEntry} (c : Code)
    (hJ : Forall2 (JEntryUT pred fresh) J₁ J₂) :
    eval (unTailBorrow P) k ρ J₂ (unTailCode pred fresh c) = eval P k ρ J₁ c := by
  cases c with
  | bind x r body =>
    cases r with
    | call g as =>
      simp only [unTailCode]
      rw [eval_bindCall, eval_bindCall]
      cases evalArgs ρ as with
      | none => rfl
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok]
        rw [evalCall_unTailBorrow_eq P k g vs]
        cases evalCall P k g vs with
        | ok v =>
          simp only [Result.bind_ok]
          exact eval_unTailCode_eq P k pred fresh (ρ.insert x v) body hJ
        | timeout | resource _ | trap | stuck => rfl
    | arg a =>
      simp only [unTailCode]; rw [eval_bind_arg, eval_bind_arg, evalRhs_unTailBorrow]
      cases evalRhs P ρ (.arg a) with
      | ok v => simp only [Result.bind_ok]; exact eval_unTailCode_eq P k pred fresh (ρ.insert x v) body hJ
      | timeout | resource _ | trap | stuck => rfl
    | ctor ci as =>
      simp only [unTailCode]; rw [eval_bind_ctor, eval_bind_ctor, evalRhs_unTailBorrow]
      cases evalRhs P ρ (.ctor ci as) with
      | ok v => simp only [Result.bind_ok]; exact eval_unTailCode_eq P k pred fresh (ρ.insert x v) body hJ
      | timeout | resource _ | trap | stuck => rfl
    | proj z ci i =>
      simp only [unTailCode]; rw [eval_bind_proj, eval_bind_proj, evalRhs_unTailBorrow]
      cases evalRhs P ρ (.proj z ci i) with
      | ok v => simp only [Result.bind_ok]; exact eval_unTailCode_eq P k pred fresh (ρ.insert x v) body hJ
      | timeout | resource _ | trap | stuck => rfl
    | prim op as =>
      simp only [unTailCode]; rw [eval_bind_prim, eval_bind_prim, evalRhs_unTailBorrow]
      cases evalRhs P ρ (.prim op as) with
      | ok v => simp only [Result.bind_ok]; exact eval_unTailCode_eq P k pred fresh (ρ.insert x v) body hJ
      | timeout | resource _ | trap | stuck => rfl
  | jp j ps rec b body =>
    simp only [unTailCode]; rw [eval_jp, eval_jp]
    exact eval_unTailCode_eq P k pred fresh ρ body
      (.cons ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hJ)
  | jmp j as =>
    simp only [unTailCode]; rw [eval_jmp, eval_jmp]
    rcases lookupJ_UT j hJ with ⟨h1, h2⟩ | ⟨e₁, r₁, e₂, r₂, h1, h2, he, hr⟩
    · rw [h1, h2]; rfl
    · rw [h1, h2]
      simp only [Result.ofOption, Result.bind_ok]
      cases evalArgs ρ as with
      | none => rfl
      | some vs =>
        obtain ⟨hid, hch, henv, hps, hbd, hrec⟩ := he
        simp only [Result.bind_ok, jumpTo, ← hps, ← hch, ← henv, hbd]
        by_cases hlen : vs.length = e₁.params.length
        · simp only [hlen, ↓reduceIte]
          cases hch1 : e₁.charged with
          | true =>
            cases k with
            | zero => rfl
            | succ k' =>
              simp only [Sem.later_succ]
              exact eval_unTailCode_eq P k' pred fresh (bindAll e₁.env e₁.params vs) e₁.body
                (JEntryUT.after ⟨hid, hch, henv, hps, hbd, hrec⟩ hr)
          | false =>
            exact eval_unTailCode_eq P k pred fresh (bindAll e₁.env e₁.params vs) e₁.body
              (JEntryUT.after ⟨hid, hch, henv, hps, hbd, hrec⟩ hr)
        · simp only [hlen, ↓reduceIte]
  | case s alts d =>
    simp only [unTailCode]; rw [eval_case, eval_case]
    cases ρ.get? s with
    | none => rfl
    | some v =>
      simp only [Result.ofOption, Result.bind_ok, unTailBorrow_known]
      cases v.asCtor P.known with
      | none => rfl
      | some p => exact evalAlts_unTailCode_eq P k pred fresh ρ p.1 alts d hJ
  | ret a => simp only [unTailCode]; rw [eval_ret, eval_ret]
  | tcall g as =>
    simp only [unTailCode]
    by_cases h : pred g as = true
    · simp only [h, ↓reduceIte]
      rw [eval_bindCall, eval_tcall]
      cases evalArgs ρ as with
      | none => rfl
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok]
        rw [evalCall_unTailBorrow_eq P k g vs]
        cases evalCall P k g vs with
        | ok v =>
          simp only [Result.bind_ok, eval_ret, Arg.eval, Src.NatMap.get?_insert_self, Result.ofOption]
        | timeout | resource _ | trap | stuck => rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [eval_tcall, eval_tcall]
      cases evalArgs ρ as with
      | none => rfl
      | some vs => exact evalCall_unTailBorrow_eq P k g vs
  | trap => simp only [unTailCode]; rw [eval_trap, eval_trap]
termination_by (k, c.size + jweight J₁, 0)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; simp only [Code.size]; omega)
    | (apply Prod.Lex.left; simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)
    | (apply Prod.Lex.left
       have _hw := lookupJ_weight j h1
       rw [JEntry.jweight_after]
       simp only [JEntry.weight, hch1, Bool.false_eq_true, ↓reduceIte] at _hw
       simp only [Code.size]; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left
       have _hw := lookupJ_weight j h1
       rw [JEntry.jweight_after]
       simp only [JEntry.weight, hch1, Bool.false_eq_true, ↓reduceIte] at _hw
       simp only [Code.size]; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; omega)

private theorem evalAlts_unTailCode_eq (P : Program) (k : Nat) (pred : FunId → List Arg → Bool)
    (fresh : Var) (ρ : Env) {J₁ J₂ : List JEntry} (key : Key.CtorKey)
    (alts : List Alt) (d : Option Code)
    (hJ : Forall2 (JEntryUT pred fresh) J₁ J₂) :
    evalAlts (unTailBorrow P) k ρ J₂ key (unTailAlts pred fresh alts) (unTailOpt pred fresh d) =
      evalAlts P k ρ J₁ key alts d := by
  cases alts with
  | nil =>
    simp only [unTailAlts]; rw [evalAlts_nil, evalAlts_nil]
    cases d with
    | none => rfl
    | some c => simp only [unTailOpt]; exact eval_unTailCode_eq P k pred fresh ρ c hJ
  | cons a rest =>
    cases a with
    | mk ak ab =>
      simp only [unTailAlts]; rw [evalAlts_cons, evalAlts_cons]
      split
      · exact eval_unTailCode_eq P k pred fresh ρ ab hJ
      · exact evalAlts_unTailCode_eq P k pred fresh ρ key rest d hJ
termination_by (k, Code.altsSize alts + Code.optSize d + jweight J₁ + 1, 0)
decreasing_by
  all_goals simp_wf
  all_goals try simp only [Code.altsSize, Code.optSize]
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.left; have := Code.size_pos ab; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; have := Code.size_pos ab; omega)

private theorem evalCall_unTailBorrow_eq (P : Program) (k : Nat) (f : FunId) (vs : List Val) :
    evalCall (unTailBorrow P) k f vs = evalCall P k f vs := by
  rw [evalCall_eq, evalCall_eq]
  obtain ⟨pred, fresh, hfun⟩ := unTailBorrow_fun? P f
  rw [hfun]
  cases P.fun? f with
  | none => rfl
  | some fd =>
    simp only [Option.map_some, Result.ofOption, Result.bind_ok, callFun]
    by_cases hlen : vs.length = fd.params.length
    · simp only [hlen, ↓reduceIte]
      cases k with
      | zero => rfl
      | succ k' =>
        simp only [Sem.later_succ]
        exact eval_unTailCode_eq P k' pred fresh (bindAll .leaf (fd.params.map (·.1)) vs) fd.body .nil
    · simp only [hlen, ↓reduceIte]
termination_by (k, 0, 1)
decreasing_by
  all_goals simp_wf
  all_goals apply Prod.Lex.left; omega
end

private theorem unTailBorrow_call_sim (P : Program) (f : FunId) (vs : List Val) :
    Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (unTailBorrow P) k f vs) where
  forward k _ := ⟨k, by
    change Result.Refines Eq (evalCall P k f vs) (evalCall (unTailBorrow P) k f vs)
    rw [evalCall_unTailBorrow_eq]
    exact Result.Refines.refl (fun _ => rfl)⟩
  timeout k h := by
    left
    change evalCall P k f vs = .timeout at h
    change evalCall (unTailBorrow P) k f vs = .timeout
    rw [evalCall_unTailBorrow_eq]; exact h

theorem unTailBorrow_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (unTailBorrow P) i) := by
  obtain ⟨r, ns⟩ := i
  show Sim Eq id (firRun P (r, ns)) (firRun (unTailBorrow P) (r, ns))
  unfold firRun
  rw [unTailBorrow_exports]
  cases P.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    obtain ⟨pred, fresh, hfun⟩ := unTailBorrow_fun? P f
    simp only [hfun]
    cases P.fun? f with
    | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some fd =>
      simp only [Option.map_some]
      by_cases he : ns.length = fd.params.length
      · simp only [Sem.entryRun, he, ↓reduceIte]
        exact unTailBorrow_call_sim P f (litArgs ns)
      · by_cases hlt : ns.length < fd.params.length
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          by_cases hn : ns = []
          · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
          · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun _ h => h)
        · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
          exact Sim.bindStuck (unTailBorrow_call_sim P f (litArgs (ns.take fd.params.length)))
            fun _ _ _ => rfl

theorem run_size_le (P : Program) : P.size ≤ (run P).size := by
  unfold run
  rw [AlphaRename.run_size, NatDemand.run_size, Sink.run_size, SpecInline.run_size]
  have h1 := UnboxProd.run_size_le (CafHoist.run (Sink.run P))
  rw [CafHoist.run_size, Sink.run_size] at h1
  exact h1

theorem run_exports (P : Program) : (run P).exports = P.exports := by
  simp only [run, AlphaRename.run_exports, NatDemand.run_exports,
    Sink.run_exports, SpecInline.run_exports, UnboxProd.run_exports, CafHoist.run_exports]

theorem run_ctors (P : Program) : (run P).ctors = P.ctors := by
  simp only [run, AlphaRename.run_ctors, NatDemand.run_ctors,
    Sink.run_ctors, SpecInline.run_ctors, UnboxProd.run_ctors, CafHoist.run_ctors]

theorem run_known (P : Program) : (run P).known = P.known := by
  simp only [run, AlphaRename.run_known, NatDemand.run_known,
    Sink.run_known, SpecInline.run_known, UnboxProd.run_known, CafHoist.run_known]

/-- Combined clock map for `FirOpt.run`. -/
def clockMap (P : Program) (k : Nat) : Nat :=
  SpecInline.clockMap (UnboxProd.run (CafHoist.run (Sink.run P))) k + 1

theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq (clockMap P) (firRun P i) (firRun (run P) i) := by
  unfold run clockMap
  let P1 := Sink.run P
  let P2 := CafHoist.run P1
  let P3 := UnboxProd.run P2
  let P4 := SpecInline.run P3
  let P4s := Sink.run P4
  let P5 := NatDemand.run P4s
  let P6 := AlphaRename.run P5
  have s12 : Sim Eq (fun k => k + 1) (firRun P i) (firRun P2 i) :=
    (Sim.comp (Lang.mono P2 i) (Sink.run_sim P i) (CafHoist.run_sim P1 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s13 : Sim Eq (fun k => k + 1) (firRun P i) (firRun P3 i) :=
    (Sim.comp (Lang.mono P3 i) s12 (UnboxProd.run_sim P2 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s14 : Sim Eq (fun k => SpecInline.clockMap P3 k + 1) (firRun P i) (firRun P4 i) :=
    (Sim.comp (Lang.mono P4 i) s13 (SpecInline.run_sim P3 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s14s : Sim Eq (fun k => SpecInline.clockMap P3 k + 1) (firRun P i) (firRun P4s i) :=
    (Sim.comp (Lang.mono P4s i) s14 (Sink.run_sim P4 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s15 : Sim Eq (fun k => SpecInline.clockMap P3 k + 1) (firRun P i) (firRun P5 i) :=
    (Sim.comp (Lang.mono P5 i) s14s (NatDemand.run_sim P4s i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  exact (Sim.comp (Lang.mono P6 i) s15 (AlphaRename.run_sim P5 i)).mono
    fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

theorem run_retained (P : Program) (i : Nat × List Nat) :
    Sem.Behaviour.Refines Eq (Lang.behaviour P i) (Lang.behaviour (run P) i) :=
  (run_sim P i).refines (Lang.mono P i) (Lang.mono (run P) i)

theorem run_refines (P : Program) : Sem.Refines P (run P) :=
  Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i =>
    ⟨clockMap P, (run_sim P i).mono fun _ _ h => by rw [h]; rfl⟩

end IxCC.Own.Plain.FirOpt
