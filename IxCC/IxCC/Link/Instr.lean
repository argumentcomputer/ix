import IxCC.Link.NatLib
import IxCC.Fir.Proof.Mono
import IxCC.Sem.ValModel

/-! # The instrumented semantics and `NatLib.Spec` (`IxCC.Link.Instr`)

`Instr.eval hook` (`IxCC.Link.NatLib`) is `Fir.eval` in which a primitive the hook names is a
charged call. This module proves that it computes what `Fir.eval` computes whenever it answers,
provided every call the hook makes is a call of a function whose plain run is the primitive's
value whenever it answers and never goes wrong (`HookOk`):

* `eval_agrees`: at every clock, the instrumented outcome is the plain outcome unless the
  instrumented run times out (`Sem.Result.Agrees`). Strong induction on the clock; within a clock,
  well-founded on the evaluator's measure, as `Fir.eval_mono`. A hooked call at clock `k` runs its
  body at `k - 1`, so the induction hypothesis covers it; the call's plain outcome is then the
  primitive's value by `HookOk` (a plain run of the entry that went wrong or failed for a resource
  would contradict it, or `Fir.eval_ne_resource`).
* `NatLib.spec_instr`: **`NatLib.Spec` transfers to the instrumented semantics.** `slowHook L` is
  `HookOk` under `L.Spec`, so every entry's instrumented run is the primitive's value whenever it
  answers, and never goes wrong. What `NatLib.TotalBig` adds is only that it answers.
* `Fir.eval_ne_resource`: `Fir`'s evaluator never fails for a resource (the module note of
  `Fir/Semantics.lean`, proved here), and likewise `Instr.eval_ne_resource`.
-/

set_option autoImplicit false

namespace IxCC.Link

open IxCC.Fir (Program Env JEntry Val Code Alt Arg Rhs Fun FunId Var JoinId evalArgs lookupJ bindAll
  primResult evalRhs jweight natArgs arrResult boolVal projVal)
open IxCC.Sem (Result later)
open IxCC.Sem.Result (Agrees)

/-! ## Literal arguments -/

theorem natArgs_natArgsOf : ∀ ns : List Nat, natArgs (natArgsOf ns) = some ns
  | [] => rfl
  | n :: ns => by
    have ih := natArgs_natArgsOf ns
    simp only [natArgsOf, List.map_cons] at ih ⊢
    simp only [natArgs, ih, Option.map_some]

theorem eq_natArgsOf_of_natArgs : ∀ {vs : List Val} {ns : List Nat}, natArgs vs = some ns →
    vs = natArgsOf ns
  | [], ns, h => by simp [natArgs] at h; subst h; rfl
  | .lit (.nat n) :: vs, ns, h => by
    simp only [natArgs] at h
    cases hms : natArgs vs with
    | none => rw [hms] at h; cases h
    | some ms =>
      rw [hms] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      rw [eq_natArgsOf_of_natArgs hms]
      rfl
  | .lit (.str _) :: _, _, h => by simp [natArgs] at h
  | .ctor _ _ :: _, _, h => by simp [natArgs] at h
  | .erased :: _, _, h => by simp [natArgs] at h

/-- A primitive on literals where it is defined computes its `primVal`. -/
theorem primResult_of_primVal {P : Program} {op : Lam.Prim} {ns : List Nat} {r : Src.PrimResult}
    {v : Val} (hsem : op.sem ns = some r) (hv : primVal P r = some v) :
    primResult P op (natArgsOf ns) = .ok v := by
  unfold primResult
  cases r with
  | nat n =>
    simp only [natArgs_natArgsOf, hsem]
    simp only [primVal, Option.some.injEq] at hv
    subst hv
    rfl
  | bool b =>
    simp only [natArgs_natArgsOf, hsem]
    simp only [primVal] at hv
    simp only [hv, Result.ofOption]

/-! ## `Fir` never fails for a resource -/

theorem eq_some_of_ofOption {α : Type} {o : Option α} {v : α} (h : Result.ofOption o = .ok v) :
    o = some v := by
  cases o with
  | none => cases h
  | some w => cases h; rfl


/-- No resource failure. -/
def NoRes {α : Type} (r : Result α) : Prop := ∀ f, r ≠ .resource f

theorem NoRes.bind {α β : Type} {r : Result α} {g : α → Result β} (hr : NoRes r)
    (hg : ∀ v, r = .ok v → NoRes (g v)) : NoRes (r.bind g) := by
  intro f hf
  cases r with
  | ok v => exact hg v rfl f hf
  | resource f' => exact hr f' rfl
  | timeout => cases hf
  | trap => cases hf
  | stuck => cases hf

theorem NoRes.ofOption {α : Type} (o : Option α) : NoRes (Result.ofOption o) := by
  intro f hf
  cases o <;> cases hf

theorem NoRes.later {α : Type} (k : Nat) {g : Nat → Result α} (h : ∀ j, j + 1 = k → NoRes (g j)) :
    NoRes (later k g) := by
  cases k with
  | zero => intro f hf; cases hf
  | succ j => exact h j rfl

theorem arrResult_noRes (op : Lam.Prim) (vs : List Val) : NoRes (arrResult op vs) := by
  intro f hf
  by_cases ha : op.isArr = true
  · obtain ⟨a, rfl⟩ := Lam.Prim.isArr_eq_true ha
    exact Src.ArrOp.eval_ne_resource Fir.model a vs f hf
  · rw [Fir.arrResult_of_not_arr (by simpa using ha)] at hf
    cases hf

theorem primResult_noRes (P : Program) (op : Lam.Prim) (vs : List Val) :
    NoRes (primResult P op vs) := by
  unfold primResult
  split
  · split
    · intro f hf; cases hf
    · exact NoRes.ofOption _
    · exact arrResult_noRes op vs
  · exact arrResult_noRes op vs

theorem evalRhs_noRes (P : Program) (ρ : Env) (r : Rhs) : NoRes (evalRhs P ρ r) := by
  cases r with
  | arg a => rw [Fir.evalRhs_arg]; exact NoRes.ofOption _
  | ctor c as =>
    rw [Fir.evalRhs_ctor]
    refine NoRes.bind (NoRes.ofOption _) fun vs _ => ?_
    intro f hf
    split at hf <;> cases hf
  | proj x c i =>
    rw [Fir.evalRhs_proj]
    refine NoRes.bind (NoRes.ofOption _) fun v _ => ?_
    intro f hf
    unfold projVal at hf
    split at hf
    · split at hf
      · exact NoRes.ofOption _ f hf
      · cases hf
    · cases hf
  | prim op as =>
    rw [Fir.evalRhs_prim]
    exact NoRes.bind (NoRes.ofOption _) fun vs _ => primResult_noRes P op vs
  | call f as => intro r hr; cases hr

namespace FirNoRes

set_option linter.unusedSectionVars false

variable (P : Program) {k : Nat}
  (ih : ∀ j < k, ∀ ρ J c, NoRes (Fir.eval P j ρ J c))
include ih

theorem callFun (fd : Fun) (vs : List Val) : NoRes (Fir.callFun P k fd vs) := by
  unfold Fir.callFun
  split
  · exact NoRes.later k fun j hj => ih j (by omega) _ _ _
  · intro f hf; cases hf

theorem evalCall (f : FunId) (vs : List Val) : NoRes (Fir.evalCall P k f vs) := by
  rw [Fir.evalCall_eq]
  exact NoRes.bind (NoRes.ofOption _) fun fd _ => callFun P ih fd vs

mutual

theorem eval (ρ : Env) (J : List JEntry) (c : Code) : NoRes (Fir.eval P k ρ J c) := by
  match c with
  | .bind x (.call f as) c' =>
    rw [Fir.eval_bindCall]
    exact NoRes.bind (NoRes.ofOption _) fun vs _ =>
      NoRes.bind (evalCall P ih f vs) fun v _ => eval (ρ.insert x v) J c'
  | .bind x (.arg a) c' =>
    rw [Fir.eval_bind_arg]
    exact NoRes.bind (evalRhs_noRes P ρ _) fun v _ => eval (ρ.insert x v) J c'
  | .bind x (.ctor ci as) c' =>
    rw [Fir.eval_bind_ctor]
    exact NoRes.bind (evalRhs_noRes P ρ _) fun v _ => eval (ρ.insert x v) J c'
  | .bind x (.proj y ci i) c' =>
    rw [Fir.eval_bind_proj]
    exact NoRes.bind (evalRhs_noRes P ρ _) fun v _ => eval (ρ.insert x v) J c'
  | .bind x (.prim op as) c' =>
    rw [Fir.eval_bind_prim]
    exact NoRes.bind (evalRhs_noRes P ρ _) fun v _ => eval (ρ.insert x v) J c'
  | .jp j ps r b c' =>
    rw [Fir.eval_jp]
    exact eval ρ _ c'
  | .jmp j as =>
    rw [Fir.eval_jmp]
    refine NoRes.bind (NoRes.ofOption _) fun p hp => NoRes.bind (NoRes.ofOption _) fun vs _ => ?_
    obtain ⟨e, rest⟩ := p
    unfold Fir.jumpTo
    split
    · split
      · exact NoRes.later k fun j hj => ih j (by omega) _ _ e.body
      · next hc =>
        have := Fir.jump_measure (eq_some_of_ofOption hp) (by simpa using hc)
        exact eval _ (e.after rest) e.body
    · intro f hf; cases hf
  | .case x alts d =>
    rw [Fir.eval_case]
    refine NoRes.bind (NoRes.ofOption _) fun v _ => ?_
    split
    · exact evalAlts ρ J _ alts d
    · intro f hf; cases hf
  | .ret a => rw [Fir.eval_ret]; exact NoRes.ofOption _
  | .tcall f as =>
    rw [Fir.eval_tcall]
    exact NoRes.bind (NoRes.ofOption _) fun vs _ => evalCall P ih f vs
  | .trap => rw [Fir.eval_trap]; intro f hf; cases hf
termination_by c.size + jweight J
decreasing_by
  all_goals simp_wf
  all_goals first
    | (simp only [Code.size]; omega)
    | (simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)
    | (simp only [Code.size] at this ⊢; omega)

theorem evalAlts (ρ : Env) (J : List JEntry) (key : Key.CtorKey) (alts : List Alt)
    (d : Option Code) : NoRes (Fir.evalAlts P k ρ J key alts d) := by
  match alts, d with
  | [], some c => rw [Fir.evalAlts_nil]; exact eval ρ J c
  | [], none => rw [Fir.evalAlts_nil]; intro f hf; cases hf
  | .mk key' body :: rest, d =>
    rw [Fir.evalAlts_cons]
    split
    · exact eval ρ J body
    · exact evalAlts ρ J key rest d
termination_by Code.altsSize alts + Code.optSize d + jweight J + 1
decreasing_by
  all_goals simp_wf
  all_goals simp only [Code.altsSize, Code.optSize]
  all_goals first
    | omega
    | (have := Code.size_pos body; omega)

end

end FirNoRes

/-- **`Fir`'s evaluator never fails for a resource.** -/
theorem _root_.IxCC.Fir.eval_ne_resource (P : Program) :
    ∀ k ρ J c, NoRes (Fir.eval P k ρ J c) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih => exact fun ρ J c => FirNoRes.eval P ih ρ J c

theorem _root_.IxCC.Fir.evalCall_ne_resource (P : Program) (k : Nat) (f : FunId) (vs : List Val) :
    NoRes (Fir.evalCall P k f vs) :=
  FirNoRes.evalCall P (fun j _ => Fir.eval_ne_resource P j) f vs

/-! ## The instrumented evaluator in `bind` form -/

namespace Instr

variable (hook : Hook) (P : Program) (k : Nat) (ρ : Env) (J : List JEntry)

/-- Entering function `fd` on argument values: charged. -/
def callFun (k : Nat) (fd : Fun) (vs : List Val) : Result Val :=
  if vs.length = fd.params.length then
    later k fun k => eval hook P k (bindAll .leaf (fd.params.map (·.1)) vs) [] fd.body
  else .stuck

theorem evalCall_eq (f : FunId) (vs : List Val) :
    evalCall hook P k f vs = (Result.ofOption (P.fun? f)).bind fun fd => callFun hook P k fd vs := by
  rw [evalCall]
  cases P.fun? f with
  | none => rfl
  | some fd =>
    simp only [Result.ofOption, Result.bind_ok, callFun]
    split
    · cases k <;> rfl
    · rfl

/-- A jump to entry `e` with the stack `rest` below it: charged inside the entry's own body. -/
def jumpTo (k : Nat) (e : JEntry) (rest : List JEntry) (vs : List Val) : Result Val :=
  if vs.length = e.params.length then
    if e.charged then later k fun k => eval hook P k (bindAll e.env e.params vs) (e.after rest) e.body
    else eval hook P k (bindAll e.env e.params vs) (e.after rest) e.body
  else .stuck

/-- A primitive: the hooked call, or the primitive's own meaning. -/
def primStep (k : Nat) (op : Lam.Prim) (vs : List Val) : Result Val :=
  match hook op vs with
  | some g => evalCall hook P k g vs
  | none => primResult P op vs

theorem eval_bindCall (x : Var) (f : FunId) (as : List Arg) (c : Code) :
    eval hook P k ρ J (.bind x (.call f as) c) =
      (Result.ofOption (evalArgs ρ as)).bind fun vs =>
        (evalCall hook P k f vs).bind fun v => eval hook P k (ρ.insert x v) J c := by
  rw [eval]
  cases evalArgs ρ as with
  | none => rfl
  | some vs => simp only [Result.ofOption, Result.bind_ok]; cases evalCall hook P k f vs <;> rfl

theorem eval_bindPrim (x : Var) (op : Lam.Prim) (as : List Arg) (c : Code) :
    eval hook P k ρ J (.bind x (.prim op as) c) =
      (Result.ofOption (evalArgs ρ as)).bind fun vs =>
        (primStep hook P k op vs).bind fun v => eval hook P k (ρ.insert x v) J c := by
  rw [eval]
  cases evalArgs ρ as with
  | none => rfl
  | some vs =>
    simp only [Result.ofOption, Result.bind_ok, primStep]
    cases hook op vs with
    | some g => simp only; cases evalCall hook P k g vs <;> rfl
    | none => simp only; cases primResult P op vs <;> rfl

theorem eval_bindRhs (x : Var) (r : Rhs) (c : Code) (hr : ∀ f as, r ≠ .call f as)
    (hp : ∀ op as, r ≠ .prim op as) :
    eval hook P k ρ J (.bind x r c) = (evalRhs P ρ r).bind fun v => eval hook P k (ρ.insert x v) J c := by
  cases r with
  | call f as => exact absurd rfl (hr f as)
  | prim op as => exact absurd rfl (hp op as)
  | _ =>
    rw [eval]
    all_goals first
      | (intro _ _ h; cases h)
      | (cases evalRhs P ρ _ <;> rfl)

theorem eval_jp (j : JoinId) (ps : List Var) (r : Bool) (b c : Code) :
    eval hook P k ρ J (.jp j ps r b c) =
      eval hook P k ρ ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := r } :: J) c := by
  rw [eval]

theorem eval_jmp (j : JoinId) (as : List Arg) :
    eval hook P k ρ J (.jmp j as) =
      (Result.ofOption (lookupJ j J)).bind fun p =>
        (Result.ofOption (evalArgs ρ as)).bind fun vs => jumpTo hook P k p.1 p.2 vs := by
  rw [eval]
  split
  · next _ e rest vs h₁ h₂ =>
    rw [h₁, h₂]
    simp only [Result.ofOption, Result.bind_ok, jumpTo]
    split
    · split
      · cases k <;> rfl
      · rfl
    · rfl
  · next _ hne =>
    cases h₁ : lookupJ j J with
    | none => rfl
    | some p =>
      cases h₂ : evalArgs ρ as with
      | none => simp [Result.ofOption, Result.bind]
      | some vs => exact absurd h₂ (hne p.1 p.2 vs h₁)

theorem eval_case (x : Var) (alts : List Alt) (d : Option Code) :
    eval hook P k ρ J (.case x alts d) = (Result.ofOption (ρ.get? x)).bind fun v =>
      match v.asCtor P.known with
      | some (key, _) => evalAlts hook P k ρ J key alts d
      | none => .stuck := by
  rw [eval]; cases ρ.get? x <;> rfl

theorem eval_ret (a : Arg) : eval hook P k ρ J (.ret a) = Result.ofOption (a.eval ρ) := by
  rw [eval]

theorem eval_tcall (f : FunId) (as : List Arg) :
    eval hook P k ρ J (.tcall f as) =
      (Result.ofOption (evalArgs ρ as)).bind fun vs => evalCall hook P k f vs := by
  rw [eval]; cases evalArgs ρ as <;> rfl

theorem eval_trap : eval hook P k ρ J .trap = .trap := by
  rw [eval]

theorem evalAlts_nil (key : Key.CtorKey) (d : Option Code) :
    evalAlts hook P k ρ J key [] d = (match d with | some c => eval hook P k ρ J c | none => .stuck) := by
  cases d <;> rw [evalAlts]

theorem evalAlts_cons (key key' : Key.CtorKey) (body : Code) (rest : List Alt) (d : Option Code) :
    evalAlts hook P k ρ J key (.mk key' body :: rest) d =
      if key' = key then eval hook P k ρ J body else evalAlts hook P k ρ J key rest d := by
  rw [evalAlts]

end Instr

/-! ## The instrumented evaluator never fails for a resource -/

namespace InstrNoRes

set_option linter.unusedSectionVars false

variable (hook : Instr.Hook) (P : Program) {k : Nat}
  (ih : ∀ j < k, ∀ ρ J c, NoRes (Instr.eval hook P j ρ J c))
include ih

theorem callFun (fd : Fun) (vs : List Val) : NoRes (Instr.callFun hook P k fd vs) := by
  unfold Instr.callFun
  split
  · exact NoRes.later k fun j hj => ih j (by omega) _ _ _
  · intro f hf; cases hf

theorem evalCall (f : FunId) (vs : List Val) : NoRes (Instr.evalCall hook P k f vs) := by
  rw [Instr.evalCall_eq]
  exact NoRes.bind (NoRes.ofOption _) fun fd _ => callFun hook P ih fd vs

theorem primStep (op : Lam.Prim) (vs : List Val) : NoRes (Instr.primStep hook P k op vs) := by
  unfold Instr.primStep
  split
  · exact evalCall hook P ih _ vs
  · exact primResult_noRes P op vs

mutual

theorem eval (ρ : Env) (J : List JEntry) (c : Code) : NoRes (Instr.eval hook P k ρ J c) := by
  match c with
  | .bind x (.call f as) c' =>
    rw [Instr.eval_bindCall]
    exact NoRes.bind (NoRes.ofOption _) fun vs _ =>
      NoRes.bind (evalCall hook P ih f vs) fun v _ => eval (ρ.insert x v) J c'
  | .bind x (.prim op as) c' =>
    rw [Instr.eval_bindPrim]
    exact NoRes.bind (NoRes.ofOption _) fun vs _ =>
      NoRes.bind (primStep hook P ih op vs) fun v _ => eval (ρ.insert x v) J c'
  | .bind x (.arg a) c' =>
    rw [Instr.eval_bindRhs _ _ _ _ _ _ _ _ (by intro _ _ h; cases h) (by intro _ _ h; cases h)]
    exact NoRes.bind (evalRhs_noRes P ρ _) fun v _ => eval (ρ.insert x v) J c'
  | .bind x (.ctor ci as) c' =>
    rw [Instr.eval_bindRhs _ _ _ _ _ _ _ _ (by intro _ _ h; cases h) (by intro _ _ h; cases h)]
    exact NoRes.bind (evalRhs_noRes P ρ _) fun v _ => eval (ρ.insert x v) J c'
  | .bind x (.proj y ci i) c' =>
    rw [Instr.eval_bindRhs _ _ _ _ _ _ _ _ (by intro _ _ h; cases h) (by intro _ _ h; cases h)]
    exact NoRes.bind (evalRhs_noRes P ρ _) fun v _ => eval (ρ.insert x v) J c'
  | .jp j ps r b c' =>
    rw [Instr.eval_jp]
    exact eval ρ _ c'
  | .jmp j as =>
    rw [Instr.eval_jmp]
    refine NoRes.bind (NoRes.ofOption _) fun p hp => NoRes.bind (NoRes.ofOption _) fun vs _ => ?_
    obtain ⟨e, rest⟩ := p
    unfold Instr.jumpTo
    split
    · split
      · exact NoRes.later k fun j hj => ih j (by omega) _ _ e.body
      · next hc =>
        have := Fir.jump_measure (eq_some_of_ofOption hp) (by simpa using hc)
        exact eval _ (e.after rest) e.body
    · intro f hf; cases hf
  | .case x alts d =>
    rw [Instr.eval_case]
    refine NoRes.bind (NoRes.ofOption _) fun v _ => ?_
    split
    · exact evalAlts ρ J _ alts d
    · intro f hf; cases hf
  | .ret a => rw [Instr.eval_ret]; exact NoRes.ofOption _
  | .tcall f as =>
    rw [Instr.eval_tcall]
    exact NoRes.bind (NoRes.ofOption _) fun vs _ => evalCall hook P ih f vs
  | .trap => rw [Instr.eval_trap]; intro f hf; cases hf
termination_by c.size + jweight J
decreasing_by
  all_goals simp_wf
  all_goals first
    | (simp only [Code.size]; omega)
    | (simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)
    | (simp only [Code.size] at this ⊢; omega)

theorem evalAlts (ρ : Env) (J : List JEntry) (key : Key.CtorKey) (alts : List Alt)
    (d : Option Code) : NoRes (Instr.evalAlts hook P k ρ J key alts d) := by
  match alts, d with
  | [], some c => rw [Instr.evalAlts_nil]; exact eval ρ J c
  | [], none => rw [Instr.evalAlts_nil]; intro f hf; cases hf
  | .mk key' body :: rest, d =>
    rw [Instr.evalAlts_cons]
    split
    · exact eval ρ J body
    · exact evalAlts ρ J key rest d
termination_by Code.altsSize alts + Code.optSize d + jweight J + 1
decreasing_by
  all_goals simp_wf
  all_goals simp only [Code.altsSize, Code.optSize]
  all_goals first
    | omega
    | (have := Code.size_pos body; omega)

end

end InstrNoRes

/-- **The instrumented `Fir` evaluator never fails for a resource.** -/
theorem Instr.eval_ne_resource (hook : Instr.Hook) (P : Program) :
    ∀ k ρ J c, NoRes (Instr.eval hook P k ρ J c) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih => exact fun ρ J c => InstrNoRes.eval hook P ih ρ J c

theorem Instr.run_ne_resource (hook : Instr.Hook) (P : Program) (k : Nat) (f : FunId)
    (vs : List Val) : NoRes (Instr.run hook P k f vs) :=
  InstrNoRes.evalCall hook P (fun j _ => Instr.eval_ne_resource hook P j) f vs

/-! ## The instrumented outcome is the plain one -/

/-- **What a hook may do**: name, for a primitive on literals where it is defined, a function whose
plain run returns the primitive's value whenever it answers, and never goes wrong. -/
def HookOk (hook : Instr.Hook) (P : Program) : Prop :=
  ∀ op vs g, hook op vs = some g → ∃ ns r, vs = natArgsOf ns ∧ op.sem ns = some r ∧
    (∀ k v, Fir.run P k g vs = .ok v → primVal P r = some v) ∧
      ∀ k, ¬ (Fir.run P k g vs).GoesWrong

namespace InstrAgrees

set_option linter.unusedSectionVars false

variable {hook : Instr.Hook} {P : Program} (H : HookOk hook P) {k : Nat}
  (ih : ∀ j < k, ∀ ρ J c, Agrees (Fir.eval P j ρ J c) (Instr.eval hook P j ρ J c))
include H ih

theorem callFun (fd : Fun) (vs : List Val) :
    Agrees (Fir.callFun P k fd vs) (Instr.callFun hook P k fd vs) := by
  unfold Fir.callFun Instr.callFun
  split
  · cases k with
    | zero => exact Agrees.of_timeout
    | succ j => exact ih j (by omega) _ _ _
  · exact Agrees.refl _

theorem evalCall (f : FunId) (vs : List Val) :
    Agrees (Fir.evalCall P k f vs) (Instr.evalCall hook P k f vs) := by
  rw [Fir.evalCall_eq, Instr.evalCall_eq]
  cases P.fun? f with
  | none => exact Agrees.refl _
  | some fd => exact callFun H ih fd vs

theorem prim (op : Lam.Prim) (vs : List Val) :
    Agrees (primResult P op vs) (Instr.primStep hook P k op vs) := by
  unfold Instr.primStep
  cases hh : hook op vs with
  | none => exact Agrees.refl _
  | some g =>
    simp only
    intro hne
    obtain ⟨ns, r, hvs, hsem, hok, hnw⟩ := H op vs g hh
    have heq := evalCall H ih g vs hne
    rw [← heq]
    rw [← heq] at hne
    have hrun : Fir.run P k g vs = Fir.evalCall P k g vs := rfl
    cases hc : Fir.evalCall P k g vs with
    | ok v =>
      have hv := hok k v (by rw [hrun, hc])
      rw [hvs]
      exact primResult_of_primVal hsem hv
    | timeout => exact absurd hc hne
    | stuck => exact (hnw k (by rw [hrun, hc]; exact Sem.Result.goesWrong_stuck)).elim
    | trap => exact (hnw k (by rw [hrun, hc]; exact Sem.Result.goesWrong_trap)).elim
    | resource f => exact absurd hc (Fir.evalCall_ne_resource P k g vs f)

theorem jumpTo (e : JEntry) (rest : List JEntry) (vs : List Val)
    (hfree : e.charged = false →
      Agrees (Fir.eval P k (bindAll e.env e.params vs) (e.after rest) e.body)
        (Instr.eval hook P k (bindAll e.env e.params vs) (e.after rest) e.body)) :
    Agrees (Fir.jumpTo P k e rest vs) (Instr.jumpTo hook P k e rest vs) := by
  unfold Fir.jumpTo Instr.jumpTo
  split
  · split
    · cases k with
      | zero => exact Agrees.of_timeout
      | succ j => exact ih j (by omega) _ _ _
    · next hc => exact hfree (by simpa using hc)
  · exact Agrees.refl _

mutual

theorem eval (ρ : Env) (J : List JEntry) (c : Code) :
    Agrees (Fir.eval P k ρ J c) (Instr.eval hook P k ρ J c) := by
  match c with
  | .bind x (.call f as) c' =>
    rw [Fir.eval_bindCall, Instr.eval_bindCall]
    exact Agrees.bind (.refl _) fun vs _ =>
      Agrees.bind (evalCall H ih f vs) fun v _ => eval (ρ.insert x v) J c'
  | .bind x (.prim op as) c' =>
    rw [Fir.eval_bind_prim, Fir.evalRhs_prim, Result.bind_assoc, Instr.eval_bindPrim]
    exact Agrees.bind (.refl _) fun vs _ =>
      Agrees.bind (prim H ih op vs) fun v _ => eval (ρ.insert x v) J c'
  | .bind x (.arg a) c' =>
    rw [Fir.eval_bind_arg, Instr.eval_bindRhs _ _ _ _ _ _ _ _ (by intro _ _ h; cases h)
      (by intro _ _ h; cases h)]
    exact Agrees.bind (.refl _) fun v _ => eval (ρ.insert x v) J c'
  | .bind x (.ctor ci as) c' =>
    rw [Fir.eval_bind_ctor, Instr.eval_bindRhs _ _ _ _ _ _ _ _ (by intro _ _ h; cases h)
      (by intro _ _ h; cases h)]
    exact Agrees.bind (.refl _) fun v _ => eval (ρ.insert x v) J c'
  | .bind x (.proj y ci i) c' =>
    rw [Fir.eval_bind_proj, Instr.eval_bindRhs _ _ _ _ _ _ _ _ (by intro _ _ h; cases h)
      (by intro _ _ h; cases h)]
    exact Agrees.bind (.refl _) fun v _ => eval (ρ.insert x v) J c'
  | .jp j ps r b c' =>
    rw [Fir.eval_jp, Instr.eval_jp]
    exact eval ρ _ c'
  | .jmp j as =>
    rw [Fir.eval_jmp, Instr.eval_jmp]
    refine Agrees.bind (.refl _) fun p hp => Agrees.bind (.refl _) fun vs _ => ?_
    obtain ⟨e, rest⟩ := p
    refine jumpTo H ih e rest vs fun hc => ?_
    have := Fir.jump_measure (eq_some_of_ofOption hp) hc
    exact eval _ (e.after rest) e.body
  | .case x alts d =>
    rw [Fir.eval_case, Instr.eval_case]
    refine Agrees.bind (.refl _) fun v _ => ?_
    cases v.asCtor P.known with
    | some kf => exact evalAlts ρ J kf.1 alts d
    | none => exact Agrees.refl _
  | .ret a =>
    rw [Fir.eval_ret, Instr.eval_ret]
    exact Agrees.refl _
  | .tcall f as =>
    rw [Fir.eval_tcall, Instr.eval_tcall]
    exact Agrees.bind (.refl _) fun vs _ => evalCall H ih f vs
  | .trap =>
    rw [Fir.eval_trap, Instr.eval_trap]
    exact Agrees.refl _
termination_by c.size + jweight J
decreasing_by
  all_goals simp_wf
  all_goals first
    | (simp only [Code.size]; omega)
    | (simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)
    | (simp only [Code.size] at this ⊢; omega)

theorem evalAlts (ρ : Env) (J : List JEntry) (key : Key.CtorKey) (alts : List Alt)
    (d : Option Code) :
    Agrees (Fir.evalAlts P k ρ J key alts d) (Instr.evalAlts hook P k ρ J key alts d) := by
  match alts, d with
  | [], some c =>
    rw [Fir.evalAlts_nil, Instr.evalAlts_nil]
    exact eval ρ J c
  | [], none =>
    rw [Fir.evalAlts_nil, Instr.evalAlts_nil]
    exact Agrees.refl _
  | .mk key' body :: rest, d =>
    rw [Fir.evalAlts_cons, Instr.evalAlts_cons]
    by_cases hk : key' = key
    · rw [ite_eq_left hk, ite_eq_left hk]
      exact eval ρ J body
    · rw [ite_eq_right hk, ite_eq_right hk]
      exact evalAlts ρ J key rest d
termination_by Code.altsSize alts + Code.optSize d + jweight J + 1
decreasing_by
  all_goals simp_wf
  all_goals simp only [Code.altsSize, Code.optSize]
  all_goals first
    | omega
    | (have := Code.size_pos body; omega)

end

end InstrAgrees

/-- **The instrumented outcome is the plain one, unless it times out**, at every clock. -/
theorem Instr.eval_agrees {hook : Instr.Hook} {P : Program} (H : HookOk hook P) :
    ∀ k ρ J c, Agrees (Fir.eval P k ρ J c) (Instr.eval hook P k ρ J c) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih => exact fun ρ J c => InstrAgrees.eval H ih ρ J c

theorem Instr.run_agrees {hook : Instr.Hook} {P : Program} (H : HookOk hook P) (k : Nat)
    (f : FunId) (vs : List Val) : Agrees (Fir.run P k f vs) (Instr.run hook P k f vs) :=
  InstrAgrees.evalCall H (fun j _ => Instr.eval_agrees H j) f vs

/-! ## `NatLib.Spec` transfers -/

/-- Under `L.Spec`, the unit's own slow-path hook is `HookOk`. -/
theorem NatLib.hookOk {L : NatLib} (hs : L.Spec) : HookOk (slowHook L) L.prog := by
  intro op vs g hh
  unfold slowHook at hh
  cases hn : natArgs vs with
  | none => rw [hn] at hh; cases hh
  | some ns =>
    rw [hn] at hh
    simp only at hh
    by_cases hc : (slowNeeded op ns && (op.sem ns).isSome) = true
    · rw [ite_eq_left hc] at hh
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hc
      obtain ⟨_, r, hr⟩ := hc
      obtain ⟨hok, hnw⟩ := hs op g ns r hh hr
      have hvs := eq_natArgsOf_of_natArgs hn
      subst hvs
      exact ⟨ns, r, rfl, hr, hok, hnw⟩
    · rw [ite_eq_right hc] at hh
      cases hh

/-- **`NatLib.Spec` holds of the instrumented semantics**: every entry's instrumented run is the
primitive's value whenever it answers, and never goes wrong. -/
theorem NatLib.spec_instr {L : NatLib} (hs : L.Spec) (op : Lam.Prim) (g : FunId) (ns : List Nat)
    (r : Src.PrimResult) (he : L.entry op = some g) (hr : op.sem ns = some r) :
    (∀ k v, Instr.run (slowHook L) L.prog k g (natArgsOf ns) = .ok v → primVal L.prog r = some v) ∧
      ∀ k, ¬ (Instr.run (slowHook L) L.prog k g (natArgsOf ns)).GoesWrong := by
  obtain ⟨hok, hnw⟩ := hs op g ns r he hr
  have hag := Instr.run_agrees (NatLib.hookOk hs)
  refine ⟨fun k v hv => ?_, fun k hw => ?_⟩
  · have := hag k g (natArgsOf ns) (by rw [hv]; intro h; cases h)
    rw [hv] at this
    exact hok k v this
  · have hne : Instr.run (slowHook L) L.prog k g (natArgsOf ns) ≠ .timeout := by
      intro h; rw [h] at hw; exact hw
    have := hag k g (natArgsOf ns) hne
    rw [← this] at hw
    exact hnw k hw

/-- Under `Spec` and `TotalBig`, every entry's instrumented run returns the primitive's value. -/
theorem NatLib.total_instr {L : NatLib} (hs : L.Spec) (ht : L.TotalBig) (op : Lam.Prim)
    (g : FunId) (ns : List Nat) (r : Src.PrimResult) (he : L.entry op = some g)
    (hr : op.sem ns = some r) :
    ∃ k v, Instr.run (slowHook L) L.prog k g (natArgsOf ns) = .ok v ∧ primVal L.prog r = some v := by
  obtain ⟨k, v, hv⟩ := ht op g ns r he hr
  exact ⟨k, v, hv, (NatLib.spec_instr hs op g ns r he hr).1 k v hv⟩

end IxCC.Link
