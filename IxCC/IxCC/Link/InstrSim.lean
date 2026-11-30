import IxCC.Link.Instr
import IxCC.Link.Fir

/-! # Linking is invisible under the instrumented semantics (`IxCC.Link.InstrSim`)

`IxCC.Link.FirSim`'s relabelling simulation, for the instrumented evaluator `Instr.eval hook`
(`IxCC.Link.NatLib`): program `B` holding a relabelled copy of program `A`'s functions runs each
function of `A` at `φ f` as `A` runs it, up to the value relation, provided the two hooks agree on
related arguments up to `φ` (`HookHyp`): where `A`'s hook sends a primitive to `g`, `B`'s sends it
to `φ g`, and where `A`'s does not fire, `B`'s does not either. The hooked call is then a call like
any other (`evalCall_rel`), and the unhooked primitive the primitive (`FirSim.Hyp.prim`).

**`linkFir_instrLinked`**: for the unit linked by `linkFir`, the unit's functions run in the linked
program `Q`, with the linked program's hook (`slowHookAt P.size L`: the unit's slow hook calling the
entries at `P.size + e`), as in the unit with its own hook (`slowHook L`), values renamed by the
link's key map: `InstrLinked L Q P.size κ`, the instrumented counterpart of `FirLinked.unit`. -/

set_option autoImplicit false

namespace IxCC.Link

/-- The linked program's hook: the unit's slow hook with its entries moved to `base`. -/
def slowHookAt (base : Nat) (L : NatLib) : Instr.Hook := fun op vs =>
  (slowHook L op vs).map (base + ·)

/-- **`FirLinked.unit` for the instrumented semantics**: the unit's functions run in the linked
program `Q`, with the linked program's hook, as in the unit with its own (`linkFir_instrLinked`). -/
def InstrLinked (L : NatLib) (Q : Fir.Program) (base : Nat) (κ : Key.CtorKey → Key.CtorKey) : Prop :=
  ∀ (k : Nat) (g : Fir.FunId) (vs : List Fir.Val),
    Sem.Result.Refines (fun v w => w = v.relabel κ) (Instr.run (slowHook L) L.prog k g vs)
      (Instr.run (slowHookAt base L) Q k (base + g) (vs.map (Fir.Val.relabel κ)))

theorem Instr.eval_bind_arg (hook : Instr.Hook) (P : Fir.Program) (k : Nat) (ρ : Fir.Env)
    (J : List Fir.JEntry) (x : Fir.Var) (a : Fir.Arg) (c : Fir.Code) :
    Instr.eval hook P k ρ J (.bind x (.arg a) c) =
      (Fir.evalRhs P ρ (.arg a)).bind fun v => Instr.eval hook P k (ρ.insert x v) J c :=
  Instr.eval_bindRhs hook P k ρ J x _ c (by intro _ _ h; cases h) (by intro _ _ h; cases h)

theorem Instr.eval_bind_ctor (hook : Instr.Hook) (P : Fir.Program) (k : Nat) (ρ : Fir.Env)
    (J : List Fir.JEntry) (x : Fir.Var) (ci : Fir.CtorInfo) (as : List Fir.Arg) (c : Fir.Code) :
    Instr.eval hook P k ρ J (.bind x (.ctor ci as) c) =
      (Fir.evalRhs P ρ (.ctor ci as)).bind fun v => Instr.eval hook P k (ρ.insert x v) J c :=
  Instr.eval_bindRhs hook P k ρ J x _ c (by intro _ _ h; cases h) (by intro _ _ h; cases h)

theorem Instr.eval_bind_proj (hook : Instr.Hook) (P : Fir.Program) (k : Nat) (ρ : Fir.Env)
    (J : List Fir.JEntry) (x y : Fir.Var) (ci : Key.CtorKey) (i : Nat) (c : Fir.Code) :
    Instr.eval hook P k ρ J (.bind x (.proj y ci i) c) =
      (Fir.evalRhs P ρ (.proj y ci i)).bind fun v => Instr.eval hook P k (ρ.insert x v) J c :=
  Instr.eval_bindRhs hook P k ρ J x _ c (by intro _ _ h; cases h) (by intro _ _ h; cases h)

end IxCC.Link

namespace IxCC.Link.InstrSim

open IxCC.Fir (Program Env JEntry Val Code Alt Arg Rhs Fun FunId Var JoinId lookupJ bindAll
  jweight)
open IxCC.Sem (Result later Forall2)
open IxCC.Key (CtorKey GKey)
open IxCC.Link.FirSim (Hyp EnvRel JRelE JRel lookupJ_rel refines_bind refines_ofOption
  refines_ofOption_bind refines_later)

/-- **The two hooks agree** on related arguments, up to the function map. -/
structure HookHyp (hookA hookB : Instr.Hook) (R : Val → Val → Prop) (φ : FunId → FunId) : Prop where
  some : ∀ op vs ws g, Forall2 R vs ws → hookA op vs = some g → hookB op ws = some (φ g)
  none : ∀ op vs ws, Forall2 R vs ws → hookA op vs = none → hookB op ws = none

section

set_option linter.unusedSectionVars false

variable {A B : Program} {R : Val → Val → Prop} {κ : CtorKey → CtorKey} {γ : GKey → GKey}
  {φ : FunId → FunId} {hookA hookB : Instr.Hook}
  (H : Hyp A B R κ γ φ) (HH : HookHyp hookA hookB R φ) {k : Nat}
  (ih : ∀ j < k, ∀ ρ ρ' J J' c, EnvRel R ρ ρ' → JRel R κ φ J J' →
    Result.Refines R (Instr.eval hookA A j ρ J c) (Instr.eval hookB B j ρ' J' (c.relabel κ φ)))
include H HH ih

theorem callFun_rel (fd : Fun) {vs ws : List Val} (hvw : Forall2 R vs ws) :
    Result.Refines R (Instr.callFun hookA A k fd vs)
      (Instr.callFun hookB B k (fd.relabel κ γ φ) ws) := by
  unfold Instr.callFun
  by_cases hl : vs.length = fd.params.length
  · have hl' : ws.length = (fd.relabel κ γ φ).params.length := by
      rw [Fir.Fun.relabel_params, ← hvw.length]; exact hl
    rw [ite_eq_left hl, ite_eq_left hl']
    simp only [Fir.Fun.relabel_params, Fir.Fun.relabel_body]
    exact refines_later k fun j hj =>
      ih j (by omega) _ _ [] [] fd.body (EnvRel.bindAll _ (EnvRel.leaf R) hvw) .nil
  · rw [ite_eq_right hl]
    exact .stuck

theorem evalCall_rel (f : FunId) {vs ws : List Val} (hvw : Forall2 R vs ws) :
    Result.Refines R (Instr.evalCall hookA A k f vs) (Instr.evalCall hookB B k (φ f) ws) := by
  rw [Instr.evalCall_eq, Instr.evalCall_eq]
  cases hf : A.fun? f with
  | none => exact .stuck
  | some fd =>
    rw [H.funs f fd hf]
    exact callFun_rel H HH ih fd hvw

theorem primStep_rel (op : Lam.Prim) {vs ws : List Val} (hvw : Forall2 R vs ws) :
    Result.Refines R (Instr.primStep hookA A k op vs) (Instr.primStep hookB B k op ws) := by
  unfold Instr.primStep
  cases hA : hookA op vs with
  | none =>
    rw [HH.none op vs ws hvw hA]
    exact H.prim op vs ws hvw
  | some g =>
    rw [HH.some op vs ws g hvw hA]
    exact evalCall_rel H HH ih g hvw

theorem jumpTo_rel {e e' : JEntry} {rest rest' : List JEntry} (he : JRelE R κ φ e e')
    (hr : JRel R κ φ rest rest') {vs ws : List Val} (hvw : Forall2 R vs ws)
    (hfree : e.charged = false →
      Result.Refines R (Instr.eval hookA A k (bindAll e.env e.params vs) (e.after rest) e.body)
        (Instr.eval hookB B k (bindAll e'.env e.params ws) (e'.after rest') (e.body.relabel κ φ))) :
    Result.Refines R (Instr.jumpTo hookA A k e rest vs) (Instr.jumpTo hookB B k e' rest' ws) := by
  unfold Instr.jumpTo
  rw [he.params, he.charged, he.body, ← hvw.length]
  by_cases hl : vs.length = e.params.length
  · rw [ite_eq_left hl, ite_eq_left hl]
    by_cases hc : e.charged = true
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact refines_later k fun j hj =>
        ih j (by omega) _ _ _ _ e.body (EnvRel.bindAll _ he.env hvw) (FirSim.JRel.after he hr)
    · rw [ite_eq_right hc, ite_eq_right hc]
      have hc' : e.charged = false := by simpa using hc
      exact hfree hc'
  · rw [ite_eq_right hl]
    exact .stuck

mutual

theorem eval_rel (ρ ρ' : Env) (J J' : List JEntry) (c : Code) (hρ : EnvRel R ρ ρ')
    (hJ : JRel R κ φ J J') :
    Result.Refines R (Instr.eval hookA A k ρ J c) (Instr.eval hookB B k ρ' J' (c.relabel κ φ)) := by
  match c with
  | .bind x (.call f as) c' =>
    simp only [Fir.Code.relabel, Fir.Rhs.relabel]
    rw [Instr.eval_bindCall, Instr.eval_bindCall]
    exact refines_ofOption_bind (H.args hρ as) fun vs ws _ hvw =>
      refines_bind (evalCall_rel H HH ih f hvw) fun v w hvw' =>
        eval_rel _ _ J J' c' (hρ.insert x hvw') hJ
  | .bind x (.prim op as) c' =>
    simp only [Fir.Code.relabel, Fir.Rhs.relabel]
    rw [Instr.eval_bindPrim, Instr.eval_bindPrim]
    exact refines_ofOption_bind (H.args hρ as) fun vs ws _ hvw =>
      refines_bind (primStep_rel H HH ih op hvw) fun v w hvw' =>
        eval_rel _ _ J J' c' (hρ.insert x hvw') hJ
  | .bind x (.arg a) c' =>
    simp only [Fir.Code.relabel, Fir.Rhs.relabel]
    rw [Instr.eval_bind_arg, Instr.eval_bind_arg]
    exact refines_bind (H.rhs hρ (.arg a) (by intro _ _ h; cases h)) fun v w hvw =>
      eval_rel _ _ J J' c' (hρ.insert x hvw) hJ
  | .bind x (.ctor ci as) c' =>
    simp only [Fir.Code.relabel, Fir.Rhs.relabel]
    rw [Instr.eval_bind_ctor, Instr.eval_bind_ctor]
    exact refines_bind (H.rhs hρ (.ctor ci as) (by intro _ _ h; cases h)) fun v w hvw =>
      eval_rel _ _ J J' c' (hρ.insert x hvw) hJ
  | .bind x (.proj y ci i) c' =>
    simp only [Fir.Code.relabel, Fir.Rhs.relabel]
    rw [Instr.eval_bind_proj, Instr.eval_bind_proj]
    exact refines_bind (H.rhs hρ (.proj y ci i) (by intro _ _ h; cases h)) fun v w hvw =>
      eval_rel _ _ J J' c' (hρ.insert x hvw) hJ
  | .jp j ps r b c' =>
    simp only [Fir.Code.relabel]
    rw [Instr.eval_jp, Instr.eval_jp]
    exact eval_rel _ _ _ _ c' hρ (.cons ⟨rfl, rfl, hρ, rfl, rfl, rfl⟩ hJ)
  | .jmp j as =>
    simp only [Fir.Code.relabel]
    rw [Instr.eval_jmp, Instr.eval_jmp]
    cases hl : lookupJ j J with
    | none => exact .stuck
    | some p =>
      obtain ⟨e, rest⟩ := p
      obtain ⟨e', rest', hl', he, hr⟩ := lookupJ_rel j hJ hl
      rw [hl']
      simp only [Result.ofOption, Result.bind_ok]
      refine refines_ofOption_bind (H.args hρ as) fun vs ws _ hvw => ?_
      refine jumpTo_rel H HH ih he hr hvw fun hc => ?_
      have := Fir.jump_measure hl hc
      exact eval_rel _ _ _ _ e.body (EnvRel.bindAll _ he.env hvw) (FirSim.JRel.after he hr)
  | .case x alts d =>
    simp only [Fir.Code.relabel]
    rw [Instr.eval_case, Instr.eval_case]
    refine refines_ofOption_bind (hρ x) fun v w _ hvw => ?_
    cases hv : v.asCtor A.known with
    | none => exact .stuck
    | some p =>
      obtain ⟨key, fs⟩ := p
      obtain ⟨fs', hw, _⟩ := H.asCtor v w key fs hvw hv
      simp only [hw]
      exact evalAlts_rel ρ ρ' J J' key alts d hρ hJ
  | .ret a =>
    simp only [Fir.Code.relabel]
    rw [Instr.eval_ret, Instr.eval_ret]
    exact refines_ofOption (H.arg hρ a)
  | .tcall f as =>
    simp only [Fir.Code.relabel]
    rw [Instr.eval_tcall, Instr.eval_tcall]
    exact refines_ofOption_bind (H.args hρ as) fun vs ws _ hvw => evalCall_rel H HH ih f hvw
  | .trap =>
    simp only [Fir.Code.relabel]
    rw [Instr.eval_trap, Instr.eval_trap]
    exact .trap
termination_by c.size + jweight J
decreasing_by
  all_goals simp_wf
  all_goals first
    | (simp only [Code.size]; omega)
    | (simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)
    | (simp only [Code.size] at this ⊢; omega)

theorem evalAlts_rel (ρ ρ' : Env) (J J' : List JEntry) (key : CtorKey) (alts : List Alt)
    (d : Option Code) (hρ : EnvRel R ρ ρ') (hJ : JRel R κ φ J J') :
    Result.Refines R (Instr.evalAlts hookA A k ρ J key alts d)
      (Instr.evalAlts hookB B k ρ' J' (κ key) (Fir.Code.relabelAlts κ φ alts)
        (Fir.Code.relabelOpt κ φ d)) := by
  match alts, d with
  | [], some c =>
    simp only [Fir.Code.relabelAlts, Fir.Code.relabelOpt]
    rw [Instr.evalAlts_nil, Instr.evalAlts_nil]
    exact eval_rel ρ ρ' J J' c hρ hJ
  | [], none =>
    simp only [Fir.Code.relabelAlts, Fir.Code.relabelOpt]
    rw [Instr.evalAlts_nil, Instr.evalAlts_nil]
    exact .stuck
  | .mk key' body :: rest, d =>
    simp only [Fir.Code.relabelAlts]
    rw [Instr.evalAlts_cons, Instr.evalAlts_cons]
    by_cases hk : key' = key
    · subst hk
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact eval_rel ρ ρ' J J' body hρ hJ
    · have hk' : κ key' ≠ κ key := fun h => hk (H.inj _ _ h)
      rw [ite_eq_right hk, ite_eq_right hk']
      exact evalAlts_rel ρ ρ' J J' key rest d hρ hJ
termination_by Code.altsSize alts + Code.optSize d + jweight J + 1
decreasing_by
  all_goals simp_wf
  all_goals simp only [Code.altsSize, Code.optSize]
  all_goals first
    | omega
    | (have := Code.size_pos body; omega)

end

end

section

variable {A B : Program} {R : Val → Val → Prop} {κ : CtorKey → CtorKey} {γ : GKey → GKey}
  {φ : FunId → FunId} {hookA hookB : Instr.Hook}

/-- **The instrumented relabelling simulation**, every clock. -/
theorem eval_refines (H : Hyp A B R κ γ φ) (HH : HookHyp hookA hookB R φ) :
    ∀ k ρ ρ' J J' c, EnvRel R ρ ρ' → JRel R κ φ J J' →
      Result.Refines R (Instr.eval hookA A k ρ J c) (Instr.eval hookB B k ρ' J' (c.relabel κ φ)) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih => exact fun ρ ρ' J J' c hρ hJ => eval_rel H HH ih ρ ρ' J J' c hρ hJ

/-- **The instrumented relabelling simulation** of a run: `B` runs `φ f` as `A` runs `f`. -/
theorem run_refines (H : Hyp A B R κ γ φ) (HH : HookHyp hookA hookB R φ) (k : Nat) (f : FunId)
    {vs ws : List Val} (hvw : Forall2 R vs ws) :
    Result.Refines R (Instr.run hookA A k f vs) (Instr.run hookB B k (φ f) ws) :=
  evalCall_rel H HH (fun j _ => eval_refines H HH j) f hvw

end

end IxCC.Link.InstrSim

namespace IxCC.Link

open IxCC.Fir (Program Val)
open IxCC.Sem (Forall2)

theorem slowHook_relabel (L : NatLib) (κ : Key.CtorKey → Key.CtorKey) (op : Lam.Prim)
    (vs : List Val) : slowHook L op (vs.map (Val.relabel κ)) = slowHook L op vs := by
  unfold slowHook
  rw [natArgs_relabel]

/-- The unit's hook and the linked program's agree, up to the move of the entries to `base`. -/
theorem hookHyp_unit (base : Nat) (L : NatLib) (κ : Key.CtorKey → Key.CtorKey) :
    InstrSim.HookHyp (slowHook L) (slowHookAt base L) (fun v w => w = v.relabel κ) (base + ·) where
  some := by
    intro op vs ws g hvw hA
    rw [eq_map_of_forall2 hvw]
    unfold slowHookAt
    rw [slowHook_relabel, hA]
    rfl
  none := by
    intro op vs ws hvw hA
    rw [eq_map_of_forall2 hvw]
    unfold slowHookAt
    rw [slowHook_relabel, hA]
    rfl

/-- **`linkFir` links invisibly under the instrumented semantics**: `InstrLinked`, the instrumented
counterpart of `FirLinked.unit` (`linkFir_linked`). -/
theorem linkFir_instrLinked {P : Program} {L : NatLib} {r : Linked} (h : linkFir P L.prog = .ok r) :
    InstrLinked L r.prog P.size r.key := by
  obtain ⟨_, hU, hpairs, hknown, hbool, hfuns, _, _, hk, _, _⟩ := linkFir_parts h
  have hinv : ∀ c, cidUnmap r.pairs r.offset (cidMap r.pairs r.offset c) = c :=
    cidUnmap_cidMap hpairs
  have hinj : ∀ a b, r.key a = r.key b → a = b := fun _ _ hab => ctorKeyMapCId_injective hinv hab
  have harr : ∀ k, r.key k = .arr ↔ k = .arr := fun k =>
    ⟨ctorKeyMapCId_eq_arr, fun h => by subst h; exact ctorKeyMapCId_arr _⟩
  have hunit : FirSim.Hyp L.prog r.prog (fun v w => w = v.relabel r.key) r.key r.gkey
      (P.size + ·) :=
    hyp_unit hinj harr hU
      (fun g fd hg hfd => by
        show r.prog.funs.get? (P.size + g) = some _
        rw [hfuns]
        exact insertFuns_unit _ _ _ _ _ g fd hg hfd)
      hk hknown hbool
  intro k g vs
  exact InstrSim.run_refines hunit (hookHyp_unit P.size L r.key) k g (forall2_relabel r.key vs)

end IxCC.Link
