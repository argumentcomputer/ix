import IxCC.Fir.Proof.Mono
import IxCC.Fir.ShapeInfer
import IxCC.Src.Syntax
import IxCC.Src.Proof.NatMap
import IxCCAiur.SplitFastpath
import Std.Data.HashMap
import Std.Data.HashSet

/-! # Certified Polyvariant Function Specialization (`IxCCAiur.PolyFunSpecialize`)

Zero-TCB certified FIR-to-FIR pass cloning monovariant polymorphic container helpers
(such as `List.{length,take,drop,getD,append,reverse,reverseAux}` and `Option.*`) per
concrete caller container signature before `PolyShapeInfer`.

Without function cloning, `PolyShapeInfer` splits polymorphic `DataDecl`s across local
dataflow, but a single monovariant recursive `Fir.Fun` like `List.getD` or `List.length`
still merges all callers' container types (`List Expr`, `List Level`, `List ConstantInfo`,
`List Nat`) through its shared parameter/return slots and leaks `.any` back into callers.

## Soundness (Zero TCB)

* **Decidable syntactic certificate (`checkCloneProgram`)**: verifies that every function `f'`
  in `P'` is a clone of `origOf[f']` in `P` with identical parameters and body up to
  rewriting `.call f as` / `.tcall f as` targets `f' ↦ f` where `origOf[f']? = some f`,
  and that `P'` preserves `known`, `ctors`, `exports`, and `origOf[e]? = some e` for every
  export `e`.
* **Exact operational equivalence (`evalCall_polyFunSpecialize`)**:
  `checkCloneProgram P P' origOf = true → origOf[f']? = some f → evalCall P' k f' vs = .ok v → evalCall P k f vs = .ok v`
  at the exact same clock `k` and exact same value `v`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.PolyFunSpecialize

open IxCC.Fir
open IxCC.Key (CtorKey)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.Sem (Result later)

/-! ## 1. Certified Syntactic Checker (`checkCloneProgram`) -/

/-- Check that `r'` is a valid clone-target rewrite of `r` under `origOf`. -/
def checkCloneRhs (origOf : Array FunId) : Rhs → Rhs → Bool
  | .call f as, .call f' as' => decide (as = as' ∧ origOf[f']? = some f)
  | .arg a, .arg a' => decide (a = a')
  | .ctor c as, .ctor c' as' => decide (c = c' ∧ as = as')
  | .proj x c i, .proj x' c' i' => decide (x = x' ∧ c = c' ∧ i = i')
  | .prim op as, .prim op' as' => decide (op = op' ∧ as = as')
  | _, _ => false

mutual

/-- Check that `c'` is identical to `c` up to replacing `.call`/`.tcall` targets `f`
with clones `f'` satisfying `origOf[f']? = some f`. -/
def checkCloneCode (origOf : Array FunId) : Code → Code → Bool
  | .bind x r k, .bind x' r' k' =>
    decide (x = x') && checkCloneRhs origOf r r' && checkCloneCode origOf k k'
  | .jp j ps isRec b k, .jp j' ps' isRec' b' k' =>
    decide (j = j' ∧ ps = ps' ∧ isRec = isRec') &&
    checkCloneCode origOf b b' && checkCloneCode origOf k k'
  | .jmp j as, .jmp j' as' => decide (j = j' ∧ as = as')
  | .case x alts d, .case x' alts' d' =>
    decide (x = x') && checkCloneAlts origOf alts alts' && checkCloneOpt origOf d d'
  | .ret a, .ret a' => decide (a = a')
  | .tcall f as, .tcall f' as' => decide (as = as' ∧ origOf[f']? = some f)
  | _, .trap => true
  | _, _ => false
termination_by _ c' => c'.size
decreasing_by
  all_goals simp only [Code.size]; omega

def checkCloneAlts (origOf : Array FunId) : List Alt → List Alt → Bool
  | [], [] => true
  | .mk k b :: rest, .mk k' b' :: rest' =>
    decide (k = k') && checkCloneCode origOf b b' && checkCloneAlts origOf rest rest'
  | _, _ => false
termination_by _ alts' => Code.altsSize alts' + 1
decreasing_by
  all_goals simp only [Code.altsSize]
  all_goals have := Code.size_pos b'; omega

def checkCloneOpt (origOf : Array FunId) : Option Code → Option Code → Bool
  | none, none => true
  | some c, some c' => checkCloneCode origOf c c'
  | _, _ => false
termination_by _ d' => Code.optSize d' + 1
decreasing_by
  simp only [Code.optSize]; omega

end

/-- Check that function `fd'` is a valid clone of `fd` under `origOf`. -/
def checkCloneFun (origOf : Array FunId) (fd fd' : Fun) : Bool :=
  decide (fd.params = fd'.params) && checkCloneCode origOf fd.body fd'.body

/-- Certified whole-program checker for polyvariant function specialization. -/
def checkCloneProgram (P P' : Program) (origOf : Array FunId) : Bool :=
  SplitFastpath.checkKnownEq P'.known P.known &&
  decide (P'.ctors = P.ctors ∧ P'.exports = P.exports) &&
  P.exports.all (fun f => origOf[f]? == some f) &&
  P'.funs.toList.all fun (f', fd') =>
    match origOf[f']? with
    | some f =>
      match P.fun? f with
      | some fd => checkCloneFun origOf fd fd'
      | none => false
    | none => false

theorem checkCloneProgram_spec {P P' : Program} {origOf : Array FunId}
    (h : checkCloneProgram P P' origOf = true) :
    P'.known = P.known ∧
    P'.ctors = P.ctors ∧
    P'.exports = P.exports ∧
    (∀ f ∈ P.exports, origOf[f]? = some f) ∧
    ∀ f' fd', P'.fun? f' = some fd' →
      ∃ f fd, origOf[f']? = some f ∧ P.fun? f = some fd ∧ checkCloneFun origOf fd fd' = true := by
  unfold checkCloneProgram at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hk, hc, he⟩, hexp⟩, hall⟩ := h
  refine ⟨SplitFastpath.checkKnownEq_eq hk, hc, he, hexp, fun f' fd' hget => ?_⟩
  have hmem : (f', fd') ∈ P'.funs.toList := IxCC.Src.NatMap.mem_toList hget
  have hf := hall (f', fd') hmem
  cases hOrig : origOf[f']? with
  | none => simp [hOrig] at hf
  | some f =>
    simp only [hOrig] at hf
    cases hPf : P.fun? f with
    | none => simp [hPf] at hf
    | some fd =>
      simp only [hPf] at hf
      exact ⟨f, fd, rfl, hPf, hf⟩

/-! ## 2. Join-Stack Relation & Exact Backward Simulation -/

/-- Join-stack relation under `origOf`: matching entries have identical ids, `charged`,
`params`, `isRec`, environments, and `checkCloneCode`-related bodies. -/
inductive JStackClone (origOf : Array FunId) : List JEntry → List JEntry → Prop where
  | nil : JStackClone origOf [] []
  | cons {e' e : JEntry} {J' J : List JEntry}
      (hid : e'.id = e.id)
      (hch : e'.charged = e.charged)
      (hps : e'.params = e.params)
      (hrec : e'.isRec = e.isRec)
      (henv : e'.env = e.env)
      (hbody : checkCloneCode origOf e.body e'.body = true)
      (hrest : JStackClone origOf J' J) :
      JStackClone origOf (e' :: J') (e :: J)

private theorem lookupJ_clone {origOf : Array FunId} {j : JoinId} :
    ∀ {J' J : List JEntry} {e' : JEntry} {rest' : List JEntry},
      JStackClone origOf J' J →
      lookupJ j J' = some (e', rest') →
      ∃ e rest,
        lookupJ j J = some (e, rest) ∧
        e'.id = e.id ∧ e'.charged = e.charged ∧ e'.params = e.params ∧
        e'.isRec = e.isRec ∧ e'.env = e.env ∧
        checkCloneCode origOf e.body e'.body = true ∧
        JStackClone origOf rest' rest
  | [], [], _, _, .nil, h => by simp [lookupJ] at h
  | e' :: J', e :: J, _, _, .cons hid hch hps hrec henv hbody hrest, h => by
    simp only [lookupJ, hid] at h ⊢
    by_cases heq : e.id = j
    · simp only [heq, ↓reduceIte] at h ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨e, J, rfl, hid, hch, hps, hrec, henv, hbody, hrest⟩
    · simp only [heq, ↓reduceIte] at h ⊢
      exact lookupJ_clone hrest h

private theorem result_bind_ok_inv {α β : Type} {r : Result α} {f : α → Result β} {b : β}
    (h : r.bind f = .ok b) : ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | timeout | resource _ | trap | stuck => cases h

private theorem result_ofOption_ok_inv {α : Type} {o : Option α} {a : α}
    (h : Result.ofOption o = .ok a) : o = some a := by
  cases o with
  | some x => simp only [Result.ofOption, Result.ok.injEq] at h; subst h; rfl
  | none => cases h

private theorem evalRhs_eq_of_known_ctors {P P' : Program}
    (hknown : P'.known = P.known) (hctors : P'.ctors = P.ctors)
    (ρ : Env) (r : Rhs) : evalRhs P' ρ r = evalRhs P ρ r := by
  cases r with
  | arg _ | ctor _ _ | call _ _ => rfl
  | proj _ _ _ => simp [evalRhs, hknown]
  | prim _ _ =>
    simp only [evalRhs, primResult, boolVal, Program.ctorInfo?, hknown, hctors]

private abbrev SimCloneIH (P P' : Program) (origOf : Array FunId) (k : Nat) : Prop :=
  ∀ j < k,
    (∀ f f' vs v, origOf[f']? = some f → evalCall P' j f' vs = .ok v → evalCall P j f vs = .ok v) ∧
    (∀ ρ J' J c c' v,
      checkCloneCode origOf c c' = true →
      JStackClone origOf J' J →
      eval P' j ρ J' c' = .ok v →
      eval P j ρ J c = .ok v)

private theorem evalCall_clone_step {P P' : Program} {origOf : Array FunId}
    (hProg : checkCloneProgram P P' origOf = true)
    {k : Nat} (ih : SimCloneIH P P' origOf k)
    {f f' : FunId} {vs : List Val} {v : Val}
    (hOrig : origOf[f']? = some f)
    (heval : evalCall P' k f' vs = .ok v) :
    evalCall P k f vs = .ok v := by
  rw [evalCall_eq] at heval
  cases hPf' : P'.fun? f' with
  | none => rw [hPf'] at heval; cases heval
  | some fd' =>
    rw [hPf'] at heval
    simp only [Result.ofOption, Result.bind_ok, callFun] at heval
    obtain ⟨_, _, _, _, hfunSpec⟩ := checkCloneProgram_spec hProg
    obtain ⟨f0, fd, hOrig0, hPf, hcf⟩ := hfunSpec f' fd' hPf'
    rw [hOrig, Option.some.injEq] at hOrig0
    subst hOrig0
    unfold checkCloneFun at hcf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcf
    obtain ⟨hpEq, hbody⟩ := hcf
    rw [evalCall_of P k hPf]
    unfold callFun
    rw [← hpEq] at heval
    split at heval
    · rename_i hlen
      simp only [hlen, ↓reduceIte]
      cases k with
      | zero => simp [later] at heval
      | succ j =>
        simp only [later] at heval ⊢
        exact (ih j (by omega)).2 _ [] [] fd.body fd'.body v hbody .nil heval
    · cases heval

private theorem evalAlts_clone_rel {P P' : Program} {origOf : Array FunId}
    {k : Nat} {ρ : Env} {J' J : List JEntry} :
    ∀ {alts alts' : List Alt} {d d' : Option Code} {key : CtorKey} {v : Val},
      (∀ (b b' : Code) (w : Val),
        b'.size < Code.altsSize alts' + Code.optSize d' + 2 →
        checkCloneCode origOf b b' = true →
        eval P' k ρ J' b' = .ok w →
        eval P k ρ J b = .ok w) →
      checkCloneAlts origOf alts alts' = true →
      checkCloneOpt origOf d d' = true →
      evalAlts P' k ρ J' key alts' d' = .ok v →
      evalAlts P k ρ J key alts d = .ok v
  | [], [], d, d', key, v, hEval, _, hd, hev => by
    cases d <;> cases d'
    · rw [evalAlts_nil] at hev; cases hev
    · simp [checkCloneOpt] at hd
    · simp [checkCloneOpt] at hd
    · rename_i c c'
      simp only [checkCloneOpt] at hd
      rw [evalAlts_nil] at hev ⊢
      exact hEval c c' v (by simp [Code.altsSize, Code.optSize]) hd hev
  | [], _ :: _, _, _, _, _, _, ha, _, _ => by simp [checkCloneAlts] at ha
  | _ :: _, [], _, _, _, _, _, ha, _, _ => by simp [checkCloneAlts] at ha
  | .mk ak ab :: rest, .mk ak' ab' :: rest', d, d', key, v, hEval, ha, hd, hev => by
    unfold checkCloneAlts at ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨⟨rfl, hab⟩, hrest⟩ := ha
    rw [evalAlts_cons] at hev ⊢
    split at hev
    · rename_i heq
      simp only [heq, ↓reduceIte]
      exact hEval ab ab' v (by simp [Code.altsSize]; omega) hab hev
    · rename_i hne
      simp only [hne, ↓reduceIte]
      exact evalAlts_clone_rel
        (fun b b' w hsz => hEval b b' w (by simp [Code.altsSize]; omega))
        hrest hd hev

private theorem eval_clone_step {P P' : Program} {origOf : Array FunId}
    (hProg : checkCloneProgram P P' origOf = true)
    {k : Nat} (ih : SimCloneIH P P' origOf k) :
    ∀ (ρ : Env) (J' J : List JEntry) (c c' : Code) (v : Val),
      checkCloneCode origOf c c' = true →
      JStackClone origOf J' J →
      eval P' k ρ J' c' = .ok v →
      eval P k ρ J c = .ok v
  | ρ, J', J, c, .bind x' r' rest', v, hchk, hJ, heval => by
      obtain ⟨hknown, hctors, _, _, _⟩ := checkCloneProgram_spec hProg
      cases c with
      | bind x r rest =>
        unfold checkCloneCode at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        obtain ⟨⟨rfl, hr⟩, hrest⟩ := hchk
        cases r <;> cases r' <;> simp only [checkCloneRhs, decide_eq_true_eq, Bool.false_eq_true] at hr
        · subst hr
          rw [eval_bindRhs P' k ρ J' x _ rest' (fun _ _ h => by cases h)] at heval
          rw [eval_bindRhs P k ρ J x _ rest (fun _ _ h => by cases h)]
          obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
          rw [evalRhs_eq_of_known_ctors hknown hctors] at hval
          rw [hval]
          simp only [Result.bind_ok]
          exact eval_clone_step hProg ih (ρ.insert x val) J' J rest rest' v hrest hJ hcont
        · obtain ⟨rfl, rfl⟩ := hr
          rw [eval_bindRhs P' k ρ J' x _ rest' (fun _ _ h => by cases h)] at heval
          rw [eval_bindRhs P k ρ J x _ rest (fun _ _ h => by cases h)]
          obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
          rw [evalRhs_eq_of_known_ctors hknown hctors] at hval
          rw [hval]
          simp only [Result.bind_ok]
          exact eval_clone_step hProg ih (ρ.insert x val) J' J rest rest' v hrest hJ hcont
        · obtain ⟨rfl, rfl, rfl⟩ := hr
          rw [eval_bindRhs P' k ρ J' x _ rest' (fun _ _ h => by cases h)] at heval
          rw [eval_bindRhs P k ρ J x _ rest (fun _ _ h => by cases h)]
          obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
          rw [evalRhs_eq_of_known_ctors hknown hctors] at hval
          rw [hval]
          simp only [Result.bind_ok]
          exact eval_clone_step hProg ih (ρ.insert x val) J' J rest rest' v hrest hJ hcont
        · obtain ⟨rfl, rfl⟩ := hr
          rw [eval_bindRhs P' k ρ J' x _ rest' (fun _ _ h => by cases h)] at heval
          rw [eval_bindRhs P k ρ J x _ rest (fun _ _ h => by cases h)]
          obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
          rw [evalRhs_eq_of_known_ctors hknown hctors] at hval
          rw [hval]
          simp only [Result.bind_ok]
          exact eval_clone_step hProg ih (ρ.insert x val) J' J rest rest' v hrest hJ hcont
        · obtain ⟨rfl, hOrig⟩ := hr
          rw [eval_bindCall] at heval ⊢
          obtain ⟨vs, hvsO, hcallCont⟩ := result_bind_ok_inv heval
          have hvs := result_ofOption_ok_inv hvsO
          obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv hcallCont
          rw [hvs]
          simp only [Result.ofOption, Result.bind_ok, evalCall_clone_step hProg ih hOrig hval]
          exact eval_clone_step hProg ih (ρ.insert x val) J' J rest rest' v hrest hJ hcont
      | jp _ _ _ _ _ | case _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap => simp [checkCloneCode] at hchk
  | ρ, J', J, c, .jp j' ps' r' b' rest', v, hchk, hJ, heval => by
      cases c with
      | jp j ps r b rest =>
        unfold checkCloneCode at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        obtain ⟨⟨⟨rfl, rfl, rfl⟩, hb⟩, hrest⟩ := hchk
        rw [eval_jp] at heval ⊢
        exact eval_clone_step hProg ih ρ
          ({ id := j, charged := false, env := ρ, params := ps, body := b', isRec := r } :: J')
          ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := r } :: J)
          rest rest' v hrest (.cons rfl rfl rfl rfl rfl hb hJ) heval
      | bind _ _ _ | case _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap => simp [checkCloneCode] at hchk
  | ρ, J', J, c, .case x' alts' d', v, hchk, hJ, heval => by
      obtain ⟨hknown, _, _, _, _⟩ := checkCloneProgram_spec hProg
      cases c with
      | case x alts d =>
        unfold checkCloneCode at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        obtain ⟨⟨rfl, ha⟩, hd⟩ := hchk
        rw [eval_case] at heval ⊢
        obtain ⟨xv, hxO, hev1⟩ := result_bind_ok_inv heval
        have hx := result_ofOption_ok_inv hxO
        rw [hx]
        simp only [Result.ofOption, Result.bind_ok]
        rw [hknown] at hev1
        cases hct : xv.asCtor P.known with
        | none => simp [hct] at hev1
        | some pair =>
          rcases pair with ⟨key, _⟩
          simp only [hct] at hev1
          exact evalAlts_clone_rel
            (fun b b' w hsz hb hevB => by
              have hbDec : b'.size + jweight J' < Code.size (.case x alts' d') + jweight J' := by
                simp only [Code.size]; omega
              exact eval_clone_step hProg ih ρ J' J b b' w hb hJ hevB)
            ha hd hev1
      | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap => simp [checkCloneCode] at hchk
  | ρ, J', J, c, .jmp j' as', v, hchk, hJ, heval => by
      cases c with
      | jmp j as =>
        unfold checkCloneCode at hchk
        simp only [decide_eq_true_eq] at hchk
        obtain ⟨rfl, rfl⟩ := hchk
        rw [eval_jmp] at heval
        obtain ⟨⟨e', rest'⟩, hlu'O, hev1⟩ := result_bind_ok_inv heval
        have hlu' := result_ofOption_ok_inv hlu'O
        obtain ⟨vs, hvsO, hev2⟩ := result_bind_ok_inv hev1
        have hvs := result_ofOption_ok_inv hvsO
        obtain ⟨e, rest, hlu, hid, hch, hps, hrec, henv, hbody, hrestRel⟩ := lookupJ_clone hJ hlu'
        rw [eval_jmp_of P k ρ J hlu hvs]
        unfold jumpTo at hev2 ⊢
        rw [hps, hch, henv] at hev2
        split at hev2
        · rename_i hlen
          simp only [hlen, ↓reduceIte]
          have hAfter : JStackClone origOf (e'.after rest') (e.after rest) := by
            unfold JEntry.after
            rw [hrec]
            split
            · exact .cons hid rfl hps rfl henv hbody hrestRel
            · exact hrestRel
          cases hce : e.charged with
          | true =>
            rw [hce] at hev2
            simp only [↓reduceIte] at hev2 ⊢
            cases k with
            | zero => simp [later] at hev2
            | succ k' =>
              simp only [later] at hev2 ⊢
              exact (ih k' (by omega)).2 _ _ _ e.body e'.body v hbody hAfter hev2
          | false =>
            rw [hce] at hev2
            simp only [Bool.false_eq_true, ↓reduceIte] at hev2 ⊢
            have hw : e'.body.size + jweight (e'.after rest') < Code.size (.jmp j as) + jweight J' := by
              have hlw := lookupJ_weight j hlu'
              rw [JEntry.jweight_after]
              simp only [Code.size, JEntry.weight, hch, hce, Bool.false_eq_true, ↓reduceIte] at hlw ⊢
              omega
            exact eval_clone_step hProg ih _ _ _ e.body e'.body v hbody hAfter hev2
        · cases hev2
      | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | ret _ | tcall _ _ | trap => simp [checkCloneCode] at hchk
  | ρ, J', J, c, .ret a', v, hchk, _, heval => by
      cases c with
      | ret a =>
        unfold checkCloneCode at hchk
        simp only [decide_eq_true_eq] at hchk; subst hchk
        rw [eval_ret] at heval ⊢; exact heval
      | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | jmp _ _ | tcall _ _ | trap => simp [checkCloneCode] at hchk
  | ρ, J', J, c, .tcall f' as', v, hchk, _, heval => by
      cases c with
      | tcall f as =>
        unfold checkCloneCode at hchk
        simp only [decide_eq_true_eq] at hchk
        obtain ⟨rfl, hOrig⟩ := hchk
        rw [eval_tcall] at heval ⊢
        obtain ⟨vs, hvsO, hcall⟩ := result_bind_ok_inv heval
        have hvs := result_ofOption_ok_inv hvsO
        rw [hvs]
        simp only [Result.ofOption, Result.bind_ok]
        exact evalCall_clone_step hProg ih hOrig hcall
      | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | jmp _ _ | ret _ | trap => simp [checkCloneCode] at hchk
  | _, _, _, _, .trap, _, _, _, heval => by
      rw [eval_trap] at heval; cases heval
termination_by _ J' _ _ c' _ _ _ _ => c'.size + jweight J'
decreasing_by
  all_goals first
    | exact hw
    | exact hbDec
    | (simp only [Code.size]; omega)
    | (simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)

private theorem sim_clone_strong {P P' : Program} {origOf : Array FunId}
    (hProg : checkCloneProgram P P' origOf = true) :
    ∀ k, SimCloneIH P P' origOf k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro j hjk
    have ihJ : SimCloneIH P P' origOf j := ih j hjk
    exact ⟨fun _ _ _ _ hOrig hev => evalCall_clone_step hProg ihJ hOrig hev,
           fun ρ J' J c c' v hchk hJ hev => eval_clone_step hProg ihJ ρ J' J c c' v hchk hJ hev⟩

/-- **Exact Backward Soundness Theorem for Polyvariant Function Specialization**:
if `checkCloneProgram P P' origOf = true` and `origOf[f']? = some f`, then every
successful call to `f'` in `P'` is an identical call to `f` in `P` at the same clock `k`. -/
theorem evalCall_polyFunSpecialize {P P' : Program} {origOf : Array FunId}
    (hProg : checkCloneProgram P P' origOf = true)
    {k : Nat} {f f' : FunId} {vs : List Val} {v : Val}
    (hOrig : origOf[f']? = some f)
    (heval : evalCall P' k f' vs = .ok v) :
    evalCall P k f vs = .ok v :=
  evalCall_clone_step hProg (sim_clone_strong hProg k) hOrig heval

/-- Export corollary: every exported function `f ∈ P.exports` preserves exact evaluation. -/
theorem evalCall_polyFunSpecialize_export {P P' : Program} {origOf : Array FunId}
    (hProg : checkCloneProgram P P' origOf = true)
    {k : Nat} {f : FunId} {vs : List Val} {v : Val}
    (hexp : f ∈ P.exports)
    (heval : evalCall P' k f vs = .ok v) :
    evalCall P k f vs = .ok v :=
  evalCall_polyFunSpecialize hProg ((checkCloneProgram_spec hProg).2.2.2.1 f hexp) heval

/-! ## 3. Untrusted Polyvariant Specializer & Fail-Closed Runner -/

private def isTypeSortTerm : IxCC.Src.Term → Bool
  | .sort _ => true
  | .pi _ _ cod => isTypeSortTerm cod
  | _ => false

private def hasAnyTypePi : IxCC.Src.Term → Bool
  | .pi _ dom cod => isTypeSortTerm dom || hasAnyTypePi cod
  | _ => false

private def gkeyCId? : IxCC.Key.GKey → Option IxCC.Src.CId
  | .const c _ | .byName c _ | .recStar c _ => some c
  | .spec g _ | .worker g _ | .entry g _ | .lam g _ => gkeyCId? g
  | .wrapper _ _ | .dispatch _ => none

/-- True iff FIR function key `key` comes from a type-polymorphic source declaration
(a definition/recursor whose `Src` type has a `Type`/`Sort`-valued parameter, such as
`List.*`, `Option.*`, `Prod.*`, `Except.*`, `KeyTrie.*`, `AddrTrie.*`, `RoleTrie.*`,
`KeyNode.*`, `auxInsert`, `auxFind?`), keeping monomorphic functions (including value-indexed
`md : Mode` kernel functions like `whnfCoreFinal`/`inferFinal`) connected in outer flow. -/
def isPolyFunOfSrc (src : IxCC.Src.Program) (key : IxCC.Key.GKey) : Bool :=
  match gkeyCId? key with
  | some cid =>
    match src.decl? cid with
    | some d => hasAnyTypePi d.type
    | none => true
  | none => true

/-! ### Interprocedural Constant-Nullary-Constructor Propagation & Dead-Arm Trapping -/

/-- Flat lattice tracking whether a FIR variable/parameter/return always holds a single
nullary source constructor (separating content-addressed enums like `Mode.anon` from
distinct callers of the same Ixon enum `CId` such as `Ordering` / `WDefSafety`). -/
private inductive CtorConst where
  | bot
  | ctor (cid : IxCC.Src.CId)
  | top
  deriving BEq, DecidableEq, Inhabited

private def CtorConst.join : CtorConst → CtorConst → CtorConst
  | .bot, x => x
  | x, .bot => x
  | .ctor a, .ctor b => if a == b then .ctor a else .top
  | _, _ => .top

private structure ConstPropSt where
  reachable : Array Bool
  params : Array (Array CtorConst)
  rets : Array CtorConst
  vars : Array (Std.HashMap Var CtorConst)
  jps : Array (Std.HashMap JoinId (Bool × Array CtorConst))
  changed : Bool := false

private def ConstPropSt.markReach (st : ConstPropSt) (f : FunId) : ConstPropSt :=
  if hf : f < st.reachable.size then
    if !st.reachable[f] then
      { st with reachable := st.reachable.set f true, changed := true }
    else st
  else st

private def ConstPropSt.varOf (st : ConstPropSt) (f : FunId) (x : Var) : CtorConst :=
  if hf : f < st.vars.size then (st.vars[f]).getD x .bot else .bot

private def ConstPropSt.argOf (st : ConstPropSt) (f : FunId) : Arg → CtorConst
  | .var z => st.varOf f z
  | _ => .top

private def ConstPropSt.joinVar (st : ConstPropSt) (f : FunId) (x : Var) (v : CtorConst) : ConstPropSt :=
  if v == .bot then st
  else if hf : f < st.vars.size then
    let vm := st.vars[f]
    let old := vm.getD x .bot
    let nw := old.join v
    if nw == old then st
    else { st with vars := st.vars.set f (vm.insert x nw), changed := true }
  else st

private def ConstPropSt.joinParam (st : ConstPropSt) (g idx : Nat) (v : CtorConst) : ConstPropSt :=
  if v == .bot then st
  else if hg : g < st.params.size then
    let ps := st.params[g]
    if hi : idx < ps.size then
      let old := ps[idx]
      let nw := old.join v
      if nw == old then st
      else { st with params := st.params.set g (ps.set idx nw), changed := true }
    else st
  else st

private def ConstPropSt.joinRet (st : ConstPropSt) (f : FunId) (v : CtorConst) : ConstPropSt :=
  if v == .bot then st
  else if hf : f < st.rets.size then
    let old := st.rets[f]
    let nw := old.join v
    if nw == old then st
    else { st with rets := st.rets.set f nw, changed := true }
  else st

private def ConstPropSt.joinJmp (st : ConstPropSt) (f : FunId) (j : JoinId)
    (vs : List CtorConst) : ConstPropSt :=
  if hf : f < st.jps.size then
    let jm := st.jps[f]
    match jm[j]? with
    | none =>
      { st with jps := st.jps.set f (jm.insert j (true, vs.toArray)), changed := true }
    | some (wasReach, oldArr) => Id.run do
      let mut arr := oldArr
      let mut ch := !wasReach
      for (v, idx) in vs.zipIdx do
        if hi : idx < arr.size then
          let old := arr[idx]
          let nw := old.join v
          if nw != old then
            arr := arr.set idx nw
            ch := true
        else
          arr := arr.push v
          ch := true
      if ch then
        return { st with jps := st.jps.set f (jm.insert j (true, arr)), changed := true }
      else
        return st
  else st

private def trackableNullaryCtor? (P : Program) (c : CtorInfo) (as : List Arg) : Option IxCC.Src.CId :=
  if !as.isEmpty then none
  else match c.key with
    | .src cid =>
      if P.known.boolTrue == some c.key || P.known.boolFalse == some c.key ||
         P.known.natZero == some c.key || P.known.natSucc == some c.key then none
      else some cid
    | _ => none

mutual

private def stepConstCode (P : Program) (f : FunId) : Code → ConstPropSt → ConstPropSt
  | .bind y r k, st0 =>
    let st1 := match r with
      | .arg a => st0.joinVar f y (st0.argOf f a)
      | .ctor c as =>
        match trackableNullaryCtor? P c as with
        | some cid => st0.joinVar f y (.ctor cid)
        | none => st0.joinVar f y .top
      | .proj _ _ _ | .prim _ _ => st0.joinVar f y .top
      | .call g as => Id.run do
        let mut st := st0.markReach g
        for (a, idx) in as.zipIdx do
          st := st.joinParam g idx (st.argOf f a)
        return st.joinVar f y (st.rets.getD g .bot)
    stepConstCode P f k st1
  | .jp j ps _ b k, st0 =>
    let st1 := stepConstCode P f k st0
    let jpEntry? := if hf : f < st1.jps.size then (st1.jps[f])[j]? else none
    match jpEntry? with
    | some (true, jpVals) =>
      let st2 := Id.run do
        let mut st := st1
        for (p, idx) in ps.zipIdx do
          st := st.joinVar f p (jpVals.getD idx .bot)
        return st
      stepConstCode P f b st2
    | _ => st1
  | .jmp j as, st0 => st0.joinJmp f j (as.map (st0.argOf f))
  | .case x alts d, st0 =>
    match st0.varOf f x with
    | .bot => st0
    | .ctor cid =>
      let (matched, st1) := stepConstMatchAlt P f cid alts st0
      if matched then st1 else stepConstOpt P f d st1
    | .top => stepConstOpt P f d (stepConstAlts P f alts st0)
  | .ret a, st0 => st0.joinRet f (st0.argOf f a)
  | .tcall g as, st0 => Id.run do
    let mut st := st0.markReach g
    for (a, idx) in as.zipIdx do
      st := st.joinParam g idx (st.argOf f a)
    return st.joinRet f (st.rets.getD g .bot)
  | .trap, st0 => st0

private def stepConstMatchAlt (P : Program) (f : FunId) (cid : IxCC.Src.CId) :
    List Alt → ConstPropSt → Bool × ConstPropSt
  | [], st => (false, st)
  | .mk k b :: rest, st =>
    if k == .src cid then (true, stepConstCode P f b st)
    else stepConstMatchAlt P f cid rest st

private def stepConstAlts (P : Program) (f : FunId) : List Alt → ConstPropSt → ConstPropSt
  | [], st => st
  | .mk _ b :: rest, st => stepConstAlts P f rest (stepConstCode P f b st)

private def stepConstOpt (P : Program) (f : FunId) : Option Code → ConstPropSt → ConstPropSt
  | none, st => st
  | some c, st => stepConstCode P f c st

end

mutual

private def rewriteConstCode (vmap : Std.HashMap Var CtorConst) : Code → Code × Nat
  | .bind x r k =>
    let (k', n) := rewriteConstCode vmap k
    (.bind x r k', n)
  | .jp j ps isRec b k =>
    let (b', nb) := rewriteConstCode vmap b
    let (k', nk) := rewriteConstCode vmap k
    (.jp j ps isRec b' k', nb + nk)
  | .case x alts d =>
    match vmap.getD x .bot with
    | .ctor cid =>
      let hasArm := alts.any fun a => a.key == .src cid
      let (alts', na) := rewriteConstKeepCid vmap cid false alts
      let (d', nd) :=
        match d with
        | none => (none, 0)
        | some .trap => (some .trap, 0)
        | some dc =>
          if hasArm then (some .trap, 1)
          else
            let (dc', n) := rewriteConstCode vmap dc
            (some dc', n)
      (.case x alts' d', na + nd)
    | _ =>
      let (alts', na) := rewriteConstAlts vmap alts
      let (d', nd) := rewriteConstOpt vmap d
      (.case x alts' d', na + nd)
  | c => (c, 0)

private def rewriteConstKeepCid (vmap : Std.HashMap Var CtorConst) (cid : IxCC.Src.CId)
    (matched : Bool) : List Alt → List Alt × Nat
  | [] => ([], 0)
  | .mk k b :: rest =>
    if !matched && k == .src cid then
      let (b', nb) := rewriteConstCode vmap b
      let (rest', nr) := rewriteConstKeepCid vmap cid true rest
      (.mk k b' :: rest', nb + nr)
    else
      let nb := match b with | .trap => 0 | _ => 1
      let (rest', nr) := rewriteConstKeepCid vmap cid matched rest
      (.mk k .trap :: rest', nb + nr)

private def rewriteConstAlts (vmap : Std.HashMap Var CtorConst) : List Alt → List Alt × Nat
  | [] => ([], 0)
  | .mk k b :: rest =>
    let (b', nb) := rewriteConstCode vmap b
    let (rest', nr) := rewriteConstAlts vmap rest
    (.mk k b' :: rest', nb + nr)

private def rewriteConstOpt (vmap : Std.HashMap Var CtorConst) : Option Code → Option Code × Nat
  | none => (none, 0)
  | some c =>
    let (c', n) := rewriteConstCode vmap c
    (some c', n)

end

/-- Compact structural shape signature used to key specialized clones (avoids duplicating
clones across distinct callers that pass structurally identical container types such as
`List Expr` or `Option Nat`). -/
private inductive SigTag where
  | bot
  | irr
  | natLit
  | nat
  | word (w : IxCC.Src.Width)
  | enumTag (ind : IxCC.Src.CId)
  | mono (origD : Nat)
  | poly (origD : Nat) (fields : List SigTag)
  | any
  deriving Inhabited

private def SigTag.encode : Nat → SigTag → String
  | 0, _ => "A"
  | _, .bot => "_"
  | _, .irr => "I"
  | _, .natLit => "NL"
  | _, .nat => "N"
  | _, .word .w8 => "W8"
  | _, .word .w16 => "W16"
  | _, .word .w32 => "W32"
  | _, .word .w64 => "W64"
  | _, .enumTag ind => s!"E{ind}"
  | _, .mono d => s!"M{d}"
  | fuel + 1, .poly d fs =>
    s!"P{d}(" ++ String.intercalate "," (fs.map (SigTag.encode fuel)) ++ ")"
  | _, .any => "A"

private def SigTag.encodeList (ts : List SigTag) : String :=
  String.intercalate "," (ts.map (SigTag.encode 14))

private def SigTag.join : Nat → SigTag → SigTag → SigTag
  | 0, _, _ => .any
  | _, .bot, t => t
  | _, t, .bot => t
  | _, .any, _ => .any
  | _, _, .any => .any
  | _, .irr, .irr => .irr
  | _, .natLit, .natLit => .natLit
  | _, .natLit, .nat => .nat
  | _, .nat, .natLit => .nat
  | _, .natLit, .word w => .word w
  | _, .word w, .natLit => .word w
  | _, .nat, .nat => .nat
  | _, .word w1, .word w2 => if w1 == w2 then .word w1 else .nat
  | _, .nat, .word _ => .nat
  | _, .word _, .nat => .nat
  | _, .enumTag i1, .enumTag i2 => if i1 == i2 then .enumTag i1 else .any
  | _, .mono d1, .mono d2 => if d1 == d2 then .mono d1 else .any
  | fuel + 1, .poly d1 fs1, .poly d2 fs2 =>
    if d1 == d2 && fs1.length == fs2.length then
      .poly d1 ((fs1.zip fs2).map fun (a, b) => SigTag.join fuel a b)
    else .any
  | _, _, _ => .any

private def SigTag.isConcrete : Nat → SigTag → Bool
  | 0, _ => false
  | _, .bot | _, .any => false
  | fuel + 1, .poly _ fs => fs.any (SigTag.isConcrete fuel)
  | _, _ => true

private def dataHasAnyField (D : DataDecl CtorKey) : Bool :=
  D.ctors.any fun (_, fl) => fl.any (· == .any)

private def isPollutedShape (pollutedData : Std.HashSet Nat) : Shape → Bool
  | .any => true
  | .data d => pollutedData.contains d
  | _ => false

private def dataIsPoly (cfg : IxCC.Fir.ShapeInfer.Config)
    (isPolyInd : IxCC.Src.CId → Bool) (D : DataDecl CtorKey) : Bool :=
  D.ctors.any fun (k, _) =>
    match k with
    | .src cid =>
      match cfg.indOf cid with
      | some ind => isPolyInd ind
      | none => false
    | _ => false

private def dataRefsAnyPolluted (polluted : Std.HashSet Nat) (D : DataDecl CtorKey) : Bool :=
  D.ctors.any fun (_, fl) =>
    fl.any fun s =>
      match s with
      | .data d' => polluted.contains d'
      | _ => false

/-- Precomputed monovariant container metadata from `Fir.ShapeInfer.run`. -/
private structure MonoMeta where
  cert : ShapeCert
  pollutedData : Std.HashSet Nat
  selfRecFields : Std.HashSet (Nat × Nat × Nat)
  /-- For each `d`, number of tracked polymorphic field slots (`.any` or non-self polluted `.data`). -/
  trackedArity : Array Nat
  /-- Map `(origD, ci, fi) ↦ trackedSlotIdx`. -/
  fieldSlot : Std.HashMap (Nat × Nat × Nat) Nat
  /-- Map constructor `CId ↦ (origD, ci)`. -/
  ctorToData : Std.HashMap IxCC.Src.CId (Nat × Nat)
  /-- Map enum constructor `CId ↦ ind`. -/
  ctorToEnum : Std.HashMap IxCC.Src.CId IxCC.Src.CId

private def buildMonoMeta (cfg : IxCC.Fir.ShapeInfer.Config)
    (isPolyInd : IxCC.Src.CId → Bool)
    (srcSelfRecFields : IxCC.Src.CId → Nat → List Nat)
    (cert : ShapeCert) : MonoMeta := Id.run do
  let mut pollutedData : Std.HashSet Nat := {}
  let mut selfRecFields : Std.HashSet (Nat × Nat × Nat) := {}
  for (D, d) in cert.datas.zipIdx do
    if dataIsPoly cfg isPolyInd D && dataHasAnyField D then
      pollutedData := pollutedData.insert d
    for ((k, fl), ci) in D.ctors.zipIdx do
      for (sh, fi) in fl.zipIdx do
        if sh == .data d then
          selfRecFields := selfRecFields.insert (d, ci, fi)
      if let .src cid := k then
        for fi in srcSelfRecFields cid fl.length do
          selfRecFields := selfRecFields.insert (d, ci, fi)
  for _ in [0:12] do
    let mut added := false
    for (D, d) in cert.datas.zipIdx do
      if !pollutedData.contains d && dataIsPoly cfg isPolyInd D && dataRefsAnyPolluted pollutedData D then
        pollutedData := pollutedData.insert d
        added := true
    if !added then break
  let mut trackedArity : Array Nat := Array.emptyWithCapacity cert.datas.length
  let mut fieldSlot : Std.HashMap (Nat × Nat × Nat) Nat := {}
  let mut ctorToData : Std.HashMap IxCC.Src.CId (Nat × Nat) := {}
  for (D, d) in cert.datas.zipIdx do
    let mut slotCount := 0
    for ((k, fl), ci) in D.ctors.zipIdx do
      if let .src cid := k then
        if !ctorToData.contains cid then
          ctorToData := ctorToData.insert cid (d, ci)
      if pollutedData.contains d then
        for (sh, fi) in fl.zipIdx do
          let track := !selfRecFields.contains (d, ci, fi) &&
            match sh with
            | .any => true
            | .data d' => d' != d && pollutedData.contains d'
            | _ => false
          if track && slotCount < 8 then
            fieldSlot := fieldSlot.insert (d, ci, fi) slotCount
            slotCount := slotCount + 1
    trackedArity := trackedArity.push slotCount
  let mut ctorToEnum : Std.HashMap IxCC.Src.CId IxCC.Src.CId := {}
  for (ind, ks) in cert.enums do
    for k in ks do
      if let .src cid := k then
        if !ctorToEnum.contains cid then
          ctorToEnum := ctorToEnum.insert cid ind
  return { cert, pollutedData, selfRecFields, trackedArity, fieldSlot, ctorToData, ctorToEnum }

private def MonoMeta.ctorData? (m : MonoMeta) : CtorKey → Option (Nat × Nat)
  | .src cid => m.ctorToData[cid]?
  | _ => none

private def MonoMeta.ctorEnum? (m : MonoMeta) : CtorKey → Option IxCC.Src.CId
  | .src cid => m.ctorToEnum[cid]?
  | _ => none

private def MonoMeta.shapeSeed (m : MonoMeta) : Shape → SigTag
  | .irr => .irr
  | .nat => .nat
  | .natLt b =>
    if b == 2 ^ 8 then .word .w8
    else if b == 2 ^ 16 then .word .w16
    else if b == 2 ^ 32 then .word .w32
    else if b == 2 ^ 64 then .word .w64
    else if b < 2 ^ 8 then .natLit
    else .nat
  | .word w => .word w
  | .enum ind => .enumTag ind
  | .data d =>
    if m.pollutedData.contains d then .poly d (List.replicate (m.trackedArity.getD d 0) .bot)
    else .mono d
  | _ => .bot

private def primRetTag (P : Program) (m : MonoMeta) : IxCC.Lam.Prim → SigTag
  | .natAdd | .natSub | .natMul | .natDiv | .natMod | .natPred
  | .natPow | .natGcd | .natShl | .natShr | .natLand | .natLor | .natXor => .nat
  | .natBeq | .natBle | .natBlt =>
    match P.known.boolTrue with
    | some k => match m.ctorEnum? k with | some ind => .enumTag ind | none => .bot
    | none => .bot
  | .word w op =>
    match op with
    | .decEq | .decLt | .decLe =>
      match P.known.boolTrue with
      | some k => match m.ctorEnum? k with | some ind => .enumTag ind | none => .bot
      | none => .bot
    | .toNat => .nat
    | .convert w' => .word w'
    | _ => .word w
  | _ => .bot

/-! ### Imperative Steensgaard Union-Find with Field-Slot Congruence Closure -/

private structure SpecUF where
  parent : Array Nat := #[]
  tag : Array SigTag := #[]
  /-- Per-root field-slot children `(origD, slot) ↦ childNodeId`, merged on every union so
  deeply nested container fields are never orphaned across arbitrary union orders. -/
  children : Array (List ((Nat × Nat) × Nat)) := #[]

private def SpecUF.add (uf : SpecUF) : Nat × SpecUF :=
  let id := uf.parent.size
  (id, { parent := uf.parent.push id
         tag := uf.tag.push .bot
         children := uf.children.push [] })

private def SpecUF.find (uf : SpecUF) (x : Nat) : Nat × SpecUF := Id.run do
  let mut cur := x
  let mut trail : Array Nat := #[]
  for _ in [0:uf.parent.size + 1] do
    let p := uf.parent.getD cur cur
    if p == cur then break
    trail := trail.push cur
    cur := p
  let mut par := uf.parent
  for t in trail do
    if t < par.size then
      par := par.set! t cur
  return (cur, { uf with parent := par })

private def SpecUF.fieldChild (uf : SpecUF) (x origD slot : Nat) : Nat × SpecUF :=
  let (r, uf1) := uf.find x
  let key := (origD, slot)
  let cs := uf1.children.getD r []
  match cs.find? (·.1 == key) with
  | some (_, cid) => (cid, uf1)
  | none =>
    let (cid, uf2) := uf1.add
    let cs' := (key, cid) :: uf2.children.getD r []
    let children' := if r < uf2.children.size then uf2.children.set! r cs' else uf2.children
    (cid, { uf2 with children := children' })

private def SpecUF.union (uf0 : SpecUF) (a b : Nat) : Bool × SpecUF := Id.run do
  let mut uf := uf0
  let mut work : List (Nat × Nat) := [(a, b)]
  let mut anyChanged := false
  for _ in [0:uf0.parent.size * 4 + 1] do
    match work with
    | [] => break
    | (x, y) :: rest =>
      work := rest
      let (rx, uf1) := uf.find x
      let (ry, uf2) := uf1.find y
      uf := uf2
      if rx != ry then
        let (lo, hi) := if rx < ry then (rx, ry) else (ry, rx)
        if hi < uf.parent.size then
          anyChanged := true
          let merged := SigTag.join 10 (uf.tag.getD lo .bot) (uf.tag.getD hi .bot)
          let loCs := uf.children.getD lo []
          let hiCs := uf.children.getD hi []
          let mut nextLoCs := loCs
          for (key, hiChild) in hiCs do
            match nextLoCs.find? (·.1 == key) with
            | some (_, loChild) => work := (loChild, hiChild) :: work
            | none => nextLoCs := (key, hiChild) :: nextLoCs
          let parent' := uf.parent.set! hi lo
          let tag' := uf.tag.set! lo merged
          let children1 := uf.children.set! lo nextLoCs
          let children2 := children1.set! hi []
          uf := { parent := parent', tag := tag', children := children2 }
  return (anyChanged, uf)

private def SpecUF.seed (uf : SpecUF) (x : Nat) (t : SigTag) : SpecUF :=
  match t with
  | .bot => uf
  | _ =>
    let (r, uf1) := uf.find x
    if r < uf1.tag.size then
      let cur := uf1.tag.getD r .bot
      { uf1 with tag := uf1.tag.set! r (SigTag.join 10 cur t) }
    else uf1

private def SpecUF.seedDeep (uf : SpecUF) : Nat → Nat → SigTag → SpecUF
  | 0, _, _ => uf
  | _ + 1, _, .bot => uf
  | fuel + 1, x, t =>
    let uf1 := uf.seed x t
    match t with
    | .poly d fs => Id.run do
      let mut cur := uf1
      for (ft, slot) in fs.zipIdx do
        match ft with
        | .bot => ()
        | _ =>
          let (cid, cur1) := cur.fieldChild x d slot
          cur := cur1.seedDeep fuel cid ft
      return cur
    | _ => uf1

private def SpecUF.extractSig (m : MonoMeta) (uf : SpecUF) : Nat → Nat → SigTag
  | 0, _ => .any
  | fuel + 1, id =>
    let (r, _) := uf.find id
    match uf.tag.getD r .bot with
    | .poly d _ =>
      let ar := m.trackedArity.getD d 0
      let cs := uf.children.getD r []
      let fs := (List.range ar).map fun slot =>
        match cs.find? (·.1 == (d, slot)) with
        | some (_, cid) => uf.extractSig m fuel cid
        | none => .bot
      .poly d fs
    | t => t

private inductive OuterSlot where
  | var (f : FunId) (x : Var)
  | param (f : FunId) (idx : Nat)
  | ret (f : FunId)
  | jpParam (f : FunId) (j : JoinId) (idx : Nat)
  | monoField (origD : Nat) (ci : Nat) (fi : Nat)
  deriving BEq, Hashable, DecidableEq

private structure OuterFlow where
  uf : SpecUF := {}
  slots : Std.HashMap OuterSlot Nat := {}

private def OuterFlow.getOrAdd (st : OuterFlow) (k : OuterSlot) : Nat × OuterFlow :=
  match st.slots[k]? with
  | some id => (id, st)
  | none =>
    let (id, uf') := st.uf.add
    (id, { uf := uf', slots := st.slots.insert k id })

private def OuterFlow.unionKeys (st : OuterFlow) (k1 k2 : OuterSlot) : OuterFlow :=
  let (i1, st1) := st.getOrAdd k1
  let (i2, st2) := st1.getOrAdd k2
  { st2 with uf := (st2.uf.union i1 i2).2 }

private def OuterFlow.seedKey (st : OuterFlow) (k : OuterSlot) (t : SigTag) : OuterFlow :=
  let (i, st1) := st.getOrAdd k
  { st1 with uf := st1.uf.seed i t }

private def OuterFlow.seedArg (st : OuterFlow) (f : FunId) (k : OuterSlot) : Arg → OuterFlow
  | .var z => st.unionKeys k (.var f z)
  | .lit (.nat _) => st.seedKey k .natLit
  | .erased => st.seedKey k .irr
  | _ => st

private def OuterFlow.seedDeep (st : OuterFlow) (fuel : Nat) (k : OuterSlot) (t : SigTag) : OuterFlow :=
  match t with
  | .bot => st
  | _ =>
    let (id, st1) := st.getOrAdd k
    { st1 with uf := st1.uf.seedDeep fuel id t }

private def OuterFlow.unionFieldArg (st : OuterFlow) (f : FunId) (ownerVar : Var)
    (origD slot : Nat) (a : Arg) : OuterFlow :=
  let (oid, st1) := st.getOrAdd (.var f ownerVar)
  let (cid, uf1) := st1.uf.fieldChild oid origD slot
  let st2 : OuterFlow := { st1 with uf := uf1 }
  match a with
  | .var z =>
    let (zid, st3) := st2.getOrAdd (.var f z)
    { st3 with uf := (st3.uf.union cid zid).2 }
  | .lit (.nat _) => { st2 with uf := st2.uf.seed cid .natLit }
  | .erased => { st2 with uf := st2.uf.seed cid .irr }
  | _ => st2

mutual

private def collectDirectCalleesCode : Code → Std.HashSet FunId → Std.HashSet FunId
  | .bind _ (.call g _) k, acc => collectDirectCalleesCode k (acc.insert g)
  | .bind _ _ k, acc => collectDirectCalleesCode k acc
  | .jp _ _ _ b k, acc => collectDirectCalleesCode k (collectDirectCalleesCode b acc)
  | .case _ alts d, acc => collectDirectCalleesOpt d (collectDirectCalleesAlts alts acc)
  | .tcall g _, acc => acc.insert g
  | _, acc => acc

private def collectDirectCalleesAlts : List Alt → Std.HashSet FunId → Std.HashSet FunId
  | [], acc => acc
  | .mk _ b :: rest, acc => collectDirectCalleesAlts rest (collectDirectCalleesCode b acc)

private def collectDirectCalleesOpt : Option Code → Std.HashSet FunId → Std.HashSet FunId
  | none, acc => acc
  | some c, acc => collectDirectCalleesCode c acc

end

private def pruneReachableFuns (P : Program) (extraRoots : List FunId) : Program := Id.run do
  let roots := P.exports ++ extraRoots
  if roots.isEmpty then return P
  let mut visited : Std.HashSet FunId := {}
  let mut work : List FunId := []
  for r in roots do
    if (P.fun? r).isSome && !visited.contains r then
      visited := visited.insert r
      work := r :: work
  for _ in [0:P.size + 1] do
    match work with
    | [] => break
    | cur :: rest =>
      work := rest
      if let some fd := P.fun? cur then
        let cs := collectDirectCalleesCode fd.body {}
        for g in cs do
          if (P.fun? g).isSome && !visited.contains g then
            visited := visited.insert g
            work := g :: work
  let funs' := P.funs.toList.foldl (init := (.leaf : IxCC.Src.NatMap Fun)) fun acc (f, fd) =>
    if visited.contains f then acc.insert f fd else acc
  return { P with funs := funs' }

mutual

private def collectCallsCode :
    Code → Array Nat × Std.HashSet FunId → Array Nat × Std.HashSet FunId
  | .bind _ r k, acc =>
    let acc1 := match r with
      | .call g _ =>
        let (cnts, cs) := acc
        let cnts' := if g < cnts.size then cnts.set! g (cnts[g]! + 1) else cnts
        (cnts', cs.insert g)
      | _ => acc
    collectCallsCode k acc1
  | .jp _ _ _ b k, acc => collectCallsCode k (collectCallsCode b acc)
  | .case _ alts d, acc => collectCallsOpt d (collectCallsAlts alts acc)
  | .tcall g _, (cnts, cs) =>
    let cnts' := if g < cnts.size then cnts.set! g (cnts[g]! + 1) else cnts
    (cnts', cs.insert g)
  | _, acc => acc

private def collectCallsAlts :
    List Alt → Array Nat × Std.HashSet FunId → Array Nat × Std.HashSet FunId
  | [], acc => acc
  | .mk _ b :: rest, acc => collectCallsAlts rest (collectCallsCode b acc)

private def collectCallsOpt :
    Option Code → Array Nat × Std.HashSet FunId → Array Nat × Std.HashSet FunId
  | none, acc => acc
  | some c, acc => collectCallsCode c acc

end

mutual

private def outerFlowCode (P : Program) (m : MonoMeta) (excluded : Std.HashSet FunId)
    (f : FunId) : Code → OuterFlow → OuterFlow
  | .bind y r k, st0 =>
    let st1 := Id.run do
      let mut st := st0
      match r with
      | .arg a => st := st.seedArg f (.var f y) a
      | .call g as =>
        if !excluded.contains g then
          for (a, idx) in as.zipIdx do
            st := st.seedArg f (.param g idx) a
          st := st.unionKeys (.var f y) (.ret g)
      | .ctor c _ =>
        if let some (d, _) := m.ctorData? c.key then
          if m.pollutedData.contains d then
            st := st.seedKey (.var f y) (.poly d (List.replicate (m.trackedArity.getD d 0) .bot))
          else
            st := st.seedKey (.var f y) (.mono d)
        else if let some ind := m.ctorEnum? c.key then
          st := st.seedKey (.var f y) (.enumTag ind)
      | .proj z c _ =>
        if let some (d, _) := m.ctorData? c then
          if m.pollutedData.contains d then
            st := st.seedKey (.var f z) (.poly d (List.replicate (m.trackedArity.getD d 0) .bot))
          else
            st := st.seedKey (.var f z) (.mono d)
      | .prim op _ =>
        st := st.seedKey (.var f y) (primRetTag P m op)
      return st
    outerFlowCode P m excluded f k st1
  | .jp j ps _ b k, st0 =>
    let st1 := Id.run do
      let mut st := st0
      for (p, idx) in ps.zipIdx do
        st := st.unionKeys (.var f p) (.jpParam f j idx)
      return st
    outerFlowCode P m excluded f k (outerFlowCode P m excluded f b st1)
  | .jmp j as, st0 =>
    Id.run do
      let mut st := st0
      for (a, idx) in as.zipIdx do
        st := st.seedArg f (.jpParam f j idx) a
      return st
  | .case _ alts d, st0 =>
    outerFlowOpt P m excluded f d (outerFlowAlts P m excluded f alts st0)
  | .ret a, st0 => st0.seedArg f (.ret f) a
  | .tcall g as, st0 =>
    if excluded.contains g then st0
    else Id.run do
      let mut st := st0
      for (a, idx) in as.zipIdx do
        st := st.seedArg f (.param g idx) a
      st := st.unionKeys (.ret f) (.ret g)
      return st
  | _, st0 => st0

private def outerFlowAlts (P : Program) (m : MonoMeta) (excluded : Std.HashSet FunId)
    (f : FunId) : List Alt → OuterFlow → OuterFlow
  | [], st => st
  | .mk _ b :: rest, st =>
    outerFlowAlts P m excluded f rest (outerFlowCode P m excluded f b st)

private def outerFlowOpt (P : Program) (m : MonoMeta) (excluded : Std.HashSet FunId)
    (f : FunId) : Option Code → OuterFlow → OuterFlow
  | none, st => st
  | some c, st => outerFlowCode P m excluded f c st

end

mutual

private def outerFieldCode (m : MonoMeta) (f : FunId) : Code → OuterFlow → OuterFlow
  | .bind y r k, st0 =>
    let st1 := Id.run do
      let mut st := st0
      match r with
      | .ctor c as =>
        if let some (d, ci) := m.ctorData? c.key then
          if m.pollutedData.contains d then
            for (a, fi) in as.zipIdx do
              if m.selfRecFields.contains (d, ci, fi) then
                if let .var z := a then
                  st := st.unionKeys (.var f y) (.var f z)
              else if let some slot := m.fieldSlot[(d, ci, fi)]? then
                st := st.unionFieldArg f y d slot a
          else
            for (a, fi) in as.zipIdx do
              if !m.selfRecFields.contains (d, ci, fi) then
                st := st.seedArg f (.monoField d ci fi) a
      | .proj z c fi =>
        if let some (d, ci) := m.ctorData? c then
          if m.pollutedData.contains d then
            if m.selfRecFields.contains (d, ci, fi) then
              st := st.unionKeys (.var f y) (.var f z)
            else if let some slot := m.fieldSlot[(d, ci, fi)]? then
              st := st.unionFieldArg f z d slot (.var y)
          else if m.selfRecFields.contains (d, ci, fi) then
            st := st.seedKey (.var f y) (.mono d)
          else
            st := st.unionKeys (.var f y) (.monoField d ci fi)
      | _ => ()
      return st
    outerFieldCode m f k st1
  | .jp _ _ _ b k, st0 => outerFieldCode m f k (outerFieldCode m f b st0)
  | .case _ alts d, st0 => outerFieldOpt m f d (outerFieldAlts m f alts st0)
  | _, st0 => st0

private def outerFieldAlts (m : MonoMeta) (f : FunId) : List Alt → OuterFlow → OuterFlow
  | [], st => st
  | .mk _ b :: rest, st => outerFieldAlts m f rest (outerFieldCode m f b st)

private def outerFieldOpt (m : MonoMeta) (f : FunId) : Option Code → OuterFlow → OuterFlow
  | none, st => st
  | some c, st => outerFieldCode m f c st

end

private def extractOuterSig (m : MonoMeta) (st : OuterFlow) (fuel id : Nat) : SigTag :=
  st.uf.extractSig m fuel id

private def argSigFromMap (localSigs : Std.HashMap Var SigTag) : Arg → SigTag
  | .var x => localSigs.getD x .bot
  | .lit (.nat _) => .natLit
  | .erased => .irr
  | _ => .bot

/-! ### Intra-Function Normalization & Local `SigTag` Propagation for a Polymorphic Function -/

private inductive LocalSlot where
  | var (x : Var)
  | param (idx : Nat)
  | ret
  | jpParam (j : JoinId) (idx : Nat)
  deriving BEq, Hashable, DecidableEq

private structure LocalFlow where
  uf : SpecUF := {}
  slots : Std.HashMap LocalSlot Nat := {}

private def LocalFlow.getOrAdd (st : LocalFlow) (k : LocalSlot) : Nat × LocalFlow :=
  match st.slots[k]? with
  | some id => (id, st)
  | none =>
    let (id, uf') := st.uf.add
    (id, { uf := uf', slots := st.slots.insert k id })

private def LocalFlow.unionKeys (st : LocalFlow) (k1 k2 : LocalSlot) : LocalFlow :=
  let (i1, st1) := st.getOrAdd k1
  let (i2, st2) := st1.getOrAdd k2
  { st2 with uf := (st2.uf.union i1 i2).2 }

private def LocalFlow.seedKey (st : LocalFlow) (k : LocalSlot) (t : SigTag) : LocalFlow :=
  let (i, st1) := st.getOrAdd k
  { st1 with uf := st1.uf.seed i t }

private def LocalFlow.seedArg (st : LocalFlow) (k : LocalSlot) : Arg → LocalFlow
  | .var z => st.unionKeys k (.var z)
  | .lit (.nat _) => st.seedKey k .natLit
  | .erased => st.seedKey k .irr
  | _ => st

private def LocalFlow.seedDeep (st : LocalFlow) (fuel : Nat) (k : LocalSlot) (t : SigTag) : LocalFlow :=
  match t with
  | .bot => st
  | _ =>
    let (id, st1) := st.getOrAdd k
    { st1 with uf := st1.uf.seedDeep fuel id t }

private def LocalFlow.unionFieldArg (st : LocalFlow) (ownerVar : Var)
    (origD slot : Nat) (a : Arg) : LocalFlow :=
  let (oid, st1) := st.getOrAdd (.var ownerVar)
  let (cid, uf1) := st1.uf.fieldChild oid origD slot
  let st2 : LocalFlow := { st1 with uf := uf1 }
  match a with
  | .var z =>
    let (zid, st3) := st2.getOrAdd (.var z)
    { st3 with uf := (st3.uf.union cid zid).2 }
  | .lit (.nat _) => { st2 with uf := st2.uf.seed cid .natLit }
  | .erased => { st2 with uf := st2.uf.seed cid .irr }
  | _ => st2

mutual

private def localFlowCode (P : Program) (m : MonoMeta) (selfF : FunId) : Code → LocalFlow → LocalFlow
  | .bind y r k, st0 =>
    let st1 := Id.run do
      let mut st := st0
      match r with
      | .arg a => st := st.seedArg (.var y) a
      | .call g as =>
        if g == selfF then
          for (a, idx) in as.zipIdx do
            st := st.seedArg (.param idx) a
          st := st.unionKeys (.var y) .ret
        else
          st := st.seedKey (.var y) (m.shapeSeed (m.cert.fn g).ret)
      | .ctor c _ =>
        if let some (d, _) := m.ctorData? c.key then
          if m.pollutedData.contains d then
            st := st.seedKey (.var y) (.poly d (List.replicate (m.trackedArity.getD d 0) .bot))
          else
            st := st.seedKey (.var y) (.mono d)
        else if let some ind := m.ctorEnum? c.key then
          st := st.seedKey (.var y) (.enumTag ind)
      | .proj z c _ =>
        if let some (d, _) := m.ctorData? c then
          if m.pollutedData.contains d then
            st := st.seedKey (.var z) (.poly d (List.replicate (m.trackedArity.getD d 0) .bot))
          else
            st := st.seedKey (.var z) (.mono d)
      | .prim op _ => st := st.seedKey (.var y) (primRetTag P m op)
      return st
    localFlowCode P m selfF k st1
  | .jp j ps _ b k, st0 =>
    let st1 := Id.run do
      let mut st := st0
      for (p, idx) in ps.zipIdx do
        st := st.unionKeys (.var p) (.jpParam j idx)
      return st
    localFlowCode P m selfF k (localFlowCode P m selfF b st1)
  | .jmp j as, st0 =>
    Id.run do
      let mut st := st0
      for (a, idx) in as.zipIdx do
        st := st.seedArg (.jpParam j idx) a
      return st
  | .case _ alts d, st0 => localFlowOpt P m selfF d (localFlowAlts P m selfF alts st0)
  | .ret a, st0 => st0.seedArg .ret a
  | .tcall g as, st0 =>
    if g == selfF then Id.run do
      let mut st := st0
      for (a, idx) in as.zipIdx do
        st := st.seedArg (.param idx) a
      return st
    else st0.seedKey .ret (m.shapeSeed (m.cert.fn g).ret)
  | _, st0 => st0

private def localFlowAlts (P : Program) (m : MonoMeta) (selfF : FunId) : List Alt → LocalFlow → LocalFlow
  | [], st => st
  | .mk _ b :: rest, st => localFlowAlts P m selfF rest (localFlowCode P m selfF b st)

private def localFlowOpt (P : Program) (m : MonoMeta) (selfF : FunId) : Option Code → LocalFlow → LocalFlow
  | none, st => st
  | some c, st => localFlowCode P m selfF c st

end

private abbrev MonoFieldSigs := Std.HashMap (Nat × Nat × Nat) SigTag

mutual

private def localFieldCode (m : MonoMeta) (monoFields : MonoFieldSigs) :
    Code → LocalFlow → LocalFlow
  | .bind y r k, st0 =>
    let st1 := Id.run do
      let mut st := st0
      match r with
      | .ctor c as =>
        if let some (d, ci) := m.ctorData? c.key then
          if m.pollutedData.contains d then
            for (a, fi) in as.zipIdx do
              if m.selfRecFields.contains (d, ci, fi) then
                if let .var z := a then
                  st := st.unionKeys (.var y) (.var z)
              else if let some slot := m.fieldSlot[(d, ci, fi)]? then
                st := st.unionFieldArg y d slot a
      | .proj z c fi =>
        if let some (d, ci) := m.ctorData? c then
          if m.pollutedData.contains d then
            if m.selfRecFields.contains (d, ci, fi) then
              st := st.unionKeys (.var y) (.var z)
            else if let some slot := m.fieldSlot[(d, ci, fi)]? then
              st := st.unionFieldArg z d slot (.var y)
          else if m.selfRecFields.contains (d, ci, fi) then
            st := st.seedKey (.var y) (.mono d)
          else if let some ft := monoFields[(d, ci, fi)]? then
            st := st.seedDeep 10 (.var y) ft
      | _ => ()
      return st
    localFieldCode m monoFields k st1
  | .jp _ _ _ b k, st0 => localFieldCode m monoFields k (localFieldCode m monoFields b st0)
  | .case _ alts d, st0 => localFieldOpt m monoFields d (localFieldAlts m monoFields alts st0)
  | _, st0 => st0

private def localFieldAlts (m : MonoMeta) (monoFields : MonoFieldSigs) :
    List Alt → LocalFlow → LocalFlow
  | [], st => st
  | .mk _ b :: rest, st => localFieldAlts m monoFields rest (localFieldCode m monoFields b st)

private def localFieldOpt (m : MonoMeta) (monoFields : MonoFieldSigs) :
    Option Code → LocalFlow → LocalFlow
  | none, st => st
  | some c, st => localFieldCode m monoFields c st

end

private def extractLocalSig (m : MonoMeta) (st : LocalFlow) (fuel id : Nat) : SigTag :=
  st.uf.extractSig m fuel id

private abbrev RetCache := Std.HashMap (FunId × String) (Nat × SigTag)

private def extractLocalArgSig (m : MonoMeta) (st : LocalFlow) : Arg → SigTag
  | .var z => match st.slots[LocalSlot.var z]? with
    | some id => extractLocalSig m st 10 id
    | none => .bot
  | .lit (.nat _) => .natLit
  | .erased => .irr
  | _ => .bot

mutual

private def localCallPropCode (m : MonoMeta) (selfF : FunId)
    (onCallee : FunId → List SigTag → RetCache → SigTag × RetCache) :
    Code → LocalFlow × RetCache → LocalFlow × RetCache
  | .bind y r k, (st, cache) =>
    let (st1, cache1) := match r with
      | .call g as =>
        if g != selfF then
          let gArgSigs := as.map (extractLocalArgSig m st)
          let (retSig, cache') := onCallee g gArgSigs cache
          if retSig.isConcrete 12 then (st.seedDeep 10 (.var y) retSig, cache')
          else (st, cache')
        else (st, cache)
      | _ => (st, cache)
    localCallPropCode m selfF onCallee k (st1, cache1)
  | .jp _ _ _ b k, acc =>
    localCallPropCode m selfF onCallee k (localCallPropCode m selfF onCallee b acc)
  | .case _ alts d, acc =>
    localCallPropOpt m selfF onCallee d (localCallPropAlts m selfF onCallee alts acc)
  | .tcall g as, (st, cache) =>
    if g != selfF then
      let gArgSigs := as.map (extractLocalArgSig m st)
      let (retSig, cache') := onCallee g gArgSigs cache
      if retSig.isConcrete 12 then (st.seedDeep 10 .ret retSig, cache')
      else (st, cache')
    else (st, cache)
  | _, acc => acc

private def localCallPropAlts (m : MonoMeta) (selfF : FunId)
    (onCallee : FunId → List SigTag → RetCache → SigTag × RetCache) :
    List Alt → LocalFlow × RetCache → LocalFlow × RetCache
  | [], acc => acc
  | .mk _ b :: rest, acc =>
    localCallPropAlts m selfF onCallee rest (localCallPropCode m selfF onCallee b acc)

private def localCallPropOpt (m : MonoMeta) (selfF : FunId)
    (onCallee : FunId → List SigTag → RetCache → SigTag × RetCache) :
    Option Code → LocalFlow × RetCache → LocalFlow × RetCache
  | none, acc => acc
  | some c, acc => localCallPropCode m selfF onCallee c acc

end

private def initLocalFlow (P : Program) (m : MonoMeta) (monoFields : MonoFieldSigs)
    (f : FunId) (fd : Fun) (argSigs : List SigTag) : LocalFlow := Id.run do
  let mut st : LocalFlow := {}
  for ((p, _), idx) in fd.params.zipIdx do
    st := st.unionKeys (.var p) (.param idx)
  st := localFlowCode P m f fd.body st
  for (t, idx) in argSigs.zipIdx do
    st := st.seedDeep 10 (.param idx) t
  -- Field wiring with Steensgaard congruence closure propagates nested container tags cleanly.
  st := localFieldCode m monoFields fd.body st
  st := localFieldCode m monoFields fd.body st
  st := localFieldCode m monoFields fd.body st
  return st

private def finalizeLocalFlow (m : MonoMeta) (f : FunId) (fd : Fun)
    (st : LocalFlow) : List SigTag × Std.HashMap Var SigTag × SigTag := Id.run do
  let mut normSigs : List SigTag := []
  for idx in [0:fd.params.length] do
    let s := match st.slots[LocalSlot.param idx]? with
      | some id => extractLocalSig m st 10 id
      | none => .bot
    normSigs := normSigs ++ [s]
  let retSig := match st.slots[LocalSlot.ret]? with
    | some id => extractLocalSig m st 10 id
    | none => m.shapeSeed (m.cert.fn f).ret
  let mut varMap : Std.HashMap Var SigTag := {}
  for (slot, id) in st.slots.toList do
    if let .var x := slot then
      varMap := varMap.insert x (extractLocalSig m st 10 id)
  return (normSigs, varMap, retSig)

/-- Normalize call-site `argSigs` through `fd`'s intra-function variable/container flow
and bounded memoized polymorphic callee return propagation, returning
`(normalizedArgSigs, varSigMap, retSig, updatedRetCache)`.
Tracks `active` call keys to break mutual recursion cycles and caches `(depth, retSig)`
at every depth so repeated non-concrete calls never trigger exponential re-traversal. -/
private def analyzePolyCallRecAux (P : Program) (m : MonoMeta)
    (smallPoly : Std.HashSet FunId) (monoFields : MonoFieldSigs)
    (effRetSigs : Std.HashMap FunId SigTag) (active : Std.HashSet (FunId × String)) :
    Nat → FunId → Fun → List SigTag → RetCache →
      List SigTag × Std.HashMap Var SigTag × SigTag × RetCache
  | 0, f, fd, argSigs, cache0 =>
    let st := initLocalFlow P m monoFields f fd argSigs
    let (normSigs, varMap, retSig) := finalizeLocalFlow m f fd st
    (normSigs, varMap, retSig, cache0)
  | d + 1, f, fd, argSigs, cache0 =>
    let st0 := initLocalFlow P m monoFields f fd argSigs
    let onCallee (g : FunId) (gArgSigs : List SigTag) (c0 : RetCache) : SigTag × RetCache :=
      if smallPoly.contains g && gArgSigs.any (·.isConcrete 12) then
        match P.fun? g with
        | none => (.bot, c0)
        | some fdG =>
          let key := (g, SigTag.encodeList gArgSigs)
          if active.contains key then
            (effRetSigs.getD g (m.shapeSeed (m.cert.fn g).ret), c0)
          else
            match c0[key]? with
            | some (cd, cached) =>
              if cached.isConcrete 12 || decide (cd ≥ d) then
                (cached, c0)
              else
                let (_, _, rSig, c1) :=
                  analyzePolyCallRecAux P m smallPoly monoFields effRetSigs (active.insert key) d g fdG gArgSigs c0
                let bestSig := if rSig.isConcrete 12 then rSig else cached
                (bestSig, c1.insert key (max cd d, bestSig))
            | none =>
              let (_, _, rSig, c1) :=
                analyzePolyCallRecAux P m smallPoly monoFields effRetSigs (active.insert key) d g fdG gArgSigs c0
              (rSig, c1.insert key (d, rSig))
      else
        (effRetSigs.getD g (m.shapeSeed (m.cert.fn g).ret), c0)
    let (st1, c1) := localCallPropCode m f onCallee fd.body (st0, cache0)
    let st1' := localFieldCode m monoFields fd.body st1
    let (st2, c2) := localCallPropCode m f onCallee fd.body (st1', c1)
    let st2' := localFieldCode m monoFields fd.body st2
    let (st3, c3) := localCallPropCode m f onCallee fd.body (st2', c2)
    let st3' := localFieldCode m monoFields fd.body st3
    let (normSigs, varMap, retSig) := finalizeLocalFlow m f fd st3'
    (normSigs, varMap, retSig, c3)

private def analyzePolyCallRec (P : Program) (m : MonoMeta)
    (smallPoly : Std.HashSet FunId) (monoFields : MonoFieldSigs)
    (effRetSigs : Std.HashMap FunId SigTag)
    (depth : Nat) (f : FunId) (fd : Fun) (argSigs : List SigTag) (cache0 : RetCache) :
    List SigTag × Std.HashMap Var SigTag × SigTag × RetCache :=
  let key := (f, SigTag.encodeList argSigs)
  analyzePolyCallRecAux P m smallPoly monoFields effRetSigs (({} : Std.HashSet (FunId × String)).insert key)
    depth f fd argSigs cache0

/-- Whether `normSigs` concretizes at least one polymorphic/polluted parameter of `g`. -/
private def hasConcreteGain (m : MonoMeta) (g : FunId) (fd : Fun) (normSigs : List SigTag) : Bool :=
  let gsh := m.cert.fn g
  (fd.params.zip normSigs).any fun ((p, _), sig) =>
    isPollutedShape m.pollutedData (gsh.var p) && sig.isConcrete 12

/-! ### Collecting Distinct Call Signatures & Rewriting Bodies -/

private def buildOuterVarMaps (P : Program) (m : MonoMeta) (outer : OuterFlow) :
    Array (Std.HashMap Var SigTag) := Id.run do
  let mut byFun : Array (Std.HashMap Var SigTag) := Array.replicate P.size {}
  for (slot, id) in outer.slots.toList do
    if let .var f x := slot then
      if f < byFun.size then
        let sig := extractOuterSig m outer 10 id
        let mp := byFun[f]!
        byFun := byFun.set! f (mp.insert x sig)
  for (f, fd) in P.funList do
    if f < byFun.size then
      let mut mp := byFun[f]!
      for (p, _) in fd.params do
        if !mp.contains p then
          mp := mp.insert p (m.shapeSeed ((m.cert.fn f).var p))
      byFun := byFun.set! f mp
  return byFun

private def buildOuterRetSigs (P : Program) (m : MonoMeta) (excluded : Std.HashSet FunId)
    (outer : OuterFlow) : Std.HashMap FunId SigTag := Id.run do
  let mut rets : Std.HashMap FunId SigTag := {}
  for (f, _) in P.funList do
    if !excluded.contains f then
      if let some id := outer.slots[OuterSlot.ret f]? then
        let sig := extractOuterSig m outer 10 id
        if sig.isConcrete 12 then
          rets := rets.insert f sig
  return rets

private def buildMonoFieldSigs (m : MonoMeta) (outer : OuterFlow) : MonoFieldSigs := Id.run do
  let mut mp : MonoFieldSigs := {}
  for (slot, id) in outer.slots.toList do
    if let .monoField d ci fi := slot then
      let sig := extractOuterSig m outer 10 id
      if sig.isConcrete 12 then
        mp := mp.insert (d, ci, fi) sig
  return mp

private def mergeVarSigs (a b : Std.HashMap Var SigTag) : Std.HashMap Var SigTag :=
  b.fold (init := a) fun acc v tb =>
    if tb.isConcrete 12 then
      match acc[v]? with
      | some ta =>
        if ta.isConcrete 12 then acc.insert v (SigTag.join 10 ta tb)
        else acc.insert v tb
      | none => acc.insert v tb
    else acc

private def stepLocalSigRhs (P : Program) (m : MonoMeta) (monoFields : MonoFieldSigs)
    (ls : Std.HashMap Var SigTag) (y : Var) : Rhs → Std.HashMap Var SigTag
  | .arg a =>
    let t := argSigFromMap ls a
    if t.isConcrete 12 then ls.insert y (SigTag.join 10 (ls.getD y .bot) t) else ls
  | .ctor c as =>
    match m.ctorData? c.key with
    | some (d, ci) =>
      if m.pollutedData.contains d then
        let ar := m.trackedArity.getD d 0
        let initFs := List.replicate ar SigTag.bot
        let fs := (as.zipIdx).foldl (init := initFs) fun acc (a, fi) =>
          match m.fieldSlot[(d, ci, fi)]? with
          | some slot =>
            if slot < acc.length then
              acc.set slot (SigTag.join 10 (acc.getD slot .bot) (argSigFromMap ls a))
            else acc
          | none => acc
        ls.insert y (SigTag.join 10 (ls.getD y .bot) (.poly d fs))
      else ls.insert y (.mono d)
    | none =>
      match m.ctorEnum? c.key with
      | some ind => ls.insert y (.enumTag ind)
      | none => ls
  | .proj z c fi =>
    match m.ctorData? c with
    | some (d, ci) =>
      if m.pollutedData.contains d then
        if m.selfRecFields.contains (d, ci, fi) then
          let zt := ls.getD z .bot
          if zt.isConcrete 12 then ls.insert y (SigTag.join 10 (ls.getD y .bot) zt) else ls
        else
          match m.fieldSlot[(d, ci, fi)]?, ls.getD z .bot with
          | some slot, .poly d' fs =>
            if d' == d then
              let ft := fs.getD slot .bot
              if ft.isConcrete 12 then ls.insert y (SigTag.join 10 (ls.getD y .bot) ft) else ls
            else ls
          | _, _ => ls
      else if m.selfRecFields.contains (d, ci, fi) then
        ls.insert y (SigTag.join 10 (ls.getD y .bot) (.mono d))
      else
        match monoFields[(d, ci, fi)]? with
        | some ft =>
          if ft.isConcrete 12 then ls.insert y (SigTag.join 10 (ls.getD y .bot) ft) else ls
        | none => ls
    | none => ls
  | .prim op _ =>
    let t := primRetTag P m op
    if t.isConcrete 12 then ls.insert y (SigTag.join 10 (ls.getD y .bot) t) else ls
  | .call _ _ => ls

private structure ScanAcc where
  sigMap : Std.HashMap FunId (Std.HashMap String (List SigTag)) := {}
  outerSeeds : Array (FunId × Option Var × SigTag) := #[]
  retCache : RetCache := {}
  normCache : Std.HashMap (FunId × String) (List SigTag × SigTag) := {}

private def ScanAcc.recordSig (acc : ScanAcc) (g : FunId) (normSigs : List SigTag) : ScanAcc :=
  let key := SigTag.encodeList normSigs
  let cur := acc.sigMap.getD g {}
  if cur.contains key then acc
  else { acc with sigMap := acc.sigMap.insert g (cur.insert key normSigs) }

private def analyzeCallCached (P : Program) (m : MonoMeta) (smallPoly : Std.HashSet FunId)
    (monoFields : MonoFieldSigs) (effRetSigs : Std.HashMap FunId SigTag) (g : FunId) (fdG : Fun)
    (argSigs : List SigTag) (acc : ScanAcc) : List SigTag × SigTag × ScanAcc :=
  let key := (g, SigTag.encodeList argSigs)
  match acc.normCache[key]? with
  | some (ns, rs) => (ns, rs, acc)
  | none =>
    let (ns, _, rs0, rc') :=
      analyzePolyCallRec P m smallPoly monoFields effRetSigs 8 g fdG argSigs acc.retCache
    let rs := if rs0.isConcrete 12 then rs0 else effRetSigs.getD g rs0
    (ns, rs, { acc with retCache := rc', normCache := acc.normCache.insert key (ns, rs) })

mutual

private def scanCallSigsCode (P : Program) (m : MonoMeta) (smallPoly excluded : Std.HashSet FunId)
    (monoFields : MonoFieldSigs) (effRetSigs : Std.HashMap FunId SigTag)
    (curF : FunId) (isCurExcluded : Bool)
    (ls : Std.HashMap Var SigTag) : Code → ScanAcc → ScanAcc
  | .bind y r k, acc =>
    let (acc1, ls1) := match r with
      | .call g as =>
        if excluded.contains g then
          match P.fun? g with
          | some fdG =>
            let argSigs := as.map (argSigFromMap ls)
            let (normSigs, retSig, accA) :=
              analyzeCallCached P m smallPoly monoFields effRetSigs g fdG argSigs acc
            let accB := if hasConcreteGain m g fdG normSigs then accA.recordSig g normSigs else accA
            let accC :=
              if !isCurExcluded && retSig.isConcrete 12 then
                { accB with outerSeeds := accB.outerSeeds.push (curF, some y, retSig) }
              else accB
            let ls' :=
              if retSig.isConcrete 12 then ls.insert y (SigTag.join 10 (ls.getD y .bot) retSig)
              else ls
            (accC, ls')
          | none => (acc, ls)
        else
          let retSig := effRetSigs.getD g (m.shapeSeed (m.cert.fn g).ret)
          let ls' :=
            if retSig.isConcrete 12 then ls.insert y (SigTag.join 10 (ls.getD y .bot) retSig)
            else ls
          (acc, ls')
      | _ => (acc, stepLocalSigRhs P m monoFields ls y r)
    scanCallSigsCode P m smallPoly excluded monoFields effRetSigs curF isCurExcluded ls1 k acc1
  | .jp _ _ _ b k, acc =>
    scanCallSigsCode P m smallPoly excluded monoFields effRetSigs curF isCurExcluded ls k
      (scanCallSigsCode P m smallPoly excluded monoFields effRetSigs curF isCurExcluded ls b acc)
  | .case _ alts d, acc =>
    scanCallSigsOpt P m smallPoly excluded monoFields effRetSigs curF isCurExcluded ls d
      (scanCallSigsAlts P m smallPoly excluded monoFields effRetSigs curF isCurExcluded ls alts acc)
  | .tcall g as, acc =>
    if excluded.contains g then
      match P.fun? g with
      | some fdG =>
        let argSigs := as.map (argSigFromMap ls)
        let (normSigs, retSig, accA) :=
          analyzeCallCached P m smallPoly monoFields effRetSigs g fdG argSigs acc
        let accB := if hasConcreteGain m g fdG normSigs then accA.recordSig g normSigs else accA
        if !isCurExcluded && retSig.isConcrete 12 then
          { accB with outerSeeds := accB.outerSeeds.push (curF, none, retSig) }
        else accB
      | none => acc
    else acc
  | _, acc => acc

private def scanCallSigsAlts (P : Program) (m : MonoMeta) (smallPoly excluded : Std.HashSet FunId)
    (monoFields : MonoFieldSigs) (effRetSigs : Std.HashMap FunId SigTag)
    (curF : FunId) (isCurExcluded : Bool)
    (ls : Std.HashMap Var SigTag) : List Alt → ScanAcc → ScanAcc
  | [], acc => acc
  | .mk _ b :: rest, acc =>
    scanCallSigsAlts P m smallPoly excluded monoFields effRetSigs curF isCurExcluded ls rest
      (scanCallSigsCode P m smallPoly excluded monoFields effRetSigs curF isCurExcluded ls b acc)

private def scanCallSigsOpt (P : Program) (m : MonoMeta) (smallPoly excluded : Std.HashSet FunId)
    (monoFields : MonoFieldSigs) (effRetSigs : Std.HashMap FunId SigTag)
    (curF : FunId) (isCurExcluded : Bool)
    (ls : Std.HashMap Var SigTag) : Option Code → ScanAcc → ScanAcc
  | none, acc => acc
  | some c, acc =>
    scanCallSigsCode P m smallPoly excluded monoFields effRetSigs curF isCurExcluded ls c acc

end

private structure SpecState where
  funs : IxCC.Src.NatMap Fun
  origOf : Array FunId
  nextFid : Nat
  clones : Nat := 0
  cloneCache : Std.HashMap (FunId × String) FunId := {}
  cloneRetSig : Std.HashMap FunId SigTag := {}
  retCache : RetCache := {}

mutual

private def rewriteCode (P : Program) (m : MonoMeta) (allTargets : Std.HashSet FunId)
    (monoFields : MonoFieldSigs) (effRetSigs : Std.HashMap FunId SigTag)
    (onCall : FunId → List SigTag → SpecState → FunId × SigTag × SpecState)
    (ls : Std.HashMap Var SigTag) :
    Code → SpecState → Code × SpecState
  | .bind y r k, st =>
    match r with
    | .call g as =>
      if allTargets.contains g then
        let argSigs := as.map (argSigFromMap ls)
        let (g', retSig, st1) := onCall g argSigs st
        let ls1 := if retSig.isConcrete 12 then ls.insert y (SigTag.join 10 (ls.getD y .bot) retSig) else ls
        let (k', st2) := rewriteCode P m allTargets monoFields effRetSigs onCall ls1 k st1
        (.bind y (.call g' as) k', st2)
      else
        let retSig := effRetSigs.getD g (m.shapeSeed (m.cert.fn g).ret)
        let ls1 := if retSig.isConcrete 12 then ls.insert y (SigTag.join 10 (ls.getD y .bot) retSig) else ls
        let (k', st1) := rewriteCode P m allTargets monoFields effRetSigs onCall ls1 k st
        (.bind y r k', st1)
    | _ =>
      let ls1 := stepLocalSigRhs P m monoFields ls y r
      let (k', st1) := rewriteCode P m allTargets monoFields effRetSigs onCall ls1 k st
      (.bind y r k', st1)
  | .jp j ps isRec b k, st =>
    let (b', st1) := rewriteCode P m allTargets monoFields effRetSigs onCall ls b st
    let (k', st2) := rewriteCode P m allTargets monoFields effRetSigs onCall ls k st1
    (.jp j ps isRec b' k', st2)
  | .case x alts d, st =>
    let (alts', st1) := rewriteAlts P m allTargets monoFields effRetSigs onCall ls alts st
    let (d', st2) := rewriteOpt P m allTargets monoFields effRetSigs onCall ls d st1
    (.case x alts' d', st2)
  | .tcall g as, st =>
    if allTargets.contains g then
      let argSigs := as.map (argSigFromMap ls)
      let (g', _, st1) := onCall g argSigs st
      (.tcall g' as, st1)
    else (.tcall g as, st)
  | c, st => (c, st)

private def rewriteAlts (P : Program) (m : MonoMeta) (allTargets : Std.HashSet FunId)
    (monoFields : MonoFieldSigs) (effRetSigs : Std.HashMap FunId SigTag)
    (onCall : FunId → List SigTag → SpecState → FunId × SigTag × SpecState)
    (ls : Std.HashMap Var SigTag) :
    List Alt → SpecState → List Alt × SpecState
  | [], st => ([], st)
  | .mk k b :: rest, st =>
    let (b', st1) := rewriteCode P m allTargets monoFields effRetSigs onCall ls b st
    let (rest', st2) := rewriteAlts P m allTargets monoFields effRetSigs onCall ls rest st1
    (.mk k b' :: rest', st2)

private def rewriteOpt (P : Program) (m : MonoMeta) (allTargets : Std.HashSet FunId)
    (monoFields : MonoFieldSigs) (effRetSigs : Std.HashMap FunId SigTag)
    (onCall : FunId → List SigTag → SpecState → FunId × SigTag × SpecState)
    (ls : Std.HashMap Var SigTag) :
    Option Code → SpecState → Option Code × SpecState
  | none, st => (none, st)
  | some c, st =>
    let (c', st1) := rewriteCode P m allTargets monoFields effRetSigs onCall ls c st
    (some c', st1)

end

private def specializeCall (P : Program) (m : MonoMeta)
    (smallPoly polyTargets polyProducers allTargets : Std.HashSet FunId)
    (monoFields : MonoFieldSigs) (effRetSigs : Std.HashMap FunId SigTag) (maxClones : Nat) :
    Nat → Option (FunId × FunId) → FunId → List SigTag → SpecState → FunId × SigTag × SpecState
  | 0, curSelf?, g, argSigs, st =>
    let fallback := effRetSigs.getD g (m.shapeSeed (m.cert.fn g).ret)
    match curSelf? with
    | some (orig, cfid) =>
      if g == orig then (cfid, st.cloneRetSig.getD cfid fallback, st)
      else if polyTargets.contains g then
        match P.fun? g with
        | some fdG =>
          let (normSigs, _, retSig, rc') :=
            analyzePolyCallRec P m smallPoly monoFields effRetSigs 8 g fdG argSigs st.retCache
          let st0 := { st with retCache := rc' }
          match st0.cloneCache[(g, SigTag.encodeList normSigs)]? with
          | some cfid' => (cfid', st0.cloneRetSig.getD cfid' retSig, st0)
          | none => (g, retSig, st0)
        | none => (g, fallback, st)
      else (g, fallback, st)
    | none =>
      if polyTargets.contains g then
        match P.fun? g with
        | some fdG =>
          let (normSigs, _, retSig, rc') :=
            analyzePolyCallRec P m smallPoly monoFields effRetSigs 8 g fdG argSigs st.retCache
          let st0 := { st with retCache := rc' }
          match st0.cloneCache[(g, SigTag.encodeList normSigs)]? with
          | some cfid' => (cfid', st0.cloneRetSig.getD cfid' retSig, st0)
          | none => (g, retSig, st0)
        | none => (g, fallback, st)
      else (g, fallback, st)
  | depth + 1, curSelf?, g, argSigs, st =>
    if polyProducers.contains g then
      match P.fun? g with
      | none => (g, .bot, st)
      | some fdG =>
        let retSig := effRetSigs.getD g (m.shapeSeed (m.cert.fn g).ret)
        if st.clones ≥ maxClones then (g, retSig, st)
        else
          let cfid := st.nextFid
          let st1 : SpecState := {
            funs := st.funs
            origOf := st.origOf.push g
            nextFid := cfid + 1
            clones := st.clones + 1
            cloneCache := st.cloneCache
            cloneRetSig := st.cloneRetSig.insert cfid retSig
            retCache := st.retCache
          }
          let (clonedBody, st2) :=
            rewriteCode P m allTargets monoFields effRetSigs
              (specializeCall P m smallPoly polyTargets polyProducers allTargets monoFields effRetSigs maxClones depth none)
              {} fdG.body st1
          let clonedFun : Fun := { fdG with key := .spec fdG.key [], body := clonedBody }
          (cfid, retSig, { st2 with funs := st2.funs.insert cfid clonedFun })
    else if !polyTargets.contains g then
      (g, effRetSigs.getD g (m.shapeSeed (m.cert.fn g).ret), st)
    else match P.fun? g with
    | none => (g, .bot, st)
    | some fdG =>
      let (normSigs, bodySigs, retSig, rc') :=
        analyzePolyCallRec P m smallPoly monoFields effRetSigs 8 g fdG argSigs st.retCache
      let st0 := { st with retCache := rc' }
      if !hasConcreteGain m g fdG normSigs then
        match curSelf? with
        | some (orig, cfid) =>
          if g == orig then (cfid, st0.cloneRetSig.getD cfid retSig, st0)
          else (g, retSig, st0)
        | none => (g, retSig, st0)
      else
        let key := (g, SigTag.encodeList normSigs)
        match st0.cloneCache[key]? with
        | some cfid => (cfid, st0.cloneRetSig.getD cfid retSig, st0)
        | none =>
          if st0.clones ≥ maxClones then (g, retSig, st0)
          else
            let cfid := st0.nextFid
            let st1 : SpecState := {
              funs := st0.funs
              origOf := st0.origOf.push g
              nextFid := cfid + 1
              clones := st0.clones + 1
              cloneCache := st0.cloneCache.insert key cfid
              cloneRetSig := st0.cloneRetSig.insert cfid retSig
              retCache := st0.retCache
            }
            let (clonedBody, st2) :=
              rewriteCode P m allTargets monoFields effRetSigs
                (specializeCall P m smallPoly polyTargets polyProducers allTargets monoFields effRetSigs maxClones depth (some (g, cfid)))
                bodySigs fdG.body st1
            let clonedFun : Fun := { fdG with key := .spec fdG.key [], body := clonedBody }
            (cfid, retSig, { st2 with funs := st2.funs.insert cfid clonedFun })

/-- Interprocedural constant-nullary-constructor propagation: replaces unreachable `.case`
arms (such as unused `Mode.meta`/`Mode.source` branches when every reachable caller passes
`Mode.anon`, even when content-addressing shares the enum ID with `Ordering`/`WDefSafety`)
with `.trap`, then prunes newly unreachable functions before shape inference and specialization. -/
private def trapConstCtorCaseArms (P : Program) (protectedFuns : Std.HashSet FunId)
    (extraRoots : List FunId) : Program × Nat := Id.run do
  let roots := P.exports ++ extraRoots
  if roots.isEmpty then return (P, 0)
  let mut rootSet : Std.HashSet FunId := {}
  for r in roots do
    rootSet := rootSet.insert r
  let isOpaqueIntrinsic (f : FunId) : Bool :=
    protectedFuns.contains f && !rootSet.contains f
  let mut reachable : Array Bool := Array.replicate P.size false
  let mut params : Array (Array CtorConst) := Array.replicate P.size #[]
  let mut rets : Array CtorConst := Array.replicate P.size .bot
  for (f, fd) in P.funList do
    if f < P.size then
      let isRoot := rootSet.contains f
      let initP := if isRoot then CtorConst.top else CtorConst.bot
      params := params.set! f (Array.replicate fd.params.length initP)
      if isRoot then
        reachable := reachable.set! f true
      if protectedFuns.contains f then
        rets := rets.set! f .top
  let mut st : ConstPropSt := {
    reachable
    params
    rets
    vars := Array.replicate P.size {}
    jps := Array.replicate P.size {}
    changed := false
  }
  for _ in [0:64] do
    st := { st with changed := false }
    for (f, fd) in P.funList do
      if st.reachable.getD f false && !isOpaqueIntrinsic f then
        let fParams := st.params.getD f #[]
        for ((p, _), idx) in fd.params.zipIdx do
          st := st.joinVar f p (fParams.getD idx .bot)
        st := stepConstCode P f fd.body st
    if !st.changed then break
  let mut totalTrapped := 0
  let mut funs' : IxCC.Src.NatMap Fun := .leaf
  for (f, fd) in P.funList do
    if st.reachable.getD f false && !isOpaqueIntrinsic f then
      let vmap := st.vars.getD f {}
      let (body', n) := rewriteConstCode vmap fd.body
      totalTrapped := totalTrapped + n
      funs' := funs'.insert f { fd with body := body' }
    else
      funs' := funs'.insert f fd
  if totalTrapped == 0 then return (P, 0)
  let PPruned := pruneReachableFuns { P with funs := funs' } extraRoots
  return (PPruned, totalTrapped)

/-- Run constant-constructor dead-arm trapping and polyvariant function specialization on `P`
(trapping unreachable `.case` arms of constant nullary constructors, cloning type-polymorphic
container helpers called at ≥ 2 distinct concrete container signatures, cloning small
non-recursive polymorphic empty-container producers per call site, and pruning uncalled
originals unreachable from `P.exports ++ extraRoots`), validated fail-closed by `checkCloneProgram`.
Returns `(P', origOf, clonesAdded)`. -/
def runPolyFunSpecialize (P : Program) (cfg : IxCC.Fir.ShapeInfer.Config)
    (protectedFuns : Std.HashSet FunId := {})
    (maxPolyFnSize : Nat := 4000)
    (maxClones : Nat := 1024)
    (isPolyInd : IxCC.Src.CId → Bool := fun _ => true)
    (srcSelfRecFields : IxCC.Src.CId → Nat → List Nat := fun _ _ => [])
    (isPolyFun : IxCC.Key.GKey → Bool := fun _ => true)
    (extraRoots : List FunId := []) :
    Program × Array FunId × Nat := Id.run do
  let idMap := Array.range P.size
  let (PWork, trappedArms) := trapConstCtorCaseArms P protectedFuns extraRoots
  let baseRes : Program × Array FunId × Nat :=
    if decide (trappedArms > 0) && checkCloneProgram P PWork idMap then (PWork, idMap, 0)
    else (P, idMap, 0)
  let PBase := baseRes.1
  let (monoCert, _) := IxCC.Fir.ShapeInfer.run PBase cfg
  let m := buildMonoMeta cfg isPolyInd srcSelfRecFields monoCert
  if m.pollutedData.isEmpty then
    return baseRes
  -- Collect call-site counts, direct callee sets, and self-recursion flags across `PBase`.
  let mut callCounts : Array Nat := Array.replicate PBase.size 0
  let mut calleeSets : Array (Std.HashSet FunId) := Array.replicate PBase.size {}
  let mut selfRecFuns : Std.HashSet FunId := {}
  for (f, fd) in PBase.funList do
    let (cnts', csAll) := collectCallsCode fd.body (callCounts, {})
    callCounts := cnts'
    if csAll.contains f then
      selfRecFuns := selfRecFuns.insert f
    if f < calleeSets.size then
      calleeSets := calleeSets.set! f (csAll.erase f)
  -- Identify unprotected type-polymorphic functions with polluted params or return shapes.
  let mut smallPoly : Std.HashSet FunId := {}
  for (f, fd) in PBase.funList do
    if isPolyFun fd.key && !protectedFuns.contains f && decide (fd.body.size ≤ maxPolyFnSize) then
      let fsh := monoCert.fn f
      let hasPolluted :=
        isPollutedShape m.pollutedData fsh.ret ||
        fd.params.any fun (p, _) => isPollutedShape m.pollutedData (fsh.var p)
      if hasPolluted then
        smallPoly := smallPoly.insert f
  if smallPoly.isEmpty then
    return baseRes
  -- Exclude multi-caller polymorphic functions (and their polymorphic helpers) from
  -- the outer Steensgaard UF so distinct callers' container types do not merge.
  let mut excluded : Std.HashSet FunId := {}
  for f in smallPoly do
    if callCounts.getD f 0 ≥ 2 then
      excluded := excluded.insert f
  for _ in [0:8] do
    let mut added : List FunId := []
    for f in excluded do
      for g in calleeSets.getD f {} do
        if smallPoly.contains g && !excluded.contains g then
          added := g :: added
    if added.isEmpty then break
    for g in added do
      excluded := excluded.insert g
  if excluded.isEmpty then
    return baseRes
  -- Run outer Steensgaard UF excluding edges into `excluded`, wiring both polluted
  -- container slots (via congruence closure) AND monomorphic struct fields.
  let mut outer : OuterFlow := {}
  for (f, fd) in PBase.funList do
    for ((p, _), idx) in fd.params.zipIdx do
      outer := outer.unionKeys (.var f p) (.param f idx)
    outer := outerFlowCode PBase m excluded f fd.body outer
  for _ in [0:6] do
    for (f, fd) in PBase.funList do
      outer := outerFieldCode m f fd.body outer
  -- Iterative forward propagation: propagate polymorphic return tags into `outer` and
  -- single-signature monomorphic `excluded` helpers (without merging multi-signature ones)
  -- so multi-hop container pipelines receive exact concrete container signatures.
  let mut outerByFun := buildOuterVarMaps PBase m outer
  let mut outerRetSigs := buildOuterRetSigs PBase m excluded outer
  let mut monoFields := buildMonoFieldSigs m outer
  let mut monoExcBody : Std.HashMap FunId (Std.HashMap Var SigTag) := {}
  let mut monoExcRet : Std.HashMap FunId SigTag := {}
  let mut sigMap : Std.HashMap FunId (Std.HashMap String (List SigTag)) := {}
  let mut effRetSigs : Std.HashMap FunId SigTag := outerRetSigs
  for _ in [0:6] do
    effRetSigs := monoExcRet.fold (init := outerRetSigs) fun acc g sig =>
      if sig.isConcrete 12 then acc.insert g sig else acc
    let mut scanAcc : ScanAcc := {}
    for (f, fd) in PBase.funList do
      let isExc := excluded.contains f
      let baseLs := outerByFun.getD f {}
      let ls :=
        if isExc then
          match monoExcBody[f]? with
          | some mb => mergeVarSigs baseLs mb
          | none => baseLs
        else baseLs
      scanAcc :=
        scanCallSigsCode PBase m smallPoly excluded monoFields effRetSigs f isExc ls fd.body scanAcc
    sigMap := scanAcc.sigMap
    if !scanAcc.outerSeeds.isEmpty then
      for (f, y?, sig) in scanAcc.outerSeeds do
        match y? with
        | some y => outer := outer.seedDeep 10 (.var f y) sig
        | none => outer := outer.seedDeep 10 (.ret f) sig
      for _ in [0:4] do
        for (f, fd) in PBase.funList do
          outer := outerFieldCode m f fd.body outer
      outerByFun := buildOuterVarMaps PBase m outer
      outerRetSigs := buildOuterRetSigs PBase m excluded outer
      monoFields := buildMonoFieldSigs m outer
    let mut nextMonoBody : Std.HashMap FunId (Std.HashMap Var SigTag) := {}
    let mut nextMonoRet : Std.HashMap FunId SigTag := {}
    let mut rc := scanAcc.retCache
    for (g, mp) in sigMap.toList do
      if mp.size == 1 then
        if let some (_, onlySigs) := mp.toList.head? then
          if let some fdG := PBase.fun? g then
            let (_, bodySigs, retSig, rc') :=
              analyzePolyCallRec PBase m smallPoly monoFields effRetSigs 8 g fdG onlySigs rc
            rc := rc'
            nextMonoBody := nextMonoBody.insert g bodySigs
            if retSig.isConcrete 12 then
              nextMonoRet := nextMonoRet.insert g retSig
    monoExcBody := nextMonoBody
    monoExcRet := nextMonoRet
  effRetSigs := monoExcRet.fold (init := outerRetSigs) fun acc g sig =>
    if sig.isConcrete 12 then acc.insert g sig else acc
  -- Identify small non-recursive polymorphic empty-container producers (type-polymorphic,
  -- 0 polluted params, polluted return whose abstract return sig has no concrete payload,
  -- e.g. `KeyTrie.empty`, `IdTrie.empty`, `KeyNode.empty`, `RoleTrie.empty`, `AddrTrie.empty`).
  let isProducerCand (f : FunId) (fd : Fun) : Bool :=
    let fsh := monoCert.fn f
    if isPolyFun fd.key && !protectedFuns.contains f && decide (fd.body.size ≤ 128) &&
       !selfRecFuns.contains f && isPollutedShape m.pollutedData fsh.ret &&
       fd.params.all (fun (p, _) => !isPollutedShape m.pollutedData (fsh.var p)) then
      let (_, _, rSig, _) :=
        analyzePolyCallRec PBase m smallPoly monoFields effRetSigs 4 f fd [] {}
      !rSig.isConcrete 12
    else false
  -- Collect base polymorphic producers (called 2..64 times) and polymorphic targets
  -- (receiving ≥ 2 distinct concrete signatures, plus transitive polymorphic helpers).
  let mut polyProducers : Std.HashSet FunId := {}
  for (f, fd) in PBase.funList do
    let cnt := callCounts.getD f 0
    if isProducerCand f fd && decide (cnt ≥ 2) && decide (cnt ≤ 64) then
      polyProducers := polyProducers.insert f
  let mut polyTargets : Std.HashSet FunId := {}
  for (g, mp) in sigMap.toList do
    if decide (mp.size ≥ 2) && !polyProducers.contains g then
      polyTargets := polyTargets.insert g
  for _ in [0:8] do
    let mut added : List FunId := []
    for f in polyTargets do
      for g in calleeSets.getD f {} do
        if excluded.contains g && !polyTargets.contains g && !polyProducers.contains g then
          if let some fdG := PBase.fun? g then
            if !isProducerCand g fdG then
              added := g :: added
    if added.isEmpty then break
    for g in added do
      polyTargets := polyTargets.insert g
  -- Transitive producer closure: include any small empty-container producer called by a
  -- `polyTarget` or `polyProducer` (e.g. `IdTrie.empty` called only from `KeyTrie.empty`).
  for _ in [0:6] do
    let mut added : List FunId := []
    for f in polyTargets do
      for g in calleeSets.getD f {} do
        if !polyProducers.contains g && !polyTargets.contains g then
          if let some fdG := PBase.fun? g then
            if isProducerCand g fdG then
              added := g :: added
    for f in polyProducers do
      for g in calleeSets.getD f {} do
        if !polyProducers.contains g && !polyTargets.contains g then
          if let some fdG := PBase.fun? g then
            if isProducerCand g fdG then
              added := g :: added
    if added.isEmpty then break
    for g in added do
      polyProducers := polyProducers.insert g
  let allTargets := polyProducers.fold (init := polyTargets) fun acc g => acc.insert g
  if allTargets.isEmpty then
    return baseRes
  -- Rewrite all non-target functions, cloning specialized targets & per-site producers on demand.
  let mut st : SpecState := {
    funs := PBase.funs
    origOf := idMap
    nextFid := PBase.size
  }
  let onCall :=
    specializeCall PBase m smallPoly polyTargets polyProducers allTargets monoFields effRetSigs maxClones 16 none
  for (f, fd) in PBase.funList do
    if !allTargets.contains f then
      let baseLs := outerByFun.getD f {}
      let ls :=
        if excluded.contains f then
          match monoExcBody[f]? with
          | some mb => mergeVarSigs baseLs mb
          | none => baseLs
        else baseLs
      let (body', st') := rewriteCode PBase m allTargets monoFields effRetSigs onCall ls fd.body st
      st := { st' with funs := st'.funs.insert f { fd with body := body' } }
  if st.clones == 0 then
    return baseRes
  let P' : Program := { PBase with funs := st.funs, size := st.nextFid }
  let PPruned := pruneReachableFuns P' extraRoots
  if checkCloneProgram P PPruned st.origOf then
    return (PPruned, st.origOf, st.clones)
  else if checkCloneProgram P P' st.origOf then
    return (P', st.origOf, st.clones)
  else
    return baseRes

end IxCC.AiurBackend.PolyFunSpecialize
