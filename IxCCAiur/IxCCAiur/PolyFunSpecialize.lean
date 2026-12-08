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
* **Exact backward soundness (`evalCall_polyFunSpecialize`)**:
  `checkCloneProgram P P' origOf = true → origOf[f']? = some f → evalCall P' k f' vs = .ok v → evalCall P k f vs = .ok v`
  at the exact same clock `k` and exact same value `v`.
* **Strict cloning certificate & bidirectional forward simulation (`checkCloneProgramExact`,
  `evalCall_polyFunSpecialize_fwd`, `evalCall_polyFunSpecialize_export_iff`)**:
  replaces the `| _, .trap => true` catch-all with `| .trap, .trap => true` and verifies
  export presence and closed call targets in `P'`, proving
  `evalCall P' k e vs = .ok v ↔ evalCall P k e vs = .ok v` on all exports `e ∈ P.exports`.
* **Certified constant-constructor dead-arm trapping (`ConstCtorSummary`,
  `checkConstCtorSummary`, `checkTrapDeadArmsProgram`, `evalCall_trapDeadArms_fwd`,
  `evalCall_trapDeadArms_bwd`, `evalCall_trapDeadArms_export_iff`)**:
  certifies post-fixpoint parameter constructor summaries and proves bidirectional
  operational equivalence when provably unreachable `case` arms are replaced by `.trap`.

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

/-! ## 2b. Strict Cloning Checker (`checkCloneProgramExact`) & Exact Forward Simulation -/

mutual

/-- Strict clone checker: identical to `checkCloneCode` EXCEPT `.trap` only matches `.trap`
(no `| _, .trap => true` catch-all), ensuring exact bidirectional simulation for pure cloning. -/
def checkCloneCodeExact (origOf : Array FunId) : Code → Code → Bool
  | .bind x r k, .bind x' r' k' =>
    decide (x = x') && checkCloneRhs origOf r r' && checkCloneCodeExact origOf k k'
  | .jp j ps isRec b k, .jp j' ps' isRec' b' k' =>
    decide (j = j' ∧ ps = ps' ∧ isRec = isRec') &&
    checkCloneCodeExact origOf b b' && checkCloneCodeExact origOf k k'
  | .jmp j as, .jmp j' as' => decide (j = j' ∧ as = as')
  | .case x alts d, .case x' alts' d' =>
    decide (x = x') && checkCloneAltsExact origOf alts alts' && checkCloneOptExact origOf d d'
  | .ret a, .ret a' => decide (a = a')
  | .tcall f as, .tcall f' as' => decide (as = as' ∧ origOf[f']? = some f)
  | .trap, .trap => true
  | _, _ => false
termination_by _ c' => c'.size
decreasing_by
  all_goals simp only [Code.size]; omega

def checkCloneAltsExact (origOf : Array FunId) : List Alt → List Alt → Bool
  | [], [] => true
  | .mk k b :: rest, .mk k' b' :: rest' =>
    decide (k = k') && checkCloneCodeExact origOf b b' && checkCloneAltsExact origOf rest rest'
  | _, _ => false
termination_by _ alts' => Code.altsSize alts' + 1
decreasing_by
  all_goals simp only [Code.altsSize]
  all_goals have := Code.size_pos b'; omega

def checkCloneOptExact (origOf : Array FunId) : Option Code → Option Code → Bool
  | none, none => true
  | some c, some c' => checkCloneCodeExact origOf c c'
  | _, _ => false
termination_by _ d' => Code.optSize d' + 1
decreasing_by
  simp only [Code.optSize]; omega

end

mutual

/-- Check that every `.call g' _` and `.tcall g' _` in `c'` targets a function present in `P'`. -/
def checkCallsDefined (P' : Program) : Code → Bool
  | .bind _ r k =>
    (match r with
     | .call g' _ => (P'.fun? g').isSome
     | _ => true) &&
    checkCallsDefined P' k
  | .jp _ _ _ b k => checkCallsDefined P' b && checkCallsDefined P' k
  | .case _ alts d => checkCallsDefinedAlts P' alts && checkCallsDefinedOpt P' d
  | .tcall g' _ => (P'.fun? g').isSome
  | .jmp _ _ | .ret _ | .trap => true
termination_by c => c.size
decreasing_by
  all_goals simp only [Code.size]; omega

def checkCallsDefinedAlts (P' : Program) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => checkCallsDefined P' b && checkCallsDefinedAlts P' rest
termination_by alts => Code.altsSize alts + 1
decreasing_by
  all_goals simp only [Code.altsSize]
  all_goals have := Code.size_pos b; omega

def checkCallsDefinedOpt (P' : Program) : Option Code → Bool
  | none => true
  | some c => checkCallsDefined P' c
termination_by d => Code.optSize d + 1
decreasing_by
  simp only [Code.optSize]; omega

end

/-- Check that `fd'` is a strict, call-closed clone of `fd` under `origOf` in `P'`. -/
def checkCloneFunExact (P' : Program) (origOf : Array FunId) (fd fd' : Fun) : Bool :=
  decide (fd.params = fd'.params) &&
  checkCloneCodeExact origOf fd.body fd'.body &&
  checkCallsDefined P' fd'.body

/-- Strict whole-program certificate for pure polyvariant function cloning (no arm trapping):
preserves `known`, `ctors`, `exports`, `origOf.size = P'.size`, keeps every export defined
with identity origin, and verifies every function in `P'` strictly clones its origin in `P`
with all call targets defined in `P'`. -/
def checkCloneProgramExact (P P' : Program) (origOf : Array FunId) : Bool :=
  SplitFastpath.checkKnownEq P'.known P.known &&
  decide (P'.ctors = P.ctors ∧ P'.exports = P.exports ∧ origOf.size = P'.size) &&
  P.exports.all (fun e => origOf[e]? == some e && (P'.fun? e).isSome) &&
  P'.funs.toList.all fun (f', fd') =>
    match origOf[f']? with
    | some f =>
      match P.fun? f with
      | some fd => checkCloneFunExact P' origOf fd fd'
      | none => false
    | none => false

theorem checkCloneProgramExact_spec {P P' : Program} {origOf : Array FunId}
    (h : checkCloneProgramExact P P' origOf = true) :
    P'.known = P.known ∧
    P'.ctors = P.ctors ∧
    P'.exports = P.exports ∧
    origOf.size = P'.size ∧
    (∀ e ∈ P.exports, origOf[e]? = some e ∧ (P'.fun? e).isSome = true) ∧
    ∀ f' fd', P'.fun? f' = some fd' →
      ∃ f fd, origOf[f']? = some f ∧ P.fun? f = some fd ∧ checkCloneFunExact P' origOf fd fd' = true := by
  unfold checkCloneProgramExact at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hk, hc, he, hsz⟩, hexp⟩, hall⟩ := h
  refine ⟨SplitFastpath.checkKnownEq_eq hk, hc, he, hsz, hexp, fun f' fd' hget => ?_⟩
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

private theorem checkCloneAltsExact_implies {origOf : Array FunId} :
    ∀ {alts alts' : List Alt},
      (∀ b b', b'.size < Code.altsSize alts' + 1 →
        checkCloneCodeExact origOf b b' = true → checkCloneCode origOf b b' = true) →
      checkCloneAltsExact origOf alts alts' = true →
      checkCloneAlts origOf alts alts' = true
  | [], [], _, _ => by simp [checkCloneAlts]
  | [], _ :: _, _, h => by simp [checkCloneAltsExact] at h
  | _ :: _, [], _, h => by simp [checkCloneAltsExact] at h
  | .mk k b :: rest, .mk k' b' :: rest', hCode, h => by
    unfold checkCloneAltsExact at h
    unfold checkCloneAlts
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨rfl, hb⟩, hrest⟩ := h
    refine ⟨⟨rfl, hCode b b' (by simp [Code.altsSize]; omega) hb⟩, ?_⟩
    exact checkCloneAltsExact_implies
      (fun x y hsz => hCode x y (by simp [Code.altsSize]; omega)) hrest

private theorem checkCloneOptExact_implies {origOf : Array FunId} :
    ∀ {d d' : Option Code},
      (∀ c c', c'.size < Code.optSize d' + 1 →
        checkCloneCodeExact origOf c c' = true → checkCloneCode origOf c c' = true) →
      checkCloneOptExact origOf d d' = true →
      checkCloneOpt origOf d d' = true
  | none, none, _, _ => by simp [checkCloneOpt]
  | none, some _, _, h => by simp [checkCloneOptExact] at h
  | some _, none, _, h => by simp [checkCloneOptExact] at h
  | some c, some c', hCode, h => by
    unfold checkCloneOptExact at h
    unfold checkCloneOpt
    exact hCode c c' (by simp [Code.optSize]) h

theorem checkCloneCodeExact_implies_checkCloneCode {origOf : Array FunId} :
    ∀ (c c' : Code),
      checkCloneCodeExact origOf c c' = true →
      checkCloneCode origOf c c' = true
  | c, .bind x' r' k', h => by
    cases c with
    | bind x r k =>
      unfold checkCloneCodeExact at h
      unfold checkCloneCode
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨h.1, checkCloneCodeExact_implies_checkCloneCode k k' h.2⟩
    | jp _ _ _ _ _ | jmp _ _ | case _ _ _ | ret _ | tcall _ _ | trap =>
      simp [checkCloneCodeExact] at h
  | c, .jp j' ps' isRec' b' k', h => by
    cases c with
    | jp j ps isRec b k =>
      unfold checkCloneCodeExact at h
      unfold checkCloneCode
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨⟨h.1.1, checkCloneCodeExact_implies_checkCloneCode b b' h.1.2⟩,
        checkCloneCodeExact_implies_checkCloneCode k k' h.2⟩
    | bind _ _ _ | jmp _ _ | case _ _ _ | ret _ | tcall _ _ | trap =>
      simp [checkCloneCodeExact] at h
  | c, .jmp j' as', h => by
    cases c with
    | jmp j as => simpa [checkCloneCodeExact, checkCloneCode] using h
    | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | ret _ | tcall _ _ | trap =>
      simp [checkCloneCodeExact] at h
  | c, .case x' alts' d', h => by
    cases c with
    | case x alts d =>
      unfold checkCloneCodeExact at h
      unfold checkCloneCode
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      refine ⟨⟨h.1.1, ?_⟩, ?_⟩
      · exact checkCloneAltsExact_implies
          (fun b b' hsz hb => checkCloneCodeExact_implies_checkCloneCode b b' hb) h.1.2
      · exact checkCloneOptExact_implies
          (fun d0 d0' hsz hd => checkCloneCodeExact_implies_checkCloneCode d0 d0' hd) h.2
    | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap =>
      simp [checkCloneCodeExact] at h
  | c, .ret a', h => by
    cases c with
    | ret a => simpa [checkCloneCodeExact, checkCloneCode] using h
    | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | case _ _ _ | tcall _ _ | trap =>
      simp [checkCloneCodeExact] at h
  | c, .tcall f' as', h => by
    cases c with
    | tcall f as => simpa [checkCloneCodeExact, checkCloneCode] using h
    | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | case _ _ _ | ret _ | trap =>
      simp [checkCloneCodeExact] at h
  | c, .trap, h => by
    cases c with
    | trap => simp [checkCloneCode]
    | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | case _ _ _ | ret _ | tcall _ _ =>
      simp [checkCloneCodeExact] at h
termination_by _ c' _ => c'.size
decreasing_by
  all_goals simp only [Code.size]; omega

/-- Every program accepted by the strict clone checker `checkCloneProgramExact` is also
accepted by the backward clone checker `checkCloneProgram`. -/
theorem checkCloneProgramExact_implies_checkCloneProgram {P P' : Program} {origOf : Array FunId}
    (h : checkCloneProgramExact P P' origOf = true) :
    checkCloneProgram P P' origOf = true := by
  unfold checkCloneProgramExact at h
  unfold checkCloneProgram
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨⟨⟨hk, hc, he, _⟩, hexp⟩, hall⟩ := h
  refine ⟨⟨⟨hk, hc, he⟩, fun f hf => (hexp f hf).1⟩, fun pair hmem => ?_⟩
  rcases pair with ⟨f', fd'⟩
  have hf := hall (f', fd') hmem
  cases hOrig : origOf[f']? with
  | none => simp [hOrig] at hf
  | some f =>
    simp only [hOrig] at hf ⊢
    cases hPf : P.fun? f with
    | none => simp [hPf] at hf
    | some fd =>
      simp only [hPf] at hf ⊢
      unfold checkCloneFunExact at hf
      unfold checkCloneFun
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf ⊢
      exact ⟨hf.1.1, checkCloneCodeExact_implies_checkCloneCode fd.body fd'.body hf.1.2⟩

/-- Join-stack relation for strict forward simulation: matching entries have identical
metadata, strict-clone bodies, AND call-closed target bodies in `P'`. -/
inductive JStackCloneExact (P' : Program) (origOf : Array FunId) :
    List JEntry → List JEntry → Prop where
  | nil : JStackCloneExact P' origOf [] []
  | cons {e' e : JEntry} {J' J : List JEntry}
      (hid : e'.id = e.id)
      (hch : e'.charged = e.charged)
      (hps : e'.params = e.params)
      (hrec : e'.isRec = e.isRec)
      (henv : e'.env = e.env)
      (hbody : checkCloneCodeExact origOf e.body e'.body = true)
      (hdef : checkCallsDefined P' e'.body = true)
      (hrest : JStackCloneExact P' origOf J' J) :
      JStackCloneExact P' origOf (e' :: J') (e :: J)

private theorem lookupJ_clone_exact_fwd {P' : Program} {origOf : Array FunId} {j : JoinId} :
    ∀ {J' J : List JEntry} {e : JEntry} {rest : List JEntry},
      JStackCloneExact P' origOf J' J →
      lookupJ j J = some (e, rest) →
      ∃ e' rest',
        lookupJ j J' = some (e', rest') ∧
        e'.id = e.id ∧ e'.charged = e.charged ∧ e'.params = e.params ∧
        e'.isRec = e.isRec ∧ e'.env = e.env ∧
        checkCloneCodeExact origOf e.body e'.body = true ∧
        checkCallsDefined P' e'.body = true ∧
        JStackCloneExact P' origOf rest' rest
  | [], [], _, _, .nil, h => by simp [lookupJ] at h
  | e' :: J', e :: J, _, _, .cons hid hch hps hrec henv hbody hdef hrest, h => by
    simp only [lookupJ, hid] at h ⊢
    by_cases heq : e.id = j
    · simp only [heq, ↓reduceIte] at h ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨e', J', rfl, hid, hch, hps, hrec, henv, hbody, hdef, hrest⟩
    · simp only [heq, ↓reduceIte] at h ⊢
      exact lookupJ_clone_exact_fwd hrest h

private abbrev SimCloneFwdIH (P P' : Program) (origOf : Array FunId) (k : Nat) : Prop :=
  ∀ j < k,
    (∀ f f' vs v, origOf[f']? = some f → (P'.fun? f').isSome = true →
      evalCall P j f vs = .ok v → evalCall P' j f' vs = .ok v) ∧
    (∀ ρ J' J c c' v,
      checkCloneCodeExact origOf c c' = true →
      checkCallsDefined P' c' = true →
      JStackCloneExact P' origOf J' J →
      eval P j ρ J c = .ok v →
      eval P' j ρ J' c' = .ok v)

private theorem evalCall_clone_fwd_step {P P' : Program} {origOf : Array FunId}
    (hProg : checkCloneProgramExact P P' origOf = true)
    {k : Nat} (ih : SimCloneFwdIH P P' origOf k)
    {f f' : FunId} {vs : List Val} {v : Val}
    (hOrig : origOf[f']? = some f)
    (hDef : (P'.fun? f').isSome = true)
    (heval : evalCall P k f vs = .ok v) :
    evalCall P' k f' vs = .ok v := by
  cases hPf' : P'.fun? f' with
  | none => simp [hPf'] at hDef
  | some fd' =>
    obtain ⟨_, _, _, _, _, hfunSpec⟩ := checkCloneProgramExact_spec hProg
    obtain ⟨f0, fd, hOrig0, hPf, hcf⟩ := hfunSpec f' fd' hPf'
    rw [hOrig, Option.some.injEq] at hOrig0
    subst hOrig0
    unfold checkCloneFunExact at hcf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcf
    obtain ⟨⟨hpEq, hbody⟩, hcalls⟩ := hcf
    rw [evalCall_of P k hPf] at heval
    rw [evalCall_of P' k hPf']
    unfold callFun at heval ⊢
    rw [← hpEq]
    split at heval
    · rename_i hlen
      simp only [hlen, ↓reduceIte]
      cases k with
      | zero => simp [later] at heval
      | succ j =>
        simp only [later] at heval ⊢
        exact (ih j (by omega)).2 _ [] [] fd.body fd'.body v hbody hcalls .nil heval
    · cases heval

private theorem evalAlts_clone_exact_fwd {P P' : Program} {origOf : Array FunId}
    {k : Nat} {ρ : Env} {J' J : List JEntry} :
    ∀ {alts alts' : List Alt} {d d' : Option Code} {key : CtorKey} {v : Val},
      (∀ (b b' : Code) (w : Val),
        b'.size < Code.altsSize alts' + Code.optSize d' + 2 →
        checkCloneCodeExact origOf b b' = true →
        checkCallsDefined P' b' = true →
        eval P k ρ J b = .ok w →
        eval P' k ρ J' b' = .ok w) →
      checkCloneAltsExact origOf alts alts' = true →
      checkCloneOptExact origOf d d' = true →
      checkCallsDefinedAlts P' alts' = true →
      checkCallsDefinedOpt P' d' = true →
      evalAlts P k ρ J key alts d = .ok v →
      evalAlts P' k ρ J' key alts' d' = .ok v
  | [], [], d, d', key, v, hEval, _, hd, _, hdd, hev => by
    cases d <;> cases d'
    · rw [evalAlts_nil] at hev; cases hev
    · simp [checkCloneOptExact] at hd
    · simp [checkCloneOptExact] at hd
    · rename_i c c'
      simp only [checkCloneOptExact] at hd
      simp only [checkCallsDefinedOpt] at hdd
      rw [evalAlts_nil] at hev ⊢
      exact hEval c c' v (by simp [Code.altsSize, Code.optSize]) hd hdd hev
  | [], _ :: _, _, _, _, _, _, ha, _, _, _, _ => by simp [checkCloneAltsExact] at ha
  | _ :: _, [], _, _, _, _, _, ha, _, _, _, _ => by simp [checkCloneAltsExact] at ha
  | .mk ak ab :: rest, .mk ak' ab' :: rest', d, d', key, v, hEval, ha, hd, hda, hdd, hev => by
    unfold checkCloneAltsExact at ha
    unfold checkCallsDefinedAlts at hda
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha hda
    obtain ⟨⟨rfl, hab⟩, hrest⟩ := ha
    obtain ⟨hdab, hdrest⟩ := hda
    rw [evalAlts_cons] at hev ⊢
    split at hev
    · rename_i heq
      simp only [heq, ↓reduceIte]
      exact hEval ab ab' v (by simp [Code.altsSize]; omega) hab hdab hev
    · rename_i hne
      simp only [hne, ↓reduceIte]
      exact evalAlts_clone_exact_fwd
        (fun b b' w hsz => hEval b b' w (by simp [Code.altsSize]; omega))
        hrest hd hdrest hdd hev

private theorem eval_clone_fwd_step {P P' : Program} {origOf : Array FunId}
    (hProg : checkCloneProgramExact P P' origOf = true)
    {k : Nat} (ih : SimCloneFwdIH P P' origOf k) :
    ∀ (ρ : Env) (J' J : List JEntry) (c c' : Code) (v : Val),
      checkCloneCodeExact origOf c c' = true →
      checkCallsDefined P' c' = true →
      JStackCloneExact P' origOf J' J →
      eval P k ρ J c = .ok v →
      eval P' k ρ J' c' = .ok v
  | ρ, J', J, c, .bind x' r' rest', v, hchk, hdef, hJ, heval => by
      obtain ⟨hknown, hctors, _, _, _, _⟩ := checkCloneProgramExact_spec hProg
      cases c with
      | bind x r rest =>
        unfold checkCloneCodeExact at hchk
        unfold checkCallsDefined at hdef
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk hdef
        obtain ⟨⟨rfl, hr⟩, hrest⟩ := hchk
        obtain ⟨hdefR, hdefRest⟩ := hdef
        cases r <;> cases r' <;> simp only [checkCloneRhs, decide_eq_true_eq, Bool.false_eq_true] at hr
        · subst hr
          rw [eval_bindRhs P k ρ J x _ rest (fun _ _ h => by cases h)] at heval
          rw [eval_bindRhs P' k ρ J' x _ rest' (fun _ _ h => by cases h)]
          obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
          rw [evalRhs_eq_of_known_ctors hknown hctors, hval]
          simp only [Result.bind_ok]
          exact eval_clone_fwd_step hProg ih (ρ.insert x val) J' J rest rest' v hrest hdefRest hJ hcont
        · obtain ⟨rfl, rfl⟩ := hr
          rw [eval_bindRhs P k ρ J x _ rest (fun _ _ h => by cases h)] at heval
          rw [eval_bindRhs P' k ρ J' x _ rest' (fun _ _ h => by cases h)]
          obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
          rw [evalRhs_eq_of_known_ctors hknown hctors, hval]
          simp only [Result.bind_ok]
          exact eval_clone_fwd_step hProg ih (ρ.insert x val) J' J rest rest' v hrest hdefRest hJ hcont
        · obtain ⟨rfl, rfl, rfl⟩ := hr
          rw [eval_bindRhs P k ρ J x _ rest (fun _ _ h => by cases h)] at heval
          rw [eval_bindRhs P' k ρ J' x _ rest' (fun _ _ h => by cases h)]
          obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
          rw [evalRhs_eq_of_known_ctors hknown hctors, hval]
          simp only [Result.bind_ok]
          exact eval_clone_fwd_step hProg ih (ρ.insert x val) J' J rest rest' v hrest hdefRest hJ hcont
        · obtain ⟨rfl, rfl⟩ := hr
          rw [eval_bindRhs P k ρ J x _ rest (fun _ _ h => by cases h)] at heval
          rw [eval_bindRhs P' k ρ J' x _ rest' (fun _ _ h => by cases h)]
          obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
          rw [evalRhs_eq_of_known_ctors hknown hctors, hval]
          simp only [Result.bind_ok]
          exact eval_clone_fwd_step hProg ih (ρ.insert x val) J' J rest rest' v hrest hdefRest hJ hcont
        · obtain ⟨rfl, hOrig⟩ := hr
          rw [eval_bindCall] at heval ⊢
          obtain ⟨vs, hvsO, hcallCont⟩ := result_bind_ok_inv heval
          have hvs := result_ofOption_ok_inv hvsO
          obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv hcallCont
          rw [hvs]
          simp only [Result.ofOption, Result.bind_ok,
            evalCall_clone_fwd_step hProg ih hOrig hdefR hval]
          exact eval_clone_fwd_step hProg ih (ρ.insert x val) J' J rest rest' v hrest hdefRest hJ hcont
      | jp _ _ _ _ _ | case _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap =>
        simp [checkCloneCodeExact] at hchk
  | ρ, J', J, c, .jp j' ps' r' b' rest', v, hchk, hdef, hJ, heval => by
      cases c with
      | jp j ps r b rest =>
        unfold checkCloneCodeExact at hchk
        unfold checkCallsDefined at hdef
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk hdef
        obtain ⟨⟨⟨rfl, rfl, rfl⟩, hb⟩, hrest⟩ := hchk
        obtain ⟨hdefB, hdefRest⟩ := hdef
        rw [eval_jp] at heval ⊢
        exact eval_clone_fwd_step hProg ih ρ
          ({ id := j, charged := false, env := ρ, params := ps, body := b', isRec := r } :: J')
          ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := r } :: J)
          rest rest' v hrest hdefRest (.cons rfl rfl rfl rfl rfl hb hdefB hJ) heval
      | bind _ _ _ | case _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap =>
        simp [checkCloneCodeExact] at hchk
  | ρ, J', J, c, .case x' alts' d', v, hchk, hdef, hJ, heval => by
      obtain ⟨hknown, _, _, _, _, _⟩ := checkCloneProgramExact_spec hProg
      cases c with
      | case x alts d =>
        unfold checkCloneCodeExact at hchk
        unfold checkCallsDefined at hdef
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk hdef
        obtain ⟨⟨rfl, ha⟩, hd⟩ := hchk
        obtain ⟨hda, hdd⟩ := hdef
        rw [eval_case] at heval ⊢
        obtain ⟨xv, hxO, hev1⟩ := result_bind_ok_inv heval
        have hx := result_ofOption_ok_inv hxO
        rw [hx]
        simp only [Result.ofOption, Result.bind_ok, hknown]
        cases hct : xv.asCtor P.known with
        | none => simp [hct] at hev1
        | some pair =>
          rcases pair with ⟨key, _⟩
          simp only [hct] at hev1 ⊢
          exact evalAlts_clone_exact_fwd
            (fun b b' w hsz hb hdb hevB => by
              have hbDec : b'.size + jweight J' < Code.size (.case x alts' d') + jweight J' := by
                simp only [Code.size]; omega
              exact eval_clone_fwd_step hProg ih ρ J' J b b' w hb hdb hJ hevB)
            ha hd hda hdd hev1
      | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap =>
        simp [checkCloneCodeExact] at hchk
  | ρ, J', J, c, .jmp j' as', v, hchk, _, hJ, heval => by
      cases c with
      | jmp j as =>
        unfold checkCloneCodeExact at hchk
        simp only [decide_eq_true_eq] at hchk
        obtain ⟨rfl, rfl⟩ := hchk
        rw [eval_jmp] at heval
        obtain ⟨⟨e, rest⟩, hluO, hev1⟩ := result_bind_ok_inv heval
        have hlu := result_ofOption_ok_inv hluO
        obtain ⟨vs, hvsO, hev2⟩ := result_bind_ok_inv hev1
        have hvs := result_ofOption_ok_inv hvsO
        obtain ⟨e', rest', hlu', hid, hch, hps, hrec, henv, hbody, hdefB, hrestRel⟩ :=
          lookupJ_clone_exact_fwd hJ hlu
        rw [eval_jmp_of P' k ρ J' hlu' hvs]
        unfold jumpTo at hev2 ⊢
        rw [hps, hch, henv]
        split at hev2
        · rename_i hlen
          simp only [hlen, ↓reduceIte]
          have hAfter : JStackCloneExact P' origOf (e'.after rest') (e.after rest) := by
            unfold JEntry.after
            rw [hrec]
            split
            · exact .cons hid rfl hps rfl henv hbody hdefB hrestRel
            · exact hrestRel
          cases hce : e.charged with
          | true =>
            rw [hce] at hev2
            simp only [↓reduceIte] at hev2 ⊢
            cases k with
            | zero => simp [later] at hev2
            | succ k' =>
              simp only [later] at hev2 ⊢
              exact (ih k' (by omega)).2 _ _ _ e.body e'.body v hbody hdefB hAfter hev2
          | false =>
            rw [hce] at hev2
            simp only [Bool.false_eq_true, ↓reduceIte] at hev2 ⊢
            have hw : e'.body.size + jweight (e'.after rest') < Code.size (.jmp j as) + jweight J' := by
              have hlw := lookupJ_weight j hlu'
              rw [JEntry.jweight_after]
              simp only [Code.size, JEntry.weight, hch, hce, Bool.false_eq_true, ↓reduceIte] at hlw ⊢
              omega
            exact eval_clone_fwd_step hProg ih _ _ _ e.body e'.body v hbody hdefB hAfter hev2
        · cases hev2
      | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | ret _ | tcall _ _ | trap =>
        simp [checkCloneCodeExact] at hchk
  | ρ, J', J, c, .ret a', v, hchk, _, _, heval => by
      cases c with
      | ret a =>
        unfold checkCloneCodeExact at hchk
        simp only [decide_eq_true_eq] at hchk; subst hchk
        rw [eval_ret] at heval ⊢; exact heval
      | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | jmp _ _ | tcall _ _ | trap =>
        simp [checkCloneCodeExact] at hchk
  | ρ, J', J, c, .tcall f' as', v, hchk, hdef, _, heval => by
      cases c with
      | tcall f as =>
        unfold checkCloneCodeExact at hchk
        unfold checkCallsDefined at hdef
        simp only [decide_eq_true_eq] at hchk
        obtain ⟨rfl, hOrig⟩ := hchk
        rw [eval_tcall] at heval ⊢
        obtain ⟨vs, hvsO, hcall⟩ := result_bind_ok_inv heval
        have hvs := result_ofOption_ok_inv hvsO
        rw [hvs]
        simp only [Result.ofOption, Result.bind_ok]
        exact evalCall_clone_fwd_step hProg ih hOrig hdef hcall
      | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | jmp _ _ | ret _ | trap =>
        simp [checkCloneCodeExact] at hchk
  | _, _, _, c, .trap, _, hchk, _, _, heval => by
      cases c with
      | trap => rw [eval_trap] at heval; cases heval
      | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | jmp _ _ | ret _ | tcall _ _ =>
        simp [checkCloneCodeExact] at hchk
termination_by _ J' _ _ c' _ _ _ _ _ => c'.size + jweight J'
decreasing_by
  all_goals first
    | exact hw
    | exact hbDec
    | (simp only [Code.size]; omega)
    | (simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)

private theorem sim_clone_fwd_strong {P P' : Program} {origOf : Array FunId}
    (hProg : checkCloneProgramExact P P' origOf = true) :
    ∀ k, SimCloneFwdIH P P' origOf k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro j hjk
    have ihJ : SimCloneFwdIH P P' origOf j := ih j hjk
    exact ⟨fun _ _ _ _ hOrig hDef hev => evalCall_clone_fwd_step hProg ihJ hOrig hDef hev,
           fun ρ J' J c c' v hchk hdef hJ hev =>
             eval_clone_fwd_step hProg ihJ ρ J' J c c' v hchk hdef hJ hev⟩

/-- **Exact Forward Simulation Theorem for Strict Polyvariant Function Cloning**:
if `checkCloneProgramExact P P' origOf = true`, `origOf[f']? = some f`, and
`(P'.fun? f').isSome = true`, then every successful call to `f` in `P` is an identical
call to `f'` in `P'` at the exact same clock `k` and exact same value `v`. -/
theorem evalCall_polyFunSpecialize_fwd {P P' : Program} {origOf : Array FunId}
    (hProg : checkCloneProgramExact P P' origOf = true)
    {k : Nat} {f f' : FunId} {vs : List Val} {v : Val}
    (hOrig : origOf[f']? = some f)
    (hDef : (P'.fun? f').isSome = true)
    (heval : evalCall P k f vs = .ok v) :
    evalCall P' k f' vs = .ok v :=
  evalCall_clone_fwd_step hProg (sim_clone_fwd_strong hProg k) hOrig hDef heval

/-- **Exact Bidirectional Export Equivalence for Strict Polyvariant Function Cloning**:
for every export `e ∈ P.exports`, `P'` and `P` agree identically on all successful calls. -/
theorem evalCall_polyFunSpecialize_export_iff {P P' : Program} {origOf : Array FunId}
    (hProg : checkCloneProgramExact P P' origOf = true)
    {k : Nat} {e : FunId} {vs : List Val} {v : Val}
    (hexp : e ∈ P.exports) :
    evalCall P' k e vs = .ok v ↔ evalCall P k e vs = .ok v := by
  have hBwd := checkCloneProgramExact_implies_checkCloneProgram hProg
  obtain ⟨hOrig, hDef⟩ := (checkCloneProgramExact_spec hProg).2.2.2.2.1 e hexp
  exact ⟨evalCall_polyFunSpecialize_export hBwd hexp,
         evalCall_polyFunSpecialize_fwd hProg hOrig hDef⟩

/-! ## 2c. Certified Constant-Constructor Summary & Dead-Arm Trapping Soundness -/

/-- Post-fixpoint certificate mapping `(f, paramIdx)` to `some ck` when every reachable
call to `f` is guaranteed to pass a constructor value with key `ck` at position `paramIdx`,
or `none` for unknown / arbitrary arguments. -/
abbrev ConstCtorSummary := FunId → Nat → Option CtorKey

/-- Per-variable constructor-key tracking environment (`NatMap` for `O(log n)` lookup). -/
abbrev CtorTrackEnv := IxCC.Src.NatMap (Option CtorKey)

/-- Look up the tracked constructor key of variable `x` in `env`. -/
def trackGet (env : CtorTrackEnv) (x : Var) : Option CtorKey :=
  match env.get? x with
  | some ok => ok
  | none => none

/-- Update variable `x` in `env` to track constructor key `ok` (`none` clears tracking). -/
def trackSet (env : CtorTrackEnv) (x : Var) (ok : Option CtorKey) : CtorTrackEnv :=
  env.insert x ok

/-- Tracked constructor key of an argument `a` under `env`. -/
def trackArg (env : CtorTrackEnv) : Arg → Option CtorKey
  | .var z => trackGet env z
  | _ => none

/-- Tracked constructor key produced by a right-hand side `r` under `env`. -/
def trackRhs (env : CtorTrackEnv) : Rhs → Option CtorKey
  | .arg a => trackArg env a
  | .ctor ci _ => some ci.key
  | .proj _ _ _ | .prim _ _ | .call _ _ => none

/-- Seed tracked constructor keys for function `f`'s parameters from `sum`, left-to-right
in exact lockstep with `Fir.bindAll`. -/
def bindParamTrack (sum : ConstCtorSummary) (f : FunId) :
    Nat → CtorTrackEnv → List Var → CtorTrackEnv
  | _, env, [] => env
  | i, env, p :: ps => bindParamTrack sum f (i + 1) (trackSet env p (sum f i)) ps

/-- Clear tracking for join-point parameters `ps` (which receive arbitrary jump arguments),
left-to-right in exact lockstep with `Fir.bindAll`. -/
def clearTrack (env : CtorTrackEnv) : List Var → CtorTrackEnv
  | [] => env
  | p :: ps => clearTrack (trackSet env p none) ps

/-- Check that every argument `as[j]` satisfies `sum g (i + j)`. -/
def checkCallArgsSummaryAux (sum : ConstCtorSummary) (env : CtorTrackEnv)
    (g : FunId) : Nat → List Arg → Bool
  | _, [] => true
  | i, a :: rest =>
    (match sum g i with
     | none => true
     | some ck => trackArg env a == some ck) &&
    checkCallArgsSummaryAux sum env g (i + 1) rest

/-- Check that a call's argument list `as` satisfies `sum g` under `env`. -/
def checkCallArgsSummary (sum : ConstCtorSummary) (env : CtorTrackEnv)
    (g : FunId) (as : List Arg) : Bool :=
  checkCallArgsSummaryAux sum env g 0 as

mutual

/-- Verify that every reachable `.call g as` / `.tcall g as` in `c` passes arguments
satisfying `sum g` under local constructor-key tracking `env`. -/
def checkConstCtorCode (sum : ConstCtorSummary) (env : CtorTrackEnv) : Code → Bool
  | .bind y r k =>
    (match r with
     | .call g as => checkCallArgsSummary sum env g as
     | _ => true) &&
    checkConstCtorCode sum (trackSet env y (trackRhs env r)) k
  | .jp _ ps _ b k =>
    checkConstCtorCode sum (clearTrack env ps) b &&
    checkConstCtorCode sum env k
  | .jmp _ _ => true
  | .case x alts d =>
    match trackGet env x with
    | some ck => checkConstCtorMatchAlts sum env ck alts d
    | none => checkConstCtorAlts sum env alts && checkConstCtorOpt sum env d
  | .ret _ => true
  | .tcall g as => checkCallArgsSummary sum env g as
  | .trap => true
termination_by c => c.size
decreasing_by
  all_goals simp only [Code.size]; omega

/-- Under `trackGet env x = some ck`, check only the uniquely reachable matching arm
(first arm with key `ck`, or the default `d` if no arm has key `ck`). -/
def checkConstCtorMatchAlts (sum : ConstCtorSummary) (env : CtorTrackEnv) (ck : CtorKey) :
    List Alt → Option Code → Bool
  | [], none => true
  | [], some c => checkConstCtorCode sum env c
  | .mk k b :: rest, d =>
    if k == ck then checkConstCtorCode sum env b
    else checkConstCtorMatchAlts sum env ck rest d
termination_by alts d => Code.altsSize alts + Code.optSize d + 1
decreasing_by
  all_goals simp only [Code.altsSize, Code.optSize]
  all_goals first
    | omega
    | (have := Code.size_pos b; omega)

def checkConstCtorAlts (sum : ConstCtorSummary) (env : CtorTrackEnv) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => checkConstCtorCode sum env b && checkConstCtorAlts sum env rest
termination_by alts => Code.altsSize alts + 1
decreasing_by
  all_goals simp only [Code.altsSize]
  all_goals have := Code.size_pos b; omega

def checkConstCtorOpt (sum : ConstCtorSummary) (env : CtorTrackEnv) : Option Code → Bool
  | none => true
  | some c => checkConstCtorCode sum env c
termination_by d => Code.optSize d + 1
decreasing_by
  simp only [Code.optSize]; omega

end

/-- Decidable post-fixpoint certificate checker for `ConstCtorSummary`:
1. Every export `e ∈ P.exports` has summary `none` on all parameters (arbitrary external inputs).
2. In every function `f` of `P`, every reachable call `.call g as` / `.tcall g as` satisfies
   `sum g` under local constructor-key tracking seeded from `sum f`. -/
def checkConstCtorSummary (P : Program) (sum : ConstCtorSummary) : Bool :=
  P.exports.all (fun e =>
    match P.fun? e with
    | some fd => (List.range fd.params.length).all fun i => (sum e i).isNone
    | none => true) &&
  P.funs.toList.all fun (f, fd) =>
    checkConstCtorCode sum (bindParamTrack sum f 0 .leaf (fd.params.map Prod.fst)) fd.body

private def isTrap : Code → Bool
  | .trap => true
  | _ => false

private theorem isTrap_eq_true {c : Code} (h : isTrap c = true) : c = .trap := by
  cases c <;> simp [isTrap] at h ⊢

mutual

/-- Verify that `c'` equals `c` except possibly replacing unreachable `case x` arms
(arms with key `k ≠ ck`, duplicate arms after the first `ck`, or the default when `ck`
matched) by `.trap` ONLY when `x` is tracked in `env` as having constructor key `ck`. -/
def checkTrapDeadArmsCode (env : CtorTrackEnv) : Code → Code → Bool
  | .bind y r k, .bind y' r' k' =>
    decide (y = y' ∧ r = r') &&
    checkTrapDeadArmsCode (trackSet env y (trackRhs env r)) k k'
  | .jp j ps isRec b k, .jp j' ps' isRec' b' k' =>
    decide (j = j' ∧ ps = ps' ∧ isRec = isRec') &&
    checkTrapDeadArmsCode (clearTrack env ps) b b' &&
    checkTrapDeadArmsCode env k k'
  | .jmp j as, .jmp j' as' => decide (j = j' ∧ as = as')
  | .case x alts d, .case x' alts' d' =>
    if x == x' then
      match trackGet env x with
      | some ck => checkTrapDeadArmsMatchAlts env ck false alts alts' d d'
      | none => checkTrapDeadArmsAlts env alts alts' && checkTrapDeadArmsOpt env d d'
    else false
  | .ret a, .ret a' => decide (a = a')
  | .tcall g as, .tcall g' as' => decide (g = g' ∧ as = as')
  | .trap, .trap => true
  | _, _ => false
termination_by _ c' => c'.size
decreasing_by
  all_goals simp only [Code.size]; omega

def checkTrapDeadArmsMatchAlts (env : CtorTrackEnv) (ck : CtorKey) (matched : Bool) :
    List Alt → List Alt → Option Code → Option Code → Bool
  | [], [], d, d' =>
    match d, d' with
    | none, none => true
    | some c, some c' => (matched && isTrap c') || checkTrapDeadArmsCode env c c'
    | _, _ => false
  | .mk k b :: rest, .mk k' b' :: rest', d, d' =>
    if k == k' then
      if !matched && k == ck then
        checkTrapDeadArmsCode env b b' &&
        checkTrapDeadArmsMatchAlts env ck true rest rest' d d'
      else
        (isTrap b' || checkTrapDeadArmsCode env b b') &&
        checkTrapDeadArmsMatchAlts env ck matched rest rest' d d'
    else false
  | _, _, _, _ => false
termination_by _ alts' _ d' => Code.altsSize alts' + Code.optSize d' + 1
decreasing_by
  all_goals simp only [Code.altsSize, Code.optSize]
  all_goals first
    | omega
    | (have := Code.size_pos b'; omega)

def checkTrapDeadArmsAlts (env : CtorTrackEnv) : List Alt → List Alt → Bool
  | [], [] => true
  | .mk k b :: rest, .mk k' b' :: rest' =>
    decide (k = k') && checkTrapDeadArmsCode env b b' && checkTrapDeadArmsAlts env rest rest'
  | _, _ => false
termination_by _ alts' => Code.altsSize alts' + 1
decreasing_by
  all_goals simp only [Code.altsSize]
  all_goals have := Code.size_pos b'; omega

def checkTrapDeadArmsOpt (env : CtorTrackEnv) : Option Code → Option Code → Bool
  | none, none => true
  | some c, some c' => checkTrapDeadArmsCode env c c'
  | _, _ => false
termination_by _ d' => Code.optSize d' + 1
decreasing_by
  simp only [Code.optSize]; omega

end

/-- Check that `fd'` is a valid dead-arm trapping of `fd` for function `f` under `sum`. -/
def checkTrapDeadArmsFun (sum : ConstCtorSummary) (f : FunId) (fd fd' : Fun) : Bool :=
  decide (fd.params = fd'.params) &&
  checkTrapDeadArmsCode (bindParamTrack sum f 0 .leaf (fd.params.map Prod.fst)) fd.body fd'.body

/-- Certified whole-program checker for constant-constructor dead-arm trapping:
checks `checkConstCtorSummary P sum`, preserves `known`/`ctors`/`exports` and function domain,
and verifies every function body in `P'` equals `P` except possibly trapping provably dead
`case` arms under `sum`. -/
def checkTrapDeadArmsProgram (P P' : Program) (sum : ConstCtorSummary) : Bool :=
  SplitFastpath.checkKnownEq P'.known P.known &&
  decide (P'.ctors = P.ctors ∧ P'.exports = P.exports) &&
  checkConstCtorSummary P sum &&
  P'.funs.toList.all (fun (f, fd') =>
    match P.fun? f with
    | some fd => checkTrapDeadArmsFun sum f fd fd'
    | none => false) &&
  P.funs.toList.all fun (f, _) => (P'.fun? f).isSome

theorem checkConstCtorSummary_spec {P : Program} {sum : ConstCtorSummary}
    (h : checkConstCtorSummary P sum = true) :
    (∀ e ∈ P.exports, ∀ fd, P.fun? e = some fd → ∀ i < fd.params.length, sum e i = none) ∧
    (∀ f fd, P.fun? f = some fd →
      checkConstCtorCode sum (bindParamTrack sum f 0 .leaf (fd.params.map Prod.fst)) fd.body = true) := by
  unfold checkConstCtorSummary at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hexp, hall⟩ := h
  refine ⟨fun e he fd hPf i hi => ?_, fun f fd hPf => ?_⟩
  · have he' := hexp e he
    simp only [hPf, List.all_eq_true] at he'
    have hnone := he' i (List.mem_range.mpr hi)
    cases hsi : sum e i with
    | none => rfl
    | some _ => simp [hsi] at hnone
  · exact hall (f, fd) (IxCC.Src.NatMap.mem_toList hPf)

theorem checkTrapDeadArmsProgram_spec {P P' : Program} {sum : ConstCtorSummary}
    (h : checkTrapDeadArmsProgram P P' sum = true) :
    P'.known = P.known ∧
    P'.ctors = P.ctors ∧
    P'.exports = P.exports ∧
    checkConstCtorSummary P sum = true ∧
    (∀ f fd', P'.fun? f = some fd' → ∃ fd, P.fun? f = some fd ∧ checkTrapDeadArmsFun sum f fd fd' = true) ∧
    (∀ f fd, P.fun? f = some fd → ∃ fd', P'.fun? f = some fd' ∧ checkTrapDeadArmsFun sum f fd fd' = true) := by
  unfold checkTrapDeadArmsProgram at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hk, hc, he⟩, hsum⟩, hall'⟩, hallP⟩ := h
  have hbwd : ∀ f fd', P'.fun? f = some fd' →
      ∃ fd, P.fun? f = some fd ∧ checkTrapDeadArmsFun sum f fd fd' = true := by
    intro f fd' hPf'
    have hf := hall' (f, fd') (IxCC.Src.NatMap.mem_toList hPf')
    cases hPf : P.fun? f with
    | none => simp [hPf] at hf
    | some fd =>
      simp only [hPf] at hf
      exact ⟨fd, rfl, hf⟩
  refine ⟨SplitFastpath.checkKnownEq_eq hk, hc, he, hsum, hbwd, fun f fd hPf => ?_⟩
  have hisSome := hallP (f, fd) (IxCC.Src.NatMap.mem_toList hPf)
  cases hPf' : P'.fun? f with
  | none => simp [hPf'] at hisSome
  | some fd' =>
    obtain ⟨fd0, hPf0, hcf⟩ := hbwd f fd' hPf'
    rw [hPf, Option.some.injEq] at hPf0
    subst hPf0
    exact ⟨fd', rfl, hcf⟩

/-- Semantic predicate: value `v` is a constructor with key `ck` under `K`. -/
def ValHasCtorKey (K : Lam.Known) (v : Val) (ck : CtorKey) : Prop :=
  ∃ fs, v.asCtor K = some (ck, fs)

/-- Semantic predicate: call arguments `vs` to function `f` satisfy `sum f`. -/
def ArgsMatchSummary (K : Lam.Known) (sum : ConstCtorSummary) (f : FunId) (vs : List Val) : Prop :=
  ∀ (i : Nat) (v : Val) (ck : CtorKey),
    vs[i]? = some v → sum f i = some ck → ValHasCtorKey K v ck

/-- Semantic invariant relating a runtime environment `ρ` to a tracked environment `env`. -/
def EnvMatchesTrack (K : Lam.Known) (ρ : Env) (env : CtorTrackEnv) : Prop :=
  ∀ x ck, trackGet env x = some ck →
    ∃ v fs, ρ.get? x = some v ∧ v.asCtor K = some (ck, fs)

private theorem trackGet_set (env : CtorTrackEnv) (x : Var) (ok : Option CtorKey) (y : Var) :
    trackGet (trackSet env x ok) y = if y = x then ok else trackGet env y := by
  by_cases h : y = x <;> simp [trackGet, trackSet, IxCC.Src.NatMap.get?_insert, h]

private theorem envMatchesTrack_leaf (K : Lam.Known) :
    EnvMatchesTrack K .leaf .leaf := by
  intro x ck h
  simp [trackGet, IxCC.Src.NatMap.get?] at h

private theorem envMatchesTrack_set {K : Lam.Known} {ρ : Env} {env : CtorTrackEnv}
    (htrack : EnvMatchesTrack K ρ env) (x : Var) (val : Val) (ok : Option CtorKey)
    (hok : ∀ ck, ok = some ck → ValHasCtorKey K val ck) :
    EnvMatchesTrack K (ρ.insert x val) (trackSet env x ok) := by
  intro y ck hy
  rw [trackGet_set] at hy
  by_cases heq : y = x
  · subst heq
    simp only [↓reduceIte] at hy
    obtain ⟨fs, hct⟩ := hok ck hy
    exact ⟨val, fs, IxCC.Src.NatMap.get?_insert_self ρ y val, hct⟩
  · simp only [heq, ↓reduceIte] at hy
    obtain ⟨v, fs, hv, hct⟩ := htrack y ck hy
    exact ⟨v, fs, by rw [IxCC.Src.NatMap.get?_insert_ne ρ val heq]; exact hv, hct⟩

private theorem envMatchesTrack_bindAll_params {K : Lam.Known} {sum : ConstCtorSummary}
    {f : FunId} :
    ∀ {i : Nat} {ρ : Env} {env : CtorTrackEnv} {ps : List Var} {vs : List Val},
      EnvMatchesTrack K ρ env →
      vs.length = ps.length →
      (∀ j v ck, vs[j]? = some v → sum f (i + j) = some ck → ValHasCtorKey K v ck) →
      EnvMatchesTrack K (bindAll ρ ps vs) (bindParamTrack sum f i env ps)
  | _, _, _, [], [], htrack, _, _ => htrack
  | _, _, _, [], _ :: _, _, hlen, _ => by simp at hlen
  | _, _, _, _ :: _, [], _, hlen, _ => by simp at hlen
  | i, ρ, env, p :: ps, v :: vs, htrack, hlen, hargs => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    unfold bindAll bindParamTrack
    have hp : EnvMatchesTrack K (ρ.insert p v) (trackSet env p (sum f i)) :=
      envMatchesTrack_set htrack p v (sum f i) fun ck hck =>
        hargs 0 v ck (by simp) (by simpa using hck)
    exact envMatchesTrack_bindAll_params hp hlen fun j w ck hw hsum =>
      hargs (j + 1) w ck (by simpa using hw) (by
        have : i + (j + 1) = i + 1 + j := by omega
        rw [this]; exact hsum)

private theorem envMatchesTrack_bindAll_clear {K : Lam.Known} :
    ∀ {ρ : Env} {env : CtorTrackEnv} {ps : List Var} {vs : List Val},
      EnvMatchesTrack K ρ env →
      vs.length = ps.length →
      EnvMatchesTrack K (bindAll ρ ps vs) (clearTrack env ps)
  | _, _, [], [], htrack, _ => htrack
  | _, _, [], _ :: _, _, hlen => by simp at hlen
  | _, _, _ :: _, [], _, hlen => by simp at hlen
  | ρ, env, p :: ps, v :: vs, htrack, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    unfold bindAll clearTrack
    have hp : EnvMatchesTrack K (ρ.insert p v) (trackSet env p none) :=
      envMatchesTrack_set htrack p v none (fun _ h => by cases h)
    exact envMatchesTrack_bindAll_clear hp hlen

private theorem trackRhs_sound {P : Program} {ρ : Env} {env : CtorTrackEnv} {r : Rhs} {val : Val}
    (htrack : EnvMatchesTrack P.known ρ env)
    (heval : evalRhs P ρ r = .ok val) :
    ∀ ck, trackRhs env r = some ck → ValHasCtorKey P.known val ck := by
  intro ck htr
  cases r with
  | arg a =>
    cases a with
    | var z =>
      simp only [trackRhs, trackArg] at htr
      simp only [evalRhs, Arg.eval] at heval
      have hz := result_ofOption_ok_inv heval
      obtain ⟨v', fs, hv', hct⟩ := htrack z ck htr
      rw [hz, Option.some.injEq] at hv'
      subst hv'
      exact ⟨fs, hct⟩
    | lit _ | erased => simp [trackRhs, trackArg] at htr
  | ctor ci as =>
    simp only [trackRhs, Option.some.injEq] at htr
    subst htr
    simp only [evalRhs] at heval
    cases hargs : evalArgs ρ as with
    | none => simp [hargs] at heval
    | some vs =>
      simp only [hargs] at heval
      split at heval
      · simp only [Result.ok.injEq] at heval
        subst heval
        exact ⟨vs, rfl⟩
      · cases heval
  | proj _ _ _ | prim _ _ | call _ _ => simp [trackRhs] at htr

private theorem argsMatchSummary_aux {K : Lam.Known} {sum : ConstCtorSummary}
    {ρ : Env} {env : CtorTrackEnv} {g : FunId}
    (htrack : EnvMatchesTrack K ρ env) :
    ∀ {i : Nat} {as : List Arg} {vs : List Val},
      checkCallArgsSummaryAux sum env g i as = true →
      evalArgs ρ as = some vs →
      ∀ j v ck, vs[j]? = some v → sum g (i + j) = some ck → ValHasCtorKey K v ck
  | _, [], vs, _, hev, j, _, _, hv, _ => by
    simp only [evalArgs, Option.some.injEq] at hev
    subst hev
    simp at hv
  | i, a :: rest, vs, hchk, hev, j, v, ck, hv, hsum => by
    unfold evalArgs at hev
    cases ha : a.eval ρ with
    | none => simp [ha] at hev
    | some v0 =>
      cases hrest : evalArgs ρ rest with
      | none => simp [ha, hrest] at hev
      | some vs' =>
        simp only [ha, hrest, Option.some.injEq] at hev
        subst hev
        unfold checkCallArgsSummaryAux at hchk
        simp only [Bool.and_eq_true] at hchk
        obtain ⟨hcur, htail⟩ := hchk
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
          subst hv
          simp only [Nat.add_zero] at hsum
          rw [hsum] at hcur
          have hta : trackArg env a = some ck := beq_iff_eq.mp hcur
          cases a with
          | var z =>
            simp only [trackArg] at hta
            simp only [Arg.eval] at ha
            obtain ⟨v', fs, hv', hct⟩ := htrack z ck hta
            rw [ha, Option.some.injEq] at hv'
            subst hv'
            exact ⟨fs, hct⟩
          | lit _ | erased => simp [trackArg] at hta
        | succ j' =>
          simp only [List.getElem?_cons_succ] at hv
          have hsum' : sum g (i + 1 + j') = some ck := by
            have : i + 1 + j' = i + (j' + 1) := by omega
            rwa [this]
          exact argsMatchSummary_aux htrack htail hrest j' v ck hv hsum'

private theorem argsMatchSummary_of_check {K : Lam.Known} {sum : ConstCtorSummary}
    {ρ : Env} {env : CtorTrackEnv} {g : FunId} {as : List Arg} {vs : List Val}
    (htrack : EnvMatchesTrack K ρ env)
    (hchk : checkCallArgsSummary sum env g as = true)
    (hev : evalArgs ρ as = some vs) :
    ArgsMatchSummary K sum g vs := by
  intro j v ck hv hsum
  exact argsMatchSummary_aux htrack hchk hev j v ck hv (by simpa using hsum)

/-- Join-stack relation for certified dead-arm trapping forward simulation. -/
inductive JStackTrap (K : Lam.Known) (sum : ConstCtorSummary) :
    List JEntry → List JEntry → Prop where
  | nil : JStackTrap K sum [] []
  | cons {e' e : JEntry} {J' J : List JEntry} {env : CtorTrackEnv}
      (hid : e'.id = e.id)
      (hch : e'.charged = e.charged)
      (hps : e'.params = e.params)
      (hrec : e'.isRec = e.isRec)
      (henv : e'.env = e.env)
      (htrack : EnvMatchesTrack K e.env env)
      (hsum : checkConstCtorCode sum (clearTrack env e.params) e.body = true)
      (htrap : checkTrapDeadArmsCode (clearTrack env e.params) e.body e'.body = true)
      (hrest : JStackTrap K sum J' J) :
      JStackTrap K sum (e' :: J') (e :: J)

private theorem lookupJ_trap_fwd {K : Lam.Known} {sum : ConstCtorSummary} {j : JoinId} :
    ∀ {J' J : List JEntry} {e : JEntry} {rest : List JEntry},
      JStackTrap K sum J' J →
      lookupJ j J = some (e, rest) →
      ∃ e' rest' env,
        lookupJ j J' = some (e', rest') ∧
        e'.id = e.id ∧ e'.charged = e.charged ∧ e'.params = e.params ∧
        e'.isRec = e.isRec ∧ e'.env = e.env ∧
        EnvMatchesTrack K e.env env ∧
        checkConstCtorCode sum (clearTrack env e.params) e.body = true ∧
        checkTrapDeadArmsCode (clearTrack env e.params) e.body e'.body = true ∧
        JStackTrap K sum rest' rest
  | [], [], _, _, .nil, h => by simp [lookupJ] at h
  | e' :: J', e :: J, _, _, .cons hid hch hps hrec henv htrack hsum htrap hrest, h => by
    simp only [lookupJ, hid] at h ⊢
    by_cases heq : e.id = j
    · simp only [heq, ↓reduceIte] at h ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨e', J', _, rfl, hid, hch, hps, hrec, henv, htrack, hsum, htrap, hrest⟩
    · simp only [heq, ↓reduceIte] at h ⊢
      exact lookupJ_trap_fwd hrest h

private abbrev SimTrapFwdIH (P P' : Program) (sum : ConstCtorSummary) (k : Nat) : Prop :=
  ∀ j < k,
    (∀ f vs v, ArgsMatchSummary P.known sum f vs →
      evalCall P j f vs = .ok v → evalCall P' j f vs = .ok v) ∧
    (∀ ρ env J' J c c' v,
      EnvMatchesTrack P.known ρ env →
      checkConstCtorCode sum env c = true →
      checkTrapDeadArmsCode env c c' = true →
      JStackTrap P.known sum J' J →
      eval P j ρ J c = .ok v →
      eval P' j ρ J' c' = .ok v)

private theorem evalCall_trap_fwd_step {P P' : Program} {sum : ConstCtorSummary}
    (hProg : checkTrapDeadArmsProgram P P' sum = true)
    {k : Nat} (ih : SimTrapFwdIH P P' sum k)
    {f : FunId} {vs : List Val} {v : Val}
    (hArgs : ArgsMatchSummary P.known sum f vs)
    (heval : evalCall P k f vs = .ok v) :
    evalCall P' k f vs = .ok v := by
  rw [evalCall_eq] at heval
  cases hPf : P.fun? f with
  | none => rw [hPf] at heval; cases heval
  | some fd =>
    rw [hPf] at heval
    simp only [Result.ofOption, Result.bind_ok, callFun] at heval
    obtain ⟨_, _, _, hsumP, _, hfwd⟩ := checkTrapDeadArmsProgram_spec hProg
    obtain ⟨fd', hPf', hcf⟩ := hfwd f fd hPf
    have hsumBody := (checkConstCtorSummary_spec hsumP).2 f fd hPf
    unfold checkTrapDeadArmsFun at hcf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcf
    obtain ⟨hpEq, hbody⟩ := hcf
    rw [evalCall_of P' k hPf']
    unfold callFun
    rw [← hpEq]
    split at heval
    · rename_i hlen
      simp only [hlen, ↓reduceIte]
      cases k with
      | zero => simp [later] at heval
      | succ j =>
        simp only [later] at heval ⊢
        have hlenMap : vs.length = (fd.params.map Prod.fst).length := by
          simp [hlen]
        have hTrack : EnvMatchesTrack P.known
            (bindAll .leaf (fd.params.map Prod.fst) vs)
            (bindParamTrack sum f 0 .leaf (fd.params.map Prod.fst)) :=
          envMatchesTrack_bindAll_params (envMatchesTrack_leaf P.known) hlenMap
            (fun idx w ck hw hsum => hArgs idx w ck hw (by simpa using hsum))
        exact (ih j (by omega)).2 _ _ [] [] fd.body fd'.body v hTrack hsumBody hbody .nil heval
    · cases heval

private theorem evalAlts_trap_fwd_rel {P P' : Program} {sum : ConstCtorSummary}
    {env : CtorTrackEnv} {k : Nat} {ρ : Env} {J' J : List JEntry} :
    ∀ {alts alts' : List Alt} {d d' : Option Code} {key : CtorKey} {v : Val},
      (∀ (b b' : Code) (w : Val),
        b'.size < Code.altsSize alts' + Code.optSize d' + 2 →
        checkConstCtorCode sum env b = true →
        checkTrapDeadArmsCode env b b' = true →
        eval P k ρ J b = .ok w →
        eval P' k ρ J' b' = .ok w) →
      checkConstCtorAlts sum env alts = true →
      checkConstCtorOpt sum env d = true →
      checkTrapDeadArmsAlts env alts alts' = true →
      checkTrapDeadArmsOpt env d d' = true →
      evalAlts P k ρ J key alts d = .ok v →
      evalAlts P' k ρ J' key alts' d' = .ok v
  | [], [], d, d', key, v, hEval, _, hsd, _, htd, hev => by
    cases d <;> cases d'
    · rw [evalAlts_nil] at hev; cases hev
    · simp [checkTrapDeadArmsOpt] at htd
    · simp [checkTrapDeadArmsOpt] at htd
    · rename_i c c'
      simp only [checkConstCtorOpt] at hsd
      simp only [checkTrapDeadArmsOpt] at htd
      rw [evalAlts_nil] at hev ⊢
      exact hEval c c' v (by simp [Code.altsSize, Code.optSize]) hsd htd hev
  | [], _ :: _, _, _, _, _, _, _, _, hta, _, _ => by simp [checkTrapDeadArmsAlts] at hta
  | _ :: _, [], _, _, _, _, _, _, _, hta, _, _ => by simp [checkTrapDeadArmsAlts] at hta
  | .mk ak ab :: rest, .mk ak' ab' :: rest', d, d', key, v, hEval, hsa, hsd, hta, htd, hev => by
    unfold checkConstCtorAlts at hsa
    unfold checkTrapDeadArmsAlts at hta
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsa hta
    obtain ⟨hsab, hsrest⟩ := hsa
    obtain ⟨⟨rfl, htab⟩, htrest⟩ := hta
    rw [evalAlts_cons] at hev ⊢
    split at hev
    · rename_i heq
      simp only [heq, ↓reduceIte]
      exact hEval ab ab' v (by simp [Code.altsSize]; omega) hsab htab hev
    · rename_i hne
      simp only [hne, ↓reduceIte]
      exact evalAlts_trap_fwd_rel
        (fun b b' w hsz => hEval b b' w (by simp [Code.altsSize]; omega))
        hsrest hsd htrest htd hev

private theorem evalAlts_trap_match_fwd_rel {P P' : Program} {sum : ConstCtorSummary}
    {env : CtorTrackEnv} {ck : CtorKey} {k : Nat} {ρ : Env} {J' J : List JEntry} :
    ∀ {alts alts' : List Alt} {d d' : Option Code} {v : Val},
      (∀ (b b' : Code) (w : Val),
        b'.size < Code.altsSize alts' + Code.optSize d' + 2 →
        checkConstCtorCode sum env b = true →
        checkTrapDeadArmsCode env b b' = true →
        eval P k ρ J b = .ok w →
        eval P' k ρ J' b' = .ok w) →
      checkConstCtorMatchAlts sum env ck alts d = true →
      checkTrapDeadArmsMatchAlts env ck false alts alts' d d' = true →
      evalAlts P k ρ J ck alts d = .ok v →
      evalAlts P' k ρ J' ck alts' d' = .ok v
  | [], [], d, d', v, hEval, hsm, htm, hev => by
    cases d <;> cases d'
    · rw [evalAlts_nil] at hev; cases hev
    · simp [checkTrapDeadArmsMatchAlts] at htm
    · simp [checkTrapDeadArmsMatchAlts] at htm
    · rename_i c c'
      simp only [checkConstCtorMatchAlts] at hsm
      simp only [checkTrapDeadArmsMatchAlts, Bool.false_and, Bool.false_or] at htm
      rw [evalAlts_nil] at hev ⊢
      exact hEval c c' v (by simp [Code.altsSize, Code.optSize]) hsm htm hev
  | [], _ :: _, _, _, _, _, _, htm, _ => by simp [checkTrapDeadArmsMatchAlts] at htm
  | _ :: _, [], _, _, _, _, _, htm, _ => by simp [checkTrapDeadArmsMatchAlts] at htm
  | .mk ak ab :: rest, .mk ak' ab' :: rest', d, d', v, hEval, hsm, htm, hev => by
    unfold checkTrapDeadArmsMatchAlts at htm
    split at htm
    · rename_i hkEq
      obtain rfl := beq_iff_eq.mp hkEq
      unfold checkConstCtorMatchAlts at hsm
      rw [evalAlts_cons] at hev ⊢
      by_cases hck : ak = ck
      · subst hck
        simp only [↓reduceIte] at hev ⊢
        simp only [beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte,
          Bool.and_eq_true] at hsm htm
        exact hEval ab ab' v (by simp [Code.altsSize]; omega) hsm htm.1 hev
      · have hbf : (ak == ck) = false := beq_false_of_ne hck
        simp only [hck, ↓reduceIte] at hev ⊢
        simp only [hbf, Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true] at hsm htm
        exact evalAlts_trap_match_fwd_rel
          (fun b b' w hsz => hEval b b' w (by simp [Code.altsSize]; omega))
          hsm htm.2 hev
    · cases htm

private theorem eval_trap_fwd_step {P P' : Program} {sum : ConstCtorSummary}
    (hProg : checkTrapDeadArmsProgram P P' sum = true)
    {k : Nat} (ih : SimTrapFwdIH P P' sum k) :
    ∀ (ρ : Env) (env : CtorTrackEnv) (J' J : List JEntry) (c c' : Code) (v : Val),
      EnvMatchesTrack P.known ρ env →
      checkConstCtorCode sum env c = true →
      checkTrapDeadArmsCode env c c' = true →
      JStackTrap P.known sum J' J →
      eval P k ρ J c = .ok v →
      eval P' k ρ J' c' = .ok v
  | ρ, env, J', J, c, .bind x' r' rest', v, htrack, hsum, htrap, hJ, heval => by
      obtain ⟨hknown, hctors, _, _, _, _⟩ := checkTrapDeadArmsProgram_spec hProg
      cases c with
      | bind x r rest =>
        unfold checkTrapDeadArmsCode at htrap
        unfold checkConstCtorCode at hsum
        simp only [Bool.and_eq_true, decide_eq_true_eq] at htrap hsum
        obtain ⟨⟨rfl, rfl⟩, htrapRest⟩ := htrap
        obtain ⟨hsumR, hsumRest⟩ := hsum
        cases r with
        | call g as =>
          rw [eval_bindCall] at heval ⊢
          obtain ⟨vs, hvsO, hcallCont⟩ := result_bind_ok_inv heval
          have hvs := result_ofOption_ok_inv hvsO
          obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv hcallCont
          have hArgs : ArgsMatchSummary P.known sum g vs :=
            argsMatchSummary_of_check htrack hsumR hvs
          rw [hvs]
          simp only [Result.ofOption, Result.bind_ok,
            evalCall_trap_fwd_step hProg ih hArgs hval]
          have htrack' : EnvMatchesTrack P.known (ρ.insert x val)
              (trackSet env x (trackRhs env (.call g as))) :=
            envMatchesTrack_set htrack x val none (fun _ h => by cases h)
          exact eval_trap_fwd_step hProg ih (ρ.insert x val) _ J' J rest rest' v
            htrack' hsumRest htrapRest hJ hcont
        | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
          rw [eval_bindRhs P k ρ J x _ rest (fun _ _ h => by cases h)] at heval
          rw [eval_bindRhs P' k ρ J' x _ rest' (fun _ _ h => by cases h)]
          obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
          have htrack' : EnvMatchesTrack P.known (ρ.insert x val)
              (trackSet env x (trackRhs env _)) :=
            envMatchesTrack_set htrack x val _ (trackRhs_sound htrack hval)
          rw [evalRhs_eq_of_known_ctors hknown hctors, hval]
          simp only [Result.bind_ok]
          exact eval_trap_fwd_step hProg ih (ρ.insert x val) _ J' J rest rest' v
            htrack' hsumRest htrapRest hJ hcont
      | jp _ _ _ _ _ | case _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap =>
        simp [checkTrapDeadArmsCode] at htrap
  | ρ, env, J', J, c, .jp j' ps' r' b' rest', v, htrack, hsum, htrap, hJ, heval => by
      cases c with
      | jp j ps r b rest =>
        unfold checkTrapDeadArmsCode at htrap
        unfold checkConstCtorCode at hsum
        simp only [Bool.and_eq_true, decide_eq_true_eq] at htrap hsum
        obtain ⟨⟨⟨rfl, rfl, rfl⟩, htrapB⟩, htrapRest⟩ := htrap
        obtain ⟨hsumB, hsumRest⟩ := hsum
        rw [eval_jp] at heval ⊢
        exact eval_trap_fwd_step hProg ih ρ env
          ({ id := j, charged := false, env := ρ, params := ps, body := b', isRec := r } :: J')
          ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := r } :: J)
          rest rest' v htrack hsumRest htrapRest
          (.cons rfl rfl rfl rfl rfl htrack hsumB htrapB hJ) heval
      | bind _ _ _ | case _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap =>
        simp [checkTrapDeadArmsCode] at htrap
  | ρ, env, J', J, c, .case x' alts' d', v, htrack, hsum, htrap, hJ, heval => by
      obtain ⟨hknown, _, _, _, _, _⟩ := checkTrapDeadArmsProgram_spec hProg
      cases c with
      | case x alts d =>
        unfold checkTrapDeadArmsCode at htrap
        split at htrap
        · rename_i hxEq
          obtain rfl := beq_iff_eq.mp hxEq
          unfold checkConstCtorCode at hsum
          rw [eval_case] at heval ⊢
          obtain ⟨xv, hxO, hev1⟩ := result_bind_ok_inv heval
          have hx := result_ofOption_ok_inv hxO
          rw [hx]
          simp only [Result.ofOption, Result.bind_ok, hknown]
          cases hct : xv.asCtor P.known with
          | none => simp [hct] at hev1
          | some pair =>
            rcases pair with ⟨key, _⟩
            simp only [hct] at hev1 ⊢
            cases htrk : trackGet env x with
            | none =>
              simp only [htrk, Bool.and_eq_true] at hsum htrap
              exact evalAlts_trap_fwd_rel
                (fun b b' w hsz hs ht hevB => by
                  have hbDec : b'.size + jweight J' < Code.size (.case x alts' d') + jweight J' := by
                    simp only [Code.size]; omega
                  exact eval_trap_fwd_step hProg ih ρ env J' J b b' w htrack hs ht hJ hevB)
                hsum.1 hsum.2 htrap.1 htrap.2 hev1
            | some ck =>
              simp only [htrk] at hsum htrap
              obtain ⟨xv', fs', hxv', hct'⟩ := htrack x ck htrk
              rw [hx, Option.some.injEq] at hxv'
              subst hxv'
              rw [hct, Option.some.injEq, Prod.mk.injEq] at hct'
              obtain ⟨rfl, _⟩ := hct'
              exact evalAlts_trap_match_fwd_rel
                (fun b b' w hsz hs ht hevB => by
                  have hbDec : b'.size + jweight J' < Code.size (.case x alts' d') + jweight J' := by
                    simp only [Code.size]; omega
                  exact eval_trap_fwd_step hProg ih ρ env J' J b b' w htrack hs ht hJ hevB)
                hsum htrap hev1
        · cases htrap
      | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap =>
        simp [checkTrapDeadArmsCode] at htrap
  | ρ, _, J', J, c, .jmp j' as', v, _, _, htrap, hJ, heval => by
      cases c with
      | jmp j as =>
        unfold checkTrapDeadArmsCode at htrap
        simp only [decide_eq_true_eq] at htrap
        obtain ⟨rfl, rfl⟩ := htrap
        rw [eval_jmp] at heval
        obtain ⟨⟨e, rest⟩, hluO, hev1⟩ := result_bind_ok_inv heval
        have hlu := result_ofOption_ok_inv hluO
        obtain ⟨vs, hvsO, hev2⟩ := result_bind_ok_inv hev1
        have hvs := result_ofOption_ok_inv hvsO
        obtain ⟨e', rest', envJ, hlu', hid, hch, hps, hrec, henv, htrackJ, hsumB, htrapB, hrestRel⟩ :=
          lookupJ_trap_fwd hJ hlu
        rw [eval_jmp_of P' k ρ J' hlu' hvs]
        unfold jumpTo at hev2 ⊢
        rw [hps, hch, henv]
        split at hev2
        · rename_i hlen
          simp only [hlen, ↓reduceIte]
          have htrackAfter : EnvMatchesTrack P.known (bindAll e.env e.params vs) (clearTrack envJ e.params) :=
            envMatchesTrack_bindAll_clear htrackJ hlen
          have hAfter : JStackTrap P.known sum (e'.after rest') (e.after rest) := by
            unfold JEntry.after
            rw [hrec]
            split
            · exact .cons hid rfl hps rfl henv htrackJ hsumB htrapB hrestRel
            · exact hrestRel
          cases hce : e.charged with
          | true =>
            rw [hce] at hev2
            simp only [↓reduceIte] at hev2 ⊢
            cases k with
            | zero => simp [later] at hev2
            | succ k' =>
              simp only [later] at hev2 ⊢
              exact (ih k' (by omega)).2 _ _ _ _ e.body e'.body v htrackAfter hsumB htrapB hAfter hev2
          | false =>
            rw [hce] at hev2
            simp only [Bool.false_eq_true, ↓reduceIte] at hev2 ⊢
            have hw : e'.body.size + jweight (e'.after rest') < Code.size (.jmp j as) + jweight J' := by
              have hlw := lookupJ_weight j hlu'
              rw [JEntry.jweight_after]
              simp only [Code.size, JEntry.weight, hch, hce, Bool.false_eq_true, ↓reduceIte] at hlw ⊢
              omega
            exact eval_trap_fwd_step hProg ih _ _ _ _ e.body e'.body v htrackAfter hsumB htrapB hAfter hev2
        · cases hev2
      | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | ret _ | tcall _ _ | trap =>
        simp [checkTrapDeadArmsCode] at htrap
  | ρ, _, _, _, c, .ret a', v, _, _, htrap, _, heval => by
      cases c with
      | ret a =>
        unfold checkTrapDeadArmsCode at htrap
        simp only [decide_eq_true_eq] at htrap; subst htrap
        rw [eval_ret] at heval ⊢; exact heval
      | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | jmp _ _ | tcall _ _ | trap =>
        simp [checkTrapDeadArmsCode] at htrap
  | ρ, env, _, _, c, .tcall g' as', v, htrack, hsum, htrap, _, heval => by
      cases c with
      | tcall g as =>
        unfold checkTrapDeadArmsCode at htrap
        unfold checkConstCtorCode at hsum
        simp only [decide_eq_true_eq] at htrap
        obtain ⟨rfl, rfl⟩ := htrap
        rw [eval_tcall] at heval ⊢
        obtain ⟨vs, hvsO, hcall⟩ := result_bind_ok_inv heval
        have hvs := result_ofOption_ok_inv hvsO
        have hArgs : ArgsMatchSummary P.known sum g vs :=
          argsMatchSummary_of_check htrack hsum hvs
        rw [hvs]
        simp only [Result.ofOption, Result.bind_ok]
        exact evalCall_trap_fwd_step hProg ih hArgs hcall
      | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | jmp _ _ | ret _ | trap =>
        simp [checkTrapDeadArmsCode] at htrap
  | _, _, _, _, c, .trap, _, _, _, htrap, _, heval => by
      cases c with
      | trap => rw [eval_trap] at heval; cases heval
      | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | jmp _ _ | ret _ | tcall _ _ =>
        simp [checkTrapDeadArmsCode] at htrap
termination_by _ _ J' _ _ c' _ _ _ _ _ _ => c'.size + jweight J'
decreasing_by
  all_goals first
    | exact hw
    | exact hbDec
    | (simp only [Code.size]; omega)
    | (simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)

private theorem sim_trap_fwd_strong {P P' : Program} {sum : ConstCtorSummary}
    (hProg : checkTrapDeadArmsProgram P P' sum = true) :
    ∀ k, SimTrapFwdIH P P' sum k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro j hjk
    have ihJ : SimTrapFwdIH P P' sum j := ih j hjk
    exact ⟨fun _ _ _ hArgs hev => evalCall_trap_fwd_step hProg ihJ hArgs hev,
           fun ρ env J' J c c' v htr hs ht hJ hev =>
             eval_trap_fwd_step hProg ihJ ρ env J' J c c' v htr hs ht hJ hev⟩

/-- **Certified Forward Simulation Theorem for Dead-Arm Trapping**:
under `checkTrapDeadArmsProgram P P' sum = true`, for any call `f` whose arguments `vs`
satisfy `sum`, every successful evaluation of `P` is an identical evaluation of `P'`
at the exact same clock `k` and exact same value `v`. -/
theorem evalCall_trapDeadArms_fwd {P P' : Program} {sum : ConstCtorSummary}
    (hProg : checkTrapDeadArmsProgram P P' sum = true)
    {k : Nat} {f : FunId} {vs : List Val} {v : Val}
    (hArgs : ArgsMatchSummary P.known sum f vs)
    (heval : evalCall P k f vs = .ok v) :
    evalCall P' k f vs = .ok v :=
  evalCall_trap_fwd_step hProg (sim_trap_fwd_strong hProg k) hArgs heval

/-- **Export Forward Simulation Corollary for Dead-Arm Trapping**:
for any export `e ∈ P.exports`, `sum e i = none` on all parameters, so forward simulation
holds unconditionally for arbitrary arguments `vs`. -/
theorem evalCall_trapDeadArms_export_fwd {P P' : Program} {sum : ConstCtorSummary}
    (hProg : checkTrapDeadArmsProgram P P' sum = true)
    {k : Nat} {e : FunId} {vs : List Val} {v : Val}
    (hexp : e ∈ P.exports)
    (heval : evalCall P k e vs = .ok v) :
    evalCall P' k e vs = .ok v := by
  have heval' := heval
  rw [evalCall_eq] at heval'
  cases hPf : P.fun? e with
  | none => rw [hPf] at heval'; cases heval'
  | some fd =>
    rw [hPf] at heval'
    simp only [Result.ofOption, Result.bind_ok, callFun] at heval'
    split at heval'
    · rename_i hlen
      have hsumP := (checkTrapDeadArmsProgram_spec hProg).2.2.2.1
      have hExpNone := (checkConstCtorSummary_spec hsumP).1 e hexp fd hPf
      have hArgs : ArgsMatchSummary P.known sum e vs := by
        intro i vi ck hvi hsi
        have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hvi).1
        rw [hlen] at hi
        rw [hExpNone i hi] at hsi
        cases hsi
      exact evalCall_trapDeadArms_fwd hProg hArgs heval
    · cases heval'

/-! ### Exact Backward Soundness & Bidirectional Export Equivalence for Dead-Arm Trapping -/

/-- Join-stack relation for dead-arm trapping backward soundness (no summary assumption needed). -/
inductive JStackTrapBwd : List JEntry → List JEntry → Prop where
  | nil : JStackTrapBwd [] []
  | cons {e' e : JEntry} {J' J : List JEntry} {env : CtorTrackEnv}
      (hid : e'.id = e.id)
      (hch : e'.charged = e.charged)
      (hps : e'.params = e.params)
      (hrec : e'.isRec = e.isRec)
      (henv : e'.env = e.env)
      (htrap : checkTrapDeadArmsCode env e.body e'.body = true)
      (hrest : JStackTrapBwd J' J) :
      JStackTrapBwd (e' :: J') (e :: J)

private theorem lookupJ_trap_bwd {j : JoinId} :
    ∀ {J' J : List JEntry} {e' : JEntry} {rest' : List JEntry},
      JStackTrapBwd J' J →
      lookupJ j J' = some (e', rest') →
      ∃ e rest env,
        lookupJ j J = some (e, rest) ∧
        e'.id = e.id ∧ e'.charged = e.charged ∧ e'.params = e.params ∧
        e'.isRec = e.isRec ∧ e'.env = e.env ∧
        checkTrapDeadArmsCode env e.body e'.body = true ∧
        JStackTrapBwd rest' rest
  | [], [], _, _, .nil, h => by simp [lookupJ] at h
  | e' :: J', e :: J, _, _, .cons hid hch hps hrec henv htrap hrest, h => by
    simp only [lookupJ, hid] at h ⊢
    by_cases heq : e.id = j
    · simp only [heq, ↓reduceIte] at h ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨e, J, _, rfl, hid, hch, hps, hrec, henv, htrap, hrest⟩
    · simp only [heq, ↓reduceIte] at h ⊢
      exact lookupJ_trap_bwd hrest h

private abbrev SimTrapBwdIH (P P' : Program) (k : Nat) : Prop :=
  ∀ j < k,
    (∀ f vs v, evalCall P' j f vs = .ok v → evalCall P j f vs = .ok v) ∧
    (∀ ρ env J' J c c' v,
      checkTrapDeadArmsCode env c c' = true →
      JStackTrapBwd J' J →
      eval P' j ρ J' c' = .ok v →
      eval P j ρ J c = .ok v)

private theorem evalCall_trap_bwd_step {P P' : Program} {sum : ConstCtorSummary}
    (hProg : checkTrapDeadArmsProgram P P' sum = true)
    {k : Nat} (ih : SimTrapBwdIH P P' k)
    {f : FunId} {vs : List Val} {v : Val}
    (heval : evalCall P' k f vs = .ok v) :
    evalCall P k f vs = .ok v := by
  rw [evalCall_eq] at heval
  cases hPf' : P'.fun? f with
  | none => rw [hPf'] at heval; cases heval
  | some fd' =>
    rw [hPf'] at heval
    simp only [Result.ofOption, Result.bind_ok, callFun] at heval
    obtain ⟨_, _, _, _, hbwd, _⟩ := checkTrapDeadArmsProgram_spec hProg
    obtain ⟨fd, hPf, hcf⟩ := hbwd f fd' hPf'
    unfold checkTrapDeadArmsFun at hcf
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
        exact (ih j (by omega)).2 _ _ [] [] fd.body fd'.body v hbody .nil heval
    · cases heval

private theorem evalAlts_trap_bwd_rel {P P' : Program} {env : CtorTrackEnv}
    {k : Nat} {ρ : Env} {J' J : List JEntry} :
    ∀ {alts alts' : List Alt} {d d' : Option Code} {key : CtorKey} {v : Val},
      (∀ (b b' : Code) (w : Val),
        b'.size < Code.altsSize alts' + Code.optSize d' + 2 →
        checkTrapDeadArmsCode env b b' = true →
        eval P' k ρ J' b' = .ok w →
        eval P k ρ J b = .ok w) →
      checkTrapDeadArmsAlts env alts alts' = true →
      checkTrapDeadArmsOpt env d d' = true →
      evalAlts P' k ρ J' key alts' d' = .ok v →
      evalAlts P k ρ J key alts d = .ok v
  | [], [], d, d', key, v, hEval, _, htd, hev => by
    cases d <;> cases d'
    · rw [evalAlts_nil] at hev; cases hev
    · simp [checkTrapDeadArmsOpt] at htd
    · simp [checkTrapDeadArmsOpt] at htd
    · rename_i c c'
      simp only [checkTrapDeadArmsOpt] at htd
      rw [evalAlts_nil] at hev ⊢
      exact hEval c c' v (by simp [Code.altsSize, Code.optSize]) htd hev
  | [], _ :: _, _, _, _, _, _, hta, _, _ => by simp [checkTrapDeadArmsAlts] at hta
  | _ :: _, [], _, _, _, _, _, hta, _, _ => by simp [checkTrapDeadArmsAlts] at hta
  | .mk ak ab :: rest, .mk ak' ab' :: rest', d, d', key, v, hEval, hta, htd, hev => by
    unfold checkTrapDeadArmsAlts at hta
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hta
    obtain ⟨⟨rfl, htab⟩, htrest⟩ := hta
    rw [evalAlts_cons] at hev ⊢
    split at hev
    · rename_i heq
      simp only [heq, ↓reduceIte]
      exact hEval ab ab' v (by simp [Code.altsSize]; omega) htab hev
    · rename_i hne
      simp only [hne, ↓reduceIte]
      exact evalAlts_trap_bwd_rel
        (fun b b' w hsz => hEval b b' w (by simp [Code.altsSize]; omega))
        htrest htd hev

private theorem evalAlts_trap_match_bwd_rel {P P' : Program} {env : CtorTrackEnv}
    {ck : CtorKey} {k : Nat} {ρ : Env} {J' J : List JEntry} :
    ∀ {matched : Bool} {alts alts' : List Alt} {d d' : Option Code} {key : CtorKey} {v : Val},
      (∀ (b b' : Code) (w : Val),
        b'.size < Code.altsSize alts' + Code.optSize d' + 2 →
        checkTrapDeadArmsCode env b b' = true →
        eval P' k ρ J' b' = .ok w →
        eval P k ρ J b = .ok w) →
      checkTrapDeadArmsMatchAlts env ck matched alts alts' d d' = true →
      evalAlts P' k ρ J' key alts' d' = .ok v →
      evalAlts P k ρ J key alts d = .ok v
  | _, [], [], d, d', _, v, hEval, hchk, hev => by
    unfold checkTrapDeadArmsMatchAlts at hchk
    cases d <;> cases d'
    · rw [evalAlts_nil] at hev; cases hev
    · simp at hchk
    · simp at hchk
    · rename_i c c'
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hchk
      rw [evalAlts_nil] at hev ⊢
      dsimp only [] at hev ⊢
      rcases hchk with ⟨_, htr⟩ | hc
      · rw [isTrap_eq_true htr, eval_trap] at hev; cases hev
      · exact hEval c c' v (by simp [Code.altsSize, Code.optSize]) hc hev
  | _, [], _ :: _, _, _, _, _, _, hchk, _ => by simp [checkTrapDeadArmsMatchAlts] at hchk
  | _, _ :: _, [], _, _, _, _, _, hchk, _ => by simp [checkTrapDeadArmsMatchAlts] at hchk
  | _, .mk ak ab :: rest, .mk ak' ab' :: rest', d, d', key, v, hEval, hchk, hev => by
    unfold checkTrapDeadArmsMatchAlts at hchk
    split at hchk
    · rename_i hkEq
      obtain rfl := beq_iff_eq.mp hkEq
      rw [evalAlts_cons] at hev ⊢
      split at hchk
      · simp only [Bool.and_eq_true] at hchk
        obtain ⟨hab, hrest⟩ := hchk
        split at hev
        · rename_i heq
          simp only [heq, ↓reduceIte]
          exact hEval ab ab' v (by simp [Code.altsSize]; omega) hab hev
        · rename_i hne
          simp only [hne, ↓reduceIte]
          exact evalAlts_trap_match_bwd_rel
            (fun b b' w hsz => hEval b b' w (by simp [Code.altsSize]; omega))
            hrest hev
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
        obtain ⟨habOrTrap, hrest⟩ := hchk
        split at hev
        · rename_i heq
          simp only [heq, ↓reduceIte]
          rcases habOrTrap with htr | hab
          · rw [isTrap_eq_true htr, eval_trap] at hev; cases hev
          · exact hEval ab ab' v (by simp [Code.altsSize]; omega) hab hev
        · rename_i hne
          simp only [hne, ↓reduceIte]
          exact evalAlts_trap_match_bwd_rel
            (fun b b' w hsz => hEval b b' w (by simp [Code.altsSize]; omega))
            hrest hev
    · cases hchk

private theorem eval_trap_bwd_step {P P' : Program} {sum : ConstCtorSummary}
    (hProg : checkTrapDeadArmsProgram P P' sum = true)
    {k : Nat} (ih : SimTrapBwdIH P P' k) :
    ∀ (ρ : Env) (env : CtorTrackEnv) (J' J : List JEntry) (c c' : Code) (v : Val),
      checkTrapDeadArmsCode env c c' = true →
      JStackTrapBwd J' J →
      eval P' k ρ J' c' = .ok v →
      eval P k ρ J c = .ok v
  | ρ, env, J', J, c, .bind x' r' rest', v, htrap, hJ, heval => by
      obtain ⟨hknown, hctors, _, _, _, _⟩ := checkTrapDeadArmsProgram_spec hProg
      cases c with
      | bind x r rest =>
        unfold checkTrapDeadArmsCode at htrap
        simp only [Bool.and_eq_true, decide_eq_true_eq] at htrap
        obtain ⟨⟨rfl, rfl⟩, htrapRest⟩ := htrap
        cases r with
        | call g as =>
          rw [eval_bindCall] at heval ⊢
          obtain ⟨vs, hvsO, hcallCont⟩ := result_bind_ok_inv heval
          have hvs := result_ofOption_ok_inv hvsO
          obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv hcallCont
          rw [hvs]
          simp only [Result.ofOption, Result.bind_ok, evalCall_trap_bwd_step hProg ih hval]
          exact eval_trap_bwd_step hProg ih (ρ.insert x val) _ J' J rest rest' v htrapRest hJ hcont
        | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
          rw [eval_bindRhs P' k ρ J' x _ rest' (fun _ _ h => by cases h)] at heval
          rw [eval_bindRhs P k ρ J x _ rest (fun _ _ h => by cases h)]
          obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
          rw [evalRhs_eq_of_known_ctors hknown hctors] at hval
          rw [hval]
          simp only [Result.bind_ok]
          exact eval_trap_bwd_step hProg ih (ρ.insert x val) _ J' J rest rest' v htrapRest hJ hcont
      | jp _ _ _ _ _ | case _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap =>
        simp [checkTrapDeadArmsCode] at htrap
  | ρ, env, J', J, c, .jp j' ps' r' b' rest', v, htrap, hJ, heval => by
      cases c with
      | jp j ps r b rest =>
        unfold checkTrapDeadArmsCode at htrap
        simp only [Bool.and_eq_true, decide_eq_true_eq] at htrap
        obtain ⟨⟨⟨rfl, rfl, rfl⟩, htrapB⟩, htrapRest⟩ := htrap
        rw [eval_jp] at heval ⊢
        exact eval_trap_bwd_step hProg ih ρ env
          ({ id := j, charged := false, env := ρ, params := ps, body := b', isRec := r } :: J')
          ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := r } :: J)
          rest rest' v htrapRest (.cons rfl rfl rfl rfl rfl htrapB hJ) heval
      | bind _ _ _ | case _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap =>
        simp [checkTrapDeadArmsCode] at htrap
  | ρ, env, J', J, c, .case x' alts' d', v, htrap, hJ, heval => by
      obtain ⟨hknown, _, _, _, _, _⟩ := checkTrapDeadArmsProgram_spec hProg
      cases c with
      | case x alts d =>
        unfold checkTrapDeadArmsCode at htrap
        split at htrap
        · rename_i hxEq
          obtain rfl := beq_iff_eq.mp hxEq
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
            cases htrk : trackGet env x with
            | none =>
              simp only [htrk, Bool.and_eq_true] at htrap
              exact evalAlts_trap_bwd_rel
                (fun b b' w hsz ht hevB => by
                  have hbDec : b'.size + jweight J' < Code.size (.case x alts' d') + jweight J' := by
                    simp only [Code.size]; omega
                  exact eval_trap_bwd_step hProg ih ρ env J' J b b' w ht hJ hevB)
                htrap.1 htrap.2 hev1
            | some ck =>
              simp only [htrk] at htrap
              exact evalAlts_trap_match_bwd_rel
                (fun b b' w hsz ht hevB => by
                  have hbDec : b'.size + jweight J' < Code.size (.case x alts' d') + jweight J' := by
                    simp only [Code.size]; omega
                  exact eval_trap_bwd_step hProg ih ρ env J' J b b' w ht hJ hevB)
                htrap hev1
        · cases htrap
      | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap =>
        simp [checkTrapDeadArmsCode] at htrap
  | ρ, _, J', J, c, .jmp j' as', v, htrap, hJ, heval => by
      cases c with
      | jmp j as =>
        unfold checkTrapDeadArmsCode at htrap
        simp only [decide_eq_true_eq] at htrap
        obtain ⟨rfl, rfl⟩ := htrap
        rw [eval_jmp] at heval
        obtain ⟨⟨e', rest'⟩, hlu'O, hev1⟩ := result_bind_ok_inv heval
        have hlu' := result_ofOption_ok_inv hlu'O
        obtain ⟨vs, hvsO, hev2⟩ := result_bind_ok_inv hev1
        have hvs := result_ofOption_ok_inv hvsO
        obtain ⟨e, rest, envJ, hlu, hid, hch, hps, hrec, henv, htrapB, hrestRel⟩ :=
          lookupJ_trap_bwd hJ hlu'
        rw [eval_jmp_of P k ρ J hlu hvs]
        unfold jumpTo at hev2 ⊢
        rw [hps, hch, henv] at hev2
        split at hev2
        · rename_i hlen
          simp only [hlen, ↓reduceIte]
          have hAfter : JStackTrapBwd (e'.after rest') (e.after rest) := by
            unfold JEntry.after
            rw [hrec]
            split
            · exact .cons hid rfl hps rfl henv htrapB hrestRel
            · exact hrestRel
          cases hce : e.charged with
          | true =>
            rw [hce] at hev2
            simp only [↓reduceIte] at hev2 ⊢
            cases k with
            | zero => simp [later] at hev2
            | succ k' =>
              simp only [later] at hev2 ⊢
              exact (ih k' (by omega)).2 _ _ _ _ e.body e'.body v htrapB hAfter hev2
          | false =>
            rw [hce] at hev2
            simp only [Bool.false_eq_true, ↓reduceIte] at hev2 ⊢
            have hw : e'.body.size + jweight (e'.after rest') < Code.size (.jmp j as) + jweight J' := by
              have hlw := lookupJ_weight j hlu'
              rw [JEntry.jweight_after]
              simp only [Code.size, JEntry.weight, hch, hce, Bool.false_eq_true, ↓reduceIte] at hlw ⊢
              omega
            exact eval_trap_bwd_step hProg ih _ _ _ _ e.body e'.body v htrapB hAfter hev2
        · cases hev2
      | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | ret _ | tcall _ _ | trap =>
        simp [checkTrapDeadArmsCode] at htrap
  | ρ, _, _, _, c, .ret a', v, htrap, _, heval => by
      cases c with
      | ret a =>
        unfold checkTrapDeadArmsCode at htrap
        simp only [decide_eq_true_eq] at htrap; subst htrap
        rw [eval_ret] at heval ⊢; exact heval
      | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | jmp _ _ | tcall _ _ | trap =>
        simp [checkTrapDeadArmsCode] at htrap
  | ρ, _, _, _, c, .tcall g' as', v, htrap, _, heval => by
      cases c with
      | tcall g as =>
        unfold checkTrapDeadArmsCode at htrap
        simp only [decide_eq_true_eq] at htrap
        obtain ⟨rfl, rfl⟩ := htrap
        rw [eval_tcall] at heval ⊢
        obtain ⟨vs, hvsO, hcall⟩ := result_bind_ok_inv heval
        have hvs := result_ofOption_ok_inv hvsO
        rw [hvs]
        simp only [Result.ofOption, Result.bind_ok]
        exact evalCall_trap_bwd_step hProg ih hcall
      | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | jmp _ _ | ret _ | trap =>
        simp [checkTrapDeadArmsCode] at htrap
  | _, _, _, _, _, .trap, _, _, _, heval => by
      rw [eval_trap] at heval; cases heval
termination_by _ _ J' _ _ c' _ _ _ _ => c'.size + jweight J'
decreasing_by
  all_goals first
    | exact hw
    | exact hbDec
    | (simp only [Code.size]; omega)
    | (simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)

private theorem sim_trap_bwd_strong {P P' : Program} {sum : ConstCtorSummary}
    (hProg : checkTrapDeadArmsProgram P P' sum = true) :
    ∀ k, SimTrapBwdIH P P' k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro j hjk
    have ihJ : SimTrapBwdIH P P' j := ih j hjk
    exact ⟨fun _ _ _ hev => evalCall_trap_bwd_step hProg ihJ hev,
           fun ρ env J' J c c' v ht hJ hev =>
             eval_trap_bwd_step hProg ihJ ρ env J' J c c' v ht hJ hev⟩

/-- **Exact Backward Soundness Theorem for Dead-Arm Trapping**:
under `checkTrapDeadArmsProgram P P' sum = true`, every successful call in `P'` is an
identical call in `P` at the exact same clock `k` and value `v`. -/
theorem evalCall_trapDeadArms_bwd {P P' : Program} {sum : ConstCtorSummary}
    (hProg : checkTrapDeadArmsProgram P P' sum = true)
    {k : Nat} {f : FunId} {vs : List Val} {v : Val}
    (heval : evalCall P' k f vs = .ok v) :
    evalCall P k f vs = .ok v :=
  evalCall_trap_bwd_step hProg (sim_trap_bwd_strong hProg k) heval

/-- **Exact Bidirectional Export Equivalence for Dead-Arm Trapping**:
under `checkTrapDeadArmsProgram P P' sum = true`, every export `e ∈ P.exports` has
identical successful evaluations in `P'` and `P` for all arguments `vs`. -/
theorem evalCall_trapDeadArms_export_iff {P P' : Program} {sum : ConstCtorSummary}
    (hProg : checkTrapDeadArmsProgram P P' sum = true)
    {k : Nat} {e : FunId} {vs : List Val} {v : Val}
    (hexp : e ∈ P.exports) :
    evalCall P' k e vs = .ok v ↔ evalCall P k e vs = .ok v :=
  ⟨evalCall_trapDeadArms_bwd hProg, evalCall_trapDeadArms_export_fwd hProg hexp⟩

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
    let old := (st.vars[f]).getD x .bot
    let nw := old.join v
    if nw == old then st
    else
      let { reachable, params, rets, vars, jps, changed := _ } := st
      { reachable, params, rets, vars := vars.modify f (fun vm => vm.insert x nw), jps, changed := true }
  else st

private def ConstPropSt.joinParam (st : ConstPropSt) (g idx : Nat) (v : CtorConst) : ConstPropSt :=
  if v == .bot then st
  else if hg : g < st.params.size then
    if hi : idx < (st.params[g]).size then
      let old := (st.params[g])[idx]
      let nw := old.join v
      if nw == old then st
      else
        let { reachable, params, rets, vars, jps, changed := _ } := st
        { reachable, params := params.modify g (fun ps => ps.set! idx nw), rets, vars, jps, changed := true }
    else st
  else st

private def ConstPropSt.joinRet (st : ConstPropSt) (f : FunId) (v : CtorConst) : ConstPropSt :=
  if v == .bot then st
  else if hf : f < st.rets.size then
    let old := st.rets[f]
    let nw := old.join v
    if nw == old then st
    else
      let { reachable, params, rets, vars, jps, changed := _ } := st
      { reachable, params, rets := rets.set! f nw, vars, jps, changed := true }
  else st

private def ConstPropSt.joinJmp (st : ConstPropSt) (f : FunId) (j : JoinId)
    (vs : List CtorConst) : ConstPropSt :=
  if hf : f < st.jps.size then
    match (st.jps[f])[j]? with
    | none =>
      let { reachable, params, rets, vars, jps, changed := _ } := st
      { reachable, params, rets, vars,
        jps := jps.modify f (fun jm => jm.insert j (true, vs.toArray)), changed := true }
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
        let { reachable, params, rets, vars, jps, changed := _ } := st
        let jps' := jps.modify f (fun jm => jm.insert j (true, arr))
        return { reachable, params, rets, vars, jps := jps', changed := true }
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

mutual

private def SigTag.beq : SigTag → SigTag → Bool
  | .bot, .bot => true
  | .irr, .irr => true
  | .natLit, .natLit => true
  | .nat, .nat => true
  | .word w1, .word w2 => w1 == w2
  | .enumTag i1, .enumTag i2 => i1 == i2
  | .mono d1, .mono d2 => d1 == d2
  | .poly d1 fs1, .poly d2 fs2 => d1 == d2 && SigTag.beqList fs1 fs2
  | .any, .any => true
  | _, _ => false

private def SigTag.beqList : List SigTag → List SigTag → Bool
  | [], [] => true
  | a :: as, b :: bs => SigTag.beq a b && SigTag.beqList as bs
  | _, _ => false

end

private instance : BEq SigTag := ⟨SigTag.beq⟩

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
  let { parent, tag, children } := uf
  let id := parent.size
  (id, { parent := parent.push id
         tag := tag.push .bot
         children := children.push [] })

/-- Read-only root lookup without path-compression writes (zero allocation). -/
private def SpecUF.findRoot (uf : SpecUF) (x : Nat) : Nat := Id.run do
  let mut cur := x
  for _ in [0 : uf.parent.size + 1] do
    let p := uf.parent.getD cur cur
    if p == cur then break
    cur := p
  return cur

private def SpecUF.find (uf : SpecUF) (x : Nat) : Nat × SpecUF :=
  let { parent, tag, children } := uf
  let p0 := parent.getD x x
  if p0 == x then
    (x, { parent, tag, children })
  else
    let p1 := parent.getD p0 p0
    if p1 == p0 then
      (p0, { parent, tag, children })
    else Id.run do
      let mut cur := p1
      let mut trail : Array Nat := #[x, p0]
      for _ in [0 : parent.size + 1] do
        let p := parent.getD cur cur
        if p == cur then break
        trail := trail.push cur
        cur := p
      let mut par := parent
      for t in trail do
        if t < par.size then
          par := par.set! t cur
      return (cur, { parent := par, tag, children })

private def SpecUF.fieldChild (uf : SpecUF) (x origD slot : Nat) : Nat × SpecUF :=
  let (r, uf1) := uf.find x
  let key := (origD, slot)
  let cs := uf1.children.getD r []
  match cs.find? (·.1 == key) with
  | some (_, cid) => (cid, uf1)
  | none =>
    let (cid, uf2) := uf1.add
    let { parent, tag, children } := uf2
    let children' :=
      if r < children.size then children.modify r fun cur => (key, cid) :: cur
      else children
    (cid, { parent, tag, children := children' })

private def SpecUF.union (uf0 : SpecUF) (a b : Nat) : Bool × SpecUF := Id.run do
  let mut uf := uf0
  let mut work : List (Nat × Nat) := [(a, b)]
  let mut anyChanged := false
  let limit := uf0.parent.size * 4 + 1
  for _ in [0 : limit] do
    match work with
    | [] => break
    | (x, y) :: rest =>
      work := rest
      let (rx, uf1) := uf.find x
      let (ry, uf2) := uf1.find y
      if rx == ry then
        uf := uf2
      else
        let (lo, hi) := if rx < ry then (rx, ry) else (ry, rx)
        let { parent, tag, children } := uf2
        if hi < parent.size then
          anyChanged := true
          let merged := SigTag.join 10 (tag.getD lo .bot) (tag.getD hi .bot)
          let hiCs := children.getD hi []
          let mut nextLoCs := children.getD lo []
          for (key, hiChild) in hiCs do
            match nextLoCs.find? (·.1 == key) with
            | some (_, loChild) => work := (loChild, hiChild) :: work
            | none => nextLoCs := (key, hiChild) :: nextLoCs
          let parent' := parent.set! hi lo
          let tag' := tag.set! lo merged
          let children' := (children.set! lo nextLoCs).set! hi []
          uf := { parent := parent', tag := tag', children := children' }
        else
          uf := { parent, tag, children }
  return (anyChanged, uf)

private def SpecUF.seedChanged (uf : SpecUF) (x : Nat) (t : SigTag) : Bool × SpecUF :=
  match t with
  | .bot => (false, uf)
  | _ =>
    let (r, uf1) := uf.find x
    let { parent, tag, children } := uf1
    if r < tag.size then
      let cur := tag.getD r .bot
      let nw := SigTag.join 10 cur t
      if nw == cur then (false, { parent, tag, children })
      else (true, { parent, tag := tag.set! r nw, children })
    else (false, { parent, tag, children })

private def SpecUF.seed (uf : SpecUF) (x : Nat) (t : SigTag) : SpecUF :=
  (uf.seedChanged x t).2

private def SpecUF.seedDeepChanged (uf : SpecUF) : Nat → Nat → SigTag → Bool × SpecUF
  | 0, _, _ => (false, uf)
  | _ + 1, _, .bot => (false, uf)
  | fuel + 1, x, t =>
    let (ch0, uf1) := uf.seedChanged x t
    match t with
    | .poly d fs => Id.run do
      let mut cur := uf1
      let mut ch := ch0
      for (ft, slot) in fs.zipIdx do
        match ft with
        | .bot => ()
        | _ =>
          let (cid, cur1) := cur.fieldChild x d slot
          let (ch1, cur2) := cur1.seedDeepChanged fuel cid ft
          ch := ch || ch1
          cur := cur2
      return (ch, cur)
    | _ => (ch0, uf1)

private def SpecUF.seedDeep (uf : SpecUF) (fuel : Nat) (x : Nat) (t : SigTag) : SpecUF :=
  (uf.seedDeepChanged fuel x t).2

/-- Single-pass path compression over all nodes. Because `union` always links
`hi → lo` with `lo < hi`, scanning `0 .. n-1` guarantees `par[p]` is already
the root before `i` reads it. -/
private def SpecUF.compressAll (uf : SpecUF) : SpecUF := Id.run do
  let { parent, tag, children } := uf
  let mut par := parent
  let n := par.size
  for i in [0 : n] do
    let p := par[i]!
    if p != i then
      let r := par.getD p p
      if r != p then
        par := par.set! i r
  return { parent := par, tag, children }

/-- Read-only cycle-guarded signature extraction (zero `uf.parent` copying). -/
private def SpecUF.extractSigReadOnly (m : MonoMeta) (uf : SpecUF)
    (visited : List Nat) : Nat → Nat → SigTag
  | 0, _ => .any
  | fuel + 1, id =>
    let r := uf.findRoot id
    if visited.contains r then .any
    else
      match uf.tag.getD r .bot with
      | .poly d _ =>
        let ar := m.trackedArity.getD d 0
        let cs := uf.children.getD r []
        let vis' := r :: visited
        let fs := (List.range ar).map fun slot =>
          match cs.find? (·.1 == (d, slot)) with
          | some (_, cid) => uf.extractSigReadOnly m vis' fuel cid
          | none => .bot
        .poly d fs
      | t => t

private def SpecUF.extractMemoAux (m : MonoMeta) (uf : SpecUF) :
    Nat → Nat → Array (Option SigTag) → Array Bool →
    SigTag × Bool × Array (Option SigTag) × Array Bool
  | 0, _, memo, inStack => (.any, true, memo, inStack)
  | fuel + 1, id, memo, inStack =>
    let r := uf.findRoot id
    if hr : r < memo.size then
      match memo[r] with
      | some sig => (sig, false, memo, inStack)
      | none =>
        if inStack.getD r false then
          (.any, true, memo, inStack)
        else
          match uf.tag.getD r .bot with
          | .poly d _ =>
            let ar := m.trackedArity.getD d 0
            let cs := uf.children.getD r []
            let inStack1 := inStack.set! r true
            let (fs, cyclic, memo1, inStack2) := Id.run do
              let mut out : Array SigTag := Array.emptyWithCapacity ar
              let mut cyc := false
              let mut mm := memo
              let mut ins := inStack1
              for slot in [0 : ar] do
                match cs.find? (·.1 == (d, slot)) with
                | some (_, cid) =>
                  let (sg, c, mm', ins') := uf.extractMemoAux m fuel cid mm ins
                  out := out.push sg
                  cyc := cyc || c
                  mm := mm'
                  ins := ins'
                | none =>
                  out := out.push .bot
              return (out.toList, cyc, mm, ins)
            let inStack3 := inStack2.set! r false
            let res := SigTag.poly d fs
            let memo2 := if !cyclic then memo1.set! r (some res) else memo1
            (res, cyclic, memo2, inStack3)
          | t =>
            (t, false, memo.set! r (some t), inStack)
    else
      (uf.tag.getD r .bot, false, memo, inStack)

/-- Extract signatures for every node in `uf` in one memoized pass with cycle guard. -/
private def SpecUF.extractAllSigs (m : MonoMeta) (uf : SpecUF) (fuel : Nat) : Array SigTag := Id.run do
  let n := uf.parent.size
  let mut memo : Array (Option SigTag) := Array.replicate n none
  let mut inStack : Array Bool := Array.replicate n false
  let mut out : Array SigTag := Array.replicate n .bot
  for i in [0 : n] do
    let r := uf.findRoot i
    let (sig, _, mm, ins) := uf.extractMemoAux m fuel r memo inStack
    memo := mm
    inStack := ins
    out := out.set! i sig
  return out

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

private def OuterFlow.seedDeepChanged (st : OuterFlow) (fuel : Nat) (k : OuterSlot) (t : SigTag) :
    Bool × OuterFlow :=
  match t with
  | .bot => (false, st)
  | _ =>
    let (id, st1) := st.getOrAdd k
    let (ch, uf') := st1.uf.seedDeepChanged fuel id t
    (ch, { st1 with uf := uf' })

private def OuterFlow.unionKeysChanged (st : OuterFlow) (k1 k2 : OuterSlot) : Bool × OuterFlow :=
  let (i1, st1) := st.getOrAdd k1
  let (i2, st2) := st1.getOrAdd k2
  let (ch, uf') := st2.uf.union i1 i2
  (ch, { st2 with uf := uf' })

private def OuterFlow.seedKeyChanged (st : OuterFlow) (k : OuterSlot) (t : SigTag) : Bool × OuterFlow :=
  let (i, st1) := st.getOrAdd k
  let (ch, uf') := st1.uf.seedChanged i t
  (ch, { st1 with uf := uf' })

private def OuterFlow.seedArgChanged (st : OuterFlow) (f : FunId) (k : OuterSlot) :
    Arg → Bool × OuterFlow
  | .var z => st.unionKeysChanged k (.var f z)
  | .lit (.nat _) => st.seedKeyChanged k .natLit
  | .erased => st.seedKeyChanged k .irr
  | _ => (false, st)

private def OuterFlow.unionFieldArgChanged (st : OuterFlow) (f : FunId) (ownerVar : Var)
    (origD slot : Nat) (a : Arg) : Bool × OuterFlow :=
  let (oid, st1) := st.getOrAdd (.var f ownerVar)
  let (cid, uf1) := st1.uf.fieldChild oid origD slot
  let st2 : OuterFlow := { st1 with uf := uf1 }
  match a with
  | .var z =>
    let (zid, st3) := st2.getOrAdd (.var f z)
    let (ch, uf') := st3.uf.union cid zid
    (ch, { st3 with uf := uf' })
  | .lit (.nat _) =>
    let (ch, uf') := st2.uf.seedChanged cid .natLit
    (ch, { st2 with uf := uf' })
  | .erased =>
    let (ch, uf') := st2.uf.seedChanged cid .irr
    (ch, { st2 with uf := uf' })
  | _ => (false, st2)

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

private def outerFieldCode (m : MonoMeta) (f : FunId) : Code → Bool × OuterFlow → Bool × OuterFlow
  | .bind y r k, (ch0, st0) =>
    let (ch1, st1) := Id.run do
      let mut ch := ch0
      let mut st := st0
      match r with
      | .ctor c as =>
        if let some (d, ci) := m.ctorData? c.key then
          if m.pollutedData.contains d then
            for (a, fi) in as.zipIdx do
              if m.selfRecFields.contains (d, ci, fi) then
                if let .var z := a then
                  let (c', s') := st.unionKeysChanged (.var f y) (.var f z)
                  ch := ch || c'; st := s'
              else if let some slot := m.fieldSlot[(d, ci, fi)]? then
                let (c', s') := st.unionFieldArgChanged f y d slot a
                ch := ch || c'; st := s'
          else
            for (a, fi) in as.zipIdx do
              if !m.selfRecFields.contains (d, ci, fi) then
                let (c', s') := st.seedArgChanged f (.monoField d ci fi) a
                ch := ch || c'; st := s'
      | .proj z c fi =>
        if let some (d, ci) := m.ctorData? c then
          if m.pollutedData.contains d then
            if m.selfRecFields.contains (d, ci, fi) then
              let (c', s') := st.unionKeysChanged (.var f y) (.var f z)
              ch := ch || c'; st := s'
            else if let some slot := m.fieldSlot[(d, ci, fi)]? then
              let (c', s') := st.unionFieldArgChanged f z d slot (.var y)
              ch := ch || c'; st := s'
          else if m.selfRecFields.contains (d, ci, fi) then
            let (c', s') := st.seedKeyChanged (.var f y) (.mono d)
            ch := ch || c'; st := s'
          else
            let (c', s') := st.unionKeysChanged (.var f y) (.monoField d ci fi)
            ch := ch || c'; st := s'
      | _ => ()
      return (ch, st)
    outerFieldCode m f k (ch1, st1)
  | .jp _ _ _ b k, acc => outerFieldCode m f k (outerFieldCode m f b acc)
  | .case _ alts d, acc => outerFieldOpt m f d (outerFieldAlts m f alts acc)
  | _, acc => acc

private def outerFieldAlts (m : MonoMeta) (f : FunId) :
    List Alt → Bool × OuterFlow → Bool × OuterFlow
  | [], acc => acc
  | .mk _ b :: rest, acc => outerFieldAlts m f rest (outerFieldCode m f b acc)

private def outerFieldOpt (m : MonoMeta) (f : FunId) :
    Option Code → Bool × OuterFlow → Bool × OuterFlow
  | none, acc => acc
  | some c, acc => outerFieldCode m f c acc

end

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

private def LocalFlow.seedDeepChanged (st : LocalFlow) (fuel : Nat) (k : LocalSlot) (t : SigTag) :
    Bool × LocalFlow :=
  match t with
  | .bot => (false, st)
  | _ =>
    let (id, st1) := st.getOrAdd k
    let (ch, uf') := st1.uf.seedDeepChanged fuel id t
    (ch, { st1 with uf := uf' })

private abbrev RetCache := Std.HashMap (FunId × String) (Nat × SigTag)

private def extractLocalArgSig (m : MonoMeta) (st : LocalFlow) : Arg → SigTag
  | .var z => match st.slots[LocalSlot.var z]? with
    | some id => st.uf.extractSigReadOnly m [] 10 id
    | none => .bot
  | .lit (.nat _) => .natLit
  | .erased => .irr
  | _ => .bot

mutual

private def localCallPropCode (m : MonoMeta) (selfF : FunId)
    (onCallee : FunId → List SigTag → RetCache → SigTag × RetCache) :
    Code → LocalFlow × RetCache × Bool → LocalFlow × RetCache × Bool
  | .bind y r k, (st, cache, ch) =>
    let (st1, cache1, ch1) := match r with
      | .call g as =>
        if g != selfF then
          let gArgSigs := as.map (extractLocalArgSig m st)
          let (retSig, cache') := onCallee g gArgSigs cache
          if retSig.isConcrete 12 then
            let (c', st') := st.seedDeepChanged 10 (.var y) retSig
            (st', cache', ch || c')
          else (st, cache', ch)
        else (st, cache, ch)
      | _ => (st, cache, ch)
    localCallPropCode m selfF onCallee k (st1, cache1, ch1)
  | .jp _ _ _ b k, acc =>
    localCallPropCode m selfF onCallee k (localCallPropCode m selfF onCallee b acc)
  | .case _ alts d, acc =>
    localCallPropOpt m selfF onCallee d (localCallPropAlts m selfF onCallee alts acc)
  | .tcall g as, (st, cache, ch) =>
    if g != selfF then
      let gArgSigs := as.map (extractLocalArgSig m st)
      let (retSig, cache') := onCallee g gArgSigs cache
      if retSig.isConcrete 12 then
        let (c', st') := st.seedDeepChanged 10 .ret retSig
        (st', cache', ch || c')
      else (st, cache', ch)
    else (st, cache, ch)
  | _, acc => acc

private def localCallPropAlts (m : MonoMeta) (selfF : FunId)
    (onCallee : FunId → List SigTag → RetCache → SigTag × RetCache) :
    List Alt → LocalFlow × RetCache × Bool → LocalFlow × RetCache × Bool
  | [], acc => acc
  | .mk _ b :: rest, acc =>
    localCallPropAlts m selfF onCallee rest (localCallPropCode m selfF onCallee b acc)

private def localCallPropOpt (m : MonoMeta) (selfF : FunId)
    (onCallee : FunId → List SigTag → RetCache → SigTag × RetCache) :
    Option Code → LocalFlow × RetCache × Bool → LocalFlow × RetCache × Bool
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
  let ufC := st.uf.compressAll
  let sigs := ufC.extractAllSigs m 10
  let mut normArr : Array SigTag := Array.emptyWithCapacity fd.params.length
  for idx in [0:fd.params.length] do
    let s := match st.slots[LocalSlot.param idx]? with
      | some id => sigs.getD id .bot
      | none => .bot
    normArr := normArr.push s
  let retSig := match st.slots[LocalSlot.ret]? with
    | some id => sigs.getD id .bot
    | none => m.shapeSeed (m.cert.fn f).ret
  let mut varMap : Std.HashMap Var SigTag := {}
  for (slot, id) in st.slots.toList do
    if let .var x := slot then
      varMap := varMap.insert x (sigs.getD id .bot)
  return (normArr.toList, varMap, retSig)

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
    let (st1, c1, ch1) := localCallPropCode m f onCallee fd.body (st0, cache0, false)
    let (stFinal, cFinal) :=
      if !ch1 then (st1, c1)
      else
        let st1' := localFieldCode m monoFields fd.body st1
        let (st2, c2, ch2) := localCallPropCode m f onCallee fd.body (st1', c1, false)
        if !ch2 then (st2, c2)
        else
          let st2' := localFieldCode m monoFields fd.body st2
          let (st3, c3, ch3) := localCallPropCode m f onCallee fd.body (st2', c2, false)
          if !ch3 then (st3, c3)
          else (localFieldCode m monoFields fd.body st3, c3)
    let (normSigs, varMap, retSig) := finalizeLocalFlow m f fd stFinal
    (normSigs, varMap, retSig, cFinal)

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

private def buildOuterVarMaps (P : Program) (m : MonoMeta) (outer : OuterFlow)
    (sigs : Array SigTag) : Array (Std.HashMap Var SigTag) := Id.run do
  let mut byFun : Array (Std.HashMap Var SigTag) := Array.replicate P.size {}
  for (slot, id) in outer.slots.toList do
    if let .var f x := slot then
      if f < byFun.size then
        let sig := sigs.getD id .bot
        byFun := byFun.modify f fun mp => mp.insert x sig
  for (f, fd) in P.funList do
    if f < byFun.size then
      byFun := byFun.modify f fun mp0 =>
        fd.params.foldl (init := mp0) fun mp (p, _) =>
          if mp.contains p then mp else mp.insert p (m.shapeSeed ((m.cert.fn f).var p))
  return byFun

private def buildOuterRetSigs (P : Program) (excluded : Std.HashSet FunId)
    (outer : OuterFlow) (sigs : Array SigTag) : Std.HashMap FunId SigTag := Id.run do
  let mut rets : Std.HashMap FunId SigTag := {}
  for (f, _) in P.funList do
    if !excluded.contains f then
      if let some id := outer.slots[OuterSlot.ret f]? then
        let sig := sigs.getD id .bot
        if sig.isConcrete 12 then
          rets := rets.insert f sig
  return rets

private def buildMonoFieldSigs (outer : OuterFlow) (sigs : Array SigTag) : MonoFieldSigs := Id.run do
  let mut mp : MonoFieldSigs := {}
  for (slot, id) in outer.slots.toList do
    if let .monoField d ci fi := slot then
      let sig := sigs.getD id .bot
      if sig.isConcrete 12 then
        mp := mp.insert (d, ci, fi) sig
  return mp

private def extractOuterTables (P : Program) (m : MonoMeta) (excluded : Std.HashSet FunId)
    (outer : OuterFlow) :
    OuterFlow × Array (Std.HashMap Var SigTag) × Std.HashMap FunId SigTag × MonoFieldSigs :=
  let outerC := { outer with uf := outer.uf.compressAll }
  let sigs := outerC.uf.extractAllSigs m 10
  (outerC, buildOuterVarMaps P m outerC sigs, buildOuterRetSigs P excluded outerC sigs,
    buildMonoFieldSigs outerC sigs)

private def mergeVarSigs (a b : Std.HashMap Var SigTag) : Std.HashMap Var SigTag :=
  b.fold (init := a) fun acc v tb =>
    if tb.isConcrete 12 then
      match acc[v]? with
      | some ta =>
        if ta.isConcrete 12 then acc.insert v (SigTag.join 10 ta tb)
        else acc.insert v tb
      | none => acc.insert v tb
    else acc

private def joinVarSigMap (ls : Std.HashMap Var SigTag) (y : Var) (t : SigTag) :
    Std.HashMap Var SigTag :=
  let old := ls.getD y .bot
  let nw := SigTag.join 10 old t
  if nw == old then ls else ls.insert y nw

private def setVarSigIfChanged (ls : Std.HashMap Var SigTag) (y : Var) (t : SigTag) :
    Std.HashMap Var SigTag :=
  match ls[y]? with
  | some old => if old == t then ls else ls.insert y t
  | none => ls.insert y t

private def stepLocalSigRhs (P : Program) (m : MonoMeta) (monoFields : MonoFieldSigs)
    (ls : Std.HashMap Var SigTag) (y : Var) : Rhs → Std.HashMap Var SigTag
  | .arg a =>
    let t := argSigFromMap ls a
    if t.isConcrete 12 then joinVarSigMap ls y t else ls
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
        joinVarSigMap ls y (.poly d fs)
      else setVarSigIfChanged ls y (.mono d)
    | none =>
      match m.ctorEnum? c.key with
      | some ind => setVarSigIfChanged ls y (.enumTag ind)
      | none => ls
  | .proj z c fi =>
    match m.ctorData? c with
    | some (d, ci) =>
      if m.pollutedData.contains d then
        if m.selfRecFields.contains (d, ci, fi) then
          let zt := ls.getD z .bot
          if zt.isConcrete 12 then joinVarSigMap ls y zt else ls
        else
          match m.fieldSlot[(d, ci, fi)]?, ls.getD z .bot with
          | some slot, .poly d' fs =>
            if d' == d then
              let ft := fs.getD slot .bot
              if ft.isConcrete 12 then joinVarSigMap ls y ft else ls
            else ls
          | _, _ => ls
      else if m.selfRecFields.contains (d, ci, fi) then
        joinVarSigMap ls y (.mono d)
      else
        match monoFields[(d, ci, fi)]? with
        | some ft =>
          if ft.isConcrete 12 then joinVarSigMap ls y ft else ls
        | none => ls
    | none => ls
  | .prim op _ =>
    let t := primRetTag P m op
    if t.isConcrete 12 then joinVarSigMap ls y t else ls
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
              if retSig.isConcrete 12 then joinVarSigMap ls y retSig else ls
            (accC, ls')
          | none => (acc, ls)
        else
          let retSig := effRetSigs.getD g (m.shapeSeed (m.cert.fn g).ret)
          let ls' :=
            if retSig.isConcrete 12 then joinVarSigMap ls y retSig else ls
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
  analyzeCache : Std.HashMap (FunId × String) (List SigTag × Std.HashMap Var SigTag × SigTag) := {}

private def analyzeForSpec (P : Program) (m : MonoMeta) (smallPoly : Std.HashSet FunId)
    (monoFields : MonoFieldSigs) (effRetSigs : Std.HashMap FunId SigTag)
    (g : FunId) (fdG : Fun) (argSigs : List SigTag) (st : SpecState) :
    List SigTag × Std.HashMap Var SigTag × SigTag × SpecState :=
  let akey := (g, SigTag.encodeList argSigs)
  match st.analyzeCache[akey]? with
  | some (ns, bs, rs) => (ns, bs, rs, st)
  | none =>
    let (ns, bs, rs, rc') :=
      analyzePolyCallRec P m smallPoly monoFields effRetSigs 8 g fdG argSigs st.retCache
    (ns, bs, rs, { st with retCache := rc', analyzeCache := st.analyzeCache.insert akey (ns, bs, rs) })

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
        let ls1 := if retSig.isConcrete 12 then joinVarSigMap ls y retSig else ls
        let (k', st2) := rewriteCode P m allTargets monoFields effRetSigs onCall ls1 k st1
        (.bind y (.call g' as) k', st2)
      else
        let retSig := effRetSigs.getD g (m.shapeSeed (m.cert.fn g).ret)
        let ls1 := if retSig.isConcrete 12 then joinVarSigMap ls y retSig else ls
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
          let (normSigs, _, retSig, st0) :=
            analyzeForSpec P m smallPoly monoFields effRetSigs g fdG argSigs st
          match st0.cloneCache[(g, SigTag.encodeList normSigs)]? with
          | some cfid' => (cfid', st0.cloneRetSig.getD cfid' retSig, st0)
          | none => (g, retSig, st0)
        | none => (g, fallback, st)
      else (g, fallback, st)
    | none =>
      if polyTargets.contains g then
        match P.fun? g with
        | some fdG =>
          let (normSigs, _, retSig, st0) :=
            analyzeForSpec P m smallPoly monoFields effRetSigs g fdG argSigs st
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
            analyzeCache := st.analyzeCache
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
      let (normSigs, bodySigs, retSig, st0) :=
        analyzeForSpec P m smallPoly monoFields effRetSigs g fdG argSigs st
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
              analyzeCache := st0.analyzeCache
            }
            let (clonedBody, st2) :=
              rewriteCode P m allTargets monoFields effRetSigs
                (specializeCall P m smallPoly polyTargets polyProducers allTargets monoFields effRetSigs maxClones depth (some (g, cfid)))
                bodySigs fdG.body st1
            let clonedFun : Fun := { fdG with key := .spec fdG.key [], body := clonedBody }
            (cfid, retSig, { st2 with funs := st2.funs.insert cfid clonedFun })

/-- Interprocedural constant-nullary-constructor propagation with an explicit fixpoint
iteration budget `maxIters`: replaces unreachable `.case` arms (such as unused
`Mode.meta`/`Mode.source` branches when every reachable caller passes `Mode.anon`, even
when content-addressing shares the enum ID with `Ordering`/`WDefSafety`) with `.trap`,
then prunes newly unreachable functions before shape inference and specialization.
Fails closed returning `(P, 0)` if the fixpoint does not converge within `maxIters`
iterations or if any function id in `P.funs` lies outside `[0, P.size)`.
All reachable function bodies (including `protectedFuns`) are scanned during the fixpoint
so call edges inside executing protected functions propagate their constructor argument
summaries, while protected functions keep return summary `.top` and opaque intrinsic
bodies are not rewritten. -/
private def trapConstCtorCaseArmsWithBudget (P : Program) (protectedFuns : Std.HashSet FunId)
    (extraRoots : List FunId) (maxIters : Nat) : Program × Nat := Id.run do
  let roots := P.exports ++ extraRoots
  if roots.isEmpty then return (P, 0)
  if P.funs.toList.any (fun (f, _) => f ≥ P.size) then return (P, 0)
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
  let mut converged := false
  for _ in [0:maxIters] do
    st := { st with changed := false }
    for (f, fd) in P.funList do
      if st.reachable.getD f false then
        let fParams := st.params.getD f #[]
        for ((p, _), idx) in fd.params.zipIdx do
          st := st.joinVar f p (fParams.getD idx .bot)
        st := stepConstCode P f fd.body st
    if !st.changed then
      converged := true
      break
  -- Fail closed on non-convergence: never trap arms from an incomplete fixpoint.
  if !converged || st.changed then return (P, 0)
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

/-- Interprocedural constant-nullary-constructor propagation using a bounded fixpoint
budget (`max 64 (min 256 (P.size + 1))`), failing closed on non-convergence. -/
private def trapConstCtorCaseArms (P : Program) (protectedFuns : Std.HashSet FunId)
    (extraRoots : List FunId) : Program × Nat :=
  trapConstCtorCaseArmsWithBudget P protectedFuns extraRoots (max 64 (min 256 (P.size + 1)))

/-! ### Fast O(1) `Array`-Backed Monovariant Shape Inference for `runPolyFunSpecialize` -/

private structure MonoSt where
  vars : Array (IxCC.Src.NatMap Shape)
  params : Array (List (Option Shape))
  rets : Array (Option Shape)
  fields : Array (Array (Array (Option Shape)))
  changed : Bool := false
  selfChanged : Bool := false
  retChanged : Bool := false
  fieldsChanged : Bool := false
  nextDirty : Array Bool := #[]

private def MonoSt.touch (st : MonoSt) (ch : Bool) : MonoSt :=
  if ch then { st with changed := true, selfChanged := true } else st

private def MonoSt.markDirty (st : MonoSt) (f : FunId) : MonoSt :=
  if hf : f < st.nextDirty.size then
    if st.nextDirty[f] then st else { st with nextDirty := st.nextDirty.set f true }
  else st

private structure MonoW where
  vm : IxCC.Src.NatMap Shape
  st : MonoSt

private structure MonoCxBase where
  P : Program
  datasArr : Array IxCC.Fir.ShapeInfer.Group
  srcKindMap : Std.HashMap IxCC.Src.CId IxCC.Fir.ShapeInfer.Kind
  boolEnum : Option IxCC.Src.CId

private structure MonoCx where
  base : MonoCxBase
  widen : Bool
  f : FunId
  jps : IxCC.Src.NatMap (List Var)
  paramList : List Var := []

private def monoClassify (srcKindMap : Std.HashMap IxCC.Src.CId IxCC.Fir.ShapeInfer.Kind) :
    CtorKey → IxCC.Fir.ShapeInfer.Kind
  | .clo _ _ => .clo
  | .src cid => srcKindMap.getD cid .other
  | .arr => .other

private def monoJoinFields (widen : Bool) (st : MonoSt) (vm : IxCC.Src.NatMap Shape)
    (d ci : Nat) (as : List Arg) : MonoSt :=
  if hd : d < st.fields.size then
    let ctors := st.fields[d]
    if hci : ci < ctors.size then
      let cur := ctors[ci]
      if cur.size != as.length then st
      else Id.run do
        let mut next := cur
        let mut ch := false
        for (a, i) in as.zipIdx do
          if hi : i < next.size then
            let old := next[i]
            let new := IxCC.Fir.ShapeInfer.joinOpt widen old (IxCC.Fir.ShapeInfer.argShape? vm a)
            if new != old then
              next := next.set i new
              ch := true
        if !ch then return st
        else
          let ctors' := ctors.set ci next
          let fields' := st.fields.set d ctors'
          return { st with fields := fields', changed := true, fieldsChanged := true }
    else st
  else st

private def monoCallArgs (widen : Bool) (w : MonoW) (g : FunId) (as : List Arg) : MonoW :=
  if hg : g < w.st.params.size then
    let cur := w.st.params[g]
    let new := IxCC.Fir.ShapeInfer.joinList widen cur (as.map (IxCC.Fir.ShapeInfer.argShape? w.vm))
    if new == cur then w
    else { w with st := ({ w.st with params := w.st.params.set g new, changed := true }).markDirty g }
  else w

private def monoJoinRet (widen : Bool) (f : FunId) (w : MonoW) (r : Option Shape) : MonoW :=
  match r with
  | none => w
  | some σ =>
    if hf : f < w.st.rets.size then
      match w.st.rets[f] with
      | none =>
        { w with st := { w.st with rets := w.st.rets.set f (some σ), changed := true, retChanged := true } }
      | some old =>
        let new := IxCC.Fir.ShapeInfer.join widen old σ
        if new == old then w
        else { w with st := { w.st with rets := w.st.rets.set f (some new), changed := true, retChanged := true } }
    else w

private def monoJmpArgs (widen : Bool) : List Var → List Arg → MonoW → MonoW
  | p :: ps, a :: as, w =>
    let (vm, ch) := IxCC.Fir.ShapeInfer.setVar widen w.vm p (IxCC.Fir.ShapeInfer.argShape? w.vm a)
    monoJmpArgs widen ps as { vm, st := w.st.touch ch }
  | _, _, w => w

private def monoRhsShape (cx : MonoCx) (w : MonoW) : Rhs → Option Shape × MonoW
  | .arg a => (IxCC.Fir.ShapeInfer.argShape? w.vm a, w)
  | .ctor c as =>
    match monoClassify cx.base.srcKindMap c.key with
    | .clo => (some (.fn .any .any), w)
    | .enum ind => (some (if as.isEmpty then .enum ind else .any), w)
    | .data d ci =>
      let okLen := match w.st.fields[d]?.bind (·[ci]?) with
        | some arr => arr.size == as.length
        | none => false
      if okLen then
        (some (.data d), { w with st := monoJoinFields cx.widen w.st w.vm d ci as })
      else (some .any, w)
    | .other | .listNil | .listCons | .autoStruct _ | .autoOptNone _ | .autoOptSome .. =>
      (some .any, w)
  | .proj y c i =>
    match w.vm.get? y with
    | none => (none, w)
    | some (.data d) =>
      match (cx.base.datasArr[d]?).bind fun g => IxCC.Fir.ShapeInfer.keyIndex c g.ctors 0 with
      | some ci =>
        match w.st.fields[d]?.bind (·[ci]?) |>.bind (·[i]?) with
        | some s => (s, w)
        | none => (some .any, w)
      | none => (some .any, w)
    | some (.natLt a) =>
      if cx.base.P.known.natSucc == some c && i == 0 then (some (.natLt a), w)
      else (some .any, w)
    | some (.word wd) =>
      if cx.base.P.known.natSucc == some c && i == 0 then (some (.natLt wd.size), w)
      else (some .any, w)
    | some σ =>
      if σ.le .nat && cx.base.P.known.natSucc == some c && i == 0 then (some .nat, w)
      else (some .any, w)
  | .prim op as =>
    let w1 := as.foldl (init := w) fun acc a =>
      match a with
      | .var v =>
        match acc.vm.get? v with
        | some (.data _) | some (.enum _) | some .irr =>
          let (vm', ch1) := IxCC.Fir.ShapeInfer.setVar cx.widen acc.vm v (some .any)
          let st1 := acc.st.touch ch1
          let st2 := match cx.paramList.findIdx? (· == v) with
            | some idx =>
              if hf : cx.f < st1.params.size then
                let cur := st1.params[cx.f]
                let next := cur.set idx (some .any)
                if next == cur then st1
                else { st1 with params := st1.params.set cx.f next, changed := true, selfChanged := true }
              else st1
            | none => st1
          { vm := vm', st := st2 }
        | _ => acc
      | _ => acc
    if IxCC.Fir.Shape.isBoolPrim op then
      match cx.base.boolEnum with
      | some ind => (some (.enum ind), w1)
      | none => (some .any, w1)
    else ((IxCC.Fir.ShapeInfer.argShapes? w1.vm as).map (IxCC.Fir.Shape.primShape op), w1)
  | .call g as =>
    let ret? := (w.st.rets[g]?).getD none
    (ret?, monoCallArgs cx.widen w g as)

mutual

private def monoGoCode (cx : MonoCx) : Code → MonoW → MonoW
  | .bind x r k, w =>
    let (s, w1) := monoRhsShape cx w r
    let (vm, ch) := IxCC.Fir.ShapeInfer.setVar cx.widen w1.vm x s
    monoGoCode cx k { vm, st := w1.st.touch ch }
  | .jp _ _ _ body k, w => monoGoCode cx k (monoGoCode cx body w)
  | .jmp j as, w => monoJmpArgs cx.widen (cx.jps.getD j []) as w
  | .case _ alts d, w => monoGoOpt cx d (monoGoAlts cx alts w)
  | .ret a, w => monoJoinRet cx.widen cx.f w (IxCC.Fir.ShapeInfer.argShape? w.vm a)
  | .tcall g as, w =>
    let w1 := monoCallArgs cx.widen w g as
    monoJoinRet cx.widen cx.f w1 ((w1.st.rets[g]?).getD none)
  | .trap, w => w

private def monoGoAlts (cx : MonoCx) : List Alt → MonoW → MonoW
  | [], w => w
  | .mk _ b :: rest, w => monoGoAlts cx rest (monoGoCode cx b w)

private def monoGoOpt (cx : MonoCx) : Option Code → MonoW → MonoW
  | none, w => w
  | some c, w => monoGoCode cx c w

end

mutual

private def monoCollectDepsCode : Code → Std.HashSet FunId × Bool → Std.HashSet FunId × Bool
  | .bind _ r k, acc =>
    let acc1 := match r with
      | .call g _ => (acc.1.insert g, acc.2)
      | .proj _ _ _ => (acc.1, true)
      | _ => acc
    monoCollectDepsCode k acc1
  | .jp _ _ _ b k, acc => monoCollectDepsCode k (monoCollectDepsCode b acc)
  | .case _ alts d, acc => monoCollectDepsOpt d (monoCollectDepsAlts alts acc)
  | .tcall g _, acc => (acc.1.insert g, acc.2)
  | _, acc => acc

private def monoCollectDepsAlts : List Alt → Std.HashSet FunId × Bool → Std.HashSet FunId × Bool
  | [], acc => acc
  | .mk _ b :: rest, acc => monoCollectDepsAlts rest (monoCollectDepsCode b acc)

private def monoCollectDepsOpt : Option Code → Std.HashSet FunId × Bool → Std.HashSet FunId × Bool
  | none, acc => acc
  | some c, acc => monoCollectDepsCode c acc

end

private structure MonoDeps where
  callersOf : Array (List FunId)
  projFuns : Array FunId

private def buildMonoDeps (maxFid : Nat) (funs : List IxCC.Fir.ShapeInfer.FunInfo) : MonoDeps := Id.run do
  let mut callersOf : Array (List FunId) := Array.replicate maxFid []
  let mut projFuns : Array FunId := #[]
  for fi in funs do
    let (callees, hasProj) := monoCollectDepsCode fi.fd.body ({}, false)
    if hasProj then
      projFuns := projFuns.push fi.f
    for g in callees do
      if hg : g < callersOf.size then
        callersOf := callersOf.set g (fi.f :: callersOf[g])
  return { callersOf, projFuns }

private def monoFunPass (cxBase : MonoCxBase) (deps : MonoDeps) (widen : Bool)
    (st0 : MonoSt) (fi : IxCC.Fir.ShapeInfer.FunInfo) : MonoSt :=
  let paramList := fi.fd.params.map (·.1)
  let cx : MonoCx := { base := cxBase, widen, f := fi.f, jps := fi.jps, paramList }
  let curVm := st0.vars.getD fi.f .leaf
  let curPs := st0.params.getD fi.f []
  let stStart : MonoSt := { st0 with selfChanged := false, retChanged := false }
  let (vm, ch) := IxCC.Fir.ShapeInfer.paramVars {} [] widen paramList curPs (curVm, false)
  let w := monoGoCode cx fi.fd.body { vm, st := stStart.touch ch }
  let st1 :=
    if hf : fi.f < w.st.vars.size then
      { w.st with vars := w.st.vars.set fi.f w.vm }
    else w.st
  let st2 := if st1.selfChanged then st1.markDirty fi.f else st1
  if st2.retChanged then
    (deps.callersOf.getD fi.f []).foldl (fun s c => s.markDirty c) st2
  else st2

private def monoFillFast (funs : List IxCC.Fir.ShapeInfer.FunInfo) (st0 : MonoSt) : MonoSt := Id.run do
  let mut params := st0.params
  let mut ch := false
  for fi in funs do
    if hf : fi.f < params.size then
      let cur := params[fi.f]
      if cur.any (·.isNone) then
        params := params.set fi.f (cur.map fun s => some (s.getD .any))
        ch := true
  if ch then return { st0 with params, changed := true }
  let mut vars := st0.vars
  for fi in funs do
    if hf : fi.f < vars.size then
      let vm := vars[fi.f]
      let missing := (fi.jps.toList.flatMap (·.2)).filter fun p => (vm.get? p).isNone
      if !missing.isEmpty then
        vars := vars.set fi.f (missing.foldl (fun m p => m.insert p .any) vm)
        ch := true
  if ch then return { st0 with vars, changed := true }
  let mut fields := st0.fields
  let mut anyNone := false
  for d in [:fields.size] do
    if anyNone then break
    if hd : d < fields.size then
      let ctors := fields[d]
      for ci in [:ctors.size] do
        if hci : ci < ctors.size then
          if ctors[ci].any (·.isNone) then
            anyNone := true
            break
  if anyNone then
    fields := fields.map fun ctors =>
      ctors.map fun fl => fl.map fun s => some (s.getD .any)
    return { st0 with fields, changed := true }
  let mut rets := st0.rets
  for fi in funs do
    if hf : fi.f < rets.size then
      if rets[fi.f].isNone then
        rets := rets.set fi.f (some .any)
        ch := true
  if ch then return { st0 with rets, changed := true }
  return st0

private def monoLoopFastAux (cxBase : MonoCxBase) (deps : MonoDeps)
    (cfg : IxCC.Fir.ShapeInfer.Config) (funs : List IxCC.Fir.ShapeInfer.FunInfo) :
    Nat → Nat → Array Bool → MonoSt → MonoSt
  | 0, _, _, st => st
  | fuel + 1, i, dirty, st =>
    let n := st.vars.size
    let widen := decide (cfg.widenAfter ≤ i)
    let stInit : MonoSt := {
      st with
      changed := false
      selfChanged := false
      retChanged := false
      fieldsChanged := false
      nextDirty := Array.replicate n false
    }
    let st1 := funs.foldl (init := stInit) fun s fi =>
      if dirty.getD fi.f true || s.nextDirty.getD fi.f false then
        monoFunPass cxBase deps widen s fi
      else s
    if st1.changed then
      let nextDirty :=
        if i + 1 == cfg.widenAfter then Array.replicate n true
        else if st1.fieldsChanged then
          deps.projFuns.foldl (init := st1.nextDirty) fun d pf =>
            if hpf : pf < d.size then d.set pf true else d
        else st1.nextDirty
      monoLoopFastAux cxBase deps cfg funs fuel (i + 1) nextDirty st1
    else
      let st2 := monoFillFast funs st1
      if st2.changed then
        monoLoopFastAux cxBase deps cfg funs fuel (i + 1) (Array.replicate n true) st2
      else st1

private def buildMonoSrcKindMap (t : IxCC.Fir.ShapeInfer.Tables) :
    Std.HashMap IxCC.Src.CId IxCC.Fir.ShapeInfer.Kind := Id.run do
  let mut m : Std.HashMap IxCC.Src.CId IxCC.Fir.ShapeInfer.Kind := {}
  for (ind, ks) in t.enums do
    for k in ks do
      if let .src cid := k then
        if !m.contains cid then
          m := m.insert cid (.enum ind)
  for (g, d) in t.datas.zipIdx do
    for ((k, _), ci) in g.ctors.zipIdx do
      if let .src cid := k then
        if !m.contains cid then
          m := m.insert cid (.data d ci)
  return m

/-- O(1) `Array`-backed dirty-worklist monovariant shape inference for the untrusted
polymorphic-container detector (`checkCloneProgram` certifies the resulting program). -/
private def inferMonoFast (P : Program) (cfg : IxCC.Fir.ShapeInfer.Config) : ShapeCert := Id.run do
  let funs := IxCC.Fir.ShapeInfer.funInfos P
  let t0 := IxCC.Fir.ShapeInfer.tables P cfg
  let maxFid := funs.foldl (fun m fi => max m (fi.f + 1)) P.size
  let vars : Array (IxCC.Src.NatMap Shape) := Array.replicate maxFid .leaf
  let mut params : Array (List (Option Shape)) := Array.replicate maxFid []
  for fi in funs do
    if hf : fi.f < params.size then
      let initShape := if P.exports.contains fi.f then some cfg.rootParam else none
      params := params.set fi.f (List.replicate fi.fd.params.length initShape)
  let rets : Array (Option Shape) := Array.replicate maxFid none
  let fields : Array (Array (Array (Option Shape))) :=
    t0.datas.toArray.map fun g =>
      g.ctors.toArray.map fun e => Array.replicate e.2 none
  let st0 : MonoSt := { vars, params, rets, fields }
  let cxBase : MonoCxBase := {
    P
    datasArr := t0.datas.toArray
    srcKindMap := buildMonoSrcKindMap t0
    boolEnum := IxCC.Fir.ShapeInfer.boolEnum? P t0
  }
  let deps := buildMonoDeps maxFid funs
  let stFin := monoLoopFastAux cxBase deps cfg funs cfg.rounds 0 (Array.replicate maxFid true) st0
  let funs' := funs.foldl (init := (.leaf : IxCC.Src.NatMap IxCC.Fir.Shape.FunShapes)) fun m fi =>
    let vm := stFin.vars.getD fi.f .leaf
    let ps := stFin.params.getD fi.f []
    let vm := ((fi.fd.params.map (·.1)).zip ps).foldl (init := vm) fun m e =>
      m.insert e.1 (e.2.getD .any)
    let varsMap := vm.toList.foldl (init := (.leaf : IxCC.Src.NatMap Shape)) fun m e =>
      if e.2 == .any then m else m.insert e.1 e.2
    let joins := fi.jps.toList.foldl (init := (.leaf : IxCC.Src.NatMap (List Shape))) fun m e =>
      m.insert e.1 (e.2.map fun p => varsMap.getD p .any)
    m.insert fi.f
      { params := (fi.fd.params.map (·.1)).map fun x => varsMap.getD x .any
        ret := ((stFin.rets[fi.f]?).getD none).getD .any
        vars := varsMap, joins }
  let datas' := (t0.datas.zip stFin.fields.toList).map fun (g, fls) =>
    { ind := g.ind, params := []
      ctors := (g.ctors.zip fls.toList).map fun (c, fl) => (c.1, fl.toList.map (·.getD .any))
      struct := g.ctors.length == 1 }
  return { funs := funs', datas := datas', enums := t0.enums }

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
  let monoCert := inferMonoFast PBase cfg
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
    let mut fieldCh := false
    for (f, fd) in PBase.funList do
      let (ch', o') := outerFieldCode m f fd.body (fieldCh, outer)
      fieldCh := ch'
      outer := o'
    if !fieldCh then break
  -- Iterative forward propagation: propagate polymorphic return tags into `outer` and
  -- single-signature monomorphic `excluded` helpers (without merging multi-signature ones)
  -- so multi-hop container pipelines receive exact concrete container signatures.
  let (outer0, outerByFun0, outerRetSigs0, monoFields0) := extractOuterTables PBase m excluded outer
  outer := outer0
  let mut outerByFun := outerByFun0
  let mut outerRetSigs := outerRetSigs0
  let mut monoFields := monoFields0
  let mut monoExcBody : Std.HashMap FunId (Std.HashMap Var SigTag) := {}
  let mut monoExcRet : Std.HashMap FunId SigTag := {}
  let mut sigMap : Std.HashMap FunId (Std.HashMap String (List SigTag)) := {}
  let mut effRetSigs : Std.HashMap FunId SigTag := outerRetSigs
  let mut prevMonoSigKeys : Std.HashMap FunId String := {}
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
    let mut outerChanged := false
    if !scanAcc.outerSeeds.isEmpty then
      for (f, y?, sig) in scanAcc.outerSeeds do
        let (ch', o') := match y? with
          | some y => outer.seedDeepChanged 10 (.var f y) sig
          | none => outer.seedDeepChanged 10 (.ret f) sig
        outerChanged := outerChanged || ch'
        outer := o'
      if outerChanged then
        for _ in [0:4] do
          let mut fieldCh := false
          for (f, fd) in PBase.funList do
            let (ch', o') := outerFieldCode m f fd.body (fieldCh, outer)
            fieldCh := ch'
            outer := o'
          if !fieldCh then break
        let (oC, obf, ors, mf) := extractOuterTables PBase m excluded outer
        outer := oC
        outerByFun := obf
        outerRetSigs := ors
        monoFields := mf
    let mut nextMonoBody : Std.HashMap FunId (Std.HashMap Var SigTag) := {}
    let mut nextMonoRet : Std.HashMap FunId SigTag := {}
    let mut nextMonoSigKeys : Std.HashMap FunId String := {}
    let mut rc := scanAcc.retCache
    for (g, mp) in sigMap.toList do
      if mp.size == 1 then
        if let some (sigKey, onlySigs) := mp.toList.head? then
          nextMonoSigKeys := nextMonoSigKeys.insert g sigKey
          if let some fdG := PBase.fun? g then
            let (_, bodySigs, retSig, rc') :=
              analyzePolyCallRec PBase m smallPoly monoFields effRetSigs 8 g fdG onlySigs rc
            rc := rc'
            nextMonoBody := nextMonoBody.insert g bodySigs
            if retSig.isConcrete 12 then
              nextMonoRet := nextMonoRet.insert g retSig
    let monoChanged :=
      nextMonoRet.size != monoExcRet.size ||
      nextMonoSigKeys.size != prevMonoSigKeys.size ||
      nextMonoRet.toList.any (fun (g, s) => monoExcRet[g]? != some s) ||
      nextMonoSigKeys.toList.any (fun (g, k) => prevMonoSigKeys[g]? != some k)
    monoExcBody := nextMonoBody
    monoExcRet := nextMonoRet
    prevMonoSigKeys := nextMonoSigKeys
    if !outerChanged && !monoChanged then break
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

/-! ## 4. Regression Guard Tests (`S3-2`) -/

section PolySplitGuardTests

private def testCtorA : CtorInfo :=
  { key := .src 10, tag := 0, nobj := 0, fieldKinds := [] }

private def testCtorB : CtorInfo :=
  { key := .src 11, tag := 1, nobj := 0, fieldKinds := [] }

private def testHelperFun : Fun :=
  { (default : Fun) with
    params := [(0, .obj)]
    body := .case 0
      [.mk (.src 10) (.ret (.lit (.nat 1))),
       .mk (.src 11) (.ret (.lit (.nat 2)))]
      none }

private def mkProg (fs : List (FunId × Fun)) (sz : Nat) (exps : List FunId) : Program :=
  let base : Program := default
  let m := fs.foldl (init := base.funs) fun acc (f, fd) => acc.insert f fd
  { base with funs := m, size := sz, exports := exps }

-- 1. Protected-caller chain regression (S3-2): export `0` calls helper `1` with `ctorA`
--    and calls protected function `2` (in `protectedFuns`, NOT in `exports`), which calls
--    helper `1` with `ctorB`. `trapConstCtorCaseArms` MUST scan `2`'s body so arm `ctorB`
--    of `1` is NOT trapped, and `checkConstCtorSummary` MUST reject claiming `1.0 = ctorA`.
private def testProtectedCallerNotTrapped : Bool :=
  let fMain : Fun :=
    { (default : Fun) with
      params := [(0, .obj)]
      body :=
        .bind 1 (.ctor testCtorA [])
          (.bind 2 (.call 1 [.var 1])
            (.tcall 2 [.var 0])) }
  let fProt : Fun :=
    { (default : Fun) with
      params := [(0, .obj)]
      body := .bind 1 (.ctor testCtorB []) (.tcall 1 [.var 1]) }
  let P := mkProg [(0, fMain), (1, testHelperFun), (2, fProt)] 3 [0]
  let prot : Std.HashSet FunId := ({} : Std.HashSet FunId).insert 2
  let (P', cnt) := trapConstCtorCaseArms P prot []
  let evalOk :=
    match evalCall P' 10 0 [.lit (.nat 0)] with
    | .ok (.lit (.nat 2)) => true
    | _ => false
  let unsoundSum : ConstCtorSummary := fun f i =>
    if f == 1 && i == 0 then some (.src 10) else none
  cnt == 0 && evalOk && !checkConstCtorSummary P unsoundSum

#guard testProtectedCallerNotTrapped

-- 2a. Non-converging chain with tight budget fails closed (returns `(P, 0)`) and never traps live arm.
private def mkDescendingChainProg (n : Nat) : Program := Id.run do
  -- `0` is helper matching `ctorA | ctorB`;
  -- `1` constructs `ctorB` and tail-calls `0`;
  -- `i` (`2 ≤ i < n - 1`) tail-calls `i - 1`;
  -- `n - 1` (export) calls `0` with `ctorA` then tail-calls `n - 2`.
  let f1 : Fun :=
    { (default : Fun) with
      params := []
      body := .bind 0 (.ctor testCtorB []) (.tcall 0 [.var 0]) }
  let mut fs : List (FunId × Fun) := [(0, testHelperFun), (1, f1)]
  for i in [2 : n - 1] do
    let fi : Fun := { (default : Fun) with params := [], body := .tcall (i - 1) [] }
    fs := (i, fi) :: fs
  let fMain : Fun :=
    { (default : Fun) with
      params := []
      body :=
        .bind 0 (.ctor testCtorA [])
          (.bind 1 (.call 0 [.var 0])
            (.tcall (n - 2) [])) }
  fs := (n - 1, fMain) :: fs
  return mkProg fs n [n - 1]

private def testNonConvergingSmallBudgetFailClosed : Bool :=
  let P := mkDescendingChainProg 6
  let (P', cnt) := trapConstCtorCaseArmsWithBudget P {} [] 2
  let evalOk :=
    match evalCall P' 20 5 [] with
    | .ok (.lit (.nat 2)) => true
    | _ => false
  cnt == 0 && evalOk

#guard testNonConvergingSmallBudgetFailClosed

-- 2b. Descending chain exceeding default iteration cap (`256`) fails closed in `trapConstCtorCaseArms`.
private def testNonConvergingDefaultCapFailClosed : Bool :=
  let P := mkDescendingChainProg 262
  let (P', cnt) := trapConstCtorCaseArms P {} []
  let evalOk :=
    match evalCall P' 300 261 [] with
    | .ok (.lit (.nat 2)) => true
    | _ => false
  cnt == 0 && evalOk

#guard testNonConvergingDefaultCapFailClosed

-- 3. Valid constant-constructor dead-arm trapping passes `checkTrapDeadArmsProgram`,
--    and `checkConstCtorSummary` rejects non-`none` export parameter summaries.
private def testValidDeadArmCertified : Bool :=
  let fMain : Fun :=
    { (default : Fun) with
      params := [(0, .obj)]
      body := .bind 1 (.ctor testCtorA []) (.tcall 1 [.var 1]) }
  let P := mkProg [(0, fMain), (1, testHelperFun)] 2 [0]
  let (P', cnt) := trapConstCtorCaseArms P {} []
  let goodSum : ConstCtorSummary := fun f i =>
    if f == 1 && i == 0 then some (.src 10) else none
  let badExportSum : ConstCtorSummary := fun f i =>
    if f == 0 && i == 0 then some (.src 10) else none
  cnt == 1 &&
  checkTrapDeadArmsProgram P P' goodSum &&
  !checkConstCtorSummary P badExportSum

#guard testValidDeadArmCertified

-- 4. Strict cloning checker `checkCloneProgramExact` accepts valid clones, rejects
--    arbitrary `.trap` replacement (unlike backward-only `checkCloneProgram`), and rejects
--    dangling call targets.
private def testStrictCloneChecker : Bool :=
  let fMain : Fun := { (default : Fun) with params := [(0, .obj)], body := .tcall 1 [.var 0] }
  let fHelp : Fun := { (default : Fun) with params := [(0, .obj)], body := .ret (.var 0) }
  let P := mkProg [(0, fMain), (1, fHelp)] 2 [0]
  let fMainCloned : Fun := { (default : Fun) with params := [(0, .obj)], body := .tcall 2 [.var 0] }
  let PClone := mkProg [(0, fMainCloned), (1, fHelp), (2, fHelp)] 3 [0]
  let origOf : Array FunId := #[0, 1, 1]
  let fHelpTrap : Fun := { fHelp with body := .trap }
  let PTrap := mkProg [(0, fMainCloned), (1, fHelp), (2, fHelpTrap)] 3 [0]
  let PDangling := mkProg [(0, fMainCloned), (1, fHelp)] 3 [0]
  checkCloneProgramExact P PClone origOf &&
  checkCloneProgram P PTrap origOf &&
  !checkCloneProgramExact P PTrap origOf &&
  !checkCloneProgramExact P PDangling origOf

#guard testStrictCloneChecker

-- 5. `inferMonoFast` infers monovariant polluted `.any` fields on a polymorphic container
--    instantiated at two distinct shapes (`Nat` vs enum), matching `Fir.ShapeInfer.run`.
private def testInferMonoFastPolluted : Bool :=
  let cBox : CtorInfo := { key := .src 20, tag := 0, nobj := 1, fieldKinds := [.shared] }
  let fMain : Fun :=
    { (default : Fun) with
      params := []
      body :=
        .bind 0 (.ctor testCtorA [])
          (.bind 1 (.ctor cBox [.var 0])
            (.bind 2 (.ctor cBox [.lit (.nat 7)])
              (.tcall 1 [.var 1, .var 2]))) }
  let fUse : Fun :=
    { (default : Fun) with
      params := [(0, .obj), (1, .obj)]
      body := .ret (.var 0) }
  let ctors : List IxCC.Lam.CtorInfo := [
    { key := .src 10, tag := 0, arity := 0 },
    { key := .src 11, tag := 1, arity := 0 },
    { key := .src 20, tag := 0, arity := 1 }
  ]
  let P0 := mkProg [(0, fMain), (1, fUse)] 2 [0]
  let P : Program := { P0 with ctors }
  let cfg : IxCC.Fir.ShapeInfer.Config := {
    indOf := fun cid => if cid == 10 || cid == 11 then some 1 else if cid == 20 then some 2 else none
  }
  let fastCert := inferMonoFast P cfg
  let (refCert, _) := IxCC.Fir.ShapeInfer.run P cfg
  let dataKey (D : DataDecl CtorKey) := (D.ind, D.ctors, D.struct)
  fastCert.datas.map dataKey == refCert.datas.map dataKey &&
    fastCert.enums == refCert.enums &&
    (fastCert.fn 1).params == (refCert.fn 1).params &&
    (fastCert.fn 1).ret == (refCert.fn 1).ret

#guard testInferMonoFastPolluted

-- 6. Cyclic `SpecUF` container field graph terminates cleanly with `.any` on the back-edge
--    under both `extractAllSigs` (after `compressAll`) and `extractSigReadOnly`.
private def testCyclicSpecUFExtract : Bool :=
  let m : MonoMeta := {
    cert := default
    pollutedData := ({} : Std.HashSet Nat).insert 0
    selfRecFields := {}
    trackedArity := #[1]
    fieldSlot := {}
    ctorToData := {}
    ctorToEnum := {}
  }
  let (id0, uf1) := ({} : SpecUF).add
  let (id1, uf2) := uf1.add
  let uf3 := uf2.seed id0 (.poly 0 [.bot])
  let (c0, uf4) := uf3.fieldChild id0 0 0
  let (_, uf5) := uf4.union c0 id1
  let (_, uf6) := uf5.union id1 id0
  let ufC := uf6.compressAll
  let allSigs := ufC.extractAllSigs m 10
  let sMemo := allSigs.getD id0 .bot
  let sRO := ufC.extractSigReadOnly m [] 10 id0
  sMemo == .poly 0 [.any] && sRO == .poly 0 [.any]

#guard testCyclicSpecUFExtract

-- 7. Multi-caller polymorphic helper instantiated at two concrete container element types
--    is cloned into two specialized variants and passes `checkCloneProgram`.
private def testMultiCallerPolySpecialize : Bool :=
  let cBox : CtorInfo := { key := .src 20, tag := 0, nobj := 1, fieldKinds := [.shared] }
  let fId : Fun :=
    { (default : Fun) with
      params := [(0, .obj)]
      body := .bind 1 (.proj 0 (.src 20) 0) (.ret (.var 1)) }
  let fMain : Fun :=
    { (default : Fun) with
      params := []
      body :=
        .bind 0 (.ctor testCtorA [])
          (.bind 1 (.ctor cBox [.var 0])
            (.bind 2 (.ctor cBox [.lit (.nat 7)])
              (.bind 3 (.call 1 [.var 1])
                (.bind 4 (.call 1 [.var 2])
                  (.ret (.var 4)))))) }
  let ctors : List IxCC.Lam.CtorInfo := [
    { key := .src 10, tag := 0, arity := 0 },
    { key := .src 11, tag := 1, arity := 0 },
    { key := .src 20, tag := 0, arity := 1 }
  ]
  let P0 := mkProg [(0, fMain), (1, fId)] 2 [0]
  let P : Program := { P0 with ctors }
  let cfg : IxCC.Fir.ShapeInfer.Config := {
    indOf := fun cid => if cid == 10 || cid == 11 then some 1 else if cid == 20 then some 2 else none
  }
  let (P', origOf, clones) := runPolyFunSpecialize P cfg
  clones == 2 && checkCloneProgram P P' origOf

#guard testMultiCallerPolySpecialize

end PolySplitGuardTests

/-! ## 5. Axiom Audit (`#print axioms`) -/

/-- info: 'IxCC.AiurBackend.PolyFunSpecialize.checkCloneProgramExact_implies_checkCloneProgram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkCloneProgramExact_implies_checkCloneProgram

/-- info: 'IxCC.AiurBackend.PolyFunSpecialize.evalCall_polyFunSpecialize_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_polyFunSpecialize_fwd

/-- info: 'IxCC.AiurBackend.PolyFunSpecialize.evalCall_polyFunSpecialize_export_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_polyFunSpecialize_export_iff

/-- info: 'IxCC.AiurBackend.PolyFunSpecialize.evalCall_trapDeadArms_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_trapDeadArms_fwd

/-- info: 'IxCC.AiurBackend.PolyFunSpecialize.evalCall_trapDeadArms_bwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_trapDeadArms_bwd

/-- info: 'IxCC.AiurBackend.PolyFunSpecialize.evalCall_trapDeadArms_export_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_trapDeadArms_export_fwd

/-- info: 'IxCC.AiurBackend.PolyFunSpecialize.evalCall_trapDeadArms_export_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_trapDeadArms_export_iff

end IxCC.AiurBackend.PolyFunSpecialize
