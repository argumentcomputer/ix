import IxCCAiur.GuessLower
import IxCCAiur.TypedBackward
import IxCCAiur.BoundSound
import IxCCAiur.ShapesRefine
import IxCC.Src.EvalG
import IxCC.Fir.Proof.Mono
import IxCC.Fir.WellFormed
import IxCC.Recheck.Proof.GuessBridge

/-! # Certified Backward & Forward Soundness for Tier-2 `guess` Lowering (`IxCCAiur.GuessLowerProof`)

Proves end-to-end backward and forward soundness for `IxCCAiur.GuessLower`, with zero
TCB expansion:

1. **Certified FIR pass simulations under `IxCC.Fir.Shape.Checked P cert` (`S3-1`)**:
   * `valOk_lt_natLimit_of_isSmallNatShape`, `valOk_lt_2p64_of_isWord64Shape`,
     `envOk_implies_smallNatEnv`, `envOk_implies_word64Env` (discharged directly from
     `IxCC.Fir.Shape.ValOk` / `EnvOk` with zero unproved `hEnv` premise).
   * Whole-program forward & backward `evalCall` simulations:
     `evalCall_foldOversizedNatCmpPure_fwd`, `evalCall_foldOversizedNatCmpPure_bwd`,
     `evalCall_foldOversizedNatCmp_fwd`, `evalCall_foldOversizedNatCmp_bwd`,
     `evalCall_foldWord64_fwd`, `evalCall_foldWord64_bwd`, and `funScoped_of_checkFunction`.
2. **Heap independence & `U4` canonical bounds (`TVR_heap_indep_of_shapeCheckable`,
   `shapeCheckExpr_sound`, `fromRawExpr_sound`)**:
   For every `isShapeCheckableRep` return representation, `TVR` is heap-independent and
   any `EvalExpr` derivation of `shapeCheckExpr` / `fromRawExpr` unconditionally guarantees
   `∃ v, TVR P cert feat h r v yVal` with `h' = h`.
3. **Generic backward & forward `EvalFn` theorems (`eval_guessWrapper_inv`,
   `shapeCheckExpr_fwd`, `eval_guessWrapper_fwd`, `S3-4`)**:
   * Backward: any `EvalFn` derivation of `guessWrapperBody` yields a `TVR`-valid witness `r`
     accepted by checker `g.cName` with `BoolTrueVal`.
   * Forward (`S3-4`): any `TVR`-valid witness `yVal` accepted by checker `g.cName` admits
     a forward `EvalFn` derivation of `guessWrapperBody` returning `yVal`.
4. **Depth-bounded `EvalFnN` & Whole-Program `GuessLoweredWorld` (`S3-7`)**:
   * `shapeCheckExpr_sound_N` and `eval_guessWrapper_inv_N` track `dChecker < d` and
     `Heap.Extends h hKey` over `EvalFnN world d`.
   * `GuessLoweredWorld` extends `TypedLoweredWorld` (via `BoundLoweredWorld`) with an
     explicit acyclic `guessSpecs` table (`GuessSpecsAcyclic`, bridged to
     `Src.Table.Guess.checkDoesNotReach_sound` via `worldAvoidsFunIds_of_checkDoesNotReach`).
   * `typed_backward_sound_with_guesses` proves whole-program backward soundness discharging
     `hCheckerBackward` mutually with all normal and guessed FIR calls, paired with
     clock-bounded `eval_guessWrapper_checker_bounded` (`kc ≤ d + B`) and `Recheck.Proof.GuessBridge`
     / `Src.RunG` composition (`guessEntrySound_of_frontFir_runG`,
     `typed_backward_sound_with_guesses_runG`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
strictly `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.GuessLowerProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program Fun FunId Var Arg Rhs Code Alt CtorInfo Env evalArgs evalRhs boolVal primResult)
open IxCC.Key
open IxCC.Lam (Lit Prim)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert FunShapes)
open IxCC.AiurBackend.Lower
  (Ty Expr Pat Fn natLimit natDigits localName localName_inj moduleName qualified objQName
   funName ctorNameOf pC callE vE litE letE seqE matchE assertion trapE
   qualifyName qualifyTy qualifyPat qualifyExpr qualifyPatF qualifyExprF
   isPlainExpr isPlainExpr_qualifyExprF ctorEntry?_sound)
open IxCC.AiurBackend.Gadgets
  (WorldHasFn evalFn_plain_inv evalExpr_var_inv evalExpr_literal_inv
   evalExpr_let_bind_inv evalExpr_let_wildcard_inv evalExpr_call_inv
   evalExpr_call1_inv evalExpr_call2_inv evalExpr_assertEq_inv
   evalExpr_hint_inv evalExpr_construct0_inv isU64Val)
open IxCC.AiurBackend.Peephole (isU32Val)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedGadgets
  (FieldCompatible64 ByteCheckSpec U32Contracts
   eval_check_u8 eval_check_u16 eval_check_u24 eval_check_u56
   eval_sub_borrow_56 evalExpr_let_wild_tuple2_inv
   qualifyName_check_u8 qualifyName_check_u16 qualifyName_check_u24
   qualifyName_check_u56 qualifyName_sub_borrow_56 qualifyName_u32_from_fields
   qualifyName_u32_to_bytes qualifyName_u8_to_field)
open IxCC.AiurBackend.TypedBackward (TVR TVRs TVRDataFields qualifyName_enumName qualifyName_dataName)
open IxCC.AiurBackend.GuessLower

/-! ## Section 1: Soundness of `foldOversizedNatCmp` -/

section FoldOversizedNatCmp

private theorem boolCtorInfo?_spec {P : Program} {b : Bool} {cInfo : CtorInfo}
    (h : boolCtorInfo? P b = some cInfo) :
    boolVal P b = some (.ctor cInfo []) ∧ cInfo.arity = 0 := by
  unfold boolCtorInfo? at h
  cases b with
  | true =>
    simp only [↓reduceIte, bind, Option.bind] at h
    cases hk : P.known.boolTrue with
    | none => simp [hk] at h
    | some k =>
      simp only [hk] at h
      cases hi : P.ctorInfo? k with
      | none => simp [hi] at h
      | some info =>
        simp only [hi] at h
        split at h
        · rename_i har
          simp only [Option.some.injEq] at h
          subst h
          exact ⟨by simp [boolVal, hk, hi], beq_iff_eq.mp har⟩
        · cases h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at h
    cases hk : P.known.boolFalse with
    | none => simp [hk] at h
    | some k =>
      simp only [hk] at h
      cases hi : P.ctorInfo? k with
      | none => simp [hi] at h
      | some info =>
        simp only [hi] at h
        split at h
        · rename_i har
          simp only [Option.some.injEq] at h
          subst h
          exact ⟨by simp [boolVal, hk, hi], beq_iff_eq.mp har⟩
        · cases h

open IxCC.Fir.Shape in
/-- The smallness used in oversized literal folding follows from the FIR value's shape,
regardless of whether lowering will select a scalar or multi-limb representation. -/
theorem smallNatShape_bound {cert : ShapeCert} {enc : ArrEnc} {s : IxCC.Shape.Shape} {v : Fir.Val}
    (hv : ValOk cert enc s v) (hs : isSmallNatShape s = true) :
    ∃ n, n < natLimit ∧ v = .lit (.nat n) := by
  cases hv with
  | natLt h => exact ⟨_, h.trans_le (of_decide_eq_true hs), rfl⟩
  | @word w n h =>
    cases w <;> simp only [isSmallNatShape, Bool.false_eq_true] at hs
    all_goals exact ⟨n, h.trans_le (by decide), rfl⟩
  | _ => simp [isSmallNatShape] at hs

private theorem smallNatArg_eval {fsh : FunShapes} {ρ : Env} {a : Arg}
    (hEnv : ∀ x, isSmallNatShape (fsh.var x) = true →
      ∃ n : Nat, n < natLimit ∧ ρ.get? x = some (.lit (.nat n)))
    (hSmall : isSmallNatArg fsh a = true) :
    ∃ n : Nat, n < natLimit ∧ a.eval ρ = some (.lit (.nat n)) := by
  cases a with
  | lit l =>
    cases l with
    | nat n =>
      simp only [isSmallNatArg, decide_eq_true_eq] at hSmall
      exact ⟨n, hSmall, rfl⟩
    | str _ => simp [isSmallNatArg] at hSmall
  | var x =>
    simp only [isSmallNatArg] at hSmall
    obtain ⟨n, hlt, hget⟩ := hEnv x hSmall
    exact ⟨n, hlt, hget⟩
  | erased => simp [isSmallNatArg] at hSmall

/-- Exact `Fir.evalRhs` soundness of `foldOversizedNatCmpRhs`: whenever every
`< natLimit`-shaped variable in `ρ` holds a `Nat` `< natLimit`, rewriting oversized
constant comparisons (`M ≥ natLimit`) preserves `Fir.evalRhs` identically. -/
theorem evalRhs_foldOversizedNatCmpRhs {P : Program} {fsh : FunShapes} {ρ : Env} {r : Rhs}
    (hEnv : ∀ x, isSmallNatShape (fsh.var x) = true →
      ∃ n : Nat, n < natLimit ∧ ρ.get? x = some (.lit (.nat n))) :
    evalRhs P ρ (foldOversizedNatCmpRhs P fsh r) = evalRhs P ρ r := by
  cases r with
  | arg _ | ctor _ _ | proj _ _ _ | call _ _ => rfl
  | prim op as =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · rfl
    · rfl
    · unfold foldOversizedNatCmpRhs
      dsimp only
      have hAux : ∀ (foldOpt : Option Bool),
          (match op, a, b with
           | .natBlt, x, .lit (.nat m) =>
             if natLimit ≤ m && isSmallNatArg fsh x then some true else none
           | .natBle, x, .lit (.nat m) =>
             if natLimit ≤ m && isSmallNatArg fsh x then some true else none
           | .natBlt, .lit (.nat m), x =>
             if natLimit ≤ m && isSmallNatArg fsh x then some false else none
           | .natBle, .lit (.nat m), x =>
             if natLimit ≤ m && isSmallNatArg fsh x then some false else none
           | .natBeq, x, .lit (.nat m) =>
             if natLimit ≤ m && isSmallNatArg fsh x then some false else none
           | .natBeq, .lit (.nat m), x =>
             if natLimit ≤ m && isSmallNatArg fsh x then some false else none
           | _, _, _ => none) = foldOpt →
          evalRhs P ρ
            (match foldOpt.bind (boolCtorInfo? P) with
             | some cInfo => .ctor cInfo []
             | none => .prim op [a, b]) = evalRhs P ρ (.prim op [a, b]) := by
        intro foldOpt hFold
        cases foldOpt with
        | none => rfl
        | some bval =>
          simp only [Option.bind_some]
          cases hci : boolCtorInfo? P bval with
          | none => rfl
          | some cInfo =>
            obtain ⟨hbv, har⟩ := boolCtorInfo?_spec hci
            have hGoal : evalRhs P ρ (.ctor cInfo []) = .ok (.ctor cInfo []) := by
              simp [evalRhs, evalArgs, har]
            rw [hGoal]
            split at hFold
            · rename_i x m
              split at hFold
              · rename_i hc
                simp only [Option.some.injEq] at hFold; subst hFold
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                obtain ⟨n, hn, hx⟩ := smallNatArg_eval hEnv hc.2
                have hcmp : decide (n < m) = true := decide_eq_true (by omega)
                have hlit : (Arg.lit (.nat m)).eval ρ = some (.lit (.nat m)) := rfl
                simp [evalRhs, evalArgs, hx, hlit, primResult, Fir.natArgs,
                  IxCC.Lam.Prim.sem, hcmp, hbv, IxCC.Sem.Result.ofOption]
              · cases hFold
            · rename_i x m
              split at hFold
              · rename_i hc
                simp only [Option.some.injEq] at hFold; subst hFold
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                obtain ⟨n, hn, hx⟩ := smallNatArg_eval hEnv hc.2
                have hcmp : decide (n ≤ m) = true := decide_eq_true (by omega)
                have hlit : (Arg.lit (.nat m)).eval ρ = some (.lit (.nat m)) := rfl
                simp [evalRhs, evalArgs, hx, hlit, primResult, Fir.natArgs,
                  IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2,
                  hcmp, hbv, IxCC.Sem.Result.ofOption]
              · cases hFold
            · rename_i m x
              split at hFold
              · rename_i hc
                simp only [Option.some.injEq] at hFold; subst hFold
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                obtain ⟨n, hn, hx⟩ := smallNatArg_eval hEnv hc.2
                have hcmp : decide (m < n) = false := decide_eq_false (by omega)
                have hlit : (Arg.lit (.nat m)).eval ρ = some (.lit (.nat m)) := rfl
                simp [evalRhs, evalArgs, hx, hlit, primResult, Fir.natArgs,
                  IxCC.Lam.Prim.sem, hcmp, hbv, IxCC.Sem.Result.ofOption]
              · cases hFold
            · rename_i m x
              split at hFold
              · rename_i hc
                simp only [Option.some.injEq] at hFold; subst hFold
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                obtain ⟨n, hn, hx⟩ := smallNatArg_eval hEnv hc.2
                have hcmp : decide (m ≤ n) = false := decide_eq_false (by omega)
                have hlit : (Arg.lit (.nat m)).eval ρ = some (.lit (.nat m)) := rfl
                simp [evalRhs, evalArgs, hx, hlit, primResult, Fir.natArgs,
                  IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2,
                  hcmp, hbv, IxCC.Sem.Result.ofOption]
              · cases hFold
            · rename_i x m
              split at hFold
              · rename_i hc
                simp only [Option.some.injEq] at hFold; subst hFold
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                obtain ⟨n, hn, hx⟩ := smallNatArg_eval hEnv hc.2
                have hcmp : (n == m) = false := beq_false_of_ne (by omega)
                have hlit : (Arg.lit (.nat m)).eval ρ = some (.lit (.nat m)) := rfl
                simp [evalRhs, evalArgs, hx, hlit, primResult, Fir.natArgs,
                  IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2,
                  hcmp, hbv, IxCC.Sem.Result.ofOption]
              · cases hFold
            · rename_i m x
              split at hFold
              · rename_i hc
                simp only [Option.some.injEq] at hFold; subst hFold
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                obtain ⟨n, hn, hx⟩ := smallNatArg_eval hEnv hc.2
                have hcmp : (m == n) = false := beq_false_of_ne (by omega)
                have hlit : (Arg.lit (.nat m)).eval ρ = some (.lit (.nat m)) := rfl
                simp [evalRhs, evalArgs, hx, hlit, primResult, Fir.natArgs,
                  IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2,
                  hcmp, hbv, IxCC.Sem.Result.ofOption]
              · cases hFold
            · cases hFold
      exact hAux _ rfl
    · rfl

private theorem litNatArgs?_eval {ρ : Env} :
    ∀ {as : List Arg} {vs : List Fir.Val},
      litNatArgs? as = some vs → evalArgs ρ as = some vs
  | [], _, h => by
    simp only [litNatArgs?, Option.some.injEq] at h
    subst h; rfl
  | .lit (.nat n) :: rest, _, h => by
    simp only [litNatArgs?] at h
    cases hr : litNatArgs? rest with
    | none => simp [hr] at h
    | some vs' =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      subst h
      simp [evalArgs, Arg.eval, litNatArgs?_eval hr]
  | .lit (.str _) :: _, _, h => by simp [litNatArgs?] at h
  | .var _ :: _, _, h => by simp [litNatArgs?] at h
  | .erased :: _, _, h => by simp [litNatArgs?] at h

private theorem arg_eval_congr {ρ₁ ρ₂ : Env} {x : Var} {a : Arg}
    (hEq : ∀ v, v ≠ x → ρ₁.get? v = ρ₂.get? v) (hNo : argReadsVar x a = false) :
    a.eval ρ₁ = a.eval ρ₂ := by
  cases a with
  | var v =>
    simp only [argReadsVar, beq_eq_false_iff_ne] at hNo
    exact hEq v hNo
  | lit _ | erased => rfl

private theorem evalArgs_congr {ρ₁ ρ₂ : Env} {x : Var} :
    ∀ {as : List Arg},
      (∀ v, v ≠ x → ρ₁.get? v = ρ₂.get? v) →
      as.any (argReadsVar x) = false →
      evalArgs ρ₁ as = evalArgs ρ₂ as
  | [], _, _ => rfl
  | a :: as, hEq, hNo => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at hNo
    simp only [evalArgs, arg_eval_congr hEq hNo.1, evalArgs_congr hEq hNo.2]

private theorem evalRhs_congr {P : Program} {ρ₁ ρ₂ : Env} {x : Var} {r : Rhs}
    (hEq : ∀ v, v ≠ x → ρ₁.get? v = ρ₂.get? v) (hNo : rhsReadsVar x r = false) :
    evalRhs P ρ₁ r = evalRhs P ρ₂ r := by
  cases r with
  | arg a => simp only [evalRhs, arg_eval_congr hEq hNo]
  | ctor c as => simp only [evalRhs, evalArgs_congr hEq hNo]
  | prim op as => simp only [evalRhs, evalArgs_congr hEq hNo]
  | proj v c i =>
    simp only [rhsReadsVar, beq_eq_false_iff_ne] at hNo
    simp only [evalRhs, hEq v hNo]
  | call _ _ => rfl

private theorem env_congr_insert {ρ₁ ρ₂ : Env} {x y : Var} {v : Fir.Val}
    (hEq : ∀ u, u ≠ x → ρ₁.get? u = ρ₂.get? u) :
    ∀ u, u ≠ x → (ρ₁.insert y v).get? u = (ρ₂.insert y v).get? u := by
  intro u hne
  by_cases huy : u = y
  · subst huy; simp [IxCC.Src.NatMap.get?_insert_self]
  · rw [IxCC.Src.NatMap.get?_insert_ne _ _ huy, IxCC.Src.NatMap.get?_insert_ne _ _ huy, hEq u hne]

private theorem env_congr_bindAll {x : Var} :
    ∀ {ps : List Var} {vs : List Fir.Val} {ρ₁ ρ₂ : Env},
      (∀ u, u ≠ x → ρ₁.get? u = ρ₂.get? u) →
      ∀ u, u ≠ x → (Fir.bindAll ρ₁ ps vs).get? u = (Fir.bindAll ρ₂ ps vs).get? u
  | [], _, _, _, hEq => hEq
  | _ :: _, [], _, _, hEq => hEq
  | p :: _, v :: _, ρ₁, ρ₂, hEq =>
    env_congr_bindAll (ρ₁ := ρ₁.insert p v) (ρ₂ := ρ₂.insert p v) (env_congr_insert hEq)

private inductive JRel (x : Var) : List Fir.JEntry → List Fir.JEntry → Prop where
  | same (J : List Fir.JEntry) : JRel x J J
  | cons {e₁ e₂ : Fir.JEntry} {J₁ J₂ : List Fir.JEntry}
      (hid : e₁.id = e₂.id) (hch : e₁.charged = e₂.charged)
      (hps : e₁.params = e₂.params) (hbd : e₁.body = e₂.body)
      (hrec : e₁.isRec = e₂.isRec)
      (henv : ∀ u, u ≠ x → e₁.env.get? u = e₂.env.get? u)
      (hno : codeReadsVar x e₁.body = false)
      (hrest : JRel x J₁ J₂) :
      JRel x (e₁ :: J₁) (e₂ :: J₂)

private theorem jrel_lookupJ {x : Var} (j : Fir.JoinId) :
    ∀ {J₁ J₂ : List Fir.JEntry}, JRel x J₁ J₂ →
      (Fir.lookupJ j J₁ = none ∧ Fir.lookupJ j J₂ = none) ∨
      (∃ e r, Fir.lookupJ j J₁ = some (e, r) ∧ Fir.lookupJ j J₂ = some (e, r)) ∨
      (∃ e₁ r₁ e₂ r₂,
        Fir.lookupJ j J₁ = some (e₁, r₁) ∧ Fir.lookupJ j J₂ = some (e₂, r₂) ∧
        e₁.id = e₂.id ∧ e₁.charged = e₂.charged ∧ e₁.params = e₂.params ∧
        e₁.body = e₂.body ∧ e₁.isRec = e₂.isRec ∧
        (∀ u, u ≠ x → e₁.env.get? u = e₂.env.get? u) ∧
        codeReadsVar x e₁.body = false ∧
        JRel x (e₁.after r₁) (e₂.after r₂))
  | _, _, .same J => by
    cases hl : Fir.lookupJ j J with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some p => exact Or.inr (Or.inl ⟨p.1, p.2, rfl, rfl⟩)
  | _, _, .cons hid hch hps hbd hrec henv hno hrest => by
    simp only [Fir.lookupJ, hid]
    split
    · refine Or.inr (Or.inr ⟨_, _, _, _, rfl, rfl, hid, hch, hps, hbd, hrec, henv, hno, ?_⟩)
      unfold Fir.JEntry.after
      rw [hrec]
      split
      · exact .cons hid rfl hps hbd rfl henv hno hrest
      · exact hrest
    · exact jrel_lookupJ j hrest

private theorem eval_congr_unused_aux (P : Program) (x : Var) :
    ∀ (k n : Nat),
      (∀ (ρ₁ ρ₂ : Env) (J₁ J₂ : List Fir.JEntry) (c : Code),
        c.size + Fir.jweight J₁ ≤ n →
        JRel x J₁ J₂ →
        (∀ u, u ≠ x → ρ₁.get? u = ρ₂.get? u) →
        codeReadsVar x c = false →
        Fir.eval P k ρ₁ J₁ c = Fir.eval P k ρ₂ J₂ c) ∧
      (∀ (ρ₁ ρ₂ : Env) (J₁ J₂ : List Fir.JEntry) (key : CtorKey) (alts : List Alt) (d : Option Code),
        Code.altsSize alts + Code.optSize d + Fir.jweight J₁ + 1 ≤ n →
        JRel x J₁ J₂ →
        (∀ u, u ≠ x → ρ₁.get? u = ρ₂.get? u) →
        altsReadsVar x alts = false →
        optReadsVar x d = false →
        Fir.evalAlts P k ρ₁ J₁ key alts d = Fir.evalAlts P k ρ₂ J₂ key alts d) := by
  intro k
  induction k with
  | zero =>
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ _ _ _ c hle => ?_, fun _ _ _ _ _ _ _ hle => by omega⟩
      have := Code.size_pos c; omega
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · intro ρ₁ ρ₂ J₁ J₂ c hle hJ hEq hNo
        cases c with
        | bind y r k' =>
          simp only [codeReadsVar, Bool.or_eq_false_iff] at hNo
          have hsz : k'.size + Fir.jweight J₁ ≤ n := by simp only [Code.size] at hle; omega
          cases r with
          | call f as =>
            rw [Fir.eval.eq_def, Fir.eval.eq_def]; dsimp only
            rw [evalArgs_congr hEq hNo.1]
            cases evalArgs ρ₂ as with
            | none => rfl
            | some vs =>
              dsimp only
              cases Fir.evalCall P 0 f vs with
              | ok v => exact ih.1 _ _ J₁ J₂ k' hsz hJ (env_congr_insert (y := y) (v := v) hEq) hNo.2
              | timeout | resource _ | trap | stuck => rfl
          | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
            rw [Fir.eval.eq_def, Fir.eval.eq_def]; dsimp only
            rw [evalRhs_congr hEq hNo.1]
            cases evalRhs P ρ₂ _ with
            | ok v => exact ih.1 _ _ J₁ J₂ k' hsz hJ (env_congr_insert (y := y) (v := v) hEq) hNo.2
            | timeout | resource _ | trap | stuck => rfl
        | jp j ps isRec b k' =>
          simp only [codeReadsVar, Bool.or_eq_false_iff] at hNo
          rw [Fir.eval.eq_def, Fir.eval.eq_def]; dsimp only
          have hsz : k'.size + Fir.jweight ({ id := j, charged := false, env := ρ₁, params := ps, body := b, isRec } :: J₁) ≤ n := by
            simp only [Code.size, Fir.jweight, Fir.JEntry.weight, Bool.false_eq_true, ↓reduceIte] at hle ⊢
            omega
          exact ih.1 ρ₁ ρ₂ _ _ k' hsz (.cons rfl rfl rfl rfl rfl hEq hNo.1 hJ) hEq hNo.2
        | jmp j as =>
          simp only [codeReadsVar] at hNo
          rw [Fir.eval.eq_def, Fir.eval.eq_def]; dsimp only
          rw [evalArgs_congr hEq hNo]
          rcases jrel_lookupJ j hJ with ⟨hl1, hl2⟩ | ⟨e, r, hl1, hl2⟩ |
              ⟨e₁, r₁, e₂, r₂, hl1, hl2, _, hch, hps, hbd, _, henv, hbdNo, hJ'⟩
          · rw [hl1, hl2]
          · rw [hl1, hl2]
          · rw [hl1, hl2]
            cases evalArgs ρ₂ as with
            | none => rfl
            | some vs =>
              dsimp only
              rw [hps, hch]
              split
              · split
                · rfl
                · rename_i hnc
                  have hw := Fir.lookupJ_weight j hl1
                  have hsz : e₁.body.size + Fir.jweight (e₁.after r₁) ≤ n := by
                    rw [Fir.JEntry.jweight_after]
                    simp only [Fir.JEntry.weight, hch, hnc, Bool.false_eq_true, ↓reduceIte] at hw
                    simp only [Code.size] at hle; omega
                  rw [← hps, ← hbd]
                  exact ih.1 _ _ _ _ e₁.body hsz hJ' (env_congr_bindAll henv) hbdNo
              · rfl
        | case v alts d =>
          simp only [codeReadsVar, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hNo
          rw [Fir.eval.eq_def, Fir.eval.eq_def]; dsimp only
          rw [hEq v hNo.1.1]
          cases ρ₂.get? v with
          | none => rfl
          | some val =>
            dsimp only
            cases val.asCtor P.known with
            | none => rfl
            | some p =>
              dsimp only
              have hsz : Code.altsSize alts + Code.optSize d + Fir.jweight J₁ + 1 ≤ n := by
                simp only [Code.size] at hle; omega
              exact ih.2 ρ₁ ρ₂ J₁ J₂ p.1 alts d hsz hJ hEq hNo.1.2 hNo.2
        | ret a =>
          simp only [codeReadsVar] at hNo
          rw [Fir.eval.eq_def, Fir.eval.eq_def]; simp only [arg_eval_congr hEq hNo]
        | tcall f as =>
          simp only [codeReadsVar] at hNo
          rw [Fir.eval.eq_def, Fir.eval.eq_def]; simp only [evalArgs_congr hEq hNo]
        | trap => rw [Fir.eval.eq_def, Fir.eval.eq_def]
      · intro ρ₁ ρ₂ J₁ J₂ key alts d hle hJ hEq hAlts hOpt
        cases alts with
        | nil =>
          rw [Fir.evalAlts.eq_def, Fir.evalAlts.eq_def]
          cases d with
          | none => rfl
          | some c =>
            simp only [optReadsVar] at hOpt
            have hsz : c.size + Fir.jweight J₁ ≤ n := by
              simp only [Code.altsSize, Code.optSize] at hle; omega
            exact ih.1 ρ₁ ρ₂ J₁ J₂ c hsz hJ hEq hOpt
        | cons alt rest =>
          cases alt with
          | mk key' body =>
            simp only [altsReadsVar, Bool.or_eq_false_iff] at hAlts
            rw [Fir.evalAlts.eq_def, Fir.evalAlts.eq_def]; dsimp only
            split
            · have hsz : body.size + Fir.jweight J₁ ≤ n := by
                simp only [Code.altsSize] at hle; omega
              exact ih.1 ρ₁ ρ₂ J₁ J₂ body hsz hJ hEq hAlts.1
            · have hsz : Code.altsSize rest + Code.optSize d + Fir.jweight J₁ + 1 ≤ n := by
                have := Code.size_pos body
                simp only [Code.altsSize] at hle; omega
              exact ih.2 ρ₁ ρ₂ J₁ J₂ key rest d hsz hJ hEq hAlts.2 hOpt
  | succ k ihk =>
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ _ _ _ c hle => ?_, fun _ _ _ _ _ _ _ hle => by omega⟩
      have := Code.size_pos c; omega
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · intro ρ₁ ρ₂ J₁ J₂ c hle hJ hEq hNo
        cases c with
        | bind y r k' =>
          simp only [codeReadsVar, Bool.or_eq_false_iff] at hNo
          have hsz : k'.size + Fir.jweight J₁ ≤ n := by simp only [Code.size] at hle; omega
          cases r with
          | call f as =>
            rw [Fir.eval.eq_def, Fir.eval.eq_def]; dsimp only
            rw [evalArgs_congr hEq hNo.1]
            cases evalArgs ρ₂ as with
            | none => rfl
            | some vs =>
              dsimp only
              cases Fir.evalCall P (k + 1) f vs with
              | ok v => exact ih.1 _ _ J₁ J₂ k' hsz hJ (env_congr_insert (y := y) (v := v) hEq) hNo.2
              | timeout | resource _ | trap | stuck => rfl
          | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
            rw [Fir.eval.eq_def, Fir.eval.eq_def]; dsimp only
            rw [evalRhs_congr hEq hNo.1]
            cases evalRhs P ρ₂ _ with
            | ok v => exact ih.1 _ _ J₁ J₂ k' hsz hJ (env_congr_insert (y := y) (v := v) hEq) hNo.2
            | timeout | resource _ | trap | stuck => rfl
        | jp j ps isRec b k' =>
          simp only [codeReadsVar, Bool.or_eq_false_iff] at hNo
          rw [Fir.eval.eq_def, Fir.eval.eq_def]; dsimp only
          have hsz : k'.size + Fir.jweight ({ id := j, charged := false, env := ρ₁, params := ps, body := b, isRec } :: J₁) ≤ n := by
            simp only [Code.size, Fir.jweight, Fir.JEntry.weight, Bool.false_eq_true, ↓reduceIte] at hle ⊢
            omega
          exact ih.1 ρ₁ ρ₂ _ _ k' hsz (.cons rfl rfl rfl rfl rfl hEq hNo.1 hJ) hEq hNo.2
        | jmp j as =>
          simp only [codeReadsVar] at hNo
          rw [Fir.eval.eq_def, Fir.eval.eq_def]; dsimp only
          rw [evalArgs_congr hEq hNo]
          rcases jrel_lookupJ j hJ with ⟨hl1, hl2⟩ | ⟨e, r, hl1, hl2⟩ |
              ⟨e₁, r₁, e₂, r₂, hl1, hl2, _, hch, hps, hbd, _, henv, hbdNo, hJ'⟩
          · rw [hl1, hl2]
          · rw [hl1, hl2]
          · rw [hl1, hl2]
            cases evalArgs ρ₂ as with
            | none => rfl
            | some vs =>
              dsimp only
              rw [hps, hch]
              split
              · split
                · rw [← hps, ← hbd]
                  exact (ihk (e₁.body.size + Fir.jweight (e₁.after r₁))).1
                    _ _ _ _ e₁.body (Nat.le_refl _) hJ' (env_congr_bindAll henv) hbdNo
                · rename_i hnc
                  have hw := Fir.lookupJ_weight j hl1
                  have hsz : e₁.body.size + Fir.jweight (e₁.after r₁) ≤ n := by
                    rw [Fir.JEntry.jweight_after]
                    simp only [Fir.JEntry.weight, hch, hnc, Bool.false_eq_true, ↓reduceIte] at hw
                    simp only [Code.size] at hle; omega
                  rw [← hps, ← hbd]
                  exact ih.1 _ _ _ _ e₁.body hsz hJ' (env_congr_bindAll henv) hbdNo
              · rfl
        | case v alts d =>
          simp only [codeReadsVar, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hNo
          rw [Fir.eval.eq_def, Fir.eval.eq_def]; dsimp only
          rw [hEq v hNo.1.1]
          cases ρ₂.get? v with
          | none => rfl
          | some val =>
            dsimp only
            cases val.asCtor P.known with
            | none => rfl
            | some p =>
              dsimp only
              have hsz : Code.altsSize alts + Code.optSize d + Fir.jweight J₁ + 1 ≤ n := by
                simp only [Code.size] at hle; omega
              exact ih.2 ρ₁ ρ₂ J₁ J₂ p.1 alts d hsz hJ hEq hNo.1.2 hNo.2
        | ret a =>
          simp only [codeReadsVar] at hNo
          rw [Fir.eval.eq_def, Fir.eval.eq_def]; simp only [arg_eval_congr hEq hNo]
        | tcall f as =>
          simp only [codeReadsVar] at hNo
          rw [Fir.eval.eq_def, Fir.eval.eq_def]; simp only [evalArgs_congr hEq hNo]
        | trap => rw [Fir.eval.eq_def, Fir.eval.eq_def]
      · intro ρ₁ ρ₂ J₁ J₂ key alts d hle hJ hEq hAlts hOpt
        cases alts with
        | nil =>
          rw [Fir.evalAlts.eq_def, Fir.evalAlts.eq_def]
          cases d with
          | none => rfl
          | some c =>
            simp only [optReadsVar] at hOpt
            have hsz : c.size + Fir.jweight J₁ ≤ n := by
              simp only [Code.altsSize, Code.optSize] at hle; omega
            exact ih.1 ρ₁ ρ₂ J₁ J₂ c hsz hJ hEq hOpt
        | cons alt rest =>
          cases alt with
          | mk key' body =>
            simp only [altsReadsVar, Bool.or_eq_false_iff] at hAlts
            rw [Fir.evalAlts.eq_def, Fir.evalAlts.eq_def]; dsimp only
            split
            · have hsz : body.size + Fir.jweight J₁ ≤ n := by
                simp only [Code.altsSize] at hle; omega
              exact ih.1 ρ₁ ρ₂ J₁ J₂ body hsz hJ hEq hAlts.1
            · have hsz : Code.altsSize rest + Code.optSize d + Fir.jweight J₁ + 1 ≤ n := by
                have := Code.size_pos body
                simp only [Code.altsSize] at hle; omega
              exact ih.2 ρ₁ ρ₂ J₁ J₂ key rest d hsz hJ hEq hAlts.2 hOpt

private theorem eval_congr_unused {P : Program} {k : Nat} {x : Var}
    {ρ₁ ρ₂ : Env} {J : List Fir.JEntry} {c : Code}
    (hEq : ∀ u, u ≠ x → ρ₁.get? u = ρ₂.get? u)
    (hNo : codeReadsVar x c = false) :
    Fir.eval P k ρ₁ J c = Fir.eval P k ρ₂ J c :=
  (eval_congr_unused_aux P x k (c.size + Fir.jweight J)).1
    ρ₁ ρ₂ J J c (Nat.le_refl _) (.same J) hEq hNo

/-- Exact `Fir.eval` soundness of `foldOversizedCallStep?`: whenever a closed literal-argument
call evaluates to a `Nat` constant `m ≥ natLimit` within `closedCallFuel`, replacing the call
plus its immediately following oversized comparison by the folded `Bool` constructor preserves
`Fir.eval` identically for every clock `k ≥ closedCallFuel`. -/
theorem eval_foldOversizedCallStep {P : Program} {fsh : FunShapes}
    {x y : Var} {g : FunId} {as : List Arg} {op : Prim} {a b : Arg} {k' : Code}
    {cInfo : CtorInfo} {k : Nat} {ρ : Env} {J : List Fir.JEntry}
    (hStep : foldOversizedCallStep? P fsh x g as y op a b k' = some cInfo)
    (hClock : closedCallFuel ≤ k)
    (hEnv : ∀ v, v ≠ x → isSmallNatShape (fsh.var v) = true →
      ∃ n : Nat, n < natLimit ∧ ρ.get? v = some (.lit (.nat n))) :
    Fir.eval P k ρ J (.bind x (.call g as) (.bind y (.prim op [a, b]) k')) =
    Fir.eval P k ρ J (.bind y (.ctor cInfo []) k') := by
  unfold foldOversizedCallStep? at hStep
  simp only [guard, bind, Option.bind_eq_some_iff, pure, failure,
    Option.ite_none_right_eq_some, Bool.and_eq_true, bne_iff_ne,
    Bool.not_eq_true'] at hStep
  obtain ⟨_, ⟨⟨hxy, hNoRead⟩, _⟩, vs, hLit, hCallRest⟩ := hStep
  cases hCall : Fir.evalCall P closedCallFuel g vs with
  | ok val =>
    rw [hCall] at hCallRest
    cases val with
    | lit l =>
      cases l with
      | nat m =>
        dsimp only at hCallRest
        simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at hCallRest
        obtain ⟨_, ⟨hm, _⟩, hFold⟩ := hCallRest
        set substX : Arg → Arg := fun arg => if arg == .var x then Arg.lit (.nat m) else arg
        cases hFoldEq : foldOversizedNatCmpRhs P fsh (.prim op [substX a, substX b]) with
        | ctor ci args =>
          rw [hFoldEq] at hFold
          cases args with
          | nil =>
            simp only [Option.some.injEq] at hFold
            subst hFold
            have hCallK : Fir.evalCall P k g vs = .ok (.lit (.nat m)) := by
              have hMono := IxCC.Fir.evalCall_mono P g vs hClock
              dsimp only at hMono
              rw [hCall] at hMono
              exact hMono (by simp)
            set ρ' : Env := ρ.insert x (.lit (.nat m))
            have hSubstEq : ∀ arg : Arg, (substX arg).eval ρ' = arg.eval ρ' := by
              intro arg
              dsimp only [substX]
              split
              · rename_i hax
                have hax' : arg = .var x := beq_iff_eq.mp hax
                subst hax'
                simp [Arg.eval, ρ', IxCC.Src.NatMap.get?_insert_self]
              · rfl
            have hPrimEq :
                evalRhs P ρ' (.prim op [a, b]) =
                evalRhs P ρ' (.prim op [substX a, substX b]) := by
              simp [evalRhs, evalArgs, hSubstEq]
            have hNoX : ∀ arg : Arg, substX arg ≠ .var x := by
              intro arg; dsimp only [substX]
              split
              · intro h; cases h
              · rename_i hne; intro h; exact hne (beq_iff_eq.mpr h)
            have hFoldEval : evalRhs P ρ' (.prim op [substX a, substX b]) =
                evalRhs P ρ' (.ctor ci []) := by
              let fsh' : FunShapes := { fsh with vars := fsh.vars.insert x .any }
              have hSmallEq : ∀ arg : Arg, arg ≠ .var x →
                  isSmallNatArg fsh' arg = isSmallNatArg fsh arg := by
                intro arg hne
                cases arg with
                | lit l => cases l <;> rfl
                | erased => rfl
                | var z =>
                  have hzx : z ≠ x := fun h => hne (congrArg Arg.var h)
                  simp only [isSmallNatArg, fsh', IxCC.Fir.Shape.FunShapes.var, IxCC.Src.NatMap.getD]
                  rw [IxCC.Src.NatMap.get?_insert_ne _ _ hzx]
              have hEnv' : ∀ v, isSmallNatShape (fsh'.var v) = true →
                  ∃ n : Nat, n < natLimit ∧ ρ'.get? v = some (.lit (.nat n)) := by
                intro v hv
                by_cases hvx : v = x
                · subst hvx
                  simp only [fsh', IxCC.Fir.Shape.FunShapes.var, IxCC.Src.NatMap.getD,
                    IxCC.Src.NatMap.get?_insert_self, Option.getD_some, isSmallNatShape] at hv
                  cases hv
                · simp only [fsh', IxCC.Fir.Shape.FunShapes.var, IxCC.Src.NatMap.getD] at hv
                  rw [IxCC.Src.NatMap.get?_insert_ne _ _ hvx] at hv
                  obtain ⟨n, hn, hget⟩ := hEnv v hvx hv
                  exact ⟨n, hn, by rw [IxCC.Src.NatMap.get?_insert_ne _ _ hvx, hget]⟩
              have hRhsEq : foldOversizedNatCmpRhs P fsh' (.prim op [substX a, substX b]) =
                  foldOversizedNatCmpRhs P fsh (.prim op [substX a, substX b]) := by
                have ha' := hSmallEq (substX a) (hNoX a)
                have hb' := hSmallEq (substX b) (hNoX b)
                unfold foldOversizedNatCmpRhs
                dsimp only
                congr 1
                congr 1
                split
                · rw [ha']
                · rw [ha']
                · rw [hb']
                · rw [hb']
                · rw [ha']
                · rw [hb']
                · rfl
              have hSound := evalRhs_foldOversizedNatCmpRhs (P := P) (fsh := fsh') (ρ := ρ')
                (r := .prim op [substX a, substX b]) hEnv'
              rw [hRhsEq, hFoldEq] at hSound
              exact hSound.symm
            have hCtorOk : evalRhs P ρ' (.ctor ci []) = evalRhs P ρ (.ctor ci []) := rfl
            rw [Fir.eval.eq_def]
            dsimp only
            rw [litNatArgs?_eval hLit]
            dsimp only
            rw [hCallK]
            dsimp only
            rw [Fir.eval.eq_def]
            dsimp only
            rw [hPrimEq, hFoldEval, hCtorOk]
            conv_rhs => rw [Fir.eval.eq_def]
            dsimp only
            cases hC : evalRhs P ρ (.ctor ci []) with
            | ok v =>
              dsimp only
              apply eval_congr_unused _ hNoRead
              intro u hux
              by_cases huy : u = y
              · subst huy; simp [IxCC.Src.NatMap.get?_insert_self]
              · rw [IxCC.Src.NatMap.get?_insert_ne _ _ huy,
                  IxCC.Src.NatMap.get?_insert_ne _ _ huy,
                  IxCC.Src.NatMap.get?_insert_ne _ _ hux]
            | timeout | resource _ | trap | stuck => rfl
          | cons _ _ => cases hFold
        | arg _ | proj _ _ _ | prim _ _ | call _ _ => rw [hFoldEq] at hFold; cases hFold
      | str _ => cases hCallRest
    | ctor _ _ | erased => cases hCallRest
  | timeout | resource _ | trap | stuck => rw [hCall] at hCallRest; cases hCallRest

private theorem word64Arg_eval {fsh : FunShapes} {ρ : Env} {a : Arg}
    (hEnv : ∀ x, isWord64Shape (fsh.var x) = true →
      ∃ n : Nat, n < 2 ^ 64 ∧ ρ.get? x = some (.lit (.nat n)))
    (hW : isWord64Arg fsh a = true) :
    ∃ n : Nat, n < 2 ^ 64 ∧ a.eval ρ = some (.lit (.nat n)) := by
  cases a with
  | lit l =>
    cases l with
    | nat n =>
      simp only [isWord64Arg, decide_eq_true_eq] at hW
      exact ⟨n, hW, rfl⟩
    | str _ => simp [isWord64Arg] at hW
  | var x =>
    simp only [isWord64Arg] at hW
    exact hEnv x hW
  | erased => simp [isWord64Arg] at hW

/-- Exact `Fir.evalRhs` soundness of `foldWord64Rhs`: whenever every `< 2^64`-shaped
variable in `ρ` holds a `Nat` `< 2^64`, rewriting `UInt64.toNat`, `natMod · (≥ 2^64)`,
and explicit-64-bit `natLand`/`natLor`/`natXor` preserves `Fir.evalRhs` identically. -/
theorem evalRhs_foldWord64Rhs {P : Program} {fsh : FunShapes} {ρ : Env} {y : Var} {r : Rhs}
    (hEnv : ∀ x, isWord64Shape (fsh.var x) = true →
      ∃ n : Nat, n < 2 ^ 64 ∧ ρ.get? x = some (.lit (.nat n))) :
    evalRhs P ρ (foldWord64Rhs fsh y r) = evalRhs P ρ r := by
  cases r with
  | arg _ | ctor _ _ | proj _ _ _ | call _ _ => rfl
  | prim op as =>
    cases op with
    | word w wop =>
      cases w with
      | w8 | w16 | w32 => rfl
      | w64 =>
        cases wop with
        | toNat =>
          rcases as with _ | ⟨a, _ | _⟩
          · rfl
          · unfold foldWord64Rhs; dsimp only
            split
            · rename_i hc
              simp only [Bool.and_eq_true] at hc
              obtain ⟨n, hn, ha⟩ := word64Arg_eval hEnv hc.1
              have hsem : IxCC.Lam.Prim.sem (.word .w64 .toNat) [n] = some (IxCC.Src.PrimResult.nat n) := by
                have h1 : decide (n < 2 ^ 64) = true := decide_eq_true hn
                show (if false then none
                      else if false || decide (n < 2 ^ 64) then
                        some (IxCC.Src.PrimResult.nat n)
                      else none) = some (IxCC.Src.PrimResult.nat n)
                rw [h1]; rfl
              simp only [evalRhs, evalArgs, ha, primResult, Fir.natArgs, Option.map_some,
                hsem, IxCC.Sem.Result.ofOption]
            · rfl
          · rfl
        | _ => rfl
    | natMod =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · rfl
      · rfl
      · cases b with
        | lit l =>
          cases l with
          | nat m =>
            unfold foldWord64Rhs; dsimp only
            split
            · rename_i hc
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              obtain ⟨n, hn, ha⟩ := word64Arg_eval hEnv hc.1.2
              have hmod : n % m = n := Nat.mod_eq_of_lt (by omega)
              have hlit : (Arg.lit (.nat m)).eval ρ = some (.lit (.nat m)) := rfl
              have hsem : IxCC.Lam.Prim.sem .natMod [n, m] = some (IxCC.Src.PrimResult.nat n) := by
                show some (IxCC.Src.PrimResult.nat (if (m == 0) = true then n else n % m)) =
                  some (IxCC.Src.PrimResult.nat n)
                rw [hmod]; cases (m == 0) <;> rfl
              simp only [evalRhs, evalArgs, ha, hlit, primResult, Fir.natArgs, Option.map_some,
                hsem, IxCC.Sem.Result.ofOption]
            · split
              · rename_i hc
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                obtain ⟨rfl, _⟩ := hc
                have hlit : (Arg.lit (.nat (2 ^ 64))).eval ρ = some (.lit (.nat (2 ^ 64))) := rfl
                cases ha : a.eval ρ with
                | none => simp only [evalRhs, evalArgs, ha]
                | some v =>
                  cases v with
                  | lit l =>
                    cases l with
                    | nat n =>
                      have hsemW : IxCC.Lam.Prim.sem (.word .w64 .ofNat) [n] =
                          some (IxCC.Src.PrimResult.nat (n % 2 ^ 64)) := rfl
                      have hsemM : IxCC.Lam.Prim.sem .natMod [n, 2 ^ 64] =
                          some (IxCC.Src.PrimResult.nat (n % 2 ^ 64)) := rfl
                      simp only [evalRhs, evalArgs, ha, hlit, primResult, Fir.natArgs, Option.map_some,
                        hsemW, hsemM]
                    | str _ =>
                      simp only [evalRhs, evalArgs, ha, hlit, primResult, Fir.natArgs, Fir.arrResult]
                  | ctor _ _ =>
                    simp only [evalRhs, evalArgs, ha, hlit, primResult, Fir.natArgs, Fir.arrResult]
                  | erased =>
                    simp only [evalRhs, evalArgs, ha, hlit, primResult, Fir.natArgs, Fir.arrResult]
              · rfl
          | str _ => rfl
        | var _ | erased => rfl
      · cases b with
        | lit l => cases l <;> rfl
        | var _ | erased => rfl
    | natLand =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · rfl
      · rfl
      · unfold foldWord64Rhs; dsimp only
        split
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          obtain ⟨na, hna, ha⟩ := word64Arg_eval hEnv hc.1.1.1
          obtain ⟨nb, hnb, hb⟩ := word64Arg_eval hEnv hc.1.1.2
          have hsemW : IxCC.Lam.Prim.sem (.word .w64 .land) [na, nb] =
              some (IxCC.Src.PrimResult.nat (na &&& nb)) := by
            have h1 : decide (na < 2 ^ 64) = true := decide_eq_true hna
            have h2 : decide (nb < 2 ^ 64) = true := decide_eq_true hnb
            show (if false then none
                  else if decide (na < 2 ^ 64) && decide (nb < 2 ^ 64) then
                    some (IxCC.Src.PrimResult.nat (na &&& nb))
                  else none) = some (IxCC.Src.PrimResult.nat (na &&& nb))
            rw [h1, h2]; rfl
          have hsemN : IxCC.Lam.Prim.sem .natLand [na, nb] =
              some (IxCC.Src.PrimResult.nat (na &&& nb)) := rfl
          simp only [evalRhs, evalArgs, ha, hb, primResult, Fir.natArgs, Option.map_some,
            hsemW, hsemN]
        · rfl
      · rfl
    | natLor =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · rfl
      · rfl
      · unfold foldWord64Rhs; dsimp only
        split
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          obtain ⟨na, hna, ha⟩ := word64Arg_eval hEnv hc.1.1.1
          obtain ⟨nb, hnb, hb⟩ := word64Arg_eval hEnv hc.1.1.2
          have hsemW : IxCC.Lam.Prim.sem (.word .w64 .lor) [na, nb] =
              some (IxCC.Src.PrimResult.nat (na ||| nb)) := by
            have h1 : decide (na < 2 ^ 64) = true := decide_eq_true hna
            have h2 : decide (nb < 2 ^ 64) = true := decide_eq_true hnb
            show (if false then none
                  else if decide (na < 2 ^ 64) && decide (nb < 2 ^ 64) then
                    some (IxCC.Src.PrimResult.nat (na ||| nb))
                  else none) = some (IxCC.Src.PrimResult.nat (na ||| nb))
            rw [h1, h2]; rfl
          have hsemN : IxCC.Lam.Prim.sem .natLor [na, nb] =
              some (IxCC.Src.PrimResult.nat (na ||| nb)) := rfl
          simp only [evalRhs, evalArgs, ha, hb, primResult, Fir.natArgs, Option.map_some,
            hsemW, hsemN]
        · rfl
      · rfl
    | natXor =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · rfl
      · rfl
      · unfold foldWord64Rhs; dsimp only
        split
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          obtain ⟨na, hna, ha⟩ := word64Arg_eval hEnv hc.1.1.1
          obtain ⟨nb, hnb, hb⟩ := word64Arg_eval hEnv hc.1.1.2
          have hsemW : IxCC.Lam.Prim.sem (.word .w64 .xor) [na, nb] =
              some (IxCC.Src.PrimResult.nat (na ^^^ nb)) := by
            have h1 : decide (na < 2 ^ 64) = true := decide_eq_true hna
            have h2 : decide (nb < 2 ^ 64) = true := decide_eq_true hnb
            show (if false then none
                  else if decide (na < 2 ^ 64) && decide (nb < 2 ^ 64) then
                    some (IxCC.Src.PrimResult.nat (na ^^^ nb))
                  else none) = some (IxCC.Src.PrimResult.nat (na ^^^ nb))
            rw [h1, h2]; rfl
          have hsemN : IxCC.Lam.Prim.sem .natXor [na, nb] =
              some (IxCC.Src.PrimResult.nat (na ^^^ nb)) := rfl
          simp only [evalRhs, evalArgs, ha, hb, primResult, Fir.natArgs, Option.map_some,
            hsemW, hsemN]
        · rfl
      · rfl
    | natPow =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · rfl
      · simp [foldWord64Rhs]
      · cases a with
        | lit la =>
          cases la with
          | nat na =>
            cases b with
            | lit lb =>
              cases lb with
              | nat nb =>
                unfold foldWord64Rhs
                split
                · have hsem : IxCC.Lam.Prim.sem .natPow [na, nb] =
                      some (IxCC.Src.PrimResult.nat (na ^ nb)) := rfl
                  simp only [evalRhs, evalArgs, Arg.eval, primResult, Fir.natArgs,
                    Option.map_some, hsem, IxCC.Sem.Result.ofOption]
                · rfl
              | str _ => rfl
            | var _ | erased => rfl
          | str _ => rfl
        | var _ | erased => rfl
      · simp [foldWord64Rhs]
    | natShl =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · rfl
      · simp [foldWord64Rhs]
      · cases a with
        | lit la =>
          cases la with
          | nat na =>
            cases b with
            | lit lb =>
              cases lb with
              | nat nb =>
                unfold foldWord64Rhs
                split
                · have hsem : IxCC.Lam.Prim.sem .natShl [na, nb] =
                      some (IxCC.Src.PrimResult.nat (Nat.shiftLeft na nb)) := by
                    show some (IxCC.Src.PrimResult.nat (na * 2 ^ nb)) =
                      some (IxCC.Src.PrimResult.nat (na <<< nb))
                    rw [Nat.shiftLeft_eq]
                  simp only [evalRhs, evalArgs, Arg.eval, primResult, Fir.natArgs,
                    Option.map_some, hsem, IxCC.Sem.Result.ofOption]
                · rfl
              | str _ => rfl
            | var _ | erased => rfl
          | str _ => rfl
        | var _ | erased => rfl
      · simp [foldWord64Rhs]
    | _ => rfl

private theorem foldWord64SubArgs?_spec {fsh : FunShapes} {ρ : Env} {c1 c2 a : Arg} {kLit : Nat}
    (hEnv : ∀ x, isWord64Shape (fsh.var x) = true →
      ∃ n : Nat, n < 2 ^ 64 ∧ ρ.get? x = some (.lit (.nat n)))
    (h : foldWord64SubArgs? fsh c1 c2 = some (a, kLit)) :
    ∃ n c : Nat,
      n < 2 ^ 64 ∧ kLit < 2 ^ 64 ∧ c = 2 ^ 64 - kLit ∧
      a.eval ρ = some (.lit (.nat n)) ∧
      ((c1.eval ρ = some (.lit (.nat c)) ∧ c2.eval ρ = some (.lit (.nat n))) ∨
       (c1.eval ρ = some (.lit (.nat n)) ∧ c2.eval ρ = some (.lit (.nat c)))) := by
  cases c1 with
  | lit l1 =>
    cases l1 with
    | nat c =>
      unfold foldWord64SubArgs? at h; dsimp only at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨n, hn, ha⟩ := word64Arg_eval hEnv hc.2
        exact ⟨n, c, hn, by omega, by omega, ha, Or.inl ⟨rfl, ha⟩⟩
      · cases c2 with
        | lit l2 =>
          cases l2 with
          | nat c' =>
            dsimp only at h
            split at h
            · rename_i hc
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨c, c', hc.2, by omega, by omega, rfl, Or.inr ⟨rfl, rfl⟩⟩
            · cases h
          | str _ => cases h
        | var _ | erased => cases h
    | str _ =>
      cases c2 with
      | lit l2 =>
        cases l2 with
        | nat c =>
          unfold foldWord64SubArgs? at h; dsimp only at h
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨n, hn, ha⟩ := word64Arg_eval hEnv hc.2
            exact ⟨n, c, hn, by omega, by omega, ha, Or.inr ⟨ha, rfl⟩⟩
          · cases h
        | str _ => cases h
      | var _ | erased => cases h
  | var _ | erased =>
    cases c2 with
    | lit l2 =>
      cases l2 with
      | nat c =>
        unfold foldWord64SubArgs? at h; dsimp only at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨n, hn, ha⟩ := word64Arg_eval hEnv hc.2
          exact ⟨n, c, hn, by omega, by omega, ha, Or.inr ⟨ha, rfl⟩⟩
        · cases h
      | str _ => cases h
    | var _ | erased => cases h

/-- Exact `Fir.eval` soundness of `foldWord64SubStep?`: replacing a 2-step 64-bit modular
constant subtraction `u := c + a; y := u % 2^64` (with `u` dead in `k'`) by
`y := UInt64.sub a (2^64 - c)` preserves `Fir.eval` identically for every clock `k`. -/
theorem eval_foldWord64SubStep {P : Program} {fsh : FunShapes}
    {u y u' m kLit k : Nat} {c1 c2 a : Arg} {k' : Code}
    {ρ : Env} {J : List Fir.JEntry}
    (hStep : foldWord64SubStep? fsh u c1 c2 y u' m k' = some (a, kLit))
    (hEnv : ∀ x, isWord64Shape (fsh.var x) = true →
      ∃ n : Nat, n < 2 ^ 64 ∧ ρ.get? x = some (.lit (.nat n))) :
    Fir.eval P k ρ J (.bind u (.prim .natAdd [c1, c2])
      (.bind y (.prim .natMod [.var u', .lit (.nat m)]) k')) =
    Fir.eval P k ρ J (.bind y (.prim (.word .w64 .sub) [a, .lit (.nat kLit)]) k') := by
  unfold foldWord64SubStep? at hStep
  split at hStep
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨hm, hu'⟩, _⟩, hNoRead⟩, _⟩ := hc
    rw [hm, hu']
    obtain ⟨n, c, hn, hkLt, hck, haEval, hPair⟩ := foldWord64SubArgs?_spec hEnv hStep
    have hAddEval : evalRhs P ρ (.prim .natAdd [c1, c2]) = .ok (.lit (.nat (c + n))) := by
      rcases hPair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hsem : IxCC.Lam.Prim.sem .natAdd [c, n] = some (IxCC.Src.PrimResult.nat (c + n)) := rfl
        simp only [evalRhs, evalArgs, h1, h2, primResult, Fir.natArgs, Option.map_some, hsem]
      · have hsem : IxCC.Lam.Prim.sem .natAdd [n, c] = some (IxCC.Src.PrimResult.nat (c + n)) := by
          show some (IxCC.Src.PrimResult.nat (n + c)) = some (IxCC.Src.PrimResult.nat (c + n))
          rw [Nat.add_comm]
        simp only [evalRhs, evalArgs, h1, h2, primResult, Fir.natArgs, Option.map_some, hsem]
    set ρ₁ : Env := ρ.insert u (.lit (.nat (c + n)))
    have hModEval : evalRhs P ρ₁ (.prim .natMod [.var u, .lit (.nat (2 ^ 64))]) =
        .ok (.lit (.nat ((c + n) % 2 ^ 64))) := by
      have hu : (Arg.var u).eval ρ₁ = some (.lit (.nat (c + n))) := by
        simp [Arg.eval, ρ₁, IxCC.Src.NatMap.get?_insert_self]
      have hlit : (Arg.lit (.nat (2 ^ 64))).eval ρ₁ = some (.lit (.nat (2 ^ 64))) := rfl
      have hsem : IxCC.Lam.Prim.sem .natMod [c + n, 2 ^ 64] =
          some (IxCC.Src.PrimResult.nat ((c + n) % 2 ^ 64)) := rfl
      simp only [evalRhs, evalArgs, hu, hlit, primResult, Fir.natArgs, Option.map_some, hsem]
    have hSubEval : evalRhs P ρ (.prim (.word .w64 .sub) [a, .lit (.nat kLit)]) =
        .ok (.lit (.nat ((c + n) % 2 ^ 64))) := by
      have hlit : (Arg.lit (.nat kLit)).eval ρ = some (.lit (.nat kLit)) := rfl
      have hsem : IxCC.Lam.Prim.sem (.word .w64 .sub) [n, kLit] =
          some (IxCC.Src.PrimResult.nat ((c + n) % 2 ^ 64)) := by
        have h1 : decide (n < 2 ^ 64) = true := decide_eq_true hn
        have h2 : decide (kLit < 2 ^ 64) = true := decide_eq_true hkLt
        show (if false then none
              else if decide (n < 2 ^ 64) && decide (kLit < 2 ^ 64) then
                some (IxCC.Src.PrimResult.nat ((2 ^ 64 - kLit + n) % 2 ^ 64))
              else none) = some (IxCC.Src.PrimResult.nat ((c + n) % 2 ^ 64))
        rw [h1, h2, ← hck]; rfl
      simp only [evalRhs, evalArgs, haEval, hlit, primResult, Fir.natArgs, Option.map_some, hsem]
    rw [Fir.eval.eq_def]; dsimp only
    rw [hAddEval]; dsimp only
    rw [Fir.eval.eq_def]; dsimp only
    rw [hModEval]; dsimp only
    conv_rhs => rw [Fir.eval.eq_def]
    dsimp only
    rw [hSubEval]; dsimp only
    apply eval_congr_unused _ hNoRead
    intro v hvu
    by_cases hvy : v = y
    · subst hvy; simp [IxCC.Src.NatMap.get?_insert_self]
    · rw [IxCC.Src.NatMap.get?_insert_ne _ _ hvy,
        IxCC.Src.NatMap.get?_insert_ne _ _ hvy,
        IxCC.Src.NatMap.get?_insert_ne _ _ hvu]
  · cases hStep

private theorem foldWord64VarSubStep?_spec {fsh : FunShapes} {ρ : Env}
    {w m1 u y u' m2 : Nat} {b c1 c2 a : Arg} {k' : Code}
    (hEnv : ∀ x, isWord64Shape (fsh.var x) = true →
      ∃ n : Nat, n < 2 ^ 64 ∧ ρ.get? x = some (.lit (.nat n)))
    (hStep : foldWord64VarSubStep? fsh w m1 b u c1 c2 y u' m2 k' = some a) :
    m1 = 2 ^ 64 ∧ m2 = 2 ^ 64 ∧ u' = u ∧ w ≠ u ∧ w ≠ y ∧ u ≠ y ∧
    codeReadsVar w k' = false ∧ codeReadsVar u k' = false ∧
    ∃ na nb : Nat, na < 2 ^ 64 ∧ nb < 2 ^ 64 ∧
      a.eval ρ = some (.lit (.nat na)) ∧
      b.eval ρ = some (.lit (.nat nb)) ∧
      argReadsVar w a = false ∧
      ((c1 = .var w ∧ c2 = a) ∨ (c2 = .var w ∧ c1 = a)) := by
  unfold foldWord64VarSubStep? at hStep
  split at hStep
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm1, hm2⟩, hu'⟩, hwu⟩, hwy⟩, huy⟩, hNoW⟩, hNoU⟩, hbW⟩, _⟩ := hc
    obtain ⟨nb, hnb, hbEval⟩ := word64Arg_eval hEnv hbW
    refine ⟨hm1, hm2, hu', hwu, hwy, huy, hNoW, hNoU, ?_⟩
    split at hStep
    · rename_i h1
      simp only [Option.some.injEq] at hStep; subst hStep
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
      obtain ⟨⟨hc1, hNoA⟩, haW⟩ := h1
      obtain ⟨na, hna, haEval⟩ := word64Arg_eval hEnv haW
      exact ⟨na, nb, hna, hnb, haEval, hbEval, hNoA, Or.inl ⟨hc1, rfl⟩⟩
    · split at hStep
      · rename_i h2
        simp only [Option.some.injEq] at hStep; subst hStep
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2
        obtain ⟨⟨hc2, hNoA⟩, haW⟩ := h2
        obtain ⟨na, hna, haEval⟩ := word64Arg_eval hEnv haW
        exact ⟨na, nb, hna, hnb, haEval, hbEval, hNoA, Or.inr ⟨hc2, rfl⟩⟩
      · cases hStep
  · cases hStep

/-- Exact `Fir.eval` soundness of `foldWord64VarSubStep?` (`.natMod` form): replacing
a 3-step 64-bit modular variable subtraction `w := 2^64 - b; u := w + a; y := u % 2^64`
(with `w`, `u` dead in `k'`) by `y := UInt64.sub a b` preserves `Fir.eval` identically. -/
theorem eval_foldWord64VarSubStep {P : Program} {fsh : FunShapes}
    {w m1 u y u' m2 k : Nat} {b c1 c2 a : Arg} {k' : Code}
    {ρ : Env} {J : List Fir.JEntry}
    (hStep : foldWord64VarSubStep? fsh w m1 b u c1 c2 y u' m2 k' = some a)
    (hEnv : ∀ x, isWord64Shape (fsh.var x) = true →
      ∃ n : Nat, n < 2 ^ 64 ∧ ρ.get? x = some (.lit (.nat n))) :
    Fir.eval P k ρ J (.bind w (.prim .natSub [.lit (.nat m1), b])
      (.bind u (.prim .natAdd [c1, c2])
        (.bind y (.prim .natMod [.var u', .lit (.nat m2)]) k'))) =
    Fir.eval P k ρ J (.bind y (.prim (.word .w64 .sub) [a, b]) k') := by
  obtain ⟨rfl, rfl, rfl, _, _, _, hNoW, hNoU, na, nb, hna, hnb, haEval, hbEval, hNoA, hOrder⟩ :=
    foldWord64VarSubStep?_spec hEnv hStep
  have hSub264 : evalRhs P ρ (.prim .natSub [.lit (.nat (2 ^ 64)), b]) =
      .ok (.lit (.nat (2 ^ 64 - nb))) := by
    have hlit : (Arg.lit (.nat (2 ^ 64))).eval ρ = some (.lit (.nat (2 ^ 64))) := rfl
    have hsem : IxCC.Lam.Prim.sem .natSub [2 ^ 64, nb] =
        some (IxCC.Src.PrimResult.nat (2 ^ 64 - nb)) := rfl
    simp only [evalRhs, evalArgs, hlit, hbEval, primResult, Fir.natArgs, Option.map_some, hsem]
  set ρ₁ : Env := ρ.insert w (.lit (.nat (2 ^ 64 - nb)))
  have hwEval : (Arg.var w).eval ρ₁ = some (.lit (.nat (2 ^ 64 - nb))) := by
    simp [Arg.eval, ρ₁, IxCC.Src.NatMap.get?_insert_self]
  have haEval₁ : a.eval ρ₁ = some (.lit (.nat na)) := by
    rw [arg_eval_congr (ρ₂ := ρ) (x := w) (fun v hne => IxCC.Src.NatMap.get?_insert_ne _ _ hne) hNoA]
    exact haEval
  have hAddEval : evalRhs P ρ₁ (.prim .natAdd [c1, c2]) =
      .ok (.lit (.nat (2 ^ 64 - nb + na))) := by
    rcases hOrder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hsem : IxCC.Lam.Prim.sem .natAdd [2 ^ 64 - nb, na] =
          some (IxCC.Src.PrimResult.nat (2 ^ 64 - nb + na)) := rfl
      simp only [evalRhs, evalArgs, hwEval, haEval₁, primResult, Fir.natArgs, Option.map_some, hsem]
    · have hsem : IxCC.Lam.Prim.sem .natAdd [na, 2 ^ 64 - nb] =
          some (IxCC.Src.PrimResult.nat (2 ^ 64 - nb + na)) := by
        show some (IxCC.Src.PrimResult.nat (na + (2 ^ 64 - nb))) =
          some (IxCC.Src.PrimResult.nat (2 ^ 64 - nb + na))
        rw [Nat.add_comm]
      simp only [evalRhs, evalArgs, haEval₁, hwEval, primResult, Fir.natArgs, Option.map_some, hsem]
  set ρ₂ : Env := ρ₁.insert u' (.lit (.nat (2 ^ 64 - nb + na)))
  have hModEval : evalRhs P ρ₂ (.prim .natMod [.var u', .lit (.nat (2 ^ 64))]) =
      .ok (.lit (.nat ((2 ^ 64 - nb + na) % 2 ^ 64))) := by
    have hu : (Arg.var u').eval ρ₂ = some (.lit (.nat (2 ^ 64 - nb + na))) := by
      simp [Arg.eval, ρ₂, IxCC.Src.NatMap.get?_insert_self]
    have hlit : (Arg.lit (.nat (2 ^ 64))).eval ρ₂ = some (.lit (.nat (2 ^ 64))) := rfl
    have hsem : IxCC.Lam.Prim.sem .natMod [2 ^ 64 - nb + na, 2 ^ 64] =
        some (IxCC.Src.PrimResult.nat ((2 ^ 64 - nb + na) % 2 ^ 64)) := rfl
    simp only [evalRhs, evalArgs, hu, hlit, primResult, Fir.natArgs, Option.map_some, hsem]
  have hWSubEval : evalRhs P ρ (.prim (.word .w64 .sub) [a, b]) =
      .ok (.lit (.nat ((2 ^ 64 - nb + na) % 2 ^ 64))) := by
    have hsem : IxCC.Lam.Prim.sem (.word .w64 .sub) [na, nb] =
        some (IxCC.Src.PrimResult.nat ((2 ^ 64 - nb + na) % 2 ^ 64)) := by
      have h1 : decide (na < 2 ^ 64) = true := decide_eq_true hna
      have h2 : decide (nb < 2 ^ 64) = true := decide_eq_true hnb
      show (if false then none
            else if decide (na < 2 ^ 64) && decide (nb < 2 ^ 64) then
              some (IxCC.Src.PrimResult.nat ((2 ^ 64 - nb + na) % 2 ^ 64))
            else none) = some (IxCC.Src.PrimResult.nat ((2 ^ 64 - nb + na) % 2 ^ 64))
      rw [h1, h2]; rfl
    simp only [evalRhs, evalArgs, haEval, hbEval, primResult, Fir.natArgs, Option.map_some, hsem]
  rw [Fir.eval.eq_def]; dsimp only
  rw [hSub264]; dsimp only
  rw [Fir.eval.eq_def]; dsimp only
  rw [hAddEval]; dsimp only
  rw [Fir.eval.eq_def]; dsimp only
  rw [hModEval]; dsimp only
  conv_rhs => rw [Fir.eval.eq_def]
  dsimp only
  rw [hWSubEval]; dsimp only
  set val : Fir.Val := .lit (.nat ((2 ^ 64 - nb + na) % 2 ^ 64))
  trans Fir.eval P k (ρ₁.insert y val) J k'
  · apply eval_congr_unused _ hNoU
    intro v hvu
    by_cases hvy : v = y
    · subst hvy; simp [IxCC.Src.NatMap.get?_insert_self]
    · rw [IxCC.Src.NatMap.get?_insert_ne _ _ hvy,
        IxCC.Src.NatMap.get?_insert_ne _ _ hvy,
        IxCC.Src.NatMap.get?_insert_ne _ _ hvu]
  · apply eval_congr_unused _ hNoW
    intro v hvw
    by_cases hvy : v = y
    · subst hvy; simp [IxCC.Src.NatMap.get?_insert_self]
    · rw [IxCC.Src.NatMap.get?_insert_ne _ _ hvy,
        IxCC.Src.NatMap.get?_insert_ne _ _ hvy,
        IxCC.Src.NatMap.get?_insert_ne _ _ hvw]

/-- Exact `Fir.eval` soundness of `foldWord64VarSubStep?` (`.word .w64 .ofNat` form). -/
theorem eval_foldWord64VarSubStep_ofNat {P : Program} {fsh : FunShapes}
    {w m1 u y u' k : Nat} {b c1 c2 a : Arg} {k' : Code}
    {ρ : Env} {J : List Fir.JEntry}
    (hStep : foldWord64VarSubStep? fsh w m1 b u c1 c2 y u' (2 ^ 64) k' = some a)
    (hEnv : ∀ x, isWord64Shape (fsh.var x) = true →
      ∃ n : Nat, n < 2 ^ 64 ∧ ρ.get? x = some (.lit (.nat n))) :
    Fir.eval P k ρ J (.bind w (.prim .natSub [.lit (.nat m1), b])
      (.bind u (.prim .natAdd [c1, c2])
        (.bind y (.prim (.word .w64 .ofNat) [.var u']) k'))) =
    Fir.eval P k ρ J (.bind y (.prim (.word .w64 .sub) [a, b]) k') := by
  obtain ⟨rfl, _, rfl, _, _, _, hNoW, hNoU, na, nb, hna, hnb, haEval, hbEval, hNoA, hOrder⟩ :=
    foldWord64VarSubStep?_spec hEnv hStep
  have hSub264 : evalRhs P ρ (.prim .natSub [.lit (.nat (2 ^ 64)), b]) =
      .ok (.lit (.nat (2 ^ 64 - nb))) := by
    have hlit : (Arg.lit (.nat (2 ^ 64))).eval ρ = some (.lit (.nat (2 ^ 64))) := rfl
    have hsem : IxCC.Lam.Prim.sem .natSub [2 ^ 64, nb] =
        some (IxCC.Src.PrimResult.nat (2 ^ 64 - nb)) := rfl
    simp only [evalRhs, evalArgs, hlit, hbEval, primResult, Fir.natArgs, Option.map_some, hsem]
  set ρ₁ : Env := ρ.insert w (.lit (.nat (2 ^ 64 - nb)))
  have hwEval : (Arg.var w).eval ρ₁ = some (.lit (.nat (2 ^ 64 - nb))) := by
    simp [Arg.eval, ρ₁, IxCC.Src.NatMap.get?_insert_self]
  have haEval₁ : a.eval ρ₁ = some (.lit (.nat na)) := by
    rw [arg_eval_congr (ρ₂ := ρ) (x := w) (fun v hne => IxCC.Src.NatMap.get?_insert_ne _ _ hne) hNoA]
    exact haEval
  have hAddEval : evalRhs P ρ₁ (.prim .natAdd [c1, c2]) =
      .ok (.lit (.nat (2 ^ 64 - nb + na))) := by
    rcases hOrder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hsem : IxCC.Lam.Prim.sem .natAdd [2 ^ 64 - nb, na] =
          some (IxCC.Src.PrimResult.nat (2 ^ 64 - nb + na)) := rfl
      simp only [evalRhs, evalArgs, hwEval, haEval₁, primResult, Fir.natArgs, Option.map_some, hsem]
    · have hsem : IxCC.Lam.Prim.sem .natAdd [na, 2 ^ 64 - nb] =
          some (IxCC.Src.PrimResult.nat (2 ^ 64 - nb + na)) := by
        show some (IxCC.Src.PrimResult.nat (na + (2 ^ 64 - nb))) =
          some (IxCC.Src.PrimResult.nat (2 ^ 64 - nb + na))
        rw [Nat.add_comm]
      simp only [evalRhs, evalArgs, haEval₁, hwEval, primResult, Fir.natArgs, Option.map_some, hsem]
  set ρ₂ : Env := ρ₁.insert u' (.lit (.nat (2 ^ 64 - nb + na)))
  have hOfNatEval : evalRhs P ρ₂ (.prim (.word .w64 .ofNat) [.var u']) =
      .ok (.lit (.nat ((2 ^ 64 - nb + na) % 2 ^ 64))) := by
    have hu : (Arg.var u').eval ρ₂ = some (.lit (.nat (2 ^ 64 - nb + na))) := by
      simp [Arg.eval, ρ₂, IxCC.Src.NatMap.get?_insert_self]
    have hsem : IxCC.Lam.Prim.sem (.word .w64 .ofNat) [2 ^ 64 - nb + na] =
        some (IxCC.Src.PrimResult.nat ((2 ^ 64 - nb + na) % 2 ^ 64)) := rfl
    simp only [evalRhs, evalArgs, hu, primResult, Fir.natArgs, Option.map_some, hsem]
  have hWSubEval : evalRhs P ρ (.prim (.word .w64 .sub) [a, b]) =
      .ok (.lit (.nat ((2 ^ 64 - nb + na) % 2 ^ 64))) := by
    have hsem : IxCC.Lam.Prim.sem (.word .w64 .sub) [na, nb] =
        some (IxCC.Src.PrimResult.nat ((2 ^ 64 - nb + na) % 2 ^ 64)) := by
      have h1 : decide (na < 2 ^ 64) = true := decide_eq_true hna
      have h2 : decide (nb < 2 ^ 64) = true := decide_eq_true hnb
      show (if false then none
            else if decide (na < 2 ^ 64) && decide (nb < 2 ^ 64) then
              some (IxCC.Src.PrimResult.nat ((2 ^ 64 - nb + na) % 2 ^ 64))
            else none) = some (IxCC.Src.PrimResult.nat ((2 ^ 64 - nb + na) % 2 ^ 64))
      rw [h1, h2]; rfl
    simp only [evalRhs, evalArgs, haEval, hbEval, primResult, Fir.natArgs, Option.map_some, hsem]
  rw [Fir.eval.eq_def]; dsimp only
  rw [hSub264]; dsimp only
  rw [Fir.eval.eq_def]; dsimp only
  rw [hAddEval]; dsimp only
  rw [Fir.eval.eq_def]; dsimp only
  rw [hOfNatEval]; dsimp only
  conv_rhs => rw [Fir.eval.eq_def]
  dsimp only
  rw [hWSubEval]; dsimp only
  set val : Fir.Val := .lit (.nat ((2 ^ 64 - nb + na) % 2 ^ 64))
  trans Fir.eval P k (ρ₁.insert y val) J k'
  · apply eval_congr_unused _ hNoU
    intro v hvu
    by_cases hvy : v = y
    · subst hvy; simp [IxCC.Src.NatMap.get?_insert_self]
    · rw [IxCC.Src.NatMap.get?_insert_ne _ _ hvy,
        IxCC.Src.NatMap.get?_insert_ne _ _ hvy,
        IxCC.Src.NatMap.get?_insert_ne _ _ hvu]
  · apply eval_congr_unused _ hNoW
    intro v hvw
    by_cases hvy : v = y
    · subst hvy; simp [IxCC.Src.NatMap.get?_insert_self]
    · rw [IxCC.Src.NatMap.get?_insert_ne _ _ hvy,
        IxCC.Src.NatMap.get?_insert_ne _ _ hvy,
        IxCC.Src.NatMap.get?_insert_ne _ _ hvw]

/-! ### `S3-1`: Shape-Checked Soundness & Whole-Program `evalCall` Simulation -/

/-- Direct soundness of `isSmallNatShape` against `IxCC.Fir.Shape.ValOk`: any value matching
a shape accepted by `isSmallNatShape` is a `Nat` literal strictly below `natLimit` (`2^56`).
Discharges the former unproved `hEnv` premise directly from `Fir.Shape.Checked`! -/
theorem valOk_lt_natLimit_of_isSmallNatShape
    {cert : ShapeCert} {enc : IxCC.Fir.Shape.ArrEnc} {σ : Shape} {v : Fir.Val}
    (hSmall : isSmallNatShape σ = true)
    (hVal : IxCC.Fir.Shape.ValOk cert enc σ v) :
    ∃ n : Nat, n < natLimit ∧ v = .lit (.nat n) :=
  GuessLower.valOk_isSmallNatShape hSmall hVal

/-- Direct soundness of `isWord64Shape` against `IxCC.Fir.Shape.ValOk`: any value matching
a shape accepted by `isWord64Shape` is a `Nat` literal strictly below `2^64`.
Discharges the former unproved `hEnv` premise directly from `Fir.Shape.Checked`! -/
theorem valOk_lt_2p64_of_isWord64Shape
    {cert : ShapeCert} {enc : IxCC.Fir.Shape.ArrEnc} {σ : Shape} {v : Fir.Val}
    (hW64 : isWord64Shape σ = true)
    (hVal : IxCC.Fir.Shape.ValOk cert enc σ v) :
    ∃ n : Nat, n < 2 ^ 64 ∧ v = .lit (.nat n) :=
  GuessLower.valOk_isWord64Shape hW64 hVal

/-- Environment-level bridge from `IxCC.Fir.Shape.EnvOk` to `< natLimit` values on every
bound variable with `isSmallNatShape (fsh.var x) = true`. -/
theorem envOk_implies_smallNatEnv
    {cert : ShapeCert} {enc : IxCC.Fir.Shape.ArrEnc} {fsh : FunShapes} {ρ : Env}
    (hEnv : IxCC.Fir.Shape.EnvOk cert enc fsh ρ)
    (x : Var) (v : Fir.Val)
    (hSmall : isSmallNatShape (fsh.var x) = true)
    (hGet : ρ.get? x = some v) :
    ∃ n : Nat, n < natLimit ∧ v = .lit (.nat n) :=
  valOk_lt_natLimit_of_isSmallNatShape hSmall (hEnv x v hGet)

/-- Environment-level bridge from `IxCC.Fir.Shape.EnvOk` to `< 2^64` values on every
bound variable with `isWord64Shape (fsh.var x) = true`. -/
theorem envOk_implies_word64Env
    {cert : ShapeCert} {enc : IxCC.Fir.Shape.ArrEnc} {fsh : FunShapes} {ρ : Env}
    (hEnv : IxCC.Fir.Shape.EnvOk cert enc fsh ρ)
    (x : Var) (v : Fir.Val)
    (hW64 : isWord64Shape (fsh.var x) = true)
    (hGet : ρ.get? x = some v) :
    ∃ n : Nat, n < 2 ^ 64 ∧ v = .lit (.nat n) :=
  valOk_lt_2p64_of_isWord64Shape hW64 (hEnv x v hGet)

/-- Minimal decidable variable-scoping check for `Arg`: every read variable is in `scope`. -/
def argScoped (scope : IxCC.Src.NatSet) : Arg → Bool
  | .var x => scope.contains x
  | _ => true

/-- Minimal decidable variable-scoping check for `Rhs`. -/
def rhsScoped (scope : IxCC.Src.NatSet) : Rhs → Bool
  | .arg a => argScoped scope a
  | .ctor _ as | .prim _ as | .call _ as => as.all (argScoped scope)
  | .proj x _ _ => scope.contains x

/-- Insert a list of bound variables into a `NatSet` scope. -/
def insertScopeVars (scope : IxCC.Src.NatSet) : List Var → IxCC.Src.NatSet
  | [] => scope
  | x :: xs => insertScopeVars (scope.insert x) xs

mutual

/-- Minimal decidable variable-scoping check for `Code`: every read variable is bound by an
enclosing parameter, `bind`, or `jp`. Required for backward soundness of `foldOversizedNatCmp`,
which eliminates reads of `< 2^56`-shaped operands when folding comparisons against `M ≥ 2^56`. -/
def codeScoped (scope : IxCC.Src.NatSet) : Code → Bool
  | .bind x r k => rhsScoped scope r && codeScoped (scope.insert x) k
  | .jp _ ps _ b k => codeScoped (insertScopeVars scope ps) b && codeScoped scope k
  | .jmp _ as | .tcall _ as => as.all (argScoped scope)
  | .case x alts d => scope.contains x && altsScoped scope alts && optScoped scope d
  | .ret a => argScoped scope a
  | .trap => true

def altsScoped (scope : IxCC.Src.NatSet) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => codeScoped scope b && altsScoped scope rest

def optScoped (scope : IxCC.Src.NatSet) : Option Code → Bool
  | none => true
  | some c => codeScoped scope c

end

/-- Every variable read inside `fd.body` is bound in `fd.params` or an enclosing binder. -/
def funScoped (fd : Fun) : Bool :=
  codeScoped (insertScopeVars .leaf (fd.params.map Prod.fst)) fd.body

/-- Every function present in `P` is well-scoped (every read variable is in scope). -/
def ProgramScoped (P : Program) : Prop :=
  ∀ f fd, P.fun? f = some fd → funScoped fd = true

/-- Semantic scope invariant: every variable in `scope` is bound in `ρ`. -/
def ScopeInEnv (scope : IxCC.Src.NatSet) (ρ : Env) : Prop :=
  ∀ x, scope.contains x = true → ∃ v, ρ.get? x = some v

private theorem natSet_contains_insert (s : IxCC.Src.NatSet) (x y : Var) :
    (s.insert x).contains y = (y == x || s.contains y) := by
  unfold IxCC.Src.NatSet.insert IxCC.Src.NatMap.contains
  by_cases hyx : y = x
  · subst hyx
    simp [IxCC.Src.NatMap.get?_insert_self]
  · simp [IxCC.Src.NatMap.get?_insert_ne _ _ hyx, beq_false_of_ne hyx]

private theorem scopeInEnv_leaf (ρ : Env) : ScopeInEnv .leaf ρ := by
  intro x hx
  simp [IxCC.Src.NatMap.contains, IxCC.Src.NatMap.get?] at hx

private theorem scopeInEnv_insert {scope : IxCC.Src.NatSet} {ρ : Env} {x : Var} {v : Fir.Val}
    (h : ScopeInEnv scope ρ) :
    ScopeInEnv (scope.insert x) (ρ.insert x v) := by
  intro y hy
  rw [natSet_contains_insert, Bool.or_eq_true, beq_iff_eq] at hy
  rcases hy with rfl | hy
  · exact ⟨v, IxCC.Src.NatMap.get?_insert_self ρ y v⟩
  · by_cases hyx : y = x
    · subst hyx; exact ⟨v, IxCC.Src.NatMap.get?_insert_self ρ y v⟩
    · obtain ⟨w, hw⟩ := h y hy
      exact ⟨w, by rw [IxCC.Src.NatMap.get?_insert_ne _ _ hyx, hw]⟩

private theorem scopeInEnv_bindAll :
    ∀ {ps : List Var} {vs : List Fir.Val} {scope : IxCC.Src.NatSet} {ρ : Env},
      vs.length = ps.length →
      ScopeInEnv scope ρ →
      ScopeInEnv (insertScopeVars scope ps) (Fir.bindAll ρ ps vs)
  | [], [], _, _, _, h => h
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | p :: ps, v :: vs, scope, ρ, hlen, h =>
    scopeInEnv_bindAll (scope := scope.insert p) (ρ := ρ.insert p v)
      (Nat.succ.inj (by simpa using hlen)) (scopeInEnv_insert (x := p) (v := v) h)

private theorem argScoped_mono_unused {x : Var} {s1 s2 : IxCC.Src.NatSet} {a : Arg}
    (hNo : argReadsVar x a = false) (hsc : argScoped s1 a = true)
    (hsub : ∀ u, u ≠ x → s1.contains u = true → s2.contains u = true) :
    argScoped s2 a = true := by
  cases a with
  | var v =>
    simp only [argReadsVar, beq_eq_false_iff_ne] at hNo
    exact hsub v hNo hsc
  | lit _ | erased => rfl

private theorem argsScoped_mono_unused {x : Var} {s1 s2 : IxCC.Src.NatSet} :
    ∀ {as : List Arg},
      as.any (argReadsVar x) = false → as.all (argScoped s1) = true →
      (∀ u, u ≠ x → s1.contains u = true → s2.contains u = true) →
      as.all (argScoped s2) = true
  | [], _, _, _ => rfl
  | a :: as, hNo, hsc, hsub => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at hNo
    simp only [List.all_cons, Bool.and_eq_true] at hsc ⊢
    exact ⟨argScoped_mono_unused hNo.1 hsc.1 hsub, argsScoped_mono_unused hNo.2 hsc.2 hsub⟩

private theorem rhsScoped_mono_unused {x : Var} {s1 s2 : IxCC.Src.NatSet} {r : Rhs}
    (hNo : rhsReadsVar x r = false) (hsc : rhsScoped s1 r = true)
    (hsub : ∀ u, u ≠ x → s1.contains u = true → s2.contains u = true) :
    rhsScoped s2 r = true := by
  cases r with
  | arg a => exact argScoped_mono_unused hNo hsc hsub
  | ctor _ as | prim _ as | call _ as => exact argsScoped_mono_unused hNo hsc hsub
  | proj v _ _ =>
    simp only [rhsReadsVar, beq_eq_false_iff_ne] at hNo
    exact hsub v hNo hsc

private theorem insertScopeVars_mono {x : Var} :
    ∀ (ps : List Var) {s1 s2 : IxCC.Src.NatSet},
      (∀ u, u ≠ x → s1.contains u = true → s2.contains u = true) →
      ∀ u, u ≠ x → (insertScopeVars s1 ps).contains u = true → (insertScopeVars s2 ps).contains u = true
  | [], _, _, hsub => hsub
  | p :: ps, s1, s2, hsub => by
    refine insertScopeVars_mono ps fun u hux hu => ?_
    rw [natSet_contains_insert, Bool.or_eq_true, beq_iff_eq] at hu ⊢
    rcases hu with rfl | hu
    · exact Or.inl rfl
    · exact Or.inr (hsub u hux hu)

mutual

private theorem codeScoped_mono_unused {x : Var} :
    ∀ {s1 s2 : IxCC.Src.NatSet} {c : Code},
      codeReadsVar x c = false → codeScoped s1 c = true →
      (∀ u, u ≠ x → s1.contains u = true → s2.contains u = true) →
      codeScoped s2 c = true
  | s1, s2, .bind y r k, hNo, hsc, hsub => by
    simp only [codeReadsVar, Bool.or_eq_false_iff] at hNo
    simp only [codeScoped, Bool.and_eq_true] at hsc ⊢
    refine ⟨rhsScoped_mono_unused hNo.1 hsc.1 hsub, codeScoped_mono_unused hNo.2 hsc.2 fun u hux hu => ?_⟩
    rw [natSet_contains_insert, Bool.or_eq_true, beq_iff_eq] at hu ⊢
    rcases hu with rfl | hu
    · exact Or.inl rfl
    · exact Or.inr (hsub u hux hu)
  | s1, s2, .jp j ps isRec b k, hNo, hsc, hsub => by
    simp only [codeReadsVar, Bool.or_eq_false_iff] at hNo
    simp only [codeScoped, Bool.and_eq_true] at hsc ⊢
    exact ⟨codeScoped_mono_unused hNo.1 hsc.1 (insertScopeVars_mono ps hsub),
      codeScoped_mono_unused hNo.2 hsc.2 hsub⟩
  | s1, s2, .jmp j as, hNo, hsc, hsub => argsScoped_mono_unused hNo hsc hsub
  | s1, s2, .tcall f as, hNo, hsc, hsub => argsScoped_mono_unused hNo hsc hsub
  | s1, s2, .case v alts d, hNo, hsc, hsub => by
    simp only [codeReadsVar, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hNo
    simp only [codeScoped, Bool.and_eq_true] at hsc ⊢
    exact ⟨⟨hsub v hNo.1.1 hsc.1.1, altsScoped_mono_unused hNo.1.2 hsc.1.2 hsub⟩,
      optScoped_mono_unused hNo.2 hsc.2 hsub⟩
  | s1, s2, .ret a, hNo, hsc, hsub => argScoped_mono_unused hNo hsc hsub
  | _, _, .trap, _, _, _ => rfl

private theorem altsScoped_mono_unused {x : Var} :
    ∀ {s1 s2 : IxCC.Src.NatSet} {alts : List Alt},
      altsReadsVar x alts = false → altsScoped s1 alts = true →
      (∀ u, u ≠ x → s1.contains u = true → s2.contains u = true) →
      altsScoped s2 alts = true
  | _, _, [], _, _, _ => rfl
  | _, _, .mk _ b :: rest, hNo, hsc, hsub => by
    simp only [altsReadsVar, Bool.or_eq_false_iff] at hNo
    simp only [altsScoped, Bool.and_eq_true] at hsc ⊢
    exact ⟨codeScoped_mono_unused hNo.1 hsc.1 hsub, altsScoped_mono_unused hNo.2 hsc.2 hsub⟩

private theorem optScoped_mono_unused {x : Var} :
    ∀ {s1 s2 : IxCC.Src.NatSet} {d : Option Code},
      optReadsVar x d = false → optScoped s1 d = true →
      (∀ u, u ≠ x → s1.contains u = true → s2.contains u = true) →
      optScoped s2 d = true
  | _, _, none, _, _, _ => rfl
  | _, _, some _, hNo, hsc, hsub => codeScoped_mono_unused hNo hsc hsub

end

private inductive JStackScoped : List Fir.JEntry → Prop where
  | nil : JStackScoped []
  | cons {e : Fir.JEntry} {scope : IxCC.Src.NatSet} {rest : List Fir.JEntry}
      (henv : ScopeInEnv scope e.env)
      (hbody : codeScoped (insertScopeVars scope e.params) e.body = true)
      (hrest : JStackScoped rest) :
      JStackScoped (e :: rest)

private theorem jstackScoped_lookupJ :
    ∀ {j : Fir.JoinId} {J : List Fir.JEntry} {e : Fir.JEntry} {rest : List Fir.JEntry},
      JStackScoped J → Fir.lookupJ j J = some (e, rest) →
      ∃ scope, ScopeInEnv scope e.env ∧
        codeScoped (insertScopeVars scope e.params) e.body = true ∧
        JStackScoped (e.after rest)
  | _, [], _, _, _, h => by cases h
  | j, e' :: J', e, rest, .cons henv hbody hrest, h => by
    simp only [Fir.lookupJ] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨_, henv, hbody, ?_⟩
      unfold Fir.JEntry.after
      split
      · exact .cons henv hbody hrest
      · exact hrest
    · exact jstackScoped_lookupJ hrest h

private theorem funList_nodup (P : Program) : (P.funList.map Prod.fst).Nodup := by
  have haux : ∀ (l : List FunId), l.Nodup →
      ((l.filterMap fun f => (P.fun? f).map (f, ·)).map Prod.fst).Nodup := by
    intro l hl
    induction l with
    | nil => simp
    | cons a tl ih =>
      rw [List.nodup_cons] at hl
      simp only [List.filterMap_cons]
      cases hfa : P.fun? a with
      | none => exact ih hl.2
      | some fd =>
        simp only [Option.map_some, List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hl.2⟩
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨⟨fid, fd'⟩, hfm, hEq⟩ := hmem
        dsimp only at hEq
        subst hEq
        rw [List.mem_filterMap] at hfm
        obtain ⟨f', hf', hmap⟩ := hfm
        cases hff : P.fun? f' with
        | none => simp [hff] at hmap
        | some fd0 =>
          simp only [hff, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
          exact hl.1 (hmap.1 ▸ hf')
  exact haux (List.range P.size) List.nodup_range

private theorem fun?_foldl_funList (P : Program) (tr : FunId → Fun → Fun) (f : FunId) :
    (P.funList.foldl (init := P.funs) fun acc (fid, fd) =>
      acc.insert fid (tr fid fd)).get? f =
    if f < P.size then (P.fun? f).map (tr f) else P.fun? f := by
  let xs : List (FunId × Fun) := P.funList.map fun (fid, fd) => (fid, tr fid fd)
  have hfold : (P.funList.foldl (init := P.funs) fun acc (fid, fd) => acc.insert fid (tr fid fd)) =
      xs.foldl (fun acc p => acc.insert p.1 p.2) P.funs := by
    dsimp only [xs]
    rw [List.foldl_map]
  rw [hfold]
  have hnd : (xs.map Prod.fst).Nodup := by
    have : xs.map Prod.fst = P.funList.map Prod.fst := by
      simp [xs, List.map_map, Function.comp_def]
    rw [this]; exact funList_nodup P
  obtain ⟨hNotMem, hMem⟩ := IxCC.Src.NatMap.get?_foldl_insert (fun _ _ => rfl) xs P.funs hnd
  by_cases hlt : f < P.size
  · simp only [hlt, ↓reduceIte]
    cases hpf : P.fun? f with
    | none =>
      simp only [Option.map_none]
      have hnot : f ∉ xs.map Prod.fst := by
        intro hm
        rw [List.mem_map] at hm
        obtain ⟨⟨fid, fd'⟩, hxm, rfl⟩ := hm
        rw [List.mem_map] at hxm
        obtain ⟨⟨fid0, fd0⟩, hflm, hEq⟩ := hxm
        simp only [Prod.mk.injEq] at hEq
        obtain ⟨rfl, _⟩ := hEq
        unfold Program.funList at hflm
        rw [List.mem_filterMap] at hflm
        obtain ⟨f0, _, hmap⟩ := hflm
        cases hf0 : P.fun? f0 with
        | none => simp [hf0] at hmap
        | some fd1 =>
          simp only [hf0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
          obtain ⟨rfl, _⟩ := hmap
          rw [hpf] at hf0; cases hf0
      rw [hNotMem f hnot]; exact hpf
    | some fd =>
      simp only [Option.map_some]
      have hmemFL : (f, fd) ∈ P.funList := by
        unfold Program.funList
        rw [List.mem_filterMap]
        exact ⟨f, List.mem_range.mpr hlt, by simp [hpf]⟩
      have hmemXs : (f, tr f fd) ∈ xs := List.mem_map.mpr ⟨(f, fd), hmemFL, rfl⟩
      exact hMem f (tr f fd) hmemXs
  · simp only [hlt, ↓reduceIte]
    have hnot : f ∉ xs.map Prod.fst := by
      intro hm
      rw [List.mem_map] at hm
      obtain ⟨⟨fid, fd'⟩, hxm, rfl⟩ := hm
      rw [List.mem_map] at hxm
      obtain ⟨⟨fid0, fd0⟩, hflm, hEq⟩ := hxm
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, _⟩ := hEq
      unfold Program.funList at hflm
      rw [List.mem_filterMap] at hflm
      obtain ⟨f0, hf0Range, hmap⟩ := hflm
      cases hf0 : P.fun? f0 with
      | none => simp [hf0] at hmap
      | some fd1 =>
        simp only [hf0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
        obtain ⟨rfl, _⟩ := hmap
        exact hlt (List.mem_range.mp hf0Range)
    exact hNotMem f hnot

private theorem evalRhs_same_ctors {P1 P2 : Program} {ρ : Env} {r : Rhs}
    (hc : P1.ctors = P2.ctors) (hk : P1.known = P2.known) :
    evalRhs P1 ρ r = evalRhs P2 ρ r := by
  cases r with
  | arg _ | ctor _ _ | call _ _ => rfl
  | proj _ _ _ => simp [evalRhs, hk]
  | prim op as =>
    simp only [evalRhs]
    cases evalArgs ρ as with
    | none => rfl
    | some vs =>
      simp only [primResult, Fir.arrResult, Fir.listCtors, Fir.boolVal, Program.ctorInfo?, hc, hk]

private theorem smallNatArg_eval_of_some {cert : ShapeCert} {enc : IxCC.Fir.Shape.ArrEnc}
    {fsh : FunShapes} {ρ : Env} {a : Arg} {v : Fir.Val}
    (hEnv : IxCC.Fir.Shape.EnvOk cert enc fsh ρ)
    (hSmall : isSmallNatArg fsh a = true)
    (hEval : a.eval ρ = some v) :
    ∃ n : Nat, n < natLimit ∧ v = .lit (.nat n) := by
  cases a with
  | lit l =>
    cases l with
    | nat n =>
      simp only [isSmallNatArg, decide_eq_true_eq] at hSmall
      simp only [Arg.eval, Option.some.injEq] at hEval
      exact ⟨n, hSmall, hEval.symm⟩
    | str _ => simp [isSmallNatArg] at hSmall
  | var x =>
    simp only [isSmallNatArg] at hSmall
    exact envOk_implies_smallNatEnv hEnv x v hSmall hEval
  | erased => simp [isSmallNatArg] at hSmall

private theorem smallNatArg_eval_of_scoped {cert : ShapeCert} {enc : IxCC.Fir.Shape.ArrEnc}
    {fsh : FunShapes} {scope : IxCC.Src.NatSet} {ρ : Env} {a : Arg}
    (hEnv : IxCC.Fir.Shape.EnvOk cert enc fsh ρ)
    (hScEnv : ScopeInEnv scope ρ)
    (hScA : argScoped scope a = true)
    (hSmall : isSmallNatArg fsh a = true) :
    ∃ n : Nat, n < natLimit ∧ a.eval ρ = some (.lit (.nat n)) := by
  cases a with
  | lit l =>
    cases l with
    | nat n =>
      simp only [isSmallNatArg, decide_eq_true_eq] at hSmall
      exact ⟨n, hSmall, rfl⟩
    | str _ => simp [isSmallNatArg] at hSmall
  | var x =>
    simp only [isSmallNatArg] at hSmall
    obtain ⟨v, hv⟩ := hScEnv x hScA
    obtain ⟨n, hn, rfl⟩ := envOk_implies_smallNatEnv hEnv x v hSmall hv
    exact ⟨n, hn, hv⟩
  | erased => simp [isSmallNatArg] at hSmall

private theorem word64Arg_eval_of_some {cert : ShapeCert} {enc : IxCC.Fir.Shape.ArrEnc}
    {fsh : FunShapes} {ρ : Env} {a : Arg} {v : Fir.Val}
    (hEnv : IxCC.Fir.Shape.EnvOk cert enc fsh ρ)
    (hW : isWord64Arg fsh a = true)
    (hEval : a.eval ρ = some v) :
    ∃ n : Nat, n < 2 ^ 64 ∧ v = .lit (.nat n) := by
  cases a with
  | lit l =>
    cases l with
    | nat n =>
      simp only [isWord64Arg, decide_eq_true_eq] at hW
      simp only [Arg.eval, Option.some.injEq] at hEval
      exact ⟨n, hW, hEval.symm⟩
    | str _ => simp [isWord64Arg] at hW
  | var x =>
    simp only [isWord64Arg] at hW
    exact envOk_implies_word64Env hEnv x v hW hEval
  | erased => simp [isWord64Arg] at hW

private theorem foldOversizedNatCmpRhs_prim_eq
    {P : Program} {cert : ShapeCert} {enc : IxCC.Fir.Shape.ArrEnc}
    {fsh : FunShapes} {ρ : Env} {op : Prim} {a b : Arg} {va vb : Fir.Val}
    (hEnv : IxCC.Fir.Shape.EnvOk cert enc fsh ρ)
    (ha : a.eval ρ = some va) (hb : b.eval ρ = some vb) :
    evalRhs P ρ (foldOversizedNatCmpRhs P fsh (.prim op [a, b])) =
    evalRhs P ρ (.prim op [a, b]) := by
  have hCheck : ∀ (bval : Bool),
      ((match (generalizing := false) op, a, b with
        | .natBlt, x, .lit (.nat m) =>
          if natLimit ≤ m && isSmallNatArg fsh x then some true else none
        | .natBle, x, .lit (.nat m) =>
          if natLimit ≤ m && isSmallNatArg fsh x then some true else none
        | .natBlt, .lit (.nat m), x =>
          if natLimit ≤ m && isSmallNatArg fsh x then some false else none
        | .natBle, .lit (.nat m), x =>
          if natLimit ≤ m && isSmallNatArg fsh x then some false else none
        | .natBeq, x, .lit (.nat m) =>
          if natLimit ≤ m && isSmallNatArg fsh x then some false else none
        | .natBeq, .lit (.nat m), x =>
          if natLimit ≤ m && isSmallNatArg fsh x then some false else none
        | _, _, _ => none) = some bval) →
      ∀ cInfo, boolCtorInfo? P bval = some cInfo →
      evalRhs P ρ (.ctor cInfo []) = evalRhs P ρ (.prim op [a, b]) := by
    intro bval hFold cInfo hci
    obtain ⟨hbv, har⟩ := boolCtorInfo?_spec hci
    have hGoal : evalRhs P ρ (.ctor cInfo []) = .ok (.ctor cInfo []) := by
      simp [evalRhs, evalArgs, har]
    rw [hGoal]
    cases op with
    | natBlt =>
      cases b with
      | lit lb =>
        cases lb with
        | nat m =>
          dsimp only at hFold
          by_cases hc : (natLimit ≤ m && isSmallNatArg fsh a) = true
          · rw [ite_eq_left hc] at hFold
            simp only [Option.some.injEq] at hFold; subst hFold
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            obtain ⟨n, hn, rfl⟩ := smallNatArg_eval_of_some hEnv hc.2 ha
            have hcmp : decide (n < m) = true := decide_eq_true (by omega)
            have hlit : (Arg.lit (.nat m)).eval ρ = some (.lit (.nat m)) := rfl
            simp [evalRhs, evalArgs, ha, hlit, primResult, Fir.natArgs,
              IxCC.Lam.Prim.sem, hcmp, hbv, IxCC.Sem.Result.ofOption]
          · rw [ite_eq_right hc] at hFold; cases hFold
        | str s =>
          cases a with
          | lit la =>
            cases la with
            | nat m =>
              dsimp only at hFold
              simp [isSmallNatArg] at hFold
            | str _ => cases hFold
          | var _ | erased => cases hFold
      | var x =>
        cases a with
        | lit la =>
          cases la with
          | nat m =>
            dsimp only at hFold
            by_cases hc : (natLimit ≤ m && isSmallNatArg fsh (.var x)) = true
            · rw [ite_eq_left hc] at hFold
              simp only [Option.some.injEq] at hFold; subst hFold
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              obtain ⟨n, hn, rfl⟩ := smallNatArg_eval_of_some hEnv hc.2 hb
              have hcmp : decide (m < n) = false := decide_eq_false (by omega)
              have hlit : (Arg.lit (.nat m)).eval ρ = some (.lit (.nat m)) := rfl
              simp [evalRhs, evalArgs, hb, hlit, primResult, Fir.natArgs,
                IxCC.Lam.Prim.sem, hcmp, hbv, IxCC.Sem.Result.ofOption]
            · rw [ite_eq_right hc] at hFold; cases hFold
          | str _ => cases hFold
        | var _ | erased => cases hFold
      | erased =>
        cases a with
        | lit la =>
          cases la with
          | nat _ => simp [isSmallNatArg] at hFold
          | str _ => cases hFold
        | var _ | erased => cases hFold
    | natBle =>
      cases b with
      | lit lb =>
        cases lb with
        | nat m =>
          dsimp only at hFold
          by_cases hc : (natLimit ≤ m && isSmallNatArg fsh a) = true
          · rw [ite_eq_left hc] at hFold
            simp only [Option.some.injEq] at hFold; subst hFold
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            obtain ⟨n, hn, rfl⟩ := smallNatArg_eval_of_some hEnv hc.2 ha
            have hcmp : decide (n ≤ m) = true := decide_eq_true (by omega)
            have hlit : (Arg.lit (.nat m)).eval ρ = some (.lit (.nat m)) := rfl
            simp [evalRhs, evalArgs, ha, hlit, primResult, Fir.natArgs,
              IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2,
              hcmp, hbv, IxCC.Sem.Result.ofOption]
          · rw [ite_eq_right hc] at hFold; cases hFold
        | str s =>
          cases a with
          | lit la =>
            cases la with
            | nat m =>
              dsimp only at hFold
              simp [isSmallNatArg] at hFold
            | str _ => cases hFold
          | var _ | erased => cases hFold
      | var x =>
        cases a with
        | lit la =>
          cases la with
          | nat m =>
            dsimp only at hFold
            by_cases hc : (natLimit ≤ m && isSmallNatArg fsh (.var x)) = true
            · rw [ite_eq_left hc] at hFold
              simp only [Option.some.injEq] at hFold; subst hFold
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              obtain ⟨n, hn, rfl⟩ := smallNatArg_eval_of_some hEnv hc.2 hb
              have hcmp : decide (m ≤ n) = false := decide_eq_false (by omega)
              have hlit : (Arg.lit (.nat m)).eval ρ = some (.lit (.nat m)) := rfl
              simp [evalRhs, evalArgs, hb, hlit, primResult, Fir.natArgs,
                IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2,
                hcmp, hbv, IxCC.Sem.Result.ofOption]
            · rw [ite_eq_right hc] at hFold; cases hFold
          | str _ => cases hFold
        | var _ | erased => cases hFold
      | erased =>
        cases a with
        | lit la =>
          cases la with
          | nat _ => simp [isSmallNatArg] at hFold
          | str _ => cases hFold
        | var _ | erased => cases hFold
    | natBeq =>
      cases b with
      | lit lb =>
        cases lb with
        | nat m =>
          dsimp only at hFold
          by_cases hc : (natLimit ≤ m && isSmallNatArg fsh a) = true
          · rw [ite_eq_left hc] at hFold
            simp only [Option.some.injEq] at hFold; subst hFold
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            obtain ⟨n, hn, rfl⟩ := smallNatArg_eval_of_some hEnv hc.2 ha
            have hcmp : (n == m) = false := beq_false_of_ne (by omega)
            have hlit : (Arg.lit (.nat m)).eval ρ = some (.lit (.nat m)) := rfl
            simp [evalRhs, evalArgs, ha, hlit, primResult, Fir.natArgs,
              IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2,
              hcmp, hbv, IxCC.Sem.Result.ofOption]
          · rw [ite_eq_right hc] at hFold; cases hFold
        | str s =>
          cases a with
          | lit la =>
            cases la with
            | nat m =>
              dsimp only at hFold
              simp [isSmallNatArg] at hFold
            | str _ => cases hFold
          | var _ | erased => cases hFold
      | var x =>
        cases a with
        | lit la =>
          cases la with
          | nat m =>
            dsimp only at hFold
            by_cases hc : (natLimit ≤ m && isSmallNatArg fsh (.var x)) = true
            · rw [ite_eq_left hc] at hFold
              simp only [Option.some.injEq] at hFold; subst hFold
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              obtain ⟨n, hn, rfl⟩ := smallNatArg_eval_of_some hEnv hc.2 hb
              have hcmp : (m == n) = false := beq_false_of_ne (by omega)
              have hlit : (Arg.lit (.nat m)).eval ρ = some (.lit (.nat m)) := rfl
              simp [evalRhs, evalArgs, hb, hlit, primResult, Fir.natArgs,
                IxCC.Lam.Prim.sem, IxCC.Lam.Prim.sem.srcOp, IxCC.Src.PrimOp.eval2,
                hcmp, hbv, IxCC.Sem.Result.ofOption]
            · rw [ite_eq_right hc] at hFold; cases hFold
          | str _ => cases hFold
        | var _ | erased => cases hFold
      | erased =>
        cases a with
        | lit la =>
          cases la with
          | nat _ => simp [isSmallNatArg] at hFold
          | str _ => cases hFold
        | var _ | erased => cases hFold
    | _ => cases hFold
  unfold foldOversizedNatCmpRhs
  dsimp only
  have hFinal : ∀ (foldOpt : Option Bool),
      (match (generalizing := false) op, a, b with
        | .natBlt, x, .lit (.nat m) =>
          if natLimit ≤ m && isSmallNatArg fsh x then some true else none
        | .natBle, x, .lit (.nat m) =>
          if natLimit ≤ m && isSmallNatArg fsh x then some true else none
        | .natBlt, .lit (.nat m), x =>
          if natLimit ≤ m && isSmallNatArg fsh x then some false else none
        | .natBle, .lit (.nat m), x =>
          if natLimit ≤ m && isSmallNatArg fsh x then some false else none
        | .natBeq, x, .lit (.nat m) =>
          if natLimit ≤ m && isSmallNatArg fsh x then some false else none
        | .natBeq, .lit (.nat m), x =>
          if natLimit ≤ m && isSmallNatArg fsh x then some false else none
        | _, _, _ => none) = foldOpt →
      evalRhs P ρ
        (match foldOpt.bind (boolCtorInfo? P) with
          | some cInfo => .ctor cInfo []
          | none => .prim op [a, b]) = evalRhs P ρ (.prim op [a, b]) := by
    intro foldOpt hOpt
    cases foldOpt with
    | none => rfl
    | some bval =>
      simp only [Option.bind_some]
      cases hci : boolCtorInfo? P bval with
      | none => rfl
      | some cInfo => exact hCheck bval hOpt cInfo hci
  exact hFinal _ rfl

private theorem evalRhs_foldOversizedNatCmpRhs_fwd
    {P : Program} {cert : ShapeCert} {enc : IxCC.Fir.Shape.ArrEnc}
    {fsh : FunShapes} {ρ : Env} {r : Rhs} {rv : Fir.Val}
    (hEnv : IxCC.Fir.Shape.EnvOk cert enc fsh ρ)
    (hOk : evalRhs P ρ r = .ok rv) :
    evalRhs P ρ (foldOversizedNatCmpRhs P fsh r) = .ok rv := by
  cases r with
  | arg _ | ctor _ _ | proj _ _ _ | call _ _ => exact hOk
  | prim op as =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · exact hOk
    · exact hOk
    · obtain ⟨vs, hvs, _⟩ := IxCC.Fir.Proof.Shape.evalRhs_prim_ok hOk
      simp only [evalArgs] at hvs
      cases ha : a.eval ρ with
      | none => simp [ha] at hvs
      | some va =>
        cases hb : b.eval ρ with
        | none => simp [ha, hb] at hvs
        | some vb =>
          rw [foldOversizedNatCmpRhs_prim_eq hEnv ha hb]
          exact hOk
    · exact hOk

private theorem arg_eval_some_of_scoped {scope : IxCC.Src.NatSet} {ρ : Env} {a : Arg}
    (hScEnv : ScopeInEnv scope ρ) (hScA : argScoped scope a = true) :
    ∃ v, a.eval ρ = some v := by
  cases a with
  | var x => exact hScEnv x hScA
  | lit l => exact ⟨.lit l, rfl⟩
  | erased => exact ⟨.erased, rfl⟩

private theorem evalRhs_foldOversizedNatCmpRhs_bwd
    {P : Program} {cert : ShapeCert} {enc : IxCC.Fir.Shape.ArrEnc}
    {fsh : FunShapes} {scope : IxCC.Src.NatSet} {ρ : Env} {r : Rhs} {rv : Fir.Val}
    (hEnv : IxCC.Fir.Shape.EnvOk cert enc fsh ρ)
    (hScEnv : ScopeInEnv scope ρ)
    (hScR : rhsScoped scope r = true)
    (hOk : evalRhs P ρ (foldOversizedNatCmpRhs P fsh r) = .ok rv) :
    evalRhs P ρ r = .ok rv := by
  cases r with
  | arg _ | ctor _ _ | proj _ _ _ | call _ _ => exact hOk
  | prim op as =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · exact hOk
    · exact hOk
    · simp only [rhsScoped, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hScR
      obtain ⟨va, ha⟩ := arg_eval_some_of_scoped hScEnv hScR.1
      obtain ⟨vb, hb⟩ := arg_eval_some_of_scoped hScEnv hScR.2
      rw [foldOversizedNatCmpRhs_prim_eq hEnv ha hb] at hOk
      exact hOk
    · exact hOk

private theorem evalRhs_foldWord64Rhs_iff
    {P : Program} {cert : ShapeCert} {enc : IxCC.Fir.Shape.ArrEnc}
    {fsh : FunShapes} {ρ : Env} {y : Var} {r : Rhs} {rv : Fir.Val}
    (hEnv : IxCC.Fir.Shape.EnvOk cert enc fsh ρ) :
    evalRhs P ρ (foldWord64Rhs fsh y r) = .ok rv ↔ evalRhs P ρ r = .ok rv := by
  cases r with
  | arg _ | ctor _ _ | proj _ _ _ | call _ _ => exact Iff.rfl
  | prim op as =>
    cases op with
    | word w wop =>
      cases w with
      | w8 | w16 | w32 => exact Iff.rfl
      | w64 =>
        cases wop with
        | toNat =>
          rcases as with _ | ⟨a, _ | _⟩
          · exact Iff.rfl
          · unfold foldWord64Rhs; dsimp only
            split
            · rename_i hc
              simp only [Bool.and_eq_true] at hc
              cases ha : a.eval ρ with
              | none => simp [evalRhs, evalArgs, ha, IxCC.Sem.Result.ofOption]
              | some va =>
                obtain ⟨n, hn, rfl⟩ := word64Arg_eval_of_some hEnv hc.1 ha
                have hsem : IxCC.Lam.Prim.sem (.word .w64 .toNat) [n] =
                    some (IxCC.Src.PrimResult.nat n) := by
                  have h1 : decide (n < 2 ^ 64) = true := decide_eq_true hn
                  show (if false then none
                        else if false || decide (n < 2 ^ 64) then
                          some (IxCC.Src.PrimResult.nat n)
                        else none) = some (IxCC.Src.PrimResult.nat n)
                  rw [h1]; rfl
                simp [evalRhs, evalArgs, ha, primResult, Fir.natArgs, hsem, IxCC.Sem.Result.ofOption]
            · exact Iff.rfl
          · exact Iff.rfl
        | _ => exact Iff.rfl
    | natMod =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · exact Iff.rfl
      · exact Iff.rfl
      · cases b with
        | lit l =>
          cases l with
          | nat m =>
            unfold foldWord64Rhs; dsimp only
            split
            · rename_i hc
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              cases ha : a.eval ρ with
              | none => simp [evalRhs, evalArgs, ha, IxCC.Sem.Result.ofOption]
              | some va =>
                obtain ⟨n, hn, rfl⟩ := word64Arg_eval_of_some hEnv hc.1.2 ha
                have hmod : n % m = n := Nat.mod_eq_of_lt (by omega)
                have hlit : (Arg.lit (.nat m)).eval ρ = some (.lit (.nat m)) := rfl
                have hsem : IxCC.Lam.Prim.sem .natMod [n, m] = some (IxCC.Src.PrimResult.nat n) := by
                  show some (IxCC.Src.PrimResult.nat (if (m == 0) = true then n else n % m)) =
                    some (IxCC.Src.PrimResult.nat n)
                  rw [hmod]; cases (m == 0) <;> rfl
                simp [evalRhs, evalArgs, ha, hlit, primResult, Fir.natArgs, hsem, IxCC.Sem.Result.ofOption]
            · split
              · rename_i hc
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                obtain ⟨rfl, _⟩ := hc
                have hlit : (Arg.lit (.nat (2 ^ 64))).eval ρ = some (.lit (.nat (2 ^ 64))) := rfl
                cases ha : a.eval ρ with
                | none => simp [evalRhs, evalArgs, ha]
                | some v =>
                  cases v with
                  | lit l =>
                    cases l with
                    | nat n =>
                      have hsemW : IxCC.Lam.Prim.sem (.word .w64 .ofNat) [n] =
                          some (IxCC.Src.PrimResult.nat (n % 2 ^ 64)) := rfl
                      have hsemM : IxCC.Lam.Prim.sem .natMod [n, 2 ^ 64] =
                          some (IxCC.Src.PrimResult.nat (n % 2 ^ 64)) := rfl
                      simp only [evalRhs, evalArgs, ha, hlit, primResult, Fir.natArgs,
                        Option.map_some, hsemW, hsemM]
                    | str _ =>
                      simp only [evalRhs, evalArgs, ha, hlit, primResult, Fir.natArgs,
                        Fir.arrResult]
                  | ctor _ _ | erased =>
                    simp only [evalRhs, evalArgs, ha, hlit, primResult, Fir.natArgs,
                      Fir.arrResult]
              · exact Iff.rfl
          | str _ => exact Iff.rfl
        | var _ | erased => exact Iff.rfl
      · cases b with
        | lit l => cases l <;> exact Iff.rfl
        | var _ | erased => exact Iff.rfl
    | natLand =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · exact Iff.rfl
      · exact Iff.rfl
      · unfold foldWord64Rhs; dsimp only
        split
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          cases ha : a.eval ρ with
          | none => simp [evalRhs, evalArgs, ha]
          | some va =>
            cases hb : b.eval ρ with
            | none => simp [evalRhs, evalArgs, ha, hb]
            | some vb =>
              obtain ⟨na, hna, rfl⟩ := word64Arg_eval_of_some hEnv hc.1.1.1 ha
              obtain ⟨nb, hnb, rfl⟩ := word64Arg_eval_of_some hEnv hc.1.1.2 hb
              have hsemW : IxCC.Lam.Prim.sem (.word .w64 .land) [na, nb] =
                  some (IxCC.Src.PrimResult.nat (na &&& nb)) := by
                have h1 : decide (na < 2 ^ 64) = true := decide_eq_true hna
                have h2 : decide (nb < 2 ^ 64) = true := decide_eq_true hnb
                show (if false then none
                      else if decide (na < 2 ^ 64) && decide (nb < 2 ^ 64) then
                        some (IxCC.Src.PrimResult.nat (na &&& nb))
                      else none) = some (IxCC.Src.PrimResult.nat (na &&& nb))
                rw [h1, h2]; rfl
              have hsemN : IxCC.Lam.Prim.sem .natLand [na, nb] =
                  some (IxCC.Src.PrimResult.nat (na &&& nb)) := rfl
              simp [evalRhs, evalArgs, ha, hb, primResult, Fir.natArgs, hsemW, hsemN]
        · exact Iff.rfl
      · exact Iff.rfl
    | natLor =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · exact Iff.rfl
      · exact Iff.rfl
      · unfold foldWord64Rhs; dsimp only
        split
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          cases ha : a.eval ρ with
          | none => simp [evalRhs, evalArgs, ha]
          | some va =>
            cases hb : b.eval ρ with
            | none => simp [evalRhs, evalArgs, ha, hb]
            | some vb =>
              obtain ⟨na, hna, rfl⟩ := word64Arg_eval_of_some hEnv hc.1.1.1 ha
              obtain ⟨nb, hnb, rfl⟩ := word64Arg_eval_of_some hEnv hc.1.1.2 hb
              have hsemW : IxCC.Lam.Prim.sem (.word .w64 .lor) [na, nb] =
                  some (IxCC.Src.PrimResult.nat (na ||| nb)) := by
                have h1 : decide (na < 2 ^ 64) = true := decide_eq_true hna
                have h2 : decide (nb < 2 ^ 64) = true := decide_eq_true hnb
                show (if false then none
                      else if decide (na < 2 ^ 64) && decide (nb < 2 ^ 64) then
                        some (IxCC.Src.PrimResult.nat (na ||| nb))
                      else none) = some (IxCC.Src.PrimResult.nat (na ||| nb))
                rw [h1, h2]; rfl
              have hsemN : IxCC.Lam.Prim.sem .natLor [na, nb] =
                  some (IxCC.Src.PrimResult.nat (na ||| nb)) := rfl
              simp [evalRhs, evalArgs, ha, hb, primResult, Fir.natArgs, hsemW, hsemN]
        · exact Iff.rfl
      · exact Iff.rfl
    | natXor =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · exact Iff.rfl
      · exact Iff.rfl
      · unfold foldWord64Rhs; dsimp only
        split
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          cases ha : a.eval ρ with
          | none => simp [evalRhs, evalArgs, ha]
          | some va =>
            cases hb : b.eval ρ with
            | none => simp [evalRhs, evalArgs, ha, hb]
            | some vb =>
              obtain ⟨na, hna, rfl⟩ := word64Arg_eval_of_some hEnv hc.1.1.1 ha
              obtain ⟨nb, hnb, rfl⟩ := word64Arg_eval_of_some hEnv hc.1.1.2 hb
              have hsemW : IxCC.Lam.Prim.sem (.word .w64 .xor) [na, nb] =
                  some (IxCC.Src.PrimResult.nat (na ^^^ nb)) := by
                have h1 : decide (na < 2 ^ 64) = true := decide_eq_true hna
                have h2 : decide (nb < 2 ^ 64) = true := decide_eq_true hnb
                show (if false then none
                      else if decide (na < 2 ^ 64) && decide (nb < 2 ^ 64) then
                        some (IxCC.Src.PrimResult.nat (na ^^^ nb))
                      else none) = some (IxCC.Src.PrimResult.nat (na ^^^ nb))
                rw [h1, h2]; rfl
              have hsemN : IxCC.Lam.Prim.sem .natXor [na, nb] =
                  some (IxCC.Src.PrimResult.nat (na ^^^ nb)) := rfl
              simp [evalRhs, evalArgs, ha, hb, primResult, Fir.natArgs, hsemW, hsemN]
        · exact Iff.rfl
      · exact Iff.rfl
    | natPow =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · exact Iff.rfl
      · simp [foldWord64Rhs]
      · cases a with
        | lit la =>
          cases la with
          | nat na =>
            cases b with
            | lit lb =>
              cases lb with
              | nat nb =>
                unfold foldWord64Rhs
                split
                · have hsem : IxCC.Lam.Prim.sem .natPow [na, nb] =
                      some (IxCC.Src.PrimResult.nat (na ^ nb)) := rfl
                  simp [evalRhs, evalArgs, Arg.eval, primResult, Fir.natArgs, hsem,
                    IxCC.Sem.Result.ofOption]
                · exact Iff.rfl
              | str _ => exact Iff.rfl
            | var _ | erased => exact Iff.rfl
          | str _ => exact Iff.rfl
        | var _ | erased => exact Iff.rfl
      · simp [foldWord64Rhs]
    | natShl =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · exact Iff.rfl
      · simp [foldWord64Rhs]
      · cases a with
        | lit la =>
          cases la with
          | nat na =>
            cases b with
            | lit lb =>
              cases lb with
              | nat nb =>
                unfold foldWord64Rhs
                split
                · have hsem : IxCC.Lam.Prim.sem .natShl [na, nb] =
                      some (IxCC.Src.PrimResult.nat (Nat.shiftLeft na nb)) := by
                    show some (IxCC.Src.PrimResult.nat (na * 2 ^ nb)) =
                      some (IxCC.Src.PrimResult.nat (na <<< nb))
                    rw [Nat.shiftLeft_eq]
                  simp [evalRhs, evalArgs, Arg.eval, primResult, Fir.natArgs, hsem,
                    IxCC.Sem.Result.ofOption]
                · exact Iff.rfl
              | str _ => exact Iff.rfl
            | var _ | erased => exact Iff.rfl
          | str _ => exact Iff.rfl
        | var _ | erased => exact Iff.rfl
      · simp [foldWord64Rhs]
    | _ => exact Iff.rfl

private theorem foldOversizedNatCmpRhs_ne_call {P : Program} {fsh : FunShapes} {r : Rhs}
    (h : ∀ g as, r ≠ .call g as) :
    ∀ g as, foldOversizedNatCmpRhs P fsh r ≠ .call g as := by
  intro g as hEq
  cases r with
  | call g0 as0 => exact h g0 as0 rfl
  | arg _ | ctor _ _ | proj _ _ _ => simp [foldOversizedNatCmpRhs] at hEq
  | prim op as0 =>
    rcases as0 with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · simp [foldOversizedNatCmpRhs] at hEq
    · simp [foldOversizedNatCmpRhs] at hEq
    · unfold foldOversizedNatCmpRhs at hEq; dsimp only at hEq
      cases hOpt : Option.bind _ (boolCtorInfo? P) with
      | none => rw [hOpt] at hEq; cases hEq
      | some cInfo => rw [hOpt] at hEq; cases hEq
    · simp [foldOversizedNatCmpRhs] at hEq

private theorem foldWord64Rhs_ne_call {fsh : FunShapes} {y : Var} {r : Rhs}
    (h : ∀ g as, r ≠ .call g as) :
    ∀ g as, foldWord64Rhs fsh y r ≠ .call g as := by
  intro g as hEq
  cases r with
  | call g0 as0 => exact h g0 as0 rfl
  | arg _ | ctor _ _ | proj _ _ _ => simp [foldWord64Rhs] at hEq
  | prim op as0 =>
    unfold foldWord64Rhs at hEq
    split at hEq <;> try split at hEq
    all_goals try split at hEq
    all_goals cases hEq

private def mapJBody (tr : Code → Code) (e : Fir.JEntry) : Fir.JEntry :=
  { e with body := tr e.body }

private theorem lookupJ_mapJBody (tr : Code → Code) (j : Fir.JoinId) :
    ∀ (J : List Fir.JEntry),
      Fir.lookupJ j (J.map (mapJBody tr)) =
        (Fir.lookupJ j J).map fun (e, rest) => (mapJBody tr e, rest.map (mapJBody tr))
  | [] => rfl
  | e :: J => by
    simp only [List.map_cons, Fir.lookupJ, mapJBody]
    split
    · rfl
    · exact lookupJ_mapJBody tr j J

private theorem after_mapJBody (tr : Code → Code) (e : Fir.JEntry) (rest : List Fir.JEntry) :
    (mapJBody tr e).after (rest.map (mapJBody tr)) = (e.after rest).map (mapJBody tr) := by
  unfold Fir.JEntry.after mapJBody
  cases e.isRec <;> rfl

private theorem foldSmallClosedCallRhs_nonCall (P : Program) (fsh : FunShapes) (x : Var) {r : Rhs}
    (hn : ∀ g as, r ≠ .call g as) :
    foldSmallClosedCallRhs P fsh x r = r := by
  cases r with
  | call g as => exact absurd rfl (hn g as)
  | arg _ | ctor _ _ | proj _ _ _ | prim _ _ => rfl

private theorem foldSmallClosedCallRhs_cases (P : Program) (fsh : FunShapes) (x : Var)
    (g : FunId) (as : List Arg) :
    foldSmallClosedCallRhs P fsh x (.call g as) = .call g as ∨
    ∃ (vs : List Fir.Val) (m : Nat),
      litNatArgs? as = some vs ∧
      Fir.evalCall P smallClosedCallFuel g vs = .ok (.lit (.nat m)) ∧
      foldSmallClosedCallRhs P fsh x (.call g as) = .arg (.lit (.nat m)) := by
  cases hLit : litNatArgs? as with
  | none => exact Or.inl (by simp [foldSmallClosedCallRhs, hLit])
  | some vs =>
    cases hCal : Fir.evalCall P smallClosedCallFuel g vs with
    | ok v =>
      cases v with
      | lit l =>
        cases l with
        | nat m =>
          by_cases hc : (decide (m < natLimit) &&
              IxCC.Fir.Shape.argOk fsh (.lit (.nat m)) (fsh.var x)) = true
          · exact Or.inr ⟨vs, m, rfl, hCal, by simp [foldSmallClosedCallRhs, hLit, hCal, hc]⟩
          · exact Or.inl (by simp [foldSmallClosedCallRhs, hLit, hCal, hc])
        | str _ => exact Or.inl (by simp [foldSmallClosedCallRhs, hLit, hCal])
      | ctor _ _ | erased => exact Or.inl (by simp [foldSmallClosedCallRhs, hLit, hCal])
    | timeout | resource _ | trap | stuck => exact Or.inl (by simp [foldSmallClosedCallRhs, hLit, hCal])

/-- Generic whole-program `foldOversizedNatCmp` simulation (covers BOTH `allowClosed = false`,
i.e. `foldOversizedNatCmpPure` with zero clock shift, AND `allowClosed = true` with clock shift
`+ closedCallFuel` in the backward direction and zero clock shift in the forward direction). -/
private theorem altsSize_mem_le {key : IxCC.Key.CtorKey} {b : Code} :
    ∀ {alts : List Alt}, Alt.mk key b ∈ alts → b.size ≤ Code.altsSize alts
  | [], h => by cases h
  | .mk _ b' :: rest, h => by
    simp only [Code.altsSize]
    rcases List.mem_cons.mp h with h | h
    · cases h; omega
    · have := altsSize_mem_le h; omega

private theorem altsOkBound_mem {P : Program} {cert : ShapeCert} {fs : FunShapes}
    {fact : IxCC.Fir.Shape.NatBoundFact} {key : IxCC.Key.CtorKey} {b : Code} :
    ∀ {alts : List Alt}, IxCC.Fir.Shape.AltsOkBound P cert fs fact alts → Alt.mk key b ∈ alts →
      IxCC.Fir.Shape.CodeOk P cert
        (if fact.matchesKey P.known key then fs.refineVar fact.var fact.bound else fs) b
  | [], _, h => by cases h
  | _ :: _, .cons hb hr, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact hb
    · exact altsOkBound_mem hr h

/-- The arm of a `caseNatBound` case that a run selects is checked under shapes that refine the
pass's shapes and that the run's environment has. -/
private theorem caseNatBound_arm {P : Program} {cert : ShapeCert} {fsc fsh : FunShapes}
    {ρ : Env} {x : Var} {op : Prim} {args : List Arg} {fact : IxCC.Fir.Shape.NatBoundFact}
    {alts : List Alt} {val : Fir.Val} {key : IxCC.Key.CtorKey} {flds : List Fir.Val} {b : Code}
    (hR : ShapesRefine cert IxCC.Fir.Shape.arrEnc fsc fsh)
    (hEnv : IxCC.Fir.Shape.EnvOk cert IxCC.Fir.Shape.arrEnc fsc (ρ.insert x val))
    (hfact : IxCC.Fir.Shape.natBoundOfPrim op args = some fact) (hne : fact.var ≠ x)
    (hboolNe : P.known.boolTrue ≠ P.known.boolFalse)
    (hRes : evalRhs P ρ (.prim op args) = .ok val)
    (hct : val.asCtor P.known = some (key, flds))
    (halts : IxCC.Fir.Shape.AltsOkBound P cert fsc fact alts) (hmem : Alt.mk key b ∈ alts) :
    ∃ fsc', ShapesRefine cert IxCC.Fir.Shape.arrEnc fsc' fsh ∧
      IxCC.Fir.Shape.EnvOk cert IxCC.Fir.Shape.arrEnc fsc' (ρ.insert x val) ∧
      IxCC.Fir.Shape.CodeOk P cert fsc' b := by
  have hb := altsOkBound_mem halts hmem
  cases hmatch : fact.matchesKey P.known key with
  | false =>
    simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hb
    exact ⟨fsc, hR, hEnv, hb⟩
  | true =>
    simp only [hmatch, ↓reduceIte] at hb
    obtain ⟨n, hget, hltN⟩ := IxCC.Fir.Proof.Shape.natBound_sound hfact hboolNe hRes hct hmatch
    have hget' : (ρ.insert x val).get? fact.var = some (.lit (.nat n)) := by
      rw [IxCC.Src.NatMap.get?_insert, ite_eq_right hne]
      exact hget
    exact ⟨_, hR.refineVar _ _, IxCC.Fir.Proof.Shape.envOk_refineVar hEnv hget' hltN, hb⟩

/-- A relation between two runs of a `case` that holds of every arm the scrutinee selects and of
the default holds of the whole `case`, given that it holds of two stuck runs. -/
private theorem eval_case_rel {P₁ P₂ : Program} {k₁ k₂ : Nat} {ρ : Env}
    {J₁ J₂ : List Fir.JEntry} (hK : P₁.known = P₂.known)
    (S : IxCC.Sem.Result Fir.Val → IxCC.Sem.Result Fir.Val → Prop) (hS : S .stuck .stuck)
    (trC : Code → Code) (trA : List Alt → List Alt) (trO : Option Code → Option Code)
    (hA_nil : trA [] = []) (hA_cons : ∀ kk b rest, trA (.mk kk b :: rest) = .mk kk (trC b) :: trA rest)
    (hO_none : trO none = none) (hO_some : ∀ c, trO (some c) = some (trC c))
    (x : Var) (alts : List Alt) (d : Option Code)
    (hArm : ∀ vx key flds b, ρ.get? x = some vx → vx.asCtor P₂.known = some (key, flds) →
      Alt.mk key b ∈ alts → S (Fir.eval P₁ k₁ ρ J₁ (trC b)) (Fir.eval P₂ k₂ ρ J₂ b))
    (hDef : ∀ dc, d = some dc → S (Fir.eval P₁ k₁ ρ J₁ (trC dc)) (Fir.eval P₂ k₂ ρ J₂ dc)) :
    S (Fir.eval P₁ k₁ ρ J₁ (.case x (trA alts) (trO d))) (Fir.eval P₂ k₂ ρ J₂ (.case x alts d)) := by
  rw [Fir.eval_case, Fir.eval_case, hK]
  cases hx : ρ.get? x with
  | none => exact hS
  | some vx =>
    simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok]
    cases hct : vx.asCtor P₂.known with
    | none => exact hS
    | some pair =>
      rcases pair with ⟨key, flds⟩
      simp only
      have hWalk : ∀ as' : List Alt, (∀ b, Alt.mk key b ∈ as' → Alt.mk key b ∈ alts) →
          S (Fir.evalAlts P₁ k₁ ρ J₁ key (trA as') (trO d)) (Fir.evalAlts P₂ k₂ ρ J₂ key as' d) := by
        intro as'
        induction as' with
        | nil =>
          intro _
          rw [hA_nil, Fir.evalAlts_nil, Fir.evalAlts_nil]
          cases d with
          | none => rw [hO_none]; exact hS
          | some dc => rw [hO_some]; exact hDef dc rfl
        | cons a rest ih =>
          intro hsub
          rcases a with ⟨akey, abody⟩
          rw [hA_cons, Fir.evalAlts_cons, Fir.evalAlts_cons]
          by_cases hkey : akey = key
          · subst hkey
            simp only [↓reduceIte]
            exact hArm vx akey flds abody hx hct (hsub _ (List.mem_cons_self ..))
          · simp only [hkey, ↓reduceIte]
            exact ih fun b hb => hsub b (List.mem_cons_of_mem _ hb)
      exact hWalk alts fun _ h => h

/-- A comparison that narrows `x` and folds to a constant once `x` is replaced by an oversized
literal `m` compares `m` against a small literal, so its bound is at most `natLimit`. -/
private theorem closedFold_bound_le {P : Program} {fsh : FunShapes} {op : Prim} {a b : Arg}
    {fact : IxCC.Fir.Shape.NatBoundFact} {x : Var} {m : Nat} {ci : CtorInfo}
    (hfact : IxCC.Fir.Shape.natBoundOfPrim op [a, b] = some fact) (hx : fact.var = x)
    (hm : natLimit ≤ m)
    (hFold : foldOversizedNatCmpRhs P fsh (.prim op
      [(fun arg : Arg => if arg == .var x then Arg.lit (.nat m) else arg) a,
       (fun arg : Arg => if arg == .var x then Arg.lit (.nat m) else arg) b]) = .ctor ci []) :
    fact.bound ≤ natLimit := by
  subst hx
  unfold IxCC.Fir.Shape.natBoundOfPrim at hfact
  split at hfact
  next _ _ heq =>
    simp only [List.cons.injEq, and_true] at heq
    obtain ⟨rfl, rfl⟩ := heq
    cases hfact
    simp [foldOversizedNatCmpRhs, isSmallNatArg, Nat.not_lt.mpr hm] at hFold
  next _ _ heq =>
    simp only [List.cons.injEq, and_true] at heq
    obtain ⟨rfl, rfl⟩ := heq
    cases hfact
    simp [foldOversizedNatCmpRhs, isSmallNatArg, Nat.not_lt.mpr hm] at hFold
  next k _ heq =>
    simp only [List.cons.injEq, and_true] at heq
    obtain ⟨rfl, rfl⟩ := heq
    cases hfact
    show k + 1 ≤ natLimit
    by_contra hcon
    have hk : ¬ k < natLimit := by omega
    simp [foldOversizedNatCmpRhs, isSmallNatArg, hk] at hFold
  next k _ heq =>
    simp only [List.cons.injEq, and_true] at heq
    obtain ⟨rfl, rfl⟩ := heq
    cases hfact
    show k ≤ natLimit
    by_contra hcon
    have hk : ¬ k < natLimit := by omega
    simp [foldOversizedNatCmpRhs, isSmallNatArg, hk] at hFold
  next => cases hfact

private theorem altsScoped_mem {scope : IxCC.Src.NatSet} {key : IxCC.Key.CtorKey} {b : Code} :
    ∀ {alts : List Alt}, altsScoped scope alts = true → Alt.mk key b ∈ alts →
      codeScoped scope b = true
  | [], _, h => by cases h
  | .mk _ _ :: _, hs, h => by
    simp only [altsScoped, Bool.and_eq_true] at hs
    rcases List.mem_cons.mp h with h | h
    · cases h; exact hs.1
    · exact altsScoped_mem hs.2 h

private theorem eval_foldOversizedNatCmp_aux (P : Program) (cert : ShapeCert) (allowClosed : Bool)
    (hchk : IxCC.Fir.Shape.Checked P cert) :
    let P' := foldOversizedNatCmp P cert allowClosed
    let tr (fsh : FunShapes) (doFold : Bool) (c : Code) : Code :=
      if doFold then
        if allowClosed then foldOversizedNatCmpCode P fsh c
        else foldOversizedNatCmpPureCode P fsh c
      else c
    let shift : Nat := if allowClosed then closedCallFuel else 0
    ∀ (k : Nat),
      -- Forward (exact clock `k`, zero scoping hypothesis needed)
      (∀ (w : Nat) (doFold : Bool) (fsh fsc : FunShapes) (ρ : Env) (J : List Fir.JEntry)
         (c : Code) (v : Fir.Val),
        c.size + Fir.jweight J ≤ w →
        ShapesRefine cert IxCC.Fir.Shape.arrEnc fsc fsh →
        IxCC.Fir.Shape.EnvOk cert IxCC.Fir.Shape.arrEnc fsc ρ →
        JStackRefines P cert IxCC.Fir.Shape.arrEnc fsh J →
        IxCC.Fir.Shape.CodeOk P cert fsc c →
        Fir.eval P k ρ J c = .ok v →
        Fir.eval P' k ρ (J.map (mapJBody (tr fsh doFold))) (tr fsh doFold c) = .ok v) ∧
      -- Backward (clock `k + shift`, under `ProgramScoped P`)
      (ProgramScoped P →
       ∀ (w : Nat) (doFold : Bool) (fsh fsc : FunShapes) (scope : IxCC.Src.NatSet)
         (ρ : Env) (J : List Fir.JEntry) (c : Code) (v : Fir.Val),
        c.size + Fir.jweight J ≤ w →
        ShapesRefine cert IxCC.Fir.Shape.arrEnc fsc fsh →
        IxCC.Fir.Shape.EnvOk cert IxCC.Fir.Shape.arrEnc fsc ρ →
        JStackRefines P cert IxCC.Fir.Shape.arrEnc fsh J →
        IxCC.Fir.Shape.CodeOk P cert fsc c →
        ScopeInEnv scope ρ →
        JStackScoped J →
        codeScoped scope c = true →
        Fir.eval P' k ρ (J.map (mapJBody (tr fsh doFold))) (tr fsh doFold c) = .ok v →
        Fir.eval P (k + shift) ρ J c = .ok v) := by
  intro P' tr shift k
  have hCtors : P'.ctors = P.ctors := rfl
  have hKnown : P'.known = P.known := rfl
  have hRhsSame : ∀ ρ r, evalRhs P' ρ r = evalRhs P ρ r :=
    fun _ _ => evalRhs_same_ctors hCtors hKnown
  have hFun' : ∀ g, P'.fun? g =
      if g < P.size then (P.fun? g).map (fun fd => { fd with body := tr (cert.fn g) true fd.body })
      else P.fun? g := by
    intro g
    exact fun?_foldl_funList P (fun fid fd => { fd with body := tr (cert.fn fid) true fd.body }) g
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    have hCallFwd : ∀ (g : FunId) (vs : List Fir.Val) (rv : Fir.Val),
        IxCC.Fir.Shape.ValsOk cert IxCC.Fir.Shape.arrEnc (cert.fn g).params vs →
        Fir.evalCall P k g vs = .ok rv →
        Fir.evalCall P' k g vs = .ok rv := by
      intro g vs rv hvs hcall
      rw [Fir.evalCall_eq] at hcall ⊢
      obtain ⟨gd, hgd, hcall⟩ := IxCC.Fir.Proof.Shape.bind_ok hcall
      have hgd := IxCC.Fir.Proof.Shape.ofOption_ok hgd
      obtain ⟨hgp, hgb⟩ := hchk.funs g gd hgd
      simp only [Fir.callFun] at hcall
      by_cases hlen : vs.length = gd.params.length
      · rw [ite_eq_left hlen] at hcall
        cases k with
        | zero => simp [IxCC.Sem.later] at hcall
        | succ k0 =>
          simp only [IxCC.Sem.later] at hcall
          have hEnvG := IxCC.Fir.Proof.Shape.envOk_bindAll _ _ _ .leaf
            (IxCC.Fir.Proof.Shape.envOk_leaf cert IxCC.Fir.Shape.arrEnc _) hgp hvs
          by_cases hlt : g < P.size
          · have hgd' : P'.fun? g = some { gd with body := tr (cert.fn g) true gd.body } := by
              rw [hFun' g, ite_eq_left hlt, hgd]; rfl
            rw [hgd']
            simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, Fir.callFun, hlen,
              ↓reduceIte, IxCC.Sem.later]
            exact (ihk k0 (Nat.lt_succ_self k0)).1 (gd.body.size + Fir.jweight []) true
              (cert.fn g) (cert.fn g) _ [] gd.body rv (Nat.le_refl _) (ShapesRefine.refl _) hEnvG .nil hgb hcall
          · have hgd' : P'.fun? g = some gd := by rw [hFun' g, ite_eq_right hlt, hgd]
            rw [hgd']
            simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, Fir.callFun, hlen,
              ↓reduceIte, IxCC.Sem.later]
            exact (ihk k0 (Nat.lt_succ_self k0)).1 (gd.body.size + Fir.jweight []) false
              (cert.fn g) (cert.fn g) _ [] gd.body rv (Nat.le_refl _) (ShapesRefine.refl _) hEnvG .nil hgb hcall
      · rw [ite_eq_right hlen] at hcall; cases hcall
    have hCallBwd : ProgramScoped P →
        ∀ (g : FunId) (vs : List Fir.Val) (rv : Fir.Val),
        IxCC.Fir.Shape.ValsOk cert IxCC.Fir.Shape.arrEnc (cert.fn g).params vs →
        Fir.evalCall P' k g vs = .ok rv →
        Fir.evalCall P (k + shift) g vs = .ok rv := by
      intro hScP g vs rv hvs hcall
      rw [Fir.evalCall_eq] at hcall ⊢
      obtain ⟨gd', hgd', hcall⟩ := IxCC.Fir.Proof.Shape.bind_ok hcall
      have hgd' := IxCC.Fir.Proof.Shape.ofOption_ok hgd'
      rw [hFun' g] at hgd'
      by_cases hlt : g < P.size
      · rw [ite_eq_left hlt] at hgd'
        cases hgd : P.fun? g with
        | none => simp [hgd] at hgd'
        | some gd =>
          simp only [hgd, Option.map_some, Option.some.injEq] at hgd'
          subst hgd'
          obtain ⟨hgp, hgb⟩ := hchk.funs g gd hgd
          simp only [Fir.callFun] at hcall
          by_cases hlen : vs.length = gd.params.length
          · rw [ite_eq_left hlen] at hcall
            cases k with
            | zero => simp [IxCC.Sem.later] at hcall
            | succ k0 =>
              simp only [IxCC.Sem.later] at hcall
              have hEnvG := IxCC.Fir.Proof.Shape.envOk_bindAll _ _ _ .leaf
                (IxCC.Fir.Proof.Shape.envOk_leaf cert IxCC.Fir.Shape.arrEnc _) hgp hvs
              have hScEnvG := scopeInEnv_bindAll (ps := gd.params.map Prod.fst)
                (by simpa using hlen) (scopeInEnv_leaf .leaf)
              have hBody := (ihk k0 (Nat.lt_succ_self k0)).2 hScP (gd.body.size + Fir.jweight []) true
                (cert.fn g) (cert.fn g) _ _ [] gd.body rv (Nat.le_refl _) (ShapesRefine.refl _) hEnvG .nil hgb hScEnvG .nil
                (hScP g gd hgd) hcall
              have hkEq : k0 + 1 + shift = (k0 + shift) + 1 := by omega
              rw [hkEq]
              simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, Fir.callFun, hlen,
                ↓reduceIte, IxCC.Sem.later]
              exact hBody
          · rw [ite_eq_right hlen] at hcall; cases hcall
      · rw [ite_eq_right hlt] at hgd'
        obtain ⟨hgp, hgb⟩ := hchk.funs g gd' hgd'
        simp only [Fir.callFun] at hcall
        by_cases hlen : vs.length = gd'.params.length
        · rw [ite_eq_left hlen] at hcall
          cases k with
          | zero => simp [IxCC.Sem.later] at hcall
          | succ k0 =>
            simp only [IxCC.Sem.later] at hcall
            have hEnvG := IxCC.Fir.Proof.Shape.envOk_bindAll _ _ _ .leaf
              (IxCC.Fir.Proof.Shape.envOk_leaf cert IxCC.Fir.Shape.arrEnc _) hgp hvs
            have hScEnvG := scopeInEnv_bindAll (ps := gd'.params.map Prod.fst)
              (by simpa using hlen) (scopeInEnv_leaf .leaf)
            have hBody := (ihk k0 (Nat.lt_succ_self k0)).2 hScP (gd'.body.size + Fir.jweight []) false
              (cert.fn g) (cert.fn g) _ _ [] gd'.body rv (Nat.le_refl _) (ShapesRefine.refl _) hEnvG .nil hgb hScEnvG .nil
              (hScP g gd' hgd') hcall
            rw [hgd']
            have hkEq : k0 + 1 + shift = (k0 + shift) + 1 := by omega
            rw [hkEq]
            simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, Fir.callFun, hlen,
              ↓reduceIte, IxCC.Sem.later]
            exact hBody
        · rw [ite_eq_right hlen] at hcall; cases hcall
    have hCallValOk : ∀ (g : FunId) (m : Nat) (vs : List Fir.Val) (rv : Fir.Val),
        IxCC.Fir.Shape.ValsOk cert IxCC.Fir.Shape.arrEnc (cert.fn g).params vs →
        Fir.evalCall P m g vs = .ok rv →
        IxCC.Fir.Shape.ValOk cert IxCC.Fir.Shape.arrEnc (cert.fn g).ret rv :=
      fun g m vs rv hvs hcall =>
        IxCC.Fir.Proof.Shape.callSound hchk
          (fun _ _ _ _ _ _ hρ hc he => IxCC.Fir.Proof.Shape.evalSound hchk hρ .nil hc he) hvs hcall
    constructor
    · -- FORWARD
      intro w
      induction w using Nat.strongRecOn with
      | ind w ihw =>
        intro doFold fsh fsc ρ J c v hle hR hρ hJ hc heval
        let trRhs (fsh : FunShapes) (doFold : Bool) (x : Var) (r : Rhs) : Rhs :=
          if doFold then
            if allowClosed then foldSmallClosedCallRhs P fsh x (foldOversizedNatCmpRhs P fsh r)
            else foldOversizedNatCmpRhs P fsh r
          else r
        have hStepBind : ∀ (x : Var) (r : Rhs) (k' : Code),
            k'.size + Fir.jweight J < w →
            IxCC.Fir.Shape.CodeOk P cert fsc (.bind x r k') →
            Fir.eval P k ρ J (.bind x r k') = .ok v →
            Fir.eval P' k ρ (J.map (mapJBody (tr fsh doFold)))
              (.bind x (trRhs fsh doFold x r) (tr fsh doFold k')) = .ok v := by
          intro x r k' hlt hcb hev
          cases hcb with
          | bind hrhs hk' =>
            by_cases hcall : ∃ g as, r = .call g as
            · obtain ⟨g, as, rfl⟩ := hcall
              rw [Fir.eval_bindCall] at hev
              obtain ⟨vs, hvs, hev⟩ := IxCC.Fir.Proof.Shape.bind_ok hev
              have hvs := IxCC.Fir.Proof.Shape.ofOption_ok hvs
              obtain ⟨rv, hcallv, hev⟩ := IxCC.Fir.Proof.Shape.bind_ok hev
              obtain ⟨hargs, hret⟩ := IxCC.Fir.Proof.Shape.rhsOk_call_inv IxCC.Fir.Shape.arrEnc hrhs
              have hvsOk := IxCC.Fir.Proof.Shape.argsSound hρ _ _ _ hargs hvs
              have hrv := hCallValOk g k vs rv hvsOk hcallv
              have hcallv' := hCallFwd g vs rv hvsOk hcallv
              have hStepCallKeep : trRhs fsh doFold x (.call g as) = .call g as →
                  Fir.eval P' k ρ (J.map (mapJBody (tr fsh doFold)))
                    (.bind x (trRhs fsh doFold x (.call g as)) (tr fsh doFold k')) = .ok v := by
                intro hEq
                rw [hEq, Fir.eval_bindCall, hvs]
                simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, hcallv']
                exact ihw _ hlt doFold fsh fsc (ρ.insert x rv) J k' v (Nat.le_refl _) hR
                  (IxCC.Fir.Proof.Shape.envOk_insert hρ (hret rv hrv)) hJ hk' hev
              cases doFold with
              | false => exact hStepCallKeep rfl
              | true =>
                cases allowClosed with
                | false => exact hStepCallKeep rfl
                | true =>
                  have htrEq : trRhs fsh true x (.call g as) =
                      foldSmallClosedCallRhs P fsh x (.call g as) := rfl
                  rcases foldSmallClosedCallRhs_cases P fsh x g as with hKeep | ⟨vs', m, hLit, hCallS, hFoldS⟩
                  · exact hStepCallKeep (htrEq.trans hKeep)
                  · have hvsEq : vs' = vs := by
                      have h1 := litNatArgs?_eval (ρ := ρ) hLit
                      rw [hvs] at h1; cases h1; rfl
                    subst hvsEq
                    have hrvEq : rv = .lit (.nat m) := by
                      have hEqRes := (IxCC.Fir.evalCall_mono P g vs').eq_of_ne_timeout
                        (k := k) (k' := smallClosedCallFuel)
                        (by rw [hcallv]; intro h; cases h)
                        (by rw [hCallS]; intro h; cases h)
                      rw [hcallv, hCallS] at hEqRes
                      cases hEqRes; rfl
                    subst hrvEq
                    rw [htrEq, hFoldS,
                      Fir.eval_bindRhs P' k ρ _ x (.arg (.lit (.nat m))) _ (by intro _ _ h; cases h)]
                    simp only [evalRhs, Arg.eval, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok]
                    exact ihw _ hlt true fsh fsc (ρ.insert x (.lit (.nat m))) J k' v (Nat.le_refl _) hR
                      (IxCC.Fir.Proof.Shape.envOk_insert hρ (hret (.lit (.nat m)) hrv)) hJ hk' hev
            · rw [Fir.eval_bindRhs P k ρ J x r k' (fun g as h => hcall ⟨g, as, h⟩)] at hev
              obtain ⟨rv, hr, hev⟩ := IxCC.Fir.Proof.Shape.bind_ok hev
              have hrv := IxCC.Fir.Proof.Shape.rhsSound hchk.wf hρ hrhs hr
              have htrNonCall : trRhs fsh doFold x r =
                  if doFold then foldOversizedNatCmpRhs P fsh r else r := by
                dsimp only [trRhs]
                cases doFold with
                | false => rfl
                | true =>
                  cases allowClosed with
                  | false => rfl
                  | true =>
                    exact foldSmallClosedCallRhs_nonCall P fsh x
                      (foldOversizedNatCmpRhs_ne_call fun g0 as0 h => hcall ⟨g0, as0, h⟩)
              rw [htrNonCall]
              have hNotCall : ∀ g as, (if doFold then foldOversizedNatCmpRhs P fsh r else r) ≠ .call g as := by
                intro g as
                cases doFold with
                | false => exact fun hEq => hcall ⟨g, as, hEq⟩
                | true => exact foldOversizedNatCmpRhs_ne_call (fun g0 as0 h => hcall ⟨g0, as0, h⟩) g as
              rw [Fir.eval_bindRhs P' k ρ _ x _ _ hNotCall, hRhsSame]
              have hr' : evalRhs P ρ (if doFold then foldOversizedNatCmpRhs P fsh r else r) = .ok rv := by
                cases doFold with
                | false => exact hr
                | true => exact evalRhs_foldOversizedNatCmpRhs_fwd (hR.envOk hρ) hr
              rw [hr']
              simp only [IxCC.Sem.Result.bind_ok]
              exact ihw _ hlt doFold fsh fsc (ρ.insert x rv) J k' v (Nat.le_refl _) hR
                (IxCC.Fir.Proof.Shape.envOk_insert hρ hrv) hJ hk' hev
          | @caseNatBound _ _ op args fact alts d hfact hne hboolNe hrhs halts hd =>
            have hcall : ∀ g as, Rhs.prim op args ≠ .call g as := fun _ _ h => by cases h
            rw [Fir.eval_bindRhs P k ρ J x _ _ hcall] at hev
            obtain ⟨rv, hr, hev⟩ := IxCC.Fir.Proof.Shape.bind_ok hev
            have hrv := IxCC.Fir.Proof.Shape.rhsSound hchk.wf hρ hrhs hr
            have htrNonCall : trRhs fsh doFold x (.prim op args) =
                if doFold then foldOversizedNatCmpRhs P fsh (.prim op args) else .prim op args := by
              dsimp only [trRhs]
              cases doFold with
              | false => rfl
              | true =>
                cases allowClosed with
                | false => rfl
                | true => exact foldSmallClosedCallRhs_nonCall P fsh x (foldOversizedNatCmpRhs_ne_call hcall)
            rw [htrNonCall]
            have hNotCall : ∀ g as, (if doFold then foldOversizedNatCmpRhs P fsh (.prim op args)
                else .prim op args) ≠ .call g as := by
              cases doFold with
              | false => exact hcall
              | true => exact foldOversizedNatCmpRhs_ne_call hcall
            rw [Fir.eval_bindRhs P' k ρ _ x _ _ hNotCall, hRhsSame]
            have hr' : evalRhs P ρ (if doFold then foldOversizedNatCmpRhs P fsh (.prim op args)
                else .prim op args) = .ok rv := by
              cases doFold with
              | false => exact hr
              | true => exact evalRhs_foldOversizedNatCmpRhs_fwd (hR.envOk hρ) hr
            rw [hr']
            simp only [IxCC.Sem.Result.bind_ok]
            have hρ1 := IxCC.Fir.Proof.Shape.envOk_insert hρ hrv
            have htrCase : tr fsh doFold (.case x alts d) =
                .case x
                  (if doFold then
                    if allowClosed then foldOversizedNatCmpAlts P fsh alts
                    else foldOversizedNatCmpPureAlts P fsh alts
                   else alts)
                  (if doFold then
                    if allowClosed then foldOversizedNatCmpOpt P fsh d
                    else foldOversizedNatCmpPureOpt P fsh d
                   else d) := by cases doFold <;> cases allowClosed <;> rfl
            rw [htrCase]
            refine eval_case_rel hKnown (fun r' r => r = .ok v → r' = .ok v) (fun h => by cases h)
              (tr fsh doFold)
              (fun as => if doFold then
                  if allowClosed then foldOversizedNatCmpAlts P fsh as
                  else foldOversizedNatCmpPureAlts P fsh as
                else as)
              (fun o => if doFold then
                  if allowClosed then foldOversizedNatCmpOpt P fsh o
                  else foldOversizedNatCmpPureOpt P fsh o
                else o)
              (by cases doFold <;> cases allowClosed <;> rfl)
              (fun _ _ _ => by cases doFold <;> cases allowClosed <;> rfl)
              (by cases doFold <;> cases allowClosed <;> rfl)
              (fun _ => by cases doFold <;> cases allowClosed <;> rfl)
              x alts d ?_ ?_ hev
            · intro vx key flds b hx hct hmem he
              rw [IxCC.Src.NatMap.get?_insert_self] at hx
              cases hx
              obtain ⟨fsc', hR', hEnv', hb'⟩ :=
                caseNatBound_arm hR hρ1 hfact hne hboolNe hr hct halts hmem
              have hmemSz := altsSize_mem_le hmem
              have hltB : b.size + Fir.jweight J < w := by simp only [Code.size] at hlt; omega
              exact ihw _ hltB doFold fsh fsc' _ J b v (Nat.le_refl _) hR' hEnv' hJ hb' he
            · intro dc hdc he
              subst hdc
              cases hd with
              | present hdc =>
                have hltD : dc.size + Fir.jweight J < w := by
                  simp only [Code.size, Code.optSize] at hlt; omega
                exact ihw _ hltD doFold fsh fsc (ρ.insert x rv) J dc v (Nat.le_refl _) hR hρ1 hJ hdc he
        cases c with
        | trap =>
          rw [Fir.eval_trap] at heval; cases heval
        | ret a =>
          have htr : tr fsh doFold (.ret a) = .ret a := by
            cases doFold <;> cases allowClosed <;> rfl
          rw [htr, Fir.eval_ret]
          rw [Fir.eval_ret] at heval; exact heval
        | tcall g as =>
          have htr : tr fsh doFold (.tcall g as) = .tcall g as := by
            cases doFold <;> cases allowClosed <;> rfl
          rw [htr, Fir.eval_tcall]
          rw [Fir.eval_tcall] at heval
          cases hc with
          | tcall hargs _ =>
            obtain ⟨vs, hvs, heval⟩ := IxCC.Fir.Proof.Shape.bind_ok heval
            have hvs := IxCC.Fir.Proof.Shape.ofOption_ok hvs
            rw [hvs]
            simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok]
            exact hCallFwd g vs v (IxCC.Fir.Proof.Shape.argsSound hρ _ _ _ hargs hvs) heval
        | jp j ps isRec b k' =>
          have htr : tr fsh doFold (.jp j ps isRec b k') =
              .jp j ps isRec (tr fsh doFold b) (tr fsh doFold k') := by
            cases doFold <;> cases allowClosed <;> rfl
          rw [htr, Fir.eval_jp]
          rw [Fir.eval_jp] at heval
          cases hc with
          | jp hps hb hk' =>
            have hlt : k'.size + Fir.jweight
                ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := isRec } :: J) < w := by
              simp only [Code.size, Fir.jweight, Fir.JEntry.weight, Bool.false_eq_true, ↓reduceIte] at hle ⊢
              omega
            exact ihw _ hlt doFold fsh fsc ρ
              ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := isRec } :: J)
              k' v (Nat.le_refl _) hR hρ (.cons hR hρ hps hb hJ) hk' heval
        | jmp j as =>
          have htr : tr fsh doFold (.jmp j as) = .jmp j as := by
            cases doFold <;> cases allowClosed <;> rfl
          rw [htr, Fir.eval_jmp]
          rw [Fir.eval_jmp] at heval
          cases hc with
          | jmp hargs =>
            obtain ⟨⟨e, rest⟩, hlu, heval⟩ := IxCC.Fir.Proof.Shape.bind_ok heval
            have hlu := IxCC.Fir.Proof.Shape.ofOption_ok hlu
            obtain ⟨vs, hvs, heval⟩ := IxCC.Fir.Proof.Shape.bind_ok heval
            have hvs := IxCC.Fir.Proof.Shape.ofOption_ok hvs
            obtain ⟨fsE, hRE, hid, henv, hparams, hbody, hrest⟩ := JStackRefines.lookupJ hJ hlu
            have hρ' := IxCC.Fir.Proof.Shape.envOk_bindAll _ _ _ e.env henv hparams
              (by rw [hRE.join j, ← hR.join j]; exact IxCC.Fir.Proof.Shape.argsSound hρ _ _ _ hargs hvs)
            have hJ' : JStackRefines P cert IxCC.Fir.Shape.arrEnc fsh (e.after rest) := by
              unfold Fir.JEntry.after
              split
              · exact .cons hRE henv (by rw [hid]; exact hparams) hbody hrest
              · exact hrest
            rw [lookupJ_mapJBody, hlu, Option.map_some, hvs]
            simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, Fir.jumpTo]
            simp only [Fir.jumpTo] at heval
            by_cases hlen : vs.length = e.params.length
            · rw [ite_eq_left hlen] at heval
              have hlenM : vs.length = (mapJBody (tr fsh doFold) e).params.length := hlen
              rw [ite_eq_left hlenM, after_mapJBody]
              have hchM : (mapJBody (tr fsh doFold) e).charged = e.charged := rfl
              rw [hchM]
              by_cases hch : e.charged = true
              · rw [ite_eq_left hch] at heval ⊢
                cases k with
                | zero => simp [IxCC.Sem.later] at heval
                | succ k0 =>
                  simp only [IxCC.Sem.later] at heval ⊢
                  exact (ihk k0 (Nat.lt_succ_self k0)).1 _ doFold fsh fsE _ _ e.body v
                    (Nat.le_refl _) hRE hρ' hJ' hbody heval
              · rw [ite_eq_right hch] at heval ⊢
                have hchf : e.charged = false := Bool.eq_false_iff.2 hch
                have hw := Fir.lookupJ_weight j hlu
                have hafter := Fir.JEntry.jweight_after e rest
                have hlt : e.body.size + Fir.jweight (e.after rest) < w := by
                  simp only [Code.size, Fir.JEntry.weight, hchf, Bool.false_eq_true, ↓reduceIte] at hle hw
                  omega
                exact ihw _ hlt doFold fsh fsE _ _ e.body v (Nat.le_refl _) hRE hρ' hJ' hbody heval
            · rw [ite_eq_right hlen] at heval; cases heval
        | case x alts d =>
          have htrAlts : ∀ (as' : List Alt),
              IxCC.Fir.Shape.AltsOk P cert fsc as' →
              Code.altsSize as' + Code.optSize d + 2 + Fir.jweight J ≤ w →
              ∀ key, Fir.evalAlts P k ρ J key as' d = .ok v →
              Fir.evalAlts P' k ρ (J.map (mapJBody (tr fsh doFold))) key
                (if doFold then
                  if allowClosed then foldOversizedNatCmpAlts P fsh as'
                  else foldOversizedNatCmpPureAlts P fsh as'
                 else as')
                (if doFold then
                  if allowClosed then foldOversizedNatCmpOpt P fsh d
                  else foldOversizedNatCmpPureOpt P fsh d
                 else d) = .ok v := by
            intro as' halts hsz key he
            induction as' with
            | nil =>
              rw [Fir.evalAlts_nil] at he
              have hnil : (if doFold then
                  if allowClosed then foldOversizedNatCmpAlts P fsh []
                  else foldOversizedNatCmpPureAlts P fsh []
                 else []) = [] := by cases doFold <;> cases allowClosed <;> rfl
              rw [hnil, Fir.evalAlts_nil]
              cases d with
              | none => cases he
              | some dc =>
                cases hc with
                | case _ hd =>
                  cases hd with
                  | present hdc =>
                    have hopt : (if doFold then
                        if allowClosed then foldOversizedNatCmpOpt P fsh (some dc)
                        else foldOversizedNatCmpPureOpt P fsh (some dc)
                       else some dc) = some (tr fsh doFold dc) := by
                      cases doFold <;> cases allowClosed <;> rfl
                    rw [hopt]
                    have hlt : dc.size + Fir.jweight J < w := by
                      simp only [Code.altsSize, Code.optSize] at hsz; omega
                    exact ihw _ hlt doFold fsh fsc ρ J dc v (Nat.le_refl _) hR hρ hJ hdc he
            | cons a rest ihA =>
              cases a with
              | mk akey abody =>
                cases halts with
                | cons hb hr =>
                  rw [Fir.evalAlts_cons] at he
                  have hcons : (if doFold then
                      if allowClosed then foldOversizedNatCmpAlts P fsh (.mk akey abody :: rest)
                      else foldOversizedNatCmpPureAlts P fsh (.mk akey abody :: rest)
                     else .mk akey abody :: rest) =
                    .mk akey (tr fsh doFold abody) ::
                      (if doFold then
                        if allowClosed then foldOversizedNatCmpAlts P fsh rest
                        else foldOversizedNatCmpPureAlts P fsh rest
                       else rest) := by cases doFold <;> cases allowClosed <;> rfl
                  rw [hcons, Fir.evalAlts_cons]
                  by_cases hkey : akey = key
                  · rw [ite_eq_left hkey] at he ⊢
                    have hlt : abody.size + Fir.jweight J < w := by
                      simp only [Code.altsSize] at hsz; omega
                    exact ihw _ hlt doFold fsh fsc ρ J abody v (Nat.le_refl _) hR hρ hJ hb he
                  · rw [ite_eq_right hkey] at he ⊢
                    exact ihA hr (by simp only [Code.altsSize] at hsz ⊢; omega) he
          have htrCase : tr fsh doFold (.case x alts d) =
              .case x
                (if doFold then
                  if allowClosed then foldOversizedNatCmpAlts P fsh alts
                  else foldOversizedNatCmpPureAlts P fsh alts
                 else alts)
                (if doFold then
                  if allowClosed then foldOversizedNatCmpOpt P fsh d
                  else foldOversizedNatCmpPureOpt P fsh d
                 else d) := by cases doFold <;> cases allowClosed <;> rfl
          rw [htrCase, Fir.eval_case]
          rw [Fir.eval_case] at heval
          obtain ⟨vx, hvx, heval⟩ := IxCC.Fir.Proof.Shape.bind_ok heval
          have hvx := IxCC.Fir.Proof.Shape.ofOption_ok hvx
          rw [hvx]
          simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, hKnown]
          cases hasc : vx.asCtor P.known with
          | none => simp [hasc] at heval
          | some pair =>
            simp only [hasc] at heval ⊢
            cases hc with
            | case halts _ =>
              exact htrAlts alts halts (by simpa only [Code.size] using hle) pair.1 heval
        | bind x r k' =>
          have hltK' : k'.size + Fir.jweight J < w := by simp only [Code.size] at hle; omega
          cases doFold with
          | false =>
            exact hStepBind x r k' hltK' hc heval
          | true =>
            cases allowClosed with
            | false =>
              exact hStepBind x r k' hltK' hc heval
            | true =>
              cases r with
              | call g as =>
                cases k' with
                | bind y r2 k'' =>
                  cases r2 with
                  | prim op as2 =>
                    rcases as2 with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
                    · exact hStepBind x (.call g as) _ hltK' hc heval
                    · exact hStepBind x (.call g as) _ hltK' hc heval
                    · have hCodeEq : tr fsh true
                          (.bind x (.call g as) (.bind y (.prim op [a, b]) k'')) =
                          match foldOversizedCallStep? P fsh x g as y op a b k'' with
                          | some cInfo => .bind y (.ctor cInfo []) (tr fsh true k'')
                          | none => .bind x (foldSmallClosedCallRhs P fsh x (.call g as))
                              (.bind y (foldOversizedNatCmpRhs P fsh (.prim op [a, b])) (tr fsh true k'')) := rfl
                      rw [hCodeEq]
                      cases hstep : foldOversizedCallStep? P fsh x g as y op a b k'' with
                      | none =>
                        -- Step outer call (possibly folded by `foldSmallClosedCallRhs`) + inner prim
                        cases hc with
                        | bind hrhsX hk'Ok =>
                          rw [Fir.eval_bindCall] at heval
                          obtain ⟨vs, hvs, heval⟩ := IxCC.Fir.Proof.Shape.bind_ok heval
                          have hvs := IxCC.Fir.Proof.Shape.ofOption_ok hvs
                          obtain ⟨rv, hcallv, heval⟩ := IxCC.Fir.Proof.Shape.bind_ok heval
                          obtain ⟨hargs, hret⟩ := IxCC.Fir.Proof.Shape.rhsOk_call_inv IxCC.Fir.Shape.arrEnc hrhsX
                          have hvsOk := IxCC.Fir.Proof.Shape.argsSound hρ _ _ _ hargs hvs
                          have hrv := hCallValOk g k vs rv hvsOk hcallv
                          have hcallv' := hCallFwd g vs rv hvsOk hcallv
                          have hρ1 := IxCC.Fir.Proof.Shape.envOk_insert hρ (hret rv hrv)
                          have hInner :
                              Fir.eval P' k (ρ.insert x rv) (J.map (mapJBody (tr fsh true)))
                                (.bind y (foldOversizedNatCmpRhs P fsh (.prim op [a, b]))
                                  (tr fsh true k'')) = .ok v := by
                            cases hk'Ok with
                            | bind hrhsY hk''Ok =>
                              rw [Fir.eval_bindRhs P k _ J y _ k'' (by intro _ _ h; cases h)] at heval
                              obtain ⟨rv2, hr2, heval⟩ := IxCC.Fir.Proof.Shape.bind_ok heval
                              have hrv2 := IxCC.Fir.Proof.Shape.rhsSound hchk.wf hρ1 hrhsY hr2
                              have hNotCall2 : ∀ g0 as0, foldOversizedNatCmpRhs P fsh (.prim op [a, b]) ≠ .call g0 as0 :=
                                foldOversizedNatCmpRhs_ne_call (by intro _ _ h; cases h)
                              rw [Fir.eval_bindRhs P' k _ _ y _ _ hNotCall2, hRhsSame,
                                evalRhs_foldOversizedNatCmpRhs_fwd (hR.envOk hρ1) hr2]
                              simp only [IxCC.Sem.Result.bind_ok]
                              have hltK'' : k''.size + Fir.jweight J < w := by
                                simp only [Code.size] at hle; omega
                              exact ihw _ hltK'' true fsh fsc ((ρ.insert x rv).insert y rv2) J k'' v
                                (Nat.le_refl _) hR (IxCC.Fir.Proof.Shape.envOk_insert hρ1 hrv2) hJ hk''Ok heval
                            | @caseNatBound _ _ _ _ fact alts2 d2 hfact hne hboolNe hrhsY halts hd =>
                              rw [Fir.eval_bindRhs P k _ J y _ _ (by intro _ _ h; cases h)] at heval
                              obtain ⟨rv2, hr2, heval⟩ := IxCC.Fir.Proof.Shape.bind_ok heval
                              have hrv2 := IxCC.Fir.Proof.Shape.rhsSound hchk.wf hρ1 hrhsY hr2
                              have hNotCall2 : ∀ g0 as0, foldOversizedNatCmpRhs P fsh (.prim op [a, b]) ≠ .call g0 as0 :=
                                foldOversizedNatCmpRhs_ne_call (by intro _ _ h; cases h)
                              rw [Fir.eval_bindRhs P' k _ _ y _ _ hNotCall2, hRhsSame,
                                evalRhs_foldOversizedNatCmpRhs_fwd (hR.envOk hρ1) hr2]
                              simp only [IxCC.Sem.Result.bind_ok]
                              have hρ2 := IxCC.Fir.Proof.Shape.envOk_insert hρ1 hrv2
                              have htrCase : tr fsh true (.case y alts2 d2) =
                                  .case y (foldOversizedNatCmpAlts P fsh alts2)
                                    (foldOversizedNatCmpOpt P fsh d2) := rfl
                              rw [htrCase]
                              refine eval_case_rel hKnown (fun r' r => r = .ok v → r' = .ok v)
                                (fun h => by cases h) (tr fsh true) (foldOversizedNatCmpAlts P fsh)
                                (foldOversizedNatCmpOpt P fsh) rfl (fun _ _ _ => rfl) rfl (fun _ => rfl)
                                y alts2 d2 ?_ ?_ heval
                              · intro vx key flds bb hx hct hmem he
                                rw [IxCC.Src.NatMap.get?_insert_self] at hx
                                cases hx
                                obtain ⟨fsc', hR', hEnv', hb'⟩ :=
                                  caseNatBound_arm hR hρ2 hfact hne hboolNe hr2 hct halts hmem
                                have hmemSz := altsSize_mem_le hmem
                                have hltB : bb.size + Fir.jweight J < w := by
                                  simp only [Code.size] at hle; omega
                                exact ihw _ hltB true fsh fsc' _ J bb v (Nat.le_refl _) hR' hEnv' hJ hb' he
                              · intro dc hdc he
                                subst hdc
                                cases hd with
                                | present hdc =>
                                  have hltD : dc.size + Fir.jweight J < w := by
                                    simp only [Code.size, Code.optSize] at hle; omega
                                  exact ihw _ hltD true fsh fsc _ J dc v (Nat.le_refl _) hR hρ2 hJ hdc he
                          rcases foldSmallClosedCallRhs_cases P fsh x g as with hKeep | ⟨vs', m, hLit, hCallS, hFoldS⟩
                          · rw [hKeep, Fir.eval_bindCall, hvs]
                            simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, hcallv']
                            exact hInner
                          · have hvsEq : vs' = vs := by
                              have h1 := litNatArgs?_eval (ρ := ρ) hLit
                              rw [hvs] at h1; cases h1; rfl
                            subst hvsEq
                            have hrvEq : rv = .lit (.nat m) := by
                              have hEqRes := (IxCC.Fir.evalCall_mono P g vs').eq_of_ne_timeout
                                (k := k) (k' := smallClosedCallFuel)
                                (by rw [hcallv]; intro h; cases h)
                                (by rw [hCallS]; intro h; cases h)
                              rw [hcallv, hCallS] at hEqRes
                              cases hEqRes; rfl
                            subst hrvEq
                            rw [hFoldS,
                              Fir.eval_bindRhs P' k ρ _ x (.arg (.lit (.nat m))) _ (by intro _ _ h; cases h)]
                            simp only [evalRhs, Arg.eval, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok]
                            exact hInner
                      | some cInfo =>
                        -- Folded closed-call step!
                        have hStep0 := hstep
                        unfold foldOversizedCallStep? at hstep
                        simp only [guard, bind, Option.bind_eq_some_iff, pure, failure,
                          Option.ite_none_right_eq_some, Bool.and_eq_true, bne_iff_ne,
                          Bool.not_eq_true'] at hstep
                        obtain ⟨_, ⟨⟨hxy, hNoRead⟩, _⟩, vs, hLit, hCallRest⟩ := hstep
                        cases hCallC : Fir.evalCall P closedCallFuel g vs with
                        | ok val =>
                          rw [hCallC] at hCallRest
                          cases val with
                          | lit l =>
                            cases l with
                            | nat m =>
                              dsimp only at hCallRest
                              simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at hCallRest
                              obtain ⟨_, ⟨hm, _⟩, hFold⟩ := hCallRest
                              set substX : Arg → Arg := fun arg => if arg == .var x then Arg.lit (.nat m) else arg
                              cases hFoldEq : foldOversizedNatCmpRhs P fsh (.prim op [substX a, substX b]) with
                              | ctor ci args =>
                                rw [hFoldEq] at hFold
                                cases args with
                                | nil =>
                                  simp only [Option.some.injEq] at hFold
                                  subst hFold
                                  cases hc with
                                  | bind hrhsX hk'Ok =>
                                    cases hk'Ok with
                                    | bind hrhsY hk''Ok =>
                                      rw [Fir.eval_bindCall] at heval
                                      rw [litNatArgs?_eval hLit] at heval
                                      simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok] at heval
                                      obtain ⟨rvX, hCallK, heval⟩ := IxCC.Fir.Proof.Shape.bind_ok heval
                                      have hrvXEq : rvX = .lit (.nat m) := by
                                        have hEqRes := (IxCC.Fir.evalCall_mono P g vs).eq_of_ne_timeout
                                          (k := k) (k' := closedCallFuel)
                                          (by rw [hCallK]; intro h; cases h)
                                          (by rw [hCallC]; intro h; cases h)
                                        rw [hCallK, hCallC] at hEqRes
                                        cases hEqRes; rfl
                                      subst hrvXEq
                                      obtain ⟨hargsX, hretX⟩ :=
                                        IxCC.Fir.Proof.Shape.rhsOk_call_inv IxCC.Fir.Shape.arrEnc hrhsX
                                      have hvsOkX := IxCC.Fir.Proof.Shape.argsSound hρ _ _ _ hargsX (litNatArgs?_eval hLit)
                                      have hrvXOk := hretX _ (hCallValOk g k vs _ hvsOkX hCallK)
                                      set ρ1 : Env := ρ.insert x (.lit (.nat m))
                                      have hρ1 := IxCC.Fir.Proof.Shape.envOk_insert hρ hrvXOk
                                      rw [Fir.eval_bindRhs P k ρ1 J y _ k'' (by intro _ _ h; cases h)] at heval
                                      obtain ⟨rvY, hrY, heval⟩ := IxCC.Fir.Proof.Shape.bind_ok heval
                                      have hrvYOk := IxCC.Fir.Proof.Shape.rhsSound hchk.wf hρ1 hrhsY hrY

                                      have hSubstEq : ∀ arg : Arg, (substX arg).eval ρ1 = arg.eval ρ1 := by
                                        intro arg; dsimp only [substX]; split
                                        · rename_i hax; have := beq_iff_eq.mp hax; subst this
                                          simp [Arg.eval, ρ1, IxCC.Src.NatMap.get?_insert_self]
                                        · rfl
                                      have hPrimSubst : evalRhs P ρ1 (.prim op [substX a, substX b]) = .ok rvY := by
                                        have : evalRhs P ρ1 (.prim op [a, b]) =
                                            evalRhs P ρ1 (.prim op [substX a, substX b]) := by
                                          simp [evalRhs, evalArgs, hSubstEq]
                                        rwa [← this]
                                      have hCtorEq : evalRhs P ρ1 (.ctor ci []) = .ok rvY := by
                                        have hF := evalRhs_foldOversizedNatCmpRhs_fwd (hR.envOk hρ1) hPrimSubst
                                        rwa [hFoldEq] at hF
                                      have hCtorRho : evalRhs P ρ (.ctor ci []) = .ok rvY := hCtorEq
                                      -- `x` is dead in `k''`, so drop `x` from `ρ1.insert y rvY`
                                      have hevalDrop : Fir.eval P k (ρ.insert y rvY) J k'' = .ok v := by
                                        rw [← heval]
                                        apply eval_congr_unused _ hNoRead
                                        intro u hux
                                        by_cases huy : u = y
                                        · subst huy; simp [IxCC.Src.NatMap.get?_insert_self]
                                        · rw [IxCC.Src.NatMap.get?_insert_ne _ _ huy,
                                            IxCC.Src.NatMap.get?_insert_ne _ _ huy,
                                            IxCC.Src.NatMap.get?_insert_ne _ _ hux]
                                      have hltK'' : k''.size + Fir.jweight J < w := by
                                        simp only [Code.size] at hle; omega
                                      rw [Fir.eval_bindRhs P' k ρ _ y (.ctor ci []) _ (by intro _ _ h; cases h),
                                        hRhsSame, hCtorRho]
                                      simp only [IxCC.Sem.Result.bind_ok]
                                      exact ihw _ hltK'' true fsh fsc (ρ.insert y rvY) J k'' v (Nat.le_refl _) hR
                                        (IxCC.Fir.Proof.Shape.envOk_insert hρ hrvYOk) hJ hk''Ok hevalDrop
                                    | @caseNatBound _ _ _ _ fact alts2 d2 hfact hne hboolNe hrhsY halts hd =>
                                      rw [Fir.eval_bindCall] at heval
                                      rw [litNatArgs?_eval hLit] at heval
                                      simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok] at heval
                                      obtain ⟨rvX, hCallK, heval⟩ := IxCC.Fir.Proof.Shape.bind_ok heval
                                      have hrvXEq : rvX = .lit (.nat m) := by
                                        have hEqRes := (IxCC.Fir.evalCall_mono P g vs).eq_of_ne_timeout
                                          (k := k) (k' := closedCallFuel)
                                          (by rw [hCallK]; intro h; cases h)
                                          (by rw [hCallC]; intro h; cases h)
                                        rw [hCallK, hCallC] at hEqRes
                                        cases hEqRes; rfl
                                      subst hrvXEq
                                      obtain ⟨hargsX, hretX⟩ :=
                                        IxCC.Fir.Proof.Shape.rhsOk_call_inv IxCC.Fir.Shape.arrEnc hrhsX
                                      have hvsOkX := IxCC.Fir.Proof.Shape.argsSound hρ _ _ _ hargsX (litNatArgs?_eval hLit)
                                      have hrvXOk := hretX _ (hCallValOk g k vs _ hvsOkX hCallK)
                                      set ρ1 : Env := ρ.insert x (.lit (.nat m))
                                      have hρ1 := IxCC.Fir.Proof.Shape.envOk_insert hρ hrvXOk
                                      rw [Fir.eval_bindRhs P k ρ1 J y _ _ (by intro _ _ h; cases h)] at heval
                                      obtain ⟨rvY, hrY, heval⟩ := IxCC.Fir.Proof.Shape.bind_ok heval
                                      have hrvYOk := IxCC.Fir.Proof.Shape.rhsSound hchk.wf hρ1 hrhsY hrY
                                      have hSubstEq : ∀ arg : Arg, (substX arg).eval ρ1 = arg.eval ρ1 := by
                                        intro arg; dsimp only [substX]; split
                                        · rename_i hax; have := beq_iff_eq.mp hax; subst this
                                          simp [Arg.eval, ρ1, IxCC.Src.NatMap.get?_insert_self]
                                        · rfl
                                      have hPrimSubst : evalRhs P ρ1 (.prim op [substX a, substX b]) = .ok rvY := by
                                        have : evalRhs P ρ1 (.prim op [a, b]) =
                                            evalRhs P ρ1 (.prim op [substX a, substX b]) := by
                                          simp [evalRhs, evalArgs, hSubstEq]
                                        rwa [← this]
                                      have hCtorEq : evalRhs P ρ1 (.ctor ci []) = .ok rvY := by
                                        have hF := evalRhs_foldOversizedNatCmpRhs_fwd (hR.envOk hρ1) hPrimSubst
                                        rwa [hFoldEq] at hF
                                      have hCtorRho : evalRhs P ρ (.ctor ci []) = .ok rvY := hCtorEq
                                      have hevalDrop : Fir.eval P k (ρ.insert y rvY) J (.case y alts2 d2) = .ok v := by
                                        rw [← heval]
                                        apply eval_congr_unused _ hNoRead
                                        intro u hux
                                        by_cases huy : u = y
                                        · subst huy; simp [IxCC.Src.NatMap.get?_insert_self]
                                        · rw [IxCC.Src.NatMap.get?_insert_ne _ _ huy,
                                            IxCC.Src.NatMap.get?_insert_ne _ _ huy,
                                            IxCC.Src.NatMap.get?_insert_ne _ _ hux]
                                      rw [Fir.eval_bindRhs P' k ρ _ y (.ctor ci []) _ (by intro _ _ h; cases h),
                                        hRhsSame, hCtorRho]
                                      simp only [IxCC.Sem.Result.bind_ok]
                                      have hρY := IxCC.Fir.Proof.Shape.envOk_insert hρ hrvYOk
                                      refine eval_case_rel hKnown (fun r' r => r = .ok v → r' = .ok v)
                                        (fun h => by cases h) (tr fsh true) (foldOversizedNatCmpAlts P fsh)
                                        (foldOversizedNatCmpOpt P fsh) rfl (fun _ _ _ => rfl) rfl (fun _ => rfl)
                                        y alts2 d2 ?_ ?_ hevalDrop
                                      · intro vx key flds bb hx hct hmem he
                                        rw [IxCC.Src.NatMap.get?_insert_self] at hx
                                        cases hx
                                        have hmemSz := altsSize_mem_le hmem
                                        have hltB : bb.size + Fir.jweight J < w := by
                                          simp only [Code.size] at hle; omega
                                        have hb := altsOkBound_mem halts hmem
                                        cases hmatch : fact.matchesKey P.known key with
                                        | false =>
                                          simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hb
                                          exact ihw _ hltB true fsh fsc _ J bb v (Nat.le_refl _) hR hρY hJ hb he
                                        | true =>
                                          simp only [hmatch, ↓reduceIte] at hb
                                          obtain ⟨n, hget, hltN⟩ :=
                                            IxCC.Fir.Proof.Shape.natBound_sound hfact hboolNe hrY hct hmatch
                                          by_cases hfx : fact.var = x
                                          · have hbound := closedFold_bound_le hfact hfx hm hFoldEq
                                            rw [hfx] at hget
                                            simp only [ρ1, IxCC.Src.NatMap.get?_insert_self] at hget
                                            cases hget
                                            omega
                                          · have hget' : (ρ.insert y rvY).get? fact.var = some (.lit (.nat n)) := by
                                              simp only [ρ1] at hget
                                              rw [IxCC.Src.NatMap.get?_insert, ite_eq_right hfx] at hget
                                              rw [IxCC.Src.NatMap.get?_insert, ite_eq_right hne, hget]
                                            exact ihw _ hltB true fsh _ _ J bb v (Nat.le_refl _) (hR.refineVar _ _)
                                              (IxCC.Fir.Proof.Shape.envOk_refineVar hρY hget' hltN) hJ hb he
                                      · intro dc hdc he
                                        subst hdc
                                        cases hd with
                                        | present hdc =>
                                          have hltD : dc.size + Fir.jweight J < w := by
                                            simp only [Code.size, Code.optSize] at hle; omega
                                          exact ihw _ hltD true fsh fsc _ J dc v (Nat.le_refl _) hR hρY hJ hdc he
                                | cons _ _ => cases hFold
                              | arg _ | proj _ _ _ | prim _ _ | call _ _ => rw [hFoldEq] at hFold; cases hFold
                            | str _ => cases hCallRest
                          | ctor _ _ | erased => cases hCallRest
                        | timeout | resource _ | trap | stuck => rw [hCallC] at hCallRest; cases hCallRest
                    · exact hStepBind x (.call g as) _ hltK' hc heval
                  | arg _ | ctor _ _ | proj _ _ _ | call _ _ =>
                    exact hStepBind x (.call g as) _ hltK' hc heval
                | jp _ _ _ _ _ | jmp _ _ | case _ _ _ | ret _ | tcall _ _ | trap =>
                  exact hStepBind x (.call g as) _ hltK' hc heval
              | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
                exact hStepBind x _ k' hltK' hc heval
    · -- BACKWARD
      intro hScP w
      induction w using Nat.strongRecOn with
      | ind w ihw =>
        intro doFold fsh fsc scope ρ J c v hle hR hρ hJ hc hScEnv hJSc hScC heval
        let trRhsBwd (fsh : FunShapes) (doFold : Bool) (x : Var) (r : Rhs) : Rhs :=
          if doFold then
            if allowClosed then foldSmallClosedCallRhs P fsh x (foldOversizedNatCmpRhs P fsh r)
            else foldOversizedNatCmpRhs P fsh r
          else r
        have hStepBindBwd : ∀ (x : Var) (r : Rhs) (k' : Code),
            k'.size + Fir.jweight J < w →
            IxCC.Fir.Shape.CodeOk P cert fsc (.bind x r k') →
            codeScoped scope (.bind x r k') = true →
            Fir.eval P' k ρ (J.map (mapJBody (tr fsh doFold)))
              (.bind x (trRhsBwd fsh doFold x r) (tr fsh doFold k')) = .ok v →
            Fir.eval P (k + shift) ρ J (.bind x r k') = .ok v := by
          intro x r k' hlt hcb hsc hev
          simp only [codeScoped, Bool.and_eq_true] at hsc
          cases hcb with
          | bind hrhs hk' =>
            by_cases hcall : ∃ g as, r = .call g as
            · obtain ⟨g, as, rfl⟩ := hcall
              have hStepCallKeepBwd : trRhsBwd fsh doFold x (.call g as) = .call g as →
                  Fir.eval P (k + shift) ρ J (.bind x (.call g as) k') = .ok v := by
                intro hEq
                rw [hEq, Fir.eval_bindCall] at hev
                obtain ⟨vs, hvs, hev⟩ := IxCC.Fir.Proof.Shape.bind_ok hev
                have hvs := IxCC.Fir.Proof.Shape.ofOption_ok hvs
                obtain ⟨rv, hcallv', hev⟩ := IxCC.Fir.Proof.Shape.bind_ok hev
                obtain ⟨hargs, hret⟩ := IxCC.Fir.Proof.Shape.rhsOk_call_inv IxCC.Fir.Shape.arrEnc hrhs
                have hvsOk := IxCC.Fir.Proof.Shape.argsSound hρ _ _ _ hargs hvs
                have hcallv := hCallBwd hScP g vs rv hvsOk hcallv'
                have hrv := hCallValOk g (k + shift) vs rv hvsOk hcallv
                rw [Fir.eval_bindCall, hvs]
                simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, hcallv]
                exact ihw _ hlt doFold fsh fsc (scope.insert x) (ρ.insert x rv) J k' v (Nat.le_refl _) hR
                  (IxCC.Fir.Proof.Shape.envOk_insert hρ (hret rv hrv)) hJ hk'
                  (scopeInEnv_insert hScEnv) hJSc hsc.2 hev
              cases doFold with
              | false => exact hStepCallKeepBwd rfl
              | true =>
                cases allowClosed with
                | false => exact hStepCallKeepBwd rfl
                | true =>
                  have htrEq : trRhsBwd fsh true x (.call g as) =
                      foldSmallClosedCallRhs P fsh x (.call g as) := rfl
                  rcases foldSmallClosedCallRhs_cases P fsh x g as with hKeep | ⟨vs, m, hLit, hCallS, hFoldS⟩
                  · exact hStepCallKeepBwd (htrEq.trans hKeep)
                  · rw [htrEq, hFoldS,
                      Fir.eval_bindRhs P' k ρ _ x (.arg (.lit (.nat m))) _ (by intro _ _ h; cases h)] at hev
                    simp only [evalRhs, Arg.eval, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok] at hev
                    have hge : smallClosedCallFuel ≤ k + shift := by
                      dsimp only [shift, smallClosedCallFuel, closedCallFuel]; simp only [↓reduceIte]; omega
                    have hcallv : Fir.evalCall P (k + shift) g vs = .ok (.lit (.nat m)) := by
                      have hMono := IxCC.Fir.evalCall_mono P g vs hge
                      dsimp only at hMono; rw [hCallS] at hMono
                      exact hMono (by simp)
                    have hvs := litNatArgs?_eval (ρ := ρ) hLit
                    obtain ⟨hargs, hret⟩ := IxCC.Fir.Proof.Shape.rhsOk_call_inv IxCC.Fir.Shape.arrEnc hrhs
                    have hvsOk := IxCC.Fir.Proof.Shape.argsSound hρ _ _ _ hargs hvs
                    have hrv := hCallValOk g (k + shift) vs (.lit (.nat m)) hvsOk hcallv
                    rw [Fir.eval_bindCall, hvs]
                    simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, hcallv]
                    exact ihw _ hlt true fsh fsc (scope.insert x) (ρ.insert x (.lit (.nat m))) J k' v
                      (Nat.le_refl _) hR (IxCC.Fir.Proof.Shape.envOk_insert hρ (hret (.lit (.nat m)) hrv))
                      hJ hk' (scopeInEnv_insert hScEnv) hJSc hsc.2 hev
            · have htrNonCall : trRhsBwd fsh doFold x r =
                  if doFold then foldOversizedNatCmpRhs P fsh r else r := by
                dsimp only [trRhsBwd]
                cases doFold with
                | false => rfl
                | true =>
                  cases allowClosed with
                  | false => rfl
                  | true =>
                    exact foldSmallClosedCallRhs_nonCall P fsh x
                      (foldOversizedNatCmpRhs_ne_call fun g0 as0 h => hcall ⟨g0, as0, h⟩)
              rw [htrNonCall] at hev
              have hNotCall : ∀ g as, (if doFold then foldOversizedNatCmpRhs P fsh r else r) ≠ .call g as := by
                intro g as
                cases doFold with
                | false => exact fun hEq => hcall ⟨g, as, hEq⟩
                | true => exact foldOversizedNatCmpRhs_ne_call (fun g0 as0 h => hcall ⟨g0, as0, h⟩) g as
              rw [Fir.eval_bindRhs P' k ρ _ x _ _ hNotCall, hRhsSame] at hev
              obtain ⟨rv, hr', hev⟩ := IxCC.Fir.Proof.Shape.bind_ok hev
              have hr : evalRhs P ρ r = .ok rv := by
                cases doFold with
                | false => exact hr'
                | true => exact evalRhs_foldOversizedNatCmpRhs_bwd (hR.envOk hρ) hScEnv hsc.1 hr'
              have hrv := IxCC.Fir.Proof.Shape.rhsSound hchk.wf hρ hrhs hr
              rw [Fir.eval_bindRhs P (k + shift) ρ J x r k' (fun g as h => hcall ⟨g, as, h⟩), hr]
              simp only [IxCC.Sem.Result.bind_ok]
              exact ihw _ hlt doFold fsh fsc (scope.insert x) (ρ.insert x rv) J k' v (Nat.le_refl _) hR
                (IxCC.Fir.Proof.Shape.envOk_insert hρ hrv) hJ hk'
                (scopeInEnv_insert hScEnv) hJSc hsc.2 hev
          | @caseNatBound _ _ op args fact alts d hfact hne hboolNe hrhs halts hd =>
            have hcall : ∀ g as, Rhs.prim op args ≠ .call g as := fun _ _ h => by cases h
            have htrNonCall : trRhsBwd fsh doFold x (.prim op args) =
                if doFold then foldOversizedNatCmpRhs P fsh (.prim op args) else .prim op args := by
              dsimp only [trRhsBwd]
              cases doFold with
              | false => rfl
              | true =>
                cases allowClosed with
                | false => rfl
                | true => exact foldSmallClosedCallRhs_nonCall P fsh x (foldOversizedNatCmpRhs_ne_call hcall)
            rw [htrNonCall] at hev
            have hNotCall : ∀ g as, (if doFold then foldOversizedNatCmpRhs P fsh (.prim op args)
                else .prim op args) ≠ .call g as := by
              cases doFold with
              | false => exact hcall
              | true => exact foldOversizedNatCmpRhs_ne_call hcall
            rw [Fir.eval_bindRhs P' k ρ _ x _ _ hNotCall, hRhsSame] at hev
            obtain ⟨rv, hr', hev⟩ := IxCC.Fir.Proof.Shape.bind_ok hev
            have hr : evalRhs P ρ (.prim op args) = .ok rv := by
              cases doFold with
              | false => exact hr'
              | true => exact evalRhs_foldOversizedNatCmpRhs_bwd (hR.envOk hρ) hScEnv hsc.1 hr'
            have hrv := IxCC.Fir.Proof.Shape.rhsSound hchk.wf hρ hrhs hr
            rw [Fir.eval_bindRhs P (k + shift) ρ J x _ _ hcall, hr]
            simp only [IxCC.Sem.Result.bind_ok]
            have hρ1 := IxCC.Fir.Proof.Shape.envOk_insert hρ hrv
            have hScEnv1 := scopeInEnv_insert (x := x) (v := rv) hScEnv
            have hScK := hsc.2
            simp only [codeScoped, Bool.and_eq_true] at hScK
            have htrCase : tr fsh doFold (.case x alts d) =
                .case x
                  (if doFold then
                    if allowClosed then foldOversizedNatCmpAlts P fsh alts
                    else foldOversizedNatCmpPureAlts P fsh alts
                   else alts)
                  (if doFold then
                    if allowClosed then foldOversizedNatCmpOpt P fsh d
                    else foldOversizedNatCmpPureOpt P fsh d
                   else d) := by cases doFold <;> cases allowClosed <;> rfl
            rw [htrCase] at hev
            refine eval_case_rel hKnown (fun r' r => r' = .ok v → r = .ok v) (fun h => by cases h)
              (tr fsh doFold)
              (fun as => if doFold then
                  if allowClosed then foldOversizedNatCmpAlts P fsh as
                  else foldOversizedNatCmpPureAlts P fsh as
                else as)
              (fun o => if doFold then
                  if allowClosed then foldOversizedNatCmpOpt P fsh o
                  else foldOversizedNatCmpPureOpt P fsh o
                else o)
              (by cases doFold <;> cases allowClosed <;> rfl)
              (fun _ _ _ => by cases doFold <;> cases allowClosed <;> rfl)
              (by cases doFold <;> cases allowClosed <;> rfl)
              (fun _ => by cases doFold <;> cases allowClosed <;> rfl)
              x alts d ?_ ?_ hev
            · intro vx key flds b hx hct hmem he
              rw [IxCC.Src.NatMap.get?_insert_self] at hx
              cases hx
              obtain ⟨fsc', hR', hEnv', hb'⟩ :=
                caseNatBound_arm hR hρ1 hfact hne hboolNe hr hct halts hmem
              have hmemSz := altsSize_mem_le hmem
              have hltB : b.size + Fir.jweight J < w := by simp only [Code.size] at hlt; omega
              exact ihw _ hltB doFold fsh fsc' (scope.insert x) _ J b v (Nat.le_refl _) hR' hEnv' hJ hb'
                hScEnv1 hJSc (altsScoped_mem hScK.1.2 hmem) he
            · intro dc hdc he
              subst hdc
              cases hd with
              | present hdc =>
                have hltD : dc.size + Fir.jweight J < w := by
                  simp only [Code.size, Code.optSize] at hlt; omega
                exact ihw _ hltD doFold fsh fsc (scope.insert x) _ J dc v (Nat.le_refl _) hR hρ1 hJ hdc
                  hScEnv1 hJSc hScK.2 he
        cases c with
        | trap =>
          have htr : tr fsh doFold .trap = .trap := by cases doFold <;> cases allowClosed <;> rfl
          rw [htr, Fir.eval_trap] at heval; cases heval
        | ret a =>
          have htr : tr fsh doFold (.ret a) = .ret a := by cases doFold <;> cases allowClosed <;> rfl
          rw [htr, Fir.eval_ret] at heval
          rw [Fir.eval_ret]; exact heval
        | tcall g as =>
          have htr : tr fsh doFold (.tcall g as) = .tcall g as := by cases doFold <;> cases allowClosed <;> rfl
          rw [htr, Fir.eval_tcall] at heval
          rw [Fir.eval_tcall]
          cases hc with
          | tcall hargs _ =>
            obtain ⟨vs, hvs, heval⟩ := IxCC.Fir.Proof.Shape.bind_ok heval
            have hvs := IxCC.Fir.Proof.Shape.ofOption_ok hvs
            rw [hvs]
            simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok]
            exact hCallBwd hScP g vs v (IxCC.Fir.Proof.Shape.argsSound hρ _ _ _ hargs hvs) heval
        | jp j ps isRec b k' =>
          have htr : tr fsh doFold (.jp j ps isRec b k') =
              .jp j ps isRec (tr fsh doFold b) (tr fsh doFold k') := by
            cases doFold <;> cases allowClosed <;> rfl
          rw [htr, Fir.eval_jp] at heval
          rw [Fir.eval_jp]
          simp only [codeScoped, Bool.and_eq_true] at hScC
          cases hc with
          | jp hps hb hk' =>
            have hlt : k'.size + Fir.jweight
                ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := isRec } :: J) < w := by
              simp only [Code.size, Fir.jweight, Fir.JEntry.weight, Bool.false_eq_true, ↓reduceIte] at hle ⊢
              omega
            exact ihw _ hlt doFold fsh fsc scope ρ
              ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := isRec } :: J)
              k' v (Nat.le_refl _) hR hρ (.cons hR hρ hps hb hJ) hk' hScEnv
              (.cons hScEnv hScC.1 hJSc) hScC.2 heval
        | jmp j as =>
          have htr : tr fsh doFold (.jmp j as) = .jmp j as := by cases doFold <;> cases allowClosed <;> rfl
          rw [htr, Fir.eval_jmp] at heval
          rw [Fir.eval_jmp]
          cases hc with
          | jmp hargs =>
            rw [lookupJ_mapJBody] at heval
            cases hlu : Fir.lookupJ j J with
            | none => simp [hlu, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind] at heval
            | some pair =>
              rcases pair with ⟨e, rest⟩
              simp only [hlu, Option.map_some, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok] at heval ⊢
              obtain ⟨vs, hvs, heval⟩ := IxCC.Fir.Proof.Shape.bind_ok heval
              have hvs := IxCC.Fir.Proof.Shape.ofOption_ok hvs
              obtain ⟨fsE, hRE, hid, henv, hparams, hbody, hrest⟩ := JStackRefines.lookupJ hJ hlu
              obtain ⟨scopeE, hScE, hScBodyE, hJSc'⟩ := jstackScoped_lookupJ hJSc hlu
              have hρ' := IxCC.Fir.Proof.Shape.envOk_bindAll _ _ _ e.env henv hparams
                (by rw [hRE.join j, ← hR.join j]; exact IxCC.Fir.Proof.Shape.argsSound hρ _ _ _ hargs hvs)
              have hJ' : JStackRefines P cert IxCC.Fir.Shape.arrEnc fsh (e.after rest) := by
                unfold Fir.JEntry.after
                split
                · exact .cons hRE henv (by rw [hid]; exact hparams) hbody hrest
                · exact hrest
              rw [hvs]
              simp only [IxCC.Sem.Result.bind_ok, Fir.jumpTo]
              simp only [Fir.jumpTo] at heval
              by_cases hlen : vs.length = e.params.length
              · have hlenM : vs.length = (mapJBody (tr fsh doFold) e).params.length := hlen
                rw [ite_eq_left hlenM, after_mapJBody] at heval
                rw [ite_eq_left hlen]
                have hScEnv' := scopeInEnv_bindAll hlen hScE
                have hchM : (mapJBody (tr fsh doFold) e).charged = e.charged := rfl
                rw [hchM] at heval
                by_cases hch : e.charged = true
                · rw [ite_eq_left hch] at heval ⊢
                  cases k with
                  | zero => simp [IxCC.Sem.later] at heval
                  | succ k0 =>
                    simp only [IxCC.Sem.later] at heval
                    have hkEq : k0 + 1 + shift = (k0 + shift) + 1 := by omega
                    rw [hkEq]
                    simp only [IxCC.Sem.later]
                    exact (ihk k0 (Nat.lt_succ_self k0)).2 hScP _ doFold fsh fsE _ _ _ e.body v
                      (Nat.le_refl _) hRE hρ' hJ' hbody hScEnv' hJSc' hScBodyE heval
                · rw [ite_eq_right hch] at heval ⊢
                  have hchf : e.charged = false := Bool.eq_false_iff.2 hch
                  have hw := Fir.lookupJ_weight j hlu
                  have hafter := Fir.JEntry.jweight_after e rest
                  have hlt : e.body.size + Fir.jweight (e.after rest) < w := by
                    simp only [Code.size, Fir.JEntry.weight, hchf, Bool.false_eq_true, ↓reduceIte] at hle hw
                    omega
                  exact ihw _ hlt doFold fsh fsE _ _ _ e.body v (Nat.le_refl _) hRE hρ' hJ' hbody
                    hScEnv' hJSc' hScBodyE heval
              · have hlenM : vs.length ≠ (mapJBody (tr fsh doFold) e).params.length := hlen
                rw [ite_eq_right hlenM] at heval; cases heval
        | case x alts d =>
          have htrCase : tr fsh doFold (.case x alts d) =
              .case x
                (if doFold then
                  if allowClosed then foldOversizedNatCmpAlts P fsh alts
                  else foldOversizedNatCmpPureAlts P fsh alts
                 else alts)
                (if doFold then
                  if allowClosed then foldOversizedNatCmpOpt P fsh d
                  else foldOversizedNatCmpPureOpt P fsh d
                 else d) := by cases doFold <;> cases allowClosed <;> rfl
          rw [htrCase, Fir.eval_case] at heval
          rw [Fir.eval_case]
          simp only [codeScoped, Bool.and_eq_true] at hScC
          obtain ⟨vx, hvx, heval⟩ := IxCC.Fir.Proof.Shape.bind_ok heval
          have hvx := IxCC.Fir.Proof.Shape.ofOption_ok hvx
          rw [hvx]
          simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, hKnown] at heval ⊢
          cases hasc : vx.asCtor P.known with
          | none => simp [hasc] at heval
          | some pair =>
            simp only [hasc] at heval ⊢
            cases hc with
            | case halts hd =>
              have hwalk : ∀ (as' : List Alt),
                  IxCC.Fir.Shape.AltsOk P cert fsc as' →
                  altsScoped scope as' = true →
                  Code.altsSize as' + Code.optSize d + 2 + Fir.jweight J ≤ w →
                  Fir.evalAlts P' k ρ (J.map (mapJBody (tr fsh doFold))) pair.1
                    (if doFold then
                      if allowClosed then foldOversizedNatCmpAlts P fsh as'
                      else foldOversizedNatCmpPureAlts P fsh as'
                     else as')
                    (if doFold then
                      if allowClosed then foldOversizedNatCmpOpt P fsh d
                      else foldOversizedNatCmpPureOpt P fsh d
                     else d) = .ok v →
                  Fir.evalAlts P (k + shift) ρ J pair.1 as' d = .ok v := by
                intro as'
                induction as' with
                | nil =>
                  intro _ _ hsz he
                  have hnil : (if doFold then
                      if allowClosed then foldOversizedNatCmpAlts P fsh []
                      else foldOversizedNatCmpPureAlts P fsh []
                     else []) = [] := by cases doFold <;> cases allowClosed <;> rfl
                  rw [hnil, Fir.evalAlts_nil] at he
                  rw [Fir.evalAlts_nil]
                  cases d with
                  | none =>
                    have hnone : (if doFold then
                        if allowClosed then foldOversizedNatCmpOpt P fsh none
                        else foldOversizedNatCmpPureOpt P fsh none
                       else none) = none := by cases doFold <;> cases allowClosed <;> rfl
                    rw [hnone] at he; cases he
                  | some dc =>
                    cases hd with
                    | present hdc =>
                      have hopt : (if doFold then
                          if allowClosed then foldOversizedNatCmpOpt P fsh (some dc)
                          else foldOversizedNatCmpPureOpt P fsh (some dc)
                         else some dc) = some (tr fsh doFold dc) := by
                        cases doFold <;> cases allowClosed <;> rfl
                      rw [hopt] at he
                      have hlt : dc.size + Fir.jweight J < w := by
                        simp only [Code.altsSize, Code.optSize] at hsz; omega
                      exact ihw _ hlt doFold fsh fsc scope ρ J dc v (Nat.le_refl _) hR hρ hJ hdc
                        hScEnv hJSc hScC.2 he
                | cons a rest ihA =>
                  intro hca hscA hsz he
                  cases a with
                  | mk akey abody =>
                    cases hca with
                    | cons hb hr =>
                      simp only [altsScoped, Bool.and_eq_true] at hscA
                      have hcons : (if doFold then
                          if allowClosed then foldOversizedNatCmpAlts P fsh (.mk akey abody :: rest)
                          else foldOversizedNatCmpPureAlts P fsh (.mk akey abody :: rest)
                         else .mk akey abody :: rest) =
                        .mk akey (tr fsh doFold abody) ::
                          (if doFold then
                            if allowClosed then foldOversizedNatCmpAlts P fsh rest
                            else foldOversizedNatCmpPureAlts P fsh rest
                           else rest) := by cases doFold <;> cases allowClosed <;> rfl
                      rw [hcons, Fir.evalAlts_cons] at he
                      rw [Fir.evalAlts_cons]
                      by_cases hkey : akey = pair.1
                      · rw [ite_eq_left hkey] at he ⊢
                        have hlt : abody.size + Fir.jweight J < w := by
                          simp only [Code.altsSize] at hsz; omega
                        exact ihw _ hlt doFold fsh fsc scope ρ J abody v (Nat.le_refl _) hR hρ hJ hb
                          hScEnv hJSc hscA.1 he
                      · rw [ite_eq_right hkey] at he ⊢
                        exact ihA hr hscA.2 (by simp only [Code.altsSize] at hsz ⊢; omega) he
              exact hwalk alts halts hScC.1.2 (by simpa only [Code.size] using hle) heval
        | bind x r k' =>
          have hltK' : k'.size + Fir.jweight J < w := by simp only [Code.size] at hle; omega
          cases doFold with
          | false => exact hStepBindBwd x r k' hltK' hc hScC heval
          | true =>
            cases allowClosed with
            | false => exact hStepBindBwd x r k' hltK' hc hScC heval
            | true =>
              cases r with
              | call g as =>
                cases k' with
                | bind y r2 k'' =>
                  cases r2 with
                  | prim op as2 =>
                    rcases as2 with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
                    · exact hStepBindBwd x (.call g as) _ hltK' hc hScC heval
                    · exact hStepBindBwd x (.call g as) _ hltK' hc hScC heval
                    · have hCodeEq : tr fsh true
                          (.bind x (.call g as) (.bind y (.prim op [a, b]) k'')) =
                          match foldOversizedCallStep? P fsh x g as y op a b k'' with
                          | some cInfo => .bind y (.ctor cInfo []) (tr fsh true k'')
                          | none => .bind x (foldSmallClosedCallRhs P fsh x (.call g as))
                              (.bind y (foldOversizedNatCmpRhs P fsh (.prim op [a, b])) (tr fsh true k'')) := rfl
                      rw [hCodeEq] at heval
                      cases hstep : foldOversizedCallStep? P fsh x g as y op a b k'' with
                      | none =>
                        rw [hstep] at heval
                        simp only [codeScoped, Bool.and_eq_true] at hScC
                        cases hc with
                        | bind hrhsX hk'Ok =>
                          have hContBwd : ∀ (vs : List Fir.Val) (rv : Fir.Val),
                              evalArgs ρ as = some vs →
                              Fir.evalCall P (k + shift) g vs = .ok rv →
                              Fir.eval P' k (ρ.insert x rv) (J.map (mapJBody (tr fsh true)))
                                (.bind y (foldOversizedNatCmpRhs P fsh (.prim op [a, b]))
                                  (tr fsh true k'')) = .ok v →
                              Fir.eval P (k + shift) ρ J
                                (.bind x (.call g as) (.bind y (.prim op [a, b]) k'')) = .ok v := by
                            intro vs rv hvs hcallv hev2
                            cases hk'Ok with
                            | bind hrhsY hk''Ok =>
                              obtain ⟨hargs, hret⟩ := IxCC.Fir.Proof.Shape.rhsOk_call_inv IxCC.Fir.Shape.arrEnc hrhsX
                              have hvsOk := IxCC.Fir.Proof.Shape.argsSound hρ _ _ _ hargs hvs
                              have hrv := hCallValOk g (k + shift) vs rv hvsOk hcallv
                              rw [Fir.eval_bindCall, hvs]
                              simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, hcallv]
                              have hρ1 := IxCC.Fir.Proof.Shape.envOk_insert hρ (hret rv hrv)
                              have hScEnv1 := scopeInEnv_insert (x := x) (v := rv) hScEnv
                              have hNotCall2 : ∀ g0 as0, foldOversizedNatCmpRhs P fsh (.prim op [a, b]) ≠ .call g0 as0 :=
                                foldOversizedNatCmpRhs_ne_call (by intro _ _ h; cases h)
                              rw [Fir.eval_bindRhs P' k _ _ y _ _ hNotCall2, hRhsSame] at hev2
                              obtain ⟨rv2, hr2', hev2⟩ := IxCC.Fir.Proof.Shape.bind_ok hev2
                              have hr2 := evalRhs_foldOversizedNatCmpRhs_bwd (hR.envOk hρ1) hScEnv1 hScC.2.1 hr2'
                              have hrv2 := IxCC.Fir.Proof.Shape.rhsSound hchk.wf hρ1 hrhsY hr2
                              rw [Fir.eval_bindRhs P (k + shift) _ J y _ k'' (by intro _ _ h; cases h), hr2]
                              simp only [IxCC.Sem.Result.bind_ok]
                              have hltK'' : k''.size + Fir.jweight J < w := by
                                simp only [Code.size] at hle; omega
                              exact ihw _ hltK'' true fsh fsc ((scope.insert x).insert y)
                                ((ρ.insert x rv).insert y rv2) J k'' v (Nat.le_refl _) hR
                                (IxCC.Fir.Proof.Shape.envOk_insert hρ1 hrv2) hJ hk''Ok
                                (scopeInEnv_insert hScEnv1) hJSc hScC.2.2 hev2
                            | @caseNatBound _ _ _ _ fact alts2 d2 hfact hne hboolNe hrhsY halts hd =>
                              obtain ⟨hargs, hret⟩ := IxCC.Fir.Proof.Shape.rhsOk_call_inv IxCC.Fir.Shape.arrEnc hrhsX
                              have hvsOk := IxCC.Fir.Proof.Shape.argsSound hρ _ _ _ hargs hvs
                              have hrv := hCallValOk g (k + shift) vs rv hvsOk hcallv
                              rw [Fir.eval_bindCall, hvs]
                              simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, hcallv]
                              have hρ1 := IxCC.Fir.Proof.Shape.envOk_insert hρ (hret rv hrv)
                              have hScEnv1 := scopeInEnv_insert (x := x) (v := rv) hScEnv
                              have hNotCall2 : ∀ g0 as0, foldOversizedNatCmpRhs P fsh (.prim op [a, b]) ≠ .call g0 as0 :=
                                foldOversizedNatCmpRhs_ne_call (by intro _ _ h; cases h)
                              rw [Fir.eval_bindRhs P' k _ _ y _ _ hNotCall2, hRhsSame] at hev2
                              obtain ⟨rv2, hr2', hev2⟩ := IxCC.Fir.Proof.Shape.bind_ok hev2
                              have hr2 := evalRhs_foldOversizedNatCmpRhs_bwd (hR.envOk hρ1) hScEnv1 hScC.2.1 hr2'
                              have hrv2 := IxCC.Fir.Proof.Shape.rhsSound hchk.wf hρ1 hrhsY hr2
                              rw [Fir.eval_bindRhs P (k + shift) _ J y _ _ (by intro _ _ h; cases h), hr2]
                              have hρ2 := IxCC.Fir.Proof.Shape.envOk_insert hρ1 hrv2
                              have hScEnv2 := scopeInEnv_insert (x := y) (v := rv2) hScEnv1
                              have hScK := hScC.2.2
                              simp only [codeScoped, Bool.and_eq_true] at hScK
                              refine eval_case_rel hKnown (fun r' r => r' = .ok v → r = .ok v)
                                (fun h => by cases h) (tr fsh true) (foldOversizedNatCmpAlts P fsh)
                                (foldOversizedNatCmpOpt P fsh) rfl (fun _ _ _ => rfl) rfl (fun _ => rfl)
                                y alts2 d2 ?_ ?_ hev2
                              · intro vx key flds bb hx hct hmem he
                                rw [IxCC.Src.NatMap.get?_insert_self] at hx
                                cases hx
                                obtain ⟨fsc', hR', hEnv', hb'⟩ :=
                                  caseNatBound_arm hR hρ2 hfact hne hboolNe hr2 hct halts hmem
                                have hmemSz := altsSize_mem_le hmem
                                have hltB : bb.size + Fir.jweight J < w := by
                                  simp only [Code.size] at hle; omega
                                exact ihw _ hltB true fsh fsc' ((scope.insert x).insert y) _ J bb v
                                  (Nat.le_refl _) hR' hEnv' hJ hb' hScEnv2 hJSc (altsScoped_mem hScK.1.2 hmem) he
                              · intro dc hdc he
                                subst hdc
                                cases hd with
                                | present hdc =>
                                  have hltD : dc.size + Fir.jweight J < w := by
                                    simp only [Code.size, Code.optSize] at hle; omega
                                  exact ihw _ hltD true fsh fsc ((scope.insert x).insert y) _ J dc v
                                    (Nat.le_refl _) hR hρ2 hJ hdc hScEnv2 hJSc hScK.2 he
                          rcases foldSmallClosedCallRhs_cases P fsh x g as with hKeep | ⟨vs, m, hLit, hCallS, hFoldS⟩
                          · rw [hKeep, Fir.eval_bindCall] at heval
                            obtain ⟨vs, hvs, heval⟩ := IxCC.Fir.Proof.Shape.bind_ok heval
                            have hvs := IxCC.Fir.Proof.Shape.ofOption_ok hvs
                            obtain ⟨rv, hcallv', heval⟩ := IxCC.Fir.Proof.Shape.bind_ok heval
                            obtain ⟨hargs, _⟩ := IxCC.Fir.Proof.Shape.rhsOk_call_inv IxCC.Fir.Shape.arrEnc hrhsX
                            have hvsOk := IxCC.Fir.Proof.Shape.argsSound hρ _ _ _ hargs hvs
                            have hcallv := hCallBwd hScP g vs rv hvsOk hcallv'
                            exact hContBwd vs rv hvs hcallv heval
                          · rw [hFoldS,
                              Fir.eval_bindRhs P' k ρ _ x (.arg (.lit (.nat m))) _ (by intro _ _ h; cases h)] at heval
                            simp only [evalRhs, Arg.eval, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok] at heval
                            have hge : smallClosedCallFuel ≤ k + shift := by
                              dsimp only [shift, smallClosedCallFuel, closedCallFuel]; simp only [↓reduceIte]; omega
                            have hcallv : Fir.evalCall P (k + shift) g vs = .ok (.lit (.nat m)) := by
                              have hMono := IxCC.Fir.evalCall_mono P g vs hge
                              dsimp only at hMono; rw [hCallS] at hMono
                              exact hMono (by simp)
                            exact hContBwd vs (.lit (.nat m)) (litNatArgs?_eval (ρ := ρ) hLit) hcallv heval
                      | some cInfo =>
                        rw [hstep] at heval
                        simp only [codeScoped, Bool.and_eq_true] at hScC
                        unfold foldOversizedCallStep? at hstep
                        simp only [guard, bind, Option.bind_eq_some_iff, pure, failure,
                          Option.ite_none_right_eq_some, Bool.and_eq_true, bne_iff_ne,
                          Bool.not_eq_true'] at hstep
                        obtain ⟨_, ⟨⟨hxy, hNoRead⟩, _⟩, vs, hLit, hCallRest⟩ := hstep
                        cases hCallC : Fir.evalCall P closedCallFuel g vs with
                        | ok val =>
                          rw [hCallC] at hCallRest
                          cases val with
                          | lit l =>
                            cases l with
                            | nat m =>
                              dsimp only at hCallRest
                              simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at hCallRest
                              obtain ⟨_, ⟨hm, _⟩, hFold⟩ := hCallRest
                              set substX : Arg → Arg := fun arg => if arg == .var x then Arg.lit (.nat m) else arg
                              cases hFoldEq : foldOversizedNatCmpRhs P fsh (.prim op [substX a, substX b]) with
                              | ctor ci args =>
                                rw [hFoldEq] at hFold
                                cases args with
                                | nil =>
                                  simp only [Option.some.injEq] at hFold
                                  subst hFold
                                  cases hc with
                                  | bind hrhsX hk'Ok =>
                                    cases hk'Ok with
                                    | bind hrhsY hk''Ok =>
                                      rw [Fir.eval_bindRhs P' k ρ _ y (.ctor ci []) _ (by intro _ _ h; cases h),
                                        hRhsSame] at heval
                                      obtain ⟨rvY, hCtorRho, heval⟩ := IxCC.Fir.Proof.Shape.bind_ok heval
                                      have hCallK : Fir.evalCall P (k + shift) g vs = .ok (.lit (.nat m)) := by
                                        have hge : closedCallFuel ≤ k + shift := by
                                          dsimp only [shift]; simp only [↓reduceIte]; omega
                                        have hMono := IxCC.Fir.evalCall_mono P g vs hge
                                        dsimp only at hMono; rw [hCallC] at hMono
                                        exact hMono (by simp)
                                      obtain ⟨hargsX, hretX⟩ :=
                                        IxCC.Fir.Proof.Shape.rhsOk_call_inv IxCC.Fir.Shape.arrEnc hrhsX
                                      have hvsOkX := IxCC.Fir.Proof.Shape.argsSound hρ _ _ _ hargsX (litNatArgs?_eval hLit)
                                      have hrvXOk := hretX _ (hCallValOk g (k + shift) vs _ hvsOkX hCallK)
                                      set ρ1 : Env := ρ.insert x (.lit (.nat m))
                                      have hρ1 := IxCC.Fir.Proof.Shape.envOk_insert hρ hrvXOk
                                      have hScEnv1 := scopeInEnv_insert (x := x) (v := .lit (.nat m)) hScEnv
                                      have hScSubst : rhsScoped (scope.insert x) (.prim op [substX a, substX b]) = true := by
                                        have hScAB := hScC.2.1
                                        simp only [rhsScoped, List.all_cons, List.all_nil, Bool.and_true,
                                          Bool.and_eq_true] at hScAB ⊢
                                        have hOne : ∀ arg, argScoped (scope.insert x) arg = true →
                                            argScoped (scope.insert x) (substX arg) = true := by
                                          intro arg harg; dsimp only [substX]; split
                                          · rfl
                                          · exact harg
                                        exact ⟨hOne a hScAB.1, hOne b hScAB.2⟩
                                      have hCtorRho1 : evalRhs P ρ1 (foldOversizedNatCmpRhs P fsh (.prim op [substX a, substX b])) =
                                          .ok rvY := by rw [hFoldEq]; exact hCtorRho
                                      have hPrimSubst : evalRhs P ρ1 (.prim op [substX a, substX b]) = .ok rvY :=
                                        evalRhs_foldOversizedNatCmpRhs_bwd (hR.envOk hρ1) hScEnv1 hScSubst hCtorRho1
                                      have hSubstEq : ∀ arg : Arg, (substX arg).eval ρ1 = arg.eval ρ1 := by
                                        intro arg; dsimp only [substX]; split
                                        · rename_i hax; have := beq_iff_eq.mp hax; subst this
                                          simp [Arg.eval, ρ1, IxCC.Src.NatMap.get?_insert_self]
                                        · rfl
                                      have hrY : evalRhs P ρ1 (.prim op [a, b]) = .ok rvY := by
                                        have : evalRhs P ρ1 (.prim op [a, b]) =
                                            evalRhs P ρ1 (.prim op [substX a, substX b]) := by
                                          simp [evalRhs, evalArgs, hSubstEq]
                                        rw [this]; exact hPrimSubst
                                      have hrvYOk := IxCC.Fir.Proof.Shape.rhsSound hchk.wf hρ1 hrhsY hrY
                                      have hScK'' : codeScoped (scope.insert y) k'' = true := by
                                        refine codeScoped_mono_unused hNoRead hScC.2.2 fun u hux hu => ?_
                                        rw [natSet_contains_insert, Bool.or_eq_true, beq_iff_eq] at hu ⊢
                                        rcases hu with rfl | hu
                                        · exact Or.inl rfl
                                        · rw [natSet_contains_insert, Bool.or_eq_true, beq_iff_eq] at hu
                                          rcases hu with rfl | hu
                                          · exact False.elim (hux rfl)
                                          · exact Or.inr hu
                                      have hltK'' : k''.size + Fir.jweight J < w := by
                                        simp only [Code.size] at hle; omega
                                      have hk''Orig : Fir.eval P (k + shift) (ρ.insert y rvY) J k'' = .ok v :=
                                        ihw _ hltK'' true fsh fsc (scope.insert y) (ρ.insert y rvY) J k'' v
                                          (Nat.le_refl _) hR (IxCC.Fir.Proof.Shape.envOk_insert hρ hrvYOk)
                                          hJ hk''Ok (scopeInEnv_insert hScEnv) hJSc hScK'' heval
                                      rw [Fir.eval_bindCall, litNatArgs?_eval hLit]
                                      simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, hCallK]
                                      rw [Fir.eval_bindRhs P (k + shift) ρ1 J y _ k'' (by intro _ _ h; cases h), hrY]
                                      simp only [IxCC.Sem.Result.bind_ok]
                                      rw [← hk''Orig]
                                      apply eval_congr_unused _ hNoRead
                                      intro u hux
                                      by_cases huy : u = y
                                      · subst huy; simp [IxCC.Src.NatMap.get?_insert_self]
                                      · rw [IxCC.Src.NatMap.get?_insert_ne _ _ huy,
                                          IxCC.Src.NatMap.get?_insert_ne _ _ huy,
                                          IxCC.Src.NatMap.get?_insert_ne _ _ hux]
                                    | @caseNatBound _ _ _ _ fact alts2 d2 hfact hne hboolNe hrhsY halts hd =>
                                      rw [Fir.eval_bindRhs P' k ρ _ y (.ctor ci []) _ (by intro _ _ h; cases h),
                                        hRhsSame] at heval
                                      obtain ⟨rvY, hCtorRho, heval⟩ := IxCC.Fir.Proof.Shape.bind_ok heval
                                      have hCallK : Fir.evalCall P (k + shift) g vs = .ok (.lit (.nat m)) := by
                                        have hge : closedCallFuel ≤ k + shift := by
                                          dsimp only [shift]; simp only [↓reduceIte]; omega
                                        have hMono := IxCC.Fir.evalCall_mono P g vs hge
                                        dsimp only at hMono; rw [hCallC] at hMono
                                        exact hMono (by simp)
                                      obtain ⟨hargsX, hretX⟩ :=
                                        IxCC.Fir.Proof.Shape.rhsOk_call_inv IxCC.Fir.Shape.arrEnc hrhsX
                                      have hvsOkX := IxCC.Fir.Proof.Shape.argsSound hρ _ _ _ hargsX (litNatArgs?_eval hLit)
                                      have hrvXOk := hretX _ (hCallValOk g (k + shift) vs _ hvsOkX hCallK)
                                      set ρ1 : Env := ρ.insert x (.lit (.nat m))
                                      have hρ1 := IxCC.Fir.Proof.Shape.envOk_insert hρ hrvXOk
                                      have hScEnv1 := scopeInEnv_insert (x := x) (v := .lit (.nat m)) hScEnv
                                      have hScSubst : rhsScoped (scope.insert x) (.prim op [substX a, substX b]) = true := by
                                        have hScAB := hScC.2.1
                                        simp only [rhsScoped, List.all_cons, List.all_nil, Bool.and_true,
                                          Bool.and_eq_true] at hScAB ⊢
                                        have hOne : ∀ arg, argScoped (scope.insert x) arg = true →
                                            argScoped (scope.insert x) (substX arg) = true := by
                                          intro arg harg; dsimp only [substX]; split
                                          · rfl
                                          · exact harg
                                        exact ⟨hOne a hScAB.1, hOne b hScAB.2⟩
                                      have hCtorRho1 : evalRhs P ρ1 (foldOversizedNatCmpRhs P fsh (.prim op [substX a, substX b])) =
                                          .ok rvY := by rw [hFoldEq]; exact hCtorRho
                                      have hPrimSubst : evalRhs P ρ1 (.prim op [substX a, substX b]) = .ok rvY :=
                                        evalRhs_foldOversizedNatCmpRhs_bwd (hR.envOk hρ1) hScEnv1 hScSubst hCtorRho1
                                      have hSubstEq : ∀ arg : Arg, (substX arg).eval ρ1 = arg.eval ρ1 := by
                                        intro arg; dsimp only [substX]; split
                                        · rename_i hax; have := beq_iff_eq.mp hax; subst this
                                          simp [Arg.eval, ρ1, IxCC.Src.NatMap.get?_insert_self]
                                        · rfl
                                      have hrY : evalRhs P ρ1 (.prim op [a, b]) = .ok rvY := by
                                        have : evalRhs P ρ1 (.prim op [a, b]) =
                                            evalRhs P ρ1 (.prim op [substX a, substX b]) := by
                                          simp [evalRhs, evalArgs, hSubstEq]
                                        rw [this]; exact hPrimSubst
                                      have hrvYOk := IxCC.Fir.Proof.Shape.rhsSound hchk.wf hρ1 hrhsY hrY
                                      have hScK'' : codeScoped (scope.insert y) (.case y alts2 d2) = true := by
                                        refine codeScoped_mono_unused hNoRead hScC.2.2 fun u hux hu => ?_
                                        rw [natSet_contains_insert, Bool.or_eq_true, beq_iff_eq] at hu ⊢
                                        rcases hu with rfl | hu
                                        · exact Or.inl rfl
                                        · rw [natSet_contains_insert, Bool.or_eq_true, beq_iff_eq] at hu
                                          rcases hu with rfl | hu
                                          · exact False.elim (hux rfl)
                                          · exact Or.inr hu
                                      have hρY := IxCC.Fir.Proof.Shape.envOk_insert hρ hrvYOk
                                      have hScEnvY := scopeInEnv_insert (x := y) (v := rvY) hScEnv
                                      have hScK := hScK''
                                      simp only [codeScoped, Bool.and_eq_true] at hScK
                                      have hk''Orig : Fir.eval P (k + shift) (ρ.insert y rvY) J
                                          (.case y alts2 d2) = .ok v := by
                                        refine eval_case_rel hKnown (fun r' r => r' = .ok v → r = .ok v)
                                          (fun h => by cases h) (tr fsh true) (foldOversizedNatCmpAlts P fsh)
                                          (foldOversizedNatCmpOpt P fsh) rfl (fun _ _ _ => rfl) rfl (fun _ => rfl)
                                          y alts2 d2 ?_ ?_ heval
                                        · intro vx key flds bb hx hct hmem he
                                          rw [IxCC.Src.NatMap.get?_insert_self] at hx
                                          cases hx
                                          have hmemSz := altsSize_mem_le hmem
                                          have hltB : bb.size + Fir.jweight J < w := by
                                            simp only [Code.size] at hle; omega
                                          have hb := altsOkBound_mem halts hmem
                                          have hScB := altsScoped_mem hScK.1.2 hmem
                                          cases hmatch : fact.matchesKey P.known key with
                                          | false =>
                                            simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hb
                                            exact ihw _ hltB true fsh fsc (scope.insert y) _ J bb v (Nat.le_refl _) hR
                                              hρY hJ hb hScEnvY hJSc hScB he
                                          | true =>
                                            simp only [hmatch, ↓reduceIte] at hb
                                            obtain ⟨n, hget, hltN⟩ :=
                                              IxCC.Fir.Proof.Shape.natBound_sound hfact hboolNe hrY hct hmatch
                                            by_cases hfx : fact.var = x
                                            · have hbound := closedFold_bound_le hfact hfx hm hFoldEq
                                              rw [hfx] at hget
                                              simp only [ρ1, IxCC.Src.NatMap.get?_insert_self] at hget
                                              cases hget
                                              omega
                                            · have hget' : (ρ.insert y rvY).get? fact.var = some (.lit (.nat n)) := by
                                                simp only [ρ1] at hget
                                                rw [IxCC.Src.NatMap.get?_insert, ite_eq_right hfx] at hget
                                                rw [IxCC.Src.NatMap.get?_insert, ite_eq_right hne, hget]
                                              exact ihw _ hltB true fsh _ (scope.insert y) _ J bb v (Nat.le_refl _)
                                                (hR.refineVar _ _) (IxCC.Fir.Proof.Shape.envOk_refineVar hρY hget' hltN)
                                                hJ hb hScEnvY hJSc hScB he
                                        · intro dc hdc he
                                          subst hdc
                                          cases hd with
                                          | present hdc =>
                                            have hltD : dc.size + Fir.jweight J < w := by
                                              simp only [Code.size, Code.optSize] at hle; omega
                                            exact ihw _ hltD true fsh fsc (scope.insert y) _ J dc v (Nat.le_refl _) hR
                                              hρY hJ hdc hScEnvY hJSc hScK.2 he
                                      rw [Fir.eval_bindCall, litNatArgs?_eval hLit]
                                      simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, hCallK]
                                      rw [Fir.eval_bindRhs P (k + shift) ρ1 J y _ _ (by intro _ _ h; cases h), hrY]
                                      simp only [IxCC.Sem.Result.bind_ok]
                                      rw [← hk''Orig]
                                      apply eval_congr_unused _ hNoRead
                                      intro u hux
                                      by_cases huy : u = y
                                      · subst huy; simp [IxCC.Src.NatMap.get?_insert_self]
                                      · rw [IxCC.Src.NatMap.get?_insert_ne _ _ huy,
                                          IxCC.Src.NatMap.get?_insert_ne _ _ huy,
                                          IxCC.Src.NatMap.get?_insert_ne _ _ hux]
                                | cons _ _ => cases hFold
                              | arg _ | proj _ _ _ | prim _ _ | call _ _ => rw [hFoldEq] at hFold; cases hFold
                            | str _ => cases hCallRest
                          | ctor _ _ | erased => cases hCallRest
                        | timeout | resource _ | trap | stuck => rw [hCallC] at hCallRest; cases hCallRest
                    · exact hStepBindBwd x (.call g as) _ hltK' hc hScC heval
                  | arg _ | ctor _ _ | proj _ _ _ | call _ _ =>
                    exact hStepBindBwd x (.call g as) _ hltK' hc hScC heval
                | jp _ _ _ _ _ | jmp _ _ | case _ _ _ | ret _ | tcall _ _ | trap =>
                  exact hStepBindBwd x (.call g as) _ hltK' hc hScC heval
              | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
                exact hStepBindBwd x _ k' hltK' hc hScC heval

/-- **Whole-program forward `evalCall` simulation for `foldOversizedNatCmp`** (both
`allowClosed = false` and `allowClosed = true`, exact same clock `k`) under
`IxCC.Fir.Shape.Checked P cert` (zero unproved `hEnv` premise!). -/
theorem evalCall_foldOversizedNatCmp_fwd {P : Program} {cert : ShapeCert}
    (hchk : IxCC.Fir.Shape.Checked P cert)
    {allowClosed : Bool}
    {k : Nat} {f : FunId} {vs : List Fir.Val} {v : Fir.Val}
    (hvs : IxCC.Fir.Shape.ValsOk cert IxCC.Fir.Shape.arrEnc (cert.fn f).params vs)
    (heval : Fir.evalCall P k f vs = .ok v) :
    Fir.evalCall (foldOversizedNatCmp P cert allowClosed) k f vs = .ok v := by
  let P' := foldOversizedNatCmp P cert allowClosed
  let tr (fsh : FunShapes) (doFold : Bool) (c : Code) : Code :=
    if doFold then
      if allowClosed then foldOversizedNatCmpCode P fsh c
      else foldOversizedNatCmpPureCode P fsh c
    else c
  rw [Fir.evalCall_eq] at heval ⊢
  obtain ⟨fd, hfd, heval⟩ := IxCC.Fir.Proof.Shape.bind_ok heval
  have hfd := IxCC.Fir.Proof.Shape.ofOption_ok hfd
  obtain ⟨hfp, hfb⟩ := hchk.funs f fd hfd
  simp only [Fir.callFun] at heval
  by_cases hlen : vs.length = fd.params.length
  · rw [ite_eq_left hlen] at heval
    cases k with
    | zero => simp [IxCC.Sem.later] at heval
    | succ k0 =>
      simp only [IxCC.Sem.later] at heval
      have hEnv := IxCC.Fir.Proof.Shape.envOk_bindAll _ _ _ .leaf
        (IxCC.Fir.Proof.Shape.envOk_leaf cert IxCC.Fir.Shape.arrEnc _) hfp hvs
      have hFun' := fun?_foldl_funList P (fun fid fd0 => { fd0 with body := tr (cert.fn fid) true fd0.body }) f
      by_cases hlt : f < P.size
      · have hfd' : P'.fun? f = some { fd with body := tr (cert.fn f) true fd.body } := by
          change (foldOversizedNatCmp P cert allowClosed).funs.get? f = _
          rw [show (foldOversizedNatCmp P cert allowClosed).funs.get? f = _ from hFun', ite_eq_left hlt, hfd]; rfl
        change (IxCC.Sem.Result.ofOption (P'.fun? f)).bind _ = _
        rw [hfd']
        simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, Fir.callFun, hlen,
          ↓reduceIte, IxCC.Sem.later]
        exact (eval_foldOversizedNatCmp_aux P cert allowClosed hchk k0).1
          (fd.body.size + Fir.jweight []) true (cert.fn f) (cert.fn f) _ [] fd.body v (Nat.le_refl _) (ShapesRefine.refl _) hEnv .nil hfb heval
      · have hfd' : P'.fun? f = some fd := by
          change (foldOversizedNatCmp P cert allowClosed).funs.get? f = _
          rw [show (foldOversizedNatCmp P cert allowClosed).funs.get? f = _ from hFun', ite_eq_right hlt, hfd]
        change (IxCC.Sem.Result.ofOption (P'.fun? f)).bind _ = _
        rw [hfd']
        simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, Fir.callFun, hlen,
          ↓reduceIte, IxCC.Sem.later]
        exact (eval_foldOversizedNatCmp_aux P cert allowClosed hchk k0).1
          (fd.body.size + Fir.jweight []) false (cert.fn f) (cert.fn f) _ [] fd.body v (Nat.le_refl _) (ShapesRefine.refl _) hEnv .nil hfb heval
  · rw [ite_eq_right hlen] at heval; cases heval

/-- **Whole-program backward `evalCall` simulation for `foldOversizedNatCmp`** under
`IxCC.Fir.Shape.Checked P cert` and `ProgramScoped P` (zero clock shift when
`allowClosed = false`, explicit `+ closedCallFuel` clock shift when `allowClosed = true`). -/
theorem evalCall_foldOversizedNatCmp_bwd {P : Program} {cert : ShapeCert}
    (hchk : IxCC.Fir.Shape.Checked P cert)
    (hScoped : ProgramScoped P)
    {allowClosed : Bool}
    {k : Nat} {f : FunId} {vs : List Fir.Val} {v : Fir.Val}
    (hvs : IxCC.Fir.Shape.ValsOk cert IxCC.Fir.Shape.arrEnc (cert.fn f).params vs)
    (heval : Fir.evalCall (foldOversizedNatCmp P cert allowClosed) k f vs = .ok v) :
    Fir.evalCall P (k + if allowClosed then closedCallFuel else 0) f vs = .ok v := by
  let tr (fsh : FunShapes) (doFold : Bool) (c : Code) : Code :=
    if doFold then
      if allowClosed then foldOversizedNatCmpCode P fsh c
      else foldOversizedNatCmpPureCode P fsh c
    else c
  rw [Fir.evalCall_eq] at heval ⊢
  obtain ⟨fd', hfd', heval⟩ := IxCC.Fir.Proof.Shape.bind_ok heval
  have hfd' := IxCC.Fir.Proof.Shape.ofOption_ok hfd'
  have hFun' := fun?_foldl_funList P (fun fid fd0 => { fd0 with body := tr (cert.fn fid) true fd0.body }) f
  change (foldOversizedNatCmp P cert allowClosed).funs.get? f = some fd' at hfd'
  rw [show (foldOversizedNatCmp P cert allowClosed).funs.get? f = _ from hFun'] at hfd'
  by_cases hlt : f < P.size
  · rw [ite_eq_left hlt] at hfd'
    cases hfd : P.fun? f with
    | none => simp [hfd] at hfd'
    | some fd =>
      simp only [hfd, Option.map_some, Option.some.injEq] at hfd'
      subst hfd'
      obtain ⟨hfp, hfb⟩ := hchk.funs f fd hfd
      simp only [Fir.callFun] at heval
      by_cases hlen : vs.length = fd.params.length
      · rw [ite_eq_left hlen] at heval
        cases k with
        | zero => simp [IxCC.Sem.later] at heval
        | succ k0 =>
          simp only [IxCC.Sem.later] at heval
          have hEnv := IxCC.Fir.Proof.Shape.envOk_bindAll _ _ _ .leaf
            (IxCC.Fir.Proof.Shape.envOk_leaf cert IxCC.Fir.Shape.arrEnc _) hfp hvs
          have hScEnv := scopeInEnv_bindAll (ps := fd.params.map Prod.fst)
            (by simpa using hlen) (scopeInEnv_leaf .leaf)
          have hBody := (eval_foldOversizedNatCmp_aux P cert allowClosed hchk k0).2 hScoped
            (fd.body.size + Fir.jweight []) true (cert.fn f) (cert.fn f) _ _ [] fd.body v
            (Nat.le_refl _) (ShapesRefine.refl _) hEnv .nil hfb hScEnv .nil (hScoped f fd hfd) heval
          have hkEq : k0 + 1 + (if allowClosed then closedCallFuel else 0) =
              (k0 + if allowClosed then closedCallFuel else 0) + 1 := by omega
          rw [hkEq]
          simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, Fir.callFun, hlen,
            ↓reduceIte, IxCC.Sem.later]
          exact hBody
      · rw [ite_eq_right hlen] at heval; cases heval
  · rw [ite_eq_right hlt] at hfd'
    obtain ⟨hfp, hfb⟩ := hchk.funs f fd' hfd'
    simp only [Fir.callFun] at heval
    by_cases hlen : vs.length = fd'.params.length
    · rw [ite_eq_left hlen] at heval
      cases k with
      | zero => simp [IxCC.Sem.later] at heval
      | succ k0 =>
        simp only [IxCC.Sem.later] at heval
        have hEnv := IxCC.Fir.Proof.Shape.envOk_bindAll _ _ _ .leaf
          (IxCC.Fir.Proof.Shape.envOk_leaf cert IxCC.Fir.Shape.arrEnc _) hfp hvs
        have hScEnv := scopeInEnv_bindAll (ps := fd'.params.map Prod.fst)
          (by simpa using hlen) (scopeInEnv_leaf .leaf)
        have hBody := (eval_foldOversizedNatCmp_aux P cert allowClosed hchk k0).2 hScoped
          (fd'.body.size + Fir.jweight []) false (cert.fn f) (cert.fn f) _ _ [] fd'.body v
          (Nat.le_refl _) (ShapesRefine.refl _) hEnv .nil hfb hScEnv .nil (hScoped f fd' hfd') heval
        rw [hfd']
        have hkEq : k0 + 1 + (if allowClosed then closedCallFuel else 0) =
            (k0 + if allowClosed then closedCallFuel else 0) + 1 := by omega
        rw [hkEq]
        simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, Fir.callFun, hlen,
          ↓reduceIte, IxCC.Sem.later]
        exact hBody
    · rw [ite_eq_right hlen] at heval; cases heval

/-- **Whole-program forward `evalCall` simulation for `foldOversizedNatCmpPure`** (exact same
clock `k`) under `IxCC.Fir.Shape.Checked P cert`. -/
theorem evalCall_foldOversizedNatCmpPure_fwd {P : Program} {cert : ShapeCert}
    (hchk : IxCC.Fir.Shape.Checked P cert)
    {k : Nat} {f : FunId} {vs : List Fir.Val} {v : Fir.Val}
    (hvs : IxCC.Fir.Shape.ValsOk cert IxCC.Fir.Shape.arrEnc (cert.fn f).params vs)
    (heval : Fir.evalCall P k f vs = .ok v) :
    Fir.evalCall (foldOversizedNatCmpPure P cert) k f vs = .ok v :=
  evalCall_foldOversizedNatCmp_fwd hchk (allowClosed := false) hvs heval

/-- **Whole-program backward `evalCall` simulation for `foldOversizedNatCmpPure`** (exact same
clock `k`) under `IxCC.Fir.Shape.Checked P cert` and `ProgramScoped P`. -/
theorem evalCall_foldOversizedNatCmpPure_bwd {P : Program} {cert : ShapeCert}
    (hchk : IxCC.Fir.Shape.Checked P cert)
    (hScoped : ProgramScoped P)
    {k : Nat} {f : FunId} {vs : List Fir.Val} {v : Fir.Val}
    (hvs : IxCC.Fir.Shape.ValsOk cert IxCC.Fir.Shape.arrEnc (cert.fn f).params vs)
    (heval : Fir.evalCall (foldOversizedNatCmpPure P cert) k f vs = .ok v) :
    Fir.evalCall P k f vs = .ok v := by
  simpa using evalCall_foldOversizedNatCmp_bwd hchk hScoped (allowClosed := false) hvs heval

private theorem foldWord64SubArgs?_eval_iff
    {cert : ShapeCert} {enc : IxCC.Fir.Shape.ArrEnc}
    {fsh : FunShapes} {ρ : Env} {c1 c2 a : Arg} {kLit : Nat}
    (hEnv : IxCC.Fir.Shape.EnvOk cert enc fsh ρ)
    (h : foldWord64SubArgs? fsh c1 c2 = some (a, kLit)) :
    kLit < 2 ^ 64 ∧
    (∃ v, a.eval ρ = some v) →
    ∃ n c : Nat,
      n < 2 ^ 64 ∧ kLit < 2 ^ 64 ∧ c = 2 ^ 64 - kLit ∧
      a.eval ρ = some (.lit (.nat n)) ∧
      ((c1.eval ρ = some (.lit (.nat c)) ∧ c2.eval ρ = some (.lit (.nat n))) ∨
       (c1.eval ρ = some (.lit (.nat n)) ∧ c2.eval ρ = some (.lit (.nat c)))) := by
  intro ⟨_, ⟨va, hva⟩⟩
  cases c1 with
  | lit l1 =>
    cases l1 with
    | nat c =>
      unfold foldWord64SubArgs? at h; dsimp only at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨n, hn, rfl⟩ := word64Arg_eval_of_some hEnv hc.2 hva
        exact ⟨n, c, hn, by omega, by omega, hva, Or.inl ⟨rfl, hva⟩⟩
      · cases c2 with
        | lit l2 =>
          cases l2 with
          | nat c' =>
            dsimp only at h
            split at h
            · rename_i hc
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨c, c', hc.2, by omega, by omega, rfl, Or.inr ⟨rfl, rfl⟩⟩
            · cases h
          | str _ => cases h
        | var _ | erased => cases h
    | str _ =>
      cases c2 with
      | lit l2 =>
        cases l2 with
        | nat c =>
          unfold foldWord64SubArgs? at h; dsimp only at h
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨n, hn, rfl⟩ := word64Arg_eval_of_some hEnv hc.2 hva
            exact ⟨n, c, hn, by omega, by omega, hva, Or.inr ⟨hva, rfl⟩⟩
          · cases h
        | str _ => cases h
      | var _ | erased => cases h
  | var _ | erased =>
    cases c2 with
    | lit l2 =>
      cases l2 with
      | nat c =>
        unfold foldWord64SubArgs? at h; dsimp only at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨n, hn, rfl⟩ := word64Arg_eval_of_some hEnv hc.2 hva
          exact ⟨n, c, hn, by omega, by omega, hva, Or.inr ⟨hva, rfl⟩⟩
        · cases h
      | str _ => cases h
    | var _ | erased => cases h

private theorem foldWord64SubArgs?_shape_inv {fsh : FunShapes} {c1 c2 a : Arg} {kLit : Nat}
    (h : foldWord64SubArgs? fsh c1 c2 = some (a, kLit)) :
    kLit < 2 ^ 64 ∧ isWord64Arg fsh a = true ∧
    ∃ c : Nat, c = 2 ^ 64 - kLit ∧ ((c1 = .lit (.nat c) ∧ c2 = a) ∨ (c1 = a ∧ c2 = .lit (.nat c))) := by
  cases c1 with
  | lit l1 =>
    cases l1 with
    | nat c =>
      unfold foldWord64SubArgs? at h; dsimp only at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by omega, hc.2, c, by omega, Or.inl ⟨rfl, rfl⟩⟩
      · cases c2 with
        | lit l2 =>
          cases l2 with
          | nat c' =>
            dsimp only at h
            split at h
            · rename_i hc
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨by omega, by simp only [isWord64Arg, decide_eq_true_eq]; exact hc.2,
                c', by omega, Or.inr ⟨rfl, rfl⟩⟩
            · cases h
          | str _ => cases h
        | var _ | erased => cases h
    | str _ =>
      cases c2 with
      | lit l2 =>
        cases l2 with
        | nat c =>
          unfold foldWord64SubArgs? at h; dsimp only at h
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨by omega, hc.2, c, by omega, Or.inr ⟨rfl, rfl⟩⟩
          · cases h
        | str _ => cases h
      | var _ | erased => cases h
  | var _ | erased =>
    cases c2 with
    | lit l2 =>
      cases l2 with
      | nat c =>
        unfold foldWord64SubArgs? at h; dsimp only at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨by omega, hc.2, c, by omega, Or.inr ⟨rfl, rfl⟩⟩
        · cases h
      | str _ => cases h
    | var _ | erased => cases h

private theorem foldWord64VarSubStep?_shape_inv {fsh : FunShapes}
    {w m1 u y u' m2 : Nat} {b c1 c2 a : Arg} {k' : Code}
    (hStep : foldWord64VarSubStep? fsh w m1 b u c1 c2 y u' m2 k' = some a) :
    m1 = 2 ^ 64 ∧ m2 = 2 ^ 64 ∧ u' = u ∧ w ≠ u ∧ w ≠ y ∧ u ≠ y ∧
    codeReadsVar w k' = false ∧ codeReadsVar u k' = false ∧
    isWord64Arg fsh a = true ∧ isWord64Arg fsh b = true ∧
    (Shape.natLt (2 ^ 64)).le (fsh.var y) = true ∧
    argReadsVar w a = false ∧
    ((c1 = .var w ∧ c2 = a) ∨ (c2 = .var w ∧ c1 = a)) := by
  unfold foldWord64VarSubStep? at hStep
  split at hStep
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm1, hm2⟩, hu'⟩, hwu⟩, hwy⟩, huy⟩, hNoW⟩, hNoU⟩, hbW⟩, hleY⟩ := hc
    split at hStep
    · rename_i h1
      simp only [Option.some.injEq] at hStep; subst hStep
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
      exact ⟨hm1, hm2, hu', hwu, hwy, huy, hNoW, hNoU, h1.2, hbW, hleY, h1.1.2, Or.inl ⟨h1.1.1, rfl⟩⟩
    · split at hStep
      · rename_i h2
        simp only [Option.some.injEq] at hStep; subst hStep
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h2
        exact ⟨hm1, hm2, hu', hwu, hwy, huy, hNoW, hNoU, h2.2, hbW, hleY, h2.1.2, Or.inr ⟨h2.1.1, rfl⟩⟩
      · cases hStep
  · cases hStep

/-- Whole-program exact bidirectional `eval` simulation for `foldWord64` (same clock `k`,
zero scoping hypothesis needed!) under `IxCC.Fir.Shape.Checked P cert`. -/
private theorem eval_foldWord64_aux (P : Program) (cert : ShapeCert)
    (hchk : IxCC.Fir.Shape.Checked P cert) :
    let P' := foldWord64 P cert
    let tr (fsh : FunShapes) (doFold : Bool) (c : Code) : Code :=
      if doFold then foldWord64Code fsh c else c
    ∀ (k : Nat) (w : Nat) (doFold : Bool) (fsh fsc : FunShapes) (ρ : Env) (J : List Fir.JEntry)
      (c : Code) (v : Fir.Val),
      c.size + Fir.jweight J ≤ w →
      ShapesRefine cert IxCC.Fir.Shape.arrEnc fsc fsh →
      IxCC.Fir.Shape.EnvOk cert IxCC.Fir.Shape.arrEnc fsc ρ →
      JStackRefines P cert IxCC.Fir.Shape.arrEnc fsh J →
      IxCC.Fir.Shape.CodeOk P cert fsc c →
      (Fir.eval P k ρ J c = .ok v ↔
       Fir.eval P' k ρ (J.map (mapJBody (tr fsh doFold))) (tr fsh doFold c) = .ok v) := by
  intro P' tr k
  have hCtors : P'.ctors = P.ctors := rfl
  have hKnown : P'.known = P.known := rfl
  have hRhsSame : ∀ ρ r, evalRhs P' ρ r = evalRhs P ρ r :=
    fun _ _ => evalRhs_same_ctors hCtors hKnown
  have hFun' : ∀ g, P'.fun? g =
      if g < P.size then (P.fun? g).map (fun fd => { fd with body := tr (cert.fn g) true fd.body })
      else P.fun? g := by
    intro g
    exact fun?_foldl_funList P (fun fid fd => { fd with body := tr (cert.fn fid) true fd.body }) g
  have hCallValOk : ∀ (g : FunId) (m : Nat) (vs : List Fir.Val) (rv : Fir.Val),
      IxCC.Fir.Shape.ValsOk cert IxCC.Fir.Shape.arrEnc (cert.fn g).params vs →
      Fir.evalCall P m g vs = .ok rv →
      IxCC.Fir.Shape.ValOk cert IxCC.Fir.Shape.arrEnc (cert.fn g).ret rv :=
    fun g m vs rv hvs hcall =>
      IxCC.Fir.Proof.Shape.callSound hchk
        (fun _ _ _ _ _ _ hρ hc he => IxCC.Fir.Proof.Shape.evalSound hchk hρ .nil hc he) hvs hcall
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    have hCallIff : ∀ (g : FunId) (vs : List Fir.Val) (rv : Fir.Val),
        IxCC.Fir.Shape.ValsOk cert IxCC.Fir.Shape.arrEnc (cert.fn g).params vs →
        (Fir.evalCall P k g vs = .ok rv ↔ Fir.evalCall P' k g vs = .ok rv) := by
      intro g vs rv hvs
      rw [Fir.evalCall_eq, Fir.evalCall_eq, hFun' g]
      cases hgd : P.fun? g with
      | none =>
        by_cases hlt : g < P.size <;> simp [hlt, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind]
      | some gd =>
        obtain ⟨hgp, hgb⟩ := hchk.funs g gd hgd
        by_cases hlt : g < P.size
        · simp only [hlt, ↓reduceIte, Option.map_some, IxCC.Sem.Result.ofOption,
            IxCC.Sem.Result.bind_ok, Fir.callFun]
          by_cases hlen : vs.length = gd.params.length
          · rw [ite_eq_left hlen, ite_eq_left hlen]
            cases k with
            | zero => simp [IxCC.Sem.later]
            | succ k0 =>
              simp only [IxCC.Sem.later]
              have hEnvG := IxCC.Fir.Proof.Shape.envOk_bindAll _ _ _ .leaf
                (IxCC.Fir.Proof.Shape.envOk_leaf cert IxCC.Fir.Shape.arrEnc _) hgp hvs
              exact ihk k0 (Nat.lt_succ_self k0) (gd.body.size + Fir.jweight []) true
                (cert.fn g) (cert.fn g) _ [] gd.body rv (Nat.le_refl _) (ShapesRefine.refl _) hEnvG .nil hgb
          · rw [ite_eq_right hlen, ite_eq_right hlen]
        · simp only [hlt, ↓reduceIte, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, Fir.callFun]
          by_cases hlen : vs.length = gd.params.length
          · rw [ite_eq_left hlen, ite_eq_left hlen]
            cases k with
            | zero => simp [IxCC.Sem.later]
            | succ k0 =>
              simp only [IxCC.Sem.later]
              have hEnvG := IxCC.Fir.Proof.Shape.envOk_bindAll _ _ _ .leaf
                (IxCC.Fir.Proof.Shape.envOk_leaf cert IxCC.Fir.Shape.arrEnc _) hgp hvs
              exact ihk k0 (Nat.lt_succ_self k0) (gd.body.size + Fir.jweight []) false
                (cert.fn g) (cert.fn g) _ [] gd.body rv (Nat.le_refl _) (ShapesRefine.refl _) hEnvG .nil hgb
          · rw [ite_eq_right hlen, ite_eq_right hlen]
    intro w
    induction w using Nat.strongRecOn with
    | ind w ihw =>
      intro doFold fsh fsc ρ J c v hle hR hρ hJ hc
      have hStepBind : ∀ (y : Var) (r : Rhs) (k' : Code),
          k'.size + Fir.jweight J < w →
          IxCC.Fir.Shape.CodeOk P cert fsc (.bind y r k') →
          (Fir.eval P k ρ J (.bind y r k') = .ok v ↔
           Fir.eval P' k ρ (J.map (mapJBody (tr fsh doFold)))
             (.bind y (if doFold then foldWord64Rhs fsh y r else r) (tr fsh doFold k')) = .ok v) := by
        intro y r k' hlt hcb
        cases hcb with
        | bind hrhs hk' =>
          by_cases hcall : ∃ g as, r = .call g as
          · obtain ⟨g, as, rfl⟩ := hcall
            have hfoldCall : (if doFold then foldWord64Rhs fsh y (.call g as) else .call g as) =
                .call g as := by cases doFold <;> rfl
            rw [hfoldCall, Fir.eval_bindCall, Fir.eval_bindCall]
            cases hvs : evalArgs ρ as with
            | none => rfl
            | some vs =>
              simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok]
              obtain ⟨hargs, hret⟩ := IxCC.Fir.Proof.Shape.rhsOk_call_inv IxCC.Fir.Shape.arrEnc hrhs
              have hvsOk := IxCC.Fir.Proof.Shape.argsSound hρ _ _ _ hargs hvs
              constructor
              · intro h1
                obtain ⟨rv, hcal, hcont⟩ := IxCC.Fir.Proof.Shape.bind_ok h1
                have hrv := hCallValOk g k vs rv hvsOk hcal
                rw [(hCallIff g vs rv hvsOk).mp hcal]
                simp only [IxCC.Sem.Result.bind_ok]
                exact (ihw _ hlt doFold fsh fsc (ρ.insert y rv) J k' v (Nat.le_refl _) hR
                  (IxCC.Fir.Proof.Shape.envOk_insert hρ (hret rv hrv)) hJ hk').mp hcont
              · intro h2
                obtain ⟨rv, hcal', hcont'⟩ := IxCC.Fir.Proof.Shape.bind_ok h2
                have hcal := (hCallIff g vs rv hvsOk).mpr hcal'
                have hrv := hCallValOk g k vs rv hvsOk hcal
                rw [hcal]
                simp only [IxCC.Sem.Result.bind_ok]
                exact (ihw _ hlt doFold fsh fsc (ρ.insert y rv) J k' v (Nat.le_refl _) hR
                  (IxCC.Fir.Proof.Shape.envOk_insert hρ (hret rv hrv)) hJ hk').mpr hcont'
          · have hNotCall : ∀ g as, (if doFold then foldWord64Rhs fsh y r else r) ≠ .call g as := by
              intro g as
              cases doFold with
              | false => exact fun hEq => hcall ⟨g, as, hEq⟩
              | true => exact foldWord64Rhs_ne_call (fun g0 as0 h => hcall ⟨g0, as0, h⟩) g as
            rw [Fir.eval_bindRhs P k ρ J y r k' (fun g as h => hcall ⟨g, as, h⟩),
              Fir.eval_bindRhs P' k ρ _ y _ _ hNotCall, hRhsSame]
            constructor
            · intro h1
              obtain ⟨rv, hr, hcont⟩ := IxCC.Fir.Proof.Shape.bind_ok h1
              have hrv := IxCC.Fir.Proof.Shape.rhsSound hchk.wf hρ hrhs hr
              have hr' : evalRhs P ρ (if doFold then foldWord64Rhs fsh y r else r) = .ok rv := by
                cases doFold with
                | false => exact hr
                | true => exact (evalRhs_foldWord64Rhs_iff (hR.envOk hρ)).mpr hr
              rw [hr']; simp only [IxCC.Sem.Result.bind_ok]
              exact (ihw _ hlt doFold fsh fsc (ρ.insert y rv) J k' v (Nat.le_refl _) hR
                (IxCC.Fir.Proof.Shape.envOk_insert hρ hrv) hJ hk').mp hcont
            · intro h2
              obtain ⟨rv, hr', hcont'⟩ := IxCC.Fir.Proof.Shape.bind_ok h2
              have hr : evalRhs P ρ r = .ok rv := by
                cases doFold with
                | false => exact hr'
                | true => exact (evalRhs_foldWord64Rhs_iff (hR.envOk hρ)).mp hr'
              have hrv := IxCC.Fir.Proof.Shape.rhsSound hchk.wf hρ hrhs hr
              rw [hr]; simp only [IxCC.Sem.Result.bind_ok]
              exact (ihw _ hlt doFold fsh fsc (ρ.insert y rv) J k' v (Nat.le_refl _) hR
                (IxCC.Fir.Proof.Shape.envOk_insert hρ hrv) hJ hk').mpr hcont'
        | @caseNatBound _ _ op args fact alts d hfact hne hboolNe hrhs halts hd =>
          have hcall : ∀ g as, Rhs.prim op args ≠ .call g as := fun _ _ h => by cases h
          have hNotCall : ∀ g as, (if doFold then foldWord64Rhs fsh y (.prim op args)
              else .prim op args) ≠ .call g as := by
            cases doFold with
            | false => exact hcall
            | true => exact foldWord64Rhs_ne_call hcall
          rw [Fir.eval_bindRhs P k ρ J y _ _ hcall, Fir.eval_bindRhs P' k ρ _ y _ _ hNotCall, hRhsSame]
          have hrEq : ∀ rv, evalRhs P ρ (.prim op args) = .ok rv →
              evalRhs P ρ (if doFold then foldWord64Rhs fsh y (.prim op args) else .prim op args) =
                .ok rv := by
            intro rv hr
            cases doFold with
            | false => exact hr
            | true => exact (evalRhs_foldWord64Rhs_iff (hR.envOk hρ)).mpr hr
          have hrEq' : ∀ rv, evalRhs P ρ (if doFold then foldWord64Rhs fsh y (.prim op args)
              else .prim op args) = .ok rv → evalRhs P ρ (.prim op args) = .ok rv := by
            intro rv hr'
            cases doFold with
            | false => exact hr'
            | true => exact (evalRhs_foldWord64Rhs_iff (hR.envOk hρ)).mp hr'
          have hCase : ∀ rv, evalRhs P ρ (.prim op args) = .ok rv →
              (Fir.eval P k (ρ.insert y rv) J (.case y alts d) = .ok v ↔
               Fir.eval P' k (ρ.insert y rv) (J.map (mapJBody (tr fsh doFold)))
                 (tr fsh doFold (.case y alts d)) = .ok v) := by
            intro rv hr
            have hρ1 := IxCC.Fir.Proof.Shape.envOk_insert hρ
              (IxCC.Fir.Proof.Shape.rhsSound hchk.wf hρ hrhs hr)
            have htrCase : tr fsh doFold (.case y alts d) =
                .case y (if doFold then foldWord64Alts fsh alts else alts)
                  (if doFold then foldWord64Opt fsh d else d) := by
              cases doFold <;> simp [tr, foldWord64Code]
            rw [htrCase]
            refine eval_case_rel hKnown (fun r' r => (r = .ok v ↔ r' = .ok v)) Iff.rfl (tr fsh doFold)
              (fun as => if doFold then foldWord64Alts fsh as else as)
              (fun o => if doFold then foldWord64Opt fsh o else o)
              (by cases doFold <;> simp [foldWord64Alts])
              (fun _ _ _ => by cases doFold <;> simp [tr, foldWord64Alts])
              (by cases doFold <;> simp [foldWord64Opt])
              (fun _ => by cases doFold <;> simp [tr, foldWord64Opt])
              y alts d ?_ ?_
            · intro vx key flds bb hx hct hmem
              rw [IxCC.Src.NatMap.get?_insert_self] at hx
              cases hx
              obtain ⟨fsc', hR', hEnv', hb'⟩ :=
                caseNatBound_arm hR hρ1 hfact hne hboolNe hr hct halts hmem
              have hmemSz := altsSize_mem_le hmem
              have hltB : bb.size + Fir.jweight J < w := by simp only [Code.size] at hlt; omega
              exact ihw _ hltB doFold fsh fsc' _ J bb v (Nat.le_refl _) hR' hEnv' hJ hb'
            · intro dc hdc
              subst hdc
              cases hd with
              | present hdc =>
                have hltD : dc.size + Fir.jweight J < w := by
                  simp only [Code.size, Code.optSize] at hlt; omega
                exact ihw _ hltD doFold fsh fsc _ J dc v (Nat.le_refl _) hR hρ1 hJ hdc
          constructor
          · intro h1
            obtain ⟨rv, hr, hcont⟩ := IxCC.Fir.Proof.Shape.bind_ok h1
            rw [hrEq rv hr]
            simp only [IxCC.Sem.Result.bind_ok]
            exact (hCase rv hr).mp hcont
          · intro h2
            obtain ⟨rv, hr', hcont'⟩ := IxCC.Fir.Proof.Shape.bind_ok h2
            have hr := hrEq' rv hr'
            rw [hr]
            simp only [IxCC.Sem.Result.bind_ok]
            exact (hCase rv hr).mpr hcont'
      cases c with
      | trap =>
        have htr : tr fsh doFold .trap = .trap := by cases doFold <;> simp [tr, foldWord64Code]
        rw [htr, Fir.eval_trap, Fir.eval_trap]
      | ret a =>
        have htr : tr fsh doFold (.ret a) = .ret a := by cases doFold <;> simp [tr, foldWord64Code]
        rw [htr, Fir.eval_ret, Fir.eval_ret]
      | tcall g as =>
        have htr : tr fsh doFold (.tcall g as) = .tcall g as := by cases doFold <;> simp [tr, foldWord64Code]
        rw [htr, Fir.eval_tcall, Fir.eval_tcall]
        cases hc with
        | tcall hargs _ =>
          cases hvs : evalArgs ρ as with
          | none => rfl
          | some vs =>
            simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok]
            exact hCallIff g vs v (IxCC.Fir.Proof.Shape.argsSound hρ _ _ _ hargs hvs)
      | jp j ps isRec b k' =>
        have htr : tr fsh doFold (.jp j ps isRec b k') =
            .jp j ps isRec (tr fsh doFold b) (tr fsh doFold k') := by
          cases doFold <;> simp [tr, foldWord64Code]
        rw [htr, Fir.eval_jp, Fir.eval_jp]
        cases hc with
        | jp hps hb hk' =>
          have hlt : k'.size + Fir.jweight
              ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := isRec } :: J) < w := by
            simp only [Code.size, Fir.jweight, Fir.JEntry.weight, Bool.false_eq_true, ↓reduceIte] at hle ⊢
            omega
          exact ihw _ hlt doFold fsh fsc ρ
            ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := isRec } :: J)
            k' v (Nat.le_refl _) hR hρ (.cons hR hρ hps hb hJ) hk'
      | jmp j as =>
        have htr : tr fsh doFold (.jmp j as) = .jmp j as := by cases doFold <;> simp [tr, foldWord64Code]
        rw [htr, Fir.eval_jmp, Fir.eval_jmp, lookupJ_mapJBody]
        cases hc with
        | jmp hargs =>
          cases hlu : Fir.lookupJ j J with
          | none => rfl
          | some pair =>
            rcases pair with ⟨e, rest⟩
            simp only [Option.map_some, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok]
            cases hvs : evalArgs ρ as with
            | none => rfl
            | some vs =>
              simp only [IxCC.Sem.Result.bind_ok, Fir.jumpTo]
              obtain ⟨fsE, hRE, hid, henv, hparams, hbody, hrest⟩ := JStackRefines.lookupJ hJ hlu
              have hρ' := IxCC.Fir.Proof.Shape.envOk_bindAll _ _ _ e.env henv hparams
                (by rw [hRE.join j, ← hR.join j]; exact IxCC.Fir.Proof.Shape.argsSound hρ _ _ _ hargs hvs)
              have hJ' : JStackRefines P cert IxCC.Fir.Shape.arrEnc fsh (e.after rest) := by
                unfold Fir.JEntry.after
                split
                · exact .cons hRE henv (by rw [hid]; exact hparams) hbody hrest
                · exact hrest
              by_cases hlen : vs.length = e.params.length
              · have hlenM : vs.length = (mapJBody (tr fsh doFold) e).params.length := hlen
                rw [ite_eq_left hlen, ite_eq_left hlenM, after_mapJBody]
                have hchM : (mapJBody (tr fsh doFold) e).charged = e.charged := rfl
                rw [hchM]
                by_cases hch : e.charged = true
                · rw [ite_eq_left hch, ite_eq_left hch]
                  cases k with
                  | zero => simp [IxCC.Sem.later]
                  | succ k0 =>
                    simp only [IxCC.Sem.later]
                    exact ihk k0 (Nat.lt_succ_self k0) _ doFold fsh fsE _ _ e.body v
                      (Nat.le_refl _) hRE hρ' hJ' hbody
                · rw [ite_eq_right hch, ite_eq_right hch]
                  have hchf : e.charged = false := Bool.eq_false_iff.2 hch
                  have hw := Fir.lookupJ_weight j hlu
                  have hafter := Fir.JEntry.jweight_after e rest
                  have hlt : e.body.size + Fir.jweight (e.after rest) < w := by
                    simp only [Code.size, Fir.JEntry.weight, hchf, Bool.false_eq_true, ↓reduceIte] at hle hw
                    omega
                  exact ihw _ hlt doFold fsh fsE _ _ e.body v (Nat.le_refl _) hRE hρ' hJ' hbody
              · have hlenM : vs.length ≠ (mapJBody (tr fsh doFold) e).params.length := hlen
                rw [ite_eq_right hlen, ite_eq_right hlenM]
      | case x alts d =>
        have htrCase : tr fsh doFold (.case x alts d) =
            .case x (if doFold then foldWord64Alts fsh alts else alts)
              (if doFold then foldWord64Opt fsh d else d) := by
          cases doFold <;> simp [tr, foldWord64Code]
        rw [htrCase, Fir.eval_case, Fir.eval_case, hKnown]
        cases hgx : ρ.get? x with
        | none => rfl
        | some vx =>
          simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok]
          cases hasc : vx.asCtor P.known with
          | none => rfl
          | some pair =>
            simp only []
            cases hc with
            | case halts hd =>
              have hwalk : ∀ (as' : List Alt),
                  IxCC.Fir.Shape.AltsOk P cert fsc as' →
                  Code.altsSize as' + Code.optSize d + 2 + Fir.jweight J ≤ w →
                  (Fir.evalAlts P k ρ J pair.1 as' d = .ok v ↔
                   Fir.evalAlts P' k ρ (J.map (mapJBody (tr fsh doFold))) pair.1
                     (if doFold then foldWord64Alts fsh as' else as')
                     (if doFold then foldWord64Opt fsh d else d) = .ok v) := by
                intro as'
                induction as' with
                | nil =>
                  intro _ hsz
                  have hnil : (if doFold then foldWord64Alts fsh [] else []) = [] := by
                    cases doFold <;> simp [foldWord64Alts]
                  rw [hnil, Fir.evalAlts_nil, Fir.evalAlts_nil]
                  cases d with
                  | none =>
                    have hnone : (if doFold then foldWord64Opt fsh none else none) = none := by
                      cases doFold <;> simp [foldWord64Opt]
                    rw [hnone]
                  | some dc =>
                    cases hd with
                    | present hdc =>
                      have hopt : (if doFold then foldWord64Opt fsh (some dc) else some dc) =
                          some (tr fsh doFold dc) := by
                        cases doFold <;> simp [tr, foldWord64Opt]
                      rw [hopt]
                      have hlt : dc.size + Fir.jweight J < w := by
                        simp only [Code.altsSize, Code.optSize] at hsz; omega
                      exact ihw _ hlt doFold fsh fsc ρ J dc v (Nat.le_refl _) hR hρ hJ hdc
                | cons a rest ihA =>
                  intro hca hsz
                  cases a with
                  | mk akey abody =>
                    cases hca with
                    | cons hb hr =>
                      have hcons : (if doFold then foldWord64Alts fsh (.mk akey abody :: rest) else .mk akey abody :: rest) =
                          .mk akey (tr fsh doFold abody) ::
                            (if doFold then foldWord64Alts fsh rest else rest) := by
                        cases doFold <;> simp [tr, foldWord64Alts]
                      rw [hcons, Fir.evalAlts_cons, Fir.evalAlts_cons]
                      by_cases hkey : akey = pair.1
                      · rw [ite_eq_left hkey, ite_eq_left hkey]
                        have hlt : abody.size + Fir.jweight J < w := by
                          simp only [Code.altsSize] at hsz; omega
                        exact ihw _ hlt doFold fsh fsc ρ J abody v (Nat.le_refl _) hR hρ hJ hb
                      · rw [ite_eq_right hkey, ite_eq_right hkey]
                        exact ihA hr (by simp only [Code.altsSize] at hsz ⊢; omega)
              exact hwalk alts halts (by simpa only [Code.size] using hle)
      | bind y0 r0 k0 =>
        have hltK0 : k0.size + Fir.jweight J < w := by simp only [Code.size] at hle; omega
        cases doFold with
        | false => exact hStepBind y0 r0 k0 hltK0 hc
        | true =>
          -- Helper for the 2-step `foldWord64SubStep?` reduction
          have hSubStepCase : ∀ (u y u' m : Nat) (c1 c2 : Arg) (k' : Code),
              k'.size + Fir.jweight J < w →
              IxCC.Fir.Shape.CodeOk P cert fsc
                (.bind u (.prim .natAdd [c1, c2]) (.bind y (.prim .natMod [.var u', .lit (.nat m)]) k')) →
              ∀ a kLit, foldWord64SubStep? fsh u c1 c2 y u' m k' = some (a, kLit) →
              (Fir.eval P k ρ J
                (.bind u (.prim .natAdd [c1, c2]) (.bind y (.prim .natMod [.var u', .lit (.nat m)]) k')) = .ok v ↔
               Fir.eval P' k ρ (J.map (mapJBody (tr fsh true)))
                (.bind y (.prim (.word .w64 .sub) [a, .lit (.nat kLit)]) (foldWord64Code fsh k')) = .ok v) := by
            intro u y u' m c1 c2 k' hltK' hcSub a kLit hStep
            unfold foldWord64SubStep? at hStep
            split at hStep
            · rename_i hcond
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hcond
              obtain ⟨⟨⟨⟨hm, hu'⟩, _⟩, hNoU⟩, _⟩ := hcond
              subst hm
              rcases hu' with rfl
              obtain ⟨hkLt, haW, c, hck, hPair⟩ := foldWord64SubArgs?_shape_inv hStep
              cases hcSub with
              | bind hrhsU hk1 =>
                cases hk1 with
                | bind hrhsY hk'Ok =>
                  rw [Fir.eval_bindRhs P' k ρ _ y _ _ (by intro _ _ h; cases h), hRhsSame]
                  rw [Fir.eval_bindRhs P k ρ J u' _ _ (by intro _ _ h; cases h)]
                  cases ha : a.eval ρ with
                  | none =>
                    have hAddNone : evalRhs P ρ (.prim .natAdd [c1, c2]) = .stuck := by
                      rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · have hlit : (Arg.lit (.nat c)).eval ρ = some (.lit (.nat c)) := rfl
                        simp [evalRhs, evalArgs, hlit, ha]
                      · simp [evalRhs, evalArgs, ha]
                    have hSubNone : evalRhs P ρ (.prim (.word .w64 .sub) [a, .lit (.nat kLit)]) = .stuck := by
                      simp [evalRhs, evalArgs, ha]
                    rw [hAddNone, hSubNone]; rfl
                  | some va =>
                    obtain ⟨n, hn, rfl⟩ := word64Arg_eval_of_some (hR.envOk hρ) haW ha
                    have hAddEval : evalRhs P ρ (.prim .natAdd [c1, c2]) = .ok (.lit (.nat (c + n))) := by
                      have hlit : (Arg.lit (.nat c)).eval ρ = some (.lit (.nat c)) := rfl
                      rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · have hsem : IxCC.Lam.Prim.sem .natAdd [c, n] = some (IxCC.Src.PrimResult.nat (c + n)) := rfl
                        simp only [evalRhs, evalArgs, hlit, ha, primResult, Fir.natArgs, Option.map_some, hsem]
                      · have hsem : IxCC.Lam.Prim.sem .natAdd [n, c] = some (IxCC.Src.PrimResult.nat (c + n)) := by
                          show some (IxCC.Src.PrimResult.nat (n + c)) = some (IxCC.Src.PrimResult.nat (c + n))
                          rw [Nat.add_comm]
                        simp only [evalRhs, evalArgs, hlit, ha, primResult, Fir.natArgs, Option.map_some, hsem]
                    set ρ1 : Env := ρ.insert u' (.lit (.nat (c + n)))
                    have hModEval : evalRhs P ρ1 (.prim .natMod [.var u', .lit (.nat (2 ^ 64))]) =
                        .ok (.lit (.nat ((c + n) % 2 ^ 64))) := by
                      have hu : (Arg.var u').eval ρ1 = some (.lit (.nat (c + n))) := by
                        simp [Arg.eval, ρ1, IxCC.Src.NatMap.get?_insert_self]
                      have hlit : (Arg.lit (.nat (2 ^ 64))).eval ρ1 = some (.lit (.nat (2 ^ 64))) := rfl
                      have hsem : IxCC.Lam.Prim.sem .natMod [c + n, 2 ^ 64] =
                          some (IxCC.Src.PrimResult.nat ((c + n) % 2 ^ 64)) := rfl
                      simp only [evalRhs, evalArgs, hu, hlit, primResult, Fir.natArgs, Option.map_some, hsem]
                    have hSubEval : evalRhs P ρ (.prim (.word .w64 .sub) [a, .lit (.nat kLit)]) =
                        .ok (.lit (.nat ((c + n) % 2 ^ 64))) := by
                      have hlit : (Arg.lit (.nat kLit)).eval ρ = some (.lit (.nat kLit)) := rfl
                      have hsem : IxCC.Lam.Prim.sem (.word .w64 .sub) [n, kLit] =
                          some (IxCC.Src.PrimResult.nat ((c + n) % 2 ^ 64)) := by
                        have h1 : decide (n < 2 ^ 64) = true := decide_eq_true hn
                        have h2 : decide (kLit < 2 ^ 64) = true := decide_eq_true hkLt
                        show (if false then none
                              else if decide (n < 2 ^ 64) && decide (kLit < 2 ^ 64) then
                                some (IxCC.Src.PrimResult.nat ((2 ^ 64 - kLit + n) % 2 ^ 64))
                              else none) = some (IxCC.Src.PrimResult.nat ((c + n) % 2 ^ 64))
                        rw [h1, h2, ← hck]; rfl
                      simp only [evalRhs, evalArgs, ha, hlit, primResult, Fir.natArgs, Option.map_some, hsem]
                    rw [hAddEval, hSubEval]
                    simp only [IxCC.Sem.Result.bind_ok]
                    rw [Fir.eval_bindRhs P k ρ1 J y _ k' (by intro _ _ h; cases h), hModEval]
                    simp only [IxCC.Sem.Result.bind_ok]
                    set val : Fir.Val := .lit (.nat ((c + n) % 2 ^ 64))
                    have hDropU : Fir.eval P k (ρ1.insert y val) J k' = Fir.eval P k (ρ.insert y val) J k' := by
                      apply eval_congr_unused _ hNoU
                      intro z hzu
                      by_cases hzy : z = y
                      · subst hzy; simp [IxCC.Src.NatMap.get?_insert_self]
                      · rw [IxCC.Src.NatMap.get?_insert_ne _ _ hzy,
                          IxCC.Src.NatMap.get?_insert_ne _ _ hzy,
                          IxCC.Src.NatMap.get?_insert_ne _ _ hzu]
                    rw [hDropU]
                    have hρ1C := IxCC.Fir.Proof.Shape.envOk_insert hρ
                      (IxCC.Fir.Proof.Shape.rhsSound hchk.wf hρ hrhsU hAddEval)
                    have hValOk := IxCC.Fir.Proof.Shape.rhsSound hchk.wf hρ1C hrhsY hModEval
                    exact ihw _ hltK' true fsh fsc (ρ.insert y val) J k' v (Nat.le_refl _) hR
                      (IxCC.Fir.Proof.Shape.envOk_insert hρ hValOk) hJ hk'Ok
                | caseNatBound hfact => simp [IxCC.Fir.Shape.natBoundOfPrim] at hfact
            · cases hStep
          -- Helper for the 3-step `foldWord64VarSubStep?` reduction (both `.natMod` and `.ofNat`)
          have hVarSubStepCase : ∀ (wV m1 u y u' m2 : Nat) (b c1 c2 : Arg) (k' : Code) (useOfNat : Bool),
              k'.size + Fir.jweight J < w →
              IxCC.Fir.Shape.CodeOk P cert fsc
                (.bind wV (.prim .natSub [.lit (.nat m1), b])
                  (.bind u (.prim .natAdd [c1, c2])
                    (.bind y (if useOfNat then .prim (.word .w64 .ofNat) [.var u']
                              else .prim .natMod [.var u', .lit (.nat m2)]) k'))) →
              ∀ a, foldWord64VarSubStep? fsh wV m1 b u c1 c2 y u' (if useOfNat then 2 ^ 64 else m2) k' = some a →
              (Fir.eval P k ρ J
                (.bind wV (.prim .natSub [.lit (.nat m1), b])
                  (.bind u (.prim .natAdd [c1, c2])
                    (.bind y (if useOfNat then .prim (.word .w64 .ofNat) [.var u']
                              else .prim .natMod [.var u', .lit (.nat m2)]) k'))) = .ok v ↔
               Fir.eval P' k ρ (J.map (mapJBody (tr fsh true)))
                (.bind y (.prim (.word .w64 .sub) [a, b]) (foldWord64Code fsh k')) = .ok v) := by
            intro wV m1 u y u' m2 b c1 c2 k' useOfNat hltK' hcVar a hStep
            obtain ⟨rfl, hm2, rfl, hwu, hwy, huy, hNoW, hNoU, haW, hbW, _, hNoA, hOrder⟩ :=
              foldWord64VarSubStep?_shape_inv hStep
            cases hcVar with
            | bind hrhsW hk1 =>
              cases hk1 with
              | bind hrhsU hk2 =>
                generalize hr3 : (if useOfNat then Rhs.prim (.word .w64 .ofNat) [.var u']
                  else .prim .natMod [.var u', .lit (.nat m2)]) = r3 at hk2
                cases hk2 with
                | caseNatBound hfact =>
                  cases useOfNat <;> simp only [Bool.false_eq_true, ↓reduceIte, Rhs.prim.injEq] at hr3 <;>
                    obtain ⟨rfl, rfl⟩ := hr3 <;> simp [IxCC.Fir.Shape.natBoundOfPrim] at hfact
                | bind hrhsY hk'Ok =>
                  subst hr3
                  rw [Fir.eval_bindRhs P' k ρ _ y _ _ (by intro _ _ h; cases h), hRhsSame]
                  rw [Fir.eval_bindRhs P k ρ J wV _ _ (by intro _ _ h; cases h)]
                  cases hb : b.eval ρ with
                  | none =>
                    have hSub264None : evalRhs P ρ (.prim .natSub [.lit (.nat (2 ^ 64)), b]) = .stuck := by
                      simp [evalRhs, evalArgs, hb]
                    have hWSubNone : evalRhs P ρ (.prim (.word .w64 .sub) [a, b]) = .stuck := by
                      cases ha : a.eval ρ <;> simp [evalRhs, evalArgs, ha, hb]
                    rw [hSub264None, hWSubNone]; rfl
                  | some vb =>
                    obtain ⟨nb, hnb, rfl⟩ := word64Arg_eval_of_some (hR.envOk hρ) hbW hb
                    have hSub264 : evalRhs P ρ (.prim .natSub [.lit (.nat (2 ^ 64)), b]) =
                        .ok (.lit (.nat (2 ^ 64 - nb))) := by
                      have hlit : (Arg.lit (.nat (2 ^ 64))).eval ρ = some (.lit (.nat (2 ^ 64))) := rfl
                      have hsem : IxCC.Lam.Prim.sem .natSub [2 ^ 64, nb] =
                          some (IxCC.Src.PrimResult.nat (2 ^ 64 - nb)) := rfl
                      simp only [evalRhs, evalArgs, hlit, hb, primResult, Fir.natArgs, Option.map_some, hsem]
                    rw [hSub264]
                    simp only [IxCC.Sem.Result.bind_ok]
                    set ρ1 : Env := ρ.insert wV (.lit (.nat (2 ^ 64 - nb)))
                    have hwEval : (Arg.var wV).eval ρ1 = some (.lit (.nat (2 ^ 64 - nb))) := by
                      simp [Arg.eval, ρ1, IxCC.Src.NatMap.get?_insert_self]
                    rw [Fir.eval_bindRhs P k ρ1 J u' _ _ (by intro _ _ h; cases h)]
                    have haEq1 : a.eval ρ1 = a.eval ρ :=
                      arg_eval_congr (fun z hne => IxCC.Src.NatMap.get?_insert_ne _ _ hne) hNoA
                    cases ha : a.eval ρ with
                    | none =>
                      have ha1 : a.eval ρ1 = none := haEq1.trans ha
                      have hAddNone : evalRhs P ρ1 (.prim .natAdd [c1, c2]) = .stuck := by
                        rcases hOrder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [evalRhs, evalArgs, hwEval, ha1]
                      have hWSubNone : evalRhs P ρ (.prim (.word .w64 .sub) [a, b]) = .stuck := by
                        simp [evalRhs, evalArgs, ha]
                      rw [hAddNone, hWSubNone]; rfl
                    | some va =>
                      obtain ⟨na, hna, rfl⟩ := word64Arg_eval_of_some (hR.envOk hρ) haW ha
                      have ha1 : a.eval ρ1 = some (.lit (.nat na)) := haEq1.trans ha
                      have hAddEval : evalRhs P ρ1 (.prim .natAdd [c1, c2]) =
                          .ok (.lit (.nat (2 ^ 64 - nb + na))) := by
                        rcases hOrder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · have hsem : IxCC.Lam.Prim.sem .natAdd [2 ^ 64 - nb, na] =
                              some (IxCC.Src.PrimResult.nat (2 ^ 64 - nb + na)) := rfl
                          simp only [evalRhs, evalArgs, hwEval, ha1, primResult, Fir.natArgs, Option.map_some, hsem]
                        · have hsem : IxCC.Lam.Prim.sem .natAdd [na, 2 ^ 64 - nb] =
                              some (IxCC.Src.PrimResult.nat (2 ^ 64 - nb + na)) := by
                            show some (IxCC.Src.PrimResult.nat (na + (2 ^ 64 - nb))) =
                              some (IxCC.Src.PrimResult.nat (2 ^ 64 - nb + na))
                            rw [Nat.add_comm]
                          simp only [evalRhs, evalArgs, ha1, hwEval, primResult, Fir.natArgs, Option.map_some, hsem]
                      set ρ2 : Env := ρ1.insert u' (.lit (.nat (2 ^ 64 - nb + na)))
                      set val : Fir.Val := .lit (.nat ((2 ^ 64 - nb + na) % 2 ^ 64))
                      have hThirdEval : evalRhs P ρ2
                          (if useOfNat then .prim (.word .w64 .ofNat) [.var u']
                           else .prim .natMod [.var u', .lit (.nat m2)]) = .ok val := by
                        have hu : (Arg.var u').eval ρ2 = some (.lit (.nat (2 ^ 64 - nb + na))) := by
                          simp [Arg.eval, ρ2, IxCC.Src.NatMap.get?_insert_self]
                        cases useOfNat with
                        | true =>
                          simp only [↓reduceIte]
                          have hsem : IxCC.Lam.Prim.sem (.word .w64 .ofNat) [2 ^ 64 - nb + na] =
                              some (IxCC.Src.PrimResult.nat ((2 ^ 64 - nb + na) % 2 ^ 64)) := rfl
                          simp only [evalRhs, evalArgs, hu, primResult, Fir.natArgs, Option.map_some, hsem, val]
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte] at hm2 ⊢
                          subst hm2
                          have hlit : (Arg.lit (.nat (2 ^ 64))).eval ρ2 = some (.lit (.nat (2 ^ 64))) := rfl
                          have hsem : IxCC.Lam.Prim.sem .natMod [2 ^ 64 - nb + na, 2 ^ 64] =
                              some (IxCC.Src.PrimResult.nat ((2 ^ 64 - nb + na) % 2 ^ 64)) := rfl
                          simp only [evalRhs, evalArgs, hu, hlit, primResult, Fir.natArgs, Option.map_some, hsem, val]
                      have hWSubEval : evalRhs P ρ (.prim (.word .w64 .sub) [a, b]) = .ok val := by
                        have hsem : IxCC.Lam.Prim.sem (.word .w64 .sub) [na, nb] =
                            some (IxCC.Src.PrimResult.nat ((2 ^ 64 - nb + na) % 2 ^ 64)) := by
                          have h1 : decide (na < 2 ^ 64) = true := decide_eq_true hna
                          have h2 : decide (nb < 2 ^ 64) = true := decide_eq_true hnb
                          show (if false then none
                                else if decide (na < 2 ^ 64) && decide (nb < 2 ^ 64) then
                                  some (IxCC.Src.PrimResult.nat ((2 ^ 64 - nb + na) % 2 ^ 64))
                                else none) = some (IxCC.Src.PrimResult.nat ((2 ^ 64 - nb + na) % 2 ^ 64))
                          rw [h1, h2]; rfl
                        simp only [evalRhs, evalArgs, ha, hb, primResult, Fir.natArgs, Option.map_some, hsem, val]
                      rw [hAddEval, hWSubEval]
                      simp only [IxCC.Sem.Result.bind_ok]
                      rw [Fir.eval_bindRhs P k ρ2 J y _ k' (by cases useOfNat <;> (intro _ _ h; cases h)),
                        hThirdEval]
                      simp only [IxCC.Sem.Result.bind_ok]
                      have hDropWU : Fir.eval P k (ρ2.insert y val) J k' = Fir.eval P k (ρ.insert y val) J k' := by
                        trans Fir.eval P k (ρ1.insert y val) J k'
                        · apply eval_congr_unused _ hNoU
                          intro z hzu
                          by_cases hzy : z = y
                          · subst hzy; simp [IxCC.Src.NatMap.get?_insert_self]
                          · rw [IxCC.Src.NatMap.get?_insert_ne _ _ hzy,
                              IxCC.Src.NatMap.get?_insert_ne _ _ hzy,
                              IxCC.Src.NatMap.get?_insert_ne _ _ hzu]
                        · apply eval_congr_unused _ hNoW
                          intro z hzw
                          by_cases hzy : z = y
                          · subst hzy; simp [IxCC.Src.NatMap.get?_insert_self]
                          · rw [IxCC.Src.NatMap.get?_insert_ne _ _ hzy,
                              IxCC.Src.NatMap.get?_insert_ne _ _ hzy,
                              IxCC.Src.NatMap.get?_insert_ne _ _ hzw]
                      rw [hDropWU]
                      have hρ1C := IxCC.Fir.Proof.Shape.envOk_insert hρ
                        (IxCC.Fir.Proof.Shape.rhsSound hchk.wf hρ hrhsW hSub264)
                      have hρ2C := IxCC.Fir.Proof.Shape.envOk_insert hρ1C
                        (IxCC.Fir.Proof.Shape.rhsSound hchk.wf hρ1C hrhsU hAddEval)
                      have hValOk := IxCC.Fir.Proof.Shape.rhsSound hchk.wf hρ2C hrhsY hThirdEval
                      exact ihw _ hltK' true fsh fsc (ρ.insert y val) J k' v (Nat.le_refl _) hR
                        (IxCC.Fir.Proof.Shape.envOk_insert hρ hValOk) hJ hk'Ok
          -- Helper for the `foldWord64SubStep? = none` branch (steps `u` then `y` then `k'`)
          have hSubNoneCase : ∀ (u y u' m : Nat) (c1 c2 : Arg) (k' : Code),
              k'.size + Fir.jweight J < w →
              IxCC.Fir.Shape.CodeOk P cert fsc
                (.bind u (.prim .natAdd [c1, c2]) (.bind y (.prim .natMod [.var u', .lit (.nat m)]) k')) →
              (Fir.eval P k ρ J
                (.bind u (.prim .natAdd [c1, c2]) (.bind y (.prim .natMod [.var u', .lit (.nat m)]) k')) = .ok v ↔
               Fir.eval P' k ρ (J.map (mapJBody (tr fsh true)))
                (.bind u (.prim .natAdd [c1, c2])
                  (.bind y (foldWord64Rhs fsh y (.prim .natMod [.var u', .lit (.nat m)]))
                    (foldWord64Code fsh k'))) = .ok v) := by
            intro u y u' m c1 c2 k' hltK' hcSub
            cases hcSub with
            | bind hrhsU hk1 =>
              cases hk1 with
              | bind hrhsY hk'Ok =>
                rw [Fir.eval_bindRhs P k ρ J u _ _ (by intro _ _ h; cases h),
                  Fir.eval_bindRhs P' k ρ _ u _ _ (by intro _ _ h; cases h), hRhsSame]
                cases hAdd : evalRhs P ρ (.prim .natAdd [c1, c2]) with
                | timeout | resource _ | trap | stuck => rfl
                | ok vu =>
                  simp only [IxCC.Sem.Result.bind_ok]
                  have hρ1 := IxCC.Fir.Proof.Shape.envOk_insert hρ
                    (IxCC.Fir.Proof.Shape.rhsSound hchk.wf hρ hrhsU hAdd)
                  have hNotCallY : ∀ g0 as0, foldWord64Rhs fsh y (.prim .natMod [.var u', .lit (.nat m)]) ≠ .call g0 as0 :=
                    foldWord64Rhs_ne_call (by intro _ _ h; cases h)
                  rw [Fir.eval_bindRhs P k (ρ.insert u vu) J y _ k' (by intro _ _ h; cases h),
                    Fir.eval_bindRhs P' k (ρ.insert u vu) _ y _ _ hNotCallY, hRhsSame]
                  constructor
                  · intro h1
                    obtain ⟨vy, hy, hcont⟩ := IxCC.Fir.Proof.Shape.bind_ok h1
                    have hvy := IxCC.Fir.Proof.Shape.rhsSound hchk.wf hρ1 hrhsY hy
                    rw [(evalRhs_foldWord64Rhs_iff (hR.envOk hρ1)).mpr hy]
                    simp only [IxCC.Sem.Result.bind_ok]
                    exact (ihw _ hltK' true fsh fsc ((ρ.insert u vu).insert y vy) J k' v (Nat.le_refl _) hR
                      (IxCC.Fir.Proof.Shape.envOk_insert hρ1 hvy) hJ hk'Ok).mp hcont
                  · intro h2
                    obtain ⟨vy, hy', hcont'⟩ := IxCC.Fir.Proof.Shape.bind_ok h2
                    have hy := (evalRhs_foldWord64Rhs_iff (hR.envOk hρ1)).mp hy'
                    have hvy := IxCC.Fir.Proof.Shape.rhsSound hchk.wf hρ1 hrhsY hy
                    rw [hy]
                    simp only [IxCC.Sem.Result.bind_ok]
                    exact (ihw _ hltK' true fsh fsc ((ρ.insert u vu).insert y vy) J k' v (Nat.le_refl _) hR
                      (IxCC.Fir.Proof.Shape.envOk_insert hρ1 hvy) hJ hk'Ok).mpr hcont'
              | caseNatBound hfact => simp [IxCC.Fir.Shape.natBoundOfPrim] at hfact
          -- Dispatch by splitting `foldWord64Code` directly on `.bind y0 r0 k0`
          have hFoldDef : tr fsh true (.bind y0 r0 k0) = foldWord64Code fsh (.bind y0 r0 k0) := rfl
          rw [hFoldDef]
          generalize hfc : foldWord64Code fsh (.bind y0 r0 k0) = folded
          rw [foldWord64Code.eq_def] at hfc
          split at hfc
          · rename_i wV m1 b u c1 c2 y u' m2 k' heq
            cases heq
            cases hst : foldWord64VarSubStep? fsh y0 m1 b u c1 c2 y u' m2 k' with
            | some a =>
              rw [hst] at hfc; subst hfc
              have hltK' : k'.size + Fir.jweight J < w := by simp only [Code.size] at hle; omega
              exact hVarSubStepCase y0 m1 u y u' m2 b c1 c2 k' false hltK' hc a hst
            | none =>
              rw [hst] at hfc; subst hfc
              exact hStepBind y0 (.prim .natSub [.lit (.nat m1), b]) _ hltK0 hc
          · rename_i wV m1 b u c1 c2 y u' k' heq
            cases heq
            cases hst : foldWord64VarSubStep? fsh y0 m1 b u c1 c2 y u' (2 ^ 64) k' with
            | some a =>
              rw [hst] at hfc; subst hfc
              have hltK' : k'.size + Fir.jweight J < w := by simp only [Code.size] at hle; omega
              exact hVarSubStepCase y0 m1 u y u' (2 ^ 64) b c1 c2 k' true hltK' hc a hst
            | none =>
              rw [hst] at hfc; subst hfc
              exact hStepBind y0 (.prim .natSub [.lit (.nat m1), b]) _ hltK0 hc
          · rename_i u c1 c2 y u' m k' heq
            cases heq
            have hltK' : k'.size + Fir.jweight J < w := by simp only [Code.size] at hle; omega
            cases hst : foldWord64SubStep? fsh y0 c1 c2 y u' m k' with
            | some pair =>
              rw [hst] at hfc; subst hfc
              rcases pair with ⟨a, kLit⟩
              exact hSubStepCase y0 y u' m c1 c2 k' hltK' hc a kLit hst
            | none =>
              rw [hst] at hfc; subst hfc
              exact hSubNoneCase y0 y u' m c1 c2 k' hltK' hc
          · rename_i y r k' _ _ _ heq
            cases heq
            subst hfc
            exact hStepBind y0 r0 k0 hltK0 hc
          · rename_i _ _ _ _ _ heq
            cases heq
          · rename_i _ _ _ heq
            cases heq
          · rename_i _ _ _ _ hBind _ _
            exact False.elim (hBind y0 r0 k0 rfl)

/-- **Whole-program forward `evalCall` simulation for `foldWord64`** (exact same clock `k`,
zero scoping hypothesis needed!) under `IxCC.Fir.Shape.Checked P cert`. -/
theorem evalCall_foldWord64_fwd {P : Program} {cert : ShapeCert}
    (hchk : IxCC.Fir.Shape.Checked P cert)
    {k : Nat} {f : FunId} {vs : List Fir.Val} {v : Fir.Val}
    (hvs : IxCC.Fir.Shape.ValsOk cert IxCC.Fir.Shape.arrEnc (cert.fn f).params vs)
    (heval : Fir.evalCall P k f vs = .ok v) :
    Fir.evalCall (foldWord64 P cert) k f vs = .ok v := by
  let P' := foldWord64 P cert
  let tr (fsh : FunShapes) (doFold : Bool) (c : Code) : Code :=
    if doFold then foldWord64Code fsh c else c
  rw [Fir.evalCall_eq] at heval ⊢
  obtain ⟨fd, hfd, heval⟩ := IxCC.Fir.Proof.Shape.bind_ok heval
  have hfd := IxCC.Fir.Proof.Shape.ofOption_ok hfd
  obtain ⟨hfp, hfb⟩ := hchk.funs f fd hfd
  simp only [Fir.callFun] at heval
  by_cases hlen : vs.length = fd.params.length
  · rw [ite_eq_left hlen] at heval
    cases k with
    | zero => simp [IxCC.Sem.later] at heval
    | succ k0 =>
      simp only [IxCC.Sem.later] at heval
      have hEnv := IxCC.Fir.Proof.Shape.envOk_bindAll _ _ _ .leaf
        (IxCC.Fir.Proof.Shape.envOk_leaf cert IxCC.Fir.Shape.arrEnc _) hfp hvs
      have hFun' := fun?_foldl_funList P (fun fid fd0 => { fd0 with body := tr (cert.fn fid) true fd0.body }) f
      by_cases hlt : f < P.size
      · have hfd' : P'.fun? f = some { fd with body := tr (cert.fn f) true fd.body } := by
          change (foldWord64 P cert).funs.get? f = _
          rw [show (foldWord64 P cert).funs.get? f = _ from hFun', ite_eq_left hlt, hfd]; rfl
        change (IxCC.Sem.Result.ofOption (P'.fun? f)).bind _ = _
        rw [hfd']
        simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, Fir.callFun, hlen,
          ↓reduceIte, IxCC.Sem.later]
        exact (eval_foldWord64_aux P cert hchk k0 (fd.body.size + Fir.jweight []) true
          (cert.fn f) (cert.fn f) _ [] fd.body v (Nat.le_refl _) (ShapesRefine.refl _) hEnv .nil hfb).mp heval
      · have hfd' : P'.fun? f = some fd := by
          change (foldWord64 P cert).funs.get? f = _
          rw [show (foldWord64 P cert).funs.get? f = _ from hFun', ite_eq_right hlt, hfd]
        change (IxCC.Sem.Result.ofOption (P'.fun? f)).bind _ = _
        rw [hfd']
        simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, Fir.callFun, hlen,
          ↓reduceIte, IxCC.Sem.later]
        exact (eval_foldWord64_aux P cert hchk k0 (fd.body.size + Fir.jweight []) false
          (cert.fn f) (cert.fn f) _ [] fd.body v (Nat.le_refl _) (ShapesRefine.refl _) hEnv .nil hfb).mp heval
  · rw [ite_eq_right hlen] at heval; cases heval

/-- **Whole-program backward `evalCall` simulation for `foldWord64`** (exact same clock `k`,
zero scoping hypothesis needed!) under `IxCC.Fir.Shape.Checked P cert`. -/
theorem evalCall_foldWord64_bwd {P : Program} {cert : ShapeCert}
    (hchk : IxCC.Fir.Shape.Checked P cert)
    {k : Nat} {f : FunId} {vs : List Fir.Val} {v : Fir.Val}
    (hvs : IxCC.Fir.Shape.ValsOk cert IxCC.Fir.Shape.arrEnc (cert.fn f).params vs)
    (heval : Fir.evalCall (foldWord64 P cert) k f vs = .ok v) :
    Fir.evalCall P k f vs = .ok v := by
  let tr (fsh : FunShapes) (doFold : Bool) (c : Code) : Code :=
    if doFold then foldWord64Code fsh c else c
  rw [Fir.evalCall_eq] at heval ⊢
  obtain ⟨fd', hfd', heval⟩ := IxCC.Fir.Proof.Shape.bind_ok heval
  have hfd' := IxCC.Fir.Proof.Shape.ofOption_ok hfd'
  have hFun' := fun?_foldl_funList P (fun fid fd0 => { fd0 with body := tr (cert.fn fid) true fd0.body }) f
  change (foldWord64 P cert).funs.get? f = some fd' at hfd'
  rw [show (foldWord64 P cert).funs.get? f = _ from hFun'] at hfd'
  by_cases hlt : f < P.size
  · rw [ite_eq_left hlt] at hfd'
    cases hfd : P.fun? f with
    | none => simp [hfd] at hfd'
    | some fd =>
      simp only [hfd, Option.map_some, Option.some.injEq] at hfd'
      subst hfd'
      obtain ⟨hfp, hfb⟩ := hchk.funs f fd hfd
      simp only [Fir.callFun] at heval
      by_cases hlen : vs.length = fd.params.length
      · rw [ite_eq_left hlen] at heval
        cases k with
        | zero => simp [IxCC.Sem.later] at heval
        | succ k0 =>
          simp only [IxCC.Sem.later] at heval
          have hEnv := IxCC.Fir.Proof.Shape.envOk_bindAll _ _ _ .leaf
            (IxCC.Fir.Proof.Shape.envOk_leaf cert IxCC.Fir.Shape.arrEnc _) hfp hvs
          simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, Fir.callFun, hlen,
            ↓reduceIte, IxCC.Sem.later]
          exact (eval_foldWord64_aux P cert hchk k0 (fd.body.size + Fir.jweight []) true
            (cert.fn f) (cert.fn f) _ [] fd.body v (Nat.le_refl _) (ShapesRefine.refl _) hEnv .nil hfb).mpr heval
      · rw [ite_eq_right hlen] at heval; cases heval
  · rw [ite_eq_right hlt] at hfd'
    obtain ⟨hfp, hfb⟩ := hchk.funs f fd' hfd'
    simp only [Fir.callFun] at heval
    by_cases hlen : vs.length = fd'.params.length
    · rw [ite_eq_left hlen] at heval
      cases k with
      | zero => simp [IxCC.Sem.later] at heval
      | succ k0 =>
        simp only [IxCC.Sem.later] at heval
        have hEnv := IxCC.Fir.Proof.Shape.envOk_bindAll _ _ _ .leaf
          (IxCC.Fir.Proof.Shape.envOk_leaf cert IxCC.Fir.Shape.arrEnc _) hfp hvs
        rw [hfd']
        simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, Fir.callFun, hlen,
          ↓reduceIte, IxCC.Sem.later]
        exact (eval_foldWord64_aux P cert hchk k0 (fd'.body.size + Fir.jweight []) false
          (cert.fn f) (cert.fn f) _ [] fd'.body v (Nat.le_refl _) (ShapesRefine.refl _) hEnv .nil hfb).mpr heval
    · rw [ite_eq_right hlen] at heval; cases heval

private theorem bindVars_scope_eq (cx : IxCC.Fir.Check.Ctx) :
    ∀ (xs : List Var) (scope seen scope' seen' : IxCC.Src.NatSet),
      IxCC.Fir.Check.bindVars cx scope seen xs = .ok (scope', seen') →
      scope' = insertScopeVars scope xs
  | [], _, _, _, _, h => by
    simp only [IxCC.Fir.Check.bindVars, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  | x :: xs, scope, seen, scope', seen', h => by
    simp only [IxCC.Fir.Check.bindVars] at h
    split at h
    · cases h
    · split at h
      · cases h
      · exact bindVars_scope_eq cx xs _ _ scope' seen' h

private theorem argOk_eq_argScoped (scope : IxCC.Src.NatSet) (a : Arg) :
    IxCC.Fir.Check.argOk scope a = argScoped scope a := by
  cases a <;> rfl

private theorem rhsScoped_of_checkRhsOk {P : Program} {scope : IxCC.Src.NatSet} {r : Rhs}
    (h : IxCC.Fir.Check.rhsOk P scope r = .ok ()) :
    rhsScoped scope r = true := by
  cases r with
  | arg a =>
    simp only [IxCC.Fir.Check.rhsOk] at h
    split at h
    · rename_i ha; simpa [rhsScoped, argOk_eq_argScoped] using ha
    · cases h
  | ctor c as =>
    simp only [IxCC.Fir.Check.rhsOk] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hna
          simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Decidable.not_not] at hna
          simpa [rhsScoped, IxCC.Fir.Check.argsOk, argOk_eq_argScoped] using hna
  | proj x c i =>
    simp only [IxCC.Fir.Check.rhsOk] at h
    split at h
    · cases h
    · rename_i hx
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Decidable.not_not] at hx
      exact hx
  | prim p as =>
    simp only [IxCC.Fir.Check.rhsOk] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hna
        simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Decidable.not_not] at hna
        simpa [rhsScoped, IxCC.Fir.Check.argsOk, argOk_eq_argScoped] using hna
  | call f as =>
    simp only [IxCC.Fir.Check.rhsOk] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hna
        simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Decidable.not_not] at hna
        simpa [rhsScoped, IxCC.Fir.Check.argsOk, argOk_eq_argScoped] using hna

mutual

private theorem codeScoped_of_checkCode (cx : IxCC.Fir.Check.Ctx) :
    ∀ (c : Code) (scope : IxCC.Src.NatSet) (J : List (Fir.JoinId × Nat))
      (seen seen' : IxCC.Src.NatSet × IxCC.Src.NatSet),
      IxCC.Fir.Check.code cx scope J seen c = .ok seen' →
      codeScoped scope c = true
  | .bind x r k, scope, J, seen, seen', h => by
    simp only [IxCC.Fir.Check.code, bind, Except.bind] at h
    cases hr : IxCC.Fir.Check.rhsOk cx.P scope r with
    | error _ => rw [hr] at h; cases h
    | ok _ =>
      rw [hr] at h
      cases hb : IxCC.Fir.Check.bindVars cx scope seen.1 [x] with
      | error _ => rw [hb] at h; cases h
      | ok p =>
        rcases p with ⟨p1, p2⟩
        rw [hb] at h
        dsimp only at h
        have hsc := bindVars_scope_eq cx [x] scope seen.1 p1 p2 hb
        simp only [insertScopeVars] at hsc
        subst hsc
        simp only [codeScoped, Bool.and_eq_true]
        exact ⟨rhsScoped_of_checkRhsOk hr, codeScoped_of_checkCode cx k _ J _ seen' h⟩
  | .jp j ps rec b k, scope, J, seen, seen', h => by
    simp only [IxCC.Fir.Check.code, bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases hb : IxCC.Fir.Check.bindVars cx scope seen.1 ps with
        | error _ => rw [hb] at h; cases h
        | ok p =>
          rcases p with ⟨p1, p2⟩
          rw [hb] at h
          dsimp only at h
          have hsc := bindVars_scope_eq cx ps scope seen.1 p1 p2 hb
          subst hsc
          cases hcb : IxCC.Fir.Check.code cx (insertScopeVars scope ps)
              (if rec then (j, ps.length) :: J else J) (p2, seen.2.insert j) b with
          | error _ => rw [hcb] at h; cases h
          | ok seen1 =>
            rw [hcb] at h
            dsimp only at h
            simp only [codeScoped, Bool.and_eq_true]
            exact ⟨codeScoped_of_checkCode cx b _ _ _ seen1 hcb,
              codeScoped_of_checkCode cx k scope _ seen1 seen' h⟩
  | .jmp j as, scope, J, seen, seen', h => by
    simp only [IxCC.Fir.Check.code] at h
    cases hlu : J.lookup j with
    | none => rw [hlu] at h; cases h
    | some n =>
      rw [hlu] at h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hna
          simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Decidable.not_not] at hna
          simpa [codeScoped, IxCC.Fir.Check.argsOk, argOk_eq_argScoped] using hna
  | .case x alts d, scope, J, seen, seen', h => by
    simp only [IxCC.Fir.Check.code, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i hx
      simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Decidable.not_not] at hx
      split at h
      · cases h
      · split at h
        · cases h
        · cases ha : IxCC.Fir.Check.alts' cx scope J seen alts with
          | error _ => rw [ha] at h; cases h
          | ok seen1 =>
            rw [ha] at h
            dsimp only at h
            simp only [codeScoped, Bool.and_eq_true]
            exact ⟨⟨hx, altsScoped_of_checkAlts cx alts scope J seen seen1 ha⟩,
              optScoped_of_checkOpt cx d scope J seen1 seen' h⟩
  | .ret a, scope, _, _, _, h => by
    simp only [IxCC.Fir.Check.code] at h
    split at h
    · rename_i ha; simpa [codeScoped, argOk_eq_argScoped] using ha
    · cases h
  | .tcall f as, scope, _, _, _, h => by
    simp only [IxCC.Fir.Check.code] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hna
        simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Decidable.not_not] at hna
        simpa [codeScoped, IxCC.Fir.Check.argsOk, argOk_eq_argScoped] using hna
  | .trap, _, _, _, _, _ => rfl

private theorem altsScoped_of_checkAlts (cx : IxCC.Fir.Check.Ctx) :
    ∀ (alts : List Alt) (scope : IxCC.Src.NatSet) (J : List (Fir.JoinId × Nat))
      (seen seen' : IxCC.Src.NatSet × IxCC.Src.NatSet),
      IxCC.Fir.Check.alts' cx scope J seen alts = .ok seen' →
      altsScoped scope alts = true
  | [], _, _, _, _, _ => rfl
  | .mk _ b :: rest, scope, J, seen, seen', h => by
    simp only [IxCC.Fir.Check.alts', bind, Except.bind] at h
    cases hb : IxCC.Fir.Check.code cx scope J seen b with
    | error _ => rw [hb] at h; cases h
    | ok seen1 =>
      rw [hb] at h
      dsimp only at h
      simp only [altsScoped, Bool.and_eq_true]
      exact ⟨codeScoped_of_checkCode cx b scope J seen seen1 hb,
        altsScoped_of_checkAlts cx rest scope J seen1 seen' h⟩

private theorem optScoped_of_checkOpt (cx : IxCC.Fir.Check.Ctx) :
    ∀ (d : Option Code) (scope : IxCC.Src.NatSet) (J : List (Fir.JoinId × Nat))
      (seen seen' : IxCC.Src.NatSet × IxCC.Src.NatSet),
      IxCC.Fir.Check.opt cx scope J seen d = .ok seen' →
      optScoped scope d = true
  | none, _, _, _, _, _ => rfl
  | some c, scope, J, seen, seen', h => codeScoped_of_checkCode cx c scope J seen seen' h

end

/-- Every function accepted by `IxCC.Fir.Check.function` satisfies `funScoped fd = true`
(discharging the scoping premise of `evalCall_foldOversizedNatCmpPure_bwd` /
`evalCall_foldOversizedNatCmp_bwd`). -/
theorem funScoped_of_checkFunction {P : Program} {f : FunId} {fd : Fun}
    (h : IxCC.Fir.Check.function P f fd = .ok ()) :
    funScoped fd = true := by
  simp only [IxCC.Fir.Check.function, bind, Except.bind, Except.mapError] at h
  split at h
  · cases h
  · cases hb : IxCC.Fir.Check.bindVars { P, vars := fd.vars, joins := fd.joins } .leaf .leaf
        (fd.params.map Prod.fst) with
    | error _ => rw [hb] at h; cases h
    | ok p =>
      rcases p with ⟨p1, p2⟩
      rw [hb] at h
      dsimp only at h
      have hsc := bindVars_scope_eq { P, vars := fd.vars, joins := fd.joins }
        (fd.params.map Prod.fst) .leaf .leaf p1 p2 hb
      subst hsc
      cases hc : IxCC.Fir.Check.code { P, vars := fd.vars, joins := fd.joins }
          (insertScopeVars .leaf (fd.params.map Prod.fst)) [] (p2, .leaf) fd.body with
      | error _ => rw [hc] at h; cases h
      | ok seen' => exact codeScoped_of_checkCode _ fd.body _ [] _ seen' hc

end FoldOversizedNatCmp

/-! ## Section 2: Qualification & Pattern-Matching Helpers -/

section Helpers

variable {F : Type} [Field F] [DecidableEq F]

@[simp] theorem qualifyName_u64_from_fields :
    qualifyName "UInt64::from_fields" = "UInt64::from_fields" := rfl

private theorem evalExpr_var_eq {world : World F} {locals : Environment F Nat}
    {nm : String} {v r : SourceValue F} {h h' : Heap F}
    (hlook : locals.find? (·.1 == nm) = some (nm, v))
    (ev : EvalExpr world [] locals (.var nm) h r h') :
    r = v ∧ h' = h := by
  obtain ⟨hl, rfl⟩ := evalExpr_var_inv ev
  rw [hlook, Option.some.injEq, Prod.mk.injEq] at hl
  exact ⟨hl.2.symm, rfl⟩

private theorem evalExpr_let_tuple0_inv {world : World F} {locals : Environment F Nat}
    {e b : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.letValue (.tuple []) e b) h r h') :
    ∃ hm, EvalExpr world [] locals e h (.tuple []) hm ∧ EvalExpr world [] locals b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      cases vs with
      | nil =>
        simp only [World.matchPattern, matchPatternWith, matchListWith,
          List.length_nil, bne_self_eq_false, List.attach_nil,
          pure, Except.pure, bind, Except.bind, Bool.false_eq_true, ↓reduceIte,
          Except.ok.injEq, Option.some.injEq] at hm
        subst hm
        exact ⟨_, hv, hb⟩
      | cons _ _ => simp [World.matchPattern, matchPatternWith] at hm
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

omit [Field F] in
private theorem selectArm_mem {world : World F} {types : Types} {heap : Heap F}
    {v : SourceValue F} {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {bindings : Environment F Nat} {body : Aiur.Generic.Expr F}
    (h : SourceSemantics.selectArm world types heap v arms = .ok (some (bindings, body))) :
    ∃ pat, (pat, body) ∈ arms ∧ world.matchPattern types heap pat v = .ok (some bindings) := by
  induction arms with
  | nil => simp [SourceSemantics.selectArm, pure, Except.pure] at h
  | cons hd tl ih =>
    rcases hd with ⟨p, b⟩
    simp only [SourceSemantics.selectArm, bind, Except.bind] at h
    cases hm : world.matchPattern types heap p v with
    | error e => simp [hm] at h
    | ok res =>
      simp only [hm] at h
      cases res with
      | some bs =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨p, List.mem_cons_self, hm⟩
      | none =>
        obtain ⟨pat, hmem, hmp⟩ := ih h
        exact ⟨pat, List.mem_cons_of_mem _ hmem, hmp⟩

omit [Field F] in
private theorem matchListWith_binds_gen {world : World F} {heap : Heap F}
    {S : List (Aiur.Generic.Pattern F)} :
    ∀ {nms : List String} (ps : List { p // p ∈ S })
      {ws : List (SourceValue F)} {bindings : Environment F Nat},
      ps.map Subtype.val = nms.map Aiur.Generic.Pattern.bind →
      matchListWith
        (fun pat val => matchPatternWith world.constant world.constDepth [] heap pat.val val)
        ps ws = .ok (some bindings) →
      ws.length = nms.length ∧ bindings = nms.zip ws
  | [], [], [], bindings, _, h => by
    simp [matchListWith, pure, Except.pure] at h
    exact ⟨rfl, by simpa using h.symm⟩
  | [], [], _ :: _, _, _, h => by simp [matchListWith, pure, Except.pure] at h
  | [], _ :: _, _, _, hmap, _ => by simp at hmap
  | _ :: _, [], _, _, hmap, _ => by simp at hmap
  | _ :: _, _ :: _, [], _, _, h => by simp [matchListWith, pure, Except.pure] at h
  | nm :: nms, p :: ps, w :: ws, bindings, hmap, h => by
    simp only [List.map_cons, List.cons.injEq] at hmap
    obtain ⟨hpVal, hpsVal⟩ := hmap
    simp only [matchListWith, hpVal, matchPatternWith, bind, Except.bind, pure, Except.pure] at h
    cases hr : matchListWith
        (fun pat val => matchPatternWith world.constant world.constDepth [] heap pat.val val)
        ps ws with
    | error e => simp [hr] at h
    | ok res =>
      simp only [hr] at h
      cases res with
      | none => simp at h
      | some rest =>
        simp only [Except.ok.injEq, Option.some.injEq] at h
        obtain ⟨hlen, hrest⟩ := matchListWith_binds_gen ps hpsVal hr
        refine ⟨congrArg Nat.succ hlen, ?_⟩
        rw [← h, hrest]
        rfl

omit [Field F] in
private theorem matchListWith_binds {world : World F} {heap : Heap F}
    {nms : List String} {ws : List (SourceValue F)} {bindings : Environment F Nat}
    (h : matchListWith
      (fun pat val => matchPatternWith world.constant world.constDepth [] heap pat.val val)
      (nms.map Aiur.Generic.Pattern.bind).attach ws = .ok (some bindings)) :
    ws.length = nms.length ∧ bindings = nms.zip ws := by
  have hval : (nms.map (Aiur.Generic.Pattern.bind (α := F))).attach.map Subtype.val =
      nms.map Aiur.Generic.Pattern.bind := by
    simpa using (List.attach_map_val (l := nms.map (Aiur.Generic.Pattern.bind (α := F))) (f := id))
  exact matchListWith_binds_gen (nms.map Aiur.Generic.Pattern.bind).attach hval h

omit [Field F] [DecidableEq F] in
private theorem find?_zip_append {nm : String} :
    ∀ {nms : List String} {ws : List (SourceValue F)} {rest : Environment F Nat}
      {i : Nat} {v : SourceValue F},
      nms.Nodup →
      nms.length = ws.length →
      nms[i]? = some nm →
      ws[i]? = some v →
      (nms.zip ws ++ rest).find? (·.1 == nm) = some (nm, v)
  | [], _, _, _, _, _, _, hnm, _ => by simp at hnm
  | a :: nms, [], _, _, _, _, hlen, _, _ => by simp at hlen
  | a :: nms, w :: ws, rest, 0, v, _, _, hnm, hw => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hnm hw
    subst hnm hw
    simp
  | a :: nms, w :: ws, rest, i + 1, v, hnd, hlen, hnm, hw => by
    simp only [List.getElem?_cons_succ] at hnm hw
    simp only [List.nodup_cons] at hnd
    have hmem : nm ∈ nms := List.mem_of_getElem? hnm
    have hne : a ≠ nm := fun heq => hnd.1 (heq ▸ hmem)
    have hbeq : (a == nm) = false := beq_false_of_ne hne
    simp only [List.zip_cons_cons, List.cons_append, List.find?_cons, hbeq]
    exact find?_zip_append hnd.2 (Nat.succ.inj hlen) hnm hw

omit [Field F] [DecidableEq F] in
private theorem find?_zip_exact {nm : String} {nms : List String} {ws : List (SourceValue F)}
    {i : Nat} {v : SourceValue F}
    (hnd : nms.Nodup) (hlen : nms.length = ws.length)
    (hnm : nms[i]? = some nm) (hw : ws[i]? = some v) :
    (nms.zip ws).find? (·.1 == nm) = some (nm, v) := by
  simpa using find?_zip_append (rest := []) hnd hlen hnm hw

private theorem fieldName_inj (pfx : String) {i j : Nat}
    (h : pfx ++ "_" ++ String.ofList (natDigits i) =
         pfx ++ "_" ++ String.ofList (natDigits j)) : i = j := by
  have h1 := congrArg String.toList h
  simp only [String.toList_append, String.toList_ofList] at h1
  have h2 : natDigits i = natDigits j := List.append_cancel_left h1
  apply localName_inj
  unfold localName
  rw [h2]

private theorem nodup_fieldNames {α : Type*} (pfx : String) (fl : List α) :
    (fl.zipIdx.map fun (_, fi) => pfx ++ "_" ++ String.ofList (natDigits fi)).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add] at hij
  exact Fin.ext (fieldName_inj pfx hij)

private theorem evalExpr_seqUnitList_inv {world : World F} {locals : Environment F Nat} :
    ∀ {es : List Expr} {h h' : Heap F} {r : SourceValue F},
      EvalExpr world [] locals (qualifyExprF F (seqUnitList es)) h r h' →
      (∀ e ∈ es, ∀ h0 h1 v,
        EvalExpr world [] locals (qualifyExprF F e) h0 v h1 → h1 = h0) →
      h' = h ∧ ∀ e ∈ es, ∃ v, EvalExpr world [] locals (qualifyExprF F e) h v h
  | [], h, h', r, ev, _ => by
    simp only [seqUnitList, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev
    cases ev with
    | tuple hargs =>
      cases hargs
      exact ⟨rfl, fun _ hm => by cases hm⟩
  | [e], h, h', r, ev, hpres => by
    have hh := hpres e List.mem_cons_self h h' r ev
    subst hh
    exact ⟨rfl, fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact ⟨r, ev⟩⟩
  | e1 :: e2 :: rest, h, h', r, ev, hpres => by
    simp only [seqUnitList, seqE, qualifyExprF, qualifyExpr, qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev
    obtain ⟨v1, hm, ev1, evRest⟩ := evalExpr_let_wildcard_inv ev
    have hh1 := hpres e1 List.mem_cons_self h hm v1 ev1
    subst hh1
    obtain ⟨hh2, hall⟩ := evalExpr_seqUnitList_inv evRest
      (fun x hx => hpres x (List.mem_cons_of_mem _ hx))
    subst hh2
    refine ⟨rfl, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨v1, ev1⟩
    · exact hall x hx'

private theorem evalArgs_varList_inv {world : World F} {locals : Environment F Nat} :
    ∀ {nms : List String} {expected : List (SourceValue F)} {h h' : Heap F}
      {vs : List (SourceValue F)},
      nms.length = expected.length →
      (∀ (i : Nat) nm v, nms[i]? = some nm → expected[i]? = some v →
        locals.find? (·.1 == nm) = some (nm, v)) →
      EvalArgs world [] locals
        ((nms.map vE).map (qualifyExprF F)) h vs h' →
      vs = expected ∧ h' = h
  | [], [], _, _, _, _, _, ev => by cases ev; exact ⟨rfl, rfl⟩
  | [], _ :: _, _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _ => by simp at hlen
  | nm :: nms, v :: vs', h, h', res, hlen, hlook, ev => by
    simp only [List.map_cons, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    cases ev with
    | cons hhd htl =>
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (hlook 0 nm v rfl rfl) hhd
      obtain ⟨rfl, rfl⟩ := evalArgs_varList_inv (Nat.succ.inj hlen)
        (fun i nm' v' h1 h2 => hlook (i + 1) nm' v' h1 h2) htl
      exact ⟨rfl, rfl⟩

end Helpers

/-! ## Section 3: Heap Independence of Shape-Checkable `TVR` -/

section HeapIndep

variable {F : Type} [Field F]

mutual

/-- Every `isShapeCheckableRep` return representation is pointer-free, so its `TVR`
relation is completely independent of the heap! -/
theorem TVR_heap_indep_of_shapeCheckable {P : Program} {cert : ShapeCert} {feat : Features} :
    ∀ {fuel : Nat} {r : Rep} {h1 h2 : Heap F} {v : Fir.Val} {w : SourceValue F},
      isShapeCheckableRep P cert feat fuel r = true →
      TVR P cert feat h1 r v w →
      TVR P cert feat h2 r v w
  | _, .irr, _, _, _, _, _, .irr => .irr
  | _, .nat _, _, _, _, _, _, .nat hs => .nat hs
  | _, .w8, _, _, _, _, _, .w8 hs => .w8 hs
  | _, .w16, _, _, _, _, _, .w16 hs => .w16 hs
  | _, .w32, _, _, _, _, _, .w32 hw => .w32 hw
  | _, .w64, _, _, _, _, _, .w64 hw => .w64 hw
  | _, .enum _, _, _, _, _, _, .enumVal he hm hi hk ha => .enumVal he hm hi hk ha
  | 0, .data _, _, _, _, _, hsc, _ => by cases hsc
  | fuel + 1, .data d, _, _, _, _, hsc, .dataVal hnp hd hc hi hk ha hfl hfs => by
    simp only [isShapeCheckableRep, hd, Bool.and_eq_true, Bool.not_eq_true'] at hsc
    obtain ⟨_, hAll⟩ := hsc
    rw [List.all_eq_true] at hAll
    have hflOk := List.all_eq_true.mp (hAll _ hc)
    refine .dataVal hnp hd hc hi hk ha hfl (TVRDataFields_heap_indep_of_shapeCheckable fuel ?_ hfs)
    intro sh hsh
    have hshOk := hflOk sh hsh
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hshOk
    exact ⟨hshOk.1.1, hshOk.2⟩
  | fuel + 1, .data d, _, _, _, _, hsc, .dataPtrVal hp _ _ _ _ _ _ _ _ => by
    simp [isShapeCheckableRep, hp] at hsc
  | _, .obj, _, _, _, _, hsc, _ => by
    unfold isShapeCheckableRep at hsc
    cases hsc

theorem TVRDataFields_heap_indep_of_shapeCheckable {P : Program} {cert : ShapeCert}
    {feat : Features} (fuel : Nat) :
    ∀ {d : Nat} {fl : List Shape} {vs : List Fir.Val} {ws : List (SourceValue F)}
      {h1 h2 : Heap F},
      (∀ sh ∈ fl, dataFieldNeedsPtr P cert feat d (repOf P cert feat sh) = false ∧
        isShapeCheckableRep P cert feat fuel (repOf P cert feat sh) = true) →
      TVRDataFields P cert feat h1 d fl vs ws →
      TVRDataFields P cert feat h2 d fl vs ws
  | _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, hAll, .consInline hnp hdRel tlRel =>
    let h0 := hAll _ List.mem_cons_self
    .consInline hnp
      (TVR_heap_indep_of_shapeCheckable h0.2 hdRel)
      (TVRDataFields_heap_indep_of_shapeCheckable fuel
        (fun sh hsh => hAll sh (List.mem_cons_of_mem _ hsh)) tlRel)
  | _, _, _, _, _, _, hAll, .consPtr hp _ _ _ => by
    have h0 := hAll _ List.mem_cons_self
    rw [hp] at h0
    cases h0.1

end

end HeapIndep

/-! ## Section 4: `U4` Shape-Check Contract Bundle & Soundness (`shapeCheckExpr_sound`) -/

section ShapeCheckSound

variable {F : Type} [Field F] [DecidableEq F]

/-- Operational contracts of the range-check and word-constructor helpers invoked by
`GuessLower`'s `U4` canonicality checks. Discharged directly from `TypedGadgets`! -/
structure ShapeCheckSpecs (world : World F) : Prop where
  fc : FieldCompatible64 F
  check_u8 : ∀ v h r h',
    EvalFn world (qualified "check_u8") [v] h r h' →
    r = .tuple [] ∧ h' = h ∧ ∃ n : Nat, n < 2 ^ 8 ∧ v = .field (n : F)
  check_u16 : ∀ v h r h',
    EvalFn world (qualified "check_u16") [v] h r h' →
    r = .tuple [] ∧ h' = h ∧ ∃ n : Nat, n < 2 ^ 16 ∧ v = .field (n : F)
  check_u24 : ∀ v h r h',
    EvalFn world (qualified "check_u24") [v] h r h' →
    r = .tuple [] ∧ h' = h ∧ ∃ n : Nat, n < 2 ^ 24 ∧ v = .field (n : F)
  check_u56 : ∀ v h r h',
    EvalFn world (qualified "check_u56") [v] h r h' →
    r = .tuple [] ∧ h' = h ∧ ∃ n : Nat, n < natLimit ∧ v = .field (n : F)
  sub_borrow_56 : ∀ x y h r h', x < natLimit → y < natLimit →
    EvalFn world (qualified "sub_borrow_56") [.field (x : F), .field (y : F)] h r h' →
    h' = h ∧ r = .tuple [.field ((x - y : Nat) : F), .field (if y ≤ x then (1 : F) else 0)]
  u32_from_fields : ∀ raw h r h',
    EvalFn world "UInt32::from_fields" [raw] h r h' →
    h' = h ∧ ∃ n : Nat, isU32Val n r
  u64_from_fields : ∀ raw h r h',
    EvalFn world "UInt64::from_fields" [raw] h r h' →
    h' = h ∧ ∃ n : Nat, isU64Val n r

/-- Discharge `ShapeCheckSpecs` directly from `TypedGadgets` `WorldHasFn` hypotheses! -/
theorem ShapeCheckSpecs.of_world {world : World F} {usePair : Bool}
    (fc : FieldCompatible64 F) (hbc : ByteCheckSpec world usePair)
    (hu8 : WorldHasFn world (qualified "check_u8") ["x"]
      (qualifyExprF F (checkU8Fn usePair).body))
    (hu16 : WorldHasFn world (qualified "check_u16") ["x"]
      (qualifyExprF F (checkU16Fn usePair).body))
    (hu24 : WorldHasFn world (qualified "check_u24") ["x"]
      (qualifyExprF F (checkU24Fn usePair).body))
    (hu56 : WorldHasFn world (qualified "check_u56") ["x"]
      (qualifyExprF F (checkU56Fn usePair).body))
    (hsub : WorldHasFn world (qualified "sub_borrow_56") ["x", "y"]
      (qualifyExprF F (subBorrow56Fn usePair).body))
    (hu32 : ∀ raw h r h', EvalFn world "UInt32::from_fields" [raw] h r h' →
      h' = h ∧ ∃ n : Nat, isU32Val n r)
    (hu64 : ∀ raw h r h', EvalFn world "UInt64::from_fields" [raw] h r h' →
      h' = h ∧ ∃ n : Nat, isU64Val n r) :
    ShapeCheckSpecs world where
  fc := fc
  check_u8 := fun _ _ _ _ ev => eval_check_u8 hbc hu8 ev
  check_u16 := fun _ _ _ _ ev => eval_check_u16 hbc hu16 ev
  check_u24 := fun _ _ _ _ ev => eval_check_u24 hbc hu24 ev
  check_u56 := fun _ _ _ _ ev => eval_check_u56 hbc hu56 ev
  sub_borrow_56 := fun _ _ _ _ _ hx hy ev => eval_sub_borrow_56 fc hbc hsub hx hy ev
  u32_from_fields := hu32
  u64_from_fields := hu64

/-- **Soundness of `fromRawExpr`** for `.w32` and `.w64`: raw advice passed through
`UInt32::from_fields` / `UInt64::from_fields` satisfies `TVR` and preserves the heap. -/
theorem fromRawExpr_sound {world : World F} {P : Program} {cert : ShapeCert} {feat : Features}
    (specs : ShapeCheckSpecs world) {locals : Environment F Nat}
    {rawNm : String} {rawVal yVal : SourceValue F} {h h' : Heap F}
    (hlook : locals.find? (·.1 == rawNm) = some (rawNm, rawVal))
    {r : Rep} (hword : r = .w32 ∨ r = .w64)
    (ev : EvalExpr world [] locals (qualifyExprF F (fromRawExpr r (vE rawNm))) h yVal h') :
    h' = h ∧ ∃ v : Fir.Val, TVR P cert feat h r v yVal := by
  rcases hword with rfl | rfl
  · simp only [fromRawExpr, callE, vE, qualifyExprF, qualifyExpr, qualifyName_u32_from_fields,
      Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
    obtain ⟨vr, _, evr, hcal⟩ := evalExpr_call1_inv ev
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evr
    obtain ⟨rfl, n, hn⟩ := specs.u32_from_fields _ _ _ _ hcal
    exact ⟨rfl, .lit (.nat n), .w32 hn⟩
  · simp only [fromRawExpr, callE, vE, qualifyExprF, qualifyExpr, qualifyName_u64_from_fields,
      Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
    obtain ⟨vr, _, evr, hcal⟩ := evalExpr_call1_inv ev
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evr
    obtain ⟨rfl, n, hn⟩ := specs.u64_from_fields _ _ _ _ hcal
    exact ⟨rfl, .lit (.nat n), .w64 hn⟩

/-- **Heap-preservation of `shapeCheckExpr`** on all shape-checkable non-word representations. -/
theorem shapeCheckExpr_heap {world : World F} {P : Program} {cert : ShapeCert} {feat : Features}
    (specs : ShapeCheckSpecs world) :
    ∀ (fuel : Nat) (pfx : String) (r : Rep) (yNm : String)
      (locals : Environment F Nat) (h h' : Heap F) (out : SourceValue F),
      isShapeCheckableRep P cert feat fuel r = true →
      EvalExpr world [] locals (qualifyExprF F (shapeCheckExpr P cert feat fuel pfx r yNm).1) h out h' →
      h' = h
  | _, _, .irr, _, _, _, _, _, _, ev => by
    simp only [shapeCheckExpr, vE, qualifyExprF, qualifyExpr, qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
    obtain ⟨hm, evv, evu⟩ := evalExpr_let_tuple0_inv ev
    obtain ⟨_, rfl⟩ := evalExpr_var_inv evv
    cases evu with | tuple hargs => cases hargs; rfl
  | _, _, .nat b, _, _, _, _, _, hsc, ev => by
    unfold shapeCheckExpr at ev
    dsimp only at ev
    split at ev
    · simp only [callE, vE, qualifyExprF, qualifyExpr, qualifyName_check_u56,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      obtain ⟨_, _, evv, hcal⟩ := evalExpr_call1_inv ev
      obtain ⟨_, rfl⟩ := evalExpr_var_inv evv
      exact (specs.check_u56 _ _ _ _ hcal).2.1
    · split at ev
      · simp only [callE, vE, qualifyExprF, qualifyExpr, qualifyName_check_u8,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
        obtain ⟨_, _, evv, hcal⟩ := evalExpr_call1_inv ev
        obtain ⟨_, rfl⟩ := evalExpr_var_inv evv
        exact (specs.check_u8 _ _ _ _ hcal).2.1
      · split at ev
        · simp only [callE, vE, qualifyExprF, qualifyExpr, qualifyName_check_u16,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
          obtain ⟨_, _, evv, hcal⟩ := evalExpr_call1_inv ev
          obtain ⟨_, rfl⟩ := evalExpr_var_inv evv
          exact (specs.check_u16 _ _ _ _ hcal).2.1
        · split at ev
          · simp only [callE, vE, qualifyExprF, qualifyExpr, qualifyName_check_u24,
              Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
            obtain ⟨_, _, evv, hcal⟩ := evalExpr_call1_inv ev
            obtain ⟨_, rfl⟩ := evalExpr_var_inv evv
            exact (specs.check_u24 _ _ _ _ hcal).2.1
          · rename_i hne56 _ _ _
            simp only [seqE, callE, vE, litE, qualifyExprF, qualifyExpr, qualifyPat,
              qualifyName_check_u56, qualifyName_sub_borrow_56,
              Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
            obtain ⟨_, _, evChk, k1⟩ := evalExpr_let_wildcard_inv ev
            obtain ⟨vy, _, evy, hc56⟩ := evalExpr_call1_inv evChk
            obtain ⟨hlook, rfl⟩ := evalExpr_var_inv evy
            obtain ⟨_, rfl, n, hnLt, rfl⟩ := specs.check_u56 _ _ _ _ hc56
            obtain ⟨_, vge, _, evSub, k2⟩ := evalExpr_let_wild_tuple2_inv k1
            obtain ⟨vy', vb', _, _, evy', evb', hsub⟩ := evalExpr_call2_inv evSub
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evy'
            obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evb'
            have hbLt : min b natLimit < natLimit := by
              have hle := Nat.min_le_right b natLimit
              have hne : min b natLimit ≠ natLimit := by simpa using hne56
              omega
            obtain ⟨rfl, _⟩ := specs.sub_borrow_56 n (min b natLimit) _ _ _ hnLt hbLt hsub
            obtain ⟨_, _, _, evge, ev0, _, _⟩ := evalExpr_assertEq_inv k2
            obtain ⟨_, rfl⟩ := evalExpr_var_inv evge
            obtain ⟨_, rfl⟩ := evalExpr_literal_inv ev0
            rfl
  | _, _, .w8, _, _, _, _, _, _, ev => by
    simp only [shapeCheckExpr, callE, vE, qualifyExprF, qualifyExpr, qualifyName_check_u8,
      Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
    obtain ⟨_, _, evv, hcal⟩ := evalExpr_call1_inv ev
    obtain ⟨_, rfl⟩ := evalExpr_var_inv evv
    exact (specs.check_u8 _ _ _ _ hcal).2.1
  | _, _, .w16, _, _, _, _, _, _, ev => by
    simp only [shapeCheckExpr, callE, vE, qualifyExprF, qualifyExpr, qualifyName_check_u16,
      Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
    obtain ⟨_, _, evv, hcal⟩ := evalExpr_call1_inv ev
    obtain ⟨_, rfl⟩ := evalExpr_var_inv evv
    exact (specs.check_u16 _ _ _ _ hcal).2.1
  | _, _, .w32, _, _, _, _, _, _, ev => by
    simp only [shapeCheckExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev
    cases ev with | tuple hargs => cases hargs; rfl
  | _, _, .w64, _, _, _, _, _, _, ev => by
    simp only [shapeCheckExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev
    cases ev with | tuple hargs => cases hargs; rfl
  | _, _, .enum ind, yNm, locals, h, h', out, hsc, ev => by
    unfold shapeCheckExpr at ev
    simp only [isShapeCheckableRep, validEnum] at hsc
    cases he : cert.enum? ind with
    | none => simp [he] at hsc
    | some ks =>
      simp only [he] at ev
      split at ev
      · simp only [trapE, seqE, litE, qualifyExprF, qualifyExpr, qualifyPat,
          Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
          Nat.cast_zero, Nat.cast_one] at ev
        obtain ⟨_, _, hass, _⟩ := evalExpr_let_wildcard_inv ev
        obtain ⟨_, _, _, e0, e1, h01, _⟩ := evalExpr_assertEq_inv hass
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e1
        exact False.elim (zero_ne_one (Value.field.inj h01))
      · simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        cases ev with
        | matchValue evs hsel hbr =>
          obtain ⟨_, hh⟩ := evalExpr_var_inv evs
          subst hh
          obtain ⟨pat, hmem, _⟩ := selectArm_mem hsel
          rw [List.mem_map] at hmem
          obtain ⟨⟨p1, b1⟩, hmem1, hEqArm1⟩ := hmem
          rw [List.mem_map] at hmem1
          obtain ⟨⟨p0, b0⟩, hmem0, hEqArm0⟩ := hmem1
          rw [List.mem_filterMap] at hmem0
          obtain ⟨k, _, hMap⟩ := hmem0
          cases hce : Lower.ctorEntry? P k with
          | none => simp [hce] at hMap
          | some ce =>
            simp only [hce, Option.map_some, Option.some.injEq] at hMap
            obtain ⟨_, hb0⟩ := Prod.mk.inj hMap
            obtain ⟨_, hb1⟩ := Prod.mk.inj hEqArm0
            obtain ⟨_, hbody⟩ := Prod.mk.inj hEqArm1
            subst hb0 hb1 hbody
            simp only [qualifyExpr, Aiur.Generic.Expr.map, List.map] at hbr
            cases hbr with | tuple hargs => cases hargs; rfl
  | 0, _, .data _, _, _, _, _, _, hsc, _ => by simp [isShapeCheckableRep] at hsc
  | fuel + 1, pfx, .data d, yNm, locals, h, h', out, hsc, ev => by
    unfold shapeCheckExpr at ev
    simp only [isShapeCheckableRep] at hsc
    cases hd : cert.data? d with
    | none => simp [hd] at hsc
    | some D =>
      simp only [hd, Bool.and_eq_true, List.all_eq_true] at hsc
      simp only [hd] at ev
      split at ev
      · simp only [trapE, seqE, litE, qualifyExprF, qualifyExpr, qualifyPat,
          Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
          Nat.cast_zero, Nat.cast_one] at ev
        obtain ⟨_, _, hass, _⟩ := evalExpr_let_wildcard_inv ev
        obtain ⟨_, _, _, e0, e1, h01, _⟩ := evalExpr_assertEq_inv hass
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e1
        exact False.elim (zero_ne_one (Value.field.inj h01))
      · simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        cases ev with
        | matchValue evs hsel hbr =>
          obtain ⟨_, hh⟩ := evalExpr_var_inv evs
          subst hh
          obtain ⟨pat, hmem, _⟩ := selectArm_mem hsel
          rw [List.mem_map] at hmem
          obtain ⟨⟨p1, b1⟩, hmem1, hEqArm1⟩ := hmem
          rw [List.mem_map] at hmem1
          obtain ⟨⟨p0, b0⟩, hmem0, hEqArm0⟩ := hmem1
          rw [List.mem_map] at hmem0
          obtain ⟨⟨arm0, _⟩, harm0, hEq0⟩ := hmem0
          rw [List.mem_filterMap] at harm0
          obtain ⟨⟨k, fl⟩, hkMem, hMap⟩ := harm0
          cases hce : Lower.ctorEntry? P k with
          | none => simp [hce] at hMap
          | some ce =>
            rcases ce with ⟨idx, e⟩
            simp only [hce, Option.map_some, Option.some.injEq] at hMap
            obtain ⟨hArmEq, _⟩ := Prod.mk.inj hMap
            obtain ⟨_, hb1⟩ := Prod.mk.inj hEqArm0
            obtain ⟨_, hbody⟩ := Prod.mk.inj hEqArm1
            subst hEq0 hb1 hbody
            rw [← hArmEq] at hbr
            change EvalExpr world [] _ (qualifyExprF F (seqUnitList _)) _ out h' at hbr
            refine (evalExpr_seqUnitList_inv hbr ?_).1
            intro fe hfe h0 h1 v evFe
            rw [List.mem_map] at hfe
            obtain ⟨⟨fnm, fe', fd'⟩, hmem1, rfl⟩ := hfe
            rw [List.mem_map] at hmem1
            obtain ⟨⟨sh, fi⟩, hshMem, hEqFe⟩ := hmem1
            have hfeEq : fe' = (shapeCheckExpr P cert feat fuel
                (pfx ++ "_" ++ String.ofList (natDigits fi))
                (repOf P cert feat sh)
                (pfx ++ "_" ++ String.ofList (natDigits fi))).1 := by
              have := congrArg (fun p => p.2.1) hEqFe
              simpa using this.symm
            rw [hfeEq] at evFe
            have hshInFl : sh ∈ fl := by
              have hzi := List.mem_zipIdx hshMem
              have hlt : fi < fl.length := by simpa using hzi.2.1
              have heq : sh = fl[fi] := by simpa using hzi.2.2
              rw [heq]; exact List.getElem_mem hlt
            have hshOk := hsc.2 (k, fl) hkMem sh hshInFl
            exact shapeCheckExpr_heap specs fuel _ _ _ _ _ _ _ hshOk.2 evFe
  | _, _, .obj, _, _, _, _, _, hsc, _ => by simp [isShapeCheckableRep] at hsc

/-- **U4 Canonical Shape-Check Soundness (`shapeCheckExpr_sound`)**:
Any `EvalExpr` derivation of `shapeCheckExpr` on a shape-checkable non-word
representation `r` proves `h' = h` and `∃ v, TVR P cert feat h r v yVal`,
regardless of what arbitrary raw constant the host `hint` returned! -/
theorem shapeCheckExpr_sound {world : World F} {P : Program} {cert : ShapeCert} {feat : Features}
    (specs : ShapeCheckSpecs world) :
    ∀ (fuel : Nat) (pfx : String) (r : Rep) (yNm : String)
      (locals : Environment F Nat) (yVal out : SourceValue F) (h h' : Heap F),
      isShapeCheckableRep P cert feat fuel r = true →
      r ≠ .w32 → r ≠ .w64 →
      locals.find? (·.1 == yNm) = some (yNm, yVal) →
      EvalExpr world [] locals (qualifyExprF F (shapeCheckExpr P cert feat fuel pfx r yNm).1) h out h' →
      h' = h ∧ ∃ v : Fir.Val, TVR P cert feat h r v yVal
  | _, _, .irr, yNm, locals, yVal, out, h, h', _, _, _, hlook, ev => by
    simp only [shapeCheckExpr, vE, qualifyExprF, qualifyExpr, qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at ev
    obtain ⟨hm, evv, evu⟩ := evalExpr_let_tuple0_inv ev
    obtain ⟨hyEq, rfl⟩ := evalExpr_var_eq hlook evv
    cases evu with
    | tuple hargs =>
      cases hargs
      exact ⟨rfl, .erased, hyEq ▸ .irr⟩
  | _, _, .nat b, yNm, locals, yVal, out, h, h', hsc, _, _, hlook, ev => by
    unfold shapeCheckExpr at ev
    dsimp only at ev
    split at ev
    · rename_i heq56
      have hbound : min b natLimit = natLimit := beq_iff_eq.mp heq56
      simp only [callE, vE, qualifyExprF, qualifyExpr, qualifyName_check_u56,
        Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
      obtain ⟨vy, _, evy, hcal⟩ := evalExpr_call1_inv ev
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evy
      obtain ⟨_, rfl, n, hnLt, rfl⟩ := specs.check_u56 _ _ _ _ hcal
      exact ⟨rfl, .lit (.nat n), .nat (by rw [hbound]; exact hnLt)⟩
    · split at ev
      · rename_i heq8
        have hbound : min b natLimit = 256 := beq_iff_eq.mp heq8
        simp only [callE, vE, qualifyExprF, qualifyExpr, qualifyName_check_u8,
          Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
        obtain ⟨vy, _, evy, hcal⟩ := evalExpr_call1_inv ev
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evy
        obtain ⟨_, rfl, n, hnLt, rfl⟩ := specs.check_u8 _ _ _ _ hcal
        exact ⟨rfl, .lit (.nat n), .nat (by rw [hbound]; exact hnLt)⟩
      · split at ev
        · rename_i heq16
          have hbound : min b natLimit = 65536 := beq_iff_eq.mp heq16
          simp only [callE, vE, qualifyExprF, qualifyExpr, qualifyName_check_u16,
            Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
          obtain ⟨vy, _, evy, hcal⟩ := evalExpr_call1_inv ev
          obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evy
          obtain ⟨_, rfl, n, hnLt, rfl⟩ := specs.check_u16 _ _ _ _ hcal
          exact ⟨rfl, .lit (.nat n), .nat (by rw [hbound]; exact hnLt)⟩
        · split at ev
          · rename_i heq24
            have hbound : min b natLimit = 16777216 := beq_iff_eq.mp heq24
            simp only [callE, vE, qualifyExprF, qualifyExpr, qualifyName_check_u24,
              Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
            obtain ⟨vy, _, evy, hcal⟩ := evalExpr_call1_inv ev
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evy
            obtain ⟨_, rfl, n, hnLt, rfl⟩ := specs.check_u24 _ _ _ _ hcal
            exact ⟨rfl, .lit (.nat n), .nat (by rw [hbound]; exact hnLt)⟩
          · rename_i hne56 _ _ _
            simp only [seqE, callE, vE, litE, qualifyExprF, qualifyExpr, qualifyPat,
              qualifyName_check_u56, qualifyName_sub_borrow_56,
              Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
              Nat.cast_zero] at ev
            obtain ⟨_, _, evChk, k1⟩ := evalExpr_let_wildcard_inv ev
            obtain ⟨vy, _, evy, hc56⟩ := evalExpr_call1_inv evChk
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evy
            obtain ⟨_, rfl, n, hnLt, rfl⟩ := specs.check_u56 _ _ _ _ hc56
            obtain ⟨_, vge, _, evSub, k2⟩ := evalExpr_let_wild_tuple2_inv k1
            obtain ⟨vy', vb', _, _, evy', evb', hsub⟩ := evalExpr_call2_inv evSub
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evy'
            obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evb'
            have hbLt : min b natLimit < natLimit := by
              have hle := Nat.min_le_right b natLimit
              have hne : min b natLimit ≠ natLimit := by simpa using hne56
              omega
            obtain ⟨rfl, hsubEq⟩ := specs.sub_borrow_56 n (min b natLimit) _ _ _ hnLt hbLt hsub
            simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hsubEq
            obtain ⟨_, rfl⟩ := hsubEq
            obtain ⟨v1, v2, _, evge, ev0, hEq0, _⟩ := evalExpr_assertEq_inv k2
            obtain ⟨hv1, rfl⟩ := evalExpr_var_eq
              (v := .field (if min b natLimit ≤ n then (1 : F) else 0)) rfl evge
            obtain ⟨hv2, rfl⟩ := evalExpr_literal_inv ev0
            rw [hv1, hv2] at hEq0
            have hnLtB : n < min b natLimit := by
              by_contra hge
              have hle : min b natLimit ≤ n := by omega
              simp only [hle, ↓reduceIte] at hEq0
              exact one_ne_zero (Value.field.inj hEq0)
            exact ⟨rfl, .lit (.nat n), .nat hnLtB⟩
  | _, _, .w8, yNm, locals, yVal, out, h, h', _, _, _, hlook, ev => by
    simp only [shapeCheckExpr, callE, vE, qualifyExprF, qualifyExpr, qualifyName_check_u8,
      Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
    obtain ⟨vy, _, evy, hcal⟩ := evalExpr_call1_inv ev
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evy
    obtain ⟨_, rfl, n, hnLt, rfl⟩ := specs.check_u8 _ _ _ _ hcal
    exact ⟨rfl, .lit (.nat n), .w8 hnLt⟩
  | _, _, .w16, yNm, locals, yVal, out, h, h', _, _, _, hlook, ev => by
    simp only [shapeCheckExpr, callE, vE, qualifyExprF, qualifyExpr, qualifyName_check_u16,
      Option.map_some, Aiur.Generic.Expr.map, List.map] at ev
    obtain ⟨vy, _, evy, hcal⟩ := evalExpr_call1_inv ev
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evy
    obtain ⟨_, rfl, n, hnLt, rfl⟩ := specs.check_u16 _ _ _ _ hcal
    exact ⟨rfl, .lit (.nat n), .w16 hnLt⟩
  | _, _, .w32, _, _, _, _, _, _, _, hne32, _, _, _ => False.elim (hne32 rfl)
  | _, _, .w64, _, _, _, _, _, _, _, _, hne64, _, _ => False.elim (hne64 rfl)
  | _, _, .enum ind, yNm, locals, yVal, out, h, h', hsc, _, _, hlook, ev => by
    unfold shapeCheckExpr at ev
    simp only [isShapeCheckableRep, validEnum] at hsc
    cases he : cert.enum? ind with
    | none => simp [he] at hsc
    | some ks =>
      simp only [he, Bool.and_eq_true, List.all_eq_true] at hsc
      simp only [he] at ev
      split at ev
      · simp only [trapE, seqE, litE, qualifyExprF, qualifyExpr, qualifyPat,
          Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
          Nat.cast_zero, Nat.cast_one] at ev
        obtain ⟨_, _, hass, _⟩ := evalExpr_let_wildcard_inv ev
        obtain ⟨_, _, _, e0, e1, h01, _⟩ := evalExpr_assertEq_inv hass
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e1
        exact False.elim (zero_ne_one (Value.field.inj h01))
      · simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        cases ev with
        | matchValue evs hsel hbr =>
          obtain ⟨hyEq, hhEq⟩ := evalExpr_var_eq hlook evs
          subst hhEq
          rw [hyEq] at hsel
          obtain ⟨pat, hmem, hmp⟩ := selectArm_mem hsel
          rw [List.mem_map] at hmem
          obtain ⟨⟨p1, b1⟩, hmem1, hEqArm1⟩ := hmem
          rw [List.mem_map] at hmem1
          obtain ⟨⟨p0, b0⟩, hmem0, hEqArm0⟩ := hmem1
          rw [List.mem_filterMap] at hmem0
          obtain ⟨k, hkMem, hMap⟩ := hmem0
          cases hce : Lower.ctorEntry? P k with
          | none => simp [hce] at hMap
          | some ce =>
            rcases ce with ⟨idx, entry⟩
            simp only [hce, Option.map_some, Option.some.injEq] at hMap
            obtain ⟨hget, hkeyEq⟩ := ctorEntry?_sound hce
            have har0 : entry.arity = 0 := by
              have hka := hsc.2 k hkMem
              simp only [hce, beq_iff_eq] at hka
              exact hka
            obtain ⟨hp0, hb0⟩ := Prod.mk.inj hMap
            obtain ⟨hp1, hb1⟩ := Prod.mk.inj hEqArm0
            obtain ⟨hpat, hbody⟩ := Prod.mk.inj hEqArm1
            subst hp0 hb0 hp1 hb1 hpat hbody
            simp only [qualifyExpr, Aiur.Generic.Expr.map, List.map] at hbr
            cases hbr with
            | tuple hargs =>
              cases hargs
              simp only [qualifyPat, qualifyTy, qualifyName_enumName, Aiur.Generic.Pattern.map,
                List.map] at hmp
              cases yVal with
              | construct en ctor args =>
                simp only [World.matchPattern, matchPatternWith, constructorName,
                  Aiur.Generic.Ty.subst, Aiur.Generic.Ty.toCore, List.length_nil] at hmp
                split at hmp
                · simp [pure, Except.pure] at hmp
                · rename_i hok
                  simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hok
                  obtain ⟨⟨rfl, rfl⟩, hlen0⟩ := hok
                  have hargsNil : args = [] := List.eq_nil_of_length_eq_zero hlen0.symm
                  subst hargsNil
                  let cInfo : CtorInfo :=
                    { key := k, tag := entry.tag, nobj := 0, nscalar := 0, fieldKinds := [] }
                  refine ⟨rfl, .ctor cInfo [], ?_⟩
                  simpa [cInfo, hkeyEq, Aiur.Generic.Instance.symbol] using
                    TVR.enumVal he hkMem hget hkeyEq har0
              | field _ | ptr _ _ | tuple _ =>
                simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hmp
  | 0, _, .data _, _, _, _, _, _, _, hsc, _, _, _, _ => by simp [isShapeCheckableRep] at hsc
  | fuel + 1, pfx, .data d, yNm, locals, yVal, out, h, h', hsc, _, _, hlook, ev => by
    unfold shapeCheckExpr at ev
    simp only [isShapeCheckableRep, validData] at hsc
    cases hd : cert.data? d with
    | none => simp [hd] at hsc
    | some D =>
      simp only [hd, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hsc
      simp only [hd] at ev
      split at ev
      · simp only [trapE, seqE, litE, qualifyExprF, qualifyExpr, qualifyPat,
          Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
          Nat.cast_zero, Nat.cast_one] at ev
        obtain ⟨_, _, hass, _⟩ := evalExpr_let_wildcard_inv ev
        obtain ⟨_, _, _, e0, e1, h01, _⟩ := evalExpr_assertEq_inv hass
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e1
        exact False.elim (zero_ne_one (Value.field.inj h01))
      · simp only [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
        cases ev with
        | matchValue evs hsel hbr =>
          obtain ⟨hyEq, hhEq⟩ := evalExpr_var_eq hlook evs
          subst hhEq
          rw [hyEq] at hsel
          obtain ⟨pat, hmem, hmp⟩ := selectArm_mem hsel
          rw [List.mem_map] at hmem
          obtain ⟨⟨p1, b1⟩, hmem1, hEqArm1⟩ := hmem
          rw [List.mem_map] at hmem1
          obtain ⟨⟨p0, b0⟩, hmem0, hEqArm0⟩ := hmem1
          rw [List.mem_map] at hmem0
          obtain ⟨⟨arm0, _⟩, harm0, hEq0⟩ := hmem0
          rw [List.mem_filterMap] at harm0
          obtain ⟨⟨k, fl⟩, hkMem, hMap⟩ := harm0
          cases hce : Lower.ctorEntry? P k with
          | none => simp [hce] at hMap
          | some ce =>
            rcases ce with ⟨idx, entry⟩
            simp only [hce, Option.map_some, Option.some.injEq] at hMap
            obtain ⟨hget, hkeyEq⟩ := ctorEntry?_sound hce
            have harEq : entry.arity = fl.length := by
              have hka := hsc.1.1.2 (k, fl) hkMem
              simp only [hce, beq_iff_eq] at hka
              exact hka
            let fieldChecks : List (String × Expr × Demand) :=
              fl.zipIdx.map fun (sh, fi) =>
                let fnm := pfx ++ "_" ++ String.ofList (natDigits fi)
                let fr := repOf P cert feat sh
                let (fe, fd) := shapeCheckExpr P cert feat fuel fnm fr fnm
                (fnm, fe, fd)
            let fnms : List String := fieldChecks.map Prod.fst
            let fexprs : List Expr := fieldChecks.map fun (_, fe, _) => fe
            obtain ⟨hArmEq, _⟩ := Prod.mk.inj hMap
            obtain ⟨hp1, hb1⟩ := Prod.mk.inj hEqArm0
            obtain ⟨hpat, hbody⟩ := Prod.mk.inj hEqArm1
            subst hEq0 hp1 hb1 hpat hbody
            rw [← hArmEq] at hmp hbr
            have hpatEq :
                (qualifyPat (.construct (.named (dataName d) []) (ctorNameOf idx entry.key)
                  (fieldChecks.map fun (fnm, _, _) => .bind fnm))).map Nat.cast =
                (.construct (.named (dataQName d) []) (ctorNameOf idx entry.key)
                  (fnms.map .bind) : Aiur.Generic.Pattern F) := by
              simp [fnms, qualifyPat, qualifyTy, qualifyName_dataName,
                Aiur.Generic.Pattern.map, List.map_map]
            rw [hpatEq] at hmp
            cases yVal with
            | construct en ctor ws =>
              simp only [World.matchPattern, matchPatternWith, constructorName,
                Aiur.Generic.Ty.subst, Aiur.Generic.Ty.toCore, List.length_map] at hmp
              split at hmp
              · simp [pure, Except.pure] at hmp
              · rename_i hok
                simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hok
                obtain ⟨⟨rfl, rfl⟩, hlenWs⟩ := hok
                obtain ⟨hwsLen, hbindEq⟩ := matchListWith_binds hmp
                rw [hbindEq] at hbr
                change EvalExpr world [] (fnms.zip ws ++ locals)
                  (qualifyExprF F (seqUnitList fexprs)) _ out h' at hbr
                have hbr' := hbr
                have hFieldPres : ∀ fe ∈ fexprs, ∀ h0 h1 v,
                    EvalExpr world [] (fnms.zip ws ++ locals) (qualifyExprF F fe) h0 v h1 →
                    h1 = h0 := by
                  intro fe hfe h0 h1 v evFe
                  rw [List.mem_map] at hfe
                  obtain ⟨⟨fnm, fe', fd'⟩, hmem1, rfl⟩ := hfe
                  rw [List.mem_map] at hmem1
                  obtain ⟨⟨sh, fi⟩, hshMem, hEqFe⟩ := hmem1
                  have hfeEq : fe' = (shapeCheckExpr P cert feat fuel
                      (pfx ++ "_" ++ String.ofList (natDigits fi))
                      (repOf P cert feat sh)
                      (pfx ++ "_" ++ String.ofList (natDigits fi))).1 := by
                    have := congrArg (fun p => p.2.1) hEqFe
                    simpa using this.symm
                  rw [hfeEq] at evFe
                  have hshInFl : sh ∈ fl := by
                    have hzi := List.mem_zipIdx hshMem
                    have hlt : fi < fl.length := by simpa using hzi.2.1
                    have heq : sh = fl[fi] := by simpa using hzi.2.2
                    rw [heq]; exact List.getElem_mem hlt
                  have hshOk := hsc.2 (k, fl) hkMem sh hshInFl
                  exact shapeCheckExpr_heap specs fuel _ _ _ _ _ _ _ hshOk.2 evFe
                obtain ⟨rfl, hallEv⟩ := evalExpr_seqUnitList_inv hbr' hFieldPres
                have hfnmsEq : fnms = fl.zipIdx.map fun (_, fi) =>
                    pfx ++ "_" ++ String.ofList (natDigits fi) := by
                  simp [fnms, fieldChecks, List.map_map]
                have hfnmsNd : fnms.Nodup := by
                  rw [hfnmsEq]; exact nodup_fieldNames pfx fl
                have hfnmsLen : fnms.length = fl.length := by
                  simp [fnms, fieldChecks]
                have hwsFlLen : ws.length = fl.length := hwsLen.trans hfnmsLen
                have hBuild :
                    ∀ (k0 : Nat) (flSub : List Shape) (wsSub : List (SourceValue F))
                      (hlen : flSub.length = wsSub.length),
                      (∀ j, (hj : j < flSub.length) →
                        fl[k0 + j]? = some flSub[j] ∧ ws[k0 + j]? = some (wsSub[j]'(hlen ▸ hj))) →
                      ∃ vsSub : List Fir.Val,
                        vsSub.length = flSub.length ∧
                        TVRDataFields P cert feat h' d flSub vsSub wsSub := by
                  intro k0 flSub
                  induction flSub generalizing k0 with
                  | nil =>
                    intro wsSub hlen _
                    cases wsSub with
                    | nil => exact ⟨[], rfl, .nil⟩
                    | cons _ _ => simp at hlen
                  | cons sh rest ih =>
                    intro wsSub hlen hsub
                    cases wsSub with
                    | nil => simp at hlen
                    | cons w wRest =>
                      have h0 := hsub 0 (by simp)
                      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
                      have hshInFl : sh ∈ fl := List.mem_of_getElem? h0.1
                      have hshOk := hsc.2 (k, fl) hkMem sh hshInFl
                      have hk0Lt : k0 < fl.length := by
                        by_contra hge
                        have hnone : fl[k0]? = none := List.getElem?_eq_none (by omega)
                        rw [hnone] at h0; cases h0.1
                      let nm0 := pfx ++ "_" ++ String.ofList (natDigits k0)
                      have hnmGet : fnms[k0]? = some nm0 := by
                        rw [hfnmsEq, List.getElem?_map, List.getElem?_zipIdx]
                        simp [h0.1, nm0]
                      have hfeMem : (shapeCheckExpr P cert feat fuel nm0
                          (repOf P cert feat sh) nm0).1 ∈ fexprs := by
                        have hzMem : (sh, k0) ∈ fl.zipIdx := by
                          rw [List.mem_iff_getElem?]
                          exact ⟨k0, by rw [List.getElem?_zipIdx]; simp [h0.1]⟩
                        rw [List.mem_map]
                        refine ⟨(nm0, (shapeCheckExpr P cert feat fuel nm0 (repOf P cert feat sh) nm0).1,
                          (shapeCheckExpr P cert feat fuel nm0 (repOf P cert feat sh) nm0).2), ?_, rfl⟩
                        rw [List.mem_map]
                        exact ⟨(sh, k0), hzMem, rfl⟩
                      obtain ⟨vOut, ev0⟩ := hallEv _ hfeMem
                      have hlook0 : (fnms.zip ws ++ locals).find? (·.1 == nm0) = some (nm0, w) :=
                        find?_zip_append hfnmsNd hwsLen.symm hnmGet h0.2
                      have hne32 : repOf P cert feat sh ≠ .w32 := by
                        intro heq; rw [heq] at hshOk; simp [isNonOpaqueRep] at hshOk
                      have hne64 : repOf P cert feat sh ≠ .w64 := by
                        intro heq; rw [heq] at hshOk; simp [isNonOpaqueRep] at hshOk
                      obtain ⟨_, vHead, htvrHead⟩ :=
                        shapeCheckExpr_sound specs fuel nm0 (repOf P cert feat sh) nm0
                          (fnms.zip ws ++ locals) w vOut h' h' hshOk.2 hne32 hne64 hlook0 ev0
                      obtain ⟨vsRest, hvsRestLen, htvrRest⟩ :=
                        ih (k0 + 1) wRest (Nat.succ.inj hlen) fun j hj => by
                          have hj' := hsub (j + 1) (Nat.succ_lt_succ hj)
                          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hj'
                      have hnoPtr : dataFieldNeedsPtr P cert feat d (repOf P cert feat sh) = false := by
                        simpa using hshOk.1.1
                      exact ⟨vHead :: vsRest, congrArg Nat.succ hvsRestLen,
                        .consInline hnoPtr htvrHead htvrRest⟩
                obtain ⟨vs, hvsLen, htvrFields⟩ :=
                  hBuild 0 fl ws hwsFlLen.symm fun j hj => by
                    have hjWs : j < ws.length := hwsFlLen.symm ▸ hj
                    simp [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hjWs]
                let cInfo : CtorInfo :=
                  { key := k, tag := entry.tag, nobj := fl.length, nscalar := 0,
                    fieldKinds := List.replicate fl.length .shared }
                refine ⟨rfl, .ctor cInfo vs, ?_⟩
                simpa [cInfo, hkeyEq, Aiur.Generic.Instance.symbol] using
                  TVR.dataVal hsc.1.2 hd hkMem hget hkeyEq (hvsLen.trans harEq.symm) harEq.symm htvrFields
            | field _ | ptr _ _ | tuple _ =>
              simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hmp
  | _, _, .obj, _, _, _, _, _, _, hsc, _, _, _, _ => by simp [isShapeCheckableRep] at hsc

end ShapeCheckSound

/-! ## Section 5: Generic Backward `EvalFn` Soundness for `GuessLower` (`eval_guessWrapper_inv`) -/

section GuessWrapperBackward

variable {F : Type} [Field F] [DecidableEq F]

/-- Semantic meaning of the checker's accepted `Bool.true` result value. -/
def BoolTrueVal : BoolCheckKind → SourceValue F → Prop
  | .enumTrue ind ctorNm, v => v = .construct (enumQName ind) ctorNm []
  | .objTrue ctorNm, v => v = .construct objQName ctorNm []

omit [Field F] [DecidableEq F] in
private theorem find?_cons_of_ne {locals : Environment F Nat} {a b : String} {va vb : SourceValue F}
    (hne : a ≠ b) (h : locals.find? (·.1 == b) = some (b, vb)) :
    ((a, va) :: locals).find? (·.1 == b) = some (b, vb) := by
  have hbeq : (a == b) = false := beq_false_of_ne hne
  simp only [List.find?_cons, hbeq]
  exact h

private theorem eval_checkTail_inv {world : World F} {locals : Environment F Nat}
    {g : ResolvedGuess} {args : List (SourceValue F)} {yVal r : SourceValue F} {h h' : Heap F}
    (hLen : args.length = g.paramNames.length)
    (hLookParams : ∀ (i : Nat) nm v, g.paramNames[i]? = some nm → args[i]? = some v →
      locals.find? (·.1 == nm) = some (nm, v))
    (hLookY : locals.find? (·.1 == "g_y") = some ("g_y", yVal))
    (hcQual : qualifyName g.cName = qualified g.cName)
    (ev : EvalExpr world [] locals
      (qualifyExprF F
        (letE "g_ok" (callE g.cName (g.paramNames.map vE ++ [vE "g_y"]))
          (match g.boolCheck with
           | .enumTrue ind ctorNm =>
             seqE (.builtin (.assertEq (assertion "guess: checker returned false"))
                    [vE "g_ok", .construct (enumName ind) (some []) ctorNm []])
               (vE "g_y")
           | .objTrue ctorNm =>
             matchE (vE "g_ok")
               [(pC ctorNm [], vE "g_y"),
                (.wildcard, seqE (.builtin (.assertEq (assertion "guess: checker returned false"))
                  [litE 0, litE 1]) (vE "g_y"))]))) h r h') :
    r = yVal ∧
    ∃ okVal : SourceValue F,
      EvalFn world (qualified g.cName) (args ++ [yVal]) h okVal h' ∧
      BoolTrueVal g.boolCheck okVal := by
  simp only [letE, callE, qualifyExprF, qualifyExpr, qualifyPat, hcQual,
    Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map_append, List.map_cons, List.map_nil] at ev
  obtain ⟨vok, hm, evCall, evAfter⟩ := evalExpr_let_bind_inv ev
  obtain ⟨callArgs, hArgsEnd, evArgs, hCal⟩ := evalExpr_call_inv evCall
  have hArgsEq : callArgs = args ++ [yVal] ∧ hArgsEnd = h := by
    have hAll : ∀ (i : Nat) nm v, (g.paramNames ++ ["g_y"])[i]? = some nm →
        (args ++ [yVal])[i]? = some v → locals.find? (·.1 == nm) = some (nm, v) := by
      intro i nm v h1 h2
      by_cases hi : i < g.paramNames.length
      · have hiA : i < args.length := hLen.symm ▸ hi
        rw [List.getElem?_append_left hi] at h1
        rw [List.getElem?_append_left hiA] at h2
        exact hLookParams i nm v h1 h2
      · have hi0 : i - g.paramNames.length = 0 := by
          rw [List.getElem?_append_right (by omega)] at h1
          cases hsub : i - g.paramNames.length with
          | zero => rfl
          | succ m => simp [hsub] at h1
        rw [List.getElem?_append_right (by omega), hi0] at h1
        rw [List.getElem?_append_right (by omega), hLen, hi0] at h2
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
        subst h1 h2
        exact hLookY
    have hLenBoth : (g.paramNames ++ ["g_y"]).length = (args ++ [yVal]).length := by
      simp [hLen]
    have evArgs' : EvalArgs world [] locals
        (((g.paramNames ++ ["g_y"]).map vE).map (qualifyExprF F)) h callArgs hArgsEnd := by
      simpa only [List.map_append, List.map_cons, List.map_nil, List.map_map,
        Function.comp_def, qualifyExprF] using evArgs
    exact evalArgs_varList_inv hLenBoth hAll evArgs'
  obtain ⟨rfl, rfl⟩ := hArgsEq
  have hLookY' : (("g_ok", vok) :: locals).find? (·.1 == "g_y") = some ("g_y", yVal) :=
    find?_cons_of_ne (by decide) hLookY
  cases hbk : g.boolCheck with
  | enumTrue ind ctorNm =>
    simp only [hbk, seqE, vE, qualifyExpr, qualifyPat, qualifyName_enumName,
      Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evAfter
    obtain ⟨_, _, evAss, evRet⟩ := evalExpr_let_wildcard_inv evAfter
    obtain ⟨vl, vr, _, evl, evr, hEqBool, _⟩ := evalExpr_assertEq_inv evAss
    obtain ⟨hvl, rfl⟩ := evalExpr_var_eq (v := vok) rfl evl
    obtain ⟨hvr, rfl⟩ := evalExpr_construct0_inv evr
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hLookY' evRet
    exact ⟨rfl, _, hCal, by unfold BoolTrueVal; rw [← hvl, hEqBool, hvr]⟩
  | objTrue ctorNm =>
    simp only [hbk, matchE, pC, seqE, vE, litE, qualifyExpr, qualifyPat,
      qualifyTy, Lower.objTy, Lower.qualifyName_obj,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
      Nat.cast_zero, Nat.cast_one] at evAfter
    cases evAfter with
    | matchValue evs hsel hbr =>
      obtain ⟨hvok, rfl⟩ := evalExpr_var_eq (v := vok) rfl evs
      rw [hvok] at hsel
      obtain ⟨pat, hmem, hmp⟩ := selectArm_mem hsel
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases vok with
        | construct en ctor ws =>
          simp only [World.matchPattern, matchPatternWith, constructorName,
            Aiur.Generic.Ty.subst, Aiur.Generic.Ty.toCore, List.length_nil] at hmp
          split at hmp
          · simp [pure, Except.pure] at hmp
          · rename_i hok
            simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hok
            obtain ⟨⟨rfl, rfl⟩, hlen0⟩ := hok
            have hwsNil : ws = [] := List.eq_nil_of_length_eq_zero hlen0.symm
            subst hwsNil
            simp only [List.attach_nil, matchListWith, pure, Except.pure, bind, Except.bind,
              Except.ok.injEq, Option.some.injEq] at hmp
            subst hmp
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hLookY' hbr
            exact ⟨rfl, _, hCal, rfl⟩
        | field _ | ptr _ _ | tuple _ =>
          simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hmp
      · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
          Except.ok.injEq, Option.some.injEq] at hmp
        subst hmp
        obtain ⟨_, _, hass, _⟩ := evalExpr_let_wildcard_inv hbr
        obtain ⟨_, _, _, e0, e1, h01, _⟩ := evalExpr_assertEq_inv hass
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e1
        exact False.elim (zero_ne_one (Value.field.inj h01))

/-- **Generic Backward `EvalFn` Soundness Theorem for `GuessLower` (`eval_guessWrapper_inv`)**:
For ANY `EvalFn` derivation of a `GuessLower`-rewritten guess subject `g.fName`
(with `hint` returning ANY arbitrary constant from an untrusted host!), BOTH:
1. **U4 Canonicality & Shape Bounds**: `∃ v : Fir.Val, TVR P cert feat h' g.retRep v r`, AND
2. **Checker Acceptance**: `∃ hKey okVal, EvalFn world (qualified g.cName) (args ++ [r]) hKey okVal h' ∧
     BoolTrueVal g.boolCheck okVal`. -/
theorem eval_guessWrapper_inv {world : World F} {P : Program} {cert : ShapeCert} {feat : Features}
    (specs : ShapeCheckSpecs world) (g : ResolvedGuess)
    (hShapeOk : isShapeCheckableRep P cert feat (cert.datas.length + 2) g.retRep = true)
    (hNd : g.paramNames.Nodup)
    (hNoG : "g_y" ∉ g.paramNames ∧ "g_raw" ∉ g.paramNames)
    (hcQual : qualifyName g.cName = qualified g.cName)
    (hFn : WorldHasFn world (qualified g.fName) g.paramNames
      (qualifyExprF F (guessWrapperBody P cert feat g).1))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world (qualified g.fName) args h r h') :
    (∃ v : Fir.Val, TVR P cert feat h' g.retRep v r) ∧
    (∃ hKey okVal,
      EvalFn world (qualified g.cName) (args ++ [r]) hKey okVal h' ∧
      BoolTrueVal g.boolCheck okVal) := by
  obtain ⟨hLen, body⟩ := evalFn_plain_inv hFn
    (by rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_guessWrapperBody P cert feat g) ev
  have hBaseParams : ∀ (i : Nat) nm v, g.paramNames[i]? = some nm → args[i]? = some v →
      (g.paramNames.zip args).find? (·.1 == nm) = some (nm, v) :=
    fun i nm v h1 h2 => find?_zip_exact hNd hLen.symm h1 h2
  have hNeGY : ∀ nm, nm ∈ g.paramNames → "g_y" ≠ nm := fun nm hmem heq => hNoG.1 (heq ▸ hmem)
  have hNeGRaw : ∀ nm, nm ∈ g.paramNames → "g_raw" ≠ nm := fun nm hmem heq => hNoG.2 (heq ▸ hmem)
  unfold guessWrapperBody at body
  cases hret : g.retRep with
  | w32 =>
    simp only [hret] at body
    rw [letE, qualifyExprF, qualifyExpr, qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at body
    obtain ⟨vRaw, hKey, _, k1⟩ := evalExpr_let_bind_inv body
    rw [letE, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at k1
    obtain ⟨vY, hFrom, evFrom, k2⟩ := evalExpr_let_bind_inv k1
    obtain ⟨hhEq, vFir, htvrY⟩ :=
      fromRawExpr_sound (P := P) (cert := cert) (feat := feat) specs
        (rawVal := vRaw) rfl (Or.inl rfl) evFrom
    subst hhEq
    have hLookP : ∀ (i : Nat) nm v, g.paramNames[i]? = some nm → args[i]? = some v →
        (("g_y", vY) :: ("g_raw", vRaw) :: g.paramNames.zip args).find? (·.1 == nm) = some (nm, v) := by
      intro i nm v h1 h2
      have hmem := List.mem_of_getElem? h1
      exact find?_cons_of_ne (hNeGY nm hmem)
        (find?_cons_of_ne (hNeGRaw nm hmem) (hBaseParams i nm v h1 h2))
    obtain ⟨rfl, okVal, hChkCal, hBoolOk⟩ :=
      eval_checkTail_inv (yVal := vY) hLen hLookP rfl hcQual k2
    refine ⟨⟨vFir, ?_⟩, ⟨_, okVal, hChkCal, hBoolOk⟩⟩
    exact TVR_heap_indep_of_shapeCheckable (hret ▸ hShapeOk) htvrY
  | w64 =>
    simp only [hret] at body
    rw [letE, qualifyExprF, qualifyExpr, qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at body
    obtain ⟨vRaw, hKey, _, k1⟩ := evalExpr_let_bind_inv body
    rw [letE, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at k1
    obtain ⟨vY, hFrom, evFrom, k2⟩ := evalExpr_let_bind_inv k1
    obtain ⟨hhEq, vFir, htvrY⟩ :=
      fromRawExpr_sound (P := P) (cert := cert) (feat := feat) specs
        (rawVal := vRaw) rfl (Or.inr rfl) evFrom
    subst hhEq
    have hLookP : ∀ (i : Nat) nm v, g.paramNames[i]? = some nm → args[i]? = some v →
        (("g_y", vY) :: ("g_raw", vRaw) :: g.paramNames.zip args).find? (·.1 == nm) = some (nm, v) := by
      intro i nm v h1 h2
      have hmem := List.mem_of_getElem? h1
      exact find?_cons_of_ne (hNeGY nm hmem)
        (find?_cons_of_ne (hNeGRaw nm hmem) (hBaseParams i nm v h1 h2))
    obtain ⟨rfl, okVal, hChkCal, hBoolOk⟩ :=
      eval_checkTail_inv (yVal := vY) hLen hLookP rfl hcQual k2
    refine ⟨⟨vFir, ?_⟩, ⟨_, okVal, hChkCal, hBoolOk⟩⟩
    exact TVR_heap_indep_of_shapeCheckable (hret ▸ hShapeOk) htvrY
  | irr | nat _ | w8 | w16 | «enum» _ | data _ | obj =>
    simp only [hret] at body
    rw [hret] at hShapeOk
    rw [letE, qualifyExprF, qualifyExpr, qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at body
    obtain ⟨vY, hKey, _, k1⟩ := evalExpr_let_bind_inv body
    rw [seqE, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at k1
    obtain ⟨vChk, hChk, evChk, k2⟩ := evalExpr_let_wildcard_inv k1
    have hne32 : g.retRep ≠ .w32 := by rw [hret]; intro h; cases h
    have hne64 : g.retRep ≠ .w64 := by rw [hret]; intro h; cases h
    have evChk' : EvalExpr world [] (("g_y", vY) :: g.paramNames.zip args)
        (qualifyExprF F (shapeCheckExpr P cert feat (cert.datas.length + 2) "g_f" g.retRep "g_y").1)
        hKey vChk hChk := by
      rw [hret]; exact evChk
    obtain ⟨hhEq, vFir, htvrY⟩ :=
      shapeCheckExpr_sound specs (cert.datas.length + 2) "g_f" g.retRep "g_y"
        (("g_y", vY) :: g.paramNames.zip args) vY vChk hKey hChk
        (by rw [hret]; exact hShapeOk) hne32 hne64 rfl evChk'
    subst hhEq
    have hLookP : ∀ (i : Nat) nm v, g.paramNames[i]? = some nm → args[i]? = some v →
        (("g_y", vY) :: g.paramNames.zip args).find? (·.1 == nm) = some (nm, v) := by
      intro i nm v h1 h2
      have hmem := List.mem_of_getElem? h1
      exact find?_cons_of_ne (hNeGY nm hmem) (hBaseParams i nm v h1 h2)
    obtain ⟨rfl, okVal, hChkCal, hBoolOk⟩ :=
      eval_checkTail_inv (yVal := vY) hLen hLookP rfl hcQual k2
    refine ⟨⟨vFir, ?_⟩, ⟨_, okVal, hChkCal, hBoolOk⟩⟩
    exact TVR_heap_indep_of_shapeCheckable hShapeOk (hret ▸ htvrY)

end GuessWrapperBackward

/-! ## Section 5b: Forward Simulation of `shapeCheckExpr` & `guessWrapperBody` (`S3-4`) -/

section GuessWrapperForward

variable {F : Type} [Field F] [DecidableEq F]

/-- Constructive converse of `WorldHasFn`: calling `world.prepare name args` with the
expected arity produces the empty type environment, parameter bindings, and `body`. -/
def WorldProvidesFn (world : World F) (name : String) (paramNames : List String)
    (body : Aiur.Generic.Expr F) : Prop :=
  ∀ args, args.length = paramNames.length →
    world.prepare name args = .ok ([], paramNames.zip args, body)

/-- Forward operational contracts for the range-check and word-conversion helpers invoked by
`GuessLower`'s `shapeCheckExpr`, `toRawExpr`, and `fromRawExpr`.
Discharged directly from `PartialEvalProof.evalFn_check_u*_mk` / `evalFn_sub_borrow_56_mk`
and the `UInt8`/`UInt32`/`UInt64` library forward specifications. -/
structure ShapeCheckFwdSpecs (world : World F) : Prop where
  check_u8_fwd : ∀ (n : Nat) (h : Heap F), n < 256 →
    EvalFn world (qualified "check_u8") [.field (n : F)] h (.tuple []) h
  check_u16_fwd : ∀ (n : Nat) (h : Heap F), n < 65536 →
    EvalFn world (qualified "check_u16") [.field (n : F)] h (.tuple []) h
  check_u24_fwd : ∀ (n : Nat) (h : Heap F), n < 16777216 →
    EvalFn world (qualified "check_u24") [.field (n : F)] h (.tuple []) h
  check_u56_fwd : ∀ (n : Nat) (h : Heap F), n < natLimit →
    EvalFn world (qualified "check_u56") [.field (n : F)] h (.tuple []) h
  sub_borrow_56_fwd : ∀ (a b : Nat) (h : Heap F), a < natLimit → b < natLimit →
    EvalFn world (qualified "sub_borrow_56") [.field (a : F), .field (b : F)] h
      (.tuple [.field ((a - b : Nat) : F), .field (if b ≤ a then (1 : F) else 0)]) h
  u32_to_bytes_fwd : ∀ (n : Nat) (w : SourceValue F) (h : Heap F), isU32Val n w →
    EvalFn world "UInt32::to_bytes" [w] h w h
  u8_to_field_fwd : ∀ (b : Nat) (h : Heap F), b < 256 →
    EvalFn world "UInt8::to_field" [.field (b : F)] h (.field (b : F)) h
  u32_from_fields_fwd : ∀ (n : Nat) (w : SourceValue F) (h : Heap F), isU32Val n w →
    EvalFn world "UInt32::from_fields" [w] h w h
  u64_from_fields_fwd : ∀ (n : Nat) (w : SourceValue F) (h : Heap F), isU64Val n w →
    EvalFn world "UInt64::from_fields" [w] h w h

/-- Constructor names `ctorNameOf idx k` encode `idx` injectively. -/
theorem ctorNameOf_idx_inj {i j : Nat} {k1 k2 : CtorKey}
    (h : ctorNameOf i k1 = ctorNameOf j k2) : i = j := by
  have h1 := congrArg String.toList h
  cases k1 <;> cases k2 <;> simp only [ctorNameOf, String.toList_ofList, List.cons.injEq] at h1
  all_goals
    first
    | exact absurd h1.1 (by decide)
    | (apply localName_inj; unfold localName; rw [h1.2])

private theorem ctorEntryAux_of_getElem?_nodup :
    ∀ (start : Nat) (l : List IxCC.Lam.CtorInfo) (idx : Nat) (e : IxCC.Lam.CtorInfo),
      (l.map (·.key)).Nodup →
      l[idx]? = some e →
      Lower.ctorEntryAux start l e.key = some (start + idx, e)
  | _, [], _, _, _, hget => by simp at hget
  | start, e0 :: rest, 0, e, _, hget => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    simp [Lower.ctorEntryAux]
  | start, e0 :: rest, idx + 1, e, hnd, hget => by
    simp only [List.getElem?_cons_succ] at hget
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hmem : e.key ∈ rest.map (·.key) :=
      List.mem_map.mpr ⟨e, List.mem_of_getElem? hget, rfl⟩
    have hne : e0.key ≠ e.key := fun heq => hnd.1 (heq ▸ hmem)
    have hbeq : (e0.key == e.key) = false := beq_false_of_ne hne
    simp only [Lower.ctorEntryAux, hbeq, Bool.false_eq_true, ↓reduceIte]
    have ih := ctorEntryAux_of_getElem?_nodup (start + 1) rest idx e hnd.2 hget
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

/-- Under distinct constructor keys in `P.ctors`, `P.ctors[idx]? = some e` determines
`Lower.ctorEntry? P e.key = some (idx, e)`. -/
theorem ctorEntry?_of_getElem?_nodup {P : Program}
    (hnd : (P.ctors.map (·.key)).Nodup) {idx : Nat} {e : IxCC.Lam.CtorInfo}
    (hget : P.ctors[idx]? = some e) :
    Lower.ctorEntry? P e.key = some (idx, e) := by
  simpa [Lower.ctorEntry?] using ctorEntryAux_of_getElem?_nodup 0 P.ctors idx e hnd hget

omit [DecidableEq F] in
mutual

/-- Every value satisfying `TVR` at a shape-checkable representation is pointer-free. -/
theorem TVR_pointerFree_of_shapeCheckable {P : Program} {cert : ShapeCert} {feat : Features} :
    ∀ {fuel : Nat} {r : Rep} {h : Heap F} {v : Fir.Val} {w : SourceValue F},
      isShapeCheckableRep P cert feat fuel r = true →
      TVR P cert feat h r v w →
      w.pointerFree = true
  | _, .irr, _, _, _, _, .irr => by simp [Aiur.Value.pointerFree]
  | _, .nat _, _, _, _, _, .nat _ => by simp [Aiur.Value.pointerFree]
  | _, .w8, _, _, _, _, .w8 _ => by simp [Aiur.Value.pointerFree]
  | _, .w16, _, _, _, _, .w16 _ => by simp [Aiur.Value.pointerFree]
  | _, .w32, _, _, _, _, .w32 hw => by
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hw
    simp [Aiur.Value.pointerFree]
  | _, .w64, _, _, _, _, .w64 hw => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hw
    simp [Aiur.Value.pointerFree]
  | _, .enum _, _, _, _, _, .enumVal _ _ _ _ _ => by simp [Aiur.Value.pointerFree]
  | 0, .data _, _, _, _, hsc, _ => by simp [isShapeCheckableRep] at hsc
  | fuel + 1, .data d, h, _, _, hsc, .dataVal _ hdata hctor _ _ _ _ fields => by
    simp only [isShapeCheckableRep, hdata, Bool.and_eq_true, List.all_eq_true] at hsc
    have hfl := hsc.2 _ hctor
    simp only [Aiur.Value.pointerFree, List.all_eq_true, List.mem_map, id_eq]
    intro b ⟨w, hwMem, hwEq⟩
    rw [← hwEq]
    exact TVRDataFields_pointerFree_of_shapeCheckable fuel
      (fun sh hsh => by
        have h := hfl sh hsh
        simp only [Bool.not_eq_true'] at h
        exact ⟨h.1.1, h.2⟩) fields w hwMem
  | fuel + 1, .data d, _, _, _, hsc, .dataPtrVal hptr _ _ _ _ _ _ _ _ => by
    simp only [isShapeCheckableRep, hptr, Bool.not_true, Bool.and_false, Bool.false_and] at hsc
    cases hsc
  | _, .obj, _, _, _, hsc, _ => by simp [isShapeCheckableRep] at hsc

private theorem TVRDataFields_pointerFree_of_shapeCheckable
    {P : Program} {cert : ShapeCert} {feat : Features} {d : Nat} {h : Heap F} :
    ∀ (fuel : Nat) {fl : List Shape} {fs : List Fir.Val} {ws : List (SourceValue F)},
      (∀ sh ∈ fl, dataFieldNeedsPtr P cert feat d (repOf P cert feat sh) = false ∧
        isShapeCheckableRep P cert feat fuel (repOf P cert feat sh) = true) →
      TVRDataFields P cert feat h d fl fs ws →
      ∀ w ∈ ws, w.pointerFree = true
  | _, _, _, _, _, .nil, _, hm => by cases hm
  | fuel, _, _, _, hall, .consInline _ hd tl, w, hm => by
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact TVR_pointerFree_of_shapeCheckable (hall _ List.mem_cons_self).2 hd
    · exact TVRDataFields_pointerFree_of_shapeCheckable fuel
        (fun sh hsh => hall sh (List.mem_cons_of_mem _ hsh)) tl w hm'
  | _, _, _, _, hall, .consPtr hp _ _ _, _, _ => by
    have h0 := (hall _ List.mem_cons_self).1
    rw [hp] at h0; cases h0

end

omit [Field F] in
private theorem matchListWith_binds_fwd_gen {world : World F} {heap : Heap F}
    {l0 : List (Aiur.Generic.Pattern F)} :
    ∀ (ps : List { p : Aiur.Generic.Pattern F // p ∈ l0 })
      {nms : List String} {ws : List (SourceValue F)},
      ps.map Subtype.val = nms.map Aiur.Generic.Pattern.bind →
      nms.length = ws.length →
      matchListWith
        (fun pat val => matchPatternWith world.constant world.constDepth [] heap pat.val val)
        ps ws = .ok (some (nms.zip ws))
  | [], [], [], _, _ => rfl
  | [], [], _ :: _, _, hlen => by simp at hlen
  | [], _ :: _, _, hmap, _ => by simp at hmap
  | _ :: _, [], _, hmap, _ => by simp at hmap
  | ⟨_, _⟩ :: _, _ :: _, [], _, hlen => by simp at hlen
  | ⟨p, _⟩ :: ps, nm :: nms, w :: ws, hmap, hlen => by
    simp only [List.map_cons, List.cons.injEq] at hmap
    obtain ⟨rfl, hmap'⟩ := hmap
    have ih := matchListWith_binds_fwd_gen (world := world) (heap := heap) ps hmap' (Nat.succ.inj hlen)
    simp only [matchListWith, matchPatternWith, pure, Except.pure, bind, Except.bind, ih,
      List.singleton_append, List.zip_cons_cons]

omit [Field F] in
private theorem matchListWith_binds_fwd {world : World F} {heap : Heap F}
    {nms : List String} {ws : List (SourceValue F)}
    (hlen : nms.length = ws.length) :
    matchListWith
      (fun pat val => matchPatternWith world.constant world.constDepth [] heap pat.val val)
      (nms.map Aiur.Generic.Pattern.bind).attach ws = .ok (some (nms.zip ws)) := by
  have hval : (nms.map (Aiur.Generic.Pattern.bind (α := F))).attach.map Subtype.val =
      nms.map Aiur.Generic.Pattern.bind := by
    simpa using (List.attach_map_val (l := nms.map (Aiur.Generic.Pattern.bind (α := F))) (f := id))
  exact matchListWith_binds_fwd_gen _ hval hlen

omit [Field F] in
private theorem matchPattern_construct_binds_noErr {world : World F} {h : Heap F}
    {tyNm ctorNm : String} {fnms : List String} {v : SourceValue F} :
    ∃ o, world.matchPattern [] h
      (.construct (.named tyNm []) ctorNm (fnms.map Aiur.Generic.Pattern.bind)) v = .ok o := by
  cases v with
  | field _ | ptr _ _ | tuple _ =>
    exact ⟨none, by simp [World.matchPattern, matchPatternWith, pure, Except.pure]⟩
  | construct en c ws =>
    simp only [World.matchPattern, matchPatternWith, constructorName,
      Aiur.Generic.Ty.subst, Aiur.Generic.Ty.toCore, List.length_map]
    split
    · exact ⟨none, rfl⟩
    · rename_i hok
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hok
      exact ⟨some (fnms.zip ws), matchListWith_binds_fwd hok.2⟩

omit [Field F] in
private theorem matchPattern_construct_binds_some {world : World F} {h : Heap F}
    {tyNm ctorNm : String} {fnms : List String} {ws : List (SourceValue F)}
    (hlen : fnms.length = ws.length) :
    world.matchPattern [] h
      (.construct (.named tyNm []) ctorNm (fnms.map Aiur.Generic.Pattern.bind))
      (.construct tyNm ctorNm ws) = .ok (some (fnms.zip ws)) := by
  simp only [World.matchPattern, matchPatternWith, constructorName,
    Aiur.Generic.Ty.subst, Aiur.Generic.Ty.toCore, Aiur.Generic.Instance.symbol,
    List.map_nil, List.isEmpty_nil, List.length_map, hlen, bne_self_eq_false,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind]
  exact matchListWith_binds_fwd hlen

omit [Field F] in
private theorem selectArm_pure_fwd {world : World F} {h : Heap F} {v : SourceValue F}
    {bindsStar : Environment F Nat} {bodyStar : Aiur.Generic.Expr F} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)},
      (∀ a ∈ arms, ∃ o, world.matchPattern [] h a.1 v = .ok o) →
      (∃ p, (p, bodyStar) ∈ arms ∧ world.matchPattern [] h p v = .ok (some bindsStar)) →
      (∀ p b binds, (p, b) ∈ arms → world.matchPattern [] h p v = .ok (some binds) →
        binds = bindsStar ∧ b = bodyStar) →
      SourceSemantics.selectArm world [] h v arms = .ok (some (bindsStar, bodyStar))
  | [], _, ⟨_, hmem, _⟩, _ => by cases hmem
  | (p, b) :: rest, hnoErr, ⟨pStar, hmemStar, hmatchStar⟩, huniq => by
    obtain ⟨o, ho⟩ := hnoErr (p, b) List.mem_cons_self
    cases o with
    | some binds =>
      obtain ⟨rfl, rfl⟩ := huniq p b binds List.mem_cons_self ho
      simp [SourceSemantics.selectArm, ho, pure, Except.pure, bind, Except.bind]
    | none =>
      have hmemRest : (pStar, bodyStar) ∈ rest := by
        rcases List.mem_cons.mp hmemStar with hEq | hIn
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          rw [ho] at hmatchStar; cases hmatchStar
        · exact hIn
      have ih := selectArm_pure_fwd (arms := rest)
        (fun a ha => hnoErr a (List.mem_cons_of_mem _ ha))
        ⟨pStar, hmemRest, hmatchStar⟩
        (fun p' b' binds' hmem' hm' => huniq p' b' binds' (List.mem_cons_of_mem _ hmem') hm')
      simp [SourceSemantics.selectArm, ho, ih, bind, Except.bind]

private theorem evalExpr_seqUnitList_fwd {world : World F} {locals : Environment F Nat} :
    ∀ {es : List Expr} {h : Heap F},
      (∀ e ∈ es, EvalExpr world [] locals (qualifyExprF F e) h (.tuple []) h) →
      EvalExpr world [] locals (qualifyExprF F (seqUnitList es)) h (.tuple []) h
  | [], _, _ => by
    simp only [seqUnitList, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
    exact .tuple .nil
  | [e], _, hall => hall e List.mem_cons_self
  | e1 :: e2 :: rest, _, hall => by
    simp only [seqUnitList, seqE, qualifyExprF, qualifyExpr, qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
    refine .letValue (bindings := []) (hall e1 List.mem_cons_self)
      (by simp [World.matchPattern, matchPatternWith, pure, Except.pure]) ?_
    simpa only [List.nil_append, qualifyExprF] using
      evalExpr_seqUnitList_fwd (es := e2 :: rest) (fun x hx => hall x (List.mem_cons_of_mem _ hx))

private theorem evalArgs_varList_fwd {world : World F} {locals : Environment F Nat} {h : Heap F} :
    ∀ {nms : List String} {vals : List (SourceValue F)},
      nms.length = vals.length →
      (∀ (i : Nat) nm v, nms[i]? = some nm → vals[i]? = some v →
        locals.find? (·.1 == nm) = some (nm, v)) →
      EvalArgs world [] locals ((nms.map vE).map (qualifyExprF F)) h vals h
  | [], [], _, _ => .nil
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | nm :: nms, v :: vals, hlen, hlook => by
    simp only [List.map_cons, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    exact .cons (.var (hlook 0 nm v rfl rfl))
      (evalArgs_varList_fwd (Nat.succ.inj hlen) (fun i nm' v' h1 h2 => hlook (i + 1) nm' v' h1 h2))

/-- **Forward Simulation of `shapeCheckExpr` (`shapeCheckExpr_fwd`, `S3-4`)**:
For every shape-checkable representation `r` and every value `(v, yVal)` related by
`TVR P cert feat h r v yVal`, `shapeCheckExpr` evaluates forward to `()` without
modifying the heap! -/
theorem shapeCheckExpr_fwd {world : World F} {P : Program} {cert : ShapeCert} {feat : Features}
    (specs : ShapeCheckFwdSpecs world)
    (hWF : cert.WF)
    (hCtorsNd : (P.ctors.map (·.key)).Nodup) :
    ∀ (fuel : Nat) (pfx : String) (r : Rep) (yNm : String)
      (locals : Environment F Nat) (v : Fir.Val) (yVal : SourceValue F) (h : Heap F),
      isShapeCheckableRep P cert feat fuel r = true →
      TVR P cert feat h r v yVal →
      locals.find? (·.1 == yNm) = some (yNm, yVal) →
      EvalExpr world [] locals
        (qualifyExprF F (shapeCheckExpr P cert feat fuel pfx r yNm).1) h (.tuple []) h
  | _, _, .irr, yNm, locals, _, _, h, _, .irr, hlook => by
    simp only [shapeCheckExpr, vE, qualifyExprF, qualifyExpr, qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map]
    refine .letValue (bindings := []) (.var hlook) ?_ (.tuple .nil)
    simp [World.matchPattern, matchPatternWith, matchListWith, pure, Except.pure, bind, Except.bind]
  | _, _, .nat b, yNm, locals, _, _, h, _, .nat (n := n) hsmall, hlook => by
    unfold shapeCheckExpr
    dsimp only
    split
    · rename_i heq56
      have hbound : min b natLimit = natLimit := beq_iff_eq.mp heq56
      simp only [callE, vE, qualifyExprF, qualifyExpr, qualifyName_check_u56,
        Option.map_some, Aiur.Generic.Expr.map, List.map]
      refine .call (.cons (.var hlook) .nil) ?_
      simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
        specs.check_u56_fwd _ h (hbound ▸ hsmall)
    · split
      · rename_i heq8
        have hbound : min b natLimit = 256 := beq_iff_eq.mp heq8
        simp only [callE, vE, qualifyExprF, qualifyExpr, qualifyName_check_u8,
          Option.map_some, Aiur.Generic.Expr.map, List.map]
        refine .call (.cons (.var hlook) .nil) ?_
        simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
          specs.check_u8_fwd _ h (hbound ▸ hsmall)
      · split
        · rename_i heq16
          have hbound : min b natLimit = 65536 := beq_iff_eq.mp heq16
          simp only [callE, vE, qualifyExprF, qualifyExpr, qualifyName_check_u16,
            Option.map_some, Aiur.Generic.Expr.map, List.map]
          refine .call (.cons (.var hlook) .nil) ?_
          simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
            specs.check_u16_fwd _ h (hbound ▸ hsmall)
        · split
          · rename_i heq24
            have hbound : min b natLimit = 16777216 := beq_iff_eq.mp heq24
            simp only [callE, vE, qualifyExprF, qualifyExpr, qualifyName_check_u24,
              Option.map_some, Aiur.Generic.Expr.map, List.map]
            refine .call (.cons (.var hlook) .nil) ?_
            simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
              specs.check_u24_fwd _ h (hbound ▸ hsmall)
          · rename_i hne56 _ _ _
            have hbLt : min b natLimit < natLimit := by
              have hle := Nat.min_le_right b natLimit
              have hne : min b natLimit ≠ natLimit := by simpa using hne56
              omega
            have hnLt : _ < natLimit := Nat.lt_trans hsmall hbLt
            have hNotLe : ¬ (min b natLimit ≤ _) := Nat.not_le.mpr hsmall
            simp only [seqE, callE, vE, litE, qualifyExprF, qualifyExpr, qualifyPat,
              qualifyName_check_u56, qualifyName_sub_borrow_56,
              Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
              Nat.cast_zero]
            refine .letValue (input := .tuple []) (middle := h) (bindings := [])
              (.call (.cons (.var hlook) .nil) ?_)
              (by simp [World.matchPattern, matchPatternWith, pure, Except.pure]) ?_
            · simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
                specs.check_u56_fwd _ h hnLt
            · simp only [List.nil_append]
              refine .letValue
                (input := .tuple [.field ((n - min b natLimit : Nat) : F), .field (0 : F)])
                (middle := h) (bindings := [("g_ge", .field (0 : F))])
                (.call (.cons (.var hlook) (.cons .literal .nil)) ?_) ?_ ?_
              · have hsub := specs.sub_borrow_56_fwd n (min b natLimit) h hnLt hbLt
                rw [ite_eq_right hNotLe] at hsub
                simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using hsub
              · simp [World.matchPattern, matchPatternWith, matchListWith,
                  pure, Except.pure, bind, Except.bind]
              · refine .builtin (.cons (.var (value := .field (0 : F)) rfl) (.cons .literal .nil)) ?_
                simp [Aiur.Generic.Builtin.apply, Aiur.evalAssertEq, Aiur.Value.pointerFree]
  | _, _, .w8, yNm, locals, _, _, h, _, .w8 hsmall, hlook => by
    simp only [shapeCheckExpr, callE, vE, qualifyExprF, qualifyExpr, qualifyName_check_u8,
      Option.map_some, Aiur.Generic.Expr.map, List.map]
    refine .call (.cons (.var hlook) .nil) ?_
    simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
      specs.check_u8_fwd _ h hsmall
  | _, _, .w16, yNm, locals, _, _, h, _, .w16 hsmall, hlook => by
    simp only [shapeCheckExpr, callE, vE, qualifyExprF, qualifyExpr, qualifyName_check_u16,
      Option.map_some, Aiur.Generic.Expr.map, List.map]
    refine .call (.cons (.var hlook) .nil) ?_
    simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
      specs.check_u16_fwd _ h hsmall
  | _, _, .w32, _, _, _, _, _, _, .w32 _, _ => by
    simp only [shapeCheckExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
    exact .tuple .nil
  | _, _, .w64, _, _, _, _, _, _, .w64 _, _ => by
    simp only [shapeCheckExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map]
    exact .tuple .nil
  | _, _, .enum ind, yNm, locals, _, _, h, _,
      .enumVal henum hmem atIdx keyEq harity, hlook => by
    rename_i ks c idx entry
    have hce : Lower.ctorEntry? P c.key = some (idx, entry) := by
      rw [← keyEq]; exact ctorEntry?_of_getElem?_nodup hCtorsNd atIdx
    let arms : List (Pat × Expr) := ks.filterMap fun k =>
      (Lower.ctorEntry? P k).map fun (idx', e') =>
        (.construct (.named (enumName ind) []) (ctorNameOf idx' e'.key) [], .tuple [])
    have hArmMem : (.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) [], .tuple []) ∈ arms := by
      rw [List.mem_filterMap]
      exact ⟨c.key, hmem, by simp [hce]⟩
    have hNonEmpty : arms.isEmpty = false := by
      cases hEq : arms with
      | nil => rw [hEq] at hArmMem; cases hArmMem
      | cons _ _ => rfl
    unfold shapeCheckExpr
    simp only [henum]
    change EvalExpr world [] locals
      (qualifyExprF F (if arms.isEmpty then (trapE "guess: empty enum", ({} : Demand)) else (matchE (vE yNm) arms, ({} : Demand))).1)
      h (.tuple []) h
    rw [hNonEmpty]
    simp only [Bool.false_eq_true, ↓reduceIte, matchE, vE, qualifyExprF, qualifyExpr,
      Aiur.Generic.Expr.map]
    let qArms := (arms.map fun (p, b) => (qualifyPat p, qualifyExpr b)).map
      fun (p, b) => (Aiur.Generic.Pattern.map (Nat.cast : Nat → F) p,
                     Aiur.Generic.Expr.map (Nat.cast : Nat → F) b)
    have hSel : SourceSemantics.selectArm world [] h
        (.construct (enumQName ind) (ctorNameOf idx c.key) []) qArms =
        .ok (some ([], .tuple [])) := by
      refine selectArm_pure_fwd ?_ ?_ ?_
      · intro a ha
        simp only [qArms, List.mem_map] at ha
        obtain ⟨⟨p1, b1⟩, ⟨⟨p0, b0⟩, h0, hEq0⟩, rfl⟩ := ha
        rw [List.mem_filterMap] at h0
        obtain ⟨k, _, hMap⟩ := h0
        cases hce' : Lower.ctorEntry? P k with
        | none => simp [hce'] at hMap
        | some ce' =>
          rcases ce' with ⟨idx', e'⟩
          simp only [hce', Option.map_some, Option.some.injEq] at hMap
          obtain ⟨rfl, _⟩ := Prod.mk.inj hMap
          obtain ⟨rfl, _⟩ := Prod.mk.inj hEq0
          simpa [qualifyPat, qualifyTy, qualifyName_enumName, Aiur.Generic.Pattern.map] using
            (matchPattern_construct_binds_noErr (world := world) (h := h)
              (tyNm := enumQName ind) (ctorNm := ctorNameOf idx' e'.key) (fnms := [])
              (v := .construct (enumQName ind) (ctorNameOf idx c.key) []))
      · refine ⟨.construct (.named (enumQName ind) []) (ctorNameOf idx c.key) [], ?_, ?_⟩
        · simp only [qArms, List.mem_map]
          refine ⟨(qualifyPat (.construct (.named (enumName ind) []) (ctorNameOf idx entry.key) []),
                   qualifyExpr (.tuple [])), ⟨_, hArmMem, rfl⟩, ?_⟩
          simp [qualifyPat, qualifyTy, qualifyName_enumName, qualifyExpr, keyEq,
            Aiur.Generic.Pattern.map, Aiur.Generic.Expr.map]
        · simpa using (matchPattern_construct_binds_some (world := world) (h := h)
            (tyNm := enumQName ind) (ctorNm := ctorNameOf idx c.key) (fnms := []) (ws := []) rfl)
      · intro p b binds ha hmp
        simp only [qArms, List.mem_map] at ha
        obtain ⟨⟨p1, b1⟩, ⟨⟨p0, b0⟩, h0, hEq0⟩, hEq1⟩ := ha
        rw [List.mem_filterMap] at h0
        obtain ⟨k, _, hMap⟩ := h0
        cases hce' : Lower.ctorEntry? P k with
        | none => simp [hce'] at hMap
        | some ce' =>
          rcases ce' with ⟨idx', e'⟩
          simp only [hce', Option.map_some, Option.some.injEq] at hMap
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hMap
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq0
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq1
          simp only [qualifyPat, qualifyTy, qualifyName_enumName, qualifyExpr,
            Aiur.Generic.Pattern.map, Aiur.Generic.Expr.map, List.map] at hmp ⊢
          simp only [World.matchPattern, matchPatternWith, constructorName,
            Aiur.Generic.Ty.subst, Aiur.Generic.Ty.toCore, List.length_nil] at hmp
          split at hmp
          · simp [pure, Except.pure] at hmp
          · simp only [List.attach_nil, matchListWith, pure, Except.pure, bind, Except.bind,
              Except.ok.injEq, Option.some.injEq] at hmp
            exact ⟨hmp.symm, trivial⟩
    refine .matchValue (.var hlook) hSel ?_
    exact .tuple .nil
  | 0, _, .data _, _, _, _, _, _, hsc, _, _ => by simp [isShapeCheckableRep] at hsc
  | fuel + 1, pfx, .data d, yNm, locals, _, _, h, hsc,
      .dataPtrVal hptr _ _ _ _ _ _ _ _, _ => by
    simp only [isShapeCheckableRep, hptr, Bool.not_true, Bool.and_false, Bool.false_and] at hsc
    cases hsc
  | fuel + 1, pfx, .data d, yNm, locals, _, _, h, hsc,
      .dataVal hnoPtr hdata hctor atIdx keyEq arityEq flLen fields, hlook => by
    rename_i D c fl idx entry fs ws
    have hsc0 := hsc
    simp only [isShapeCheckableRep, hdata, Bool.and_eq_true, List.all_eq_true] at hsc0
    have hce : Lower.ctorEntry? P c.key = some (idx, entry) := by
      rw [← keyEq]; exact ctorEntry?_of_getElem?_nodup hCtorsNd atIdx
    let mkFieldChecks (fl0 : List Shape) : List (String × Expr × Demand) :=
      fl0.zipIdx.map fun (sh, fi) =>
        let fnm := pfx ++ "_" ++ String.ofList (Lower.natDigits fi)
        let fr := repOf P cert feat sh
        let (fe, fd) := shapeCheckExpr P cert feat fuel fnm fr fnm
        (fnm, fe, fd)
    let armPairs : List ((Pat × Expr) × Demand) := D.ctors.filterMap fun (k, fl0) =>
      (Lower.ctorEntry? P k).map fun (idx0, e0) =>
        let fieldChecks := mkFieldChecks fl0
        let pat : Pat := .construct (.named (dataName d) []) (ctorNameOf idx0 e0.key)
          (fieldChecks.map fun (fnm, _, _) => .bind fnm)
        let body := seqUnitList (fieldChecks.map fun (_, fe, _) => fe)
        let dem := fieldChecks.foldl (init := ({} : Demand)) fun acc (_, _, fd) => mergeDemand acc fd
        ((pat, body), dem)
    let fcStar := mkFieldChecks fl
    let fnmsStar := fcStar.map fun (fnm, _, _) => fnm
    let patStar : Pat := .construct (.named (dataName d) []) (ctorNameOf idx entry.key)
      (fnmsStar.map .bind)
    let bodyStar : Expr := seqUnitList (fcStar.map fun (_, fe, _) => fe)
    let demStar : Demand := fcStar.foldl (init := ({} : Demand)) fun acc (_, _, fd) => mergeDemand acc fd
    have hArmPairMem : ((patStar, bodyStar), demStar) ∈ armPairs := by
      rw [List.mem_filterMap]
      refine ⟨(c.key, fl), hctor, ?_⟩
      simp only [hce, Option.map_some, Option.some.injEq, patStar, bodyStar, demStar,
        fnmsStar, fcStar, mkFieldChecks, List.map_map]
      rfl
    have hNonEmpty : armPairs.isEmpty = false := by
      cases hEq : armPairs with
      | nil => rw [hEq] at hArmPairMem; cases hArmPairMem
      | cons _ _ => rfl
    have hWsLen : ws.length = fl.length := by
      have hl := fields.length_eq
      omega
    have hFnmsLen : fnmsStar.length = ws.length := by
      simp [fnmsStar, fcStar, mkFieldChecks, hWsLen]
    unfold shapeCheckExpr
    simp only [hdata]
    change EvalExpr world [] locals
      (qualifyExprF F
        (if armPairs.isEmpty then (trapE "guess: empty data", ({} : Demand))
         else (matchE (vE yNm) (armPairs.map Prod.fst),
               armPairs.foldl (init := ({} : Demand)) fun acc (_, d1) => mergeDemand acc d1)).1)
      h (.tuple []) h
    rw [hNonEmpty]
    simp only [Bool.false_eq_true, ↓reduceIte, matchE, vE, qualifyExprF, qualifyExpr,
      Aiur.Generic.Expr.map]
    let qArms := ((armPairs.map Prod.fst).map fun (p, b) => (qualifyPat p, qualifyExpr b)).map
      fun (p, b) => (Aiur.Generic.Pattern.map (Nat.cast : Nat → F) p,
                     Aiur.Generic.Expr.map (Nat.cast : Nat → F) b)
    have hSel : SourceSemantics.selectArm world [] h
        (.construct (dataQName d) (ctorNameOf idx c.key) ws) qArms =
        .ok (some (fnmsStar.zip ws, qualifyExprF F bodyStar)) := by
      refine selectArm_pure_fwd ?_ ?_ ?_
      · intro a ha
        simp only [qArms, List.mem_map] at ha
        obtain ⟨⟨p1, b1⟩, ⟨⟨p0, b0⟩, ⟨⟨arm0, _⟩, harm0, hEqArm0⟩, hEq0⟩, rfl⟩ := ha
        rw [List.mem_filterMap] at harm0
        obtain ⟨⟨k0, fl0⟩, _, hMap⟩ := harm0
        cases hce' : Lower.ctorEntry? P k0 with
        | none => simp [hce'] at hMap
        | some ce' =>
          rcases ce' with ⟨idx0, e0⟩
          simp only [hce', Option.map_some, Option.some.injEq] at hMap
          obtain ⟨hArmEq, _⟩ := Prod.mk.inj hMap
          subst hEqArm0
          obtain ⟨rfl, _⟩ := Prod.mk.inj hArmEq
          obtain ⟨rfl, _⟩ := Prod.mk.inj hEq0
          simpa [qualifyPat, qualifyTy, qualifyName_dataName, Aiur.Generic.Pattern.map,
            List.map_map, Function.comp_def] using
            (matchPattern_construct_binds_noErr (world := world) (h := h)
              (tyNm := dataQName d) (ctorNm := ctorNameOf idx0 e0.key)
              (fnms := (mkFieldChecks fl0).map fun (fnm, _, _) => fnm)
              (v := .construct (dataQName d) (ctorNameOf idx c.key) ws))
      · refine ⟨Aiur.Generic.Pattern.map (Nat.cast : Nat → F) (qualifyPat patStar), ?_, ?_⟩
        · simp only [qArms, List.mem_map]
          exact ⟨(qualifyPat patStar, qualifyExpr bodyStar),
            ⟨(patStar, bodyStar), ⟨((patStar, bodyStar), demStar), hArmPairMem, rfl⟩, rfl⟩, rfl⟩
        · simpa [patStar, keyEq, qualifyPat, qualifyTy, qualifyName_dataName,
            Aiur.Generic.Pattern.map, List.map_map, Function.comp_def] using
            (matchPattern_construct_binds_some (world := world) (h := h)
              (tyNm := dataQName d) (ctorNm := ctorNameOf idx c.key)
              (fnms := fnmsStar) (ws := ws) hFnmsLen)
      · intro p b binds ha hmp
        simp only [qArms, List.mem_map] at ha
        obtain ⟨⟨p1, b1⟩, ⟨⟨p0, b0⟩, ⟨⟨arm0, _⟩, harm0, hEqArm0⟩, hEq0⟩, hEq1⟩ := ha
        rw [List.mem_filterMap] at harm0
        obtain ⟨⟨k0, fl0⟩, hk0Mem, hMap⟩ := harm0
        cases hce' : Lower.ctorEntry? P k0 with
        | none => simp [hce'] at hMap
        | some ce' =>
          rcases ce' with ⟨idx0, e0⟩
          simp only [hce', Option.map_some, Option.some.injEq] at hMap
          obtain ⟨hArmEq, _⟩ := Prod.mk.inj hMap
          subst hEqArm0
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hArmEq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq0
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq1
          obtain ⟨hget0, hkey0⟩ := ctorEntry?_sound hce'
          simp only [qualifyPat, qualifyTy, qualifyName_dataName, Aiur.Generic.Pattern.map,
            List.map_map, Function.comp_def] at hmp
          simp only [World.matchPattern, matchPatternWith, constructorName,
            Aiur.Generic.Ty.subst, Aiur.Generic.Ty.toCore, List.length_map] at hmp
          split at hmp
          · simp [pure, Except.pure] at hmp
          · rename_i hok
            simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hok
            obtain ⟨⟨_, hCtorNmEq⟩, hLen0⟩ := hok
            have hIdxEq : idx = idx0 := ctorNameOf_idx_inj hCtorNmEq
            subst hIdxEq
            rw [atIdx, Option.some.injEq] at hget0
            subst hget0
            have hk0Eq : k0 = c.key := hkey0.symm.trans keyEq
            subst hk0Eq
            have hFlEq : fl0 = fl := hWF d D hdata c.key fl0 fl hk0Mem hctor
            subst hFlEq
            simp only [pure, Except.pure, bind, Except.bind] at hmp
            have hMatchBinds := matchListWith_binds_gen (nms := fnmsStar)
              ((mkFieldChecks fl0).map (fun x => Aiur.Generic.Pattern.bind (α := F) x.1)).attach
              (by
                simp [fnmsStar, fcStar, List.attach_map_subtype_val, List.map_map, Function.comp_def])
              hmp
            exact ⟨hMatchBinds.2, rfl⟩
    refine .matchValue (.var hlook) hSel ?_
    refine evalExpr_seqUnitList_fwd ?_
    intro fe hfe
    rw [List.mem_map] at hfe
    obtain ⟨⟨fnm, fe', fd'⟩, hmem1, rfl⟩ := hfe
    rw [List.mem_map] at hmem1
    obtain ⟨⟨sh, fi⟩, hshMem, hEqFe⟩ := hmem1
    have hzi := List.mem_zipIdx hshMem
    have hfiLt : fi < fl.length := by simpa using hzi.2.1
    have hshEq : sh = fl[fi] := by simpa using hzi.2.2
    have hfnmEq : fnm = pfx ++ "_" ++ String.ofList (natDigits fi) := by
      have := congrArg Prod.fst hEqFe
      simpa using this.symm
    have hfeEq : fe' = (shapeCheckExpr P cert feat fuel fnm (repOf P cert feat sh) fnm).1 := by
      have := congrArg (fun p => p.2.1) hEqFe
      simpa [hfnmEq] using this.symm
    rw [hfeEq]
    have hfnmsEq : fnmsStar = fl.zipIdx.map fun (_, fi') =>
        pfx ++ "_" ++ String.ofList (natDigits fi') := by
      simp [fnmsStar, fcStar, mkFieldChecks, List.map_map, Function.comp_def]
    have hfnmsNd : fnmsStar.Nodup := by
      rw [hfnmsEq]; exact nodup_fieldNames pfx fl
    have hfnmGet : fnmsStar[fi]? = some fnm := by
      rw [hfnmsEq, List.getElem?_map, List.getElem?_zipIdx]
      simp [List.getElem?_eq_getElem hfiLt, hfnmEq]
    have hflAll : ∀ sh' ∈ fl, dataFieldNeedsPtr P cert feat d (repOf P cert feat sh') = false ∧
        isShapeCheckableRep P cert feat fuel (repOf P cert feat sh') = true := by
      intro sh' hsh'
      have h' := hsc0.2 (c.key, fl) hctor sh' hsh'
      simp only [Bool.not_eq_true'] at h'
      exact ⟨h'.1.1, h'.2⟩
    have hNthTVR : ∀ (fl0 : List Shape) {fs0 : List Fir.Val} {ws0 : List (SourceValue F)} (j : Nat),
        (∀ sh' ∈ fl0, dataFieldNeedsPtr P cert feat d (repOf P cert feat sh') = false) →
        TVRDataFields P cert feat h d fl0 fs0 ws0 →
        ∀ {sh' : Shape}, fl0[j]? = some sh' →
        ∃ (v' : Fir.Val) (w' : SourceValue F),
          ws0[j]? = some w' ∧ TVR P cert feat h (repOf P cert feat sh') v' w' := by
      intro fl0
      induction fl0 with
      | nil => intro _ _ _ _ _ _ hj; simp at hj
      | cons sh0 flRest ih =>
        intro fs0 ws0 j hnp hrel sh' hj
        cases hrel with
        | consInline _ hd tl =>
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
            subst hj
            exact ⟨_, _, rfl, hd⟩
          | succ j' =>
            simp only [List.getElem?_cons_succ] at hj ⊢
            exact ih j' (fun s hs => hnp s (List.mem_cons_of_mem _ hs)) tl hj
        | consPtr hp _ _ _ =>
          have h0 := hnp _ List.mem_cons_self
          rw [hp] at h0; cases h0
    obtain ⟨vFi, wFi, hwFiGet, htvrFi⟩ :=
      hNthTVR fl fi (fun sh' hsh' => (hflAll sh' hsh').1) fields
        (by rw [List.getElem?_eq_getElem hfiLt, ← hshEq])
    have hlookFi : (fnmsStar.zip ws ++ locals).find? (·.1 == fnm) = some (fnm, wFi) :=
      find?_zip_append hfnmsNd hFnmsLen hfnmGet hwFiGet
    have hshInFl : sh ∈ fl := by rw [hshEq]; exact List.getElem_mem hfiLt
    exact shapeCheckExpr_fwd specs hWF hCtorsNd fuel fnm (repOf P cert feat sh) fnm
      (fnmsStar.zip ws ++ locals) vFi wFi h (hflAll sh hshInFl).2 htvrFi hlookFi
  | _, _, .obj, _, _, _, _, _, hsc, _, _ => by simp [isShapeCheckableRep] at hsc

private theorem evalExpr_toRawExpr_fwd {world : World F} {P : Program} {cert : ShapeCert}
    {feat : Features} (specs : ShapeCheckFwdSpecs world)
    {locals : Environment F Nat} {nm : String} {r : Rep} {v : Fir.Val} {w : SourceValue F}
    {h : Heap F}
    (htvr : TVR P cert feat h r v w)
    (hlook : locals.find? (·.1 == nm) = some (nm, w)) :
    EvalExpr world [] locals (qualifyExprF F (toRawExpr r (vE nm))) h w h := by
  cases r with
  | w32 =>
    cases htvr with
    | w32 hw =>
      obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hpack, rfl⟩ := hw
      have hw' : isU32Val (U32.pack b0 b1 b2 b3)
          (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :=
        ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩
      simp only [toRawExpr, letE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
        qualifyName_u32_to_bytes, qualifyName_u8_to_field, Option.map_some,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map]
      refine .letValue
        (input := .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)])
        (middle := h)
        (bindings := [("g_bs", .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)])])
        (.call (.cons (.var hlook) .nil) ?_)
        (by simp [World.matchPattern, matchPatternWith, pure, Except.pure]) ?_
      · simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
          specs.u32_to_bytes_fwd _ _ h hw'
      · simp only [List.singleton_append]
        have hBs : (("g_bs", .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :: locals).find? (·.1 == "g_bs") =
            some ("g_bs", .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) := rfl
        have hE0 : EvalExpr world []
            (("g_bs", .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :: locals)
            (.call "UInt8::to_field" (some []) [.index (.var "g_bs") 0]) h (.field (b0 : F)) h := by
          refine .call (.cons (.index (.var hBs) (by rfl)) .nil) ?_
          simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using specs.u8_to_field_fwd b0 h hb0
        have hE1 : EvalExpr world []
            (("g_bs", .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :: locals)
            (.call "UInt8::to_field" (some []) [.index (.var "g_bs") 1]) h (.field (b1 : F)) h := by
          refine .call (.cons (.index (.var hBs) (by rfl)) .nil) ?_
          simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using specs.u8_to_field_fwd b1 h hb1
        have hE2 : EvalExpr world []
            (("g_bs", .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :: locals)
            (.call "UInt8::to_field" (some []) [.index (.var "g_bs") 2]) h (.field (b2 : F)) h := by
          refine .call (.cons (.index (.var hBs) (by rfl)) .nil) ?_
          simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using specs.u8_to_field_fwd b2 h hb2
        have hE3 : EvalExpr world []
            (("g_bs", .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :: locals)
            (.call "UInt8::to_field" (some []) [.index (.var "g_bs") 3]) h (.field (b3 : F)) h := by
          refine .call (.cons (.index (.var hBs) (by rfl)) .nil) ?_
          simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using specs.u8_to_field_fwd b3 h hb3
        exact .array (.cons hE0 (.cons hE1 (.cons hE2 (.cons hE3 .nil))))
  | w64 =>
    cases htvr with
    | w64 hw =>
      obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, _, rfl⟩ := hw
      simp only [toRawExpr, letE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
        qualifyName_u8_to_field, Option.map_some,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map]
      refine .letValue
        (bindings := [("g_bs", .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
          .field (b4 : F), .field (b5 : F), .field (b6 : F), .field (b7 : F)])])
        (.var hlook)
        (by simp [World.matchPattern, matchPatternWith, pure, Except.pure]) ?_
      simp only [List.singleton_append]
      let bsVal : SourceValue F :=
        .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
                .field (b4 : F), .field (b5 : F), .field (b6 : F), .field (b7 : F)]
      have hBs : (("g_bs", bsVal) :: locals).find? (·.1 == "g_bs") = some ("g_bs", bsVal) := rfl
      have hE0 : EvalExpr world [] (("g_bs", bsVal) :: locals)
          (.call "UInt8::to_field" (some []) [.index (.var "g_bs") 0]) h (.field (b0 : F)) h := by
        refine .call (.cons (.index (.var hBs) (by rfl)) .nil) ?_
        simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using specs.u8_to_field_fwd b0 h hb0
      have hE1 : EvalExpr world [] (("g_bs", bsVal) :: locals)
          (.call "UInt8::to_field" (some []) [.index (.var "g_bs") 1]) h (.field (b1 : F)) h := by
        refine .call (.cons (.index (.var hBs) (by rfl)) .nil) ?_
        simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using specs.u8_to_field_fwd b1 h hb1
      have hE2 : EvalExpr world [] (("g_bs", bsVal) :: locals)
          (.call "UInt8::to_field" (some []) [.index (.var "g_bs") 2]) h (.field (b2 : F)) h := by
        refine .call (.cons (.index (.var hBs) (by rfl)) .nil) ?_
        simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using specs.u8_to_field_fwd b2 h hb2
      have hE3 : EvalExpr world [] (("g_bs", bsVal) :: locals)
          (.call "UInt8::to_field" (some []) [.index (.var "g_bs") 3]) h (.field (b3 : F)) h := by
        refine .call (.cons (.index (.var hBs) (by rfl)) .nil) ?_
        simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using specs.u8_to_field_fwd b3 h hb3
      have hE4 : EvalExpr world [] (("g_bs", bsVal) :: locals)
          (.call "UInt8::to_field" (some []) [.index (.var "g_bs") 4]) h (.field (b4 : F)) h := by
        refine .call (.cons (.index (.var hBs) (by rfl)) .nil) ?_
        simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using specs.u8_to_field_fwd b4 h hb4
      have hE5 : EvalExpr world [] (("g_bs", bsVal) :: locals)
          (.call "UInt8::to_field" (some []) [.index (.var "g_bs") 5]) h (.field (b5 : F)) h := by
        refine .call (.cons (.index (.var hBs) (by rfl)) .nil) ?_
        simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using specs.u8_to_field_fwd b5 h hb5
      have hE6 : EvalExpr world [] (("g_bs", bsVal) :: locals)
          (.call "UInt8::to_field" (some []) [.index (.var "g_bs") 6]) h (.field (b6 : F)) h := by
        refine .call (.cons (.index (.var hBs) (by rfl)) .nil) ?_
        simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using specs.u8_to_field_fwd b6 h hb6
      have hE7 : EvalExpr world [] (("g_bs", bsVal) :: locals)
          (.call "UInt8::to_field" (some []) [.index (.var "g_bs") 7]) h (.field (b7 : F)) h := by
        refine .call (.cons (.index (.var hBs) (by rfl)) .nil) ?_
        simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using specs.u8_to_field_fwd b7 h hb7
      exact .array (.cons hE0 (.cons hE1 (.cons hE2 (.cons hE3 (.cons hE4 (.cons hE5 (.cons hE6 (.cons hE7 .nil))))))))
  | irr | nat _ | w8 | w16 | «enum» _ | data _ | obj =>
    simp only [toRawExpr, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    exact .var hlook

private theorem evalArgs_keyExpr_fwd {world : World F} {P : Program} {cert : ShapeCert}
    {feat : Features} (specs : ShapeCheckFwdSpecs world) {locals : Environment F Nat} {h : Heap F} :
    ∀ {nms : List String} {rs : List Rep} {vs : List Fir.Val} {ws : List (SourceValue F)},
      nms.length = rs.length →
      TVRs P cert feat h rs vs ws →
      (∀ (i : Nat) nm w, nms[i]? = some nm → ws[i]? = some w →
        locals.find? (·.1 == nm) = some (nm, w)) →
      EvalArgs world [] locals
        (((nms.zip rs).map fun (nm, r) => toRawExpr r (vE nm)).map (qualifyExprF F)) h ws h
  | [], [], [], [], _, .nil, _ => .nil
  | [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | nm :: nms, r :: rs, v :: vs, w :: ws, hlen, .cons hd tl, hlook => by
    simp only [List.zip_cons_cons, List.map_cons]
    exact .cons (evalExpr_toRawExpr_fwd specs hd (hlook 0 nm w rfl rfl))
      (evalArgs_keyExpr_fwd specs (Nat.succ.inj hlen) tl
        (fun i nm' w' h1 h2 => hlook (i + 1) nm' w' h1 h2))

private theorem eval_checkTail_fwd {world : World F} {locals : Environment F Nat}
    {g : ResolvedGuess} {args : List (SourceValue F)} {yVal okVal : SourceValue F} {h h' : Heap F}
    (hLen : args.length = g.paramNames.length)
    (hLookParams : ∀ (i : Nat) nm v, g.paramNames[i]? = some nm → args[i]? = some v →
      locals.find? (·.1 == nm) = some (nm, v))
    (hLookY : locals.find? (·.1 == "g_y") = some ("g_y", yVal))
    (hcQual : qualifyName g.cName = qualified g.cName)
    (hChk : EvalFn world (qualified g.cName) (args ++ [yVal]) h okVal h')
    (hBoolOk : BoolTrueVal g.boolCheck okVal) :
    EvalExpr world [] locals
      (qualifyExprF F
        (letE "g_ok" (callE g.cName (g.paramNames.map vE ++ [vE "g_y"]))
          (match g.boolCheck with
           | .enumTrue ind ctorNm =>
             seqE (.builtin (.assertEq (assertion "guess: checker returned false"))
                    [vE "g_ok", .construct (enumName ind) (some []) ctorNm []])
               (vE "g_y")
           | .objTrue ctorNm =>
             matchE (vE "g_ok")
               [(pC ctorNm [], vE "g_y"),
                (.wildcard, seqE (.builtin (.assertEq (assertion "guess: checker returned false"))
                  [litE 0, litE 1]) (vE "g_y"))]))) h yVal h' := by
  simp only [letE, callE, qualifyExprF, qualifyExpr, qualifyPat, hcQual,
    Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map_append, List.map_cons, List.map_nil]
  have hAll : ∀ (i : Nat) nm v, (g.paramNames ++ ["g_y"])[i]? = some nm →
      (args ++ [yVal])[i]? = some v → locals.find? (·.1 == nm) = some (nm, v) := by
    intro i nm v h1 h2
    by_cases hi : i < g.paramNames.length
    · have hiA : i < args.length := hLen.symm ▸ hi
      rw [List.getElem?_append_left hi] at h1
      rw [List.getElem?_append_left hiA] at h2
      exact hLookParams i nm v h1 h2
    · have hi0 : i - g.paramNames.length = 0 := by
        rw [List.getElem?_append_right (by omega)] at h1
        cases hsub : i - g.paramNames.length with
        | zero => rfl
        | succ m => simp [hsub] at h1
      rw [List.getElem?_append_right (by omega), hi0] at h1
      rw [List.getElem?_append_right (by omega), hLen, hi0] at h2
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1 h2
      exact hLookY
  have hArgsEv : EvalArgs world [] locals
      (List.map (Aiur.Generic.Expr.map Nat.cast) (List.map qualifyExpr (List.map vE g.paramNames)) ++
        [Aiur.Generic.Expr.map Nat.cast (qualifyExpr (vE "g_y"))]) h (args ++ [yVal]) h := by
    have h0 := evalArgs_varList_fwd (world := world) (locals := locals) (h := h)
      (nms := g.paramNames ++ ["g_y"]) (vals := args ++ [yVal]) (by simp [hLen]) hAll
    simpa only [List.map_append, List.map_cons, List.map_nil, qualifyExprF,
      List.map_map, Function.comp_def] using h0
  have hCallEv : EvalExpr world [] locals
      (.call (qualified g.cName) (some [])
        (List.map (Aiur.Generic.Expr.map Nat.cast) (List.map qualifyExpr (List.map vE g.paramNames)) ++
          [Aiur.Generic.Expr.map Nat.cast (qualifyExpr (vE "g_y"))])) h okVal h' := by
    refine .call hArgsEv ?_
    simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using hChk
  refine .letValue (bindings := [("g_ok", okVal)]) hCallEv
    (by simp [World.matchPattern, matchPatternWith, pure, Except.pure]) ?_
  simp only [List.singleton_append]
  have hLookY' : (("g_ok", okVal) :: locals).find? (·.1 == "g_y") = some ("g_y", yVal) :=
    find?_cons_of_ne (by decide) hLookY
  cases hbk : g.boolCheck with
  | enumTrue ind ctorNm =>
    rw [hbk] at hBoolOk
    unfold BoolTrueVal at hBoolOk
    subst hBoolOk
    simp only [seqE, vE, qualifyExpr, qualifyPat, qualifyName_enumName,
      Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map]
    have hCtorEv : EvalExpr world [] (("g_ok", .construct (enumQName ind) ctorNm []) :: locals)
        (.construct (enumQName ind) (some []) ctorNm []) h'
        (.construct (enumQName ind) ctorNm []) h' := by
      simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
        (EvalExpr.construct (world := world) (types := [])
          (locals := ("g_ok", .construct (enumQName ind) ctorNm []) :: locals)
          (name := enumQName ind) (args := some []) (ctor := ctorNm) .nil (before := h'))
    refine .letValue (input := .tuple []) (middle := h') (bindings := [])
      (.builtin (.cons (.var (value := .construct (enumQName ind) ctorNm []) rfl) (.cons hCtorEv .nil)) ?_)
      (by simp [World.matchPattern, matchPatternWith, pure, Except.pure]) ?_
    · simp [Aiur.Generic.Builtin.apply, Aiur.evalAssertEq, Aiur.Value.pointerFree]
    · simp only [List.nil_append]
      exact .var hLookY'
  | objTrue ctorNm =>
    rw [hbk] at hBoolOk
    unfold BoolTrueVal at hBoolOk
    subst hBoolOk
    simp only [matchE, pC, seqE, vE, litE, qualifyExpr, qualifyPat,
      qualifyTy, Lower.objTy, Lower.qualifyName_obj,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map]
    refine .matchValue (input := .construct objQName ctorNm []) (bindings := []) (body := .var "g_y")
      (.var (by simp)) ?_ ?_
    · simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, constructorName,
        Aiur.Generic.Ty.toCore, Aiur.Generic.Instance.symbol, matchListWith,
        pure, Except.pure, bind, Except.bind]
    · simp only [List.nil_append]
      exact .var hLookY'

/-- **Forward Simulation of `guessWrapperBody` (`eval_guessWrapper_fwd`, `S3-4`)**:
Given a target value `v` with `TVR P cert feat h g.retRep v yVal`, `isShapeCheckableRep`
for `g.retRep`, a well-typed hint witness constant for `yVal`, and a forward `EvalFn`
derivation of the checker `g.cName` on `(args ++ [yVal])` returning `BoolTrueVal`, there
exists a forward `EvalFn` derivation of the guess-lowered subject `g.fName` on `args`
returning `yVal`! -/
theorem eval_guessWrapper_fwd {world : World F} {P : Program} {cert : ShapeCert} {feat : Features}
    (specs : ShapeCheckFwdSpecs world) (g : ResolvedGuess)
    (hWF : cert.WF)
    (hCtorsNd : (P.ctors.map (·.key)).Nodup)
    (hShapeOk : isShapeCheckableRep P cert feat (cert.datas.length + 2) g.retRep = true)
    (hNd : g.paramNames.Nodup)
    (hNoG : "g_y" ∉ g.paramNames ∧ "g_raw" ∉ g.paramNames)
    (hcQual : qualifyName g.cName = qualified g.cName)
    (hFn : WorldProvidesFn world (qualified g.fName) g.paramNames
      (qualifyExprF F (guessWrapperBody P cert feat g).1))
    (hParamLen : g.paramNames.length = g.paramReps.length)
    {vs : List Fir.Val} {args : List (SourceValue F)} {h h' : Heap F}
    {v : Fir.Val} {yVal okVal : SourceValue F}
    (hArgs : TVRs P cert feat h g.paramReps vs args)
    (hY : TVR P cert feat h g.retRep v yVal)
    (hWitnessTyped : ∀ c : Constant F, c.toValue = yVal →
      world.typed ((qualifyTy (rawHintTy g.retRep)).subst []).toCore c = true)
    (hChk : EvalFn world (qualified g.cName) (args ++ [yVal]) h okVal h')
    (hBoolOk : BoolTrueVal g.boolCheck okVal) :
    EvalFn world (qualified g.fName) args h yVal h' := by
  have hArgsLen : args.length = g.paramNames.length := by
    have ⟨h1, h2⟩ := hArgs.length_eq; omega
  have hPF : yVal.pointerFree = true := TVR_pointerFree_of_shapeCheckable hShapeOk hY
  obtain ⟨cWit, hcWit⟩ := Aiur.Value.exists_constant yVal hPF
  have hcTyped := hWitnessTyped cWit hcWit
  have hBaseParams : ∀ (i : Nat) nm w, g.paramNames[i]? = some nm → args[i]? = some w →
      (g.paramNames.zip args).find? (·.1 == nm) = some (nm, w) :=
    fun i nm w h1 h2 => find?_zip_exact hNd hArgsLen.symm h1 h2
  have hKeyEv : EvalExpr world [] (g.paramNames.zip args)
      (qualifyExprF F (.tuple ((g.paramNames.zip g.paramReps).map fun (nm, r) => toRawExpr r (vE nm))))
      h (.tuple args) h := by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    refine .tuple ?_
    simpa only [List.map_map, Function.comp_def, qualifyExprF] using
      evalArgs_keyExpr_fwd specs hParamLen hArgs hBaseParams
  have hNeGY : ∀ nm, nm ∈ g.paramNames → "g_y" ≠ nm := fun nm hmem heq => hNoG.1 (heq ▸ hmem)
  have hNeGRaw : ∀ nm, nm ∈ g.paramNames → "g_raw" ≠ nm := fun nm hmem heq => hNoG.2 (heq ▸ hmem)
  refine .intro (hFn args hArgsLen) ?_
  unfold guessWrapperBody
  cases hret : g.retRep with
  | w32 =>
    rw [hret] at hY hcTyped
    cases hY with
    | w32 hw32 =>
      dsimp only
      rw [letE, qualifyExprF, qualifyExpr, qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
      refine .letValue (input := yVal) (bindings := [("g_raw", yVal)]) (by
        rw [qualifyExpr, Aiur.Generic.Expr.map, ← hcWit]
        exact .hint hKeyEv hcTyped)
        (by simp [World.matchPattern, matchPatternWith, pure, Except.pure]) ?_
      simp only [List.singleton_append]
      rw [letE, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
      refine .letValue (input := yVal) (middle := h) (bindings := [("g_y", yVal)]) ?_
        (by simp [World.matchPattern, matchPatternWith, pure, Except.pure]) ?_
      · simp only [fromRawExpr, callE, vE, qualifyExpr, qualifyName_u32_from_fields,
          Option.map_some, Aiur.Generic.Expr.map, List.map]
        refine .call (.cons (.var (value := yVal) rfl) .nil) ?_
        simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
          specs.u32_from_fields_fwd _ _ h hw32
      · simp only [List.singleton_append]
        have hLookP : ∀ (i : Nat) nm w, g.paramNames[i]? = some nm → args[i]? = some w →
            (("g_y", yVal) :: ("g_raw", yVal) :: g.paramNames.zip args).find? (·.1 == nm) = some (nm, w) := by
          intro i nm w h1 h2
          have hmem := List.mem_of_getElem? h1
          exact find?_cons_of_ne (hNeGY nm hmem)
            (find?_cons_of_ne (hNeGRaw nm hmem) (hBaseParams i nm w h1 h2))
        exact eval_checkTail_fwd hArgsLen hLookP rfl hcQual hChk hBoolOk
  | w64 =>
    rw [hret] at hY hcTyped
    cases hY with
    | w64 hw64 =>
      dsimp only
      rw [letE, qualifyExprF, qualifyExpr, qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
      refine .letValue (input := yVal) (middle := h) (bindings := [("g_raw", yVal)]) (by
        rw [qualifyExpr, Aiur.Generic.Expr.map, ← hcWit]
        exact .hint hKeyEv hcTyped)
        (by simp [World.matchPattern, matchPatternWith, pure, Except.pure]) ?_
      simp only [List.singleton_append]
      rw [letE, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
      refine .letValue (input := yVal) (middle := h) (bindings := [("g_y", yVal)]) ?_
        (by simp [World.matchPattern, matchPatternWith, pure, Except.pure]) ?_
      · simp only [fromRawExpr, callE, vE, qualifyExpr, qualifyName_u64_from_fields,
          Option.map_some, Aiur.Generic.Expr.map, List.map]
        refine .call (.cons (.var (value := yVal) rfl) .nil) ?_
        simpa [SourceSemantics.instanceName, Aiur.Generic.Instance.symbol] using
          specs.u64_from_fields_fwd _ _ h hw64
      · simp only [List.singleton_append]
        have hLookP : ∀ (i : Nat) nm w, g.paramNames[i]? = some nm → args[i]? = some w →
            (("g_y", yVal) :: ("g_raw", yVal) :: g.paramNames.zip args).find? (·.1 == nm) = some (nm, w) := by
          intro i nm w h1 h2
          have hmem := List.mem_of_getElem? h1
          exact find?_cons_of_ne (hNeGY nm hmem)
            (find?_cons_of_ne (hNeGRaw nm hmem) (hBaseParams i nm w h1 h2))
        exact eval_checkTail_fwd hArgsLen hLookP rfl hcQual hChk hBoolOk
  | irr | nat _ | w8 | w16 | «enum» _ | data _ | obj =>
    dsimp only
    rw [letE, qualifyExprF, qualifyExpr, qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
    refine .letValue (input := yVal) (bindings := [("g_y", yVal)]) (by
      rw [qualifyExpr, Aiur.Generic.Expr.map, ← hcWit]
      exact .hint hKeyEv (hret ▸ hcTyped))
      (by simp [World.matchPattern, matchPatternWith, pure, Except.pure]) ?_
    simp only [List.singleton_append]
    rw [seqE, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
    have evChk : EvalExpr world [] (("g_y", yVal) :: g.paramNames.zip args)
        (qualifyExprF F (shapeCheckExpr P cert feat (cert.datas.length + 2) "g_f" g.retRep "g_y").1)
        h (.tuple []) h :=
      shapeCheckExpr_fwd specs hWF hCtorsNd (cert.datas.length + 2) "g_f" g.retRep "g_y"
        (("g_y", yVal) :: g.paramNames.zip args) v yVal h hShapeOk hY rfl
    refine .letValue (input := .tuple []) (bindings := []) (by rw [← hret]; exact evChk)
      (by simp [World.matchPattern, matchPatternWith, pure, Except.pure]) ?_
    simp only [List.nil_append]
    have hLookP : ∀ (i : Nat) nm w, g.paramNames[i]? = some nm → args[i]? = some w →
        (("g_y", yVal) :: g.paramNames.zip args).find? (·.1 == nm) = some (nm, w) := by
      intro i nm w h1 h2
      have hmem := List.mem_of_getElem? h1
      exact find?_cons_of_ne (hNeGY nm hmem) (hBaseParams i nm w h1 h2)
    exact eval_checkTail_fwd hArgsLen hLookP rfl hcQual hChk hBoolOk

end GuessWrapperForward

/-! ## Section 6: Composition with Verified `guess` Soundness & `SrcG` (`RunG`) -/

section Composition

variable {F : Type} [Field F] [DecidableEq F]

/-- **End-to-End Denotational Composition (`guess_backward_denotation`)**:
Composes `eval_guessWrapper_inv` with:
1. Backward soundness of the checker `g.cName` in `world`, and
2. The kernel-verified `guess` uniqueness theorem (`∀ xs y, checkerSem xs y = true → y = fSem xs`),
proving that ANY `EvalFn` derivation in the guess-lowered program yields a canonical
`TVR`-valid witness `yVal` satisfying `yVal = fSem xs` (zero TCB expansion)! -/
theorem guess_backward_denotation
    {α β : Type*}
    {world : World F} {P : Program} {cert : ShapeCert} {feat : Features}
    (specs : ShapeCheckSpecs world) (g : ResolvedGuess)
    (hShapeOk : isShapeCheckableRep P cert feat (cert.datas.length + 2) g.retRep = true)
    (hNd : g.paramNames.Nodup)
    (hNoG : "g_y" ∉ g.paramNames ∧ "g_raw" ∉ g.paramNames)
    (hcQual : qualifyName g.cName = qualified g.cName)
    (hFn : WorldHasFn world (qualified g.fName) g.paramNames
      (qualifyExprF F (guessWrapperBody P cert feat g).1))
    {ArgRel : α → List (SourceValue F) → Prop}
    {RetOfFir : Fir.Val → β}
    {fSem : α → β} {checkerSem : α → β → Bool}
    (hCheckerBackward :
      ∀ {xs args y h0 ok h1 yFir},
        ArgRel xs args →
        TVR P cert feat h1 g.retRep yFir y →
        EvalFn world (qualified g.cName) (args ++ [y]) h0 ok h1 →
        BoolTrueVal g.boolCheck ok →
        checkerSem xs (RetOfFir yFir) = true)
    (hGuessSound : ∀ xs y, checkerSem xs y = true → y = fSem xs)
    {xs : α} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hArgs : ArgRel xs args)
    (ev : EvalFn world (qualified g.fName) args h r h') :
    ∃ yFir : Fir.Val,
      TVR P cert feat h' g.retRep yFir r ∧ RetOfFir yFir = fSem xs := by
  obtain ⟨⟨yFir, htvr⟩, ⟨hKey, okVal, hChkCal, hBoolOk⟩⟩ :=
    eval_guessWrapper_inv specs g hShapeOk hNd hNoG hcQual hFn ev
  have hChkTrue : checkerSem xs (RetOfFir yFir) = true :=
    hCheckerBackward hArgs htvr hChkCal hBoolOk
  exact ⟨yFir, htvr, hGuessSound xs (RetOfFir yFir) hChkTrue⟩

/-- **Direct Backward Simulation into `IxCC.Src.RunG` (`SrcG`)**:
Given a validated `guess` entry in `src.table.guess` and backward simulation of the
checker `g.cName` into `Src.RunG src ls g.cCId`, any `EvalFn` derivation of the
guess-lowered subject `g.fName` simulates directly backward to `Src.RunG src ls g.fCId`
via `Src.RunG.guess`! -/
theorem guess_backward_runG
    {world : World F} {src : IxCC.Src.Program} {P : Program} {cert : ShapeCert} {feat : Features}
    (specs : ShapeCheckSpecs world) (g : ResolvedGuess)
    {entry : IxCC.Src.GuessEntry} {boolTrueC : IxCC.Src.CId}
    (hEntry : src.table.guessOf g.fCId = some entry)
    (hCheckerId : entry.checker = g.cCId)
    (hBoolTrue : src.known.boolTrue = some boolTrueC)
    (hShapeOk : isShapeCheckableRep P cert feat (cert.datas.length + 2) g.retRep = true)
    (hNd : g.paramNames.Nodup)
    (hNoG : "g_y" ∉ g.paramNames ∧ "g_raw" ∉ g.paramNames)
    (hcQual : qualifyName g.cName = qualified g.cName)
    (hFn : WorldHasFn world (qualified g.fName) g.paramNames
      (qualifyExprF F (guessWrapperBody P cert feat g).1))
    {ls : IxCC.Src.Levels} {xs : List IxCC.Src.Value} {toSrcVal : Fir.Val → IxCC.Src.Value}
    (hXsLen : xs.length = entry.arity)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hCheckerRunG :
      ∀ {y h0 ok h1 yFir},
        TVR P cert feat h1 g.retRep yFir y →
        EvalFn world (qualified g.cName) (args ++ [y]) h0 ok h1 →
        BoolTrueVal g.boolCheck ok →
        IxCC.Src.RunG src ls g.cCId (xs ++ [toSrcVal yFir]) (.con boolTrueC [] [] []))
    (ev : EvalFn world (qualified g.fName) args h r h') :
    ∃ yFir : Fir.Val,
      TVR P cert feat h' g.retRep yFir r ∧
      IxCC.Src.RunG src ls g.fCId xs (toSrcVal yFir) := by
  obtain ⟨⟨yFir, htvr⟩, ⟨hKey, okVal, hChkCal, hBoolOk⟩⟩ :=
    eval_guessWrapper_inv specs g hShapeOk hNd hNoG hcQual hFn ev
  have hChkG := hCheckerRunG htvr hChkCal hBoolOk
  rw [← hCheckerId] at hChkG
  exact ⟨yFir, htvr, .guess hEntry hXsLen hBoolTrue hChkG⟩

end Composition

/-! ## Section 6b: Depth-Bounded `EvalFnN` Soundness & `GuessLoweredWorld` Whole-Program Soundness (`S3-7`) -/

section GuessWholeProgram

variable {F : Type} [Field F] [DecidableEq F]

open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN evalFnN_plain_inv evalExprN_let_bind_inv
   evalExprN_let_wildcard_inv evalExprN_call_inv VR)
open IxCC.AiurBackend.BoundLink
  (BoundLoweredWorld BoundSound funParamReps funRetRep maskBoundWorld
   worldSub_maskBoundWorld maskBoundWorld_prepare_of_false
   evalFnN_transfer_closed typed_backward_sound_bound isBoundFunQName isUserFunSymbol)
open IxCC.AiurBackend.InlineFuseProof
  (WorldSub evalFn_of_worldSub)
open IxCC.AiurBackend.InlineFuseDriverBridge
  (exprCallsSatisfy byteCheckSpec_transfer u64Contracts_transfer u32LibraryContracts_transfer)
open IxCC.AiurBackend.Schedule (CircuitSchedule)

/-- **Depth-Bounded `U4` Shape-Check Soundness (`shapeCheckExpr_sound_N`, `S3-7`)**:
Lifts `shapeCheckExpr_sound` to depth-tracked `EvalExprN world d`. -/
theorem shapeCheckExpr_sound_N {world : World F} {P : Program} {cert : ShapeCert}
    {feat : Features} (specs : ShapeCheckSpecs world)
    {d fuel : Nat} {pfx : String} {r : Rep} {yNm : String}
    {locals : Environment F Nat} {yVal out : SourceValue F} {h h' : Heap F}
    (hShapeOk : isShapeCheckableRep P cert feat fuel r = true)
    (hne32 : r ≠ .w32) (hne64 : r ≠ .w64)
    (hlook : locals.find? (·.1 == yNm) = some (yNm, yVal))
    (ev : EvalExprN world d [] locals
      (qualifyExprF F (shapeCheckExpr P cert feat fuel pfx r yNm).1) h out h') :
    h' = h ∧ ∃ v : Fir.Val, TVR P cert feat h r v yVal :=
  shapeCheckExpr_sound specs fuel pfx r yNm locals yVal out h h'
    hShapeOk hne32 hne64 hlook ev.toEvalExpr

private theorem eval_checkTail_inv_N {world : World F} {d : Nat} {locals : Environment F Nat}
    {g : ResolvedGuess} {args : List (SourceValue F)} {yVal r : SourceValue F} {h h' : Heap F}
    (hLen : args.length = g.paramNames.length)
    (hLookParams : ∀ (i : Nat) nm v, g.paramNames[i]? = some nm → args[i]? = some v →
      locals.find? (·.1 == nm) = some (nm, v))
    (hLookY : locals.find? (·.1 == "g_y") = some ("g_y", yVal))
    (hcQual : qualifyName g.cName = qualified g.cName)
    (ev : EvalExprN world d [] locals
      (qualifyExprF F
        (letE "g_ok" (callE g.cName (g.paramNames.map vE ++ [vE "g_y"]))
          (match g.boolCheck with
           | .enumTrue ind ctorNm =>
             seqE (.builtin (.assertEq (assertion "guess: checker returned false"))
                    [vE "g_ok", .construct (enumName ind) (some []) ctorNm []])
               (vE "g_y")
           | .objTrue ctorNm =>
             matchE (vE "g_ok")
               [(pC ctorNm [], vE "g_y"),
                (.wildcard, seqE (.builtin (.assertEq (assertion "guess: checker returned false"))
                  [litE 0, litE 1]) (vE "g_y"))]))) h r h') :
    r = yVal ∧
    ∃ (dChecker : Nat) (okVal : SourceValue F),
      dChecker < d ∧
      EvalFnN world dChecker (qualified g.cName) (args ++ [yVal]) h okVal h' ∧
      BoolTrueVal g.boolCheck okVal := by
  simp only [letE, callE, qualifyExprF, qualifyExpr, qualifyPat, hcQual,
    Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    List.map_append, List.map_cons, List.map_nil] at ev
  obtain ⟨vok, hm, evCall, evAfterN⟩ := evalExprN_let_bind_inv ev
  obtain ⟨dChk, callArgs, hArgsEnd, hdLt, evArgsN, hCalN⟩ := evalExprN_call_inv evCall
  have hArgsEq : callArgs = args ++ [yVal] ∧ hArgsEnd = h := by
    have hAll : ∀ (i : Nat) nm v, (g.paramNames ++ ["g_y"])[i]? = some nm →
        (args ++ [yVal])[i]? = some v → locals.find? (·.1 == nm) = some (nm, v) := by
      intro i nm v h1 h2
      by_cases hi : i < g.paramNames.length
      · have hiA : i < args.length := hLen.symm ▸ hi
        rw [List.getElem?_append_left hi] at h1
        rw [List.getElem?_append_left hiA] at h2
        exact hLookParams i nm v h1 h2
      · have hi0 : i - g.paramNames.length = 0 := by
          rw [List.getElem?_append_right (by omega)] at h1
          cases hsub : i - g.paramNames.length with
          | zero => rfl
          | succ m => simp [hsub] at h1
        rw [List.getElem?_append_right (by omega), hi0] at h1
        rw [List.getElem?_append_right (by omega), hLen, hi0] at h2
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
        subst h1 h2
        exact hLookY
    have hLenBoth : (g.paramNames ++ ["g_y"]).length = (args ++ [yVal]).length := by
      simp [hLen]
    have evArgs' : EvalArgs world [] locals
        (((g.paramNames ++ ["g_y"]).map vE).map (qualifyExprF F)) h callArgs hArgsEnd := by
      simpa only [List.map_append, List.map_cons, List.map_nil, List.map_map,
        Function.comp_def, qualifyExprF] using evArgsN.toEvalArgs
    exact evalArgs_varList_inv hLenBoth hAll evArgs'
  obtain ⟨rfl, rfl⟩ := hArgsEq
  have hLookY' : (("g_ok", vok) :: locals).find? (·.1 == "g_y") = some ("g_y", yVal) :=
    find?_cons_of_ne (by decide) hLookY
  have evAfter := evAfterN.toEvalExpr
  cases hbk : g.boolCheck with
  | enumTrue ind ctorNm =>
    simp only [hbk, seqE, vE, qualifyExpr, qualifyPat, qualifyName_enumName,
      Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map] at evAfter
    obtain ⟨_, _, evAss, evRet⟩ := evalExpr_let_wildcard_inv evAfter
    obtain ⟨vl, vr, _, evl, evr, hEqBool, _⟩ := evalExpr_assertEq_inv evAss
    obtain ⟨hvl, rfl⟩ := evalExpr_var_eq (v := vok) rfl evl
    obtain ⟨hvr, rfl⟩ := evalExpr_construct0_inv evr
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hLookY' evRet
    exact ⟨rfl, dChk, _, hdLt, hCalN, by unfold BoolTrueVal; rw [← hvl, hEqBool, hvr]⟩
  | objTrue ctorNm =>
    simp only [hbk, matchE, pC, seqE, vE, litE, qualifyExpr, qualifyPat,
      qualifyTy, Lower.objTy, Lower.qualifyName_obj,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
      Nat.cast_zero, Nat.cast_one] at evAfter
    cases evAfter with
    | matchValue evs hsel hbr =>
      obtain ⟨hvok, rfl⟩ := evalExpr_var_eq (v := vok) rfl evs
      rw [hvok] at hsel
      obtain ⟨pat, hmem, hmp⟩ := selectArm_mem hsel
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases vok with
        | construct en ctor ws =>
          simp only [World.matchPattern, matchPatternWith, constructorName,
            Aiur.Generic.Ty.subst, Aiur.Generic.Ty.toCore, List.length_nil] at hmp
          split at hmp
          · simp [pure, Except.pure] at hmp
          · rename_i hok
            simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hok
            obtain ⟨⟨rfl, rfl⟩, hlen0⟩ := hok
            have hwsNil : ws = [] := List.eq_nil_of_length_eq_zero hlen0.symm
            subst hwsNil
            simp only [List.attach_nil, matchListWith, pure, Except.pure, bind, Except.bind,
              Except.ok.injEq, Option.some.injEq] at hmp
            subst hmp
            obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hLookY' hbr
            exact ⟨rfl, dChk, _, hdLt, hCalN, rfl⟩
        | field _ | ptr _ _ | tuple _ =>
          simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hmp
      · simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
          Except.ok.injEq, Option.some.injEq] at hmp
        subst hmp
        obtain ⟨_, _, hass, _⟩ := evalExpr_let_wildcard_inv hbr
        obtain ⟨_, _, _, e0, e1, h01, _⟩ := evalExpr_assertEq_inv hass
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e1
        exact False.elim (zero_ne_one (Value.field.inj h01))

/-- **Depth-Bounded Backward `EvalFnN` Soundness for `GuessLower` (`eval_guessWrapper_inv_N`, `S3-7`)**:
Lifts `eval_guessWrapper_inv` to depth-tracked `EvalFnN world d`, additionally tracking:
1. Strict call-depth decrease `dChecker < d` (for composing with `FuelErase` clock budgets
   and well-founded depth induction), AND
2. Heap monotonicity `Heap.Extends h hKey` across hint key evaluation (so input `TVRs`
   extend cleanly to `hKey` via `TVRs.extend`). -/
theorem eval_guessWrapper_inv_N {world : World F} {P : Program} {cert : ShapeCert}
    {feat : Features} (specs : ShapeCheckSpecs world) (g : ResolvedGuess)
    (hShapeOk : isShapeCheckableRep P cert feat (cert.datas.length + 2) g.retRep = true)
    (hNd : g.paramNames.Nodup)
    (hNoG : "g_y" ∉ g.paramNames ∧ "g_raw" ∉ g.paramNames)
    (hcQual : qualifyName g.cName = qualified g.cName)
    (hFn : WorldHasFn world (qualified g.fName) g.paramNames
      (qualifyExprF F (guessWrapperBody P cert feat g).1))
    {d : Nat} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN world d (qualified g.fName) args h r h') :
    (∃ v : Fir.Val, TVR P cert feat h' g.retRep v r) ∧
    (∃ (dChecker : Nat) (hKey : Heap F) (okVal : SourceValue F),
      dChecker < d ∧
      Heap.Extends h hKey ∧
      EvalFnN world dChecker (qualified g.cName) (args ++ [r]) hKey okVal h' ∧
      BoolTrueVal g.boolCheck okVal) := by
  obtain ⟨hLen, body⟩ := evalFnN_plain_inv hFn
    (by rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_guessWrapperBody P cert feat g) ev
  have hBaseParams : ∀ (i : Nat) nm v, g.paramNames[i]? = some nm → args[i]? = some v →
      (g.paramNames.zip args).find? (·.1 == nm) = some (nm, v) :=
    fun i nm v h1 h2 => find?_zip_exact hNd hLen.symm h1 h2
  have hNeGY : ∀ nm, nm ∈ g.paramNames → "g_y" ≠ nm := fun nm hmem heq => hNoG.1 (heq ▸ hmem)
  have hNeGRaw : ∀ nm, nm ∈ g.paramNames → "g_raw" ≠ nm := fun nm hmem heq => hNoG.2 (heq ▸ hmem)
  unfold guessWrapperBody at body
  cases hret : g.retRep with
  | w32 =>
    simp only [hret] at body
    rw [letE, qualifyExprF, qualifyExpr, qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at body
    obtain ⟨vRaw, hKey, evHint, k1⟩ := evalExprN_let_bind_inv body
    have hExt : Heap.Extends h hKey := evHint.heap_extends
    rw [letE, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at k1
    obtain ⟨vY, hFrom, evFrom, k2⟩ := evalExprN_let_bind_inv k1
    obtain ⟨hhEq, vFir, htvrY⟩ :=
      fromRawExpr_sound (P := P) (cert := cert) (feat := feat) specs
        (rawVal := vRaw) rfl (Or.inl rfl) evFrom.toEvalExpr
    rcases hhEq with rfl
    have hLookP : ∀ (i : Nat) nm v, g.paramNames[i]? = some nm → args[i]? = some v →
        (("g_y", vY) :: ("g_raw", vRaw) :: g.paramNames.zip args).find? (·.1 == nm) = some (nm, v) := by
      intro i nm v h1 h2
      have hmem := List.mem_of_getElem? h1
      exact find?_cons_of_ne (hNeGY nm hmem)
        (find?_cons_of_ne (hNeGRaw nm hmem) (hBaseParams i nm v h1 h2))
    obtain ⟨rfl, dChk, okVal, hdLt, hChkCal, hBoolOk⟩ :=
      eval_checkTail_inv_N (yVal := vY) hLen hLookP rfl hcQual k2
    refine ⟨⟨vFir, ?_⟩, ⟨dChk, _, okVal, hdLt, hExt, hChkCal, hBoolOk⟩⟩
    exact TVR_heap_indep_of_shapeCheckable (hret ▸ hShapeOk) htvrY
  | w64 =>
    simp only [hret] at body
    rw [letE, qualifyExprF, qualifyExpr, qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at body
    obtain ⟨vRaw, hKey, evHint, k1⟩ := evalExprN_let_bind_inv body
    have hExt : Heap.Extends h hKey := evHint.heap_extends
    rw [letE, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at k1
    obtain ⟨vY, hFrom, evFrom, k2⟩ := evalExprN_let_bind_inv k1
    obtain ⟨hhEq, vFir, htvrY⟩ :=
      fromRawExpr_sound (P := P) (cert := cert) (feat := feat) specs
        (rawVal := vRaw) rfl (Or.inr rfl) evFrom.toEvalExpr
    rcases hhEq with rfl
    have hLookP : ∀ (i : Nat) nm v, g.paramNames[i]? = some nm → args[i]? = some v →
        (("g_y", vY) :: ("g_raw", vRaw) :: g.paramNames.zip args).find? (·.1 == nm) = some (nm, v) := by
      intro i nm v h1 h2
      have hmem := List.mem_of_getElem? h1
      exact find?_cons_of_ne (hNeGY nm hmem)
        (find?_cons_of_ne (hNeGRaw nm hmem) (hBaseParams i nm v h1 h2))
    obtain ⟨rfl, dChk, okVal, hdLt, hChkCal, hBoolOk⟩ :=
      eval_checkTail_inv_N (yVal := vY) hLen hLookP rfl hcQual k2
    refine ⟨⟨vFir, ?_⟩, ⟨dChk, _, okVal, hdLt, hExt, hChkCal, hBoolOk⟩⟩
    exact TVR_heap_indep_of_shapeCheckable (hret ▸ hShapeOk) htvrY
  | irr | nat _ | w8 | w16 | «enum» _ | data _ | obj =>
    simp only [hret] at body
    rw [hret] at hShapeOk
    rw [letE, qualifyExprF, qualifyExpr, qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at body
    obtain ⟨vY, hKey, evHint, k1⟩ := evalExprN_let_bind_inv body
    have hExt : Heap.Extends h hKey := evHint.heap_extends
    rw [seqE, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at k1
    obtain ⟨vChk, hChk, evChk, k2⟩ := evalExprN_let_wildcard_inv k1
    have hne32 : g.retRep ≠ .w32 := by rw [hret]; intro h; cases h
    have hne64 : g.retRep ≠ .w64 := by rw [hret]; intro h; cases h
    have evChk' : EvalExprN world d [] (("g_y", vY) :: g.paramNames.zip args)
        (qualifyExprF F (shapeCheckExpr P cert feat (cert.datas.length + 2) "g_f" g.retRep "g_y").1)
        hKey vChk hChk := by
      rw [hret]; exact evChk
    obtain ⟨hhEq, vFir, htvrY⟩ :=
      shapeCheckExpr_sound_N specs (by rw [hret]; exact hShapeOk) hne32 hne64 rfl evChk'
    rcases hhEq with rfl
    have hLookP : ∀ (i : Nat) nm v, g.paramNames[i]? = some nm → args[i]? = some v →
        (("g_y", vY) :: g.paramNames.zip args).find? (·.1 == nm) = some (nm, v) := by
      intro i nm v h1 h2
      have hmem := List.mem_of_getElem? h1
      exact find?_cons_of_ne (hNeGY nm hmem) (hBaseParams i nm v h1 h2)
    obtain ⟨rfl, dChk, okVal, hdLt, hChkCal, hBoolOk⟩ :=
      eval_checkTail_inv_N (yVal := vY) hLen hLookP rfl hcQual k2
    refine ⟨⟨vFir, ?_⟩, ⟨dChk, _, okVal, hdLt, hExt, hChkCal, hBoolOk⟩⟩
    exact TVR_heap_indep_of_shapeCheckable hShapeOk (hret ▸ htvrY)

omit [DecidableEq F] in
mutual

/-- **Unconditional `ValOk` Soundness of Shape-Checkable `TVR` (`valOk_of_TVR_shapeCheckable`)**:
For every shape `σ` whose representation `repOf P cert feat σ` is shape-checkable, any
`TVR`-related value `v` satisfies `IxCC.Fir.Shape.ValOk cert enc σ v` (for every array
encoding `enc`, including `dummyEnc` and `arrEnc`). -/
theorem valOk_of_TVR_shapeCheckable {P : Program} {cert : ShapeCert} {feat : Features}
    {enc : IxCC.Fir.Shape.ArrEnc} :
    ∀ {fuel : Nat} {σ : Shape} {h : Heap F} {v : Fir.Val} {w : SourceValue F},
      isShapeCheckableRep P cert feat fuel (repOf P cert feat σ) = true →
      TVR P cert feat h (repOf P cert feat σ) v w →
      IxCC.Fir.Shape.ValOk cert enc σ v
  | _, .any, _, _, _, _, _ => .any _
  | _, .irr, _, _, _, _, htvr => by
    simp only [repOf] at htvr
    cases htvr
    exact .irr
  | _, .nat, _, _, _, _, htvr => by
    simp only [repOf] at htvr
    cases htvr
    exact .nat _
  | _, .natLt b, _, _, _, _, htvr => by
    unfold repOf at htvr
    split at htvr
    · rename_i hc32
      simp only [Bool.and_eq_true, beq_iff_eq] at hc32
      cases htvr with
      | w32 hw =>
        have hlt := TypedGadgets.isU32Val_lt hw
        exact .natLt (by rw [hc32.2]; exact hlt)
    · split at htvr
      · rename_i hc64
        simp only [Bool.and_eq_true, beq_iff_eq] at hc64
        cases htvr with
        | w64 hw =>
          have hlt := Gadgets.isU64Val_lt hw
          exact .natLt (by rw [hc64.2]; exact hlt)
      · split at htvr
        · rename_i hle
          cases htvr with
          | nat hsmall =>
            exact .natLt (Nat.lt_of_lt_of_le hsmall (Nat.min_le_left b natLimit))
        · rename_i hgt
          cases htvr with
          | nat hsmall =>
            have hle : natLimit < b := Nat.lt_of_not_ge hgt
            exact .natLt (Nat.lt_trans (Nat.lt_of_lt_of_le hsmall (Nat.min_le_left _ _)) hle)
  | _, .word wd, _, _, _, _, htvr => by
    cases wd with
    | w8 =>
      simp only [repOf] at htvr
      cases htvr with | w8 hs => exact .word hs
    | w16 =>
      simp only [repOf] at htvr
      cases htvr with | w16 hs => exact .word hs
    | w32 =>
      simp only [repOf] at htvr
      cases htvr with | w32 hw => exact .word (TypedGadgets.isU32Val_lt hw)
    | w64 =>
      simp only [repOf] at htvr
      cases htvr with | w64 hw => exact .word (Gadgets.isU64Val_lt hw)
  | _, .enum ind, _, _, _, hsc, htvr => by
    unfold repOf at hsc htvr
    split at htvr
    · cases htvr with | enumVal he hm _ _ _ => exact .enum he hm
    · rename_i hnv
      rw [ite_eq_right hnv] at hsc
      simp [isShapeCheckableRep] at hsc
  | 0, .data d, _, _, _, hsc, _ => by
    unfold repOf at hsc
    split at hsc <;> simp [isShapeCheckableRep] at hsc
  | fuel + 1, .data d, _, _, _, hsc, htvr => by
    unfold repOf at hsc htvr
    split at htvr
    · rename_i hvd
      rw [ite_eq_left hvd] at hsc
      cases htvr with
      | dataPtrVal hptr _ _ _ _ _ _ _ _ =>
        simp only [isShapeCheckableRep, hptr, Bool.not_true, Bool.and_false, Bool.false_and] at hsc
        cases hsc
      | dataVal _ hdata hctor _ _ _ _ fields =>
        simp only [isShapeCheckableRep, hdata, Bool.and_eq_true, List.all_eq_true] at hsc
        have hfl := hsc.2 _ hctor
        exact .data hdata hctor (valsOk_of_TVRDataFields_shapeCheckable fuel
          (fun sh hsh => by
            have h := hfl sh hsh
            simp only [Bool.not_eq_true'] at h
            exact ⟨h.1.1, h.2⟩) fields)
    · rename_i hnv
      rw [ite_eq_right hnv] at hsc
      simp [isShapeCheckableRep] at hsc
  | _, .fn _ _, _, _, _, hsc, _ => by simp [repOf, isShapeCheckableRep] at hsc
  | _, .inter _ _, _, _, _, hsc, _ => by simp [repOf, isShapeCheckableRep] at hsc
  | _, .arr _ _, _, _, _, hsc, _ => by simp [repOf, isShapeCheckableRep] at hsc

private theorem valsOk_of_TVRDataFields_shapeCheckable
    {P : Program} {cert : ShapeCert} {feat : Features} {enc : IxCC.Fir.Shape.ArrEnc}
    {d : Nat} {h : Heap F} :
    ∀ (fuel : Nat) {fl : List Shape} {fs : List Fir.Val} {ws : List (SourceValue F)},
      (∀ sh ∈ fl, dataFieldNeedsPtr P cert feat d (repOf P cert feat sh) = false ∧
        isShapeCheckableRep P cert feat fuel (repOf P cert feat sh) = true) →
      TVRDataFields P cert feat h d fl fs ws →
      IxCC.Fir.Shape.ValsOk cert enc fl fs
  | _, _, _, _, _, .nil => .nil
  | fuel, _, _, _, hall, .consInline _ hd tl =>
    .cons (valOk_of_TVR_shapeCheckable (hall _ List.mem_cons_self).2 hd)
      (valsOk_of_TVRDataFields_shapeCheckable fuel
        (fun sh hsh => hall sh (List.mem_cons_of_mem _ hsh)) tl)
  | _, _, _, _, hall, .consPtr hp _ _ _ => by
    have h0 := (hall _ List.mem_cons_self).1
    rw [hp] at h0; cases h0

end

/-- FIR value representing the pinned `Bool.true` constructor (zero-arity). -/
def FirBoolTrue (P : Program) (v : Fir.Val) : Prop :=
  ∃ c : CtorInfo, v = .ctor c [] ∧ P.known.boolTrue = some c.key

omit [DecidableEq F] in
/-- **Unconditional `Bool.true` Decoding from `TVR` + `BoolTrueVal`**:
Whenever `boolCheckKind? P cert cRetRep = some bk`, a `TVR`-related value `(vc, okVal)`
with `BoolTrueVal bk okVal` is necessarily the pinned `Bool.true` constructor in `P`. -/
theorem firBoolTrue_of_TVR_boolTrueVal {P : Program} {cert : ShapeCert} {feat : Features}
    {h : Heap F} {cRetRep : Rep} {bk : BoolCheckKind} {vc : Fir.Val} {okVal : SourceValue F}
    (hbk : boolCheckKind? P cert cRetRep = some bk)
    (htvr : TVR P cert feat h cRetRep vc okVal)
    (hbt : BoolTrueVal bk okVal) :
    FirBoolTrue P vc := by
  unfold boolCheckKind? at hbk
  cases htt : P.known.boolTrue with
  | none => simp [htt, bind, Option.bind] at hbk
  | some tt =>
    simp only [htt, bind, Option.bind] at hbk
    cases hce : Lower.ctorEntry? P tt with
    | none => simp [hce] at hbk
    | some ce =>
      rcases ce with ⟨idx, entry⟩
      simp only [hce] at hbk
      by_cases har : entry.arity == 0
      · have har0 : entry.arity = 0 := beq_iff_eq.mp har
        simp only [har, ↓reduceIte] at hbk
        obtain ⟨hget, hkeyEq⟩ := ctorEntry?_sound hce
        cases cRetRep with
        | «enum» ind =>
          simp only at hbk
          cases henum : cert.enum? ind with
          | none => simp [henum] at hbk
          | some ks =>
            simp only [henum] at hbk
            split at hbk
            · simp only [Option.some.injEq] at hbk
              subst hbk
              dsimp only [BoolTrueVal] at hbt
              cases htvr with
              | @enumVal _ _ c' idx' entry' _ _ atIdx' keyEq' _ =>
                have hNmEq : ctorNameOf idx' c'.key = ctorNameOf idx entry.key := by
                  injection hbt
                have hIdxEq : idx' = idx := ctorNameOf_idx_inj hNmEq
                subst hIdxEq
                rw [hget, Option.some.injEq] at atIdx'
                subst atIdx'
                exact ⟨c', rfl, by rw [htt, ← hkeyEq, keyEq']⟩
            · cases hbk
        | obj =>
          simp only [Option.some.injEq] at hbk
          subst hbk
          dsimp only [BoolTrueVal] at hbt
          cases htvr with
          | obj hvr =>
            cases hvr with
            | nat _ =>
              have hNm : "N" = ctorNameOf idx entry.key := by injection hbt
              exact False.elim (Lower.ctorNameOf_ne_N idx entry.key hNm.symm)
            | erased =>
              have hNm : "E" = ctorNameOf idx entry.key := by injection hbt
              exact False.elim (Lower.ctorNameOf_ne_E idx entry.key hNm.symm)
            | str _ =>
              have hNm : "S" = ctorNameOf idx entry.key := by injection hbt
              exact False.elim (Lower.ctorNameOf_ne_S idx entry.key hNm.symm)
            | @ctor c' idx' entry' fs' _ atIdx' keyEq' arityEq' _ =>
              have hNmEq : ctorNameOf idx' c'.key = ctorNameOf idx entry.key := by
                injection hbt
              have hIdxEq : idx' = idx := ctorNameOf_idx_inj hNmEq
              subst hIdxEq
              rw [hget, Option.some.injEq] at atIdx'
              subst atIdx'
              have hfsNil : fs' = [] := List.eq_nil_of_length_eq_zero (arityEq'.trans har0)
              subst hfsNil
              exact ⟨c', rfl, by rw [htt, ← hkeyEq, keyEq']⟩
        | irr | nat _ | w8 | w16 | w32 | w64 | data _ => simp at hbk
      · simp only [har, Bool.false_eq_true, ↓reduceIte] at hbk
        cases hbk

omit [DecidableEq F] in
private theorem TVRs_append {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F} :
    ∀ {rs1 rs2 : List Rep} {vs1 vs2 : List Fir.Val} {ws1 ws2 : List (SourceValue F)},
      TVRs P cert feat h rs1 vs1 ws1 →
      TVRs P cert feat h rs2 vs2 ws2 →
      TVRs P cert feat h (rs1 ++ rs2) (vs1 ++ vs2) (ws1 ++ ws2)
  | _, _, _, _, _, _, .nil, h2 => h2
  | _, _, _, _, _, _, .cons hd tl, h2 => .cons hd (TVRs_append tl h2)

private theorem valsOk_append {cert : ShapeCert} {enc : IxCC.Fir.Shape.ArrEnc} :
    ∀ {σs1 σs2 : List Shape} {vs1 vs2 : List Fir.Val},
      IxCC.Fir.Shape.ValsOk cert enc σs1 vs1 →
      IxCC.Fir.Shape.ValsOk cert enc σs2 vs2 →
      IxCC.Fir.Shape.ValsOk cert enc (σs1 ++ σs2) (vs1 ++ vs2)
  | _, _, _, _, .nil, h2 => h2
  | _, _, _, _, .cons hd tl, h2 => .cons hd (valsOk_append tl h2)

/-- Call-graph avoidance predicate in `world`: `start` never transitively calls any primary
or slow-path function in `forbidden`, witnessed by a call-closed predicate `S` containing
`start` and disjoint from `isBoundFunQName forbidden`.
This is the Aiur-world counterpart of `Src.Table.Guess.checkDoesNotReach_sound`
(`NotReachClosed`), directly enabling depth-preserving transfer via
`BoundLink.evalFnN_transfer_closed`. -/
def WorldAvoidsFunIds (world : World F) (start : String) (forbidden : List FunId) : Prop :=
  ∃ S : String → Prop,
    S start ∧
    (∀ nm, S nm → isBoundFunQName forbidden nm = false) ∧
    (∀ nm args ts locs body, S nm → world.prepare nm args = .ok (ts, locs, body) →
      exprCallsSatisfy S ts body)

/-- Depth-preserving transfer of `EvalFnN` to `maskBoundWorld world forbidden` whenever
`WorldAvoidsFunIds world start forbidden` holds. -/
theorem evalFnN_mask_of_avoids {world : World F} {start : String} {forbidden : List FunId}
    (hav : WorldAvoidsFunIds world start forbidden)
    {d : Nat} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN world d start args h r h') :
    EvalFnN (maskBoundWorld world forbidden) d start args h r h' := by
  obtain ⟨S, hStart, hDisj, hClosed⟩ := hav
  refine evalFnN_transfer_closed (w1 := world) (w2 := maskBoundWorld world forbidden)
    ⟨rfl, rfl, rfl⟩ ?_ hClosed hStart ev
  intro m a res hSm hprep
  rw [maskBoundWorld_prepare_of_false world forbidden (hDisj m hSm)]
  exact hprep

omit [Field F] [DecidableEq F] in
theorem WorldAvoidsFunIds.of_worldSub {w1 w2 : World F} (hsub : WorldSub w1 w2)
    {start : String} {forbidden : List FunId}
    (hav : WorldAvoidsFunIds w2 start forbidden) :
    WorldAvoidsFunIds w1 start forbidden := by
  obtain ⟨S, hStart, hDisj, hClosed⟩ := hav
  exact ⟨S, hStart, hDisj, fun nm args ts locs body hSm hprep =>
    hClosed nm args ts locs body hSm (hsub.prepare_sub nm args _ hprep)⟩

private theorem axiomReach_trans {p : IxCC.Src.Program} {a b c : IxCC.Src.CId}
    (h1 : IxCC.Src.Table.AxiomReach p a b) (h2 : IxCC.Src.Table.AxiomReach p b c) :
    IxCC.Src.Table.AxiomReach p a c := by
  induction h2 with
  | refl => exact h1
  | step _ hd he ih => exact .step ih hd he

omit [Field F] [DecidableEq F] in
/-- **Bridge from `IxCC.Src.Table.Guess.checkDoesNotReach_sound` to `WorldAvoidsFunIds`**:
Whenever `world` respects the source call graph `AxiomEdge` via a mapping
`toSrcCId : String → Option IxCC.Src.CId` (mapping `qualified (funName cFid)` to `some cCId`,
excluding `fCId` from non-`fFid` symbols, and mapping non-user helper calls to `none`),
an accepted `Src.Table.Guess.checkDoesNotReach src cCId fCId = .ok ()` check directly
discharges `WorldAvoidsFunIds world (qualified (funName cFid)) [fFid]` via
`IxCC.Src.Table.Guess.checkDoesNotReach_sound`! -/
theorem worldAvoidsFunIds_of_checkDoesNotReach {world : World F} {src : IxCC.Src.Program}
    {cCId fCId : IxCC.Src.CId} {cFid fFid : FunId}
    (hNoReach : IxCC.Src.Table.Guess.checkDoesNotReach src cCId fCId = .ok ())
    (toSrcCId : String → Option IxCC.Src.CId)
    (hStartCId : toSrcCId (qualified (funName cFid)) = some cCId)
    (hBoundCId : ∀ nm, isBoundFunQName [fFid] nm = true → toSrcCId nm = some fCId)
    (hNoneClosed : ∀ nm args ts locs body, toSrcCId nm = none →
      world.prepare nm args = .ok (ts, locs, body) →
      exprCallsSatisfy (fun c => toSrcCId c = none) ts body)
    (hEdgeClosed : ∀ nm cid args ts locs body, toSrcCId nm = some cid →
      world.prepare nm args = .ok (ts, locs, body) →
      exprCallsSatisfy
        (fun c => match toSrcCId c with
          | none => True
          | some cid' => IxCC.Src.Table.AxiomReach src cid cid') ts body) :
    WorldAvoidsFunIds world (qualified (funName cFid)) [fFid] := by
  have hNotReach : ¬ IxCC.Src.Table.AxiomReach src cCId fCId :=
    IxCC.Src.Table.Guess.checkDoesNotReach_sound hNoReach
  let S : String → Prop := fun nm =>
    match toSrcCId nm with
    | none => True
    | some cid => IxCC.Src.Table.AxiomReach src cCId cid
  refine ⟨S, ?_, ?_, ?_⟩
  · simp [S, hStartCId]
    exact .refl
  · intro nm hSnm
    cases hb : isBoundFunQName [fFid] nm with
    | false => rfl
    | true =>
      have hcid := hBoundCId nm hb
      simp only [S, hcid] at hSnm
      exact False.elim (hNotReach hSnm)
  · intro nm args ts locs body hSnm hprep
    cases hcid : toSrcCId nm with
    | none =>
      exact InlineFuseDriverBridge.exprCallsSatisfy_mono (fun c hc => by simp [S, hc])
        (hNoneClosed nm args ts locs body hcid hprep)
    | some cid =>
      simp only [S, hcid] at hSnm
      have hEdge := hEdgeClosed nm cid args ts locs body hcid hprep
      refine InlineFuseDriverBridge.exprCallsSatisfy_mono (fun c hc => ?_) hEdge
      cases hc' : toSrcCId c with
      | none => simp [S, hc']
      | some cid' =>
        simp only [hc'] at hc
        simp only [S, hc']
        exact axiomReach_trans hSnm hc

/-- Lift `ShapeCheckSpecs` backward along `WorldSub w1 w2`. -/
theorem ShapeCheckSpecs.of_worldSub {w1 w2 : World F} (hsub : WorldSub w1 w2)
    (specs : ShapeCheckSpecs w2) : ShapeCheckSpecs w1 where
  fc := specs.fc
  check_u8 := fun v h r h' ev => specs.check_u8 v h r h' (evalFn_of_worldSub hsub ev)
  check_u16 := fun v h r h' ev => specs.check_u16 v h r h' (evalFn_of_worldSub hsub ev)
  check_u24 := fun v h r h' ev => specs.check_u24 v h r h' (evalFn_of_worldSub hsub ev)
  check_u56 := fun v h r h' ev => specs.check_u56 v h r h' (evalFn_of_worldSub hsub ev)
  sub_borrow_56 := fun x y h r h' hx hy ev =>
    specs.sub_borrow_56 x y h r h' hx hy (evalFn_of_worldSub hsub ev)
  u32_from_fields := fun raw h r h' ev => specs.u32_from_fields raw h r h' (evalFn_of_worldSub hsub ev)
  u64_from_fields := fun raw h r h' ev => specs.u64_from_fields raw h r h' (evalFn_of_worldSub hsub ev)

/-- Per-entry validity of a resolved `guess` specification `g` in `(P, cert, world)`:
aligns subject/checker FIR IDs, shapes, `TVR` reps, `U4` shape checkability, `BoolCheckKind`,
and the `WorldHasFn` binding to `guessWrapperBody`. -/
structure GuessSpecValid (P : Program) (cert : ShapeCert) (world : World F)
    (g : ResolvedGuess) : Prop where
  fBound : g.fFunId < P.size
  cBound : g.cFunId < P.size
  fFun : ∃ fd, P.fun? g.fFunId = some fd
  cFun : ∃ cd, P.fun? g.cFunId = some cd
  fName_eq : g.fName = funName g.fFunId
  cName_eq : g.cName = funName g.cFunId
  retRep_eq : g.retRep = funRetRep P cert g.fFunId
  shapeOk : isShapeCheckableRep P cert (scanFeatures P) (cert.datas.length + 2) g.retRep = true
  paramNames_nodup : g.paramNames.Nodup
  noReserved : "g_y" ∉ g.paramNames ∧ "g_raw" ∉ g.paramNames
  cParams_eq : (cert.fn g.cFunId).params = (cert.fn g.fFunId).params ++ [(cert.fn g.fFunId).ret]
  cParamReps_eq : ∀ fd cd, P.fun? g.fFunId = some fd → P.fun? g.cFunId = some cd →
    funParamReps P cert g.cFunId cd = funParamReps P cert g.fFunId fd ++ [g.retRep]
  boolCheck_eq : boolCheckKind? P cert (funRetRep P cert g.cFunId) = some g.boolCheck
  hasWrapper : WorldHasFn world (qualified g.fName) g.paramNames
    (qualifyExprF F (guessWrapperBody P cert (scanFeatures P) g).1)

omit [DecidableEq F] in
theorem GuessSpecValid.of_worldSub {P : Program} {cert : ShapeCert}
    {w1 w2 : World F} (hsub : WorldSub w1 w2) {g : ResolvedGuess}
    (hv : GuessSpecValid P cert w2 g) : GuessSpecValid P cert w1 g where
  fBound := hv.fBound
  cBound := hv.cBound
  fFun := hv.fFun
  cFun := hv.cFun
  fName_eq := hv.fName_eq
  cName_eq := hv.cName_eq
  retRep_eq := hv.retRep_eq
  shapeOk := hv.shapeOk
  paramNames_nodup := hv.paramNames_nodup
  noReserved := hv.noReserved
  cParams_eq := hv.cParams_eq
  cParamReps_eq := hv.cParamReps_eq
  boolCheck_eq := hv.boolCheck_eq
  hasWrapper := fun args ts locs e hprep =>
    hv.hasWrapper args ts locs e (hsub.prepare_sub _ args _ hprep)

/-- Topological acyclicity of `guessSpecs` in `world`:
for every suffix `g :: rest`, no checker in `g :: rest` transitively calls `g.fFunId`
(nor its slow-path wrapper `g.fFunId_slow`), and `g.fFunId` does not repeat in `rest`.
Any finite acyclic call-graph of `guess` entries admits a topological ordering satisfying
`GuessSpecsAcyclic`. -/
inductive GuessSpecsAcyclic (world : World F) : List ResolvedGuess → Prop where
  | nil : GuessSpecsAcyclic world []
  | cons {g : ResolvedGuess} {rest : List ResolvedGuess}
      (hFresh : ∀ g' ∈ rest, g'.fFunId ≠ g.fFunId)
      (hAvoidSelf : WorldAvoidsFunIds world (qualified g.cName) [g.fFunId])
      (hAvoidRest : ∀ g' ∈ rest, WorldAvoidsFunIds world (qualified g'.cName) [g.fFunId])
      (hTail : GuessSpecsAcyclic world rest) :
      GuessSpecsAcyclic world (g :: rest)

omit [Field F] [DecidableEq F] in
theorem GuessSpecsAcyclic.of_worldSub {w1 w2 : World F} (hsub : WorldSub w1 w2) :
    ∀ {gs : List ResolvedGuess}, GuessSpecsAcyclic w2 gs → GuessSpecsAcyclic w1 gs
  | _, .nil => .nil
  | _, .cons hF hSelf hRest hTail =>
    .cons hF (hSelf.of_worldSub hsub)
      (fun g' hg' => (hRest g' hg').of_worldSub hsub)
      (hTail.of_worldSub hsub)

omit [Field F] [DecidableEq F] in
/-- Convenience constructor for `GuessSpecsAcyclic` when no checker in `gs` calls ANY
guessed function in `gs` (independent guess specs). -/
theorem guessSpecsAcyclic_of_all_avoid {world : World F} :
    ∀ {gs : List ResolvedGuess},
      (gs.map (·.fFunId)).Nodup →
      (∀ g ∈ gs, WorldAvoidsFunIds world (qualified g.cName) (gs.map (·.fFunId))) →
      GuessSpecsAcyclic world gs
  | [], _, _ => .nil
  | g :: rest, hnd, hall => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hSub : ∀ (x : ResolvedGuess),
        WorldAvoidsFunIds world (qualified x.cName) (g.fFunId :: rest.map (·.fFunId)) →
        WorldAvoidsFunIds world (qualified x.cName) [g.fFunId] := by
      intro x ⟨S, hStart, hDisj, hClosed⟩
      refine ⟨S, hStart, fun nm hSnm => ?_, hClosed⟩
      have hd := hDisj nm hSnm
      simp only [isBoundFunQName, List.any_cons, Bool.or_eq_false_iff] at hd
      simp [isBoundFunQName, hd.1]
    have hSubRest : ∀ (x : ResolvedGuess),
        WorldAvoidsFunIds world (qualified x.cName) (g.fFunId :: rest.map (·.fFunId)) →
        WorldAvoidsFunIds world (qualified x.cName) (rest.map (·.fFunId)) := by
      intro x ⟨S, hStart, hDisj, hClosed⟩
      refine ⟨S, hStart, fun nm hSnm => ?_, hClosed⟩
      have hd := hDisj nm hSnm
      simp only [isBoundFunQName, List.any_cons, Bool.or_eq_false_iff] at hd
      exact hd.2
    refine .cons
      (fun g' hg' heq => hnd.1 (List.mem_map.mpr ⟨g', hg', heq⟩))
      (hSub g (hall g List.mem_cons_self))
      (fun g' hg' => hSub g' (hall g' (List.mem_cons_of_mem _ hg')))
      (guessSpecsAcyclic_of_all_avoid hnd.2
        (fun g' hg' => hSubRest g' (hall g' (List.mem_cons_of_mem _ hg'))))

/-- **World Contract with Verified Acyclic `guess` Wrappers (`GuessLoweredWorld`, `S3-7`)**:
Extends `TypedLoweredWorld` (via `BoundLoweredWorld` on non-guessed functions) with:
- `shapeCheck : ShapeCheckSpecs world` for `U4` range-check & word-conversion helpers,
- `specsValid`: verified `guessWrapperBody` entries and FIR signature alignment for every
  `g ∈ guessSpecs`, and
- `acyclic`: an acyclic call graph (`GuessSpecsAcyclic world guessSpecs`). -/
structure GuessLoweredWorld (P : Program) (cert : ShapeCert) (sched : CircuitSchedule)
    (lp : LoweredProgram) (guessSpecs : List ResolvedGuess) (world : World F) : Prop where
  boundWorld : BoundLoweredWorld P cert sched lp
    (guessSpecs.map fun g => (g.fFunId, qualified g.fName)) world
  shapeCheck : ShapeCheckSpecs world
  specsValid : ∀ g ∈ guessSpecs, GuessSpecValid P cert world g
  acyclic : GuessSpecsAcyclic world guessSpecs

/-- Masking the head guessed function `g.fFunId` drops `g :: rest` to a valid
`GuessLoweredWorld` on `rest` over `maskBoundWorld world [g.fFunId]`. -/
theorem GuessLoweredWorld.maskHead {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {g : ResolvedGuess} {rest : List ResolvedGuess} {world : World F}
    (glw : GuessLoweredWorld P cert sched lp (g :: rest) world) :
    GuessLoweredWorld P cert sched lp rest (maskBoundWorld world [g.fFunId]) := by
  have hsub := worldSub_maskBoundWorld world [g.fFunId]
  have htr : ∀ nm args h r h', InlineFuseProof.isProgQName nm = false →
      EvalFn (maskBoundWorld world [g.fFunId]) nm args h r h' →
      EvalFn world nm args h r h' :=
    fun _ _ _ _ _ _ ev => evalFn_of_worldSub hsub ev
  have hTail : GuessSpecsAcyclic world rest := by
    cases glw.acyclic with | cons _ _ _ ht => exact ht
  refine ⟨?_, glw.shapeCheck.of_worldSub hsub,
    fun g' hg' => (glw.specsValid g' (List.mem_cons_of_mem _ hg')).of_worldSub hsub,
    hTail.of_worldSub hsub⟩
  refine ⟨glw.boundWorld.lowered,
    fun hne => byteCheckSpec_transfer htr (glw.boundWorld.byteCheck hne),
    fun hu64 => u64Contracts_transfer htr (glw.boundWorld.u64 hu64),
    fun hu64 => u32LibraryContracts_transfer htr (glw.boundWorld.u32Lib hu64),
    fun fDef hfn hnotRest args ts locs expr hprep => ?_,
    fun nm args ts locs body hnu hprep =>
      glw.boundWorld.helpersClosed nm args ts locs body hnu (hsub.prepare_sub _ _ _ hprep)⟩
  by_cases hgB : isBoundFunQName [g.fFunId] (qualified fDef.name) = true
  · simp [maskBoundWorld, hgB] at hprep
  · have hgF : isBoundFunQName [g.fFunId] (qualified fDef.name) = false := Bool.eq_false_iff.mpr hgB
    rw [maskBoundWorld_prepare_of_false world [g.fFunId] hgF] at hprep
    have hnotAll : isBoundFunQName
        (((g :: rest).map fun x => (x.fFunId, qualified x.fName)).map Prod.fst)
        (qualified fDef.name) = false := by
      simp only [List.map_cons, isBoundFunQName, List.any_cons, Bool.or_eq_false_iff] at hgF hnotRest ⊢
      exact ⟨hgF.1, hnotRest⟩
    exact glw.boundWorld.hasUnboundFn fDef hfn hnotAll args ts locs expr hprep

/-- Per-entry FIR semantic soundness of a `guess` pair `(g.fFunId, g.cFunId)`:
whenever the checker `g.cFunId` accepts `(vs ++ [y])` (returning the pinned `Bool.true`
constructor in `P`), the subject `g.fFunId` terminates on `vs` with `y`.
Discharged from the kernel-verified `guess` uniqueness theorem via
`Recheck.Proof.GuessBridge` (`guessEntrySound_of_frontFir_runG`). -/
def GuessEntrySound (P : Program) (g : ResolvedGuess) : Prop :=
  ∀ (vs : List Fir.Val) (y : Fir.Val) (kc : Nat) (vc : Fir.Val),
    Fir.run P kc g.cFunId (vs ++ [y]) = .ok vc →
    FirBoolTrue P vc →
    ∃ kf : Nat, Fir.run P kf g.fFunId vs = .ok y

/-- **Whole-Program Typed Backward Simulation with Verified Acyclic `guess` Wrappers
(`typed_backward_sound_with_guesses`, `S3-7`)**:
Discharges `hCheckerBackward` mutually with ALL normal and guessed FIR calls in a
`GuessLoweredWorld` — zero abstract `hCheckerBackward` hypothesis!
Every `EvalFn` derivation of ANY function `f` in `P` (whether guessed, a checker, or
arbitrary caller of guessed functions across arbitrary acyclic guess nesting) yields a
terminating `Fir.run P k f vs = .ok v` with `TVR`-related result `v`. -/
theorem typed_backward_sound_with_guesses
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {guessSpecs : List ResolvedGuess} {world : World F}
    (glw : GuessLoweredWorld P cert sched lp guessSpecs world)
    (hnc : TypedBackward.natCoreProgram P cert = true)
    (hGuessSound : ∀ g ∈ guessSpecs, GuessEntrySound P g)
    {f : FunId} {fd : Fun} (hfun : P.fun? f = some fd) (hsz : f < P.size)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (htvrs : TVRs P cert (scanFeatures P) h (funParamReps P cert f fd) vs ws)
    (hvsOk : IxCC.Fir.Shape.ValsOk cert TypedBackward.dummyEnc (cert.fn f).params vs)
    (ev : EvalFn world (qualified (funName f)) ws h r h') :
    ∃ k v, Fir.run P k f vs = .ok v ∧
      TVR P cert (scanFeatures P) h' (funRetRep P cert f) v r := by
  induction guessSpecs generalizing world f fd vs ws h h' r with
  | nil =>
    exact typed_backward_sound_bound glw.shapeCheck.fc glw.boundWorld
      (fun _ _ hm => by cases hm) hnc hfun hsz htvrs hvsOk ev
  | cons g rest ih =>
    have hAcyc := glw.acyclic
    cases hAcyc with
    | cons _ hAvoidSelf hAvoidRest _ =>
      let wRest := maskBoundWorld world [g.fFunId]
      have glwRest : GuessLoweredWorld P cert sched lp rest wRest := glw.maskHead
      have hGuessRest : ∀ g' ∈ rest, GuessEntrySound P g' :=
        fun g' hg' => hGuessSound g' (List.mem_cons_of_mem _ hg')
      have hBound : ∀ fid chip,
          (fid, chip) ∈ ((g :: rest).map fun x => (x.fFunId, qualified x.fName)) →
          BoundSound P cert world fid chip := by
        intro fid chip hmem
        rw [List.mem_map] at hmem
        obtain ⟨g', hg'Mem, hPairEq⟩ := hmem
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPairEq
        have hValid := glw.specsValid g' hg'Mem
        have hAvoid : WorldAvoidsFunIds world (qualified g'.cName) [g.fFunId] := by
          rcases List.mem_cons.mp hg'Mem with rfl | hInRest
          · exact hAvoidSelf
          · exact hAvoidRest g' hInRest
        refine BoundSound.ofChipAndBody
          (firSpec := fun vs0 y0 =>
            ∃ kc vc, Fir.run P kc g'.cFunId (vs0 ++ [y0]) = .ok vc ∧ FirBoolTrue P vc)
          ⟨?_⟩
          (fun vs0 y0 ⟨kc, vc, hrun, hbt⟩ => hGuessSound g' hg'Mem vs0 y0 kc vc hrun hbt)
          (fun _ _ _ _ ev' => by rw [hValid.fName_eq]; exact ev')
        intro fd' hfun' vs0 ws0 h0 r0 h1 htvrs0 hvsOk0 evChip
        obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn evChip
        have hcQual : qualifyName g'.cName = qualified g'.cName := by
          rw [hValid.cName_eq]; exact Lower.qualifyName_funName g'.cFunId
        obtain ⟨⟨yFir, htvrY1⟩, ⟨dChk, hKey, okVal, _, hExtKey, evChkN, hBoolOk⟩⟩ :=
          eval_guessWrapper_inv_N glw.shapeCheck g' hValid.shapeOk hValid.paramNames_nodup
            hValid.noReserved hcQual hValid.hasWrapper evN
        have evChkRest : EvalFn wRest (qualified (funName g'.cFunId)) (ws0 ++ [r0]) hKey okVal h1 := by
          rw [← hValid.cName_eq]
          exact (evalFnN_mask_of_avoids hAvoid evChkN).toEvalFn
        obtain ⟨cd, hcd⟩ := hValid.cFun
        have htvrYKey : TVR P cert (scanFeatures P) hKey g'.retRep yFir r0 :=
          TVR_heap_indep_of_shapeCheckable hValid.shapeOk htvrY1
        have htvrsC : TVRs P cert (scanFeatures P) hKey
            (funParamReps P cert g'.cFunId cd) (vs0 ++ [yFir]) (ws0 ++ [r0]) := by
          rw [hValid.cParamReps_eq fd' cd hfun' hcd]
          exact TVRs_append (htvrs0.extend hExtKey) (.cons htvrYKey .nil)
        have hvalOkY : IxCC.Fir.Shape.ValOk cert TypedBackward.dummyEnc (cert.fn g'.fFunId).ret yFir :=
          valOk_of_TVR_shapeCheckable
            (by simpa [funRetRep, hValid.retRep_eq] using hValid.shapeOk)
            (by simpa [funRetRep, hValid.retRep_eq] using htvrY1)
        have hvalsOkC : IxCC.Fir.Shape.ValsOk cert TypedBackward.dummyEnc
            (cert.fn g'.cFunId).params (vs0 ++ [yFir]) := by
          rw [hValid.cParams_eq]
          exact valsOk_append hvsOk0 (.cons hvalOkY .nil)
        obtain ⟨kc, vc, hrunC, htvrC⟩ :=
          ih glwRest hGuessRest hcd hValid.cBound htvrsC hvalsOkC evChkRest
        have hbtC : FirBoolTrue P vc :=
          firBoolTrue_of_TVR_boolTrueVal hValid.boolCheck_eq htvrC hBoolOk
        exact ⟨yFir, ⟨kc, vc, hrunC, hbtC⟩, by rw [← hValid.retRep_eq]; exact htvrY1⟩
      exact typed_backward_sound_bound glw.shapeCheck.fc glw.boundWorld hBound hnc
        hfun hsz htvrs hvsOk ev

/-- **Clock-Bounded Guess Checker Simulation (`eval_guessWrapper_checker_bounded`, `S3-7`)**:
When `g`'s checker avoids all guessed functions in `guessSpecs`, an `EvalFnN world d`
derivation of the guess-lowered subject `g.fFunId` yields a canonical `TVR`-related
witness `yFir` accepted by `Fir.run P kc g.cFunId (vs ++ [yFir]) = .ok vc` with explicit
clock budget `kc ≤ d + B` (via `dChecker < d` and `TypedBackward.typed_backward_sound_bounded`),
composing directly with `FuelErase`'s `k ≤ minFuel` budget! -/
theorem eval_guessWrapper_checker_bounded
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {guessSpecs : List ResolvedGuess} {world : World F}
    (glw : GuessLoweredWorld P cert sched lp guessSpecs world)
    (hcore : TypedBackward.coreProgram P cert = true)
    {g : ResolvedGuess} (hgMem : g ∈ guessSpecs)
    (hChkGuessFree : WorldAvoidsFunIds world (qualified g.cName) (guessSpecs.map (·.fFunId)))
    {fd : Fun} (hfun : P.fun? g.fFunId = some fd)
    {d B : Nat} {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hbud : TypedBackward.PtrEqClockBudget P cert sched h' (some B))
    (htvrs : TVRs P cert (scanFeatures P) h (funParamReps P cert g.fFunId fd) vs ws)
    (hvsOk : IxCC.Fir.Shape.ValsOk cert TypedBackward.dummyEnc (cert.fn g.fFunId).params vs)
    (evN : EvalFnN world d (qualified (funName g.fFunId)) ws h r h') :
    ∃ (yFir vc : Fir.Val) (kc : Nat),
      kc ≤ d + B ∧
      Fir.run P kc g.cFunId (vs ++ [yFir]) = .ok vc ∧
      FirBoolTrue P vc ∧
      TVR P cert (scanFeatures P) h' (funRetRep P cert g.fFunId) yFir r := by
  have hValid := glw.specsValid g hgMem
  have hcQual : qualifyName g.cName = qualified g.cName := by
    rw [hValid.cName_eq]; exact Lower.qualifyName_funName g.cFunId
  have evN' : EvalFnN world d (qualified g.fName) ws h r h' := by
    rw [hValid.fName_eq]; exact evN
  obtain ⟨⟨yFir, htvrY'⟩, ⟨dChk, hKey, okVal, hdLt, hExtKey, evChkN, hBoolOk⟩⟩ :=
    eval_guessWrapper_inv_N glw.shapeCheck g hValid.shapeOk hValid.paramNames_nodup
      hValid.noReserved hcQual hValid.hasWrapper evN'
  have hMapEq : (guessSpecs.map fun x => (x.fFunId, qualified x.fName)).map Prod.fst =
      guessSpecs.map (·.fFunId) := by
    simp [List.map_map, Function.comp_def]
  have evChkMask : EvalFnN (maskBoundWorld world
      ((guessSpecs.map fun x => (x.fFunId, qualified x.fName)).map Prod.fst))
      dChk (qualified (funName g.cFunId)) (ws ++ [r]) hKey okVal h' := by
    rw [hMapEq, ← hValid.cName_eq]
    exact evalFnN_mask_of_avoids hChkGuessFree evChkN
  obtain ⟨cd, hcd⟩ := hValid.cFun
  have htvrYKey : TVR P cert (scanFeatures P) hKey g.retRep yFir r :=
    TVR_heap_indep_of_shapeCheckable hValid.shapeOk htvrY'
  have htvrsC : TVRs P cert (scanFeatures P) hKey
      ((cd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn g.cFunId).var p))
      (vs ++ [yFir]) (ws ++ [r]) := by
    change TVRs P cert (scanFeatures P) hKey (funParamReps P cert g.cFunId cd) (vs ++ [yFir]) (ws ++ [r])
    rw [hValid.cParamReps_eq fd cd hfun hcd]
    exact TVRs_append (htvrs.extend hExtKey) (.cons htvrYKey .nil)
  have hvalOkY : IxCC.Fir.Shape.ValOk cert TypedBackward.dummyEnc (cert.fn g.fFunId).ret yFir :=
    valOk_of_TVR_shapeCheckable
      (by simpa [funRetRep, hValid.retRep_eq] using hValid.shapeOk)
      (by simpa [funRetRep, hValid.retRep_eq] using htvrY')
  have hvalsOkC : IxCC.Fir.Shape.ValsOk cert TypedBackward.dummyEnc
      (cert.fn g.cFunId).params (vs ++ [yFir]) := by
    rw [hValid.cParams_eq]
    exact valsOk_append hvsOk (.cons hvalOkY .nil)
  obtain ⟨kc, vc, hkcBnd, hrunC, htvrC⟩ :=
    TypedBackward.typed_backward_sound_bounded glw.shapeCheck.fc glw.boundWorld.toMaskWorld
      hcore hcd hValid.cBound hbud htvrsC hvalsOkC evChkMask
  have hbtC : FirBoolTrue P vc :=
    firBoolTrue_of_TVR_boolTrueVal hValid.boolCheck_eq htvrC hBoolOk
  exact ⟨yFir, vc, kc, by omega, hrunC, hbtC, by rw [← hValid.retRep_eq]; exact htvrY'⟩

/-- **Bridge from `IxCC.Recheck.Proof.GuessBridge` & `Src.RunG` to `GuessEntrySound`**:
Discharges `GuessEntrySound f.fir g` directly from `Recheck.runFir cfg srcP c = .ok f`,
`IxCC.Recheck.GuessDetAgree f.src`, `Src.RunG.guess`, `front_fir_structured_guess_backward_safe`,
and `front_fir_structured_forward_vr_eq`! -/
theorem guessEntrySound_of_frontFir_runG
    {cfg : IxCC.Recheck.Config} {srcP : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir}
    (hf : IxCC.Recheck.runFir cfg srcP c = .ok f)
    (g : ResolvedGuess)
    {entry : IxCC.Src.GuessEntry} {boolTrueC : IxCC.Src.CId}
    (hEntry : f.src.table.guessOf g.fCId = some entry)
    (hChkId : entry.checker = g.cCId)
    (hBoolTrueSrc : f.src.known.boolTrue = some boolTrueC)
    (hAgree : IxCC.Recheck.GuessDetAgree f.src)
    {idxF idxC : Nat} {addrF addrC : Ixon.Address}
    (hsrcF : f.src.roots[idxF]? = some (addrF, g.fCId))
    (hexpF : f.fir.exports[idxF]? = some g.fFunId)
    (hsrcC : f.src.roots[idxC]? = some (addrC, g.cCId))
    (hexpC : f.fir.exports[idxC]? = some g.cFunId)
    (hBoolObs : ∀ vSrc vc, FirBoolTrue f.fir vc → f.srcObs vSrc = IxCC.Fir.obsV vc →
      vSrc = .con boolTrueC [] [] [])
    (hAlign : ∀ (vs : List Fir.Val) (y : Fir.Val),
      (∃ kc vc, Fir.run f.fir kc g.cFunId (vs ++ [y]) = .ok vc ∧ FirBoolTrue f.fir vc) →
      ∃ (srcArgs : List IxCC.Src.Value) (srcY : IxCC.Src.Value) (o : IxCC.Sem.Obs),
        srcArgs.length = entry.arity ∧
        IxCC.Recheck.StructuredArgs f srcArgs vs ∧
        IxCC.Recheck.StructuredArgs f (srcArgs ++ [srcY]) (vs ++ [y]) ∧
        IxCC.Recheck.ExactDeclaredFO f.src idxF vs.length ∧
        f.CoveredFO cfg c idxC (vs ++ [y]).length ∧
        (∀ k', IxCC.Src.run f.src k' g.cCId (srcArgs ++ [srcY]) ≠ .stuck) ∧
        (∃ vAnf0, IxCC.Fir.Proof.VR f.anf vAnf0 y) ∧
        f.srcObs srcY = some o ∧
        IxCC.Fir.obsV y = some o) :
    GuessEntrySound f.fir g := by
  intro vs y kc vc hrunC hbtC
  obtain ⟨srcArgs, srcY, o, hArity, hargsF, hargsC, hexactF, hcovC, hnsC, hvY, hoSrc, hoFir⟩ :=
    hAlign vs y ⟨kc, vc, hrunC, hbtC⟩
  obtain ⟨vSrcC, hRunGC, _, hObsC⟩ :=
    IxCC.Recheck.front_fir_structured_guess_backward_safe hf hsrcC hexpC hargsC hcovC hrunC hnsC
  have hvSrcTrue : vSrcC = .con boolTrueC [] [] [] := hBoolObs vSrcC vc hbtC hObsC
  subst hvSrcTrue
  have hRunGF : IxCC.Src.RunG f.src [] g.fCId srcArgs srcY :=
    .guess hEntry hArity hBoolTrueSrc (hChkId ▸ hRunGC)
  obtain ⟨kSrc, hSrcRun⟩ := IxCC.Recheck.runG_to_run_of_detAgree hAgree hRunGF
  exact IxCC.Recheck.front_fir_structured_forward_vr_eq hf hsrcF hexpF hargsF hexactF
    hSrcRun hvY hoSrc hoFir

/-- **End-to-End Whole-Program Bridge (`EvalFn` in `GuessLoweredWorld` → `Src.RunG`)**:
Composes `typed_backward_sound_with_guesses` with `Recheck.front_fir_structured_guess_backward_safe`,
lifting any Aiur `EvalFn` derivation (in a program with verified acyclic `guess` wrappers)
directly to `IxCC.Src.RunG` with matching observation! -/
theorem typed_backward_sound_with_guesses_runG
    {cfg : IxCC.Recheck.Config} {srcP : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir}
    (hf : IxCC.Recheck.runFir cfg srcP c = .ok f)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {guessSpecs : List ResolvedGuess} {world : World F}
    (glw : GuessLoweredWorld f.fir cert sched lp guessSpecs world)
    (hnc : TypedBackward.natCoreProgram f.fir cert = true)
    (hGuessSound : ∀ g ∈ guessSpecs, GuessEntrySound f.fir g)
    {idx : Nat} {addr : Ixon.Address} {root : IxCC.Src.CId} {fid : FunId} {fd : Fun}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some fid)
    (hfun : f.fir.fun? fid = some fd) (hsz : fid < f.fir.size)
    {srcArgs : List IxCC.Src.Value} {vs : List Fir.Val} {ws : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F}
    (hargs : IxCC.Recheck.StructuredArgs f srcArgs vs)
    (hcov : f.CoveredFO cfg c idx vs.length)
    (hns : ∀ k', IxCC.Src.run f.src k' root srcArgs ≠ .stuck)
    (htvrs : TVRs f.fir cert (scanFeatures f.fir) h (funParamReps f.fir cert fid fd) vs ws)
    (hvsOk : IxCC.Fir.Shape.ValsOk cert TypedBackward.dummyEnc (cert.fn fid).params vs)
    (ev : EvalFn world (qualified (funName fid)) ws h r h') :
    ∃ (vFir : Fir.Val) (vSrc : IxCC.Src.Value),
      TVR f.fir cert (scanFeatures f.fir) h' (funRetRep f.fir cert fid) vFir r ∧
      IxCC.Src.RunG f.src [] root srcArgs vSrc ∧
      f.srcObs vSrc = IxCC.Fir.obsV vFir := by
  obtain ⟨k, vFir, hrun, htvr⟩ :=
    typed_backward_sound_with_guesses glw hnc hGuessSound hfun hsz htvrs hvsOk ev
  obtain ⟨vSrc, hRunG, _, hObs⟩ :=
    IxCC.Recheck.front_fir_structured_guess_backward_safe hf hsrc hexp hargs hcov hrun hns
  exact ⟨vFir, vSrc, htvr, hRunG, hObs⟩

end GuessWholeProgram

/-! ## Section 7: Axiom Audit (`#print axioms`) -/

/-- info: 'IxCC.AiurBackend.GuessLowerProof.evalRhs_foldOversizedNatCmpRhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalRhs_foldOversizedNatCmpRhs

/-- info: 'IxCC.AiurBackend.GuessLowerProof.eval_foldOversizedCallStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_foldOversizedCallStep

/-- info: 'IxCC.AiurBackend.GuessLowerProof.evalRhs_foldWord64Rhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalRhs_foldWord64Rhs

/-- info: 'IxCC.AiurBackend.GuessLowerProof.eval_foldWord64SubStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_foldWord64SubStep

/-- info: 'IxCC.AiurBackend.GuessLowerProof.eval_foldWord64VarSubStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_foldWord64VarSubStep

/-- info: 'IxCC.AiurBackend.GuessLowerProof.eval_foldWord64VarSubStep_ofNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_foldWord64VarSubStep_ofNat

/-- info: 'IxCC.AiurBackend.GuessLowerProof.shapeCheckExpr_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shapeCheckExpr_sound

/-- info: 'IxCC.AiurBackend.GuessLowerProof.eval_guessWrapper_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_guessWrapper_inv

/-- info: 'IxCC.AiurBackend.GuessLowerProof.guess_backward_denotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guess_backward_denotation

/-- info: 'IxCC.AiurBackend.GuessLowerProof.guess_backward_runG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guess_backward_runG

/-- info: 'IxCC.AiurBackend.GuessLowerProof.valOk_lt_natLimit_of_isSmallNatShape' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms valOk_lt_natLimit_of_isSmallNatShape

/-- info: 'IxCC.AiurBackend.GuessLowerProof.valOk_lt_2p64_of_isWord64Shape' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms valOk_lt_2p64_of_isWord64Shape

/-- info: 'IxCC.AiurBackend.GuessLowerProof.envOk_implies_smallNatEnv' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms envOk_implies_smallNatEnv

/-- info: 'IxCC.AiurBackend.GuessLowerProof.envOk_implies_word64Env' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms envOk_implies_word64Env

/-- info: 'IxCC.AiurBackend.GuessLowerProof.evalCall_foldOversizedNatCmpPure_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_foldOversizedNatCmpPure_fwd

/-- info: 'IxCC.AiurBackend.GuessLowerProof.evalCall_foldOversizedNatCmpPure_bwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_foldOversizedNatCmpPure_bwd

/-- info: 'IxCC.AiurBackend.GuessLowerProof.evalCall_foldOversizedNatCmp_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_foldOversizedNatCmp_fwd

/-- info: 'IxCC.AiurBackend.GuessLowerProof.evalCall_foldOversizedNatCmp_bwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_foldOversizedNatCmp_bwd

/-- info: 'IxCC.AiurBackend.GuessLowerProof.evalCall_foldWord64_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_foldWord64_fwd

/-- info: 'IxCC.AiurBackend.GuessLowerProof.evalCall_foldWord64_bwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_foldWord64_bwd

/-- info: 'IxCC.AiurBackend.GuessLowerProof.shapeCheckExpr_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shapeCheckExpr_fwd

/-- info: 'IxCC.AiurBackend.GuessLowerProof.eval_guessWrapper_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_guessWrapper_fwd

/-- info: 'IxCC.AiurBackend.GuessLowerProof.shapeCheckExpr_sound_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shapeCheckExpr_sound_N

/-- info: 'IxCC.AiurBackend.GuessLowerProof.eval_guessWrapper_inv_N' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_guessWrapper_inv_N

/-- info: 'IxCC.AiurBackend.GuessLowerProof.funScoped_of_checkFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms funScoped_of_checkFunction

/-- info: 'IxCC.AiurBackend.GuessLowerProof.valOk_of_TVR_shapeCheckable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valOk_of_TVR_shapeCheckable

/-- info: 'IxCC.AiurBackend.GuessLowerProof.firBoolTrue_of_TVR_boolTrueVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firBoolTrue_of_TVR_boolTrueVal

/-- info: 'IxCC.AiurBackend.GuessLowerProof.worldAvoidsFunIds_of_checkDoesNotReach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms worldAvoidsFunIds_of_checkDoesNotReach

/-- info: 'IxCC.AiurBackend.GuessLowerProof.typed_backward_sound_with_guesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_backward_sound_with_guesses

/-- info: 'IxCC.AiurBackend.GuessLowerProof.eval_guessWrapper_checker_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_guessWrapper_checker_bounded

/-- info: 'IxCC.AiurBackend.GuessLowerProof.guessEntrySound_of_frontFir_runG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guessEntrySound_of_frontFir_runG

/-- info: 'IxCC.AiurBackend.GuessLowerProof.typed_backward_sound_with_guesses_runG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_backward_sound_with_guesses_runG

end IxCC.AiurBackend.GuessLowerProof
