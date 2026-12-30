import IxCCAiur.TypedBackwardCore
import IxCCAiur.Peephole

set_option autoImplicit false

namespace IxCC.AiurBackend.TypedBackward

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program Fun FunId Var JoinId Arg Rhs Code Alt CtorInfo Env
  evalArgs lookupJ projVal boolVal evalRhs evalCall bindAll primResult natArgs)
open IxCC.Key
open IxCC.Lam (Lit Prim)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert FunShapes ValOk ValsOk EnvOk ArgOk ArgsOk ParamsOk
  PrimOk RhsOk CodeOk AltsOk OptOk Checked)
open IxCC.AiurBackend.Lower
  (Ty Expr Pat Fn natLimit natDigits moduleName qualified objName bytesName objQName bytesQName
   objTy bytesTy funName entryName jpFunName localName entryParamName ctorNameOf
   allDistinct objCtorNames mk natE erasedE bytesE strE pN pC callE vE litE letE seqE
   matchE addE subE assertion trapE wordE qualifyName qualifyTy qualifyExpr qualifyPat
   qualifyExprF qualifyPatF isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF
   AllLocalLt qualifyName_obj ctorEntry?_sound ctorEntry?_complete ctorNameOf_inj_of_nodup
   localName_inj entryParamName_inj qualifyName_funName qualifyName_jpFunName qualifyName_entryName
   qualifyName_u64_from_field qualifyName_u64_to_field qualifyName_u64_and qualifyName_u64_or
   qualifyName_u64_xor)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Gadgets
open IxCC.AiurBackend.World
open IxCC.AiurBackend.Backward
  (BytesRep VR VRs VR_N_inv VR_E_inv VR_S_inv VR_ctor_inv
   EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN
   evalFnN_plain_inv evalExprN_literal_inv evalExprN_var_inv evalExprN_let_bind_inv
   evalExprN_let_wildcard_inv evalExprN_call_inv evalExprN_construct_inv
   evalExprN_store_inv evalExprN_load_inv evalExprN_ptrEq_inv evalExprN_binary_inv evalArgsN_append_inv
   eval_bytesE eval_projE EvalCapArgs find?_eq_of_evalCapArgs eval_capNames
   firstPerKey_nil_find?)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.PtrEqReflect
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedGadgets

/-! ## Section 9: Active Peephole Integration (`evalExprN_of_rewriteExpr_peephole` & `EvalExprSplit`)

Integrates `Peephole.evalExprN_of_rewriteExpr` (removing the `isCleanNoU32` restriction!)
both directly (`evalExprN_of_rewriteExpr_peephole`) and through a user-call-depth-indexed
evaluator `EvalExprSplit` that keeps recursive Fir user/join-point call depth `u` **exact** across
active `Peephole.rewriteExpr` rewrites (while treating all library/peephole helper calls as
depth-free `EvalFn`), so strong induction on user-call depth `d` works cleanly with active
`UInt32` peephole fusion and byte-shift lowering! -/

section ActivePeephole

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
private theorem map_qualifyExprF (xs : List Lower.Expr) :
    List.map (Aiur.Generic.Expr.map (Nat.cast : Nat → F)) (List.map qualifyExpr xs) =
      xs.map (qualifyExprF F) := by
  simp [qualifyExprF, List.map_map, Function.comp_def]

omit [DecidableEq F] in
private theorem map_qualifyArmsF (arms : List (Lower.Pat × Lower.Expr)) :
    List.map (fun arm => (Aiur.Generic.Pattern.map (Nat.cast : Nat → F) arm.1,
        Aiur.Generic.Expr.map (Nat.cast : Nat → F) arm.2))
      (List.map (fun arm => (qualifyPat arm.1, qualifyExpr arm.2)) arms) =
    arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2) := by
  simp [qualifyPatF, qualifyExprF, List.map_map, Function.comp_def]

omit [Field F] [DecidableEq F] in
private theorem find?_append_agree {bs loc1 loc2 : Environment F Nat} {x : String}
    (h : x ∉ bs.map Prod.fst → loc1.find? (·.1 == x) = loc2.find? (·.1 == x)) :
    (bs ++ loc1).find? (·.1 == x) = (bs ++ loc2).find? (·.1 == x) := by
  rw [List.find?_append, List.find?_append]
  cases hf : bs.find? (·.1 == x) with
  | some p => rfl
  | none =>
    simp only [Option.none_or]
    apply h
    intro hmem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
    have hnone := List.find?_eq_none.mp hf p hp
    simp at hnone

/-- **Active Peephole Backward Simulation Bridge (`TypedLoweredWorld`, ZERO `isCleanNoU32`)**:
Directly bridges `Peephole.evalExprN_of_rewriteExpr` to `TypedBackward`: for ANY simple,
literal-bounded, non-shadowing, `U32ExprSafe` expression `e` (including active `UInt32::add3`,
`UInt32::rotr8/16`, `UInt32::xor_rotr7/12`, constant shift propagation, dead constant
elimination, and byte-shuffle shift lowering), an `EvalExprN` derivation of
`Peephole.rewriteExpr e` lifts to `EvalExprN` of `e` with explicit linear depth bound
`d' ≤ d + Peephole.rewriteOverhead e * dU32`. -/
theorem evalExprN_of_rewriteExpr_peephole {world : World F} {dU32 d : Nat}
    (C : Peephole.PeepholeContracts world dU32) {bound : List String} {e : Lower.Expr}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hs : Peephole.isSimpleExpr e = true) (hl : Peephole.literalsBounded e = true)
    (hn : Peephole.noLetShadow bound e = true)
    (hsafe : Peephole.U32ExprSafe world e locals h)
    (ev : EvalExprN world d [] locals (qualifyExprF F (Peephole.rewriteExpr e)) h r h') :
    ∃ d', d' ≤ d + Peephole.rewriteOverhead e * dU32 ∧
      EvalExprN world d' [] locals (qualifyExprF F e) h r h' :=
  Peephole.evalExprN_of_rewriteExpr C hs hl hn hsafe ev

/-- Function-level active peephole backward inversion bridging `Peephole.evalFnN_of_rewriteFn`
to `WorldHasFn` (ZERO `isCleanNoU32` restriction). -/
theorem evalFnN_of_rewriteFn_peephole {world : World F} {dU32 d : Nat}
    (C : Peephole.PeepholeContracts world dU32) {name : String} {paramNames : List String}
    {body : Lower.Expr} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hwf : WorldHasFn world name paramNames (qualifyExprF F (Peephole.rewriteExpr body)))
    (hs : Peephole.isSimpleExpr body = true) (hl : Peephole.literalsBounded body = true)
    (hn : Peephole.noLetShadow paramNames body = true)
    (hsafe : args.length = paramNames.length →
      Peephole.U32ExprSafe world body (paramNames.zip args) h)
    (ev : EvalFnN world d name args h r h') :
    args.length = paramNames.length ∧
    ∃ d', d' ≤ d + Peephole.rewriteOverhead body * dU32 ∧
      EvalExprN world d' [] (paramNames.zip args) (qualifyExprF F body) h r h' :=
  Peephole.evalFnN_of_rewriteFn C hwf hs hl hn hsafe ev

/-! ### User/JP Callee Classification & Syntactic Invariants -/

/-- Callee classifier separating recursive Fir user/join-point functions (`Prog::f*`, `Prog::j*`)
from all library, peephole, arithmetic, data-coercion, BigNat, and entrypoint helpers. -/
def isUserOrJpName (nm : String) : Bool :=
  match nm.toList with
  | 'P' :: 'r' :: 'o' :: 'g' :: ':' :: ':' :: 'f' :: _ => true
  | 'P' :: 'r' :: 'o' :: 'g' :: ':' :: ':' :: 'j' :: _ => true
  | _ => false

omit [Field F] [DecidableEq F] in
theorem isUserOrJpName_funName (f : FunId) :
    isUserOrJpName (qualified (funName f)) = true := by
  simp [isUserOrJpName, qualified, moduleName, funName, String.toList_append, String.toList_ofList]

omit [Field F] [DecidableEq F] in
theorem isUserOrJpName_slowFunName (f : FunId) :
    isUserOrJpName (qualified (slowFunName f)) = true := by
  simp [isUserOrJpName, qualified, moduleName, slowFunName, String.toList_append, String.toList_ofList]

omit [Field F] [DecidableEq F] in
theorem isUserOrJpName_jpFunName (f : FunId) (uid : Nat) :
    isUserOrJpName (qualified (jpFunName f uid)) = true := by
  simp [isUserOrJpName, qualified, moduleName, jpFunName, String.toList_append, String.toList_ofList]

omit [Field F] [DecidableEq F] in
theorem isUserOrJpName_dataToObjFnName (d : Nat) :
    isUserOrJpName (qualified (dataToObjFnName d)) = false := by
  simp [isUserOrJpName, qualified, moduleName, dataToObjFnName, String.toList_append, String.toList_ofList]

omit [Field F] [DecidableEq F] in
theorem isUserOrJpName_objToDataFnName (d : Nat) :
    isUserOrJpName (qualified (objToDataFnName d)) = false := by
  simp [isUserOrJpName, qualified, moduleName, objToDataFnName, String.toList_append, String.toList_ofList]

omit [Field F] [DecidableEq F] in
theorem isUserOrJpName_false_of_takesU32Args {nm : String}
    (h : Peephole.takesU32Args nm = true) :
    isUserOrJpName (qualifyName nm) = false := by
  simp only [Peephole.takesU32Args, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide

omit [Field F] [DecidableEq F] in
theorem isUserOrJpName_false_of_isPeepholeU32Op {nm : String}
    (h : Peephole.isPeepholeU32Op nm = true) :
    isUserOrJpName (qualifyName nm) = false := by
  simp only [Peephole.isPeepholeU32Op, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((((ht | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact isUserOrJpName_false_of_takesU32Args ht
  all_goals decide

omit [Field F] [DecidableEq F] in
theorem isUserOrJpName_false_of_isPureU32Callee {nm : String}
    (h : Peephole.isPureU32Callee nm = true) :
    isUserOrJpName (qualifyName nm) = false := by
  simp only [Peephole.isPureU32Callee, Bool.or_eq_true, beq_iff_eq] at h
  repeat (rcases h with h | h)
  all_goals subst_vars; decide

private theorem isUserOrJpName_add : isUserOrJpName (qualifyName "UInt32::add") = false := by decide
private theorem isUserOrJpName_add3 : isUserOrJpName (qualifyName "UInt32::add3") = false := by decide
private theorem isUserOrJpName_or : isUserOrJpName (qualifyName "UInt32::or") = false := by decide
private theorem isUserOrJpName_xor : isUserOrJpName (qualifyName "UInt32::xor") = false := by decide
private theorem isUserOrJpName_u32OfField : isUserOrJpName (qualifyName "u32_of_field") = false := by decide
private theorem takesU32Args_add : Peephole.takesU32Args "UInt32::add" = true := rfl
private theorem takesU32Args_add3 : Peephole.takesU32Args "UInt32::add3" = true := rfl
private theorem takesU32Args_or : Peephole.takesU32Args "UInt32::or" = true := rfl
private theorem takesU32Args_xor : Peephole.takesU32Args "UInt32::xor" = true := rfl
private theorem takesU32Args_u32OfField : Peephole.takesU32Args "u32_of_field" = false := rfl

mutual

/-- True iff `e` contains NO `.call nm _ _` with `isUser (qualifyName nm) = true`. -/
def noUserCalls (isUser : String → Bool) : Lower.Expr → Bool
  | .literal _ | .var _ | .global .. => true
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => noUserCallsList isUser xs
  | .call nm _ xs => !isUser (qualifyName nm) && noUserCallsList isUser xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => noUserCalls isUser x
  | .binary _ l r => noUserCalls isUser l && noUserCalls isUser r
  | .letValue _ v b => noUserCalls isUser v && noUserCalls isUser b
  | .matchValue s arms => noUserCalls isUser s && noUserCallsArms isUser arms

def noUserCallsList (isUser : String → Bool) : List Lower.Expr → Bool
  | [] => true
  | x :: xs => noUserCalls isUser x && noUserCallsList isUser xs

def noUserCallsArms (isUser : String → Bool) : List (Lower.Pat × Lower.Expr) → Bool
  | [] => true
  | (_, b) :: rest => noUserCalls isUser b && noUserCallsArms isUser rest

end

omit [Field F] [DecidableEq F] in
theorem noUserCallsList_iff {isUser : String → Bool} {xs : List Lower.Expr} :
    noUserCallsList isUser xs = true ↔ ∀ x ∈ xs, noUserCalls isUser x = true := by
  induction xs with
  | nil => simp [noUserCallsList]
  | cons x tl ih => simp [noUserCallsList, ih]

omit [Field F] [DecidableEq F] in
theorem noUserCallsArms_iff {isUser : String → Bool} {arms : List (Lower.Pat × Lower.Expr)} :
    noUserCallsArms isUser arms = true ↔ ∀ a ∈ arms, noUserCalls isUser a.2 = true := by
  induction arms with
  | nil => simp [noUserCallsArms]
  | cons a tl ih => rcases a with ⟨p, b⟩; simp [noUserCallsArms, ih]

mutual

/-- True iff `e` contains NO `.call nm _ _` with `Peephole.takesU32Args nm = true`. -/
def noTakesU32Args : Lower.Expr → Bool
  | .literal _ | .var _ | .global .. => true
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => noTakesU32ArgsList xs
  | .call nm _ xs => !Peephole.takesU32Args nm && noTakesU32ArgsList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => noTakesU32Args x
  | .binary _ l r => noTakesU32Args l && noTakesU32Args r
  | .letValue _ v b => noTakesU32Args v && noTakesU32Args b
  | .matchValue s arms => noTakesU32Args s && noTakesU32ArgsArms arms

def noTakesU32ArgsList : List Lower.Expr → Bool
  | [] => true
  | x :: xs => noTakesU32Args x && noTakesU32ArgsList xs

def noTakesU32ArgsArms : List (Lower.Pat × Lower.Expr) → Bool
  | [] => true
  | (_, b) :: rest => noTakesU32Args b && noTakesU32ArgsArms rest

end

omit [Field F] [DecidableEq F] in
theorem noTakesU32ArgsList_iff {xs : List Lower.Expr} :
    noTakesU32ArgsList xs = true ↔ ∀ x ∈ xs, noTakesU32Args x = true := by
  induction xs with
  | nil => simp [noTakesU32ArgsList]
  | cons x tl ih => simp [noTakesU32ArgsList, ih]

omit [Field F] [DecidableEq F] in
theorem noTakesU32ArgsArms_iff {arms : List (Lower.Pat × Lower.Expr)} :
    noTakesU32ArgsArms arms = true ↔ ∀ a ∈ arms, noTakesU32Args a.2 = true := by
  induction arms with
  | nil => simp [noTakesU32ArgsArms]
  | cons a tl ih => rcases a with ⟨p, b⟩; simp [noTakesU32ArgsArms, ih]

mutual

/-- True iff every `.matchValue` inside `e` has `noTakesU32ArgsArms arms = true`. -/
def noMatchTakesU32Args : Lower.Expr → Bool
  | .literal _ | .var _ | .global .. => true
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs => noMatchTakesU32ArgsList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => noMatchTakesU32Args x
  | .binary _ l r => noMatchTakesU32Args l && noMatchTakesU32Args r
  | .letValue _ v b => noMatchTakesU32Args v && noMatchTakesU32Args b
  | .matchValue s arms => noMatchTakesU32Args s && noTakesU32ArgsArms arms

def noMatchTakesU32ArgsList : List Lower.Expr → Bool
  | [] => true
  | x :: xs => noMatchTakesU32Args x && noMatchTakesU32ArgsList xs

end

mutual

theorem noMatchTakesU32Args_of_noTakesU32Args :
    ∀ {e : Lower.Expr}, noTakesU32Args e = true → noMatchTakesU32Args e = true
  | .literal _, _ | .var _, _ | .global .., _ => rfl
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h =>
    noMatchTakesU32ArgsList_of_noTakesU32ArgsList h
  | .call _ _ xs, h => by
    simp only [noTakesU32Args, Bool.and_eq_true] at h
    exact noMatchTakesU32ArgsList_of_noTakesU32ArgsList h.2
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h | .project x _, h
  | .store x, h | .load x, h | .hint _ x _, h | .neg x, h | .control _ x, h =>
    noMatchTakesU32Args_of_noTakesU32Args (e := x) h
  | .binary _ l r, h => by
    simp only [noTakesU32Args, noMatchTakesU32Args, Bool.and_eq_true] at h ⊢
    exact ⟨noMatchTakesU32Args_of_noTakesU32Args h.1, noMatchTakesU32Args_of_noTakesU32Args h.2⟩
  | .letValue _ v b, h => by
    simp only [noTakesU32Args, noMatchTakesU32Args, Bool.and_eq_true] at h ⊢
    exact ⟨noMatchTakesU32Args_of_noTakesU32Args h.1, noMatchTakesU32Args_of_noTakesU32Args h.2⟩
  | .matchValue s arms, h => by
    simp only [noTakesU32Args, noMatchTakesU32Args, Bool.and_eq_true] at h ⊢
    exact ⟨noMatchTakesU32Args_of_noTakesU32Args h.1, h.2⟩

theorem noMatchTakesU32ArgsList_of_noTakesU32ArgsList :
    ∀ {xs : List Lower.Expr}, noTakesU32ArgsList xs = true → noMatchTakesU32ArgsList xs = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [noTakesU32ArgsList, noMatchTakesU32ArgsList, Bool.and_eq_true] at h ⊢
    exact ⟨noMatchTakesU32Args_of_noTakesU32Args h.1, noMatchTakesU32ArgsList_of_noTakesU32ArgsList h.2⟩

end

mutual

/-- True iff every `.call nm _ xs` in `e` with `Peephole.takesU32Args nm = true` has
`noUserCallsList isUser xs = true ∧ noMatchTakesU32ArgsList xs = true`. -/
def peepholeArgsClean (isUser : String → Bool) : Lower.Expr → Bool
  | .literal _ | .var _ | .global .. => true
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => peepholeArgsCleanList isUser xs
  | .call nm _ xs =>
    (!Peephole.takesU32Args nm || (noUserCallsList isUser xs && noMatchTakesU32ArgsList xs)) &&
    peepholeArgsCleanList isUser xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => peepholeArgsClean isUser x
  | .binary _ l r => peepholeArgsClean isUser l && peepholeArgsClean isUser r
  | .letValue _ v b => peepholeArgsClean isUser v && peepholeArgsClean isUser b
  | .matchValue s arms => peepholeArgsClean isUser s && peepholeArgsCleanArms isUser arms

def peepholeArgsCleanList (isUser : String → Bool) : List Lower.Expr → Bool
  | [] => true
  | x :: xs => peepholeArgsClean isUser x && peepholeArgsCleanList isUser xs

def peepholeArgsCleanArms (isUser : String → Bool) : List (Lower.Pat × Lower.Expr) → Bool
  | [] => true
  | (_, b) :: rest => peepholeArgsClean isUser b && peepholeArgsCleanArms isUser rest

end

omit [Field F] [DecidableEq F] in
theorem peepholeArgsCleanList_iff {isUser : String → Bool} {xs : List Lower.Expr} :
    peepholeArgsCleanList isUser xs = true ↔ ∀ x ∈ xs, peepholeArgsClean isUser x = true := by
  induction xs with
  | nil => simp [peepholeArgsCleanList]
  | cons x tl ih => simp [peepholeArgsCleanList, ih]

omit [Field F] [DecidableEq F] in
theorem peepholeArgsCleanArms_iff {isUser : String → Bool} {arms : List (Lower.Pat × Lower.Expr)} :
    peepholeArgsCleanArms isUser arms = true ↔ ∀ a ∈ arms, peepholeArgsClean isUser a.2 = true := by
  induction arms with
  | nil => simp [peepholeArgsCleanArms]
  | cons a tl ih => rcases a with ⟨p, b⟩; simp [peepholeArgsCleanArms, ih]

mutual

theorem peepholeArgsClean_of_noTakesU32Args (isUser : String → Bool) :
    ∀ {e : Lower.Expr}, noTakesU32Args e = true → peepholeArgsClean isUser e = true
  | .literal _, _ | .var _, _ | .global .., _ => rfl
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h =>
    peepholeArgsCleanList_of_noTakesU32ArgsList isUser h
  | .call _ _ xs, h => by
    simp only [noTakesU32Args, peepholeArgsClean, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨Or.inl h.1, peepholeArgsCleanList_of_noTakesU32ArgsList isUser h.2⟩
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h | .project x _, h
  | .store x, h | .load x, h | .hint _ x _, h | .neg x, h | .control _ x, h =>
    peepholeArgsClean_of_noTakesU32Args isUser (e := x) h
  | .binary _ l r, h => by
    simp only [noTakesU32Args, peepholeArgsClean, Bool.and_eq_true] at h ⊢
    exact ⟨peepholeArgsClean_of_noTakesU32Args isUser h.1,
      peepholeArgsClean_of_noTakesU32Args isUser h.2⟩
  | .letValue _ v b, h => by
    simp only [noTakesU32Args, peepholeArgsClean, Bool.and_eq_true] at h ⊢
    exact ⟨peepholeArgsClean_of_noTakesU32Args isUser h.1,
      peepholeArgsClean_of_noTakesU32Args isUser h.2⟩
  | .matchValue s arms, h => by
    simp only [noTakesU32Args, peepholeArgsClean, Bool.and_eq_true] at h ⊢
    exact ⟨peepholeArgsClean_of_noTakesU32Args isUser h.1,
      peepholeArgsCleanArms_of_noTakesU32ArgsArms isUser h.2⟩

theorem peepholeArgsCleanList_of_noTakesU32ArgsList (isUser : String → Bool) :
    ∀ {xs : List Lower.Expr}, noTakesU32ArgsList xs = true → peepholeArgsCleanList isUser xs = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [noTakesU32ArgsList, peepholeArgsCleanList, Bool.and_eq_true] at h ⊢
    exact ⟨peepholeArgsClean_of_noTakesU32Args isUser h.1,
      peepholeArgsCleanList_of_noTakesU32ArgsList isUser h.2⟩

theorem peepholeArgsCleanArms_of_noTakesU32ArgsArms (isUser : String → Bool) :
    ∀ {arms : List (Lower.Pat × Lower.Expr)},
      noTakesU32ArgsArms arms = true → peepholeArgsCleanArms isUser arms = true
  | [], _ => rfl
  | (_, b) :: rest, h => by
    simp only [noTakesU32ArgsArms, peepholeArgsCleanArms, Bool.and_eq_true] at h ⊢
    exact ⟨peepholeArgsClean_of_noTakesU32Args isUser h.1,
      peepholeArgsCleanArms_of_noTakesU32ArgsArms isUser h.2⟩

end

mutual

theorem peepholeArgsClean_of_noUser_noMatch {isUser : String → Bool} :
    ∀ {e : Lower.Expr},
      noUserCalls isUser e = true → noMatchTakesU32Args e = true →
      peepholeArgsClean isUser e = true
  | .literal _, _, _ | .var _, _, _ | .global .., _, _ => rfl
  | .tuple xs, hu, hm | .array xs, hu, hm | .construct _ _ _ xs, hu, hm
  | .constructAs _ _ _ xs, hu, hm | .record _ xs, hu, hm | .update _ xs, hu, hm
  | .builtin _ xs, hu, hm =>
    peepholeArgsCleanList_of_noUser_noMatch hu hm
  | .call _ _ xs, hu, hm => by
    simp only [noUserCalls, noMatchTakesU32Args, peepholeArgsClean, Bool.and_eq_true] at hu hm ⊢
    exact ⟨by simp [hu.2, hm], peepholeArgsCleanList_of_noUser_noMatch hu.2 hm⟩
  | .repeat x _, hu, hm | .index x _, hu, hm | .slice x _ _, hu, hm | .member x _, hu, hm
  | .project x _, hu, hm | .store x, hu, hm | .load x, hu, hm | .hint _ x _, hu, hm
  | .neg x, hu, hm | .control _ x, hu, hm =>
    peepholeArgsClean_of_noUser_noMatch (e := x) hu hm
  | .binary _ l r, hu, hm => by
    simp only [noUserCalls, noMatchTakesU32Args, peepholeArgsClean, Bool.and_eq_true] at hu hm ⊢
    exact ⟨peepholeArgsClean_of_noUser_noMatch hu.1 hm.1,
      peepholeArgsClean_of_noUser_noMatch hu.2 hm.2⟩
  | .letValue _ v b, hu, hm => by
    simp only [noUserCalls, noMatchTakesU32Args, peepholeArgsClean, Bool.and_eq_true] at hu hm ⊢
    exact ⟨peepholeArgsClean_of_noUser_noMatch hu.1 hm.1,
      peepholeArgsClean_of_noUser_noMatch hu.2 hm.2⟩
  | .matchValue s arms, hu, hm => by
    simp only [noUserCalls, noMatchTakesU32Args, peepholeArgsClean, Bool.and_eq_true] at hu hm ⊢
    exact ⟨peepholeArgsClean_of_noUser_noMatch hu.1 hm.1,
      peepholeArgsCleanArms_of_noTakesU32ArgsArms isUser hm.2⟩

theorem peepholeArgsCleanList_of_noUser_noMatch {isUser : String → Bool} :
    ∀ {xs : List Lower.Expr},
      noUserCallsList isUser xs = true → noMatchTakesU32ArgsList xs = true →
      peepholeArgsCleanList isUser xs = true
  | [], _, _ => rfl
  | x :: xs, hu, hm => by
    simp only [noUserCallsList, noMatchTakesU32ArgsList, peepholeArgsCleanList,
      Bool.and_eq_true] at hu hm ⊢
    exact ⟨peepholeArgsClean_of_noUser_noMatch hu.1 hm.1,
      peepholeArgsCleanList_of_noUser_noMatch hu.2 hm.2⟩

end

omit [Field F] [DecidableEq F] in
theorem noUserCalls_and_noMatch_of_extractU32Const? {env : Peephole.ConstEnv} {e : Lower.Expr}
    {k : Nat} (h : Peephole.extractU32Const? env e = some k) :
    noUserCalls isUserOrJpName e = true ∧ noMatchTakesU32Args e = true := by
  unfold Peephole.extractU32Const? at h
  split at h
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · next nm n =>
    split at h
    · next his =>
      simp only [Peephole.isU32OfFieldName, Bool.or_eq_true, beq_iff_eq] at his
      rcases his with (rfl | rfl) | rfl <;> exact ⟨by simp [noUserCalls, noUserCallsList]; decide, rfl⟩
    · cases h
  · exact ⟨by simp [noUserCalls, noUserCallsList]; decide, rfl⟩
  · next a b =>
    cases ha : Peephole.extractU32Const? env a with
    | none => simp [ha] at h
    | some va =>
      cases hb : Peephole.extractU32Const? env b with
      | none => simp [ha, hb] at h
      | some vb =>
        have ⟨hua, hma⟩ := noUserCalls_and_noMatch_of_extractU32Const? ha
        have ⟨hub, hmb⟩ := noUserCalls_and_noMatch_of_extractU32Const? hb
        exact ⟨by simp [noUserCalls, noUserCallsList, hua, hub]; decide,
          by simp [noMatchTakesU32Args, noMatchTakesU32ArgsList, hma, hmb]⟩
  · cases h
termination_by sizeOf e

/-- Compositional non-shadowing invariant for `TLowerM`/`BLowerM` outputs: `Peephole.noLetShadow
bound e = true` for EVERY `bound` disjoint from `{ localName k | lo ≤ k < hi }`. -/
def NoLetShadowOutside (lo hi : Nat) (e : Lower.Expr) : Prop :=
  ∀ bound : List String, (∀ k, lo ≤ k → k < hi → localName k ∉ bound) →
    Peephole.noLetShadow bound e = true

omit [Field F] [DecidableEq F] in
theorem NoLetShadowOutside.mono {lo lo' hi hi' : Nat} {e : Lower.Expr}
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') (h : NoLetShadowOutside lo hi e) :
    NoLetShadowOutside lo' hi' e :=
  fun bound hdisj => h bound fun k hk1 hk2 => hdisj k (Nat.le_trans hlo hk1) (Nat.lt_of_lt_of_le hk2 hhi)

omit [Field F] [DecidableEq F] in
theorem NoLetShadowOutside.of_allLocalLt {lo hi : Nat} {e : Lower.Expr} {bound : List String}
    (h : NoLetShadowOutside lo hi e) (hlt : AllLocalLt lo bound) :
    Peephole.noLetShadow bound e = true :=
  h bound fun k hk _ hmem => by
    obtain ⟨j, hj, heq⟩ := hlt _ hmem
    have := localName_inj heq
    omega

omit [Field F] [DecidableEq F] in
theorem NoLetShadowOutside.letE_fresh {lo hi k : Nat} {v b : Lower.Expr}
    (hk1 : lo ≤ k) (hk2 : k < hi)
    (hv : NoLetShadowOutside lo k v)
    (hb : NoLetShadowOutside (k + 1) hi b) :
    NoLetShadowOutside lo hi (letE (localName k) v b) := by
  intro bound hdisj
  simp only [letE, Peephole.noLetShadow, Peephole.patBoundNames, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨?_, hv bound fun j hj1 hj2 => hdisj j hj1 (Nat.lt_trans hj2 hk2)⟩, ?_⟩
  · cases hc : bound.contains (localName k) with
    | false => rfl
    | true => exact False.elim (hdisj k hk1 hk2 (List.contains_iff_mem.mp hc))
  · apply hb (localName k :: bound)
    intro j hj1 hj2 hmem
    rcases List.mem_cons.mp hmem with heq | htl
    · have := localName_inj heq; omega
    · exact hdisj j (Nat.le_trans hk1 (Nat.le_of_lt hj1)) hj2 htl

omit [Field F] [DecidableEq F] in
theorem NoLetShadowOutside.letE_pre {lo hi k : Nat} {v b : Lower.Expr}
    (hk1 : lo ≤ k) (hk2 : k < hi)
    (hv : NoLetShadowOutside (k + 1) hi v)
    (hb : NoLetShadowOutside (k + 1) hi b) :
    NoLetShadowOutside lo hi (letE (localName k) v b) := by
  intro bound hdisj
  simp only [letE, Peephole.noLetShadow, Peephole.patBoundNames, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨?_, hv bound fun j hj1 hj2 => hdisj j (Nat.le_trans hk1 (Nat.le_of_lt hj1)) hj2⟩, ?_⟩
  · cases hc : bound.contains (localName k) with
    | false => rfl
    | true => exact False.elim (hdisj k hk1 hk2 (List.contains_iff_mem.mp hc))
  · apply hb (localName k :: bound)
    intro j hj1 hj2 hmem
    rcases List.mem_cons.mp hmem with heq | htl
    · have := localName_inj heq; omega
    · exact hdisj j (Nat.le_trans hk1 (Nat.le_of_lt hj1)) hj2 htl

/-! ### `EvalExprSplit`: Exact User-Call Depth Tracking Across Active Peephole Rewrites -/

mutual

/-- Plain-expression evaluator splitting `.call` into:
- `.callUser` (`isUser = true`): keeps the real `EvalFnN world u'` at strictly smaller user depth `u' < u`;
- `.callOther` (`isUser = false`): depth-free `EvalFn world` (for all library/peephole/helper calls). -/
inductive EvalExprSplit (world : World F) (isUser : String → Bool) :
    Nat → Environment F Nat → Aiur.Generic.Expr F → Heap F → SourceValue F → Heap F → Prop where
  | literal {u : Nat} {locals : Environment F Nat} {x : F} {heap : Heap F} :
      EvalExprSplit world isUser u locals (.literal x) heap (.field x) heap
  | var {u : Nat} {locals : Environment F Nat} {name : String} {value : SourceValue F} {heap : Heap F}
      (found : locals.find? (·.1 == name) = some (name, value)) :
      EvalExprSplit world isUser u locals (.var name) heap value heap
  | tuple {u : Nat} {locals : Environment F Nat} {exprs : List (Aiur.Generic.Expr F)}
      {before after : Heap F} {values : List (SourceValue F)}
      (items : EvalArgsSplit world isUser u locals exprs before values after) :
      EvalExprSplit world isUser u locals (.tuple exprs) before (.tuple values) after
  | array {u : Nat} {locals : Environment F Nat} {exprs : List (Aiur.Generic.Expr F)}
      {before after : Heap F} {values : List (SourceValue F)}
      (items : EvalArgsSplit world isUser u locals exprs before values after) :
      EvalExprSplit world isUser u locals (.array exprs) before (.tuple values) after
  | «repeat» {u : Nat} {locals : Environment F Nat} {expr : Aiur.Generic.Expr F} {length : Nat}
      {before after : Heap F} {value : SourceValue F}
      (item : EvalExprSplit world isUser u locals expr before value after) :
      EvalExprSplit world isUser u locals (.repeat expr length) before (.tuple (List.replicate length value)) after
  | index {u : Nat} {locals : Environment F Nat} {expr : Aiur.Generic.Expr F} {index : Nat}
      {before after : Heap F} {value result : SourceValue F}
      (tuple : EvalExprSplit world isUser u locals expr before value after)
      (projected : projectValue value index = .ok result) :
      EvalExprSplit world isUser u locals (.index expr index) before result after
  | slice {u : Nat} {locals : Environment F Nat} {expr : Aiur.Generic.Expr F} {start : Nat} {stop : Option Nat}
      {before after : Heap F} {value result : SourceValue F}
      (tuple : EvalExprSplit world isUser u locals expr before value after)
      (sliced : sliceValue value start stop = .ok result) :
      EvalExprSplit world isUser u locals (.slice expr start stop) before result after
  | builtin {u : Nat} {locals : Environment F Nat} {operation : Aiur.Generic.Builtin}
      {exprs : List (Aiur.Generic.Expr F)} {before after : Heap F}
      {values : List (SourceValue F)} {result : SourceValue F}
      (items : EvalArgsSplit world isUser u locals exprs before values after)
      (applied : Aiur.Generic.Builtin.rec (motive := fun _ => Prop)
        (fun t => (Aiur.Generic.Builtin.ascribe t).apply values = .ok result)
        (fun l => (Aiur.Generic.Builtin.debug l).apply values = .ok result)
        (fun a => (Aiur.Generic.Builtin.assertEq a).apply values = .ok result)
        (Aiur.Generic.Builtin.ptrEqEval after values result)
        operation) :
      EvalExprSplit world isUser u locals (.builtin operation exprs) before result after
  | update {u : Nat} {locals : Environment F Nat} {paths : List Aiur.Generic.UpdatePath}
      {exprs : List (Aiur.Generic.Expr F)} {before after : Heap F}
      {values : List (SourceValue F)} {result : SourceValue F}
      (items : EvalArgsSplit world isUser u locals exprs before values after)
      (updated : Update.value [] paths values = .ok result) :
      EvalExprSplit world isUser u locals (.update paths exprs) before result after
  | record {u : Nat} {locals : Environment F Nat} {head : Aiur.Generic.RecordHead}
      {exprs : List (Aiur.Generic.Expr F)} {before after : Heap F} {values : List (SourceValue F)}
      (items : EvalArgsSplit world isUser u locals exprs before values after) :
      EvalExprSplit world isUser u locals (.record head exprs) before
        (.construct (constructorName [] head.type) structConstructor
          (head.order values (.tuple []))) after
  | member {u : Nat} {locals : Environment F Nat} {expr : Aiur.Generic.Expr F}
      {field : Aiur.Generic.FieldRef} {before after : Heap F} {value result : SourceValue F}
      (record : EvalExprSplit world isUser u locals expr before value after)
      (projected : memberValue [] field value = .ok result) :
      EvalExprSplit world isUser u locals (.member expr field) before result after
  | construct {u : Nat} {locals : Environment F Nat} {name : String}
      {typeArgs : Option (List Aiur.Generic.Ty)} {ctor : String}
      {exprs : List (Aiur.Generic.Expr F)} {before after : Heap F} {values : List (SourceValue F)}
      (items : EvalArgsSplit world isUser u locals exprs before values after) :
      EvalExprSplit world isUser u locals (.construct name typeArgs ctor exprs) before
        (.construct (instanceName [] name typeArgs) ctor values) after
  | constructAs {u : Nat} {locals : Environment F Nat} {params : List String}
      {t : Aiur.Generic.Ty} {ctor : String} {exprs : List (Aiur.Generic.Expr F)}
      {before after : Heap F} {values : List (SourceValue F)}
      (items : EvalArgsSplit world isUser u locals exprs before values after) :
      EvalExprSplit world isUser u locals (.constructAs params t ctor exprs) before
        (.construct (constructorName [] t) ctor values) after
  | project {u : Nat} {locals : Environment F Nat} {expr : Aiur.Generic.Expr F} {index : Nat}
      {before after : Heap F} {value result : SourceValue F}
      (tuple : EvalExprSplit world isUser u locals expr before value after)
      (projected : projectValue value index = .ok result) :
      EvalExprSplit world isUser u locals (.project expr index) before result after
  | letValue {u : Nat} {locals bindings : Environment F Nat}
      {pattern : Aiur.Generic.Pattern F} {expr rest : Aiur.Generic.Expr F}
      {before middle after : Heap F} {input result : SourceValue F}
      (value : EvalExprSplit world isUser u locals expr before input middle)
      (matched : world.matchPattern [] middle pattern input = .ok (some bindings))
      (body : EvalExprSplit world isUser u (bindings ++ locals) rest middle result after) :
      EvalExprSplit world isUser u locals (.letValue pattern expr rest) before result after
  | store {u : Nat} {locals : Environment F Nat} {expr : Aiur.Generic.Expr F}
      {before middle : Heap F} {input : SourceValue F}
      (value : EvalExprSplit world isUser u locals expr before input middle) :
      EvalExprSplit world isUser u locals (.store expr) before (.ptr input.type middle.length) (middle ++ [input])
  | load {u : Nat} {locals : Environment F Nat} {expr : Aiur.Generic.Expr F}
      {before after : Heap F} {value result : SourceValue F}
      (pointer : EvalExprSplit world isUser u locals expr before value after)
      (loaded : loadValue after value = .ok result) :
      EvalExprSplit world isUser u locals (.load expr) before result after
  | hint {u : Nat} {locals : Environment F Nat} {t : Aiur.Generic.Ty}
      {expr : Aiur.Generic.Expr F} {channel : String} {before after : Heap F}
      {input : SourceValue F} {witness : Constant F}
      (key : EvalExprSplit world isUser u locals expr before input after)
      (typed : world.typed (t.subst []).toCore witness = true) :
      EvalExprSplit world isUser u locals (.hint t expr channel) before witness.toValue after
  | neg {u : Nat} {locals : Environment F Nat} {expr : Aiur.Generic.Expr F}
      {before after : Heap F} {input result : SourceValue F}
      (value : EvalExprSplit world isUser u locals expr before input after)
      (operation : evalNeg input = .ok result) :
      EvalExprSplit world isUser u locals (.neg expr) before result after
  | binary {u : Nat} {locals : Environment F Nat} {op : Aiur.BinOp}
      {lhs rhs : Aiur.Generic.Expr F} {before middle after : Heap F} {x y result : SourceValue F}
      (left : EvalExprSplit world isUser u locals lhs before x middle)
      (right : EvalExprSplit world isUser u locals rhs middle y after)
      (applied : evalBinOp op x y = .ok result) :
      EvalExprSplit world isUser u locals (.binary op lhs rhs) before result after
  | callUser {u u' : Nat} {locals : Environment F Nat} {name : String}
      {typeArgs : Option (List Aiur.Generic.Ty)} {args : List (Aiur.Generic.Expr F)}
      {before middle after : Heap F} {inputs : List (SourceValue F)} {result : SourceValue F}
      (hlt : u' < u)
      (husr : isUser (instanceName [] name typeArgs) = true)
      (arguments : EvalArgsSplit world isUser u locals args before inputs middle)
      (callee : EvalFnN world u' (instanceName [] name typeArgs) inputs middle result after) :
      EvalExprSplit world isUser u locals (.call name typeArgs args) before result after
  | callOther {u : Nat} {locals : Environment F Nat} {name : String}
      {typeArgs : Option (List Aiur.Generic.Ty)} {args : List (Aiur.Generic.Expr F)}
      {before middle after : Heap F} {inputs : List (SourceValue F)} {result : SourceValue F}
      (hnot : isUser (instanceName [] name typeArgs) = false)
      (arguments : EvalArgsSplit world isUser u locals args before inputs middle)
      (callee : EvalFn world (instanceName [] name typeArgs) inputs middle result after) :
      EvalExprSplit world isUser u locals (.call name typeArgs args) before result after
  | matchValue {u : Nat} {locals bindings : Environment F Nat}
      {expr body : Aiur.Generic.Expr F} {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
      {before middle after : Heap F} {input result : SourceValue F}
      (value : EvalExprSplit world isUser u locals expr before input middle)
      (selected : SourceSemantics.selectArm world [] middle input arms = .ok (some (bindings, body)))
      (branch : EvalExprSplit world isUser u (bindings ++ locals) body middle result after) :
      EvalExprSplit world isUser u locals (.matchValue expr arms) before result after

inductive EvalArgsSplit (world : World F) (isUser : String → Bool) :
    Nat → Environment F Nat → List (Aiur.Generic.Expr F) → Heap F → List (SourceValue F) → Heap F → Prop where
  | nil {u : Nat} {locals : Environment F Nat} {heap : Heap F} :
      EvalArgsSplit world isUser u locals [] heap [] heap
  | cons {u : Nat} {locals : Environment F Nat} {expr : Aiur.Generic.Expr F}
      {exprs : List (Aiur.Generic.Expr F)} {before middle after : Heap F}
      {value : SourceValue F} {values : List (SourceValue F)}
      (hd : EvalExprSplit world isUser u locals expr before value middle)
      (tl : EvalArgsSplit world isUser u locals exprs middle values after) :
      EvalArgsSplit world isUser u locals (expr :: exprs) before (value :: values) after

end

mutual

theorem EvalExprSplit.mono {world : World F} {isUser : String → Bool} {u1 u2 : Nat}
    {locals : Environment F Nat} {e : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hle : u1 ≤ u2) :
    EvalExprSplit world isUser u1 locals e h r h' →
    EvalExprSplit world isUser u2 locals e h r h'
  | .literal => .literal
  | .var f => .var f
  | .tuple xs => .tuple (xs.mono hle)
  | .array xs => .array (xs.mono hle)
  | .«repeat» x => .«repeat» (x.mono hle)
  | .index x p => .index (x.mono hle) p
  | .slice x s => .slice (x.mono hle) s
  | .builtin xs a => .builtin (xs.mono hle) a
  | .update xs u => .update (xs.mono hle) u
  | .record xs => .record (xs.mono hle)
  | .member x p => .member (x.mono hle) p
  | .construct xs => .construct (xs.mono hle)
  | .constructAs xs => .constructAs (xs.mono hle)
  | .project x p => .project (x.mono hle) p
  | .letValue v m b => .letValue (v.mono hle) m (b.mono hle)
  | .store v => .store (v.mono hle)
  | .load p l => .load (p.mono hle) l
  | .hint k t => .hint (k.mono hle) t
  | .neg v o => .neg (v.mono hle) o
  | .binary l r o => .binary (l.mono hle) (r.mono hle) o
  | .callUser hlt husr xs cal => .callUser (Nat.lt_of_lt_of_le hlt hle) husr (xs.mono hle) cal
  | .callOther hnot xs cal => .callOther hnot (xs.mono hle) cal
  | .matchValue s sel b => .matchValue (s.mono hle) sel (b.mono hle)

theorem EvalArgsSplit.mono {world : World F} {isUser : String → Bool} {u1 u2 : Nat}
    {locals : Environment F Nat} {xs : List (Aiur.Generic.Expr F)} {h h' : Heap F}
    {vs : List (SourceValue F)}
    (hle : u1 ≤ u2) :
    EvalArgsSplit world isUser u1 locals xs h vs h' →
    EvalArgsSplit world isUser u2 locals xs h vs h'
  | .nil => .nil
  | .cons hd tl => .cons (hd.mono hle) (tl.mono hle)

end

mutual

theorem EvalExprSplit.heap_extends {world : World F} {isUser : String → Bool} {u : Nat}
    {locals : Environment F Nat} {e : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F} :
    EvalExprSplit world isUser u locals e h r h' → Heap.Extends h h'
  | .literal | .var _ => Heap.Extends.refl _
  | .tuple xs | .array xs | .builtin xs _ | .update xs _ | .record xs | .construct xs | .constructAs xs =>
    xs.heap_extends
  | .«repeat» x | .index x _ | .slice x _ | .member x _ | .project x _ | .load x _ | .hint x _ | .neg x _ =>
    x.heap_extends
  | .store v => v.heap_extends.trans ⟨[_], rfl⟩
  | .binary l r _ => l.heap_extends.trans r.heap_extends
  | .letValue v _ b => v.heap_extends.trans b.heap_extends
  | .matchValue s _ b => s.heap_extends.trans b.heap_extends
  | .callUser _ _ xs cal => xs.heap_extends.trans cal.heap_extends
  | .callOther _ xs cal => xs.heap_extends.trans cal.heap_extends

theorem EvalArgsSplit.heap_extends {world : World F} {isUser : String → Bool} {u : Nat}
    {locals : Environment F Nat} {xs : List (Aiur.Generic.Expr F)} {h h' : Heap F}
    {vs : List (SourceValue F)} :
    EvalArgsSplit world isUser u locals xs h vs h' → Heap.Extends h h'
  | .nil => Heap.Extends.refl _
  | .cons hd tl => hd.heap_extends.trans tl.heap_extends

end

omit [Field F] in
private theorem selectArm_isPlain_mem {world : World F} {h : Heap F} :
    ∀ {as : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)} {v bs body},
      isPlainArms as = true →
      SourceSemantics.selectArm world [] h v as = .ok (some (bs, body)) →
      isPlainExpr body = true ∧ ∃ p, (p, body) ∈ as
  | [], _, _, _, _, hs => by simp [SourceSemantics.selectArm, pure, Except.pure] at hs
  | hd :: tl, v, bs, body, hpa, hs => by
    simp only [isPlainArms, Bool.and_eq_true] at hpa
    simp only [SourceSemantics.selectArm, bind, Except.bind] at hs
    cases hm : world.matchPattern [] h hd.1 v with
    | error _ => simp [hm] at hs
    | ok o => cases o with
      | some _ =>
        simp only [hm, pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨_, rfl⟩ := hs; exact ⟨hpa.1, hd.1, List.mem_cons_self⟩
      | none =>
        simp only [hm] at hs
        obtain ⟨hpb, p, hmem⟩ := selectArm_isPlain_mem hpa.2 hs
        exact ⟨hpb, p, List.mem_cons_of_mem _ hmem⟩

mutual

/-- Lift any plain `EvalExprN world d` into `EvalExprSplit world isUser d` at exact depth `d`. -/
theorem EvalExprSplit.ofEvalExprN {world : World F} {isUser : String → Bool} {d : Nat} :
    ∀ {e : Aiur.Generic.Expr F} {locals : Environment F Nat}
      {h h' : Heap F} {r : SourceValue F},
      isPlainExpr e = true →
      EvalExprN world d [] locals e h r h' →
      EvalExprSplit world isUser d locals e h r h'
  | .literal _, _, _, _, _, _, ev => by cases ev; exact .literal
  | .var _, _, _, _, _, _, ev => by cases ev with | var f => exact .var f
  | .global .., _, _, _, _, hp, _ | .control .., _, _, _, _, hp, _ => by simp [isPlainExpr] at hp
  | .tuple _, _, _, _, _, hp, ev => by cases ev with | tuple xs => exact .tuple (EvalArgsSplit.ofEvalArgsN hp xs)
  | .array _, _, _, _, _, hp, ev => by cases ev with | array xs => exact .array (EvalArgsSplit.ofEvalArgsN hp xs)
  | .repeat _ _, _, _, _, _, hp, ev => by cases ev with | «repeat» x => exact .«repeat» (EvalExprSplit.ofEvalExprN hp x)
  | .index _ _, _, _, _, _, hp, ev => by cases ev with | index x p => exact .index (EvalExprSplit.ofEvalExprN hp x) p
  | .slice _ _ _, _, _, _, _, hp, ev => by cases ev with | slice x s => exact .slice (EvalExprSplit.ofEvalExprN hp x) s
  | .builtin _ _, _, _, _, _, hp, ev => by cases ev with | builtin xs a => exact .builtin (EvalArgsSplit.ofEvalArgsN hp xs) a
  | .update _ _, _, _, _, _, hp, ev => by cases ev with | update xs u => exact .update (EvalArgsSplit.ofEvalArgsN hp xs) u
  | .record _ _, _, _, _, _, hp, ev => by cases ev with | record xs => exact .record (EvalArgsSplit.ofEvalArgsN hp xs)
  | .member _ _, _, _, _, _, hp, ev => by cases ev with | member x p => exact .member (EvalExprSplit.ofEvalExprN hp x) p
  | .construct _ _ _ _, _, _, _, _, hp, ev => by cases ev with | construct xs => exact .construct (EvalArgsSplit.ofEvalArgsN hp xs)
  | .constructAs _ _ _ _, _, _, _, _, hp, ev => by cases ev with | constructAs xs => exact .constructAs (EvalArgsSplit.ofEvalArgsN hp xs)
  | .project _ _, _, _, _, _, hp, ev => by cases ev with | project x p => exact .project (EvalExprSplit.ofEvalExprN hp x) p
  | .letValue _ _ _, _, _, _, _, hp, ev => by
    simp only [isPlainExpr, Bool.and_eq_true] at hp
    cases ev with | letValue v m b => exact .letValue (EvalExprSplit.ofEvalExprN hp.1 v) m (EvalExprSplit.ofEvalExprN hp.2 b)
  | .store _, _, _, _, _, hp, ev => by cases ev with | store v => exact .store (EvalExprSplit.ofEvalExprN hp v)
  | .load _, _, _, _, _, hp, ev => by cases ev with | load p l => exact .load (EvalExprSplit.ofEvalExprN hp p) l
  | .hint _ _ _, _, _, _, _, hp, ev => by cases ev with | hint k t => exact .hint (EvalExprSplit.ofEvalExprN hp k) t
  | .neg _, _, _, _, _, hp, ev => by cases ev with | neg v o => exact .neg (EvalExprSplit.ofEvalExprN hp v) o
  | .binary _ _ _, _, _, _, _, hp, ev => by
    simp only [isPlainExpr, Bool.and_eq_true] at hp
    cases ev with | binary l r o => exact .binary (EvalExprSplit.ofEvalExprN hp.1 l) (EvalExprSplit.ofEvalExprN hp.2 r) o
  | .call _ _ _, _, _, _, _, hp, ev => by
    cases ev with
    | call hlt xs cal =>
      cases husr : isUser (instanceName [] _ _) with
      | true => exact .callUser hlt husr (EvalArgsSplit.ofEvalArgsN hp xs) cal
      | false => exact .callOther husr (EvalArgsSplit.ofEvalArgsN hp xs) cal.toEvalFn
  | .matchValue _ arms, _, _, _, _, hp, ev => by
    simp only [isPlainExpr, Bool.and_eq_true] at hp
    cases ev with
    | matchValue s sel b =>
      obtain ⟨hpb, p, hmem⟩ := selectArm_isPlain_mem hp.2 sel
      exact .matchValue (EvalExprSplit.ofEvalExprN hp.1 s) sel (EvalExprSplit.ofEvalExprN hpb b)
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hmem; simp only [Prod.mk.sizeOf_spec] at this; omega)

theorem EvalArgsSplit.ofEvalArgsN {world : World F} {isUser : String → Bool} {d : Nat} :
    ∀ {xs : List (Aiur.Generic.Expr F)} {locals : Environment F Nat}
      {h h' : Heap F} {vs : List (SourceValue F)},
      isPlainList xs = true →
      EvalArgsN world d [] locals xs h vs h' →
      EvalArgsSplit world isUser d locals xs h vs h'
  | [], _, _, _, _, _, ev => by cases ev; exact .nil
  | _ :: _, _, _, _, _, hp, ev => by
    simp only [isPlainList, Bool.and_eq_true] at hp
    cases ev with | cons hd tl => exact .cons (EvalExprSplit.ofEvalExprN hp.1 hd) (EvalArgsSplit.ofEvalArgsN hp.2 tl)
termination_by xs => sizeOf xs

end

mutual

/-- Forget user-depth tracking to obtain a standard `EvalExpr` derivation. -/
theorem EvalExprSplit.toEvalExpr {world : World F} {isUser : String → Bool} {u : Nat}
    {locals : Environment F Nat} {e : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F} :
    EvalExprSplit world isUser u locals e h r h' →
    EvalExpr world [] locals e h r h'
  | .literal => .literal
  | .var f => .var f
  | .tuple xs => .tuple xs.toEvalArgs
  | .array xs => .array xs.toEvalArgs
  | .«repeat» x => .repeat x.toEvalExpr
  | .index x p => .index x.toEvalExpr p
  | .slice x s => .slice x.toEvalExpr s
  | .builtin xs a => .builtin xs.toEvalArgs a
  | .update xs u => .update xs.toEvalArgs u
  | .record xs => .record xs.toEvalArgs
  | .member x p => .member x.toEvalExpr p
  | .construct xs => .construct xs.toEvalArgs
  | .constructAs xs => .constructAs xs.toEvalArgs
  | .project x p => .project x.toEvalExpr p
  | .letValue v m b => .letValue v.toEvalExpr m b.toEvalExpr
  | .store v => .store v.toEvalExpr
  | .load p l => .load p.toEvalExpr l
  | .hint k t => .hint k.toEvalExpr t
  | .neg v o => .neg v.toEvalExpr o
  | .binary l r o => .binary l.toEvalExpr r.toEvalExpr o
  | .callUser _ _ xs cal => .call xs.toEvalArgs cal.toEvalFn
  | .callOther _ xs cal => .call xs.toEvalArgs cal
  | .matchValue s sel b => .matchValue s.toEvalExpr sel b.toEvalExpr

theorem EvalArgsSplit.toEvalArgs {world : World F} {isUser : String → Bool} {u : Nat}
    {locals : Environment F Nat} {xs : List (Aiur.Generic.Expr F)} {h h' : Heap F}
    {vs : List (SourceValue F)} :
    EvalArgsSplit world isUser u locals xs h vs h' →
    EvalArgs world [] locals xs h vs h'
  | .nil => .nil
  | .cons hd tl => .cons hd.toEvalExpr tl.toEvalArgs

end

theorem EvalExprSplit.toEvalExprN {world : World F} {isUser : String → Bool} {u : Nat}
    {locals : Environment F Nat} {e : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprSplit world isUser u locals e h r h') :
    ∃ d, EvalExprN world d [] locals e h r h' :=
  EvalExprN.ofEvalExpr ev.toEvalExpr

theorem EvalArgsSplit.toEvalArgsN {world : World F} {isUser : String → Bool} {u : Nat}
    {locals : Environment F Nat} {xs : List (Aiur.Generic.Expr F)} {h h' : Heap F}
    {vs : List (SourceValue F)}
    (ev : EvalArgsSplit world isUser u locals xs h vs h') :
    ∃ d, EvalArgsN world d [] locals xs h vs h' :=
  EvalArgsN.ofEvalArgs ev.toEvalArgs

private theorem instanceName_qualify_eq (nm : String) (ts : Option (List Lower.Ty)) :
    (∀ t, ts = some t → t = []) →
    instanceName [] (qualifyName nm) (ts.map (List.map qualifyTy)) = qualifyName nm := by
  intro hts
  cases ts with
  | none => rfl
  | some t =>
    have := hts t rfl; subst this
    simp [instanceName, Instance.symbol]

mutual

private theorem isSimplePat_iff_peephole : ∀ {p : Lower.Pat},
    isSimplePat p = Peephole.isSimplePat p
  | .literal _ | .wildcard | .bind _ | .global .. | .load _
  | .orElse .. | .repeat .. | .record .. | .constructAs .. => rfl
  | .tuple ps | .array ps | .construct _ _ ps => isSimplePatList_iff_peephole (ps := ps)

private theorem isSimplePatList_iff_peephole : ∀ {ps : List Lower.Pat},
    isSimplePatList ps = Peephole.isSimplePatList ps
  | [] => rfl
  | hd :: tl => by
    simp only [isSimplePatList, Peephole.isSimplePatList,
      isSimplePat_iff_peephole (p := hd), isSimplePatList_iff_peephole (ps := tl)]

end

private theorem noUserCalls_instanceName {isUser : String → Bool} {nm : String}
    {ts : Option (List Lower.Ty)}
    (hnot : isUser (qualifyName nm) = false)
    (hts : ts = none ∨ ts = some []) :
    isUser (instanceName [] (qualifyName nm) (ts.map (List.map qualifyTy))) = false := by
  rcases hts with rfl | rfl
  · simpa [instanceName, Instance.symbol] using hnot
  · simpa [instanceName, Instance.symbol] using hnot

mutual

/-- True iff every `.call nm ts _` in `e` has `ts = none ∨ ts = some []` (no polymorphic type
args; holds for ALL `TypedLower`/`BigNatLower`/`Peephole` expressions!). -/
def noPolyCalls : Lower.Expr → Bool
  | .literal _ | .var _ | .global .. => true
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => noPolyCallsList xs
  | .call _ ts xs =>
    (match ts with | none | some [] => true | some (_ :: _) => false) && noPolyCallsList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => noPolyCalls x
  | .binary _ l r => noPolyCalls l && noPolyCalls r
  | .letValue _ v b => noPolyCalls v && noPolyCalls b
  | .matchValue s arms => noPolyCalls s && noPolyCallsArms arms

def noPolyCallsList : List Lower.Expr → Bool
  | [] => true
  | x :: xs => noPolyCalls x && noPolyCallsList xs

def noPolyCallsArms : List (Lower.Pat × Lower.Expr) → Bool
  | [] => true
  | (_, b) :: rest => noPolyCalls b && noPolyCallsArms rest
end

omit [Field F] [DecidableEq F] in
theorem noPolyCallsList_iff {xs : List Lower.Expr} :
    noPolyCallsList xs = true ↔ ∀ x ∈ xs, noPolyCalls x = true := by
  induction xs with
  | nil => simp [noPolyCallsList]
  | cons x tl ih => simp [noPolyCallsList, ih]

omit [Field F] [DecidableEq F] in
theorem noPolyCallsArms_iff {arms : List (Lower.Pat × Lower.Expr)} :
    noPolyCallsArms arms = true ↔ ∀ a ∈ arms, noPolyCalls a.2 = true := by
  induction arms with
  | nil => simp [noPolyCallsArms]
  | cons a tl ih => rcases a with ⟨p, b⟩; simp [noPolyCallsArms, ih]

mutual

/-- Lift ANY `EvalExprN world d` on a `noUserCalls` plain expression into `EvalExprSplit` at
**arbitrary** user-call depth `u` (completely absorbing helper-call depth!). -/
theorem EvalExprSplit.ofNoUserCalls {world : World F} {isUser : String → Bool} {d : Nat} (u : Nat) :
    ∀ {e : Lower.Expr} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      isPlainExpr e = true →
      noUserCalls isUser e = true →
      noPolyCalls e = true →
      EvalExprN world d [] locals (qualifyExprF F e) h r h' →
      EvalExprSplit world isUser u locals (qualifyExprF F e) h r h'
  | .literal _, _, _, _, _, _, _, _, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev; exact .literal
  | .var _, _, _, _, _, _, _, _, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | var hf => exact .var hf
  | .global .., _, _, _, _, hp, _, _, _ => by simp [isPlainExpr] at hp
  | .control .., _, _, _, _, hp, _, _, _ => by simp [isPlainExpr] at hp
  | .tuple xs, _, _, _, _, hp, hu, hpo, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple items => exact .tuple (EvalArgsSplit.ofNoUserCalls u hp hu hpo items)
  | .array xs, _, _, _, _, hp, hu, hpo, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array items => exact .array (EvalArgsSplit.ofNoUserCalls u hp hu hpo items)
  | .repeat x _, _, _, _, _, hp, hu, hpo, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item => exact .«repeat» (EvalExprSplit.ofNoUserCalls u hp hu hpo item)
  | .index x _, _, _, _, _, hp, hu, hpo, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item p => exact .index (EvalExprSplit.ofNoUserCalls u hp hu hpo item) p
  | .slice x _ _, _, _, _, _, hp, hu, hpo, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item s => exact .slice (EvalExprSplit.ofNoUserCalls u hp hu hpo item) s
  | .builtin _ xs, _, _, _, _, hp, hu, hpo, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin items a => exact .builtin (EvalArgsSplit.ofNoUserCalls u hp hu hpo items) a
  | .update _ xs, _, _, _, _, hp, hu, hpo, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | update items up => exact .update (EvalArgsSplit.ofNoUserCalls u hp hu hpo items) up
  | .record _ xs, _, _, _, _, hp, hu, hpo, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | record items => exact .record (EvalArgsSplit.ofNoUserCalls u hp hu hpo items)
  | .member x _, _, _, _, _, hp, hu, hpo, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item p => exact .member (EvalExprSplit.ofNoUserCalls u hp hu hpo item) p
  | .construct _ _ _ xs, _, _, _, _, hp, hu, hpo, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct items => exact .construct (EvalArgsSplit.ofNoUserCalls u hp hu hpo items)
  | .constructAs _ _ _ xs, _, _, _, _, hp, hu, hpo, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | constructAs items => exact .constructAs (EvalArgsSplit.ofNoUserCalls u hp hu hpo items)
  | .project x _, _, _, _, _, hp, hu, hpo, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item p => exact .project (EvalExprSplit.ofNoUserCalls u hp hu hpo item) p
  | .letValue _ v b, _, _, _, _, hp, hu, hpo, ev => by
    simp only [isPlainExpr, noUserCalls, noPolyCalls, Bool.and_eq_true] at hp hu hpo
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | letValue evV hm evB =>
      exact .letValue (EvalExprSplit.ofNoUserCalls u hp.1 hu.1 hpo.1 evV) hm
        (EvalExprSplit.ofNoUserCalls u hp.2 hu.2 hpo.2 evB)
  | .store x, _, _, _, _, hp, hu, hpo, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item => exact .store (EvalExprSplit.ofNoUserCalls u hp hu hpo item)
  | .load x, _, _, _, _, hp, hu, hpo, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item l => exact .load (EvalExprSplit.ofNoUserCalls u hp hu hpo item) l
  | .hint _ x _, _, _, _, _, hp, hu, hpo, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item t => exact .hint (EvalExprSplit.ofNoUserCalls u hp hu hpo item) t
  | .neg x, _, _, _, _, hp, hu, hpo, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item o => exact .neg (EvalExprSplit.ofNoUserCalls u hp hu hpo item) o
  | .binary _ l r, _, _, _, _, hp, hu, hpo, ev => by
    simp only [isPlainExpr, noUserCalls, noPolyCalls, Bool.and_eq_true] at hp hu hpo
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary evL evR o =>
      exact .binary (EvalExprSplit.ofNoUserCalls u hp.1 hu.1 hpo.1 evL)
        (EvalExprSplit.ofNoUserCalls u hp.2 hu.2 hpo.2 evR) o
  | .call nm ts xs, _, _, _, _, hp, hu, hpo, ev => by
    simp only [noUserCalls, noPolyCalls, Bool.and_eq_true, Bool.not_eq_true'] at hu hpo
    have hts : ts = none ∨ ts = some [] := by
      cases ts with
      | none => exact Or.inl rfl
      | some t => cases t with
        | nil => exact Or.inr rfl
        | cons _ _ => simp at hpo
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | call _ items cal =>
      exact .callOther (noUserCalls_instanceName hu.1 hts)
        (EvalArgsSplit.ofNoUserCalls u hp hu.2 hpo.2 items) cal.toEvalFn
  | .matchValue s arms, _, _, _, _, hp, hu, hpo, ev => by
    simp only [isPlainExpr, noUserCalls, noPolyCalls, Bool.and_eq_true] at hp hu hpo
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | matchValue evS hsel evB =>
      have hsel0 := hsel; rw [map_qualifyArmsF] at hsel0
      have hmemArm : ∀ {as : List (Lower.Pat × Lower.Expr)} {hm : Heap F} {v bs body},
          SourceSemantics.selectArm world [] hm v
            (as.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) →
          ∃ p b, (p, b) ∈ as ∧ body = qualifyExprF F b := by
        intro as; induction as with
        | nil => intro _ _ _ _ hs; simp [SourceSemantics.selectArm, pure, Except.pure] at hs
        | cons hd tl ih =>
          intro hm v bs body hs
          simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind] at hs
          cases hmp : world.matchPattern [] hm (qualifyPatF F hd.1) v with
          | error _ => simp [hmp] at hs
          | ok o => cases o with
            | some _ =>
              simp only [hmp, pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
              obtain ⟨_, rfl⟩ := hs; exact ⟨hd.1, hd.2, List.mem_cons_self, rfl⟩
            | none =>
              simp only [hmp] at hs
              obtain ⟨p, b, hm', hb⟩ := ih hs
              exact ⟨p, b, List.mem_cons_of_mem _ hm', hb⟩
      obtain ⟨p, b, hmem, rfl⟩ := hmemArm hsel0
      have hpb : isPlainExpr b = true := by
        clear hsel hsel0 evS evB hu hpo
        induction arms with
        | nil => cases hmem
        | cons hd tl ih =>
          simp only [isPlainArms, Bool.and_eq_true] at hp
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact hp.2.1
          · exact ih ⟨hp.1, hp.2.2⟩ htl
      have hub : noUserCalls isUser b = true := (noUserCallsArms_iff.mp hu.2) (p, b) hmem
      have hpob : noPolyCalls b = true := (noPolyCallsArms_iff.mp hpo.2) (p, b) hmem
      exact .matchValue (EvalExprSplit.ofNoUserCalls u hp.1 hu.1 hpo.1 evS) hsel
        (EvalExprSplit.ofNoUserCalls u hpb hub hpob evB)
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hmem; simp only [Prod.mk.sizeOf_spec] at this; omega)

theorem EvalArgsSplit.ofNoUserCalls {world : World F} {isUser : String → Bool} {d : Nat} (u : Nat) :
    ∀ {xs : List Lower.Expr} {locals : Environment F Nat} {h h' : Heap F} {vs : List (SourceValue F)},
      isPlainList xs = true →
      noUserCallsList isUser xs = true →
      noPolyCallsList xs = true →
      EvalArgsN world d [] locals (xs.map (qualifyExprF F)) h vs h' →
      EvalArgsSplit world isUser u locals (xs.map (qualifyExprF F)) h vs h'
  | [], _, _, _, _, _, _, _, ev => by cases ev; exact .nil
  | a :: tl, _, _, _, _, hp, hu, hpo, ev => by
    simp only [isPlainList, noUserCallsList, noPolyCallsList, Bool.and_eq_true] at hp hu hpo
    cases ev with
    | cons hd rest =>
      exact .cons (EvalExprSplit.ofNoUserCalls u hp.1 hu.1 hpo.1 hd)
        (EvalArgsSplit.ofNoUserCalls u hp.2 hu.2 hpo.2 rest)
termination_by xs => sizeOf xs

end

/-! ### `EvalExprSplit` Inversion & Congruence Helpers -/

theorem evalExprSplit_literal_inv {world : World F} {isUser : String → Bool} {u : Nat}
    {locals : Environment F Nat} {x : F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprSplit world isUser u locals (.literal x) h r h') :
    r = .field x ∧ h' = h := by cases ev; exact ⟨rfl, rfl⟩

theorem evalExprSplit_var_inv {world : World F} {isUser : String → Bool} {u : Nat}
    {locals : Environment F Nat} {nm : String} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprSplit world isUser u locals (.var nm) h r h') :
    locals.find? (·.1 == nm) = some (nm, r) ∧ h' = h := by
  cases ev with | var hf => exact ⟨hf, rfl⟩

theorem evalExprSplit_let_bind_inv {world : World F} {isUser : String → Bool} {u : Nat}
    {locals : Environment F Nat} {nm : String} {v b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprSplit world isUser u locals (.letValue (.bind nm) v b) h r h') :
    ∃ w hm, EvalExprSplit world isUser u locals v h w hm ∧
      EvalExprSplit world isUser u ((nm, w) :: locals) b hm r h' := by
  cases ev with
  | letValue evV hm evB =>
    simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
      Except.ok.injEq, Option.some.injEq] at hm
    subst hm
    exact ⟨_, _, evV, evB⟩

theorem evalExprSplit_let_wildcard_inv {world : World F} {isUser : String → Bool} {u : Nat}
    {locals : Environment F Nat} {v b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprSplit world isUser u locals (.letValue .wildcard v b) h r h') :
    ∃ w hm, EvalExprSplit world isUser u locals v h w hm ∧
      EvalExprSplit world isUser u locals b hm r h' := by
  cases ev with
  | letValue evV hm evB =>
    simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
      Except.ok.injEq, Option.some.injEq] at hm
    subst hm
    exact ⟨_, _, evV, evB⟩

theorem evalExprSplit_callUser_inv {world : World F} {isUser : String → Bool} {u : Nat}
    {locals : Environment F Nat} {nm : String} {ts : Option (List Aiur.Generic.Ty)}
    {args : List (Aiur.Generic.Expr F)} {h h' : Heap F} {r : SourceValue F}
    (husr : isUser (instanceName [] nm ts) = true)
    (ev : EvalExprSplit world isUser u locals (.call nm ts args) h r h') :
    ∃ u' ws hm, u' < u ∧
      EvalArgsSplit world isUser u locals args h ws hm ∧
      EvalFnN world u' (instanceName [] nm ts) ws hm r h' := by
  cases ev with
  | callUser hlt _ hargs hcal => exact ⟨_, _, _, hlt, hargs, hcal⟩
  | callOther hnot _ _ => rw [husr] at hnot; cases hnot

theorem evalExprSplit_callOther_inv {world : World F} {isUser : String → Bool} {u : Nat}
    {locals : Environment F Nat} {nm : String} {ts : Option (List Aiur.Generic.Ty)}
    {args : List (Aiur.Generic.Expr F)} {h h' : Heap F} {r : SourceValue F}
    (hnot : isUser (instanceName [] nm ts) = false)
    (ev : EvalExprSplit world isUser u locals (.call nm ts args) h r h') :
    ∃ ws hm,
      EvalArgsSplit world isUser u locals args h ws hm ∧
      EvalFn world (instanceName [] nm ts) ws hm r h' := by
  cases ev with
  | callUser _ husr _ _ => rw [hnot] at husr; cases husr
  | callOther _ hargs hcal => exact ⟨_, _, hargs, hcal⟩

theorem evalExprSplit_callOther1_inv {world : World F} {isUser : String → Bool} {u : Nat}
    {locals : Environment F Nat} {nm : String} {a : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (hnot : isUser nm = false)
    (ev : EvalExprSplit world isUser u locals (.call nm (some []) [a]) h r h') :
    ∃ wa hm, EvalExprSplit world isUser u locals a h wa hm ∧
      EvalFn world nm [wa] hm r h' := by
  have hnot' : isUser (instanceName [] nm (some [])) = false := by
    simpa [instanceName, Instance.symbol] using hnot
  obtain ⟨ws, hm, hargs, hcal⟩ := evalExprSplit_callOther_inv hnot' ev
  cases hargs with
  | cons ha ht =>
    cases ht
    exact ⟨_, _, ha, by simpa [instanceName, Instance.symbol] using hcal⟩

theorem evalExprSplit_match_inv {world : World F} {isUser : String → Bool} {u : Nat}
    {locals : Environment F Nat} {s : Aiur.Generic.Expr F}
    {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprSplit world isUser u locals (.matchValue s arms) h r h') :
    ∃ v hm bs body,
      EvalExprSplit world isUser u locals s h v hm ∧
      SourceSemantics.selectArm world [] hm v arms = .ok (some (bs, body)) ∧
      EvalExprSplit world isUser u (bs ++ locals) body hm r h' := by
  cases ev with | matchValue evS hsel evB => exact ⟨_, _, _, _, evS, hsel, evB⟩

theorem evalExprSplit_construct_inv {world : World F} {isUser : String → Bool} {u : Nat}
    {locals : Environment F Nat} {nm : String} {ts : Option (List Aiur.Generic.Ty)}
    {ctor : String} {args : List (Aiur.Generic.Expr F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprSplit world isUser u locals (.construct nm ts ctor args) h r h') :
    ∃ ws, EvalArgsSplit world isUser u locals args h ws h' ∧
      r = .construct (instanceName [] nm ts) ctor ws := by
  cases ev with | construct hargs => exact ⟨_, hargs, rfl⟩

theorem evalExprSplit_of_isTrapExpr {world : World F} {isUser : String → Bool} {u : Nat}
    {e : Lower.Expr} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (htr : isTrapExpr e)
    (ev : EvalExprSplit world isUser u locals (qualifyExprF F e) h r h') : False := by
  obtain ⟨d, evN⟩ := ev.toEvalExprN
  exact evalExprN_of_isTrapExpr htr evN

theorem evalArgsSplit_append_inv {world : World F} {isUser : String → Bool} {u : Nat}
    {locals : Environment F Nat} :
    ∀ {xs ys : List (Aiur.Generic.Expr F)} {h h' : Heap F} {ws : List (SourceValue F)},
      EvalArgsSplit world isUser u locals (xs ++ ys) h ws h' →
      ∃ ws1 ws2 hm, ws = ws1 ++ ws2 ∧
        EvalArgsSplit world isUser u locals xs h ws1 hm ∧
        EvalArgsSplit world isUser u locals ys hm ws2 h'
  | [], _, _, _, _, ev => ⟨[], _, _, rfl, .nil, ev⟩
  | _ :: _, _, _, _, _, .cons hd tl => by
    obtain ⟨ws1, ws2, hm, rfl, h1, h2⟩ := evalArgsSplit_append_inv tl
    exact ⟨_ :: ws1, ws2, hm, rfl, .cons hd h1, h2⟩

theorem eval_capNames_split {world : World F} {isUser : String → Bool} {u : Nat}
    {locals : Environment F Nat} :
    ∀ {nms : List String} {capWs : List (SourceValue F)} {h h' : Heap F},
      EvalArgsSplit world isUser u locals (nms.map fun nm => qualifyExprF F (vE nm)) h capWs h' →
      EvalCapArgs locals nms capWs ∧ h' = h
  | [], _, _, _, .nil => ⟨trivial, rfl⟩
  | _ :: _, _, _, _, .cons h1 htl => by
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at h1
    obtain ⟨hlook, rfl⟩ := evalExprSplit_var_inv h1
    obtain ⟨htlCap, rfl⟩ := eval_capNames_split htl
    exact ⟨⟨hlook, htlCap⟩, rfl⟩

mutual

/-- Local-environment congruence for `EvalExprSplit`. -/
theorem evalExprSplit_localsAgree {world : World F} {isUser : String → Bool} {u : Nat} :
    ∀ {e : Lower.Expr} {loc1 loc2 : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      Peephole.isSimpleExpr e = true →
      (∀ x, Peephole.occursFree x e = true → loc1.find? (·.1 == x) = loc2.find? (·.1 == x)) →
      EvalExprSplit world isUser u loc1 (qualifyExprF F e) h r h' →
      EvalExprSplit world isUser u loc2 (qualifyExprF F e) h r h'
  | .control .., _, _, _, _, _, hs, _, _ | .global .., _, _, _, _, _, hs, _, _ => by
    simp [Peephole.isSimpleExpr] at hs
  | .literal _, _, _, _, _, _, _, _, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev; exact .literal
  | .var nm, _, _, _, _, _, _, hloc, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | var hf =>
      have hfree : Peephole.occursFree nm (.var nm) = true := by simp [Peephole.occursFree]
      exact .var ((hloc nm hfree).symm.trans hf)
  | .tuple xs, _, _, _, _, _, hs, hloc, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple items => exact .tuple (evalArgsSplit_localsAgree hs hloc items)
  | .array xs, _, _, _, _, _, hs, hloc, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array items => exact .array (evalArgsSplit_localsAgree hs hloc items)
  | .repeat x _, _, _, _, _, _, hs, hloc, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item => exact .«repeat» (evalExprSplit_localsAgree hs hloc item)
  | .index x _, _, _, _, _, _, hs, hloc, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item p => exact .index (evalExprSplit_localsAgree hs hloc item) p
  | .slice x _ _, _, _, _, _, _, hs, hloc, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item s => exact .slice (evalExprSplit_localsAgree hs hloc item) s
  | .builtin _ xs, _, _, _, _, _, hs, hloc, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin items a => exact .builtin (evalArgsSplit_localsAgree hs hloc items) a
  | .update _ xs, _, _, _, _, _, hs, hloc, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | update items up => exact .update (evalArgsSplit_localsAgree hs hloc items) up
  | .record _ xs, _, _, _, _, _, hs, hloc, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | record items => exact .record (evalArgsSplit_localsAgree hs hloc items)
  | .member x _, _, _, _, _, _, hs, hloc, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item p => exact .member (evalExprSplit_localsAgree hs hloc item) p
  | .construct _ _ _ xs, _, _, _, _, _, hs, hloc, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct items => exact .construct (evalArgsSplit_localsAgree hs hloc items)
  | .constructAs _ _ _ xs, _, _, _, _, _, hs, hloc, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | constructAs items => exact .constructAs (evalArgsSplit_localsAgree hs hloc items)
  | .project x _, _, _, _, _, _, hs, hloc, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item p => exact .project (evalExprSplit_localsAgree hs hloc item) p
  | .store x, _, _, _, _, _, hs, hloc, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item => exact .store (evalExprSplit_localsAgree hs hloc item)
  | .load x, _, _, _, _, _, hs, hloc, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item l => exact .load (evalExprSplit_localsAgree hs hloc item) l
  | .hint _ x _, _, _, _, _, _, hs, hloc, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item t => exact .hint (evalExprSplit_localsAgree hs hloc item) t
  | .neg x, _, _, _, _, _, hs, hloc, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item o => exact .neg (evalExprSplit_localsAgree hs hloc item) o
  | .binary _ l r, _, _, _, _, _, hs, hloc, ev => by
    simp only [Peephole.isSimpleExpr, Bool.and_eq_true] at hs
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary evL evR o =>
      exact .binary
        (evalExprSplit_localsAgree hs.1 (fun x hx => hloc x (by simp [Peephole.occursFree, hx])) evL)
        (evalExprSplit_localsAgree hs.2 (fun x hx => hloc x (by simp [Peephole.occursFree, hx])) evR) o
  | .call nm ts xs, _, _, _, _, _, hs, hloc, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | callUser hlt husr items cal =>
      exact .callUser hlt husr (evalArgsSplit_localsAgree hs hloc items) cal
    | callOther hnot items cal =>
      exact .callOther hnot (evalArgsSplit_localsAgree hs hloc items) cal
  | .letValue p v b, _, _, _, _, _, hs, hloc, ev => by
    simp only [Peephole.isSimpleExpr, Bool.and_eq_true] at hs
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | letValue evV hm evB =>
      have hnames := tb_matchPattern_names_of_simple (isSimplePat_iff_peephole.symm ▸ hs.1.1) hm
      refine .letValue
        (evalExprSplit_localsAgree hs.1.2 (fun x hx => hloc x (by simp [Peephole.occursFree, hx])) evV) hm ?_
      apply evalExprSplit_localsAgree hs.2 _ evB
      intro x hx
      apply find?_append_agree
      intro hnotMem
      apply hloc x
      have hnotB : x ∉ Peephole.patBoundNames p := fun hmem => hnotMem (hnames.symm ▸ hmem)
      simp [Peephole.occursFree, hnotB, hx]
  | .matchValue s arms, _, _, _, _, _, hs, hloc, ev => by
    simp only [Peephole.isSimpleExpr, Bool.and_eq_true] at hs
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | matchValue evS hsel evB =>
      have hsel0 := hsel; rw [map_qualifyArmsF] at hsel0
      have hmemArm : ∀ {as : List (Lower.Pat × Lower.Expr)} {hm : Heap F} {v bs body},
          SourceSemantics.selectArm world [] hm v
            (as.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) = .ok (some (bs, body)) →
          ∃ p b, (p, b) ∈ as ∧ body = qualifyExprF F b ∧
            world.matchPattern [] hm (qualifyPatF F p) v = .ok (some bs) := by
        intro as; induction as with
        | nil => intro _ _ _ _ h0; simp [SourceSemantics.selectArm, pure, Except.pure] at h0
        | cons hd tl ih =>
          intro hm v bs body h0
          simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind] at h0
          cases hmp : world.matchPattern [] hm (qualifyPatF F hd.1) v with
          | error _ => simp [hmp] at h0
          | ok o => cases o with
            | some _ =>
              simp only [hmp, pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h0
              obtain ⟨rfl, rfl⟩ := h0; exact ⟨hd.1, hd.2, List.mem_cons_self, rfl, hmp⟩
            | none =>
              simp only [hmp] at h0
              obtain ⟨p, b, hm', hb, hmp'⟩ := ih h0
              exact ⟨p, b, List.mem_cons_of_mem _ hm', hb, hmp'⟩
      obtain ⟨p, b, hmem, rfl, hmp⟩ := hmemArm hsel0
      have hpa := (Peephole.isSimpleExprArms_iff.mp hs.2) (p, b) hmem
      have hnames := tb_matchPattern_names_of_simple (isSimplePat_iff_peephole.symm ▸ hpa.1) hmp
      refine .matchValue
        (evalExprSplit_localsAgree hs.1 (fun x hx => hloc x (by simp [Peephole.occursFree, hx])) evS)
        hsel ?_
      apply evalExprSplit_localsAgree hpa.2 _ evB
      intro x hx
      apply find?_append_agree
      intro hnotMem
      apply hloc x
      have hnotB : x ∉ Peephole.patBoundNames p := fun hmem' => hnotMem (hnames.symm ▸ hmem')
      have hfreeArms : Peephole.occursFreeArms x arms = true := by
        clear hsel hsel0 evS evB hmp hnames hpa hloc hs
        induction arms with
        | nil => cases hmem
        | cons hd tl ih =>
          rcases List.mem_cons.mp hmem with rfl | htl
          · simp [Peephole.occursFreeArms, hnotB, hx]
          · simp [Peephole.occursFreeArms, ih htl]
      simp [Peephole.occursFree, hfreeArms]
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hmem; simp only [Prod.mk.sizeOf_spec] at this; omega)

theorem evalArgsSplit_localsAgree {world : World F} {isUser : String → Bool} {u : Nat} :
    ∀ {xs : List Lower.Expr} {loc1 loc2 : Environment F Nat} {h h' : Heap F}
      {vs : List (SourceValue F)},
      Peephole.isSimpleExprList xs = true →
      (∀ x, Peephole.occursFreeList x xs = true → loc1.find? (·.1 == x) = loc2.find? (·.1 == x)) →
      EvalArgsSplit world isUser u loc1 (xs.map (qualifyExprF F)) h vs h' →
      EvalArgsSplit world isUser u loc2 (xs.map (qualifyExprF F)) h vs h'
  | [], _, _, _, _, _, _, _, ev => by cases ev; exact .nil
  | a :: tl, _, _, _, _, _, hs, hloc, ev => by
    simp only [Peephole.isSimpleExprList, Bool.and_eq_true] at hs
    cases ev with
    | cons hd rest =>
      exact .cons
        (evalExprSplit_localsAgree hs.1 (fun x hx => hloc x (by simp [Peephole.occursFreeList, hx])) hd)
        (evalArgsSplit_localsAgree hs.2 (fun x hx => hloc x (by simp [Peephole.occursFreeList, hx])) rest)
termination_by xs => sizeOf xs

end

/-! ### `U32ExprSafeSplit`: First-Match, User-Depth-Bounded U32 Operand Validity -/

def U32ArgsAllWordsSplit (world : World F) (isUser : String → Bool) (u : Nat)
    (xs : List Lower.Expr) (locals : Environment F Nat) (h : Heap F) : Prop :=
  ∀ vs h', EvalArgsSplit world isUser u locals (xs.map (qualifyExprF F)) h vs h' →
    ∀ v ∈ vs, ∃ n, isU32Val n v

mutual

/-- User-depth-bounded, first-match U32 operand validity for `e` at `(locals, h)`.
Mirrors `Peephole.U32ExprSafe` using `EvalExprSplit world isUser u` (so recursive user calls
stay strictly `< u`, avoiding depth circularity) and first-match semantics in `U32ArmsSafeSplit`
(so `.wildcard` arms are only required when prior arms did not match, preserving `NzRel`). -/
def U32ExprSafeSplit (world : World F) (isUser : String → Bool) (u : Nat) :
    Lower.Expr → Environment F Nat → Heap F → Prop
  | .literal _, _, _ | .var _, _, _ | .global .., _, _ => True
  | .repeat x _, loc, h | .index x _, loc, h | .slice x _ _, loc, h
  | .member x _, loc, h | .project x _, loc, h | .store x, loc, h
  | .load x, loc, h | .hint _ x _, loc, h | .neg x, loc, h | .control _ x, loc, h =>
    U32ExprSafeSplit world isUser u x loc h
  | .binary _ l r, loc, h =>
    U32ExprSafeSplit world isUser u l loc h ∧
    ∀ vl h1, EvalExprSplit world isUser u loc (qualifyExprF F l) h vl h1 →
      U32ExprSafeSplit world isUser u r loc h1
  | .tuple xs, loc, h | .array xs, loc, h | .construct _ _ _ xs, loc, h
  | .constructAs _ _ _ xs, loc, h | .record _ xs, loc, h
  | .update _ xs, loc, h | .builtin _ xs, loc, h =>
    U32ArgsSafeSplit world isUser u xs loc h
  | .call nm _ xs, loc, h =>
    U32ArgsSafeSplit world isUser u xs loc h ∧
    (Peephole.takesU32Args nm = true → U32ArgsAllWordsSplit world isUser u xs loc h)
  | .letValue p v b, loc, h =>
    U32ExprSafeSplit world isUser u v loc h ∧
    ∀ vv h1 bs, EvalExprSplit world isUser u loc (qualifyExprF F v) h vv h1 →
      world.matchPattern [] h1 (qualifyPatF F p) vv = .ok (some bs) →
      U32ExprSafeSplit world isUser u b (bs ++ loc) h1
  | .matchValue s arms, loc, h =>
    U32ExprSafeSplit world isUser u s loc h ∧
    ∀ vs h1, EvalExprSplit world isUser u loc (qualifyExprF F s) h vs h1 →
      U32ArmsSafeSplit world isUser u arms loc h1 vs

def U32ArgsSafeSplit (world : World F) (isUser : String → Bool) (u : Nat) :
    List Lower.Expr → Environment F Nat → Heap F → Prop
  | [], _, _ => True
  | x :: xs, loc, h =>
    U32ExprSafeSplit world isUser u x loc h ∧
    ∀ vx h1, EvalExprSplit world isUser u loc (qualifyExprF F x) h vx h1 →
      U32ArgsSafeSplit world isUser u xs loc h1

def U32ArmsSafeSplit (world : World F) (isUser : String → Bool) (u : Nat) :
    List (Lower.Pat × Lower.Expr) → Environment F Nat → Heap F → SourceValue F → Prop
  | [], _, _, _ => True
  | (p, b) :: rest, loc, h, vs =>
    (∀ bs, world.matchPattern [] h (qualifyPatF F p) vs = .ok (some bs) →
      U32ExprSafeSplit world isUser u b (bs ++ loc) h) ∧
    (world.matchPattern [] h (qualifyPatF F p) vs = .ok none →
      U32ArmsSafeSplit world isUser u rest loc h vs)

end

mutual

theorem u32ExprSafe_of_noTakesU32Args {world : World F} :
    ∀ {e : Lower.Expr} {loc : Environment F Nat} {h : Heap F},
      noTakesU32Args e = true → Peephole.U32ExprSafe world e loc h
  | .literal _, _, _, _ | .var _, _, _, _ | .global .., _, _, _ => trivial
  | .repeat x _, _, _, ht | .index x _, _, _, ht | .slice x _ _, _, _, ht
  | .member x _, _, _, ht | .project x _, _, _, ht | .store x, _, _, ht
  | .load x, _, _, ht | .hint _ x _, _, _, ht | .neg x, _, _, ht | .control _ x, _, _, ht =>
    u32ExprSafe_of_noTakesU32Args (e := x) ht
  | .binary _ l r, _, _, ht => by
    simp only [noTakesU32Args, Bool.and_eq_true] at ht
    exact ⟨u32ExprSafe_of_noTakesU32Args ht.1, fun _ _ _ _ => u32ExprSafe_of_noTakesU32Args ht.2⟩
  | .tuple xs, _, _, ht | .array xs, _, _, ht | .construct _ _ _ xs, _, _, ht
  | .constructAs _ _ _ xs, _, _, ht | .record _ xs, _, _, ht
  | .update _ xs, _, _, ht | .builtin _ xs, _, _, ht =>
    u32ArgsSafe_of_noTakesU32ArgsList ht
  | .call _ _ xs, _, _, ht => by
    simp only [noTakesU32Args, Bool.and_eq_true, Bool.not_eq_true'] at ht
    exact ⟨u32ArgsSafe_of_noTakesU32ArgsList ht.2, fun h1 => by rw [ht.1] at h1; cases h1⟩
  | .letValue _ v b, _, _, ht => by
    simp only [noTakesU32Args, Bool.and_eq_true] at ht
    exact ⟨u32ExprSafe_of_noTakesU32Args ht.1, fun _ _ _ _ _ _ => u32ExprSafe_of_noTakesU32Args ht.2⟩
  | .matchValue s arms, _, _, ht => by
    simp only [noTakesU32Args, Bool.and_eq_true] at ht
    exact ⟨u32ExprSafe_of_noTakesU32Args ht.1, fun _ _ _ _ => u32ArmsSafe_of_noTakesU32ArgsArms ht.2⟩

theorem u32ArgsSafe_of_noTakesU32ArgsList {world : World F} :
    ∀ {xs : List Lower.Expr} {loc : Environment F Nat} {h : Heap F},
      noTakesU32ArgsList xs = true → Peephole.U32ArgsSafe world xs loc h
  | [], _, _, _ => trivial
  | x :: xs, _, _, ht => by
    simp only [noTakesU32ArgsList, Bool.and_eq_true] at ht
    exact ⟨u32ExprSafe_of_noTakesU32Args ht.1, fun _ _ _ _ => u32ArgsSafe_of_noTakesU32ArgsList ht.2⟩

theorem u32ArmsSafe_of_noTakesU32ArgsArms {world : World F} :
    ∀ {arms : List (Lower.Pat × Lower.Expr)} {loc : Environment F Nat} {h : Heap F} {vs : SourceValue F},
      noTakesU32ArgsArms arms = true → Peephole.U32ArmsSafe world arms loc h vs
  | [], _, _, _, _ => trivial
  | (_, b) :: rest, _, _, _, ht => by
    simp only [noTakesU32ArgsArms, Bool.and_eq_true] at ht
    exact ⟨fun _ _ => u32ExprSafe_of_noTakesU32Args ht.1, u32ArmsSafe_of_noTakesU32ArgsArms ht.2⟩

end

mutual

theorem u32ExprSafeSplit_of_noTakesU32Args {world : World F} {isUser : String → Bool} {u : Nat} :
    ∀ {e : Lower.Expr} {loc : Environment F Nat} {h : Heap F},
      noTakesU32Args e = true → U32ExprSafeSplit world isUser u e loc h
  | .literal _, _, _, _ | .var _, _, _, _ | .global .., _, _, _ => trivial
  | .repeat x _, _, _, ht | .index x _, _, _, ht | .slice x _ _, _, _, ht
  | .member x _, _, _, ht | .project x _, _, _, ht | .store x, _, _, ht
  | .load x, _, _, ht | .hint _ x _, _, _, ht | .neg x, _, _, ht | .control _ x, _, _, ht =>
    u32ExprSafeSplit_of_noTakesU32Args (e := x) ht
  | .binary _ l r, _, _, ht => by
    simp only [noTakesU32Args, Bool.and_eq_true] at ht
    exact ⟨u32ExprSafeSplit_of_noTakesU32Args ht.1, fun _ _ _ => u32ExprSafeSplit_of_noTakesU32Args ht.2⟩
  | .tuple xs, _, _, ht | .array xs, _, _, ht | .construct _ _ _ xs, _, _, ht
  | .constructAs _ _ _ xs, _, _, ht | .record _ xs, _, _, ht
  | .update _ xs, _, _, ht | .builtin _ xs, _, _, ht =>
    u32ArgsSafeSplit_of_noTakesU32ArgsList ht
  | .call _ _ xs, _, _, ht => by
    simp only [noTakesU32Args, Bool.and_eq_true, Bool.not_eq_true'] at ht
    exact ⟨u32ArgsSafeSplit_of_noTakesU32ArgsList ht.2, fun h1 => by rw [ht.1] at h1; cases h1⟩
  | .letValue _ v b, _, _, ht => by
    simp only [noTakesU32Args, Bool.and_eq_true] at ht
    exact ⟨u32ExprSafeSplit_of_noTakesU32Args ht.1, fun _ _ _ _ _ => u32ExprSafeSplit_of_noTakesU32Args ht.2⟩
  | .matchValue s arms, _, _, ht => by
    simp only [noTakesU32Args, Bool.and_eq_true] at ht
    exact ⟨u32ExprSafeSplit_of_noTakesU32Args ht.1, fun _ _ _ => u32ArmsSafeSplit_of_noTakesU32ArgsArms ht.2⟩

theorem u32ArgsSafeSplit_of_noTakesU32ArgsList {world : World F} {isUser : String → Bool} {u : Nat} :
    ∀ {xs : List Lower.Expr} {loc : Environment F Nat} {h : Heap F},
      noTakesU32ArgsList xs = true → U32ArgsSafeSplit world isUser u xs loc h
  | [], _, _, _ => trivial
  | x :: xs, _, _, ht => by
    simp only [noTakesU32ArgsList, Bool.and_eq_true] at ht
    exact ⟨u32ExprSafeSplit_of_noTakesU32Args ht.1, fun _ _ _ => u32ArgsSafeSplit_of_noTakesU32ArgsList ht.2⟩

theorem u32ArmsSafeSplit_of_noTakesU32ArgsArms {world : World F} {isUser : String → Bool} {u : Nat} :
    ∀ {arms : List (Lower.Pat × Lower.Expr)} {loc : Environment F Nat} {h : Heap F} {vs : SourceValue F},
      noTakesU32ArgsArms arms = true → U32ArmsSafeSplit world isUser u arms loc h vs
  | [], _, _, _, _ => trivial
  | (_, b) :: rest, _, _, _, ht => by
    simp only [noTakesU32ArgsArms, Bool.and_eq_true] at ht
    exact ⟨fun _ _ => u32ExprSafeSplit_of_noTakesU32Args ht.1,
      fun _ => u32ArmsSafeSplit_of_noTakesU32ArgsArms ht.2⟩

end

mutual

/-- Convert `U32ExprSafeSplit` to `Peephole.U32ExprSafe` on any `noUserCalls ∧ noMatchTakesU32Args`
plain expression (enabling black-box invocation of `Peephole.evalExprN_of_fuseExpr` /
`Peephole.evalExprN_of_lowerByteShifts`). -/
theorem u32ExprSafeSplit_to_peephole {world : World F} {isUser : String → Bool} {u : Nat} :
    ∀ {e : Lower.Expr} {loc : Environment F Nat} {h : Heap F},
      isPlainExpr e = true →
      noUserCalls isUser e = true →
      noPolyCalls e = true →
      noMatchTakesU32Args e = true →
      U32ExprSafeSplit world isUser u e loc h →
      Peephole.U32ExprSafe world e loc h
  | .literal _, _, _, _, _, _, _, _ | .var _, _, _, _, _, _, _, _ | .global .., _, _, _, _, _, _, _ =>
    trivial
  | .control .., _, _, hp, _, _, _, _ => by simp [isPlainExpr] at hp
  | .repeat x _, _, _, hp, hu, hpo, hm, hs | .index x _, _, _, hp, hu, hpo, hm, hs
  | .slice x _ _, _, _, hp, hu, hpo, hm, hs | .member x _, _, _, hp, hu, hpo, hm, hs
  | .project x _, _, _, hp, hu, hpo, hm, hs | .store x, _, _, hp, hu, hpo, hm, hs
  | .load x, _, _, hp, hu, hpo, hm, hs | .hint _ x _, _, _, hp, hu, hpo, hm, hs
  | .neg x, _, _, hp, hu, hpo, hm, hs =>
    u32ExprSafeSplit_to_peephole (e := x) hp hu hpo hm hs
  | .binary _ l r, _, _, hp, hu, hpo, hm, hs => by
    simp only [isPlainExpr, noUserCalls, noPolyCalls, noMatchTakesU32Args, Bool.and_eq_true] at hp hu hpo hm
    refine ⟨u32ExprSafeSplit_to_peephole hp.1 hu.1 hpo.1 hm.1 hs.1, fun _ vl h1 evL => ?_⟩
    exact u32ExprSafeSplit_to_peephole hp.2 hu.2 hpo.2 hm.2
      (hs.2 vl h1 (EvalExprSplit.ofNoUserCalls u hp.1 hu.1 hpo.1 evL))
  | .tuple xs, _, _, hp, hu, hpo, hm, hs | .array xs, _, _, hp, hu, hpo, hm, hs
  | .construct _ _ _ xs, _, _, hp, hu, hpo, hm, hs | .constructAs _ _ _ xs, _, _, hp, hu, hpo, hm, hs
  | .record _ xs, _, _, hp, hu, hpo, hm, hs | .update _ xs, _, _, hp, hu, hpo, hm, hs
  | .builtin _ xs, _, _, hp, hu, hpo, hm, hs =>
    u32ArgsSafeSplit_to_peephole hp hu hpo hm hs
  | .call _ _ xs, _, _, hp, hu, hpo, hm, hs => by
    simp only [noUserCalls, noPolyCalls, noMatchTakesU32Args, Bool.and_eq_true] at hu hpo hm
    refine ⟨u32ArgsSafeSplit_to_peephole hp hu.2 hpo.2 hm hs.1, fun ht _ vs h' evArgs => ?_⟩
    exact hs.2 ht vs h' (EvalArgsSplit.ofNoUserCalls u hp hu.2 hpo.2 evArgs)
  | .letValue _ v b, _, _, hp, hu, hpo, hm, hs => by
    simp only [isPlainExpr, noUserCalls, noPolyCalls, noMatchTakesU32Args, Bool.and_eq_true] at hp hu hpo hm
    refine ⟨u32ExprSafeSplit_to_peephole hp.1 hu.1 hpo.1 hm.1 hs.1, fun _ vv h1 bs evV hmp => ?_⟩
    exact u32ExprSafeSplit_to_peephole hp.2 hu.2 hpo.2 hm.2
      (hs.2 vv h1 bs (EvalExprSplit.ofNoUserCalls u hp.1 hu.1 hpo.1 evV) hmp)
  | .matchValue s arms, _, _, hp, hu, hpo, hm, hs => by
    simp only [isPlainExpr, noUserCalls, noPolyCalls, noMatchTakesU32Args, Bool.and_eq_true] at hp hu hpo hm
    exact ⟨u32ExprSafeSplit_to_peephole hp.1 hu.1 hpo.1 hm.1 hs.1,
      fun _ _ _ _ => u32ArmsSafe_of_noTakesU32ArgsArms hm.2⟩

theorem u32ArgsSafeSplit_to_peephole {world : World F} {isUser : String → Bool} {u : Nat} :
    ∀ {xs : List Lower.Expr} {loc : Environment F Nat} {h : Heap F},
      isPlainList xs = true →
      noUserCallsList isUser xs = true →
      noPolyCallsList xs = true →
      noMatchTakesU32ArgsList xs = true →
      U32ArgsSafeSplit world isUser u xs loc h →
      Peephole.U32ArgsSafe world xs loc h
  | [], _, _, _, _, _, _, _ => trivial
  | x :: xs, _, _, hp, hu, hpo, hm, hs => by
    simp only [isPlainList, noUserCallsList, noPolyCallsList, noMatchTakesU32ArgsList,
      Bool.and_eq_true] at hp hu hpo hm
    refine ⟨u32ExprSafeSplit_to_peephole hp.1 hu.1 hpo.1 hm.1 hs.1, fun _ vx h1 evX => ?_⟩
    exact u32ArgsSafeSplit_to_peephole hp.2 hu.2 hpo.2 hm.2
      (hs.2 vx h1 (EvalExprSplit.ofNoUserCalls u hp.1 hu.1 hpo.1 evX))

end

mutual

/-- Convert `Peephole.U32ExprSafe` to `U32ExprSafeSplit` unconditionally (since any
`EvalExprSplit` converts to `∃ d, EvalExprN world d` via `toEvalExprN`). -/
theorem u32ExprSafeSplit_of_peephole {world : World F} {isUser : String → Bool} {u : Nat} :
    ∀ {e : Lower.Expr} {loc : Environment F Nat} {h : Heap F},
      Peephole.U32ExprSafe world e loc h →
      U32ExprSafeSplit world isUser u e loc h
  | .literal _, _, _, _ | .var _, _, _, _ | .global .., _, _, _ => trivial
  | .repeat x _, _, _, hs | .index x _, _, _, hs | .slice x _ _, _, _, hs
  | .member x _, _, _, hs | .project x _, _, _, hs | .store x, _, _, hs
  | .load x, _, _, hs | .hint _ x _, _, _, hs | .neg x, _, _, hs | .control _ x, _, _, hs =>
    u32ExprSafeSplit_of_peephole (e := x) hs
  | .binary _ _ _, _, _, hs =>
    ⟨u32ExprSafeSplit_of_peephole hs.1, fun vl h1 evL => by
      obtain ⟨d1, evLN⟩ := evL.toEvalExprN
      exact u32ExprSafeSplit_of_peephole (hs.2 d1 vl h1 evLN)⟩
  | .tuple _, _, _, hs | .array _, _, _, hs | .construct _ _ _ _, _, _, hs
  | .constructAs _ _ _ _, _, _, hs | .record _ _, _, _, hs | .update _ _, _, _, hs
  | .builtin _ _, _, _, hs => u32ArgsSafeSplit_of_peephole hs
  | .call _ _ _, _, _, hs =>
    ⟨u32ArgsSafeSplit_of_peephole hs.1, fun ht vs h' evArgs => by
      obtain ⟨d1, evAN⟩ := evArgs.toEvalArgsN
      exact hs.2 ht d1 vs h' evAN⟩
  | .letValue _ _ _, _, _, hs =>
    ⟨u32ExprSafeSplit_of_peephole hs.1, fun vv h1 bs evV hmp => by
      obtain ⟨d1, evVN⟩ := evV.toEvalExprN
      exact u32ExprSafeSplit_of_peephole (hs.2 d1 vv h1 bs evVN hmp)⟩
  | .matchValue _ _, _, _, hs =>
    ⟨u32ExprSafeSplit_of_peephole hs.1, fun vs h1 evS => by
      obtain ⟨d1, evSN⟩ := evS.toEvalExprN
      exact u32ArmsSafeSplit_of_peephole (hs.2 d1 vs h1 evSN)⟩

theorem u32ArgsSafeSplit_of_peephole {world : World F} {isUser : String → Bool} {u : Nat} :
    ∀ {xs : List Lower.Expr} {loc : Environment F Nat} {h : Heap F},
      Peephole.U32ArgsSafe world xs loc h →
      U32ArgsSafeSplit world isUser u xs loc h
  | [], _, _, _ => trivial
  | _ :: _, _, _, hs =>
    ⟨u32ExprSafeSplit_of_peephole hs.1, fun vx h1 evX => by
      obtain ⟨d1, evXN⟩ := evX.toEvalExprN
      exact u32ArgsSafeSplit_of_peephole (hs.2 d1 vx h1 evXN)⟩

theorem u32ArmsSafeSplit_of_peephole {world : World F} {isUser : String → Bool} {u : Nat} :
    ∀ {arms : List (Lower.Pat × Lower.Expr)} {loc : Environment F Nat} {h : Heap F} {vs : SourceValue F},
      Peephole.U32ArmsSafe world arms loc h vs →
      U32ArmsSafeSplit world isUser u arms loc h vs
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, _, hs =>
    ⟨fun bs hmp => u32ExprSafeSplit_of_peephole (hs.1 bs hmp),
      fun _ => u32ArmsSafeSplit_of_peephole hs.2⟩

end

mutual

theorem u32ExprSafeSplit_localsAgree {world : World F} {isUser : String → Bool} {u : Nat} :
    ∀ {e : Lower.Expr} {loc1 loc2 : Environment F Nat} {h : Heap F},
      Peephole.isSimpleExpr e = true →
      (∀ x, Peephole.occursFree x e = true → loc1.find? (·.1 == x) = loc2.find? (·.1 == x)) →
      U32ExprSafeSplit world isUser u e loc1 h →
      U32ExprSafeSplit world isUser u e loc2 h
  | .literal _, _, _, _, _, _, _ | .var _, _, _, _, _, _, _ | .global .., _, _, _, _, _, _ => trivial
  | .control .., _, _, _, hs, _, _ => by simp [Peephole.isSimpleExpr] at hs
  | .repeat x _, _, _, _, hs, hloc, hsafe | .index x _, _, _, _, hs, hloc, hsafe
  | .slice x _ _, _, _, _, hs, hloc, hsafe | .member x _, _, _, _, hs, hloc, hsafe
  | .project x _, _, _, _, hs, hloc, hsafe | .store x, _, _, _, hs, hloc, hsafe
  | .load x, _, _, _, hs, hloc, hsafe | .hint _ x _, _, _, _, hs, hloc, hsafe
  | .neg x, _, _, _, hs, hloc, hsafe =>
    u32ExprSafeSplit_localsAgree (e := x) hs hloc hsafe
  | .binary _ l r, _, _, _, hs, hloc, hsafe => by
    simp only [Peephole.isSimpleExpr, Bool.and_eq_true] at hs
    have hlocL : ∀ x, Peephole.occursFree x l = true → _ := fun x hx => hloc x (by simp [Peephole.occursFree, hx])
    have hlocR : ∀ x, Peephole.occursFree x r = true → _ := fun x hx => hloc x (by simp [Peephole.occursFree, hx])
    refine ⟨u32ExprSafeSplit_localsAgree hs.1 hlocL hsafe.1, fun vl h1 evL2 => ?_⟩
    have evL1 := evalExprSplit_localsAgree hs.1 (fun x hx => (hlocL x hx).symm) evL2
    exact u32ExprSafeSplit_localsAgree hs.2 hlocR (hsafe.2 vl h1 evL1)
  | .tuple xs, _, _, _, hs, hloc, hsafe | .array xs, _, _, _, hs, hloc, hsafe
  | .construct _ _ _ xs, _, _, _, hs, hloc, hsafe | .constructAs _ _ _ xs, _, _, _, hs, hloc, hsafe
  | .record _ xs, _, _, _, hs, hloc, hsafe | .update _ xs, _, _, _, hs, hloc, hsafe
  | .builtin _ xs, _, _, _, hs, hloc, hsafe =>
    u32ArgsSafeSplit_localsAgree hs hloc hsafe
  | .call _ _ xs, _, _, _, hs, hloc, hsafe =>
    ⟨u32ArgsSafeSplit_localsAgree hs hloc hsafe.1, fun ht vs h' evA2 =>
      hsafe.2 ht vs h' (evalArgsSplit_localsAgree hs (fun x hx => (hloc x hx).symm) evA2)⟩
  | .letValue p v b, _, _, _, hs, hloc, hsafe => by
    simp only [Peephole.isSimpleExpr, Bool.and_eq_true] at hs
    have hlocV : ∀ x, Peephole.occursFree x v = true → _ := fun x hx => hloc x (by simp [Peephole.occursFree, hx])
    refine ⟨u32ExprSafeSplit_localsAgree hs.1.2 hlocV hsafe.1, fun vv h1 bs evV2 hmp => ?_⟩
    have evV1 := evalExprSplit_localsAgree hs.1.2 (fun x hx => (hlocV x hx).symm) evV2
    have hnames := tb_matchPattern_names_of_simple (isSimplePat_iff_peephole.symm ▸ hs.1.1) hmp
    refine u32ExprSafeSplit_localsAgree hs.2 ?_ (hsafe.2 vv h1 bs evV1 hmp)
    intro x hx
    apply find?_append_agree
    intro hnotMem
    apply hloc x
    have hnotB : x ∉ Peephole.patBoundNames p := fun hmem => hnotMem (hnames.symm ▸ hmem)
    simp [Peephole.occursFree, hnotB, hx]
  | .matchValue s arms, _, _, _, hs, hloc, hsafe => by
    simp only [Peephole.isSimpleExpr, Bool.and_eq_true] at hs
    have hlocS : ∀ x, Peephole.occursFree x s = true → _ := fun x hx => hloc x (by simp [Peephole.occursFree, hx])
    have hlocA : ∀ x, Peephole.occursFreeArms x arms = true → _ := fun x hx => hloc x (by simp [Peephole.occursFree, hx])
    refine ⟨u32ExprSafeSplit_localsAgree hs.1 hlocS hsafe.1, fun vs h1 evS2 => ?_⟩
    have evS1 := evalExprSplit_localsAgree hs.1 (fun x hx => (hlocS x hx).symm) evS2
    exact u32ArmsSafeSplit_localsAgree hs.2 hlocA (hsafe.2 vs h1 evS1)

theorem u32ArgsSafeSplit_localsAgree {world : World F} {isUser : String → Bool} {u : Nat} :
    ∀ {xs : List Lower.Expr} {loc1 loc2 : Environment F Nat} {h : Heap F},
      Peephole.isSimpleExprList xs = true →
      (∀ x, Peephole.occursFreeList x xs = true → loc1.find? (·.1 == x) = loc2.find? (·.1 == x)) →
      U32ArgsSafeSplit world isUser u xs loc1 h →
      U32ArgsSafeSplit world isUser u xs loc2 h
  | [], _, _, _, _, _, _ => trivial
  | a :: tl, _, _, _, hs, hloc, hsafe => by
    simp only [Peephole.isSimpleExprList, Bool.and_eq_true] at hs
    have hlocA : ∀ x, Peephole.occursFree x a = true → _ := fun x hx => hloc x (by simp [Peephole.occursFreeList, hx])
    have hlocT : ∀ x, Peephole.occursFreeList x tl = true → _ := fun x hx => hloc x (by simp [Peephole.occursFreeList, hx])
    refine ⟨u32ExprSafeSplit_localsAgree hs.1 hlocA hsafe.1, fun va h1 evA2 => ?_⟩
    have evA1 := evalExprSplit_localsAgree hs.1 (fun x hx => (hlocA x hx).symm) evA2
    exact u32ArgsSafeSplit_localsAgree hs.2 hlocT (hsafe.2 va h1 evA1)

theorem u32ArmsSafeSplit_localsAgree {world : World F} {isUser : String → Bool} {u : Nat} :
    ∀ {arms : List (Lower.Pat × Lower.Expr)} {loc1 loc2 : Environment F Nat}
      {h : Heap F} {vs : SourceValue F},
      Peephole.isSimpleExprArms arms = true →
      (∀ x, Peephole.occursFreeArms x arms = true → loc1.find? (·.1 == x) = loc2.find? (·.1 == x)) →
      U32ArmsSafeSplit world isUser u arms loc1 h vs →
      U32ArmsSafeSplit world isUser u arms loc2 h vs
  | [], _, _, _, _, _, _, _ => trivial
  | (p, b) :: rest, _, _, _, _, hs, hloc, hsafe => by
    simp only [Peephole.isSimpleExprArms, Bool.and_eq_true] at hs
    refine ⟨fun bs hmp => ?_, fun hnone => ?_⟩
    · have hnames := tb_matchPattern_names_of_simple (isSimplePat_iff_peephole.symm ▸ hs.1.1) hmp
      refine u32ExprSafeSplit_localsAgree hs.1.2 ?_ (hsafe.1 bs hmp)
      intro x hx
      apply find?_append_agree
      intro hnotMem
      apply hloc x
      have hnotB : x ∉ Peephole.patBoundNames p := fun hmem => hnotMem (hnames.symm ▸ hmem)
      simp [Peephole.occursFreeArms, hnotB, hx]
    · exact u32ArmsSafeSplit_localsAgree hs.2
        (fun x hx => hloc x (by simp [Peephole.occursFreeArms, hx])) (hsafe.2 hnone)

end

/-! ### `ConstEnvOk` Helpers & Syntactic Preservation by `Peephole.fuseExpr` -/

private theorem lookup_envRemove_w {names : List String} {env : Peephole.ConstEnv}
    {nm : String} {k : Nat} (h : (Peephole.envRemove names env).lookup nm = some k) :
    nm ∉ names ∧ env.lookup nm = some k := by
  induction env with
  | nil => simp [Peephole.envRemove] at h
  | cons p tl ih =>
    rcases p with ⟨a, va⟩
    simp only [Peephole.envRemove, List.filter_cons] at h
    by_cases ha : names.contains a = true
    · simp only [ha, Bool.not_true] at h
      obtain ⟨hnm, htl⟩ := ih h
      have hne : nm ≠ a := fun heq => hnm (heq ▸ List.contains_iff_mem.mp ha)
      exact ⟨hnm, by simp [List.lookup, beq_false_of_ne hne, htl]⟩
    · have haf : names.contains a = false := Bool.eq_false_iff.mpr ha
      simp only [haf, Bool.not_false, ite_true, List.lookup] at h
      by_cases heq : nm = a
      · subst heq; simp only [beq_self_eq_true, Option.some.injEq] at h; subst h
        exact ⟨fun hm => ha (List.contains_iff_mem.mpr hm), by simp [List.lookup]⟩
      · simp only [beq_false_of_ne heq] at h
        obtain ⟨hnm, htl⟩ := ih h
        exact ⟨hnm, by simp [List.lookup, beq_false_of_ne heq, htl]⟩

private theorem envRemove_mem_sub_w {names : List String} {env : Peephole.ConstEnv} {x : String}
    (h : x ∈ (Peephole.envRemove names env).map Prod.fst) : x ∈ env.map Prod.fst := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨p, List.mem_of_mem_filter hp, rfl⟩

omit [DecidableEq F] in
private theorem constEnvOk_append_remove_w {env : Peephole.ConstEnv} {bs locals : Environment F Nat}
    {names : List String}
    (hce : Peephole.ConstEnvOk env locals) (hnames : bs.map Prod.fst = names) :
    Peephole.ConstEnvOk (Peephole.envRemove names env) (bs ++ locals) := by
  intro nm k hlu
  obtain ⟨hnot, hlu'⟩ := lookup_envRemove_w hlu
  obtain ⟨v, hf, hval⟩ := hce nm k hlu'
  have hnone : bs.find? (·.1 == nm) = none := by
    apply List.find?_eq_none.mpr
    intro p hp; simp only [beq_iff_eq]
    intro heq; subst heq
    exact hnot (hnames ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
  exact ⟨v, by rw [List.find?_append, hnone, Option.none_or]; exact hf, hval⟩

private theorem mem_fst_of_lookup_some {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} {v : β} (h : l.lookup k = some v) : k ∈ l.map Prod.fst := by
  induction l with
  | nil => cases h
  | cons p tl ih =>
    rcases p with ⟨a, va⟩
    simp only [List.lookup] at h
    by_cases hka : k = a
    · subst hka; exact List.mem_cons_self
    · simp only [beq_false_of_ne hka] at h
      exact List.mem_cons_of_mem _ (ih h)

omit [DecidableEq F] in
private theorem constEnvOk_cons_not_mem_w {env : Peephole.ConstEnv} {locals : Environment F Nat}
    {nm : String} {v : SourceValue F}
    (hce : Peephole.ConstEnvOk env locals) (hnot : nm ∉ env.map Prod.fst) :
    Peephole.ConstEnvOk env ((nm, v) :: locals) := by
  intro x kx hlu
  have hne : nm ≠ x := fun heq => hnot (heq ▸ mem_fst_of_lookup_some hlu)
  obtain ⟨vx, hf, hval⟩ := hce x kx hlu
  exact ⟨vx, by simp [beq_false_of_ne hne, hf], hval⟩

omit [DecidableEq F] in
private theorem constEnvOk_cons_some_w {env : Peephole.ConstEnv} {locals : Environment F Nat}
    {nm : String} {k : Nat} {v : SourceValue F}
    (hce : Peephole.ConstEnvOk env locals)
    (hv : isU32Val k v ∨ ∃ n : Nat, v = .field (n : F) ∧ n % U32.base = k) :
    Peephole.ConstEnvOk ((nm, k) :: Peephole.envRemove [nm] env) ((nm, v) :: locals) := by
  intro x kx hlu
  simp only [List.lookup] at hlu
  by_cases hxn : x = nm
  · subst hxn; simp only [beq_self_eq_true, Option.some.injEq] at hlu; subst hlu
    exact ⟨v, by simp, hv⟩
  · simp only [beq_false_of_ne hxn] at hlu
    exact constEnvOk_append_remove_w (bs := [(nm, v)]) hce rfl x kx hlu

/-! ### Preservation of `noPolyCalls`, `noUserCalls`, `noTakesU32Args`, `noMatchTakesU32Args`,
and `peepholeArgsClean` by `Peephole.fuseExpr` -/

private theorem matchAdd_inv_w {e a b : Lower.Expr} (h : Peephole.matchAdd e = some (a, b)) :
    e = .call "UInt32::add" (some []) [a, b] := by
  unfold Peephole.matchAdd at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  · cases h

private theorem matchXor_inv_w {e a b : Lower.Expr} (h : Peephole.matchXor e = some (a, b)) :
    e = .call "UInt32::xor" (some []) [a, b] := by
  unfold Peephole.matchXor at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  · cases h

private theorem matchOr_inv_w {e a b : Lower.Expr} (h : Peephole.matchOr e = some (a, b)) :
    e = .call "UInt32::or" (some []) [a, b] := by
  unfold Peephole.matchOr at h; split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  · cases h

private theorem matchShiftConst_inv_w {env : Peephole.ConstEnv} {e x : Lower.Expr}
    {isRight : Bool} {k : Nat} (h : Peephole.matchShiftConst env e = some (isRight, x, k)) :
    ∃ nm c kv, e = .call nm (some []) [x, c] ∧
      Peephole.extractU32Const? env c = some kv ∧ kv % 32 = k ∧
      (if isRight then Peephole.isShrName nm = true else Peephole.isShlName nm = true) := by
  unfold Peephole.matchShiftConst at h; split at h
  · next nm a c =>
    split at h
    · next hshr =>
      cases hc : Peephole.extractU32Const? env c with
      | none => simp [hc] at h
      | some kv =>
        rw [hc] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨nm, c, kv, rfl, hc, rfl, hshr⟩
    · split at h
      · next hshl =>
        cases hc : Peephole.extractU32Const? env c with
        | none => simp [hc] at h
        | some kv =>
          rw [hc] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨nm, c, kv, rfl, hc, rfl, hshl⟩
      · cases h
  · cases h

private theorem rotrFnOf?_inv_w {k1 k2 : Nat} {nm : String} (h : Peephole.rotrFnOf? k1 k2 = some nm) :
    (k1 = 16 ∧ k2 = 16 ∧ nm = "UInt32::rotr16") ∨
    (k1 = 8 ∧ k2 = 24 ∧ nm = "UInt32::rotr8") := by
  unfold Peephole.rotrFnOf? at h; split at h <;> simp at h
  · exact Or.inl ⟨rfl, rfl, h.symm⟩
  · exact Or.inr ⟨rfl, rfl, h.symm⟩

private theorem xorRotrFnOf?_inv_w {k1 k2 : Nat} {nm : String}
    (h : Peephole.xorRotrFnOf? k1 k2 = some nm) :
    (k1 = 12 ∧ k2 = 20 ∧ nm = "UInt32::xor_rotr12") ∨
    (k1 = 7 ∧ k2 = 25 ∧ nm = "UInt32::xor_rotr7") := by
  unfold Peephole.xorRotrFnOf? at h; split at h <;> simp at h
  · exact Or.inl ⟨rfl, rfl, h.symm⟩
  · exact Or.inr ⟨rfl, rfl, h.symm⟩

private theorem isVarPair_inv_w {a b : String} {o1 o2 : Lower.Expr}
    (h : Peephole.isVarPair a b o1 o2 = true) :
    (o1 = vE a ∧ o2 = vE b) ∨ (o1 = vE b ∧ o2 = vE a) := by
  simp only [Peephole.isVarPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h; exact h

private theorem matchRotPair_inv_w {env : Peephole.ConstEnv} {e1 e2 x : Lower.Expr} {kShr kShl : Nat}
    (h : Peephole.matchRotPair env e1 e2 = some (x, kShr, kShl)) :
    Peephole.isHeapPure x = true ∧
    ((Peephole.matchShiftConst env e1 = some (true, x, kShr) ∧
      Peephole.matchShiftConst env e2 = some (false, x, kShl)) ∨
     (Peephole.matchShiftConst env e1 = some (false, x, kShl) ∧
      Peephole.matchShiftConst env e2 = some (true, x, kShr))) := by
  unfold Peephole.matchRotPair at h
  split at h
  · next x1 k1 x2 k2 h1 h2 =>
    split at h
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, hp⟩ := hc
      exact ⟨hp, Or.inl ⟨h1, h2⟩⟩
    · cases h
  · next x1 k1 x2 k2 h1 h2 =>
    split at h
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, hp⟩ := hc
      exact ⟨hp, Or.inr ⟨h1, h2⟩⟩
    · cases h
  · cases h

private theorem tryFuseCall_preserves_w {env : Peephole.ConstEnv} {nm : String}
    {ts : Option (List Lower.Ty)} {xs : List Lower.Expr} {e' : Lower.Expr}
    (h : Peephole.tryFuseCall env nm ts xs = some e') :
    Peephole.takesU32Args nm = true ∧
    (noPolyCalls (.call nm ts xs) = true → noPolyCalls e' = true) ∧
    (noUserCalls isUserOrJpName (.call nm ts xs) = true → noUserCalls isUserOrJpName e' = true) ∧
    (noMatchTakesU32Args (.call nm ts xs) = true → noMatchTakesU32Args e' = true) ∧
    (peepholeArgsClean isUserOrJpName (.call nm ts xs) = true →
      peepholeArgsClean isUserOrJpName e' = true) := by
  unfold Peephole.tryFuseCall at h
  split at h
  · next a b =>
    split at h
    · next hnm =>
      simp only [beq_iff_eq] at hnm; subst hnm
      cases ha : Peephole.matchAdd a with
      | some p =>
        rcases p with ⟨x, y⟩; rw [ha] at h; simp only [Option.some.injEq] at h; subst h
        have haEq := matchAdd_inv_w ha; subst haEq
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩
        · intro hpo; simp only [callE, noPolyCalls, noPolyCallsList, Bool.true_and, Bool.and_eq_true, Bool.and_true] at hpo ⊢
          exact ⟨hpo.1.1, hpo.1.2, hpo.2⟩
        · intro hu; simp only [callE, noUserCalls, noUserCallsList, isUserOrJpName_add, isUserOrJpName_add3,
            Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.and_true] at hu ⊢
          exact ⟨hu.1.1, hu.1.2, hu.2⟩
        · intro hm; simp only [callE, noMatchTakesU32Args, noMatchTakesU32ArgsList, Bool.and_eq_true, Bool.and_true] at hm ⊢
          exact ⟨hm.1.1, hm.1.2, hm.2⟩
        · intro hc
          simp only [peepholeArgsClean, peepholeArgsCleanList, takesU32Args_add,
            noUserCallsList, noUserCalls, noMatchTakesU32ArgsList, noMatchTakesU32Args,
            isUserOrJpName_add, Bool.not_false, Bool.not_true, Bool.false_or, Bool.true_and,
            Bool.and_eq_true, Bool.and_true] at hc
          simp [callE, peepholeArgsClean, peepholeArgsCleanList, takesU32Args_add3,
            noUserCallsList, noMatchTakesU32ArgsList, hc]
      | none =>
        rw [ha] at h; dsimp only at h
        cases hb : Peephole.matchAdd b with
        | none => simp [hb] at h
        | some p =>
          rcases p with ⟨y, z⟩; rw [hb] at h; simp only [Option.some.injEq] at h; subst h
          have hbEq := matchAdd_inv_w hb; subst hbEq
          refine ⟨rfl, ?_, ?_, ?_, ?_⟩
          · intro hpo; simp only [callE, noPolyCalls, noPolyCallsList, Bool.true_and, Bool.and_eq_true, Bool.and_true] at hpo ⊢
            exact ⟨hpo.1, hpo.2.1, hpo.2.2⟩
          · intro hu; simp only [callE, noUserCalls, noUserCallsList, isUserOrJpName_add, isUserOrJpName_add3,
              Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.and_true] at hu ⊢
            exact ⟨hu.1, hu.2.1, hu.2.2⟩
          · intro hm; simp only [callE, noMatchTakesU32Args, noMatchTakesU32ArgsList, Bool.and_eq_true, Bool.and_true] at hm ⊢
            exact ⟨hm.1, hm.2.1, hm.2.2⟩
          · intro hc
            simp only [peepholeArgsClean, peepholeArgsCleanList, takesU32Args_add,
              noUserCallsList, noUserCalls, noMatchTakesU32ArgsList, noMatchTakesU32Args,
              isUserOrJpName_add, Bool.not_false, Bool.not_true, Bool.false_or, Bool.true_and,
              Bool.and_eq_true, Bool.and_true] at hc
            simp [callE, peepholeArgsClean, peepholeArgsCleanList, takesU32Args_add3,
              noUserCallsList, noMatchTakesU32ArgsList, hc]
    · split at h
      · next hnm =>
        simp only [beq_iff_eq] at hnm; subst hnm
        cases hr : Peephole.matchRotPair env a b with
        | none => simp [hr] at h
        | some t =>
          rcases t with ⟨x, kShr, kShl⟩; rw [hr] at h; dsimp only at h
          obtain ⟨_, hsh⟩ := matchRotPair_inv_w hr
          have haSub : ∃ sn c, a = .call sn (some []) [x, c] := by
            rcases hsh with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            · obtain ⟨sn, c, _, hEq, _, _, _⟩ := matchShiftConst_inv_w h1; exact ⟨sn, c, hEq⟩
          obtain ⟨sn, c, rfl⟩ := haSub
          cases hrot : Peephole.rotrFnOf? kShr kShl with
          | some rnm =>
            rw [hrot] at h; simp only [Option.some.injEq] at h; subst h
            have hrNotU : isUserOrJpName (qualifyName rnm) = false := by
              rcases rotrFnOf?_inv_w hrot with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
            refine ⟨rfl, ?_, ?_, ?_, ?_⟩
            · intro hpo; simp only [callE, noPolyCalls, noPolyCallsList, Bool.true_and, Bool.and_eq_true, Bool.and_true] at hpo ⊢
              exact hpo.1.1
            · intro hu; simp only [callE, noUserCalls, noUserCallsList, isUserOrJpName_or, hrNotU,
                Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.and_true] at hu ⊢
              exact hu.1.2.1
            · intro hm; simp only [callE, noMatchTakesU32Args, noMatchTakesU32ArgsList, Bool.and_eq_true, Bool.and_true] at hm ⊢
              exact hm.1.1
            · intro hc
              simp only [peepholeArgsClean, peepholeArgsCleanList, takesU32Args_or,
                noUserCallsList, noUserCalls, noMatchTakesU32ArgsList, noMatchTakesU32Args,
                Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.and_true] at hc
              simp [callE, peepholeArgsClean, peepholeArgsCleanList, noUserCallsList,
                noMatchTakesU32ArgsList, hc]
          | none =>
            rw [hrot] at h; dsimp only at h
            cases hxr : Peephole.xorRotrFnOf? kShr kShl with
            | none => simp [hxr] at h
            | some xfn =>
              cases hxo : Peephole.matchXor x with
              | none => simp [hxr, hxo] at h
              | some p =>
                rcases p with ⟨u, v⟩; rw [hxr, hxo] at h; simp only [Option.some.injEq] at h; subst h
                have hxEq := matchXor_inv_w hxo; subst hxEq
                have hxNotU : isUserOrJpName (qualifyName xfn) = false := by
                  rcases xorRotrFnOf?_inv_w hxr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
                refine ⟨rfl, ?_, ?_, ?_, ?_⟩
                · intro hpo; simp only [callE, noPolyCalls, noPolyCallsList, Bool.true_and, Bool.and_eq_true, Bool.and_true] at hpo ⊢
                  exact ⟨hpo.1.1.1, hpo.1.1.2⟩
                · intro hu; simp only [callE, noUserCalls, noUserCallsList, isUserOrJpName_or,
                    isUserOrJpName_xor, hxNotU, Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.and_true] at hu ⊢
                  exact ⟨hu.1.2.1.1, hu.1.2.1.2⟩
                · intro hm; simp only [callE, noMatchTakesU32Args, noMatchTakesU32ArgsList, Bool.and_eq_true, Bool.and_true] at hm ⊢
                  exact ⟨hm.1.1.1, hm.1.1.2⟩
                · intro hc
                  simp only [peepholeArgsClean, peepholeArgsCleanList, takesU32Args_or, takesU32Args_xor,
                    noUserCallsList, noUserCalls, noMatchTakesU32ArgsList, noMatchTakesU32Args,
                    isUserOrJpName_xor, Bool.not_false, Bool.not_true, Bool.false_or, Bool.true_and,
                    Bool.and_eq_true, Bool.or_eq_true, Bool.and_true] at hc
                  simp [callE, peepholeArgsClean, peepholeArgsCleanList, noUserCallsList,
                    noMatchTakesU32ArgsList, hc]
      · split at h
        · next hsh =>
          have ht : Peephole.takesU32Args nm = true := by
            simp only [Peephole.isShrName, Peephole.isShlName, Bool.or_eq_true, beq_iff_eq] at hsh
            rcases hsh with (rfl | rfl) | (rfl | rfl) <;> rfl
          have hNotU := isUserOrJpName_false_of_takesU32Args ht
          cases b with
          | var vnm =>
            dsimp only at h
            cases hlu : env.lookup vnm with
            | none => simp [hlu] at h
            | some k =>
              rw [hlu] at h; simp only [Option.some.injEq] at h; subst h
              refine ⟨ht, ?_, ?_, ?_, ?_⟩
              · intro hpo; simp only [callE, litE, noPolyCalls, noPolyCallsList, Bool.true_and, Bool.and_true] at hpo ⊢
                exact hpo
              · intro hu; simp only [callE, litE, noUserCalls, noUserCallsList, hNotU, isUserOrJpName_u32OfField,
                  Bool.not_false, Bool.true_and, Bool.and_true] at hu ⊢
                exact hu
              · intro hm; simp only [callE, litE, noMatchTakesU32Args, noMatchTakesU32ArgsList, Bool.and_true] at hm ⊢
                exact hm
              · intro hc
                simp only [peepholeArgsClean, peepholeArgsCleanList, ht,
                  noUserCallsList, noMatchTakesU32ArgsList,
                  Bool.and_eq_true, Bool.not_true, Bool.false_or, Bool.and_true] at hc
                have hqU : isUserOrJpName (qualified "u32_of_field") = false := rfl
                simp [callE, litE, peepholeArgsClean, peepholeArgsCleanList, ht, takesU32Args_u32OfField,
                  noUserCallsList, noUserCalls, noMatchTakesU32ArgsList, noMatchTakesU32Args,
                  hqU, hc]
          | _ => cases h
        · cases h
  · cases h

private theorem tryFuseLet_preserves_w {env : Peephole.ConstEnv} {nm : String}
    {val body e' : Lower.Expr}
    (h : Peephole.tryFuseLet env nm val body = some e') :
    (noPolyCalls (.letValue (.bind nm) val body) = true → noPolyCalls e' = true) ∧
    (noUserCalls isUserOrJpName (.letValue (.bind nm) val body) = true →
      noUserCalls isUserOrJpName e' = true) ∧
    (noTakesU32Args (.letValue (.bind nm) val body) = true → noTakesU32Args e' = true) ∧
    (noMatchTakesU32Args (.letValue (.bind nm) val body) = true → noMatchTakesU32Args e' = true) ∧
    (peepholeArgsClean isUserOrJpName (.letValue (.bind nm) val body) = true →
      peepholeArgsClean isUserOrJpName e' = true) := by
  unfold Peephole.tryFuseLet at h
  cases h1 : Peephole.tryDropDeadConst env nm val body with
  | some e1 =>
    rw [h1] at h; simp only [Option.some.injEq] at h; subst h
    unfold Peephole.tryDropDeadConst at h1
    cases hex : Peephole.extractU32Const? env val with
    | none => simp [hex] at h1
    | some _ =>
      rw [hex] at h1; dsimp only at h1; split at h1
      · simp only [Option.some.injEq] at h1; subst h1
        refine ⟨fun h0 => (Bool.and_eq_true _ _ |>.mp h0).2,
          fun h0 => (Bool.and_eq_true _ _ |>.mp h0).2,
          fun h0 => (Bool.and_eq_true _ _ |>.mp h0).2,
          fun h0 => (Bool.and_eq_true _ _ |>.mp h0).2,
          fun h0 => (Bool.and_eq_true _ _ |>.mp h0).2⟩
      · cases h1
  | none =>
    rw [h1] at h
    cases h2 : Peephole.tryFuseLetAdd3 nm val body with
    | some e2 =>
      rw [h2] at h; simp only [Option.some.injEq] at h; subst h
      unfold Peephole.tryFuseLetAdd3 at h2
      cases ha : Peephole.matchAdd val with
      | none => simp [ha] at h2
      | some pab =>
        rcases pab with ⟨a, b⟩; rw [ha] at h2; dsimp only at h2
        have hvEq := matchAdd_inv_w ha; subst hvEq
        split at h2
        · next y rhs rest =>
          cases hr : Peephole.matchAdd rhs with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            have hrEq := matchAdd_inv_w hr; subst hrEq
            split at h2
            · simp only [Option.some.injEq] at h2; subst h2
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · intro h0; simp only [letE, callE, noPolyCalls, noPolyCallsList, Bool.true_and, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                exact ⟨⟨h0.1.1, h0.1.2, h0.2.1.2⟩, h0.2.2⟩
              · intro h0; simp only [letE, callE, noUserCalls, noUserCallsList, isUserOrJpName_add,
                  isUserOrJpName_add3, Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                exact ⟨⟨h0.1.1, h0.1.2, h0.2.1.2⟩, h0.2.2⟩
              · intro h0; simp [noTakesU32Args, takesU32Args_add] at h0
              · intro h0; simp only [letE, callE, noMatchTakesU32Args, noMatchTakesU32ArgsList, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                exact ⟨⟨h0.1.1, h0.1.2, h0.2.1.2⟩, h0.2.2⟩
              · intro h0
                simp only [peepholeArgsClean, peepholeArgsCleanList, takesU32Args_add,
                  noUserCallsList, noMatchTakesU32ArgsList, Bool.not_true, Bool.false_or,
                  Bool.and_eq_true, Bool.and_true] at h0
                simp [letE, callE, peepholeArgsClean, peepholeArgsCleanList, takesU32Args_add3,
                  noUserCallsList, noMatchTakesU32ArgsList, h0]
            · split at h2
              · simp only [Option.some.injEq] at h2; subst h2
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · intro h0; simp only [letE, callE, noPolyCalls, noPolyCallsList, Bool.true_and, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                  exact ⟨⟨h0.2.1.1, h0.1.1, h0.1.2⟩, h0.2.2⟩
                · intro h0; simp only [letE, callE, noUserCalls, noUserCallsList, isUserOrJpName_add,
                    isUserOrJpName_add3, Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                  exact ⟨⟨h0.2.1.1, h0.1.1, h0.1.2⟩, h0.2.2⟩
                · intro h0; simp [noTakesU32Args, takesU32Args_add] at h0
                · intro h0; simp only [letE, callE, noMatchTakesU32Args, noMatchTakesU32ArgsList, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                  exact ⟨⟨h0.2.1.1, h0.1.1, h0.1.2⟩, h0.2.2⟩
                · intro h0
                  simp only [peepholeArgsClean, peepholeArgsCleanList, takesU32Args_add,
                    noUserCallsList, noMatchTakesU32ArgsList, Bool.not_true, Bool.false_or,
                    Bool.and_eq_true, Bool.and_true] at h0
                  simp [letE, callE, peepholeArgsClean, peepholeArgsCleanList, takesU32Args_add3,
                    noUserCallsList, noMatchTakesU32ArgsList, h0]
              · cases h2
        · cases hr : Peephole.matchAdd body with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            have hrEq := matchAdd_inv_w hr; subst hrEq
            split at h2
            · simp only [Option.some.injEq] at h2; subst h2
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · intro h0; simp only [callE, noPolyCalls, noPolyCallsList, Bool.true_and, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                exact ⟨h0.1.1, h0.1.2, h0.2.2⟩
              · intro h0; simp only [callE, noUserCalls, noUserCallsList, isUserOrJpName_add,
                  isUserOrJpName_add3, Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                exact ⟨h0.1.1, h0.1.2, h0.2.2⟩
              · intro h0; simp [noTakesU32Args, takesU32Args_add] at h0
              · intro h0; simp only [callE, noMatchTakesU32Args, noMatchTakesU32ArgsList, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                exact ⟨h0.1.1, h0.1.2, h0.2.2⟩
              · intro h0
                simp only [peepholeArgsClean, peepholeArgsCleanList, takesU32Args_add,
                  noUserCallsList, noMatchTakesU32ArgsList, Bool.not_true, Bool.false_or,
                  Bool.and_eq_true, Bool.and_true] at h0
                simp [callE, peepholeArgsClean, peepholeArgsCleanList, takesU32Args_add3,
                  noUserCallsList, noMatchTakesU32ArgsList, h0]
            · split at h2
              · simp only [Option.some.injEq] at h2; subst h2
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · intro h0; simp only [callE, noPolyCalls, noPolyCallsList, Bool.true_and, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                  exact ⟨h0.2.1, h0.1.1, h0.1.2⟩
                · intro h0; simp only [callE, noUserCalls, noUserCallsList, isUserOrJpName_add,
                    isUserOrJpName_add3, Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                  exact ⟨h0.2.1, h0.1.1, h0.1.2⟩
                · intro h0; simp [noTakesU32Args, takesU32Args_add] at h0
                · intro h0; simp only [callE, noMatchTakesU32Args, noMatchTakesU32ArgsList, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                  exact ⟨h0.2.1, h0.1.1, h0.1.2⟩
                · intro h0
                  simp only [peepholeArgsClean, peepholeArgsCleanList, takesU32Args_add,
                    noUserCallsList, noMatchTakesU32ArgsList, Bool.not_true, Bool.false_or,
                    Bool.and_eq_true, Bool.and_true] at h0
                  simp [callE, peepholeArgsClean, peepholeArgsCleanList, takesU32Args_add3,
                    noUserCallsList, noMatchTakesU32ArgsList, h0]
              · cases h2
    | none =>
      rw [h2] at h
      cases h3 : Peephole.tryFuseLetRotr env nm val body with
      | some e3 =>
        rw [h3] at h; simp only [Option.some.injEq] at h; subst h
        unfold Peephole.tryFuseLetRotr at h3
        cases hs1 : Peephole.matchShiftConst env val with
        | none => simp [hs1] at h3
        | some sh1 =>
          rcases sh1 with ⟨d1, x1, k1⟩; rw [hs1] at h3; dsimp only at h3
          obtain ⟨sn1, c1, _, rfl, _, _, hsn1⟩ := matchShiftConst_inv_w hs1
          have ht1 : Peephole.takesU32Args sn1 = true := by
            cases d1 <;> (
              simp only [↓reduceIte, Bool.false_eq_true, Peephole.isShrName, Peephole.isShlName,
                Bool.or_eq_true, beq_iff_eq] at hsn1
              rcases hsn1 with rfl | rfl <;> rfl)
          split at h3
          · cases h3
          · split at h3
            · next s2 val2 body2 =>
              split at h3
              · cases h3
              · cases hs2 : Peephole.matchShiftConst env val2 with
                | none => simp [hs2] at h3
                | some sh2 =>
                  rcases sh2 with ⟨d2, x2, k2⟩; rw [hs2] at h3; dsimp only at h3
                  split at h3
                  · cases h3
                  · cases hrot : Peephole.rotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                    | none => simp [hrot] at h3
                    | some rnm =>
                      rw [hrot] at h3; dsimp only at h3
                      have hrNotU : isUserOrJpName (qualifyName rnm) = false := by
                        rcases rotrFnOf?_inv_w hrot with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
                      split at h3
                      · next y rhs rest =>
                        cases hor : Peephole.matchOr rhs with
                        | none => simp [hor] at h3
                        | some po =>
                          rw [hor] at h3; dsimp only at h3; split at h3
                          · simp only [Option.some.injEq] at h3; subst h3
                            refine ⟨?_, ?_, ?_, ?_, ?_⟩
                            · intro h0; simp only [letE, callE, noPolyCalls, noPolyCallsList, Bool.true_and, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                              exact ⟨h0.1.1, h0.2.2.2⟩
                            · intro h0; simp only [letE, callE, noUserCalls, noUserCallsList, hrNotU,
                                Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                              exact ⟨h0.1.2.1, h0.2.2.2⟩
                            · intro h0; simp [noTakesU32Args, ht1] at h0
                            · intro h0; simp only [letE, callE, noMatchTakesU32Args, noMatchTakesU32ArgsList, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                              exact ⟨h0.1.1, h0.2.2.2⟩
                            · intro h0
                              simp only [peepholeArgsClean, peepholeArgsCleanList, ht1,
                                noUserCallsList, noMatchTakesU32ArgsList, Bool.and_eq_true,
                                Bool.not_true, Bool.false_or, Bool.and_true] at h0
                              simp [letE, callE, peepholeArgsClean, peepholeArgsCleanList,
                                noUserCallsList, noMatchTakesU32ArgsList, h0]
                          · cases h3
                      · cases hor : Peephole.matchOr body2 with
                        | none => simp [hor] at h3
                        | some po =>
                          rw [hor] at h3; dsimp only at h3; split at h3
                          · simp only [Option.some.injEq] at h3; subst h3
                            refine ⟨?_, ?_, ?_, ?_, ?_⟩
                            · intro h0; simp only [callE, noPolyCalls, noPolyCallsList, Bool.true_and, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                              exact h0.1.1
                            · intro h0; simp only [callE, noUserCalls, noUserCallsList, hrNotU,
                                Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                              exact h0.1.2.1
                            · intro h0; simp [noTakesU32Args, ht1] at h0
                            · intro h0; simp only [callE, noMatchTakesU32Args, noMatchTakesU32ArgsList, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                              exact h0.1.1
                            · intro h0
                              simp only [peepholeArgsClean, peepholeArgsCleanList, ht1,
                                noUserCallsList, noMatchTakesU32ArgsList, Bool.and_eq_true,
                                Bool.not_true, Bool.false_or, Bool.and_true] at h0
                              simp [callE, peepholeArgsClean, peepholeArgsCleanList,
                                noUserCallsList, noMatchTakesU32ArgsList, h0]
                          · cases h3
            · cases h3
      | none =>
        rw [h3] at h
        cases h4 : Peephole.tryFuseLetXorRotr4 env nm val body with
        | some e4 =>
          rw [h4] at h; simp only [Option.some.injEq] at h; subst h
          unfold Peephole.tryFuseLetXorRotr4 at h4
          split at h4
          · next a b s1 val1 s2 val2 body2 hx =>
            have hvEq := matchXor_inv_w hx; subst hvEq
            split at h4
            · cases h4
            · split at h4
              · next d1 x1 k1 d2 x2 k2 _ _ =>
                split at h4
                · cases h4
                · dsimp only at h4
                  cases hxr : Peephole.xorRotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                  | none => simp [hxr] at h4
                  | some xfn =>
                    rw [hxr] at h4; dsimp only at h4
                    have hxNotU : isUserOrJpName (qualifyName xfn) = false := by
                      rcases xorRotrFnOf?_inv_w hxr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
                    split at h4
                    · next y rhs rest =>
                      cases hor : Peephole.matchOr rhs with
                      | none => simp [hor] at h4
                      | some po =>
                        rw [hor] at h4; dsimp only at h4; split at h4
                        · simp only [Option.some.injEq] at h4; subst h4
                          refine ⟨?_, ?_, ?_, ?_, ?_⟩
                          · intro h0; simp only [letE, callE, noPolyCalls, noPolyCallsList, Bool.true_and, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                            exact ⟨⟨h0.1.1, h0.1.2⟩, h0.2.2.2.2⟩
                          · intro h0; simp only [letE, callE, noUserCalls, noUserCallsList, isUserOrJpName_xor,
                              hxNotU, Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                            exact ⟨⟨h0.1.1, h0.1.2⟩, h0.2.2.2.2⟩
                          · intro h0; simp [noTakesU32Args, takesU32Args_xor] at h0
                          · intro h0; simp only [letE, callE, noMatchTakesU32Args, noMatchTakesU32ArgsList, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                            exact ⟨⟨h0.1.1, h0.1.2⟩, h0.2.2.2.2⟩
                          · intro h0
                            simp only [peepholeArgsClean, peepholeArgsCleanList, takesU32Args_xor,
                              noUserCallsList, noMatchTakesU32ArgsList, Bool.not_true, Bool.false_or,
                              Bool.and_eq_true, Bool.and_true] at h0
                            simp [letE, callE, peepholeArgsClean, peepholeArgsCleanList,
                              noUserCallsList, noMatchTakesU32ArgsList, h0]
                        · cases h4
                    · cases hor : Peephole.matchOr body2 with
                      | none => simp [hor] at h4
                      | some po =>
                        rw [hor] at h4; dsimp only at h4; split at h4
                        · simp only [Option.some.injEq] at h4; subst h4
                          refine ⟨?_, ?_, ?_, ?_, ?_⟩
                          · intro h0; simp only [callE, noPolyCalls, noPolyCallsList, Bool.true_and, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                            exact ⟨h0.1.1, h0.1.2⟩
                          · intro h0; simp only [callE, noUserCalls, noUserCallsList, isUserOrJpName_xor,
                              hxNotU, Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                            exact ⟨h0.1.1, h0.1.2⟩
                          · intro h0; simp [noTakesU32Args, takesU32Args_xor] at h0
                          · intro h0; simp only [callE, noMatchTakesU32Args, noMatchTakesU32ArgsList, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                            exact ⟨h0.1.1, h0.1.2⟩
                          · intro h0
                            simp only [peepholeArgsClean, peepholeArgsCleanList, takesU32Args_xor,
                              noUserCallsList, noMatchTakesU32ArgsList, Bool.not_true, Bool.false_or,
                              Bool.and_eq_true, Bool.and_true] at h0
                            simp [callE, peepholeArgsClean, peepholeArgsCleanList,
                              noUserCallsList, noMatchTakesU32ArgsList, h0]
                        · cases h4
              · cases h4
          · cases h4
        | none =>
          rw [h4] at h
          unfold Peephole.tryFuseLetXorRotrHalf at h
          cases hx : Peephole.matchXor val with
          | none => simp [hx] at h
          | some pab =>
            rcases pab with ⟨a, b⟩; rw [hx] at h; dsimp only at h
            have hvEq := matchXor_inv_w hx; subst hvEq
            split at h
            · next y rhs rest =>
              cases hor : Peephole.matchOr rhs with
              | none => simp [hor] at h
              | some po =>
                rcases po with ⟨e1, e2⟩; rw [hor] at h; dsimp only at h
                cases hrp : Peephole.matchRotPair env e1 e2 with
                | none => simp [hrp] at h
                | some tr =>
                  rcases tr with ⟨x, kShr, kShl⟩; rw [hrp] at h; dsimp only at h
                  split at h
                  · cases h
                  · cases hxr : Peephole.xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at h
                    | some xfn =>
                      rw [hxr] at h; simp only [Option.some.injEq] at h; subst h
                      have hxNotU : isUserOrJpName (qualifyName xfn) = false := by
                        rcases xorRotrFnOf?_inv_w hxr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
                      refine ⟨?_, ?_, ?_, ?_, ?_⟩
                      · intro h0; simp only [letE, callE, noPolyCalls, noPolyCallsList, Bool.true_and, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                        exact ⟨⟨h0.1.1, h0.1.2⟩, h0.2.2⟩
                      · intro h0; simp only [letE, callE, noUserCalls, noUserCallsList, isUserOrJpName_xor,
                          hxNotU, Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                        exact ⟨⟨h0.1.1, h0.1.2⟩, h0.2.2⟩
                      · intro h0; simp [noTakesU32Args, takesU32Args_xor] at h0
                      · intro h0; simp only [letE, callE, noMatchTakesU32Args, noMatchTakesU32ArgsList, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                        exact ⟨⟨h0.1.1, h0.1.2⟩, h0.2.2⟩
                      · intro h0
                        simp only [peepholeArgsClean, peepholeArgsCleanList, takesU32Args_xor,
                          noUserCallsList, noMatchTakesU32ArgsList, Bool.not_true, Bool.false_or,
                          Bool.and_eq_true, Bool.and_true] at h0
                        simp [letE, callE, peepholeArgsClean, peepholeArgsCleanList,
                          noUserCallsList, noMatchTakesU32ArgsList, h0]
            · cases hor : Peephole.matchOr body with
              | none => simp [hor] at h
              | some po =>
                rcases po with ⟨e1, e2⟩; rw [hor] at h; dsimp only at h
                cases hrp : Peephole.matchRotPair env e1 e2 with
                | none => simp [hrp] at h
                | some tr =>
                  rcases tr with ⟨x, kShr, kShl⟩; rw [hrp] at h; dsimp only at h
                  split at h
                  · cases h
                  · cases hxr : Peephole.xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at h
                    | some xfn =>
                      rw [hxr] at h; simp only [Option.some.injEq] at h; subst h
                      have hxNotU : isUserOrJpName (qualifyName xfn) = false := by
                        rcases xorRotrFnOf?_inv_w hxr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide
                      refine ⟨?_, ?_, ?_, ?_, ?_⟩
                      · intro h0; simp only [callE, noPolyCalls, noPolyCallsList, Bool.true_and, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                        exact ⟨h0.1.1, h0.1.2⟩
                      · intro h0; simp only [callE, noUserCalls, noUserCallsList, isUserOrJpName_xor,
                          hxNotU, Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                        exact ⟨h0.1.1, h0.1.2⟩
                      · intro h0; simp [noTakesU32Args, takesU32Args_xor] at h0
                      · intro h0; simp only [callE, noMatchTakesU32Args, noMatchTakesU32ArgsList, Bool.and_eq_true, Bool.and_true] at h0 ⊢
                        exact ⟨h0.1.1, h0.1.2⟩
                      · intro h0
                        simp only [peepholeArgsClean, peepholeArgsCleanList, takesU32Args_xor,
                          noUserCallsList, noMatchTakesU32ArgsList, Bool.not_true, Bool.false_or,
                          Bool.and_eq_true, Bool.and_true] at h0
                        simp [callE, peepholeArgsClean, peepholeArgsCleanList,
                          noUserCallsList, noMatchTakesU32ArgsList, h0]

mutual

theorem fuseExpr_preserves_split (env : Peephole.ConstEnv) :
    ∀ (e : Lower.Expr),
      (noPolyCalls e = true → noPolyCalls (Peephole.fuseExpr env e) = true) ∧
      (noUserCalls isUserOrJpName e = true → noUserCalls isUserOrJpName (Peephole.fuseExpr env e) = true) ∧
      (noTakesU32Args e = true → noTakesU32Args (Peephole.fuseExpr env e) = true) ∧
      (noMatchTakesU32Args e = true → noMatchTakesU32Args (Peephole.fuseExpr env e) = true) ∧
      (peepholeArgsClean isUserOrJpName e = true →
        peepholeArgsClean isUserOrJpName (Peephole.fuseExpr env e) = true)
  | .literal _ | .var _ | .global .. => ⟨id, id, id, id, id⟩
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => fuseList_preserves_split env xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => fuseExpr_preserves_split env x
  | .binary _ l r => by
    obtain ⟨hl1, hl2, hl3, hl4, hl5⟩ := fuseExpr_preserves_split env l
    obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := fuseExpr_preserves_split env r
    exact ⟨
      fun h => by simp only [Peephole.fuseExpr, noPolyCalls, Bool.and_eq_true] at h ⊢; exact ⟨hl1 h.1, hr1 h.2⟩,
      fun h => by simp only [Peephole.fuseExpr, noUserCalls, Bool.and_eq_true] at h ⊢; exact ⟨hl2 h.1, hr2 h.2⟩,
      fun h => by simp only [Peephole.fuseExpr, noTakesU32Args, Bool.and_eq_true] at h ⊢; exact ⟨hl3 h.1, hr3 h.2⟩,
      fun h => by simp only [Peephole.fuseExpr, noMatchTakesU32Args, Bool.and_eq_true] at h ⊢; exact ⟨hl4 h.1, hr4 h.2⟩,
      fun h => by simp only [Peephole.fuseExpr, peepholeArgsClean, Bool.and_eq_true] at h ⊢; exact ⟨hl5 h.1, hr5 h.2⟩⟩
  | .call nm ts xs => by
    obtain ⟨hx1, hx2, hx3, hx4, hx5⟩ := fuseList_preserves_split env xs
    simp only [Peephole.fuseExpr]
    cases htr : Peephole.tryFuseCall env nm ts (Peephole.fuseList env xs) with
    | none =>
      simp only [Option.getD_none]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro h; simp only [noPolyCalls, Bool.and_eq_true] at h ⊢; exact ⟨h.1, hx1 h.2⟩
      · intro h; simp only [noUserCalls, Bool.and_eq_true] at h ⊢; exact ⟨h.1, hx2 h.2⟩
      · intro h; simp only [noTakesU32Args, Bool.and_eq_true] at h ⊢; exact ⟨h.1, hx3 h.2⟩
      · intro h; exact hx4 h
      · intro h; simp only [peepholeArgsClean, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
        refine ⟨?_, hx5 h.2⟩
        rcases h.1 with hnt | ⟨hu, hm⟩
        · exact Or.inl hnt
        · exact Or.inr ⟨hx2 hu, hx4 hm⟩
    | some e' =>
      simp only [Option.getD_some]
      obtain ⟨ht, hp1, hp2, hp4, hp5⟩ := tryFuseCall_preserves_w htr
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro h; simp only [noPolyCalls, Bool.and_eq_true] at h
        exact hp1 (by simp [noPolyCalls, h.1, hx1 h.2])
      · intro h; simp only [noUserCalls, Bool.and_eq_true] at h
        exact hp2 (by simp [noUserCalls, h.1, hx2 h.2])
      · intro h; simp [noTakesU32Args, ht] at h
      · intro h; exact hp4 (hx4 h)
      · intro h; simp only [peepholeArgsClean, Bool.and_eq_true, ht,
          Bool.not_true, Bool.false_or] at h
        exact hp5 (by simp [peepholeArgsClean, ht, hx2 h.1.1, hx4 h.1.2, hx5 h.2])
  | .letValue p v b => by
    obtain ⟨hv1, hv2, hv3, hv4, hv5⟩ := fuseExpr_preserves_split env v
    cases p with
    | bind nm =>
      simp only [Peephole.fuseExpr]
      set v' := Peephole.fuseExpr env v
      set env' : Peephole.ConstEnv :=
        match Peephole.extractU32Const? env v' with
        | some k => (nm, k) :: Peephole.envRemove [nm] env
        | none => Peephole.envRemove [nm] env
      obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := fuseExpr_preserves_split env' b
      cases htr : Peephole.tryFuseLet env nm v' (Peephole.fuseExpr env' b) with
      | none =>
        simp only [Option.getD_none]
        exact ⟨
          fun h => by simp only [noPolyCalls, Bool.and_eq_true] at h ⊢; exact ⟨hv1 h.1, hb1 h.2⟩,
          fun h => by simp only [noUserCalls, Bool.and_eq_true] at h ⊢; exact ⟨hv2 h.1, hb2 h.2⟩,
          fun h => by simp only [noTakesU32Args, Bool.and_eq_true] at h ⊢; exact ⟨hv3 h.1, hb3 h.2⟩,
          fun h => by simp only [noMatchTakesU32Args, Bool.and_eq_true] at h ⊢; exact ⟨hv4 h.1, hb4 h.2⟩,
          fun h => by simp only [peepholeArgsClean, Bool.and_eq_true] at h ⊢; exact ⟨hv5 h.1, hb5 h.2⟩⟩
      | some e' =>
        simp only [Option.getD_some]
        obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := tryFuseLet_preserves_w htr
        exact ⟨
          fun h => by simp only [noPolyCalls, Bool.and_eq_true] at h; exact hp1 (by simp [noPolyCalls, hv1 h.1, hb1 h.2]),
          fun h => by simp only [noUserCalls, Bool.and_eq_true] at h; exact hp2 (by simp [noUserCalls, hv2 h.1, hb2 h.2]),
          fun h => by simp only [noTakesU32Args, Bool.and_eq_true] at h; exact hp3 (by simp [noTakesU32Args, hv3 h.1, hb3 h.2]),
          fun h => by simp only [noMatchTakesU32Args, Bool.and_eq_true] at h; exact hp4 (by simp [noMatchTakesU32Args, hv4 h.1, hb4 h.2]),
          fun h => by simp only [peepholeArgsClean, Bool.and_eq_true] at h; exact hp5 (by simp [peepholeArgsClean, hv5 h.1, hb5 h.2])⟩
    | literal _ | wildcard | tuple _ | array _ | construct _ _ _
    | global _ _ | load _ | orElse _ _ _ | «repeat» _ _ | record _ _ | constructAs _ _ _ _ =>
      obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := fuseExpr_preserves_split (Peephole.envRemove (Peephole.patBoundNames _) env) b
      exact ⟨
        fun h => by simp only [Peephole.fuseExpr, noPolyCalls, Bool.and_eq_true] at h ⊢; exact ⟨hv1 h.1, hb1 h.2⟩,
        fun h => by simp only [Peephole.fuseExpr, noUserCalls, Bool.and_eq_true] at h ⊢; exact ⟨hv2 h.1, hb2 h.2⟩,
        fun h => by simp only [Peephole.fuseExpr, noTakesU32Args, Bool.and_eq_true] at h ⊢; exact ⟨hv3 h.1, hb3 h.2⟩,
        fun h => by simp only [Peephole.fuseExpr, noMatchTakesU32Args, Bool.and_eq_true] at h ⊢; exact ⟨hv4 h.1, hb4 h.2⟩,
        fun h => by simp only [Peephole.fuseExpr, peepholeArgsClean, Bool.and_eq_true] at h ⊢; exact ⟨hv5 h.1, hb5 h.2⟩⟩
  | .matchValue s arms => by
    obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := fuseExpr_preserves_split env s
    obtain ⟨ha1, ha2, ha3, ha5⟩ := fuseArms_preserves_split env arms
    exact ⟨
      fun h => by simp only [Peephole.fuseExpr, noPolyCalls, Bool.and_eq_true] at h ⊢; exact ⟨hs1 h.1, ha1 h.2⟩,
      fun h => by simp only [Peephole.fuseExpr, noUserCalls, Bool.and_eq_true] at h ⊢; exact ⟨hs2 h.1, ha2 h.2⟩,
      fun h => by simp only [Peephole.fuseExpr, noTakesU32Args, Bool.and_eq_true] at h ⊢; exact ⟨hs3 h.1, ha3 h.2⟩,
      fun h => by simp only [Peephole.fuseExpr, noMatchTakesU32Args, Bool.and_eq_true] at h ⊢; exact ⟨hs4 h.1, ha3 h.2⟩,
      fun h => by simp only [Peephole.fuseExpr, peepholeArgsClean, Bool.and_eq_true] at h ⊢; exact ⟨hs5 h.1, ha5 h.2⟩⟩

theorem fuseList_preserves_split (env : Peephole.ConstEnv) :
    ∀ (xs : List Lower.Expr),
      (noPolyCallsList xs = true → noPolyCallsList (Peephole.fuseList env xs) = true) ∧
      (noUserCallsList isUserOrJpName xs = true → noUserCallsList isUserOrJpName (Peephole.fuseList env xs) = true) ∧
      (noTakesU32ArgsList xs = true → noTakesU32ArgsList (Peephole.fuseList env xs) = true) ∧
      (noMatchTakesU32ArgsList xs = true → noMatchTakesU32ArgsList (Peephole.fuseList env xs) = true) ∧
      (peepholeArgsCleanList isUserOrJpName xs = true →
        peepholeArgsCleanList isUserOrJpName (Peephole.fuseList env xs) = true)
  | [] => ⟨id, id, id, id, id⟩
  | x :: xs => by
    obtain ⟨hx1, hx2, hx3, hx4, hx5⟩ := fuseExpr_preserves_split env x
    obtain ⟨ht1, ht2, ht3, ht4, ht5⟩ := fuseList_preserves_split env xs
    exact ⟨
      fun h => by simp only [Peephole.fuseList, noPolyCallsList, Bool.and_eq_true] at h ⊢; exact ⟨hx1 h.1, ht1 h.2⟩,
      fun h => by simp only [Peephole.fuseList, noUserCallsList, Bool.and_eq_true] at h ⊢; exact ⟨hx2 h.1, ht2 h.2⟩,
      fun h => by simp only [Peephole.fuseList, noTakesU32ArgsList, Bool.and_eq_true] at h ⊢; exact ⟨hx3 h.1, ht3 h.2⟩,
      fun h => by simp only [Peephole.fuseList, noMatchTakesU32ArgsList, Bool.and_eq_true] at h ⊢; exact ⟨hx4 h.1, ht4 h.2⟩,
      fun h => by simp only [Peephole.fuseList, peepholeArgsCleanList, Bool.and_eq_true] at h ⊢; exact ⟨hx5 h.1, ht5 h.2⟩⟩

theorem fuseArms_preserves_split (env : Peephole.ConstEnv) :
    ∀ (arms : List (Lower.Pat × Lower.Expr)),
      (noPolyCallsArms arms = true → noPolyCallsArms (Peephole.fuseArms env arms) = true) ∧
      (noUserCallsArms isUserOrJpName arms = true → noUserCallsArms isUserOrJpName (Peephole.fuseArms env arms) = true) ∧
      (noTakesU32ArgsArms arms = true → noTakesU32ArgsArms (Peephole.fuseArms env arms) = true) ∧
      (peepholeArgsCleanArms isUserOrJpName arms = true →
        peepholeArgsCleanArms isUserOrJpName (Peephole.fuseArms env arms) = true)
  | [] => ⟨id, id, id, id⟩
  | (p, b) :: rest => by
    obtain ⟨hb1, hb2, hb3, _, hb5⟩ := fuseExpr_preserves_split (Peephole.envRemove (Peephole.patBoundNames p) env) b
    obtain ⟨hr1, hr2, hr3, hr5⟩ := fuseArms_preserves_split env rest
    exact ⟨
      fun h => by simp only [Peephole.fuseArms, noPolyCallsArms, Bool.and_eq_true] at h ⊢; exact ⟨hb1 h.1, hr1 h.2⟩,
      fun h => by simp only [Peephole.fuseArms, noUserCallsArms, Bool.and_eq_true] at h ⊢; exact ⟨hb2 h.1, hr2 h.2⟩,
      fun h => by simp only [Peephole.fuseArms, noTakesU32ArgsArms, Bool.and_eq_true] at h ⊢; exact ⟨hb3 h.1, hr3 h.2⟩,
      fun h => by simp only [Peephole.fuseArms, peepholeArgsCleanArms, Bool.and_eq_true] at h ⊢; exact ⟨hb5 h.1, hr5 h.2⟩⟩

end

/-! ### Phase 2 (`lowerByteShifts`) Exact-User-Depth Backward Simulation (`EvalExprSplit`) -/

omit [DecidableEq F] in
private theorem qualifyExprF_letBind (x : String) (v b : Lower.Expr) :
    qualifyExprF F (.letValue (.bind x) v b) =
      .letValue (.bind x) (qualifyExprF F v) (qualifyExprF F b) := by
  simp [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]

private theorem allLitsLt_byteShuffleE_w {bnd : Nat} (hbnd : 1 ≤ bnd)
    {x : Lower.Expr} {slots : List (Option Nat)} (hx : Peephole.allLitsLt bnd x = true) :
    Peephole.allLitsLt bnd (Peephole.byteShuffleE x slots) = true := by
  have hslots : ∀ l : List (Option Nat), Peephole.allLitsLtList bnd (l.map fun
      | some idx => .index (vE "__peep_b") idx
      | none => vE "__peep_z") = true := by
    intro l; induction l with
    | nil => rfl
    | cons o tl ih => cases o <;> simp only [List.map_cons, Peephole.allLitsLtList, Peephole.allLitsLt, ih, Bool.and_true] <;> rfl
  have hz : decide (0 < bnd) = true := decide_eq_true (by omega)
  simp only [Peephole.byteShuffleE, letE, callE, litE, Peephole.allLitsLt, Peephole.allLitsLtList,
    hx, hz, Bool.and_true, Bool.true_and]
  exact hslots slots

private theorem literalsBounded_byteShuffleE_w {x : Lower.Expr} {slots : List (Option Nat)}
    (hx : Peephole.literalsBounded x = true) :
    Peephole.literalsBounded (Peephole.byteShuffleE x slots) = true := by
  have hslots : ∀ l : List (Option Nat), Peephole.literalsBoundedList (l.map fun
      | some idx => .index (vE "__peep_b") idx
      | none => vE "__peep_z") = true := by
    intro l; induction l with
    | nil => rfl
    | cons o tl ih => cases o <;> simp only [List.map_cons, Peephole.literalsBoundedList, Peephole.literalsBounded, ih, Bool.and_true] <;> rfl
  simp only [Peephole.byteShuffleE, letE, callE, litE, Peephole.literalsBounded, Peephole.literalsBoundedList,
    hx, Bool.and_true, Bool.true_and]
  exact hslots slots

private theorem allLitsLt_tryLowerByteShift_w {bnd : Nat} (hbnd : 1 ≤ bnd)
    {env : Peephole.ConstEnv} {nm : String} {ts : Option (List Lower.Ty)} {xs : List Lower.Expr} {e' : Lower.Expr}
    (h : Peephole.tryLowerByteShift env nm ts xs = some e') (hl : Peephole.allLitsLtList bnd xs = true) :
    Peephole.allLitsLt bnd e' = true := by
  unfold Peephole.tryLowerByteShift at h; split at h
  · next x c =>
    simp only [Peephole.allLitsLtList, Bool.and_eq_true, Bool.and_true] at hl
    split at h
    · cases hc : Peephole.extractU32Const? env c with
      | none => simp [hc] at h
      | some k =>
        rw [hc] at h; simp only [Option.bind_some, Peephole.byteShrE] at h
        split at h <;> simp at h <;> subst h
        · exact hl.1
        · exact allLitsLt_byteShuffleE_w hbnd hl.1
        · exact allLitsLt_byteShuffleE_w hbnd hl.1
        · exact allLitsLt_byteShuffleE_w hbnd hl.1
    · split at h
      · cases hc : Peephole.extractU32Const? env c with
        | none => simp [hc] at h
        | some k =>
          rw [hc] at h; simp only [Option.bind_some, Peephole.byteShlE] at h
          split at h <;> simp at h <;> subst h
          · exact hl.1
          · exact allLitsLt_byteShuffleE_w hbnd hl.1
          · exact allLitsLt_byteShuffleE_w hbnd hl.1
          · exact allLitsLt_byteShuffleE_w hbnd hl.1
      · cases h
  · cases h

private theorem literalsBounded_tryLowerByteShift_w
    {env : Peephole.ConstEnv} {nm : String} {ts : Option (List Lower.Ty)} {xs : List Lower.Expr} {e' : Lower.Expr}
    (h : Peephole.tryLowerByteShift env nm ts xs = some e') (hl : Peephole.literalsBoundedList xs = true) :
    Peephole.literalsBounded e' = true := by
  unfold Peephole.tryLowerByteShift at h; split at h
  · next x c =>
    simp only [Peephole.literalsBoundedList, Bool.and_eq_true, Bool.and_true] at hl
    split at h
    · cases hc : Peephole.extractU32Const? env c with
      | none => simp [hc] at h
      | some k =>
        rw [hc] at h; simp only [Option.bind_some, Peephole.byteShrE] at h
        split at h <;> simp at h <;> subst h
        · exact hl.1
        · exact literalsBounded_byteShuffleE_w hl.1
        · exact literalsBounded_byteShuffleE_w hl.1
        · exact literalsBounded_byteShuffleE_w hl.1
    · split at h
      · cases hc : Peephole.extractU32Const? env c with
        | none => simp [hc] at h
        | some k =>
          rw [hc] at h; simp only [Option.bind_some, Peephole.byteShlE] at h
          split at h <;> simp at h <;> subst h
          · exact hl.1
          · exact literalsBounded_byteShuffleE_w hl.1
          · exact literalsBounded_byteShuffleE_w hl.1
          · exact literalsBounded_byteShuffleE_w hl.1
      · cases h
  · cases h

mutual

private theorem allLitsLt_lowerByteShifts_w {bnd : Nat} (hbnd : 1 ≤ bnd) (env : Peephole.ConstEnv) :
    ∀ {e : Lower.Expr}, Peephole.allLitsLt bnd e = true →
      Peephole.allLitsLt bnd (Peephole.lowerByteShifts env e) = true
  | .literal _, h | .var _, h | .global .., h => h
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h =>
    allLitsLtList_lowerByteShifts_w hbnd env h
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h | .project x _, h
  | .store x, h | .load x, h | .hint _ x _, h | .neg x, h | .control _ x, h =>
    allLitsLt_lowerByteShifts_w hbnd env (e := x) h
  | .binary _ l r, h => by
    simp only [Peephole.allLitsLt, Bool.and_eq_true] at h
    simp [Peephole.lowerByteShifts, Peephole.allLitsLt,
      allLitsLt_lowerByteShifts_w hbnd env h.1, allLitsLt_lowerByteShifts_w hbnd env h.2]
  | .call nm ts xs, h => by
    simp only [Peephole.lowerByteShifts]
    have hxs := allLitsLtList_lowerByteShifts_w hbnd env h
    cases htr : Peephole.tryLowerByteShift env nm ts (Peephole.lowerByteShiftsList env xs) with
    | some e' => simp only [Option.getD_some]; exact allLitsLt_tryLowerByteShift_w hbnd htr hxs
    | none => simp [Peephole.allLitsLt, hxs]
  | .letValue p v b, h => by
    simp only [Peephole.allLitsLt, Bool.and_eq_true] at h
    have hv := allLitsLt_lowerByteShifts_w hbnd env h.1
    cases p with
    | bind _ | literal _ | wildcard | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp [Peephole.lowerByteShifts, Peephole.allLitsLt, hv, allLitsLt_lowerByteShifts_w hbnd _ h.2]
  | .matchValue s arms, h => by
    simp only [Peephole.allLitsLt, Bool.and_eq_true] at h
    simp [Peephole.lowerByteShifts, Peephole.allLitsLt,
      allLitsLt_lowerByteShifts_w hbnd env h.1, allLitsLtArms_lowerByteShifts_w hbnd env h.2]

private theorem allLitsLtList_lowerByteShifts_w {bnd : Nat} (hbnd : 1 ≤ bnd) (env : Peephole.ConstEnv) :
    ∀ {xs : List Lower.Expr}, Peephole.allLitsLtList bnd xs = true →
      Peephole.allLitsLtList bnd (Peephole.lowerByteShiftsList env xs) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [Peephole.allLitsLtList, Bool.and_eq_true] at h
    simp [Peephole.lowerByteShiftsList, Peephole.allLitsLtList,
      allLitsLt_lowerByteShifts_w hbnd env h.1, allLitsLtList_lowerByteShifts_w hbnd env h.2]

private theorem allLitsLtArms_lowerByteShifts_w {bnd : Nat} (hbnd : 1 ≤ bnd) (env : Peephole.ConstEnv) :
    ∀ {arms : List (Lower.Pat × Lower.Expr)}, Peephole.allLitsLtArms bnd arms = true →
      Peephole.allLitsLtArms bnd (Peephole.lowerByteShiftsArms env arms) = true
  | [], _ => rfl
  | (p, b) :: rest, h => by
    simp only [Peephole.allLitsLtArms, Bool.and_eq_true] at h
    simp [Peephole.lowerByteShiftsArms, Peephole.allLitsLtArms,
      allLitsLt_lowerByteShifts_w hbnd (Peephole.envRemove (Peephole.patBoundNames p) env) h.1,
      allLitsLtArms_lowerByteShifts_w hbnd env h.2]

end

mutual

private theorem literalsBounded_lowerByteShifts_w (env : Peephole.ConstEnv) :
    ∀ {e : Lower.Expr}, Peephole.literalsBounded e = true →
      Peephole.literalsBounded (Peephole.lowerByteShifts env e) = true
  | .literal _, h | .var _, h | .global .., h => h
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h =>
    literalsBoundedList_lowerByteShifts_w env h
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h | .project x _, h
  | .store x, h | .load x, h | .hint _ x _, h | .neg x, h | .control _ x, h =>
    literalsBounded_lowerByteShifts_w env (e := x) h
  | .binary _ l r, h => by
    simp only [Peephole.literalsBounded, Bool.and_eq_true] at h
    simp [Peephole.lowerByteShifts, Peephole.literalsBounded,
      literalsBounded_lowerByteShifts_w env h.1, literalsBounded_lowerByteShifts_w env h.2]
  | .call nm ts xs, h => by
    simp only [Peephole.lowerByteShifts]
    have hxs := literalsBoundedList_lowerByteShifts_w env (Peephole.literalsBounded_call_args h)
    cases htr : Peephole.tryLowerByteShift env nm ts (Peephole.lowerByteShiftsList env xs) with
    | some e' => simp only [Option.getD_some]; exact literalsBounded_tryLowerByteShift_w htr hxs
    | none =>
      simp only [Option.getD_none]
      cases ts with
      | none => exact hxs
      | some l =>
        cases l with
        | cons _ _ => exact hxs
        | nil =>
          cases xs with
          | nil => rfl
          | cons x rest =>
            cases rest with
            | cons _ _ => exact hxs
            | nil =>
              simp only [Peephole.lowerByteShiftsList, Peephole.literalsBoundedList, Bool.and_true] at hxs
              simp only [Peephole.lowerByteShiftsList, Peephole.literalsBounded] at h ⊢
              cases hof : (nm == "u32_of_field" || nm == "Prog::u32_of_field") with
              | true =>
                simp only [hof, ↓reduceIte, Bool.and_eq_true] at h ⊢
                exact ⟨allLitsLt_lowerByteShifts_w (by unfold natLimit; omega) env h.1, hxs⟩
              | false =>
                simp only [hof, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases hff : (nm == "UInt32::from_field") with
                | true =>
                  simp only [hff, ↓reduceIte, Bool.and_eq_true] at h ⊢
                  exact ⟨allLitsLt_lowerByteShifts_w (by unfold U32.base; omega) env h.1, hxs⟩
                | false =>
                  simp only [hff, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  exact hxs
  | .letValue p v b, h => by
    simp only [Peephole.literalsBounded, Bool.and_eq_true] at h
    have hv := literalsBounded_lowerByteShifts_w env h.1
    cases p with
    | bind _ | literal _ | wildcard | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp [Peephole.lowerByteShifts, Peephole.literalsBounded, hv, literalsBounded_lowerByteShifts_w _ h.2]
  | .matchValue s arms, h => by
    simp only [Peephole.literalsBounded, Bool.and_eq_true] at h
    simp [Peephole.lowerByteShifts, Peephole.literalsBounded,
      literalsBounded_lowerByteShifts_w env h.1, literalsBoundedArms_lowerByteShifts_w env h.2]

private theorem literalsBoundedList_lowerByteShifts_w (env : Peephole.ConstEnv) :
    ∀ {xs : List Lower.Expr}, Peephole.literalsBoundedList xs = true →
      Peephole.literalsBoundedList (Peephole.lowerByteShiftsList env xs) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [Peephole.literalsBoundedList, Bool.and_eq_true] at h
    simp [Peephole.lowerByteShiftsList, Peephole.literalsBoundedList,
      literalsBounded_lowerByteShifts_w env h.1, literalsBoundedList_lowerByteShifts_w env h.2]

private theorem literalsBoundedArms_lowerByteShifts_w (env : Peephole.ConstEnv) :
    ∀ {arms : List (Lower.Pat × Lower.Expr)}, Peephole.literalsBoundedArms arms = true →
      Peephole.literalsBoundedArms (Peephole.lowerByteShiftsArms env arms) = true
  | [], _ => rfl
  | (p, b) :: rest, h => by
    simp only [Peephole.literalsBoundedArms, Bool.and_eq_true] at h
    simp [Peephole.lowerByteShiftsArms, Peephole.literalsBoundedArms,
      literalsBounded_lowerByteShifts_w (Peephole.envRemove (Peephole.patBoundNames p) env) h.1,
      literalsBoundedArms_lowerByteShifts_w env h.2]

end

private theorem tryLowerByteShift_takesU32Args {env : Peephole.ConstEnv} {nm : String}
    {ts : Option (List Lower.Ty)} {xs : List Lower.Expr} {e' : Lower.Expr}
    (h : Peephole.tryLowerByteShift env nm ts xs = some e') :
    Peephole.takesU32Args nm = true := by
  unfold Peephole.tryLowerByteShift at h
  split at h
  · split at h
    · next hshr =>
      simp only [Peephole.isShrName, Bool.or_eq_true, beq_iff_eq] at hshr
      rcases hshr with rfl | rfl <;> rfl
    · split at h
      · next hshl =>
        simp only [Peephole.isShlName, Bool.or_eq_true, beq_iff_eq] at hshl
        rcases hshl with rfl | rfl <;> rfl
      · cases h
  · cases h

mutual

/-- Phase 2 (`Peephole.lowerByteShifts`) backward simulation preserving exact user-call depth `u`:
invokes `Peephole.evalExprN_of_lowerByteShifts` directly as a black box on every active
byte-shift rewrite! -/
theorem evalExprSplit_of_lowerByteShifts {world : World F} {dU32 u : Nat}
    (C : Peephole.PeepholeContracts world dU32) :
    ∀ {env : Peephole.ConstEnv} {e : Lower.Expr} {locals : Environment F Nat}
      {h h' : Heap F} {r : SourceValue F},
      Peephole.isSimpleExpr e = true →
      Peephole.literalsBounded e = true →
      noPolyCalls e = true →
      peepholeArgsClean isUserOrJpName e = true →
      Peephole.ConstEnvOk env locals →
      U32ExprSafeSplit world isUserOrJpName u e locals h →
      EvalExprSplit world isUserOrJpName u locals
        (qualifyExprF F (Peephole.lowerByteShifts env e)) h r h' →
      EvalExprSplit world isUserOrJpName u locals (qualifyExprF F e) h r h'
  | _, .control .., _, _, _, _, hs, _, _, _, _, _, _
  | _, .global .., _, _, _, _, hs, _, _, _, _, _, _ => by simp [Peephole.isSimpleExpr] at hs
  | _, .literal _, _, _, _, _, _, _, _, _, _, _, ev => ev
  | _, .var _, _, _, _, _, _, _, _, _, _, _, ev => ev
  | _, .tuple xs, _, _, _, _, hs, hl, hpo, hc, hce, hsafe, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | tuple items => exact .tuple (evalArgsSplit_of_lowerByteShiftsList C hs hl hpo hc hce hsafe items)
  | _, .array xs, _, _, _, _, hs, hl, hpo, hc, hce, hsafe, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | array items => exact .array (evalArgsSplit_of_lowerByteShiftsList C hs hl hpo hc hce hsafe items)
  | _, .construct _ _ _ xs, _, _, _, _, hs, hl, hpo, hc, hce, hsafe, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | construct items => exact .construct (evalArgsSplit_of_lowerByteShiftsList C hs hl hpo hc hce hsafe items)
  | _, .constructAs _ _ _ xs, _, _, _, _, hs, hl, hpo, hc, hce, hsafe, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | constructAs items => exact .constructAs (evalArgsSplit_of_lowerByteShiftsList C hs hl hpo hc hce hsafe items)
  | _, .record _ xs, _, _, _, _, hs, hl, hpo, hc, hce, hsafe, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | record items => exact .record (evalArgsSplit_of_lowerByteShiftsList C hs hl hpo hc hce hsafe items)
  | _, .update _ xs, _, _, _, _, hs, hl, hpo, hc, hce, hsafe, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | update items up => exact .update (evalArgsSplit_of_lowerByteShiftsList C hs hl hpo hc hce hsafe items) up
  | _, .builtin _ xs, _, _, _, _, hs, hl, hpo, hc, hce, hsafe, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | builtin items a => exact .builtin (evalArgsSplit_of_lowerByteShiftsList C hs hl hpo hc hce hsafe items) a
  | _, .repeat x _, _, _, _, _, hs, hl, hpo, hc, hce, hsafe, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item => exact .«repeat» (evalExprSplit_of_lowerByteShifts C hs hl hpo hc hce hsafe item)
  | _, .index x _, _, _, _, _, hs, hl, hpo, hc, hce, hsafe, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item p => exact .index (evalExprSplit_of_lowerByteShifts C hs hl hpo hc hce hsafe item) p
  | _, .slice x _ _, _, _, _, _, hs, hl, hpo, hc, hce, hsafe, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item s => exact .slice (evalExprSplit_of_lowerByteShifts C hs hl hpo hc hce hsafe item) s
  | _, .member x _, _, _, _, _, hs, hl, hpo, hc, hce, hsafe, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item p => exact .member (evalExprSplit_of_lowerByteShifts C hs hl hpo hc hce hsafe item) p
  | _, .project x _, _, _, _, _, hs, hl, hpo, hc, hce, hsafe, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item p => exact .project (evalExprSplit_of_lowerByteShifts C hs hl hpo hc hce hsafe item) p
  | _, .store x, _, _, _, _, hs, hl, hpo, hc, hce, hsafe, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item => exact .store (evalExprSplit_of_lowerByteShifts C hs hl hpo hc hce hsafe item)
  | _, .load x, _, _, _, _, hs, hl, hpo, hc, hce, hsafe, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item l => exact .load (evalExprSplit_of_lowerByteShifts C hs hl hpo hc hce hsafe item) l
  | _, .hint _ x _, _, _, _, _, hs, hl, hpo, hc, hce, hsafe, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item t => exact .hint (evalExprSplit_of_lowerByteShifts C hs hl hpo hc hce hsafe item) t
  | _, .neg x, _, _, _, _, hs, hl, hpo, hc, hce, hsafe, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item o => exact .neg (evalExprSplit_of_lowerByteShifts C hs hl hpo hc hce hsafe item) o
  | _, .binary _ l r, _, _, _, _, hs, hl, hpo, hc, hce, hsafe, ev => by
    simp only [Peephole.isSimpleExpr, Peephole.literalsBounded, noPolyCalls, peepholeArgsClean,
      Bool.and_eq_true] at hs hl hpo hc
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary evL' evR' op =>
      have evL := evalExprSplit_of_lowerByteShifts C hs.1 hl.1 hpo.1 hc.1 hce hsafe.1 evL'
      have evR := evalExprSplit_of_lowerByteShifts C hs.2 hl.2 hpo.2 hc.2 hce (hsafe.2 _ _ evL) evR'
      exact .binary evL evR op
  | env, .call nm ts xs, _, _, _, _, hs, hl, hpo, hc, hce, hsafe, ev => by
    simp only [peepholeArgsClean, noPolyCalls, Bool.and_eq_true] at hc hpo
    have htrSplit : Peephole.tryLowerByteShift env nm ts (Peephole.lowerByteShiftsList env xs) = none ∨
        ∃ e', Peephole.tryLowerByteShift env nm ts (Peephole.lowerByteShiftsList env xs) = some e' := by
      cases h : Peephole.tryLowerByteShift env nm ts (Peephole.lowerByteShiftsList env xs) with
      | none => exact Or.inl rfl
      | some e' => exact Or.inr ⟨e', rfl⟩
    rcases htrSplit with hnone | ⟨e', hsome⟩
    · simp only [Peephole.lowerByteShifts, hnone, Option.getD_none,
        qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      rw [map_qualifyExprF] at ev ⊢
      cases ev with
      | callUser hlt husr items cal =>
        exact .callUser hlt husr
          (evalArgsSplit_of_lowerByteShiftsList C hs (Peephole.literalsBounded_call_args hl)
            hpo.2 hc.2 hce hsafe.1 items) cal
      | callOther hnot items cal =>
        exact .callOther hnot
          (evalArgsSplit_of_lowerByteShiftsList C hs (Peephole.literalsBounded_call_args hl)
            hpo.2 hc.2 hce hsafe.1 items) cal
    · -- Active byte-shift rewrite! `nm` is `u32_shr`/`u32_shl`, so `noUserCalls ∧ noMatchTakesU32Args`
      -- holds on the entire `.call nm ts xs`; invoke `Peephole.evalExprN_of_lowerByteShifts` as a black box!
      have ht := tryLowerByteShift_takesU32Args hsome
      have hNotU := isUserOrJpName_false_of_takesU32Args ht
      have hCleanArgs := hc.1
      simp only [ht, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hCleanArgs
      have hPlain : isPlainExpr (.call nm ts xs) = true := Peephole.isPlainExpr_of_isSimpleExpr hs
      have hNoU : noUserCalls isUserOrJpName (.call nm ts xs) = true := by
        simp [noUserCalls, hNotU, hCleanArgs.1]
      have hNoM : noMatchTakesU32Args (.call nm ts xs) = true := hCleanArgs.2
      have hPoly : noPolyCalls (.call nm ts xs) = true := by simp [noPolyCalls, hpo.1, hpo.2]
      have hSafeP : Peephole.U32ExprSafe world (.call nm ts xs) _ _ :=
        u32ExprSafeSplit_to_peephole hPlain hNoU hPoly hNoM hsafe
      obtain ⟨d0, evN⟩ := ev.toEvalExprN
      obtain ⟨_, _, evOrigN⟩ := Peephole.evalExprN_of_lowerByteShifts C hs hl hce hSafeP evN
      exact EvalExprSplit.ofNoUserCalls u hPlain hNoU hPoly evOrigN
  | env, .letValue p v b, locals, _, _, _, hs, hl, hpo, hc, hce, hsafe, ev => by
    simp only [Peephole.isSimpleExpr, Peephole.literalsBounded, noPolyCalls, peepholeArgsClean,
      Bool.and_eq_true] at hs hl hpo hc
    cases p with
    | bind nm =>
      simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, qualifyPat,
        Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev ⊢
      obtain ⟨vv, hm, evV', evB'⟩ := evalExprSplit_let_bind_inv ev
      have evV := evalExprSplit_of_lowerByteShifts C hs.1.2 hl.1 hpo.1 hc.1 hce hsafe.1 evV'
      have hsafeB := hsafe.2 vv hm [(nm, vv)] evV
        (by simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith])
      have hce' : Peephole.ConstEnvOk
          (match Peephole.extractU32Const? env (Peephole.lowerByteShifts env v) with
            | some k => (nm, k) :: Peephole.envRemove [nm] env
            | none => Peephole.envRemove [nm] env) ((nm, vv) :: locals) := by
        cases hex : Peephole.extractU32Const? env (Peephole.lowerByteShifts env v) with
        | none => exact constEnvOk_append_remove_w (bs := [(nm, vv)]) hce rfl
        | some k =>
          obtain ⟨dV, evVN'⟩ := evV'.toEvalExprN
          obtain ⟨hval, _⟩ := Peephole.evalExprN_extractU32Const?_sound C hex
            (literalsBounded_lowerByteShifts_w env hl.1) hce evVN'
          exact constEnvOk_cons_some_w hce hval
      have evB := evalExprSplit_of_lowerByteShifts C hs.2 hl.2 hpo.2 hc.2 hce' hsafeB evB'
      exact .letValue (bindings := [(nm, vv)]) evV (by simp [World.matchPattern, matchPatternWith]) evB
    | literal _ | wildcard | tuple _ | array _ | construct _ _ _ =>
      simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      cases ev with
      | letValue evV' hmp evB' =>
        have evV := evalExprSplit_of_lowerByteShifts C hs.1.2 hl.1 hpo.1 hc.1 hce hsafe.1 evV'
        have hnames := tb_matchPattern_names_of_simple (isSimplePat_iff_peephole.symm ▸ hs.1.1) hmp
        have hce' := constEnvOk_append_remove_w hce hnames
        have evB := evalExprSplit_of_lowerByteShifts C hs.2 hl.2 hpo.2 hc.2 hce' (hsafe.2 _ _ _ evV hmp) evB'
        exact .letValue evV hmp evB
    | global _ _ | load _ | orElse _ _ _ | «repeat» _ _ | record _ _ | constructAs _ _ _ _ =>
      simp [Peephole.isSimplePat] at hs
  | env, .matchValue s arms, _, _, _, _, hs, hl, hpo, hc, hce, hsafe, ev => by
    simp only [Peephole.isSimpleExpr, Peephole.literalsBounded, noPolyCalls, peepholeArgsClean,
      Bool.and_eq_true] at hs hl hpo hc
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | matchValue evS' hsel evB' =>
      have evS := evalExprSplit_of_lowerByteShifts C hs.1 hl.1 hpo.1 hc.1 hce hsafe.1 evS'
      have hselMap :
          ∀ (as : List (Lower.Pat × Lower.Expr)) (v : SourceValue F) (hm : Heap F)
            (bs : Environment F Nat) (bodyF : Aiur.Generic.Expr F) (loc : Environment F Nat),
            U32ArmsSafeSplit world isUserOrJpName u as loc hm v →
            SourceSemantics.selectArm world [] hm v
              ((Peephole.lowerByteShiftsArms env as).map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
              .ok (some (bs, bodyF)) →
            ∃ p b, (p, b) ∈ as ∧
              bodyF = qualifyExprF F (Peephole.lowerByteShifts (Peephole.envRemove (Peephole.patBoundNames p) env) b) ∧
              world.matchPattern [] hm (qualifyPatF F p) v = .ok (some bs) ∧
              U32ExprSafeSplit world isUserOrJpName u b (bs ++ loc) hm ∧
              SourceSemantics.selectArm world [] hm v
                (as.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
                .ok (some (bs, qualifyExprF F b)) := by
        intro as v hm bs bodyF loc hsafeA hsel0
        induction as with
        | nil => simp [Peephole.lowerByteShiftsArms, SourceSemantics.selectArm, pure, Except.pure] at hsel0
        | cons hd tl ih =>
          rcases hd with ⟨p, b⟩
          simp only [Peephole.lowerByteShiftsArms, List.map_cons, SourceSemantics.selectArm,
            bind, Except.bind] at hsel0 ⊢
          cases hmp : world.matchPattern [] hm (qualifyPatF F p) v with
          | error _ => simp [hmp] at hsel0
          | ok o =>
            cases o with
            | some bs' =>
              simp only [hmp, pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel0 ⊢
              obtain ⟨rfl, rfl⟩ := hsel0
              exact ⟨p, b, List.mem_cons_self, rfl, hmp, hsafeA.1 _ hmp, rfl, rfl⟩
            | none =>
              simp only [hmp] at hsel0 ⊢
              obtain ⟨p', b', hm', hbf, hmp', hsf', hs'⟩ := ih (hsafeA.2 hmp) hsel0
              exact ⟨p', b', List.mem_cons_of_mem _ hm', hbf, hmp', hsf', hs'⟩
      have hsel0 := hsel; rw [map_qualifyArmsF] at hsel0
      obtain ⟨p, b, hmem, rfl, hmp, hsafeB, hselOrig⟩ := hselMap arms _ _ _ _ _ (hsafe.2 _ _ evS) hsel0
      have hpa := (Peephole.isSimpleExprArms_iff.mp hs.2) (p, b) hmem
      have hlbA := (Peephole.literalsBoundedArms_iff.mp hl.2) (p, b) hmem
      have hpoA := (noPolyCallsArms_iff.mp hpo.2) (p, b) hmem
      have hcA := (peepholeArgsCleanArms_iff.mp hc.2) (p, b) hmem
      have hnames := tb_matchPattern_names_of_simple (isSimplePat_iff_peephole.symm ▸ hpa.1) hmp
      have evB := evalExprSplit_of_lowerByteShifts C hpa.2 hlbA hpoA hcA
        (constEnvOk_append_remove_w hce hnames) hsafeB evB'
      exact .matchValue evS (by rw [map_qualifyArmsF]; exact hselOrig) evB
termination_by _ e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hmem; simp only [Prod.mk.sizeOf_spec] at this; omega)

theorem evalArgsSplit_of_lowerByteShiftsList {world : World F} {dU32 u : Nat}
    (C : Peephole.PeepholeContracts world dU32) :
    ∀ {env : Peephole.ConstEnv} {xs : List Lower.Expr} {locals : Environment F Nat}
      {h h' : Heap F} {ws : List (SourceValue F)},
      Peephole.isSimpleExprList xs = true →
      Peephole.literalsBoundedList xs = true →
      noPolyCallsList xs = true →
      peepholeArgsCleanList isUserOrJpName xs = true →
      Peephole.ConstEnvOk env locals →
      U32ArgsSafeSplit world isUserOrJpName u xs locals h →
      EvalArgsSplit world isUserOrJpName u locals
        ((Peephole.lowerByteShiftsList env xs).map (qualifyExprF F)) h ws h' →
      EvalArgsSplit world isUserOrJpName u locals (xs.map (qualifyExprF F)) h ws h'
  | _, [], _, _, _, _, _, _, _, _, _, _, ev => by cases ev; exact .nil
  | _, a :: tl, _, _, _, _, hs, hl, hpo, hc, hce, hsafe, ev => by
    simp only [Peephole.isSimpleExprList, Peephole.literalsBoundedList, noPolyCallsList,
      peepholeArgsCleanList, Bool.and_eq_true] at hs hl hpo hc
    simp only [Peephole.lowerByteShiftsList, List.map_cons] at ev
    cases ev with
    | cons hd rest =>
      have evA := evalExprSplit_of_lowerByteShifts C hs.1 hl.1 hpo.1 hc.1 hce hsafe.1 hd
      exact .cons evA (evalArgsSplit_of_lowerByteShiftsList C hs.2 hl.2 hpo.2 hc.2 hce (hsafe.2 _ _ evA) rest)
termination_by _ xs => sizeOf xs

end

/-! ### Phase 1 (`fuseExpr`) Exact-User-Depth Backward Simulation (`EvalExprSplit`) -/

private theorem nat_lor_comm_w (a b : Nat) : a ||| b = b ||| a := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]

private theorem qualifyName_of_isShrName_w {nm : String} (h : Peephole.isShrName nm = true) :
    qualifyName nm = qualified "u32_shr" := by
  simp only [Peephole.isShrName, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl <;> rfl

private theorem qualifyName_of_isShlName_w {nm : String} (h : Peephole.isShlName nm = true) :
    qualifyName nm = qualified "u32_shl" := by
  simp only [Peephole.isShlName, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl <;> rfl

/-- Constructive shift builder in `EvalExprN` (exact mirror of `Peephole.evalExprN_shift_mk`
using `Peephole.evalExprN_extractU32Const?_mk` and `PeepholeContracts`). -/
private theorem evalExprN_shift_mk_w {world : World F} {dU32 d : Nat}
    (C : Peephole.PeepholeContracts world dU32) {env : Peephole.ConstEnv}
    {locals : Environment F Nat} {e x : Lower.Expr} {isRight : Bool} {k : Nat}
    {h : Heap F} {vx : SourceValue F}
    (hsh : Peephole.matchShiftConst env e = some (isRight, x, k))
    (hlb : Peephole.literalsBounded e = true)
    (hsafe : Peephole.U32ExprSafe world e locals h)
    (hce : Peephole.ConstEnvOk env locals)
    (evX : EvalExprN world d [] locals (qualifyExprF F x) h vx h) :
    ∃ nx vres d', isU32Val nx vx ∧
      EvalExprN world d' [] locals (qualifyExprF F e) h vres h ∧
      isU32Val (if isRight then nx >>> k else (nx <<< k) % U32.base) vres := by
  obtain ⟨nm, c, kv, rfl, hc, rfl, hnm⟩ := matchShiftConst_inv_w hsh
  have hlbArgs := Peephole.literalsBounded_call_args hlb
  simp only [Peephole.literalsBoundedList, Bool.and_eq_true] at hlbArgs
  have hsafeC : Peephole.U32ExprSafe world c locals h := (hsafe.1.2 _ _ _ evX).1
  obtain ⟨vc, evC, hvc⟩ := Peephole.evalExprN_extractU32Const?_mk d C h hc hlbArgs.2.1 hsafeC hce
  set d1 := max d (Peephole.depthBump d dU32 (Peephole.u32CallCount c))
  have ht : Peephole.takesU32Args nm = true := by
    cases isRight <;> (
      simp only [↓reduceIte, Bool.false_eq_true, Peephole.isShrName, Peephole.isShlName,
        Bool.or_eq_true, beq_iff_eq] at hnm
      rcases hnm with rfl | rfl <;> rfl)
  have hallW := hsafe.2 ht d1 [vx, vc] h
    (.cons (evX.mono (Nat.le_max_left _ _)) (.cons (evC.mono (Nat.le_max_right _ _)) .nil))
  obtain ⟨nx, hnx⟩ := hallW vx List.mem_cons_self
  have hvcU : isU32Val kv vc := by
    rcases hvc with h1 | ⟨_, rfl, _⟩
    · exact h1
    · obtain ⟨_, hbad⟩ := hallW _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rcases hbad with ⟨_, _, _, _, _, _, _, _, _, hEq⟩; cases hEq
  cases isRight with
  | true =>
    simp only [↓reduceIte] at hnm ⊢
    let vr := Peephole.u32ValOfNat F (nx >>> (kv % 32))
    have hvr : isU32Val (nx >>> (kv % 32)) vr :=
      Peephole.isU32Val_u32ValOfNat
        (Nat.lt_of_le_of_lt (Nat.shiftRight_le nx (kv % 32)) (isU32Val_lt hnx))
    obtain ⟨d0, hd0, hmk⟩ := C.shr_mk nx kv vx vc vr h hnx hvcU hvr
    refine ⟨nx, vr, max d1 dU32, hnx, ?_, hvr⟩
    simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
      Aiur.Generic.Expr.map, qualifyName_of_isShrName_w hnm]
    exact .call (lt_of_lt_of_le hd0 (Nat.le_max_right _ _))
      (.cons (evX.mono (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
        (.cons (evC.mono (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) .nil))
      (by simpa [instanceName, Instance.symbol] using hmk)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hnm ⊢
    let vr := Peephole.u32ValOfNat F ((nx <<< (kv % 32)) % U32.base)
    have hvr : isU32Val ((nx <<< (kv % 32)) % U32.base) vr :=
      Peephole.isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
    obtain ⟨d0, hd0, hmk⟩ := C.shl_mk nx kv vx vc vr h hnx hvcU hvr
    refine ⟨nx, vr, max d1 dU32, hnx, ?_, hvr⟩
    simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
      Aiur.Generic.Expr.map, qualifyName_of_isShlName_w hnm]
    exact .call (lt_of_lt_of_le hd0 (Nat.le_max_right _ _))
      (.cons (evX.mono (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
        (.cons (evC.mono (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) .nil))
      (by simpa [instanceName, Instance.symbol] using hmk)

private theorem evalExprSplit_of_tryFuseLet {world : World F} {dU32 u : Nat}
    (C : Peephole.PeepholeContracts world dU32)
    {env : Peephole.ConstEnv} {nm : String} {val body e' : Lower.Expr}
    {locals : Environment F Nat} {h : Heap F}
    (htr : Peephole.tryFuseLet env nm val body = some e')
    (hsV : Peephole.isSimpleExpr val = true) (hsB : Peephole.isSimpleExpr body = true)
    (hlV : Peephole.literalsBounded val = true) (hlB : Peephole.literalsBounded body = true)
    (hpoV : noPolyCalls val = true) (hpoB : noPolyCalls body = true)
    (hcV : peepholeArgsClean isUserOrJpName val = true)
    (hcB : peepholeArgsClean isUserOrJpName body = true)
    (hnotNm : nm ∉ env.map Prod.fst)
    (hnotS1 : ∀ s1 v1 s2 v2 b2,
      body = .letValue (.bind s1) v1 (.letValue (.bind s2) v2 b2) → s1 ∉ env.map Prod.fst)
    (hsafe : U32ExprSafeSplit world isUserOrJpName u (.letValue (.bind nm) val body) locals h)
    (hce : Peephole.ConstEnvOk env locals) :
    (∀ r h', EvalExprSplit world isUserOrJpName u locals (qualifyExprF F e') h r h' →
      EvalExprSplit world isUserOrJpName u locals (qualifyExprF F (.letValue (.bind nm) val body)) h r h') ∧
    U32ExprSafeSplit world isUserOrJpName u e' locals h := by
  have hmatchBind : ∀ (x : String) (v : SourceValue F) (hm : Heap F),
      world.matchPattern [] hm (qualifyPatF F (.bind x)) v = .ok (some [(x, v)]) := fun _ _ _ => by
    simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith]
  have toSplitNoU : ∀ {e0 : Lower.Expr} {loc0 : Environment F Nat} {h0 h1 : Heap F} {r0 : SourceValue F} {d0 : Nat},
      isPlainExpr e0 = true → noUserCalls isUserOrJpName e0 = true → noPolyCalls e0 = true →
      EvalExprN world d0 [] loc0 (qualifyExprF F e0) h0 r0 h1 →
      EvalExprSplit world isUserOrJpName u loc0 (qualifyExprF F e0) h0 r0 h1 :=
    fun hp hu hpo evN => EvalExprSplit.ofNoUserCalls u hp hu hpo evN
  unfold Peephole.tryFuseLet at htr
  cases h1 : Peephole.tryDropDeadConst env nm val body with
  | some e1 =>
    rw [h1] at htr; simp only [Option.some.injEq] at htr; subst htr
    unfold Peephole.tryDropDeadConst at h1
    cases hex : Peephole.extractU32Const? env val with
    | none => simp [hex] at h1
    | some kv =>
      rw [hex] at h1; dsimp only at h1; split at h1
      · next hnf =>
        simp only [Option.some.injEq] at h1; subst h1
        have hnf' : Peephole.occursFree nm body = false := by cases h0 : Peephole.occursFree nm body <;> simp_all
        obtain ⟨huV, hmV⟩ := noUserCalls_and_noMatch_of_extractU32Const? hex
        have hpV := Peephole.isPlainExpr_of_isSimpleExpr hsV
        have hsafeVP := u32ExprSafeSplit_to_peephole hpV huV hpoV hmV hsafe.1
        obtain ⟨vv, evVN, _⟩ := Peephole.evalExprN_extractU32Const?_mk 0 C h hex hlV hsafeVP hce
        have evV : EvalExprSplit world isUserOrJpName u locals (qualifyExprF F val) h vv h :=
          toSplitNoU hpV huV hpoV evVN
        have hAgree : ∀ x, Peephole.occursFree x body = true →
            ((nm, vv) :: locals).find? (·.1 == x) = locals.find? (·.1 == x) := by
          intro x hx
          have hne : nm ≠ x := fun heq => by subst heq; rw [hx] at hnf'; cases hnf'
          simp [beq_false_of_ne hne]
        refine ⟨fun r h' ev => ?_, u32ExprSafeSplit_localsAgree hsB hAgree (hsafe.2 vv h [(nm, vv)] evV (hmatchBind nm vv h))⟩
        have evB := evalExprSplit_localsAgree hsB (fun x hx => (hAgree x hx).symm) ev
        simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map]
        exact .letValue (bindings := [(nm, vv)]) evV (by simp [World.matchPattern, matchPatternWith]) evB
      · cases h1
  | none =>
    rw [h1] at htr
    cases h2 : Peephole.tryFuseLetAdd3 nm val body with
    | some e2 =>
      rw [h2] at htr; simp only [Option.some.injEq] at htr; subst htr
      unfold Peephole.tryFuseLetAdd3 at h2
      cases ha : Peephole.matchAdd val with
      | none => simp [ha] at h2
      | some pab =>
        rcases pab with ⟨a, b⟩; rw [ha] at h2; dsimp only at h2
        have hvEq := matchAdd_inv_w ha; subst hvEq
        simp only [Peephole.isSimpleExpr, Peephole.isSimpleExprList, noPolyCalls, noPolyCallsList,
          peepholeArgsClean, peepholeArgsCleanList, takesU32Args_add, noUserCallsList,
          noMatchTakesU32ArgsList, Bool.true_and, Bool.and_eq_true, Bool.not_true,
          Bool.false_or, Bool.and_true] at hsV hpoV hcV
        have hAddLeft : ∀ {q : Lower.Expr} (hqS : Peephole.isSimpleExpr q = true)
            (hqPo : noPolyCalls q = true) (hqU : noUserCalls isUserOrJpName q = true)
            (hqnf : Peephole.occursFree nm q = false)
            (hsafeAdd2 : ∀ v1 h1, EvalExprSplit world isUserOrJpName u locals
              (qualifyExprF F (.call "UInt32::add" (some []) [a, b])) h v1 h1 →
              U32ExprSafeSplit world isUserOrJpName u (.call "UInt32::add" (some []) [vE nm, q]) ((nm, v1) :: locals) h1),
            (∀ vy h', EvalExprSplit world isUserOrJpName u locals (qualifyExprF F (callE "UInt32::add3" [a, b, q])) h vy h' →
              ∃ v1 h1,
                EvalExprSplit world isUserOrJpName u locals (qualifyExprF F (.call "UInt32::add" (some []) [a, b])) h v1 h1 ∧
                EvalExprSplit world isUserOrJpName u ((nm, v1) :: locals)
                  (qualifyExprF F (.call "UInt32::add" (some []) [vE nm, q])) h1 vy h') ∧
            U32ExprSafeSplit world isUserOrJpName u (callE "UInt32::add3" [a, b, q]) locals h := by
          intro q hqS hqPo hqU hqnf hsafeAdd2
          have hqAgree : ∀ (v1 : SourceValue F) x, Peephole.occursFree x q = true →
              ((nm, v1) :: locals).find? (·.1 == x) = locals.find? (·.1 == x) := by
            intro v1 x hx; have hne : nm ≠ x := fun heq => by subst heq; rw [hx] at hqnf; cases hqnf
            simp [beq_false_of_ne hne]
          have hAdd1Mk : ∀ {va vb h1 h2},
              EvalExprSplit world isUserOrJpName u locals (qualifyExprF F a) h va h1 →
              EvalExprSplit world isUserOrJpName u locals (qualifyExprF F b) h1 vb h2 →
              ∃ na nb v1, isU32Val na va ∧ isU32Val nb vb ∧ isU32Val ((na + nb) % U32.base) v1 ∧
                EvalExprSplit world isUserOrJpName u locals (qualifyExprF F (.call "UInt32::add" (some []) [a, b])) h v1 h2 := by
            intro va vb h1 h2 evA evB
            have hall := hsafe.1.2 (by decide) [va, vb] h2 (.cons evA (.cons evB .nil))
            obtain ⟨na, hna⟩ := hall va List.mem_cons_self
            obtain ⟨nb, hnb⟩ := hall vb (List.mem_cons_of_mem _ List.mem_cons_self)
            let v1 := Peephole.u32ValOfNat F ((na + nb) % U32.base)
            have hv1 : isU32Val ((na + nb) % U32.base) v1 := Peephole.isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
            obtain ⟨_, _, hmk⟩ := C.add_mk na nb va vb v1 h2 hna hnb hv1
            refine ⟨na, nb, v1, hna, hnb, hv1, ?_⟩
            simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
              Aiur.Generic.Expr.map, show qualifyName "UInt32::add" = "UInt32::add" from rfl]
            exact .callOther (by decide) (.cons evA (.cons evB .nil))
              (by simpa [instanceName, Instance.symbol] using hmk.toEvalFn)
          have hSafeOut : U32ExprSafeSplit world isUserOrJpName u (callE "UInt32::add3" [a, b, q]) locals h := by
            refine ⟨⟨hsafe.1.1.1, fun va h1 evA => ⟨(hsafe.1.1.2 va h1 evA).1, fun vb h2 evB => ⟨?_, fun _ _ _ => trivial⟩⟩⟩, ?_⟩
            · obtain ⟨_, _, v1, _, _, _, evAdd1⟩ := hAdd1Mk evA evB
              have hsf2 := hsafeAdd2 v1 h2 evAdd1
              have evNm : EvalExprSplit world isUserOrJpName u ((nm, v1) :: locals) (qualifyExprF F (vE nm)) h2 v1 h2 := by
                simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var (by simp)
              exact u32ExprSafeSplit_localsAgree hqS (hqAgree v1) (hsf2.1.2 v1 h2 evNm).1
            · intro _ vs h' evArgs
              cases evArgs with | cons evA t1 =>
              cases t1 with | cons evB t2 =>
              cases t2 with | cons evQ t3 =>
              cases t3
              rename_i h1 va h2 vb vq
              obtain ⟨na, nb, v1, hna, hnb, _, evAdd1⟩ := hAdd1Mk evA evB
              have hsf2 := hsafeAdd2 v1 h2 evAdd1
              have evNm : EvalExprSplit world isUserOrJpName u ((nm, v1) :: locals) (qualifyExprF F (vE nm)) h2 v1 h2 := by
                simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var (by simp)
              have evQ' := evalExprSplit_localsAgree hqS (fun x hx => (hqAgree v1 x hx).symm) evQ
              have hall2 := hsf2.2 (by decide) [v1, vq] h' (.cons evNm (.cons evQ' .nil))
              obtain ⟨nq, hnq⟩ := hall2 vq (List.mem_cons_of_mem _ List.mem_cons_self)
              intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨na, hna⟩
              · exact ⟨nb, hnb⟩
              · exact ⟨nq, hnq⟩
          refine ⟨fun vy h' ev3 => ?_, hSafeOut⟩
          simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
            Aiur.Generic.Expr.map, show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at ev3
          obtain ⟨ws, hm, hargs3, hcal3⟩ := evalExprSplit_callOther_inv (by decide) ev3
          cases hargs3 with | cons evA t1 =>
          cases t1 with | cons evB t2 =>
          cases t2 with | cons evQ t3 =>
          cases t3
          rename_i h1 va h2 vb vq
          obtain ⟨na, nb, v1, hna, hnb, hv1, evAdd1⟩ := hAdd1Mk evA evB
          have hsf2 := hsafeAdd2 v1 h2 evAdd1
          have evNm : EvalExprSplit world isUserOrJpName u ((nm, v1) :: locals) (qualifyExprF F (vE nm)) h2 v1 h2 := by
            simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var (by simp)
          have evQ' := evalExprSplit_localsAgree hqS (fun x hx => (hqAgree v1 x hx).symm) evQ
          have hall2 := hsf2.2 (by decide) [v1, vq] hm (.cons evNm (.cons evQ' .nil))
          obtain ⟨nq, hnq⟩ := hall2 vq (List.mem_cons_of_mem _ List.mem_cons_self)
          obtain ⟨hvyU, hh'⟩ := C.u32.add3 na nb nq _ _ _ hm vy h' hna hnb hnq
            (by simpa [instanceName, Instance.symbol] using hcal3)
          subst h'
          rw [← Peephole.add3_left_nat] at hvyU
          obtain ⟨_, _, hmk2⟩ := C.add_mk _ _ v1 _ vy hm hv1 hnq hvyU
          refine ⟨v1, h2, evAdd1, ?_⟩
          simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
            Aiur.Generic.Expr.map, show qualifyName "UInt32::add" = "UInt32::add" from rfl]
          exact .callOther (by decide) (.cons evNm (.cons evQ' .nil))
            (by simpa [instanceName, Instance.symbol] using hmk2.toEvalFn)
        have hAddRight : ∀ {p : Lower.Expr} (hpS : Peephole.isSimpleExpr p = true)
            (hpLb : Peephole.literalsBounded p = true)
            (hpPo : noPolyCalls p = true) (hpU : noUserCalls isUserOrJpName p = true)
            (hpnf : Peephole.occursFree nm p = false) (hpAt : Peephole.isPureU32Atom p = true)
            (hsafeAdd2 : ∀ v1 h1, EvalExprSplit world isUserOrJpName u locals
              (qualifyExprF F (.call "UInt32::add" (some []) [a, b])) h v1 h1 →
              U32ExprSafeSplit world isUserOrJpName u (.call "UInt32::add" (some []) [p, vE nm]) ((nm, v1) :: locals) h1),
            (∀ vy h', EvalExprSplit world isUserOrJpName u locals (qualifyExprF F (callE "UInt32::add3" [p, a, b])) h vy h' →
              ∃ v1 h1,
                EvalExprSplit world isUserOrJpName u locals (qualifyExprF F (.call "UInt32::add" (some []) [a, b])) h v1 h1 ∧
                EvalExprSplit world isUserOrJpName u ((nm, v1) :: locals)
                  (qualifyExprF F (.call "UInt32::add" (some []) [p, vE nm])) h1 vy h') ∧
            U32ExprSafeSplit world isUserOrJpName u (callE "UInt32::add3" [p, a, b]) locals h := by
          intro p hpS hpLb hpPo hpU hpnf hpAt hsafeAdd2
          have hpAgree : ∀ (v1 : SourceValue F) x, Peephole.occursFree x p = true →
              ((nm, v1) :: locals).find? (·.1 == x) = locals.find? (·.1 == x) := by
            intro v1 x hx; have hne : nm ≠ x := fun heq => by subst heq; rw [hx] at hpnf; cases hpnf
            simp [beq_false_of_ne hne]
          have hpNoTakes : noTakesU32Args p = true := by
            unfold Peephole.isPureU32Atom at hpAt; split at hpAt
            · rfl
            · rfl
            · next fnm _ =>
              simp only [Bool.or_eq_true, beq_iff_eq] at hpAt
              rcases hpAt with (rfl | rfl) | rfl <;> rfl
            · cases hpAt
          have hpIndep : ∀ {hA hB vp},
              EvalExprSplit world isUserOrJpName u locals (qualifyExprF F p) hA vp hB →
              hB = hA ∧ ∀ hC, EvalExprSplit world isUserOrJpName u locals (qualifyExprF F p) hC vp hC := by
            intro hA hB vp evP
            obtain ⟨dP, evPN⟩ := evP.toEvalExprN
            have hhB := (Peephole.evalExprN_isPureU32Atom_heapIndep C (h2 := hA) hpAt hpLb evPN).1
            exact ⟨hhB, fun hC => toSplitNoU (Peephole.isPlainExpr_of_isSimpleExpr hpS) hpU hpPo
              (Peephole.evalExprN_isPureU32Atom_heapIndep C (h2 := hC) hpAt hpLb evPN).2⟩
          have hAdd1Mk : ∀ {va vb h1 h2},
              EvalExprSplit world isUserOrJpName u locals (qualifyExprF F a) h va h1 →
              EvalExprSplit world isUserOrJpName u locals (qualifyExprF F b) h1 vb h2 →
              ∃ na nb v1, isU32Val na va ∧ isU32Val nb vb ∧ isU32Val ((na + nb) % U32.base) v1 ∧
                EvalExprSplit world isUserOrJpName u locals (qualifyExprF F (.call "UInt32::add" (some []) [a, b])) h v1 h2 := by
            intro va vb h1 h2 evA evB
            have hall := hsafe.1.2 (by decide) [va, vb] h2 (.cons evA (.cons evB .nil))
            obtain ⟨na, hna⟩ := hall va List.mem_cons_self
            obtain ⟨nb, hnb⟩ := hall vb (List.mem_cons_of_mem _ List.mem_cons_self)
            let v1 := Peephole.u32ValOfNat F ((na + nb) % U32.base)
            have hv1 : isU32Val ((na + nb) % U32.base) v1 := Peephole.isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
            obtain ⟨_, _, hmk⟩ := C.add_mk na nb va vb v1 h2 hna hnb hv1
            refine ⟨na, nb, v1, hna, hnb, hv1, ?_⟩
            simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
              Aiur.Generic.Expr.map, show qualifyName "UInt32::add" = "UInt32::add" from rfl]
            exact .callOther (by decide) (.cons evA (.cons evB .nil))
              (by simpa [instanceName, Instance.symbol] using hmk.toEvalFn)
          have hSafeOut : U32ExprSafeSplit world isUserOrJpName u (callE "UInt32::add3" [p, a, b]) locals h := by
            refine ⟨⟨u32ExprSafeSplit_of_noTakesU32Args hpNoTakes, fun vp h0 evP => ?_⟩, ?_⟩
            · obtain ⟨rfl, _⟩ := hpIndep evP
              exact ⟨hsafe.1.1.1, fun va h1 evA => ⟨(hsafe.1.1.2 va h1 evA).1, fun _ _ _ => trivial⟩⟩
            · intro _ vs h' evArgs
              cases evArgs with | cons evP t1 =>
              cases t1 with | cons evA t2 =>
              cases t2 with | cons evB t3 =>
              cases t3
              obtain ⟨rfl, hAnyP⟩ := hpIndep evP
              obtain ⟨na, nb, v1, hna, hnb, _, evAdd1⟩ := hAdd1Mk evA evB
              have hsf2 := hsafeAdd2 v1 h' evAdd1
              have evP' := evalExprSplit_localsAgree hpS (fun x hx => (hpAgree v1 x hx).symm) (hAnyP h')
              have evNm : EvalExprSplit world isUserOrJpName u ((nm, v1) :: locals) (qualifyExprF F (vE nm)) h' v1 h' := by
                simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var (by simp)
              have hall2 := hsf2.2 (by decide) [_, v1] h' (.cons evP' (.cons evNm .nil))
              obtain ⟨np, hnp⟩ := hall2 _ List.mem_cons_self
              intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl
              · exact ⟨np, hnp⟩
              · exact ⟨na, hna⟩
              · exact ⟨nb, hnb⟩
          refine ⟨fun vy h' ev3 => ?_, hSafeOut⟩
          simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
            Aiur.Generic.Expr.map, show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at ev3
          obtain ⟨ws, hm, hargs3, hcal3⟩ := evalExprSplit_callOther_inv (by decide) ev3
          cases hargs3 with | cons evP t1 =>
          cases t1 with | cons evA t2 =>
          cases t2 with | cons evB t3 =>
          cases t3
          obtain ⟨rfl, hAnyP⟩ := hpIndep evP
          obtain ⟨na, nb, v1, hna, hnb, hv1, evAdd1⟩ := hAdd1Mk evA evB
          have hsf2 := hsafeAdd2 v1 hm evAdd1
          have evP' := evalExprSplit_localsAgree hpS (fun x hx => (hpAgree v1 x hx).symm) (hAnyP hm)
          have evNm : EvalExprSplit world isUserOrJpName u ((nm, v1) :: locals) (qualifyExprF F (vE nm)) hm v1 hm := by
            simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var (by simp)
          have hall2 := hsf2.2 (by decide) [_, v1] hm (.cons evP' (.cons evNm .nil))
          obtain ⟨np, hnp⟩ := hall2 _ List.mem_cons_self
          obtain ⟨hvyU, hh'⟩ := C.u32.add3 np na nb _ _ _ hm vy h' hnp hna hnb
            (by simpa [instanceName, Instance.symbol] using hcal3)
          subst h'
          rw [← Peephole.add3_right_nat] at hvyU
          obtain ⟨_, _, hmk2⟩ := C.add_mk _ _ _ v1 vy hm hnp hv1 hvyU
          refine ⟨v1, hm, evAdd1, ?_⟩
          simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
            Aiur.Generic.Expr.map, show qualifyName "UInt32::add" = "UInt32::add" from rfl]
          exact .callOther (by decide) (.cons evP' (.cons evNm .nil))
            (by simpa [instanceName, Instance.symbol] using hmk2.toEvalFn)
        split at h2
        · next y rhs rest =>
          simp only [Peephole.isSimpleExpr, Peephole.literalsBounded, noPolyCalls, peepholeArgsClean,
            Bool.and_eq_true] at hsB hlB hpoB hcB
          cases hr : Peephole.matchAdd rhs with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            have hrEq := matchAdd_inv_w hr; subst hrEq
            simp only [Peephole.isSimpleExpr, Peephole.isSimpleExprList, Peephole.literalsBounded,
              Peephole.literalsBoundedList, noPolyCalls, noPolyCallsList,
              peepholeArgsClean, peepholeArgsCleanList, takesU32Args_add, noUserCallsList,
              noMatchTakesU32ArgsList, Bool.true_and, Bool.and_eq_true, Bool.not_true,
              Bool.false_or, Bool.and_true] at hsB hlB hpoB hcB
            split at h2
            · next hcond =>
              simp only [Option.some.injEq] at h2; subst h2
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
              obtain ⟨⟨rfl, hqnf⟩, hnmOk⟩ := hcond
              have hRestAgree : ∀ (vy v1 : SourceValue F) x, Peephole.occursFree x rest = true →
                  ((y, vy) :: (nm, v1) :: locals).find? (·.1 == x) = ((y, vy) :: locals).find? (·.1 == x) := by
                intro vy v1 x hx; by_cases hxy : y = x
                · subst hxy; simp
                · have hneNm : nm ≠ x := by
                    rcases hnmOk with rfl | hnf
                    · exact hxy
                    · intro heq; subst heq; rw [hx] at hnf; cases hnf
                  simp [beq_false_of_ne hxy, beq_false_of_ne hneNm]
              obtain ⟨hMk, hSafe3⟩ := hAddLeft hsB.1.2.2 hpoB.1.2 hcB.1.1.1.2 hqnf
                (fun v1 h1 ev1 => (hsafe.2 v1 h1 [(nm, v1)] ev1 (hmatchBind nm v1 h1)).1)
              refine ⟨fun r h' ev => ?_, ⟨hSafe3, fun vy hm bs ev3 hmp => ?_⟩⟩
              · rw [letE, qualifyExprF_letBind] at ev
                obtain ⟨vy, hm, ev3, evRest⟩ := evalExprSplit_let_bind_inv ev
                obtain ⟨v1, h1, ev1, ev2⟩ := hMk vy hm ev3
                have evRest' := evalExprSplit_localsAgree hsB.2 (fun x hx => (hRestAgree vy v1 x hx).symm) evRest
                rw [qualifyExprF_letBind, qualifyExprF_letBind]
                exact .letValue (bindings := [(nm, v1)]) ev1 (by simp [World.matchPattern, matchPatternWith])
                  (.letValue (bindings := [(y, vy)]) ev2 (by simp [World.matchPattern, matchPatternWith]) evRest')
              · simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
                  matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hmp; subst hmp
                obtain ⟨v1, h1, ev1, ev2⟩ := hMk vy hm ev3
                have hsfR := (hsafe.2 v1 h1 [(nm, v1)] ev1 (hmatchBind nm v1 h1)).2 vy hm [(y, vy)] ev2 (hmatchBind y vy hm)
                exact u32ExprSafeSplit_localsAgree hsB.2 (hRestAgree vy v1) hsfR
            · split at h2
              · next hcond =>
                simp only [Option.some.injEq] at h2; subst h2
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
                obtain ⟨⟨⟨rfl, hpnf⟩, hpAt⟩, hnmOk⟩ := hcond
                have hRestAgree : ∀ (vy v1 : SourceValue F) x, Peephole.occursFree x rest = true →
                    ((y, vy) :: (nm, v1) :: locals).find? (·.1 == x) = ((y, vy) :: locals).find? (·.1 == x) := by
                  intro vy v1 x hx; by_cases hxy : y = x
                  · subst hxy; simp
                  · have hneNm : nm ≠ x := by
                      rcases hnmOk with rfl | hnf
                      · exact hxy
                      · intro heq; subst heq; rw [hx] at hnf; cases hnf
                    simp [beq_false_of_ne hxy, beq_false_of_ne hneNm]
                obtain ⟨hMk, hSafe3⟩ := hAddRight hsB.1.2.1 hlB.1.1 hpoB.1.1 hcB.1.1.1.1 hpnf hpAt
                  (fun v1 h1 ev1 => (hsafe.2 v1 h1 [(nm, v1)] ev1 (hmatchBind nm v1 h1)).1)
                refine ⟨fun r h' ev => ?_, ⟨hSafe3, fun vy hm bs ev3 hmp => ?_⟩⟩
                · rw [letE, qualifyExprF_letBind] at ev
                  obtain ⟨vy, hm, ev3, evRest⟩ := evalExprSplit_let_bind_inv ev
                  obtain ⟨v1, h1, ev1, ev2⟩ := hMk vy hm ev3
                  have evRest' := evalExprSplit_localsAgree hsB.2 (fun x hx => (hRestAgree vy v1 x hx).symm) evRest
                  rw [qualifyExprF_letBind, qualifyExprF_letBind]
                  exact .letValue (bindings := [(nm, v1)]) ev1 (by simp [World.matchPattern, matchPatternWith])
                    (.letValue (bindings := [(y, vy)]) ev2 (by simp [World.matchPattern, matchPatternWith]) evRest')
                · simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
                    matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hmp; subst hmp
                  obtain ⟨v1, h1, ev1, ev2⟩ := hMk vy hm ev3
                  have hsfR := (hsafe.2 v1 h1 [(nm, v1)] ev1 (hmatchBind nm v1 h1)).2 vy hm [(y, vy)] ev2 (hmatchBind y vy hm)
                  exact u32ExprSafeSplit_localsAgree hsB.2 (hRestAgree vy v1) hsfR
              · cases h2
        · cases hr : Peephole.matchAdd body with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            have hrEq := matchAdd_inv_w hr; subst hrEq
            simp only [Peephole.isSimpleExpr, Peephole.isSimpleExprList, Peephole.literalsBounded,
              Peephole.literalsBoundedList, noPolyCalls, noPolyCallsList,
              peepholeArgsClean, peepholeArgsCleanList, takesU32Args_add, noUserCallsList,
              noMatchTakesU32ArgsList, Bool.true_and, Bool.and_eq_true, Bool.not_true,
              Bool.false_or, Bool.and_true] at hsB hlB hpoB hcB
            split at h2
            · next hcond =>
              simp only [Option.some.injEq] at h2; subst h2
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
              obtain ⟨rfl, hqnf⟩ := hcond
              obtain ⟨hMk, hSafe3⟩ := hAddLeft hsB.2 hpoB.2 hcB.1.1.2 hqnf
                (fun v1 h1 ev1 => hsafe.2 v1 h1 [(nm, v1)] ev1 (hmatchBind nm v1 h1))
              refine ⟨fun r h' ev => ?_, hSafe3⟩
              obtain ⟨v1, h1, ev1, ev2⟩ := hMk r h' ev
              rw [qualifyExprF_letBind]
              exact .letValue (bindings := [(nm, v1)]) ev1 (by simp [World.matchPattern, matchPatternWith]) ev2
            · split at h2
              · next hcond =>
                simp only [Option.some.injEq] at h2; subst h2
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
                obtain ⟨⟨rfl, hpnf⟩, hpAt⟩ := hcond
                obtain ⟨hMk, hSafe3⟩ := hAddRight hsB.1 hlB.1 hpoB.1 hcB.1.1.1 hpnf hpAt
                  (fun v1 h1 ev1 => hsafe.2 v1 h1 [(nm, v1)] ev1 (hmatchBind nm v1 h1))
                refine ⟨fun r h' ev => ?_, hSafe3⟩
                obtain ⟨v1, h1, ev1, ev2⟩ := hMk r h' ev
                rw [qualifyExprF_letBind]
                exact .letValue (bindings := [(nm, v1)]) ev1 (by simp [World.matchPattern, matchPatternWith]) ev2
              · cases h2
    | none =>
      rw [h2] at htr
      cases h3 : Peephole.tryFuseLetRotr env nm val body with
      | some e3 =>
        rw [h3] at htr; simp only [Option.some.injEq] at htr; subst htr
        unfold Peephole.tryFuseLetRotr at h3
        cases hs1 : Peephole.matchShiftConst env val with
        | none => simp [hs1] at h3
        | some sh1 =>
          rcases sh1 with ⟨d1, x1, k1⟩; rw [hs1] at h3; dsimp only at h3
          split at h3
          · cases h3
          · next hhp1 =>
            have hhp : Peephole.isHeapPure x1 = true := by cases h0 : Peephole.isHeapPure x1 <;> simp_all
            split at h3
            · next s2 val2 body2 =>
              split at h3
              · cases h3
              · next hneS2Nm =>
                have hs2NeNm : s2 ≠ nm := fun heq => hneS2Nm (by simp [heq])
                cases hs2 : Peephole.matchShiftConst env val2 with
                | none => simp [hs2] at h3
                | some sh2 =>
                  rcases sh2 with ⟨d2, x2, k2⟩; rw [hs2] at h3; dsimp only at h3
                  split at h3
                  · cases h3
                  · next hchk =>
                    have hdNe : d1 ≠ d2 := fun heq => hchk (by simp [heq])
                    have hxEq : x1 = x2 := by by_contra hneq; apply hchk; simp [beq_false_of_ne hneq]
                    have hnfX : Peephole.occursFree nm x1 = false := by
                      cases h0 : Peephole.occursFree nm x1 with
                      | false => rfl
                      | true => exfalso; apply hchk; rw [← hxEq, h0]; simp
                    subst hxEq
                    cases hrot : Peephole.rotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                    | none => simp [hrot] at h3
                    | some rnm =>
                      rw [hrot] at h3; dsimp only at h3
                      obtain ⟨sn1, c1, kv1, hvalEq, hc1, hkv1, hsn1⟩ := matchShiftConst_inv_w hs1
                      obtain ⟨sn2, c2, kv2, hval2Eq, hc2, hkv2, hsn2⟩ := matchShiftConst_inv_w hs2
                      have ht1 : Peephole.takesU32Args sn1 = true := by
                        cases d1 <;> (simp only [↓reduceIte, Bool.false_eq_true, Peephole.isShrName,
                          Peephole.isShlName, Bool.or_eq_true, beq_iff_eq] at hsn1; rcases hsn1 with rfl | rfl <;> rfl)
                      have ht2 : Peephole.takesU32Args sn2 = true := by
                        cases d2 <;> (simp only [↓reduceIte, Bool.false_eq_true, Peephole.isShrName,
                          Peephole.isShlName, Bool.or_eq_true, beq_iff_eq] at hsn2; rcases hsn2 with rfl | rfl <;> rfl)
                      have hpV := Peephole.isPlainExpr_of_isSimpleExpr hsV
                      simp only [Peephole.isSimpleExpr, Peephole.literalsBounded, noPolyCalls,
                        peepholeArgsClean, Bool.and_eq_true] at hsB hlB hpoB hcB
                      have hpV2 := Peephole.isPlainExpr_of_isSimpleExpr hsB.1.2
                      have huV : noUserCalls isUserOrJpName val = true ∧ noMatchTakesU32Args val = true := by
                        rw [hvalEq] at hcV ⊢
                        simp only [peepholeArgsClean, ht1, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hcV
                        exact ⟨by simp [noUserCalls, isUserOrJpName_false_of_takesU32Args ht1, hcV.1.1], hcV.1.2⟩
                      have huV2 : noUserCalls isUserOrJpName val2 = true ∧ noMatchTakesU32Args val2 = true := by
                        rw [hval2Eq] at hcB ⊢
                        have h0 := hcB.1
                        simp only [peepholeArgsClean, ht2, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h0
                        exact ⟨by simp [noUserCalls, isUserOrJpName_false_of_takesU32Args ht2, h0.1.1], h0.1.2⟩
                      have hsX1 : Peephole.isSimpleExpr x1 = true := by
                        rw [hvalEq] at hsV; simp only [Peephole.isSimpleExpr, Peephole.isSimpleExprList, Bool.and_eq_true] at hsV; exact hsV.1
                      have hsafeX1 : U32ExprSafeSplit world isUserOrJpName u x1 locals h := by
                        rw [hvalEq] at hsafe; exact hsafe.1.1.1
                      have hsafeVP : Peephole.U32ExprSafe world val locals h :=
                        u32ExprSafeSplit_to_peephole hpV huV.1 hpoV huV.2 hsafe.1
                      have hwordX1 : ∀ vx h1, EvalExprSplit world isUserOrJpName u locals (qualifyExprF F x1) h vx h1 →
                          ∃ n, isU32Val n vx := by
                        intro vx h1 evX
                        obtain ⟨dX, evXN⟩ := evX.toEvalExprN
                        have hh1 := Peephole.evalExprN_isHeapPure C hhp evXN; subst h1
                        obtain ⟨nx, _, _, hnx, _, _⟩ := evalExprN_shift_mk_w C hs1 hlV hsafeVP hce evXN
                        exact ⟨nx, hnx⟩
                      have hsafeRot : U32ExprSafeSplit world isUserOrJpName u (callE rnm [x1]) locals h := by
                        refine ⟨⟨hsafeX1, fun _ _ _ => trivial⟩, fun _ vs h' evA => ?_⟩
                        cases evA with | cons evX t1 =>
                        cases t1
                        intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; subst hv
                        exact hwordX1 v h' evX
                      have buildRotOr : ∀ {o1 o2 vy h'},
                          Peephole.isVarPair nm s2 o1 o2 = true →
                          EvalExprSplit world isUserOrJpName u locals (qualifyExprF F (callE rnm [x1])) h vy h' →
                          h' = h ∧ ∃ v1 v2,
                            EvalExprSplit world isUserOrJpName u locals (qualifyExprF F val) h v1 h ∧
                            EvalExprSplit world isUserOrJpName u ((nm, v1) :: locals) (qualifyExprF F val2) h v2 h ∧
                            EvalExprSplit world isUserOrJpName u ((s2, v2) :: (nm, v1) :: locals)
                              (qualifyExprF F (.call "UInt32::or" (some []) [o1, o2])) h vy h := by
                        intro o1 o2 vy h' hvp evRot
                        have hqR : qualifyName rnm = rnm := by rcases rotrFnOf?_inv_w hrot with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
                        have hNotUR : isUserOrJpName rnm = false := by rcases rotrFnOf?_inv_w hrot with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
                        simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, List.map_nil,
                          List.map_cons, Aiur.Generic.Expr.map, hqR] at evRot
                        obtain ⟨vx, h1, evX, hcal⟩ := evalExprSplit_callOther1_inv hNotUR evRot
                        obtain ⟨dX, evXN⟩ := evX.toEvalExprN
                        have hh1 := Peephole.evalExprN_isHeapPure C hhp evXN; subst h1
                        obtain ⟨nx, v1, d1', hnx, ev1N, hv1⟩ := evalExprN_shift_mk_w C hs1 hlV hsafeVP hce evXN
                        have ev1 := toSplitNoU hpV huV.1 hpoV ev1N
                        have hvyR : isU32Val ((nx >>> (if d1 = true then k1 else k2)) |||
                            ((nx <<< (if d1 = true then k2 else k1)) % U32.base)) vy ∧ h' = h := by
                          rcases rotrFnOf?_inv_w hrot with ⟨hk1, hk2, rfl⟩ | ⟨hk1, hk2, rfl⟩
                          · obtain ⟨hru, hh'⟩ := C.u32.rotr16 nx vx h vy h' hnx hcal
                            exact ⟨by rwa [hk1, hk2], hh'⟩
                          · obtain ⟨hru, hh'⟩ := C.u32.rotr8 nx vx h vy h' hnx hcal
                            exact ⟨by rwa [hk1, hk2], hh'⟩
                        obtain ⟨hvyU, hh'⟩ := hvyR; subst h'
                        have hsafeV2S := (hsafe.2 v1 h [(nm, v1)] ev1 (hmatchBind nm v1 h)).1
                        have hsafeV2P := u32ExprSafeSplit_to_peephole hpV2 huV2.1 hpoB.1 huV2.2 hsafeV2S
                        have evXN2 : EvalExprN world dX [] ((nm, v1) :: locals) (qualifyExprF F x1) h vx h :=
                          Peephole.evalExprN_localsAgree hsX1 (fun x hx => by
                            have hne : nm ≠ x := fun heq => by subst heq; rw [hx] at hnfX; cases hnfX
                            simp [beq_false_of_ne hne]) evXN
                        have hce1 := constEnvOk_cons_not_mem_w (v := v1) hce hnotNm
                        obtain ⟨nx2, v2, d2', hnx2, ev2N, hv2⟩ := evalExprN_shift_mk_w C hs2 hlB.1 hsafeV2P hce1 evXN2
                        have hnxEq := Peephole.isU32Val_unique (Peephole.fieldCompatible_toU32Compatible C.fc) hnx hnx2; subst hnxEq
                        have ev2 := toSplitNoU hpV2 huV2.1 hpoB.1 ev2N
                        have hvar1 : EvalExprSplit world isUserOrJpName u ((s2, v2) :: (nm, v1) :: locals)
                            (qualifyExprF F (vE nm)) h v1 h := by
                          simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                          exact .var (by simp [beq_false_of_ne hs2NeNm])
                        have hvar2 : EvalExprSplit world isUserOrJpName u ((s2, v2) :: (nm, v1) :: locals)
                            (qualifyExprF F (vE s2)) h v2 h := by
                          simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var (by simp)
                        refine ⟨rfl, v1, v2, ev1, ev2, ?_⟩
                        simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                          Aiur.Generic.Expr.map, show qualifyName "UInt32::or" = "UInt32::or" from rfl]
                        cases d1 <;> cases d2
                        · exact absurd rfl hdNe
                        · simp only [Bool.false_eq_true, ↓reduceIte] at hv1 hv2 hvyU
                          rcases isVarPair_inv_w hvp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                          · obtain ⟨_, _, hmk⟩ := C.or_mk _ _ v1 v2 vy h hv1 hv2 (by rwa [nat_lor_comm_w])
                            exact .callOther (by decide) (.cons hvar1 (.cons hvar2 .nil))
                              (by simpa [instanceName, Instance.symbol] using hmk.toEvalFn)
                          · obtain ⟨_, _, hmk⟩ := C.or_mk _ _ v2 v1 vy h hv2 hv1 hvyU
                            exact .callOther (by decide) (.cons hvar2 (.cons hvar1 .nil))
                              (by simpa [instanceName, Instance.symbol] using hmk.toEvalFn)
                        · simp only [↓reduceIte, Bool.false_eq_true] at hv1 hv2 hvyU
                          rcases isVarPair_inv_w hvp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                          · obtain ⟨_, _, hmk⟩ := C.or_mk _ _ v1 v2 vy h hv1 hv2 hvyU
                            exact .callOther (by decide) (.cons hvar1 (.cons hvar2 .nil))
                              (by simpa [instanceName, Instance.symbol] using hmk.toEvalFn)
                          · obtain ⟨_, _, hmk⟩ := C.or_mk _ _ v2 v1 vy h hv2 hv1 (by rwa [nat_lor_comm_w])
                            exact .callOther (by decide) (.cons hvar2 (.cons hvar1 .nil))
                              (by simpa [instanceName, Instance.symbol] using hmk.toEvalFn)
                        · exact absurd rfl hdNe
                      split at h3
                      · next y rhs rest =>
                        simp only [Peephole.isSimpleExpr, Bool.and_eq_true] at hsB
                        cases hor : Peephole.matchOr rhs with
                        | none => simp [hor] at h3
                        | some po =>
                          rcases po with ⟨o1, o2⟩; rw [hor] at h3; dsimp only at h3
                          have horEq := matchOr_inv_w hor; subst horEq
                          split at h3
                          · next hcond =>
                            simp only [Option.some.injEq] at h3; subst h3
                            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
                            obtain ⟨⟨hvp, hnmOk⟩, hs2Ok⟩ := hcond
                            have hRestAgree : ∀ (vy v2 v1 : SourceValue F) x, Peephole.occursFree x rest = true →
                                ((y, vy) :: (s2, v2) :: (nm, v1) :: locals).find? (·.1 == x) =
                                ((y, vy) :: locals).find? (·.1 == x) := by
                              intro vy v2 v1 x hx; by_cases hxy : y = x
                              · subst hxy; simp
                              · have hneS2 : s2 ≠ x := by
                                  rcases hs2Ok with rfl | hnf
                                  · exact hxy
                                  · intro heq; subst heq; rw [hx] at hnf; cases hnf
                                have hneNm : nm ≠ x := by
                                  rcases hnmOk with rfl | hnf
                                  · exact hxy
                                  · intro heq; subst heq; rw [hx] at hnf; cases hnf
                                simp [beq_false_of_ne hxy, beq_false_of_ne hneS2, beq_false_of_ne hneNm]
                            refine ⟨fun r h' ev => ?_, ⟨hsafeRot, fun vy hm bs evRot hmp => ?_⟩⟩
                            · rw [letE, qualifyExprF_letBind] at ev
                              obtain ⟨vy, hm, evRot, evRest⟩ := evalExprSplit_let_bind_inv ev
                              obtain ⟨hhm, v1, v2, ev1, ev2, evOr⟩ := buildRotOr hvp evRot; subst hm
                              have evRest' := evalExprSplit_localsAgree hsB.2.2 (fun x hx => (hRestAgree vy v2 v1 x hx).symm) evRest
                              rw [qualifyExprF_letBind, qualifyExprF_letBind, qualifyExprF_letBind]
                              exact .letValue (bindings := [(nm, v1)]) ev1 (by simp [World.matchPattern, matchPatternWith])
                                (.letValue (bindings := [(s2, v2)]) ev2 (by simp [World.matchPattern, matchPatternWith])
                                  (.letValue (bindings := [(y, vy)]) evOr (by simp [World.matchPattern, matchPatternWith]) evRest'))
                            · simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
                                matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hmp; subst hmp
                              obtain ⟨hhm, v1, v2, ev1, ev2, evOr⟩ := buildRotOr hvp evRot; subst hm
                              have hsfR := ((hsafe.2 v1 h [(nm, v1)] ev1 (hmatchBind nm v1 h)).2
                                v2 h [(s2, v2)] ev2 (hmatchBind s2 v2 h)).2
                                vy h [(y, vy)] evOr (hmatchBind y vy h)
                              exact u32ExprSafeSplit_localsAgree hsB.2.2 (hRestAgree vy v2 v1) hsfR
                          · cases h3
                      · cases hor : Peephole.matchOr body2 with
                        | none => simp [hor] at h3
                        | some po =>
                          rcases po with ⟨o1, o2⟩; rw [hor] at h3; dsimp only at h3
                          have horEq := matchOr_inv_w hor; subst horEq
                          split at h3
                          · next hvp =>
                            simp only [Option.some.injEq] at h3; subst h3
                            refine ⟨fun r h' ev => ?_, hsafeRot⟩
                            obtain ⟨hh', v1, v2, ev1, ev2, evOr⟩ := buildRotOr hvp ev; subst h'
                            rw [qualifyExprF_letBind, qualifyExprF_letBind]
                            exact .letValue (bindings := [(nm, v1)]) ev1 (by simp [World.matchPattern, matchPatternWith])
                              (.letValue (bindings := [(s2, v2)]) ev2 (by simp [World.matchPattern, matchPatternWith]) evOr)
                          · cases h3
            · cases h3
      | none =>
        rw [h3] at htr
        cases h4 : Peephole.tryFuseLetXorRotr4 env nm val body with
        | some e4 =>
          rw [h4] at htr; simp only [Option.some.injEq] at htr; subst htr
          unfold Peephole.tryFuseLetXorRotr4 at h4
          split at h4
          · next a b s1 val1 s2 val2 body2 hx =>
            have hvEq := matchXor_inv_w hx; subst hvEq
            have hnotS1' : s1 ∉ env.map Prod.fst := hnotS1 s1 val1 s2 val2 body2 rfl
            simp only [Peephole.isSimpleExpr, Peephole.literalsBounded, noPolyCalls,
              peepholeArgsClean, Bool.and_eq_true] at hsB hlB hpoB hcB
            split at h4
            · cases h4
            · next hneVars =>
              have hs1NeNm : s1 ≠ nm := fun heq => hneVars (by simp [heq])
              have hs2NeNm : s2 ≠ nm := fun heq => hneVars (by simp [heq])
              have hs1NeS2 : s1 ≠ s2 := fun heq => hneVars (by simp [heq])
              split at h4
              · next d1 x1 k1 d2 x2 k2 hs1 hs2 =>
                split at h4
                · cases h4
                · next hchk =>
                  have hdNe : d1 ≠ d2 := fun heq => hchk (by simp [heq])
                  have hx1 : x1 = vE nm := by by_contra hneq; apply hchk; simp [beq_false_of_ne hneq]
                  have hx2 : x2 = vE nm := by by_contra hneq; apply hchk; simp [beq_false_of_ne hneq]
                  subst hx1; subst hx2; dsimp only at h4
                  cases hxr : Peephole.xorRotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                  | none => simp [hxr] at h4
                  | some xfn =>
                    rw [hxr] at h4; dsimp only at h4
                    obtain ⟨sn1, c1, _, hval1Eq, _, _, hsn1⟩ := matchShiftConst_inv_w hs1
                    obtain ⟨sn2, c2, _, hval2Eq, _, _, hsn2⟩ := matchShiftConst_inv_w hs2
                    have ht1 : Peephole.takesU32Args sn1 = true := by
                      cases d1 <;> (simp only [↓reduceIte, Bool.false_eq_true, Peephole.isShrName,
                        Peephole.isShlName, Bool.or_eq_true, beq_iff_eq] at hsn1; rcases hsn1 with rfl | rfl <;> rfl)
                    have ht2 : Peephole.takesU32Args sn2 = true := by
                      cases d2 <;> (simp only [↓reduceIte, Bool.false_eq_true, Peephole.isShrName,
                        Peephole.isShlName, Bool.or_eq_true, beq_iff_eq] at hsn2; rcases hsn2 with rfl | rfl <;> rfl)
                    have hpV1 := Peephole.isPlainExpr_of_isSimpleExpr hsB.1.2
                    have hpV2 := Peephole.isPlainExpr_of_isSimpleExpr hsB.2.1.2
                    have huV1 : noUserCalls isUserOrJpName val1 = true ∧ noMatchTakesU32Args val1 = true := by
                      rw [hval1Eq] at hcB ⊢; have h0 := hcB.1
                      simp only [peepholeArgsClean, ht1, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h0
                      exact ⟨by simp [noUserCalls, isUserOrJpName_false_of_takesU32Args ht1, h0.1.1], h0.1.2⟩
                    have huV2 : noUserCalls isUserOrJpName val2 = true ∧ noMatchTakesU32Args val2 = true := by
                      rw [hval2Eq] at hcB ⊢; have h0 := hcB.2.1
                      simp only [peepholeArgsClean, ht2, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h0
                      exact ⟨by simp [noUserCalls, isUserOrJpName_false_of_takesU32Args ht2, h0.1.1], h0.1.2⟩
                    have hsafeXR : U32ExprSafeSplit world isUserOrJpName u (callE xfn [a, b]) locals h :=
                      ⟨hsafe.1.1, fun _ vs h' evA => hsafe.1.2 (by decide) vs h' evA⟩
                    have buildXorOr : ∀ {o1 o2 vy h'},
                        Peephole.isVarPair s1 s2 o1 o2 = true →
                        EvalExprSplit world isUserOrJpName u locals (qualifyExprF F (callE xfn [a, b])) h vy h' →
                        ∃ vxor v1 v2,
                          EvalExprSplit world isUserOrJpName u locals (qualifyExprF F (.call "UInt32::xor" (some []) [a, b])) h vxor h' ∧
                          EvalExprSplit world isUserOrJpName u ((nm, vxor) :: locals) (qualifyExprF F val1) h' v1 h' ∧
                          EvalExprSplit world isUserOrJpName u ((s1, v1) :: (nm, vxor) :: locals) (qualifyExprF F val2) h' v2 h' ∧
                          EvalExprSplit world isUserOrJpName u ((s2, v2) :: (s1, v1) :: (nm, vxor) :: locals)
                            (qualifyExprF F (.call "UInt32::or" (some []) [o1, o2])) h' vy h' := by
                      intro o1 o2 vy h' hvp evXR
                      have hqX : qualifyName xfn = xfn := by rcases xorRotrFnOf?_inv_w hxr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
                      have hNotUX : isUserOrJpName xfn = false := by rcases xorRotrFnOf?_inv_w hxr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
                      simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, List.map_nil,
                        List.map_cons, Aiur.Generic.Expr.map, hqX] at evXR
                      obtain ⟨ws, h2, hargs, hcal⟩ := evalExprSplit_callOther_inv
                        (by simpa [instanceName, Instance.symbol] using hNotUX) evXR
                      cases hargs with | cons evA t1 =>
                      cases t1 with | cons evB t2 =>
                      cases t2
                      have hallAB := hsafe.1.2 (by decide) [_, _] h2 (.cons evA (.cons evB .nil))
                      obtain ⟨na, hna⟩ := hallAB _ List.mem_cons_self
                      obtain ⟨nb, hnb⟩ := hallAB _ (List.mem_cons_of_mem _ List.mem_cons_self)
                      have hvyXR : isU32Val ((Nat.xor na nb >>> (if d1 = true then k1 else k2)) |||
                          ((Nat.xor na nb <<< (if d1 = true then k2 else k1)) % U32.base)) vy ∧ h' = h2 := by
                        rcases xorRotrFnOf?_inv_w hxr with ⟨hk1, hk2, rfl⟩ | ⟨hk1, hk2, rfl⟩
                        · obtain ⟨hru, hh'⟩ := C.u32.xor_rotr12 na nb _ _ h2 vy h' hna hnb
                            (by simpa [instanceName, Instance.symbol] using hcal)
                          exact ⟨by rwa [hk1, hk2], hh'⟩
                        · obtain ⟨hru, hh'⟩ := C.u32.xor_rotr7 na nb _ _ h2 vy h' hna hnb
                            (by simpa [instanceName, Instance.symbol] using hcal)
                          exact ⟨by rwa [hk1, hk2], hh'⟩
                      obtain ⟨hvyU, hh'⟩ := hvyXR; subst h'
                      let vxor := Peephole.u32ValOfNat F (Nat.xor na nb)
                      have hvxor : isU32Val (Nat.xor na nb) vxor :=
                        Peephole.isU32Val_u32ValOfNat (show Nat.xor na nb < U32.base from
                          Nat.xor_lt_two_pow (n := 32) (isU32Val_lt hna) (isU32Val_lt hnb))
                      obtain ⟨_, _, hmkXor⟩ := C.xor_mk na nb _ _ vxor h2 hna hnb hvxor
                      have evXor : EvalExprSplit world isUserOrJpName u locals
                          (qualifyExprF F (.call "UInt32::xor" (some []) [a, b])) h vxor h2 := by
                        simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                          Aiur.Generic.Expr.map, show qualifyName "UInt32::xor" = "UInt32::xor" from rfl]
                        exact .callOther (by decide) (.cons evA (.cons evB .nil))
                          (by simpa [instanceName, Instance.symbol] using hmkXor.toEvalFn)
                      have hsafeB1 := hsafe.2 vxor h2 [(nm, vxor)] evXor (hmatchBind nm vxor h2)
                      have hsafeV1P := u32ExprSafeSplit_to_peephole hpV1 huV1.1 hpoB.1 huV1.2 hsafeB1.1
                      have evNm1 : EvalExprN world 0 [] ((nm, vxor) :: locals) (qualifyExprF F (vE nm)) h2 vxor h2 := by
                        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var (by simp)
                      have hce1 := constEnvOk_cons_not_mem_w (v := vxor) hce hnotNm
                      obtain ⟨nx1, v1, d1', hnx1, ev1N, hv1⟩ := evalExprN_shift_mk_w C hs1 hlB.1 hsafeV1P hce1 evNm1
                      have hnx1Eq := Peephole.isU32Val_unique (Peephole.fieldCompatible_toU32Compatible C.fc) hvxor hnx1; subst hnx1Eq
                      have ev1 := toSplitNoU hpV1 huV1.1 hpoB.1 ev1N
                      have hsafeB2 := hsafeB1.2 v1 h2 [(s1, v1)] ev1 (hmatchBind s1 v1 h2)
                      have hsafeV2P := u32ExprSafeSplit_to_peephole hpV2 huV2.1 hpoB.2.1 huV2.2 hsafeB2.1
                      have evNm2 : EvalExprN world 0 [] ((s1, v1) :: (nm, vxor) :: locals) (qualifyExprF F (vE nm)) h2 vxor h2 := by
                        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                        exact .var (by simp [beq_false_of_ne hs1NeNm])
                      have hce2 := constEnvOk_cons_not_mem_w (v := v1) hce1 hnotS1'
                      obtain ⟨nx2, v2, d2', hnx2, ev2N, hv2⟩ := evalExprN_shift_mk_w C hs2 hlB.2.1 hsafeV2P hce2 evNm2
                      have hnx2Eq := Peephole.isU32Val_unique (Peephole.fieldCompatible_toU32Compatible C.fc) hvxor hnx2; subst hnx2Eq
                      have ev2 := toSplitNoU hpV2 huV2.1 hpoB.2.1 ev2N
                      have hvar1 : EvalExprSplit world isUserOrJpName u ((s2, v2) :: (s1, v1) :: (nm, vxor) :: locals)
                          (qualifyExprF F (vE s1)) h2 v1 h2 := by
                        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
                        exact .var (by simp [beq_false_of_ne hs1NeS2.symm])
                      have hvar2 : EvalExprSplit world isUserOrJpName u ((s2, v2) :: (s1, v1) :: (nm, vxor) :: locals)
                          (qualifyExprF F (vE s2)) h2 v2 h2 := by
                        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var (by simp)
                      refine ⟨vxor, v1, v2, evXor, ev1, ev2, ?_⟩
                      simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                        Aiur.Generic.Expr.map, show qualifyName "UInt32::or" = "UInt32::or" from rfl]
                      cases d1 <;> cases d2
                      · exact absurd rfl hdNe
                      · simp only [Bool.false_eq_true, ↓reduceIte] at hv1 hv2 hvyU
                        rcases isVarPair_inv_w hvp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · obtain ⟨_, _, hmk⟩ := C.or_mk _ _ v1 v2 vy h2 hv1 hv2 (by rwa [nat_lor_comm_w])
                          exact .callOther (by decide) (.cons hvar1 (.cons hvar2 .nil))
                            (by simpa [instanceName, Instance.symbol] using hmk.toEvalFn)
                        · obtain ⟨_, _, hmk⟩ := C.or_mk _ _ v2 v1 vy h2 hv2 hv1 hvyU
                          exact .callOther (by decide) (.cons hvar2 (.cons hvar1 .nil))
                            (by simpa [instanceName, Instance.symbol] using hmk.toEvalFn)
                      · simp only [↓reduceIte, Bool.false_eq_true] at hv1 hv2 hvyU
                        rcases isVarPair_inv_w hvp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · obtain ⟨_, _, hmk⟩ := C.or_mk _ _ v1 v2 vy h2 hv1 hv2 hvyU
                          exact .callOther (by decide) (.cons hvar1 (.cons hvar2 .nil))
                            (by simpa [instanceName, Instance.symbol] using hmk.toEvalFn)
                        · obtain ⟨_, _, hmk⟩ := C.or_mk _ _ v2 v1 vy h2 hv2 hv1 (by rwa [nat_lor_comm_w])
                          exact .callOther (by decide) (.cons hvar2 (.cons hvar1 .nil))
                            (by simpa [instanceName, Instance.symbol] using hmk.toEvalFn)
                      · exact absurd rfl hdNe
                    split at h4
                    · next y rhs rest =>
                      simp only [Peephole.isSimpleExpr, Bool.and_eq_true] at hsB
                      cases hor : Peephole.matchOr rhs with
                      | none => simp [hor] at h4
                      | some po =>
                        rcases po with ⟨o1, o2⟩; rw [hor] at h4; dsimp only at h4
                        have horEq := matchOr_inv_w hor; subst horEq
                        split at h4
                        · next hcond =>
                          simp only [Option.some.injEq] at h4; subst h4
                          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
                          obtain ⟨⟨⟨hvp, hnmOk⟩, hs1Ok⟩, hs2Ok⟩ := hcond
                          have hRestAgree : ∀ (vy v2 v1 vxor : SourceValue F) x, Peephole.occursFree x rest = true →
                              ((y, vy) :: (s2, v2) :: (s1, v1) :: (nm, vxor) :: locals).find? (·.1 == x) =
                              ((y, vy) :: locals).find? (·.1 == x) := by
                            intro vy v2 v1 vxor x hx; by_cases hxy : y = x
                            · subst hxy; simp
                            · have hneS2 : s2 ≠ x := by rcases hs2Ok with rfl | hnf; exact hxy; intro heq; subst heq; rw [hx] at hnf; cases hnf
                              have hneS1 : s1 ≠ x := by rcases hs1Ok with rfl | hnf; exact hxy; intro heq; subst heq; rw [hx] at hnf; cases hnf
                              have hneNm : nm ≠ x := by rcases hnmOk with rfl | hnf; exact hxy; intro heq; subst heq; rw [hx] at hnf; cases hnf
                              simp [beq_false_of_ne hxy, beq_false_of_ne hneS2, beq_false_of_ne hneS1, beq_false_of_ne hneNm]
                          refine ⟨fun r h' ev => ?_, ⟨hsafeXR, fun vy hm bs evXR hmp => ?_⟩⟩
                          · rw [letE, qualifyExprF_letBind] at ev
                            obtain ⟨vy, hm, evXR, evRest⟩ := evalExprSplit_let_bind_inv ev
                            obtain ⟨vxor, v1, v2, evXor, ev1, ev2, evOr⟩ := buildXorOr hvp evXR
                            have evRest' := evalExprSplit_localsAgree hsB.2.2.2 (fun x hx => (hRestAgree vy v2 v1 vxor x hx).symm) evRest
                            rw [qualifyExprF_letBind, qualifyExprF_letBind, qualifyExprF_letBind, qualifyExprF_letBind]
                            exact .letValue (bindings := [(nm, vxor)]) evXor (by simp [World.matchPattern, matchPatternWith])
                              (.letValue (bindings := [(s1, v1)]) ev1 (by simp [World.matchPattern, matchPatternWith])
                                (.letValue (bindings := [(s2, v2)]) ev2 (by simp [World.matchPattern, matchPatternWith])
                                  (.letValue (bindings := [(y, vy)]) evOr (by simp [World.matchPattern, matchPatternWith]) evRest')))
                          · simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
                              matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hmp; subst hmp
                            obtain ⟨vxor, v1, v2, evXor, ev1, ev2, evOr⟩ := buildXorOr hvp evXR
                            have hsfR := (((hsafe.2 vxor hm [(nm, vxor)] evXor (hmatchBind nm vxor hm)).2
                              v1 hm [(s1, v1)] ev1 (hmatchBind s1 v1 hm)).2
                              v2 hm [(s2, v2)] ev2 (hmatchBind s2 v2 hm)).2
                              vy hm [(y, vy)] evOr (hmatchBind y vy hm)
                            exact u32ExprSafeSplit_localsAgree hsB.2.2.2 (hRestAgree vy v2 v1 vxor) hsfR
                        · cases h4
                    · cases hor : Peephole.matchOr body2 with
                      | none => simp [hor] at h4
                      | some po =>
                        rcases po with ⟨o1, o2⟩; rw [hor] at h4; dsimp only at h4
                        have horEq := matchOr_inv_w hor; subst horEq
                        split at h4
                        · next hvp =>
                          simp only [Option.some.injEq] at h4; subst h4
                          refine ⟨fun r h' ev => ?_, hsafeXR⟩
                          obtain ⟨vxor, v1, v2, evXor, ev1, ev2, evOr⟩ := buildXorOr hvp ev
                          rw [qualifyExprF_letBind, qualifyExprF_letBind, qualifyExprF_letBind]
                          exact .letValue (bindings := [(nm, vxor)]) evXor (by simp [World.matchPattern, matchPatternWith])
                            (.letValue (bindings := [(s1, v1)]) ev1 (by simp [World.matchPattern, matchPatternWith])
                              (.letValue (bindings := [(s2, v2)]) ev2 (by simp [World.matchPattern, matchPatternWith]) evOr))
                        · cases h4
              · cases h4
          · cases h4
        | none =>
          rw [h4] at htr
          unfold Peephole.tryFuseLetXorRotrHalf at htr
          cases hx : Peephole.matchXor val with
          | none => simp [hx] at htr
          | some pab =>
            rcases pab with ⟨a, b⟩; rw [hx] at htr; dsimp only at htr
            have hvEq := matchXor_inv_w hx; subst hvEq
            have buildHalf : ∀ {e1 e2 kShr kShl xfn},
                Peephole.matchRotPair env e1 e2 = some (vE nm, kShr, kShl) →
                Peephole.xorRotrFnOf? kShr kShl = some xfn →
                Peephole.isSimpleExpr (.call "UInt32::or" (some []) [e1, e2]) = true →
                Peephole.literalsBounded (.call "UInt32::or" (some []) [e1, e2]) = true →
                noPolyCalls (.call "UInt32::or" (some []) [e1, e2]) = true →
                peepholeArgsClean isUserOrJpName (.call "UInt32::or" (some []) [e1, e2]) = true →
                (∀ vxor hm, EvalExprSplit world isUserOrJpName u locals
                  (qualifyExprF F (.call "UInt32::xor" (some []) [a, b])) h vxor hm →
                  U32ExprSafeSplit world isUserOrJpName u (.call "UInt32::or" (some []) [e1, e2]) ((nm, vxor) :: locals) hm) →
                (∀ vy h', EvalExprSplit world isUserOrJpName u locals (qualifyExprF F (callE xfn [a, b])) h vy h' →
                  ∃ vxor,
                    EvalExprSplit world isUserOrJpName u locals (qualifyExprF F (.call "UInt32::xor" (some []) [a, b])) h vxor h' ∧
                    EvalExprSplit world isUserOrJpName u ((nm, vxor) :: locals)
                      (qualifyExprF F (.call "UInt32::or" (some []) [e1, e2])) h' vy h') ∧
                U32ExprSafeSplit world isUserOrJpName u (callE xfn [a, b]) locals h := by
              intro e1 e2 kShr kShl xfn hrp hxr hsOr hlOr hpoOr hcOr hsafeOr
              refine ⟨fun vy h' evXR => ?_, ⟨hsafe.1.1, fun _ vs h' evA => hsafe.1.2 (by decide) vs h' evA⟩⟩
              have hqX : qualifyName xfn = xfn := by rcases xorRotrFnOf?_inv_w hxr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
              have hNotUX : isUserOrJpName xfn = false := by rcases xorRotrFnOf?_inv_w hxr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
              simp only [callE, qualifyExprF, qualifyExpr, Option.map_some, List.map_nil,
                List.map_cons, Aiur.Generic.Expr.map, hqX] at evXR
              obtain ⟨ws, h2, hargs, hcal⟩ := evalExprSplit_callOther_inv
                (by simpa [instanceName, Instance.symbol] using hNotUX) evXR
              cases hargs with | cons evA t1 =>
              cases t1 with | cons evB t2 =>
              cases t2
              have hallAB := hsafe.1.2 (by decide) [_, _] h2 (.cons evA (.cons evB .nil))
              obtain ⟨na, hna⟩ := hallAB _ List.mem_cons_self
              obtain ⟨nb, hnb⟩ := hallAB _ (List.mem_cons_of_mem _ List.mem_cons_self)
              have hvyXR : isU32Val ((Nat.xor na nb >>> kShr) ||| ((Nat.xor na nb <<< kShl) % U32.base)) vy ∧ h' = h2 := by
                rcases xorRotrFnOf?_inv_w hxr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                · exact C.u32.xor_rotr12 na nb _ _ h2 vy h' hna hnb (by simpa [instanceName, Instance.symbol] using hcal)
                · exact C.u32.xor_rotr7 na nb _ _ h2 vy h' hna hnb (by simpa [instanceName, Instance.symbol] using hcal)
              obtain ⟨hvyU, hh'⟩ := hvyXR; subst h'
              let vxor := Peephole.u32ValOfNat F (Nat.xor na nb)
              have hvxor : isU32Val (Nat.xor na nb) vxor :=
                Peephole.isU32Val_u32ValOfNat (show Nat.xor na nb < U32.base from
                  Nat.xor_lt_two_pow (n := 32) (isU32Val_lt hna) (isU32Val_lt hnb))
              obtain ⟨_, _, hmkXor⟩ := C.xor_mk na nb _ _ vxor h2 hna hnb hvxor
              have evXor : EvalExprSplit world isUserOrJpName u locals
                  (qualifyExprF F (.call "UInt32::xor" (some []) [a, b])) h vxor h2 := by
                simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                  Aiur.Generic.Expr.map, show qualifyName "UInt32::xor" = "UInt32::xor" from rfl]
                exact .callOther (by decide) (.cons evA (.cons evB .nil))
                  (by simpa [instanceName, Instance.symbol] using hmkXor.toEvalFn)
              have hpOr := Peephole.isPlainExpr_of_isSimpleExpr hsOr
              simp only [peepholeArgsClean, takesU32Args_or, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hcOr
              have huOr : noUserCalls isUserOrJpName (.call "UInt32::or" (some []) [e1, e2]) = true := by
                simp [noUserCalls, isUserOrJpName_or, hcOr.1.1]
              have hsafeOrP := u32ExprSafeSplit_to_peephole hpOr huOr hpoOr hcOr.1.2 (hsafeOr vxor h2 evXor)
              have hlOrArgs := Peephole.literalsBounded_call_args hlOr
              simp only [Peephole.literalsBoundedList, Bool.and_eq_true] at hlOrArgs
              have evNm : EvalExprN world 0 [] ((nm, vxor) :: locals) (qualifyExprF F (vE nm)) h2 vxor h2 := by
                simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]; exact .var (by simp)
              have hce1 := constEnvOk_cons_not_mem_w (v := vxor) hce hnotNm
              obtain ⟨_, hsh⟩ := matchRotPair_inv_w hrp
              refine ⟨vxor, evXor, ?_⟩
              rcases hsh with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
              · obtain ⟨nx1, v1, d1', hnx1, ev1N, hv1⟩ := evalExprN_shift_mk_w C hs1 hlOrArgs.1 hsafeOrP.1.1 hce1 evNm
                have hnx1Eq := Peephole.isU32Val_unique (Peephole.fieldCompatible_toU32Compatible C.fc) hvxor hnx1; subst hnx1Eq
                have hsafeE2P := (hsafeOrP.1.2 _ v1 h2 ev1N).1
                obtain ⟨nx2, v2, d2', hnx2, ev2N, hv2⟩ := evalExprN_shift_mk_w C hs2 hlOrArgs.2.1 hsafeE2P hce1 evNm
                have hnx2Eq := Peephole.isU32Val_unique (Peephole.fieldCompatible_toU32Compatible C.fc) hvxor hnx2; subst hnx2Eq
                simp only [↓reduceIte, Bool.false_eq_true] at hv1 hv2
                obtain ⟨dOr, hdOr, hmkOr⟩ := C.or_mk _ _ v1 v2 vy h2 hv1 hv2 hvyU
                have evOrN : EvalExprN world (max (max d1' d2') dU32) [] ((nm, vxor) :: locals)
                    (qualifyExprF F (.call "UInt32::or" (some []) [e1, e2])) h2 vy h2 := by
                  simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                    Aiur.Generic.Expr.map, show qualifyName "UInt32::or" = "UInt32::or" from rfl]
                  exact .call (lt_of_lt_of_le hdOr (Nat.le_max_right _ _))
                    (.cons (ev1N.mono (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
                      (.cons (ev2N.mono (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) .nil))
                    (by simpa [instanceName, Instance.symbol] using hmkOr)
                exact toSplitNoU hpOr huOr hpoOr evOrN
              · obtain ⟨nx1, v1, d1', hnx1, ev1N, hv1⟩ := evalExprN_shift_mk_w C hs1 hlOrArgs.1 hsafeOrP.1.1 hce1 evNm
                have hnx1Eq := Peephole.isU32Val_unique (Peephole.fieldCompatible_toU32Compatible C.fc) hvxor hnx1; subst hnx1Eq
                have hsafeE2P := (hsafeOrP.1.2 _ v1 h2 ev1N).1
                obtain ⟨nx2, v2, d2', hnx2, ev2N, hv2⟩ := evalExprN_shift_mk_w C hs2 hlOrArgs.2.1 hsafeE2P hce1 evNm
                have hnx2Eq := Peephole.isU32Val_unique (Peephole.fieldCompatible_toU32Compatible C.fc) hvxor hnx2; subst hnx2Eq
                simp only [↓reduceIte, Bool.false_eq_true] at hv1 hv2
                obtain ⟨dOr, hdOr, hmkOr⟩ := C.or_mk _ _ v1 v2 vy h2 hv1 hv2 (by rwa [nat_lor_comm_w])
                have evOrN : EvalExprN world (max (max d1' d2') dU32) [] ((nm, vxor) :: locals)
                    (qualifyExprF F (.call "UInt32::or" (some []) [e1, e2])) h2 vy h2 := by
                  simp only [qualifyExprF, qualifyExpr, Option.map_some, List.map_nil, List.map_cons,
                    Aiur.Generic.Expr.map, show qualifyName "UInt32::or" = "UInt32::or" from rfl]
                  exact .call (lt_of_lt_of_le hdOr (Nat.le_max_right _ _))
                    (.cons (ev1N.mono (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
                      (.cons (ev2N.mono (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) .nil))
                    (by simpa [instanceName, Instance.symbol] using hmkOr)
                exact toSplitNoU hpOr huOr hpoOr evOrN
            split at htr
            · next y rhs rest =>
              simp only [Peephole.isSimpleExpr, Peephole.literalsBounded, noPolyCalls,
                peepholeArgsClean, Bool.and_eq_true] at hsB hlB hpoB hcB
              cases hor : Peephole.matchOr rhs with
              | none => simp [hor] at htr
              | some po =>
                rcases po with ⟨e1, e2⟩; rw [hor] at htr; dsimp only at htr
                have horEq := matchOr_inv_w hor; subst horEq
                cases hrp : Peephole.matchRotPair env e1 e2 with
                | none => simp [hrp] at htr
                | some tr =>
                  rcases tr with ⟨x, kShr, kShl⟩; rw [hrp] at htr; dsimp only at htr
                  split at htr
                  · cases htr
                  · next hchk =>
                    have hxNm : x = vE nm := by by_contra hneq; apply hchk; simp [beq_false_of_ne hneq]
                    have hnmOk : nm = y ∨ Peephole.occursFree nm rest = false := by
                      by_cases hny : nm = y
                      · exact Or.inl hny
                      · right; cases h0 : Peephole.occursFree nm rest with
                        | false => rfl
                        | true => exfalso; apply hchk; simp [hxNm, beq_false_of_ne hny, h0]
                    subst hxNm
                    cases hxr : Peephole.xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at htr
                    | some xfn =>
                      rw [hxr] at htr; simp only [Option.some.injEq] at htr; subst htr
                      have hRestAgree : ∀ (vy vxor : SourceValue F) z, Peephole.occursFree z rest = true →
                          ((y, vy) :: (nm, vxor) :: locals).find? (·.1 == z) = ((y, vy) :: locals).find? (·.1 == z) := by
                        intro vy vxor z hz; by_cases hzy : y = z
                        · subst hzy; simp
                        · have hneNm : nm ≠ z := by rcases hnmOk with rfl | hnf; exact hzy; intro heq; subst heq; rw [hz] at hnf; cases hnf
                          simp [beq_false_of_ne hzy, beq_false_of_ne hneNm]
                      obtain ⟨hMk, hSafeXR⟩ := buildHalf hrp hxr hsB.1.2 hlB.1 hpoB.1 hcB.1
                        (fun vxor hm evXor => (hsafe.2 vxor hm [(nm, vxor)] evXor (hmatchBind nm vxor hm)).1)
                      refine ⟨fun r h' ev => ?_, ⟨hSafeXR, fun vy hm bs evXR hmp => ?_⟩⟩
                      · rw [letE, qualifyExprF_letBind] at ev
                        obtain ⟨vy, hm, evXR, evRest⟩ := evalExprSplit_let_bind_inv ev
                        obtain ⟨vxor, evXor, evOr⟩ := hMk vy hm evXR
                        have evRest' := evalExprSplit_localsAgree hsB.2 (fun z hz => (hRestAgree vy vxor z hz).symm) evRest
                        rw [qualifyExprF_letBind, qualifyExprF_letBind]
                        exact .letValue (bindings := [(nm, vxor)]) evXor (by simp [World.matchPattern, matchPatternWith])
                          (.letValue (bindings := [(y, vy)]) evOr (by simp [World.matchPattern, matchPatternWith]) evRest')
                      · simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
                          matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hmp; subst hmp
                        obtain ⟨vxor, evXor, evOr⟩ := hMk vy hm evXR
                        have hsfR := (hsafe.2 vxor hm [(nm, vxor)] evXor (hmatchBind nm vxor hm)).2
                          vy hm [(y, vy)] evOr (hmatchBind y vy hm)
                        exact u32ExprSafeSplit_localsAgree hsB.2 (hRestAgree vy vxor) hsfR
            · cases hor : Peephole.matchOr body with
              | none => simp [hor] at htr
              | some po =>
                rcases po with ⟨e1, e2⟩; rw [hor] at htr; dsimp only at htr
                have horEq := matchOr_inv_w hor; subst horEq
                cases hrp : Peephole.matchRotPair env e1 e2 with
                | none => simp [hrp] at htr
                | some tr =>
                  rcases tr with ⟨x, kShr, kShl⟩; rw [hrp] at htr; dsimp only at htr
                  split at htr
                  · cases htr
                  · next hchk =>
                    have hxNm : x = vE nm := by by_contra hneq; apply hchk; simp [beq_false_of_ne hneq]
                    subst hxNm
                    cases hxr : Peephole.xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at htr
                    | some xfn =>
                      rw [hxr] at htr; simp only [Option.some.injEq] at htr; subst htr
                      obtain ⟨hMk, hSafeXR⟩ := buildHalf hrp hxr hsB hlB hpoB hcB
                        (fun vxor hm evXor => hsafe.2 vxor hm [(nm, vxor)] evXor (hmatchBind nm vxor hm))
                      refine ⟨fun r h' ev => ?_, hSafeXR⟩
                      obtain ⟨vxor, evXor, evOr⟩ := hMk r h' ev
                      rw [qualifyExprF_letBind]
                      exact .letValue (bindings := [(nm, vxor)]) evXor (by simp [World.matchPattern, matchPatternWith]) evOr

mutual

/-- Phase 1 (`Peephole.fuseExpr`) backward simulation and `U32ExprSafeSplit` preservation at
exact user-call depth `u`: invokes `Peephole.evalExprN_of_fuseExpr` and
`Peephole.u32ExprSafe_fuseExpr` directly as black boxes on every `tryFuseCall` rewrite! -/
private theorem fuseExprSplit_sound_and_safe {world : World F} {dU32 u : Nat}
    (C : Peephole.PeepholeContracts world dU32) :
    ∀ {env : Peephole.ConstEnv} {bound : List String} {e : Lower.Expr}
      {locals : Environment F Nat} {h : Heap F},
      Peephole.isSimpleExpr e = true →
      Peephole.literalsBounded e = true →
      Peephole.noLetShadow bound e = true →
      noPolyCalls e = true →
      peepholeArgsClean isUserOrJpName e = true →
      (∀ x, x ∈ env.map Prod.fst → x ∈ bound) →
      Peephole.ConstEnvOk env locals →
      U32ExprSafeSplit world isUserOrJpName u e locals h →
      (∀ r h', EvalExprSplit world isUserOrJpName u locals (qualifyExprF F (Peephole.fuseExpr env e)) h r h' →
        EvalExprSplit world isUserOrJpName u locals (qualifyExprF F e) h r h') ∧
      U32ExprSafeSplit world isUserOrJpName u (Peephole.fuseExpr env e) locals h
  | _, _, .control .., _, _, hs, _, _, _, _, _, _, _
  | _, _, .global .., _, _, hs, _, _, _, _, _, _, _ => by simp [Peephole.isSimpleExpr] at hs
  | _, _, .literal _, _, _, _, _, _, _, _, _, _, _ => ⟨fun _ _ ev => ev, trivial⟩
  | _, _, .var _, _, _, _, _, _, _, _, _, _, _ => ⟨fun _ _ ev => ev, trivial⟩
  | _, _, .tuple xs, _, _, hs, hl, hn, hpo, hc, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseListSplit_sound_and_safe C hs hl hn hpo hc hsub hce hsafe
    refine ⟨fun _ _ ev => ?_, ihS⟩
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple items => exact .tuple (ihE _ _ items)
  | _, _, .array xs, _, _, hs, hl, hn, hpo, hc, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseListSplit_sound_and_safe C hs hl hn hpo hc hsub hce hsafe
    refine ⟨fun _ _ ev => ?_, ihS⟩
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array items => exact .array (ihE _ _ items)
  | _, _, .construct _ _ _ xs, _, _, hs, hl, hn, hpo, hc, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseListSplit_sound_and_safe C hs hl hn hpo hc hsub hce hsafe
    refine ⟨fun _ _ ev => ?_, ihS⟩
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct items => exact .construct (ihE _ _ items)
  | _, _, .constructAs _ _ _ xs, _, _, hs, hl, hn, hpo, hc, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseListSplit_sound_and_safe C hs hl hn hpo hc hsub hce hsafe
    refine ⟨fun _ _ ev => ?_, ihS⟩
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | constructAs items => exact .constructAs (ihE _ _ items)
  | _, _, .record _ xs, _, _, hs, hl, hn, hpo, hc, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseListSplit_sound_and_safe C hs hl hn hpo hc hsub hce hsafe
    refine ⟨fun _ _ ev => ?_, ihS⟩
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | record items => exact .record (ihE _ _ items)
  | _, _, .update _ xs, _, _, hs, hl, hn, hpo, hc, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseListSplit_sound_and_safe C hs hl hn hpo hc hsub hce hsafe
    refine ⟨fun _ _ ev => ?_, ihS⟩
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | update items up => exact .update (ihE _ _ items) up
  | _, _, .builtin _ xs, _, _, hs, hl, hn, hpo, hc, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseListSplit_sound_and_safe C hs hl hn hpo hc hsub hce hsafe
    refine ⟨fun _ _ ev => ?_, ihS⟩
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin items a => exact .builtin (ihE _ _ items) a
  | _, _, .repeat x _, _, _, hs, hl, hn, hpo, hc, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseExprSplit_sound_and_safe C (e := x) hs hl hn hpo hc hsub hce hsafe
    refine ⟨fun _ _ ev => ?_, ihS⟩
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item => exact .«repeat» (ihE _ _ item)
  | _, _, .index x _, _, _, hs, hl, hn, hpo, hc, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseExprSplit_sound_and_safe C (e := x) hs hl hn hpo hc hsub hce hsafe
    refine ⟨fun _ _ ev => ?_, ihS⟩
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item p => exact .index (ihE _ _ item) p
  | _, _, .slice x _ _, _, _, hs, hl, hn, hpo, hc, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseExprSplit_sound_and_safe C (e := x) hs hl hn hpo hc hsub hce hsafe
    refine ⟨fun _ _ ev => ?_, ihS⟩
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item s => exact .slice (ihE _ _ item) s
  | _, _, .member x _, _, _, hs, hl, hn, hpo, hc, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseExprSplit_sound_and_safe C (e := x) hs hl hn hpo hc hsub hce hsafe
    refine ⟨fun _ _ ev => ?_, ihS⟩
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item p => exact .member (ihE _ _ item) p
  | _, _, .project x _, _, _, hs, hl, hn, hpo, hc, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseExprSplit_sound_and_safe C (e := x) hs hl hn hpo hc hsub hce hsafe
    refine ⟨fun _ _ ev => ?_, ihS⟩
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item p => exact .project (ihE _ _ item) p
  | _, _, .store x, _, _, hs, hl, hn, hpo, hc, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseExprSplit_sound_and_safe C (e := x) hs hl hn hpo hc hsub hce hsafe
    refine ⟨fun _ _ ev => ?_, ihS⟩
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item => exact .store (ihE _ _ item)
  | _, _, .load x, _, _, hs, hl, hn, hpo, hc, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseExprSplit_sound_and_safe C (e := x) hs hl hn hpo hc hsub hce hsafe
    refine ⟨fun _ _ ev => ?_, ihS⟩
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item l => exact .load (ihE _ _ item) l
  | _, _, .hint _ x _, _, _, hs, hl, hn, hpo, hc, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseExprSplit_sound_and_safe C (e := x) hs hl hn hpo hc hsub hce hsafe
    refine ⟨fun _ _ ev => ?_, ihS⟩
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item t => exact .hint (ihE _ _ item) t
  | _, _, .neg x, _, _, hs, hl, hn, hpo, hc, hsub, hce, hsafe => by
    obtain ⟨ihE, ihS⟩ := fuseExprSplit_sound_and_safe C (e := x) hs hl hn hpo hc hsub hce hsafe
    refine ⟨fun _ _ ev => ?_, ihS⟩
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item o => exact .neg (ihE _ _ item) o
  | _, _, .binary _ l r, _, _, hs, hl, hn, hpo, hc, hsub, hce, hsafe => by
    simp only [Peephole.isSimpleExpr, Peephole.literalsBounded, Peephole.noLetShadow,
      noPolyCalls, peepholeArgsClean, Bool.and_eq_true] at hs hl hn hpo hc
    obtain ⟨ihLE, ihLS⟩ := fuseExprSplit_sound_and_safe C hs.1 hl.1 hn.1 hpo.1 hc.1 hsub hce hsafe.1
    refine ⟨fun _ _ ev => ?_, ⟨ihLS, fun vl h1 evL' => ?_⟩⟩
    · simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      cases ev with
      | binary evL' evR' op =>
        have evL := ihLE _ _ evL'
        obtain ⟨ihRE, _⟩ := fuseExprSplit_sound_and_safe C hs.2 hl.2 hn.2 hpo.2 hc.2 hsub hce (hsafe.2 _ _ evL)
        exact .binary evL (ihRE _ _ evR') op
    · have evL := ihLE vl h1 evL'
      exact (fuseExprSplit_sound_and_safe C hs.2 hl.2 hn.2 hpo.2 hc.2 hsub hce (hsafe.2 vl h1 evL)).2
  | env, bound, .call nm ts xs, locals, h, hs, hl, hn, hpo, hc, hsub, hce, hsafe => by
    simp only [noPolyCalls, peepholeArgsClean, Bool.and_eq_true] at hpo hc
    have htrSplit : Peephole.tryFuseCall env nm ts (Peephole.fuseList env xs) = none ∨
        ∃ e', Peephole.tryFuseCall env nm ts (Peephole.fuseList env xs) = some e' := by
      cases h0 : Peephole.tryFuseCall env nm ts (Peephole.fuseList env xs) with
      | none => exact Or.inl rfl
      | some e' => exact Or.inr ⟨e', rfl⟩
    rcases htrSplit with hnone | ⟨e', hsome⟩
    · obtain ⟨ihXsE, ihXsS⟩ := fuseListSplit_sound_and_safe C hs (Peephole.literalsBounded_call_args hl)
        hn hpo.2 hc.2 hsub hce hsafe.1
      simp only [Peephole.fuseExpr, hnone, Option.getD_none]
      refine ⟨fun r h' ev => ?_, ⟨ihXsS, fun ht vs h' evA => hsafe.2 ht vs h' (ihXsE vs h' evA)⟩⟩
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      rw [map_qualifyExprF] at ev ⊢
      cases ev with
      | callUser hlt husr items cal => exact .callUser hlt husr (ihXsE _ _ items) cal
      | callOther hnot items cal => exact .callOther hnot (ihXsE _ _ items) cal
    · -- Active call fusion! `nm` has `takesU32Args nm = true`, so invoke
      -- `Peephole.evalExprN_of_fuseExpr` and `Peephole.u32ExprSafe_fuseExpr` as black boxes!
      have ht := (tryFuseCall_preserves_w hsome).1
      have hNotU := isUserOrJpName_false_of_takesU32Args ht
      have hCleanArgs := hc.1
      simp only [ht, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hCleanArgs
      have hPlain : isPlainExpr (.call nm ts xs) = true := Peephole.isPlainExpr_of_isSimpleExpr hs
      have hNoU : noUserCalls isUserOrJpName (.call nm ts xs) = true := by
        simp [noUserCalls, hNotU, hCleanArgs.1]
      have hNoM : noMatchTakesU32Args (.call nm ts xs) = true := hCleanArgs.2
      have hPoly : noPolyCalls (.call nm ts xs) = true := by simp [noPolyCalls, hpo.1, hpo.2]
      have hSafeP := u32ExprSafeSplit_to_peephole hPlain hNoU hPoly hNoM hsafe
      refine ⟨fun r h' ev => ?_, u32ExprSafeSplit_of_peephole (Peephole.u32ExprSafe_fuseExpr C hs hl hn hsub hce hSafeP)⟩
      obtain ⟨d0, evN⟩ := ev.toEvalExprN
      obtain ⟨_, _, evOrigN⟩ := Peephole.evalExprN_of_fuseExpr C hs hl hn hsub hce hSafeP evN
      exact EvalExprSplit.ofNoUserCalls u hPlain hNoU hPoly evOrigN
  | env, bound, .letValue p v b, locals, h, hs, hl, hn, hpo, hc, hsub, hce, hsafe => by
    simp only [Peephole.isSimpleExpr, Peephole.literalsBounded, Peephole.noLetShadow,
      noPolyCalls, peepholeArgsClean, Bool.and_eq_true] at hs hl hn hpo hc
    obtain ⟨ihVE, ihVS⟩ := fuseExprSplit_sound_and_safe C hs.1.2 hl.1 hn.1.2 hpo.1 hc.1 hsub hce hsafe.1
    have hpresV := Peephole.fuseExpr_preserves env bound hs.1.2 hl.1 hn.1.2
    have hpresV2 := fuseExpr_preserves_split env v
    cases p with
    | bind nm =>
      simp only [Peephole.fuseExpr]
      set v' := Peephole.fuseExpr env v
      set env' : Peephole.ConstEnv :=
        match Peephole.extractU32Const? env v' with
        | some k => (nm, k) :: Peephole.envRemove [nm] env
        | none => Peephole.envRemove [nm] env
      set b' := Peephole.fuseExpr env' b
      have hsub' : ∀ x, x ∈ env'.map Prod.fst → x ∈ nm :: bound := by
        intro x hx; unfold env' at hx
        cases hex : Peephole.extractU32Const? env v' with
        | none => rw [hex] at hx; exact List.mem_cons_of_mem _ (hsub x (envRemove_mem_sub_w hx))
        | some k =>
          rw [hex] at hx; simp only [List.map_cons, List.mem_cons] at hx
          rcases hx with rfl | htl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub x (envRemove_mem_sub_w htl))
      have hce' : ∀ vv h1, EvalExprSplit world isUserOrJpName u locals (qualifyExprF F v') h vv h1 →
          Peephole.ConstEnvOk env' ((nm, vv) :: locals) := by
        intro vv h1 evV'; unfold env'
        cases hex : Peephole.extractU32Const? env v' with
        | none => exact constEnvOk_append_remove_w (bs := [(nm, vv)]) hce rfl
        | some k =>
          obtain ⟨dV, evVN⟩ := evV'.toEvalExprN
          obtain ⟨hval, _⟩ := Peephole.evalExprN_extractU32Const?_sound C hex hpresV.2.1 hce evVN
          exact constEnvOk_cons_some_w hce hval
      have hpresB := Peephole.fuseExpr_preserves env' (nm :: bound) hs.2 hl.2 hn.2
      have hpresB2 := fuseExpr_preserves_split env' b
      have hsafeLet' : U32ExprSafeSplit world isUserOrJpName u (.letValue (.bind nm) v' b') locals h := by
        refine ⟨ihVS, fun vv h1 bs evV' hmp => ?_⟩
        simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hmp; subst hmp
        have evV := ihVE vv h1 evV'
        have hsafeB := hsafe.2 vv h1 [(nm, vv)] evV
          (by simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith])
        exact (fuseExprSplit_sound_and_safe C hs.2 hl.2 hn.2 hpo.2 hc.2 hsub' (hce' vv h1 evV') hsafeB).2
      have hnotNm : nm ∉ env.map Prod.fst := by
        intro hm; have hbm := hsub nm hm
        have h0 := hn.1.1; simp [Peephole.patBoundNames] at h0; exact h0 hbm
      have hnotS1 : ∀ s1 v1 s2 v2 b2,
          b' = .letValue (.bind s1) v1 (.letValue (.bind s2) v2 b2) → s1 ∉ env.map Prod.fst := by
        intro s1 v1 s2 v2 b2 hbEq hm
        have hbm := hsub s1 hm
        have hnb' : Peephole.noLetShadow (nm :: bound) b' = true := hpresB.2.2
        rw [hbEq] at hnb'
        simp only [Peephole.noLetShadow, Peephole.patBoundNames, List.all_cons, List.all_nil,
          Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hnb'
        have hct : (nm :: bound).contains s1 = true := List.contains_iff_mem.mpr (List.mem_cons_of_mem _ hbm)
        rw [hct] at hnb'; cases hnb'.1.1
      have liftLet' : ∀ r h',
          EvalExprSplit world isUserOrJpName u locals (qualifyExprF F (.letValue (.bind nm) v' b')) h r h' →
          EvalExprSplit world isUserOrJpName u locals (qualifyExprF F (.letValue (.bind nm) v b)) h r h' := by
        intro r h' ev
        simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map] at ev ⊢
        obtain ⟨vv, hm, evV', evB'⟩ := evalExprSplit_let_bind_inv ev
        have evV := ihVE vv hm evV'
        have hsafeB := hsafe.2 vv hm [(nm, vv)] evV
          (by simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith])
        obtain ⟨ihBE, _⟩ := fuseExprSplit_sound_and_safe C hs.2 hl.2 hn.2 hpo.2 hc.2 hsub' (hce' vv hm evV') hsafeB
        exact .letValue (bindings := [(nm, vv)]) evV (by simp [World.matchPattern, matchPatternWith]) (ihBE r h' evB')
      cases htr : Peephole.tryFuseLet env nm v' b' with
      | none => simp only [Option.getD_none]; exact ⟨liftLet', hsafeLet'⟩
      | some e' =>
        simp only [Option.getD_some]
        obtain ⟨hTrE, hTrS⟩ := evalExprSplit_of_tryFuseLet C htr hpresV.1 hpresB.1
          hpresV.2.1 hpresB.2.1 (hpresV2.1 hpo.1) (hpresB2.1 hpo.2)
          (hpresV2.2.2.2.2 hc.1) (hpresB2.2.2.2.2 hc.2) hnotNm hnotS1 hsafeLet' hce
        exact ⟨fun r h' ev => liftLet' r h' (hTrE r h' ev), hTrS⟩
    | literal _ | wildcard | tuple _ | array _ | construct _ _ _ =>
      have hsub' : ∀ (names : List String) x, x ∈ (Peephole.envRemove names env).map Prod.fst → x ∈ names ++ bound :=
        fun _ x hx => List.mem_append_right _ (hsub x (envRemove_mem_sub_w hx))
      refine ⟨fun r h' ev => ?_, ⟨ihVS, fun vv h1 bs evV' hmp => ?_⟩⟩
      · simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
        cases ev with
        | letValue evV' hmp evB' =>
          have evV := ihVE _ _ evV'
          have hnames := tb_matchPattern_names_of_simple (isSimplePat_iff_peephole.symm ▸ hs.1.1) hmp
          have hce' := constEnvOk_append_remove_w hce hnames
          obtain ⟨ihBE, _⟩ := fuseExprSplit_sound_and_safe C hs.2 hl.2 hn.2 hpo.2 hc.2 (hsub' _) hce' (hsafe.2 _ _ _ evV hmp)
          exact .letValue evV hmp (ihBE r h' evB')
      · have evV := ihVE vv h1 evV'
        have hnames := tb_matchPattern_names_of_simple (isSimplePat_iff_peephole.symm ▸ hs.1.1) hmp
        have hce' := constEnvOk_append_remove_w hce hnames
        exact (fuseExprSplit_sound_and_safe C hs.2 hl.2 hn.2 hpo.2 hc.2 (hsub' _) hce' (hsafe.2 vv h1 bs evV hmp)).2
    | global _ _ | load _ | orElse _ _ _ | «repeat» _ _ | record _ _ | constructAs _ _ _ _ =>
      simp [Peephole.isSimplePat] at hs
  | env, bound, .matchValue s arms, locals, h, hs, hl, hn, hpo, hc, hsub, hce, hsafe => by
    simp only [Peephole.isSimpleExpr, Peephole.literalsBounded, Peephole.noLetShadow,
      noPolyCalls, peepholeArgsClean, Bool.and_eq_true] at hs hl hn hpo hc
    obtain ⟨ihSE, ihSS⟩ := fuseExprSplit_sound_and_safe C hs.1 hl.1 hn.1 hpo.1 hc.1 hsub hce hsafe.1
    refine ⟨fun r h' ev => ?_, ⟨ihSS, fun vs h1 evS' => ?_⟩⟩
    · simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      cases ev with
      | matchValue evS' hsel evB' =>
        have evS := ihSE _ _ evS'
        have hselMap :
            ∀ (as : List (Lower.Pat × Lower.Expr)) (v : SourceValue F) (hm : Heap F)
              (bs : Environment F Nat) (bodyF : Aiur.Generic.Expr F) (loc : Environment F Nat),
              U32ArmsSafeSplit world isUserOrJpName u as loc hm v →
              SourceSemantics.selectArm world [] hm v
                ((Peephole.fuseArms env as).map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
                .ok (some (bs, bodyF)) →
              ∃ p b, (p, b) ∈ as ∧
                bodyF = qualifyExprF F (Peephole.fuseExpr (Peephole.envRemove (Peephole.patBoundNames p) env) b) ∧
                world.matchPattern [] hm (qualifyPatF F p) v = .ok (some bs) ∧
                U32ExprSafeSplit world isUserOrJpName u b (bs ++ loc) hm ∧
                SourceSemantics.selectArm world [] hm v
                  (as.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
                  .ok (some (bs, qualifyExprF F b)) := by
          intro as v hm bs bodyF loc hsafeA hsel0
          induction as with
          | nil => simp [Peephole.fuseArms, SourceSemantics.selectArm, pure, Except.pure] at hsel0
          | cons hd tl ih =>
            rcases hd with ⟨p, b⟩
            simp only [Peephole.fuseArms, List.map_cons, SourceSemantics.selectArm, bind, Except.bind] at hsel0 ⊢
            cases hmp : world.matchPattern [] hm (qualifyPatF F p) v with
            | error _ => simp [hmp] at hsel0
            | ok o => cases o with
              | some bs' =>
                simp only [hmp, pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel0 ⊢
                obtain ⟨rfl, rfl⟩ := hsel0
                exact ⟨p, b, List.mem_cons_self, rfl, hmp, hsafeA.1 _ hmp, rfl, rfl⟩
              | none =>
                simp only [hmp] at hsel0 ⊢
                obtain ⟨p', b', hm', hbf, hmp', hsf', hs'⟩ := ih (hsafeA.2 hmp) hsel0
                exact ⟨p', b', List.mem_cons_of_mem _ hm', hbf, hmp', hsf', hs'⟩
        have hsel0 := hsel; rw [map_qualifyArmsF] at hsel0
        obtain ⟨p, b, hmem, rfl, hmp, hsafeB, hselOrig⟩ := hselMap arms _ _ _ _ _ (hsafe.2 _ _ evS) hsel0
        have hpa := (Peephole.isSimpleExprArms_iff.mp hs.2) (p, b) hmem
        have hlbA := (Peephole.literalsBoundedArms_iff.mp hl.2) (p, b) hmem
        have hpoA := (noPolyCallsArms_iff.mp hpo.2) (p, b) hmem
        have hcA := (peepholeArgsCleanArms_iff.mp hc.2) (p, b) hmem
        have hna : Peephole.noLetShadow (Peephole.patBoundNames p ++ bound) b = true := by
          clear hsel hsel0 evS evS' evB' hmp hselOrig hpa hlbA hpoA hcA hsafeB hsafe hs hl hpo hc ihSE ihSS
          induction arms with
          | nil => cases hmem
          | cons hd tl ih =>
            rcases hd with ⟨p0, b0⟩; simp only [Peephole.noLetShadowArms, Bool.and_eq_true] at hn
            rcases List.mem_cons.mp hmem with heq | htl
            · cases heq; exact hn.2.1
            · exact ih ⟨hn.1, hn.2.2⟩ htl
        have hnames := tb_matchPattern_names_of_simple (isSimplePat_iff_peephole.symm ▸ hpa.1) hmp
        have hsubA : ∀ x, x ∈ (Peephole.envRemove (Peephole.patBoundNames p) env).map Prod.fst →
            x ∈ Peephole.patBoundNames p ++ bound :=
          fun x hx => List.mem_append_right _ (hsub x (envRemove_mem_sub_w hx))
        obtain ⟨ihBE, _⟩ := fuseExprSplit_sound_and_safe C hpa.2 hlbA hna hpoA hcA hsubA
          (constEnvOk_append_remove_w hce hnames) hsafeB
        exact .matchValue evS (by rw [map_qualifyArmsF]; exact hselOrig) (ihBE r h' evB')
    · have evS := ihSE vs h1 evS'
      have hsafeArms := hsafe.2 vs h1 evS
      have hsz : ∀ a ∈ arms, sizeOf a.2 < sizeOf (Aiur.Generic.Expr.matchValue s arms) := by
        intro ⟨p0, b0⟩ ha
        have hlt := List.sizeOf_lt_of_mem ha
        simp only [Prod.mk.sizeOf_spec, Aiur.Generic.Expr.matchValue.sizeOf_spec] at hlt ⊢; omega
      suffices ∀ (as : List (Lower.Pat × Lower.Expr)),
          (∀ a ∈ as, sizeOf a.2 < sizeOf (Aiur.Generic.Expr.matchValue s arms)) →
          Peephole.isSimpleExprArms as = true →
          Peephole.literalsBoundedArms as = true →
          Peephole.noLetShadowArms bound as = true →
          noPolyCallsArms as = true →
          peepholeArgsCleanArms isUserOrJpName as = true →
          U32ArmsSafeSplit world isUserOrJpName u as locals h1 vs →
          U32ArmsSafeSplit world isUserOrJpName u (Peephole.fuseArms env as) locals h1 vs from
        this arms hsz hs.2 hl.2 hn.2 hpo.2 hc.2 hsafeArms
      intro as
      induction as with
      | nil => intro _ _ _ _ _ _ _; trivial
      | cons hd tl ih =>
        intro hsz' hs' hl' hn' hpo' hc' hsafe'
        rcases hd with ⟨p, b⟩
        simp only [Peephole.isSimpleExprArms, Peephole.literalsBoundedArms,
          Peephole.noLetShadowArms, noPolyCallsArms, peepholeArgsCleanArms, Bool.and_eq_true] at hs' hl' hn' hpo' hc'
        have hmemB : sizeOf b < sizeOf (Aiur.Generic.Expr.matchValue s arms) := hsz' (p, b) List.mem_cons_self
        refine ⟨fun bs hmp => ?_, fun hnone => ih (fun a ha => hsz' a (List.mem_cons_of_mem _ ha)) hs'.2 hl'.2 hn'.2 hpo'.2 hc'.2 (hsafe'.2 hnone)⟩
        have hnames := tb_matchPattern_names_of_simple (isSimplePat_iff_peephole.symm ▸ hs'.1.1) hmp
        have hsubA : ∀ x, x ∈ (Peephole.envRemove (Peephole.patBoundNames p) env).map Prod.fst →
            x ∈ Peephole.patBoundNames p ++ bound :=
          fun x hx => List.mem_append_right _ (hsub x (envRemove_mem_sub_w hx))
        exact (fuseExprSplit_sound_and_safe C hs'.1.2 hl'.1 hn'.1 hpo'.1 hc'.1 hsubA
          (constEnvOk_append_remove_w hce hnames) (hsafe'.1 bs hmp)).2
termination_by _ _ e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (simp only [Aiur.Generic.Expr.matchValue.sizeOf_spec] at hmemB; omega)
    | (have := List.sizeOf_lt_of_mem hmem; simp only [Prod.mk.sizeOf_spec] at this; omega)

private theorem fuseListSplit_sound_and_safe {world : World F} {dU32 u : Nat}
    (C : Peephole.PeepholeContracts world dU32) :
    ∀ {env : Peephole.ConstEnv} {bound : List String} {xs : List Lower.Expr}
      {locals : Environment F Nat} {h : Heap F},
      Peephole.isSimpleExprList xs = true →
      Peephole.literalsBoundedList xs = true →
      Peephole.noLetShadowList bound xs = true →
      noPolyCallsList xs = true →
      peepholeArgsCleanList isUserOrJpName xs = true →
      (∀ x, x ∈ env.map Prod.fst → x ∈ bound) →
      Peephole.ConstEnvOk env locals →
      U32ArgsSafeSplit world isUserOrJpName u xs locals h →
      (∀ ws h', EvalArgsSplit world isUserOrJpName u locals
          ((Peephole.fuseList env xs).map (qualifyExprF F)) h ws h' →
        EvalArgsSplit world isUserOrJpName u locals (xs.map (qualifyExprF F)) h ws h') ∧
      U32ArgsSafeSplit world isUserOrJpName u (Peephole.fuseList env xs) locals h
  | _, _, [], _, _, _, _, _, _, _, _, _, _ => ⟨fun _ _ ev => by cases ev; exact .nil, trivial⟩
  | _, _, a :: tl, _, _, hs, hl, hn, hpo, hc, hsub, hce, hsafe => by
    simp only [Peephole.isSimpleExprList, Peephole.literalsBoundedList, Peephole.noLetShadowList,
      noPolyCallsList, peepholeArgsCleanList, Bool.and_eq_true] at hs hl hn hpo hc
    obtain ⟨ihAE, ihAS⟩ := fuseExprSplit_sound_and_safe C hs.1 hl.1 hn.1 hpo.1 hc.1 hsub hce hsafe.1
    refine ⟨fun _ _ ev => ?_, ⟨ihAS, fun va h1 evA' => ?_⟩⟩
    · simp only [Peephole.fuseList, List.map_cons] at ev
      cases ev with
      | cons hd rest =>
        have evA := ihAE _ _ hd
        obtain ⟨ihTE, _⟩ := fuseListSplit_sound_and_safe C hs.2 hl.2 hn.2 hpo.2 hc.2 hsub hce (hsafe.2 _ _ evA)
        exact .cons evA (ihTE _ _ rest)
    · have evA := ihAE va h1 evA'
      exact (fuseListSplit_sound_and_safe C hs.2 hl.2 hn.2 hpo.2 hc.2 hsub hce (hsafe.2 va h1 evA)).2
termination_by _ _ xs => sizeOf xs

end

/-- **Exact-User-Depth Active Peephole Backward Simulation (`Peephole.rewriteExpr`):**
Lifts an `EvalExprSplit` derivation of `Peephole.rewriteExpr e` back to `e` at **identical**
user-call depth `u` (ZERO `isCleanNoU32` restriction and ZERO user-depth overhead!). -/
theorem evalExprSplit_of_rewriteExpr {world : World F} {dU32 u : Nat}
    (C : Peephole.PeepholeContracts world dU32) {bound : List String} {e : Lower.Expr}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hs : Peephole.isSimpleExpr e = true) (hl : Peephole.literalsBounded e = true)
    (hn : Peephole.noLetShadow bound e = true)
    (hpo : noPolyCalls e = true)
    (hc : peepholeArgsClean isUserOrJpName e = true)
    (hsafe : U32ExprSafeSplit world isUserOrJpName u e locals h)
    (ev : EvalExprSplit world isUserOrJpName u locals (qualifyExprF F (Peephole.rewriteExpr e)) h r h') :
    EvalExprSplit world isUserOrJpName u locals (qualifyExprF F e) h r h' := by
  have hceNil : Peephole.ConstEnvOk (F := F) [] locals := fun _ _ hlu => by cases hlu
  have hsubNil : ∀ x, x ∈ ([] : Peephole.ConstEnv).map Prod.fst → x ∈ bound := fun _ hx => by cases hx
  obtain ⟨hsF, hlF, _⟩ := Peephole.fuseExpr_preserves [] bound hs hl hn
  have hpres2 := fuseExpr_preserves_split [] e
  obtain ⟨ihFuseE, ihFuseS⟩ := fuseExprSplit_sound_and_safe C hs hl hn hpo hc hsubNil hceNil hsafe
  have evFused := evalExprSplit_of_lowerByteShifts C hsF hlF (hpres2.1 hpo) (hpres2.2.2.2.2 hc) hceNil ihFuseS ev
  exact ihFuseE r h' evFused

/-- Function-level exact-user-depth active peephole backward inversion for any `WorldHasFn`
bound to `Peephole.rewriteExpr body` (ZERO `isCleanNoU32` restriction!). -/
theorem evalFnN_rewritten_split_inv {world : World F} {dU32 d : Nat}
    (C : Peephole.PeepholeContracts world dU32) {name : String} {paramNames : List String}
    {body : Lower.Expr} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hwf : WorldHasFn world name paramNames (qualifyExprF F (Peephole.rewriteExpr body)))
    (hs : Peephole.isSimpleExpr body = true) (hl : Peephole.literalsBounded body = true)
    (hn : Peephole.noLetShadow paramNames body = true)
    (hpo : noPolyCalls body = true)
    (hc : peepholeArgsClean isUserOrJpName body = true)
    (hsafe : args.length = paramNames.length →
      U32ExprSafeSplit world isUserOrJpName d body (paramNames.zip args) h)
    (ev : EvalFnN world d name args h r h') :
    args.length = paramNames.length ∧
    EvalExprSplit world isUserOrJpName d (paramNames.zip args) (qualifyExprF F body) h r h' := by
  have hplain : isPlainExpr (qualifyExprF F (Peephole.rewriteExpr body)) = true := by
    rw [isPlainExpr_qualifyExprF, Peephole.isPlainExpr_rewriteExpr]
    exact Peephole.isPlainExpr_of_isSimpleExpr hs
  obtain ⟨hlen, evRewN⟩ := evalFnN_plain_inv hwf hplain ev
  have evRewS := EvalExprSplit.ofEvalExprN (isUser := isUserOrJpName) hplain evRewN
  exact ⟨hlen, evalExprSplit_of_rewriteExpr C hs hl hn hpo hc (hsafe hlen) evRewS⟩

end ActivePeephole

end IxCC.AiurBackend.TypedBackward
