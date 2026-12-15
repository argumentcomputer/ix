import IxCCAiur.BigNatGlMulProof
import IxCCAiur.GoldilocksLimbMulSourceProof
import IxCCAiur.Compression.Refine.SysDes.GuardedGoldilocksMul
import IxCCAiur.BigNatBindingContracts

/-! # Guarded single-limb Goldilocks addition soundness and relative FIR clock bound

Certifies the guarded Goldilocks limb-addition fast path (`GoldilocksLimbMul.lowerProgram`
with `designatedAdd`):

1. **Arbitrary-precision fallback (`BigNatGlAdd`)**: Proves that the retained `klimbs_add`
   followed by `klimbs_mod · glPrime` returns the canonical limb representative of
   `StarkWire.glAdd a b = (a + b) % glPrime` for arbitrary natural inputs `a, b`.
2. **Guarded single-limb wrapper (`GuardedGlAdd`)**: Reuses `GuardedGlMul.decode_result` on
   `_goldilocks_canonical_limb` and proves that both branches (native field addition via
   direct zero/nonzero `KernelPrim::klimbs_nil` / `KernelPrim::klimbs_cons` encoding with
   `Goldilocks::gl_to_bytes` / `UInt64::from_bytes` when both operands fit canonically below
   `glPrime`, and the renamed fallback `<fn>_goldilocks_limb_add_fallback` otherwise) return
   the canonical limb representative of `StarkWire.glAdd a b` and match
   `Fir.run P 1 id [.lit (.nat a), .lit (.nat b)]`.
3. **Relative FIR clock bound (`SelectedAddContract`)**: Packages the decidable checker
   `checkGuardedAdd` and proves `BigBoundSoundRelative P cert r.plan s.world g (qualified (funName g)) 0 0`
   so guarded Goldilocks limb addition plugs directly into `BigNatWholeProof`'s chip-binding
   chain with zero clock slope and zero clock slack. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.BigNatGlAdd

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Gadgets (FieldCompatible)
open Lower (Fn Expr callE vE letE qualified qualifyExprF)
open KernelPrimSpec
open BigNatLower (limbsTy)
open private KernelPrimSpec.kpEvalFnN_inv KernelPrimSpec.evalFn_to_evalFnN
  KernelPrimSpec.evalFnN_to_evalFn from IxCCAiur.KernelPrimSpec

variable {F : Type} [Field F] [DecidableEq F]

/-- FIR straight-line implementation of the retained `StarkWire.glAdd` source body. -/
def firBody : Fir.Code :=
  .bind 2 (.prim .natAdd [.var 0, .var 1])
    (.bind 3 (.prim .natMod [.var 2, .lit (.nat StarkWire.glPrime)]) (.ret (.var 3)))

theorem eval_fir {P : Fir.Program} {fid : Fir.FunId} {f : Fir.Fun}
    (find : P.fun? fid = some f) (params : f.params.map Prod.fst = [0, 1])
    (body : f.body = firBody) (a b : Nat) :
    Fir.run P 1 fid [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glAdd a b))) := by
  have len : f.params.length = 2 := by simpa using congrArg List.length params
  unfold Fir.run
  rw [Fir.evalCall, find]
  simp only [List.length_cons, List.length_nil, len, ↓reduceIte, params, body]
  simp only [firBody, Fir.eval]
  rfl

private theorem mod_division_trace {world : World F} (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {a b : Nat} {pa pb r : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h a pa) (hb : RepLimbs h b pb)
    (ev : EvalFn world "KernelPrim::klimbs_mod" [pa, pb] h r h') :
    Heap.Extends h h' ∧ ∃ q, EvalFn world "KernelPrim::klimbs_div_mod" [pa, pb] h (.tuple [q, r]) h' ∧
      RepLimbsC h' (a / b) q ∧ RepLimbsC h' (a % b) r := by
  obtain ⟨_, evN⟩ := KernelPrimSpec.evalFn_to_evalFnN ev
  obtain ⟨_, body⟩ := KernelPrimSpec.kpEvalFnN_inv w evN
    (by simp [expectedKernelPrimFnsNat]; exact ⟨rfl, rfl⟩) rfl
  obtain ⟨_, _, _, evDM, k⟩ := evalExprN_let_tuple2_wild_left_inv body
  obtain ⟨_, _, _, _, _, _, eva, evb, cal⟩ := evalExprN_call2_inv evDM
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) eva
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) evb
  have dm := KernelPrimSpec.evalFnN_to_evalFn cal
  obtain ⟨ext, _, _, eq, hq, hr⟩ := (KernelPrimContracts.ofWorld fc w).nat_div_mod a b pa pb _ _ _ ha hb dm
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
  obtain ⟨rfl, rfl⟩ := eq
  obtain ⟨rfl, rfl⟩ := evalExprN_var_eq (by simp; rfl) k
  exact ⟨ext, _, dm, hq, hr⟩

structure Result (world : World F) (a b : Nat) (h h' : Heap F) (out : SourceValue F) : Prop where
  heap : Heap.Extends h h'
  canonical : RepLimbsC h' (StarkWire.glAdd a b) out
  belowPrime : StarkWire.glAdd a b < StarkWire.glPrime
  euclidean : a + b = ((a + b) / StarkWire.glPrime) * StarkWire.glPrime + StarkWire.glAdd a b
  division : ∃ (hm : Heap F) (sum p q : SourceValue F), RepLimbs hm (a + b) sum ∧
    RepLimbsC hm StarkWire.glPrime p ∧
    EvalFn world "KernelPrim::klimbs_div_mod" [sum, p] hm (.tuple [q, out]) h' ∧
    RepLimbsC h' ((a + b) / StarkWire.glPrime) q

theorem compose {world : World F} (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {a b : Nat} {pa pb sum p out : SourceValue F} {h hadd hm h' : Heap F}
    {locals : Environment F Nat}
    (ha : RepLimbs h a pa) (hb : RepLimbs h b pb)
    (add : EvalFn world "KernelPrim::klimbs_add" [pa, pb] h sum hadd)
    (lit : EvalExpr world [] locals (qualifyExprF F (BigNatLower.natToKlimbsExpr StarkWire.glPrime)) hadd p hm)
    (modulo : EvalFn world "KernelPrim::klimbs_mod" [sum, p] hm out h') : Result world a b h h' out := by
  let c := KernelPrimContracts.ofWorld fc w
  obtain ⟨ea, hs⟩ := c.nat_add a b pa pb _ _ _ ha hb add
  obtain ⟨el, hprime⟩ := BigNatProof.evalExpr_bigNatLit_sound fc c _ lit
  have sumRep := repLimbs_mono el hs
  obtain ⟨er, q, division, hq, hr⟩ := mod_division_trace fc w sumRep hprime.toRepLimbs modulo
  refine ⟨(ea.trans el).trans er, hr, Nat.mod_lt _ (by decide : 0 < StarkWire.glPrime), ?_,
    ⟨hm, sum, p, q, sumRep, hprime, division, hq⟩⟩
  simpa [StarkWire.glAdd, Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div (a + b) StarkWire.glPrime).symm

def sumExpr (x y : String) : Expr :=
  callE "KernelPrim::klimbs_add" [vE x, vE y]

def residueExpr (sum : Expr) : Expr :=
  callE "KernelPrim::klimbs_mod" [sum, BigNatLower.natToKlimbsExpr StarkWire.glPrime]

def boundBody (x y sum remainder : String) : Expr :=
  letE sum (sumExpr x y) (letE remainder (residueExpr (vE sum)) (vE remainder))

omit [DecidableEq F] in
private theorem qualVar (n : String) : qualifyExprF F (vE n) = .var n := by
  simp [vE, qualifyExprF, Lower.qualifyExpr, Generic.Expr.map]

omit [DecidableEq F] in
private theorem qualCall (name : String) (a b : Expr) : qualifyExprF F (callE name [a, b]) =
    .call (Lower.qualifyName name) (some []) [qualifyExprF F a, qualifyExprF F b] := by
  simp [callE, qualifyExprF, Lower.qualifyExpr, Generic.Expr.map]

omit [DecidableEq F] in
private theorem qualLet (n : String) (e body : Expr) : qualifyExprF F (letE n e body) =
    .letValue (.bind n) (qualifyExprF F e) (qualifyExprF F body) := by
  simp [letE, qualifyExprF, Lower.qualifyExpr, Lower.qualifyPat, Generic.Expr.map, Generic.Pattern.map]

private theorem varValue {world : World F} {locals : Environment F Nat} {name : String}
    {v r : SourceValue F} {h h' : Heap F}
    (lookup : locals.find? (·.1 == name) = some (name, v))
    (ev : EvalExpr world [] locals (.var name) h r h') : r = v ∧ h' = h := by
  obtain ⟨look, sameHeap⟩ := Gadgets.evalExpr_var_inv ev
  exact ⟨by simpa using (lookup.symm.trans look).symm, sameHeap⟩

private theorem sumCall {world : World F} {locals : Environment F Nat} {x y : String}
    {a b result : SourceValue F} {h h' : Heap F}
    (xIs : locals.find? (·.1 == x) = some (x, a)) (yIs : locals.find? (·.1 == y) = some (y, b))
    (ev : EvalExpr world [] locals (qualifyExprF F (sumExpr x y)) h result h') :
    EvalFn world "KernelPrim::klimbs_add" [a, b] h result h' := by
  rw [sumExpr, qualCall, qualVar, qualVar] at ev
  obtain ⟨_, _, _, _, left, right, call⟩ := Gadgets.evalExpr_call2_inv ev
  obtain ⟨rfl, rfl⟩ := varValue xIs left
  obtain ⟨rfl, rfl⟩ := varValue yIs right
  exact call

theorem eval_boundBody {world : World F} (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {x y sum remainder : String} {locals : Environment F Nat}
    {a b : Nat} {pa pb out : SourceValue F} {h h' : Heap F}
    (xIs : locals.find? (·.1 == x) = some (x, pa)) (yIs : locals.find? (·.1 == y) = some (y, pb))
    (ha : RepLimbs h a pa) (hb : RepLimbs h b pb)
    (ev : EvalExpr world [] locals (qualifyExprF F (boundBody x y sum remainder)) h out h') :
    Result world a b h h' out := by
  simp only [boundBody, qualLet, qualVar] at ev
  obtain ⟨s, _, add, continuation⟩ := Gadgets.evalExpr_let_bind_inv ev
  obtain ⟨res, _, reduce, ret⟩ := Gadgets.evalExpr_let_bind_inv continuation
  rw [residueExpr, qualCall, qualVar] at reduce
  obtain ⟨_, _, _, _, readSum, literal, modulo⟩ := Gadgets.evalExpr_call2_inv reduce
  obtain ⟨rfl, rfl⟩ := varValue (v := s) (by simp) readSum
  obtain ⟨rfl, rfl⟩ := varValue (v := res) (by simp) ret
  exact compose fc w ha hb (sumCall xIs yIs add) literal modulo

theorem eval_nestedBody {world : World F} (fc : FieldCompatible F) (w : KernelPrimWorld world)
    {x y : String} {locals : Environment F Nat}
    {a b : Nat} {pa pb out : SourceValue F} {h h' : Heap F}
    (xIs : locals.find? (·.1 == x) = some (x, pa)) (yIs : locals.find? (·.1 == y) = some (y, pb))
    (ha : RepLimbs h a pa) (hb : RepLimbs h b pb)
    (ev : EvalExpr world [] locals (qualifyExprF F (residueExpr (sumExpr x y))) h out h') :
    Result world a b h h' out := by
  rw [residueExpr, qualCall] at ev
  obtain ⟨_, _, _, _, add, literal, modulo⟩ := Gadgets.evalExpr_call2_inv ev
  exact compose fc w ha hb (sumCall xIs yIs add) literal modulo

inductive Form where
  | bound (sum remainder : String)
  | sum (name : String)
  | nested
  deriving Repr, BEq

structure Layout where
  x : String
  y : String
  form : Form
  deriving Repr, BEq

def Layout.body (l : Layout) : Expr :=
  match l.form with
  | .bound s r => boundBody l.x l.y s r
  | .sum s => letE s (sumExpr l.x l.y) (residueExpr (vE s))
  | .nested => residueExpr (sumExpr l.x l.y)

def Layout.check (l : Layout) (f : Fn) : Bool :=
  l.x != l.y && f.typeParams.isEmpty &&
    f.params == [(l.x, BigNatLower.limbsTy), (l.y, BigNatLower.limbsTy)] &&
    f.result == BigNatLower.limbsTy && f.body == l.body

private def inferredLayout? (f : Fn) : Option Layout := do
  let [(x, _), (y, _)] := f.params | none
  let form := match f.body with
    | .letValue (.bind s) _ (.letValue (.bind r) _ _) => Form.bound s r
    | .letValue (.bind s) _ _ => .sum s
    | _ => .nested
  return ⟨x, y, form⟩

/-- Infer local names while requiring the complete addition/modulo body, two limb parameters,
limb return, and the exact Goldilocks prime modulus. -/
def layout? (f : Fn) : Option Layout :=
  (inferredLayout? f).filter (·.check f)

/-- The guarded specialization preserves this entire operation under a fresh, non-inline name. -/
theorem layout_renamed_fallback (f : Fn) (name : String) :
    layout? { f with name, isInline := false } = layout? f := by
  cases f
  rfl

theorem layout_checked {f : Fn} {l : Layout} (h : layout? f = some l) : l.check f = true := by
  cases hc : inferredLayout? f with
  | none => simp [layout?, hc] at h
  | some candidate =>
    simp [layout?, hc] at h
    exact h.2

private theorem plainBody (l : Layout) : Lower.isPlainExpr l.body = true := by
  cases l with
  | mk x y form =>
    cases form <;> simp [Layout.body, boundBody, sumExpr, residueExpr, letE, vE, callE,
      Lower.isPlainExpr, Lower.isPlainList, BigNatProof.isPlainExpr_natToKlimbsExpr]

theorem checkedFunction_world {world : World F} (fc : FieldCompatible F) {f : Fn} {l : Layout}
    (kw : KernelPrimWorld world)
    (wf : Gadgets.WorldHasFn world (qualified f.name) (f.params.map Prod.fst) (qualifyExprF F f.body))
    (selected : l.check f = true)
    {a b : Nat} {pa pb out : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h a pa) (hb : RepLimbs h b pb)
    (ev : EvalFn world (qualified f.name) [pa, pb] h out h') : Result world a b h h' out := by
  obtain ⟨x, y, form⟩ := l
  simp [Layout.check, and_assoc] at selected
  obtain ⟨distinct, _, params, _, body⟩ := selected
  rw [body, params] at wf
  obtain ⟨_, exec⟩ := Gadgets.evalFn_plain_inv wf (by rw [Lower.isPlainExpr_qualifyExprF]; exact plainBody _) ev
  have lookX : ([(x, pa), (y, pb)] : Environment F Nat).find? (·.1 == x) = some (x, pa) := by simp
  have lookY : ([(x, pa), (y, pb)] : Environment F Nat).find? (·.1 == y) = some (y, pb) := by simp [distinct]
  cases form with
  | bound s r => exact eval_boundBody fc kw lookX lookY ha hb exec
  | nested => exact eval_nestedBody fc kw lookX lookY ha hb exec
  | sum sv =>
    change EvalExpr world [] [(x, pa), (y, pb)]
      (qualifyExprF F (letE sv (sumExpr x y) (residueExpr (vE sv)))) h out h' at exec
    rw [qualLet] at exec
    obtain ⟨svVal, _, add, reduce⟩ := Gadgets.evalExpr_let_bind_inv exec
    rw [residueExpr, qualCall, qualVar] at reduce
    obtain ⟨_, _, _, _, read, literal, modulo⟩ := Gadgets.evalExpr_call2_inv reduce
    obtain ⟨rfl, rfl⟩ := varValue (v := svVal) (by simp) read
    exact compose fc kw ha hb (sumCall lookX lookY add) literal modulo

theorem checkedFunction {s : Source F} (fc : FieldCompatible F) {f : Fn} {l : Layout}
    (kernel : checkKernelPrimWorld s = true) (check : World.checkFunction s f = true)
    (selected : l.check f = true)
    {a b : Nat} {pa pb out : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h a pa) (hb : RepLimbs h b pb)
    (ev : EvalFn s.world (qualified f.name) [pa, pb] h out h') : Result s.world a b h h' out :=
  checkedFunction_world fc (kernelPrimWorld_of_check fc kernel)
    (World.worldHasFn_of_check s (by simp [qualified, Lower.moduleName, String.toList_append]) check)
    selected ha hb ev

theorem saved_add_fallback_world {world : World F} (fc : FieldCompatible F)
    {P : Fir.Program} {id : Fir.FunId} {f : Fir.Fun}
    (source : P.fun? id = some f) (accepted : GoldilocksLimbMul.matchesAdd f = true)
    {raw : Fn} {layout : Layout} (matched : layout? raw = some layout)
    (kw : KernelPrimWorld world)
    (wfCopy : Gadgets.WorldHasFn world
      (qualified (Lower.funName id ++ "_goldilocks_limb_add_fallback"))
      (raw.params.map Prod.fst) (qualifyExprF F raw.body))
    {a b : Nat} {pa pb out : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h a pa) (hb : RepLimbs h b pb)
    (ev : EvalFn world (qualified (Lower.funName id ++ "_goldilocks_limb_add_fallback")) [pa, pb] h out h') :
    Fir.run P 1 id [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glAdd a b))) ∧
      Result world a b h h' out := by
  have saved := (layout_renamed_fallback raw (Lower.funName id ++ "_goldilocks_limb_add_fallback")).trans matched
  exact ⟨GoldilocksLimbMul.matchesAdd_sound source accepted a b 0,
    checkedFunction_world fc kw wfCopy (layout_checked saved) ha hb ev⟩

/-- The saved fallback evaluates the matched FIR addition for arbitrary limb magnitudes. -/
theorem saved_add_fallback {s : Source F} (fc : FieldCompatible F)
    {P : Fir.Program} {id : Fir.FunId} {f : Fir.Fun}
    (source : P.fun? id = some f) (accepted : GoldilocksLimbMul.matchesAdd f = true)
    {raw : Fn} {layout : Layout} (matched : layout? raw = some layout)
    (kernel : checkKernelPrimWorld s = true)
    (copied : World.checkFunction s
      { raw with name := Lower.funName id ++ "_goldilocks_limb_add_fallback", isInline := false } = true)
    {a b : Nat} {pa pb out : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h a pa) (hb : RepLimbs h b pb)
    (ev : EvalFn s.world (qualified (Lower.funName id ++ "_goldilocks_limb_add_fallback")) [pa, pb] h out h') :
    Fir.run P 1 id [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glAdd a b))) ∧
      Result s.world a b h h' out := by
  have saved := (layout_renamed_fallback raw (Lower.funName id ++ "_goldilocks_limb_add_fallback")).trans matched
  exact ⟨GoldilocksLimbMul.matchesAdd_sound source accepted a b 0,
    checkedFunction fc kernel copied (layout_checked saved) ha hb ev⟩

/-- Selection evidence for the nonempty-plan lowering of a Goldilocks addition function. -/
structure RetainedAdd (P : Fir.Program) (cert : Fir.Shape.ShapeCert)
    (sched : Schedule.CircuitSchedule) (fid : Fir.FunId) where
  program : TypedLower.LoweredProgram
  plan : BigNatLower.BigNatPlan
  source : Fir.Fun
  lowered : Fn
  layout : Layout
  compiled : BigNatLower.lowerProgramWithBigNat P cert sched true = .ok (program, plan)
  sourceAt : P.fun? fid = some source
  sourceChecked : GoldilocksLimbMul.matchesAdd source = true
  nonempty : plan.isEmpty = false
  paramLimbs : source.params.all (fun p => plan.isBigVar fid p.1) = true
  resultLimbs : plan.isBigRet fid = true
  loweredAt : program.program.functions.find? (·.name == Lower.funName fid) = some lowered
  loweredChecked : layout? lowered = some layout

def selectRetainedAdd? (P : Fir.Program) (cert : Fir.Shape.ShapeCert)
    (sched : Schedule.CircuitSchedule) (fid : Fir.FunId) : Option (RetainedAdd P cert sched fid) :=
  match compiled : BigNatLower.lowerProgramWithBigNat P cert sched true with
  | .error _ => none
  | .ok (program, plan) => do
    match sourceAt : P.fun? fid with
    | none => none
    | some source =>
      if ok : GoldilocksLimbMul.matchesAdd source = true ∧ plan.isEmpty = false ∧
          source.params.all (fun p => plan.isBigVar fid p.1) = true ∧ plan.isBigRet fid = true then
        match loweredAt : program.program.functions.find? (·.name == Lower.funName fid) with
        | none => none
        | some lowered =>
          match loweredChecked : layout? lowered with
          | none => none
          | some layout => some ⟨program, plan, source, lowered, layout, compiled, sourceAt,
              ok.1, ok.2.1, ok.2.2.1, ok.2.2.2, loweredAt, loweredChecked⟩
      else none

theorem RetainedAdd.correct {s : Source F}
    {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {fid : Fir.FunId}
    (r : RetainedAdd P cert sched fid) (fc : FieldCompatible F)
    (kernel : checkKernelPrimWorld s = true) (checked : World.checkFunction s r.lowered = true)
    {a b : Nat} {pa pb out : SourceValue F} {h h' : Heap F}
    (ha : RepLimbs h a pa) (hb : RepLimbs h b pb)
    (ev : EvalFn s.world (qualified (Lower.funName fid)) [pa, pb] h out h') :
    Fir.run P 1 fid [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glAdd a b))) ∧
      Result s.world a b h h' out := by
  have gname := List.find?_some r.loweredAt
  have name : r.lowered.name = Lower.funName fid := beq_iff_eq.mp gname
  exact ⟨GoldilocksLimbMul.matchesAdd_sound r.sourceAt r.sourceChecked a b 0,
    checkedFunction fc kernel checked (layout_checked r.loweredChecked) ha hb (name ▸ ev)⟩

end IxCC.AiurBackend.BigNatGlAdd

namespace IxCC.AiurBackend.GuardedGlAdd

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Transfer
open CompressionIntrinsicsProof (GLF)
open Lower (qualified qualifyExprF)
open GoldilocksLimbMul
open KernelPrimSpec (RepLimbs RepLimbsC KernelPrimContracts)
open NativeGlBytesProof (byteNames)
open BigNatGlAdd (RetainedAdd saved_add_fallback)

private abbrev E := Aiur.Generic.Expr GLF
private abbrev V := SourceValue GLF
private abbrev Loc := Environment GLF Nat

private theorem readVar {world : World GLF} {env : Loc} {name : String} {v r : V} {h h' : Heap GLF}
    (lookup : env.find? (·.1 == name) = some (name, v))
    (ev : EvalExpr world [] env (.var name) h r h') : r = v ∧ h' = h := by
  obtain ⟨look, same⟩ := Gadgets.evalExpr_var_inv ev
  exact ⟨by simpa using (lookup.symm.trans look).symm, same⟩

private theorem callVar {world : World GLF} {env : Loc} {name fnName : String} {v r : V}
    {h h' : Heap GLF} (lookup : env.find? (·.1 == name) = some (name, v))
    (ev : EvalExpr world [] env (.call fnName (some []) [.var name]) h r h') :
    EvalFn world fnName [v] h r h' := by
  obtain ⟨_, _, get, call⟩ := Gadgets.evalExpr_call1_inv ev
  obtain ⟨rfl, rfl⟩ := readVar lookup get
  exact call

private theorem callBoth {world : World GLF} {env : Loc} {name : String} {x y out : V}
    {h h' : Heap GLF}
    (lx : env.find? (·.1 == "x") = some ("x", x)) (ly : env.find? (·.1 == "y") = some ("y", y))
    (ev : EvalExpr world [] env (.call name (some []) [.var "x", .var "y"]) h out h') :
    EvalFn world name [x, y] h out h' := by
  obtain ⟨_, _, _, _, ex, ey, call⟩ := Gadgets.evalExpr_call2_inv ev
  obtain ⟨rfl, rfl⟩ := readVar lx ex
  obtain ⟨rfl, rfl⟩ := readVar ly ey
  exact call

open private Lower.natDigits_no_colon from IxCCAiur.Lower

private theorem qualifySlowAdd (id : Fir.FunId) :
    Lower.qualifyName (Lower.funName id ++ "_goldilocks_limb_add_fallback") =
    qualified (Lower.funName id ++ "_goldilocks_limb_add_fallback") := by
  unfold Lower.qualifyName
  have noColon : Lower.hasDoubleColon (Lower.funName id ++ "_goldilocks_limb_add_fallback").toList = false := by
    apply Lower.hasDoubleColon_false_of_no_colon
    intro c hc
    simp only [String.toList_append, List.mem_append] at hc
    rcases hc with left | right
    · simp only [Lower.funName, String.toList_ofList, List.mem_cons] at left
      rcases left with rfl | digit
      · decide
      · exact Lower.natDigits_no_colon id c digit
    · intro eq
      subst c
      revert right
      decide
  rw [noColon]
  rfl

/-- An evaluated native Goldilocks addition and its canonical limb materialization. -/
private theorem fastAddResult_world {world : World GLF} (agree : Agree world W (· ∈ byteNames))
    (kernel : KernelPrimContracts world) {env : Loc} {a b : Nat} {r : V} {h h' : Heap GLF}
    (left : env.find? (·.1 == "a") = some ("a", .field (a : GLF)))
    (right : env.find? (·.1 == "b") = some ("b", .field (b : GLF)))
    (ev : EvalExpr world [] env
      (.letValue (.bind "res") (.binary .add (.var "a") (.var "b"))
        (.matchValue (.var "res")
          [(.literal 0, .call "KernelPrim::klimbs_nil" (some []) []),
           (.wildcard, .call "KernelPrim::klimbs_cons" (some [])
             [.call "UInt64::from_bytes" (some [])
                [.call "Goldilocks::gl_to_bytes" (some []) [.var "res"]],
              .call "KernelPrim::klimbs_nil" (some []) []])]))
      h r h') : RepLimbsC h' (StarkWire.glAdd a b) r := by
  obtain ⟨sum, _, getSum, body⟩ := Gadgets.evalExpr_let_bind_inv ev
  obtain ⟨_, _, _, readA, readB, eq⟩ := Gadgets.evalExpr_binary_inv getSum
  obtain ⟨rfl, rfl⟩ := readVar left readA
  obtain ⟨rfl, rfl⟩ := readVar right readB
  simp only [evalBinOp, Except.ok.injEq] at eq
  subst sum
  have canonical := GuardedGlMul.fastEncode_world agree kernel (by rfl) body
  have residue : ((a : GLF) + (b : GLF)).val = StarkWire.glAdd a b := by
    rw [← Nat.cast_add, ZMod.val_natCast]
    rfl
  exact residue ▸ canonical

/-- Function record emitted for the selected addition, before subsequent inlining. -/
abbrev wrapperAddFn (raw : Lower.Fn) (id : Fir.FunId) : Lower.Fn :=
  { raw with
    name := Lower.funName id
    params := [("x", BigNatLower.limbsTy), ("y", BigNatLower.limbsTy)]
    isInline := false
    body := guardedAddBody (Lower.funName id ++ "_goldilocks_limb_add_fallback") }

/-- The original lowered addition with its generated fallback name. -/
abbrev fallbackAddFn (raw : Lower.Fn) (id : Fir.FunId) : Lower.Fn :=
  { raw with name := Lower.funName id ++ "_goldilocks_limb_add_fallback", isInline := false }

/-- World-parameterized form of `guarded_add`. -/
theorem guarded_add_world {world : World GLF} (agree : Agree world W (· ∈ byteNames))
    {P : Fir.Program} {id : Fir.FunId} {f : Fir.Fun}
    (source : P.fun? id = some f) (accepted : matchesAdd f = true)
    {raw : Lower.Fn} {layout : BigNatGlAdd.Layout}
    (matched : BigNatGlAdd.layout? raw = some layout)
    (kw : KernelPrimSpec.KernelPrimWorld world)
    (wfPrim : Gadgets.WorldHasFn world glDecodePrimName ["p"] GuardedGlMul.expectedGlDecodePrimBody)
    (wfDec : Gadgets.WorldHasFn world (qualified decodeName) ["p"] (qualifyExprF GLF decodeFn.body))
    (wfCopy : Gadgets.WorldHasFn world
      (qualified (Lower.funName id ++ "_goldilocks_limb_add_fallback"))
      (raw.params.map Prod.fst) (qualifyExprF GLF raw.body))
    (wfWrap : Gadgets.WorldHasFn world (qualified (Lower.funName id)) ["x", "y"]
      (qualifyExprF GLF (guardedAddBody (Lower.funName id ++ "_goldilocks_limb_add_fallback"))))
    {a b : Nat} {x y out : SourceValue GLF} {h h' : Heap GLF} (rx : RepLimbs h a x) (ry : RepLimbs h b y)
    (ev : EvalFn world (qualified (Lower.funName id)) [x, y] h out h') :
    Fir.run P 1 id [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glAdd a b))) ∧
    Heap.Extends h h' ∧ RepLimbsC h' (StarkWire.glAdd a b) out := by
  refine ⟨matchesAdd_sound source accepted a b 0, ev.heap_extends, ?_⟩
  let slow := Lower.funName id ++ "_goldilocks_limb_add_fallback"
  have kernel := KernelPrimSpec.KernelPrimContracts.ofWorld Gadgets.goldilocks_fieldCompatible kw
  have fallback {hm : Heap GLF} (prior : Heap.Extends h hm)
      (call : EvalFn world (Lower.qualifyName slow) [x, y] hm out h') :
      RepLimbsC h' (StarkWire.glAdd a b) out := by
    rw [show Lower.qualifyName slow = qualified slow from qualifySlowAdd id] at call
    exact (BigNatGlAdd.saved_add_fallback_world Gadgets.goldilocks_fieldCompatible source accepted matched kw wfCopy
      (KernelPrimSpec.repLimbs_mono prior rx) (KernelPrimSpec.repLimbs_mono prior ry) call).2.canonical
  obtain ⟨_, body⟩ := Gadgets.evalFn_plain_inv wfWrap (by rw [Lower.isPlainExpr_qualifyExprF]; rfl) ev
  simp only [guardedAddBody, guardedOpBody] at body
  simp only [Lower.letE, Lower.callE, Lower.vE, Lower.matchE, Lower.qualifyExprF, Lower.qualifyExpr,
    Lower.qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map_cons, List.map_nil,
    Option.map_some, Nat.cast_one, Nat.cast_zero] at body
  obtain ⟨okA, va, _, decA, conA⟩ := Gadgets.evalExpr_let_tuple2_inv body
  have da := callVar (v := x) (by rfl) decA
  obtain ⟨_, _, getA, yesA | noA⟩ := TypedGadgets.evalExpr_match_lit_wild_inv conA
  · obtain ⟨rfl, rfl⟩ := readVar (v := okA) (by rfl) getA
    obtain ⟨rfl, next⟩ := yesA
    have ca := GuardedGlMul.decode_result_world agree wfPrim wfDec rx da
    rcases ca with bad | ⟨_, aEq⟩
    · simp at bad
    simp only [Value.tuple.injEq, List.cons.injEq, true_and, and_true] at aEq
    subst va
    obtain ⟨okB, vb, _, decB, conB⟩ := Gadgets.evalExpr_let_tuple2_inv next
    have db := callVar (v := y) (by rfl) decB
    obtain ⟨_, _, getB, yesB | noB⟩ := TypedGadgets.evalExpr_match_lit_wild_inv conB
    · obtain ⟨rfl, rfl⟩ := readVar (v := okB) (by rfl) getB
      obtain ⟨rfl, fast⟩ := yesB
      have cb := GuardedGlMul.decode_result_world agree wfPrim wfDec (KernelPrimSpec.repLimbs_mono da.heap_extends ry) db
      rcases cb with bad | ⟨_, bEq⟩
      · simp at bad
      simp only [Value.tuple.injEq, List.cons.injEq, true_and, and_true] at bEq
      subst vb
      exact fastAddResult_world agree kernel (by rfl) (by rfl) fast
    · obtain ⟨_, rfl⟩ := Gadgets.evalExpr_var_inv getB
      exact fallback (da.heap_extends.trans db.heap_extends) (callBoth (by rfl) (by rfl) noB.2)
  · obtain ⟨_, rfl⟩ := Gadgets.evalExpr_var_inv getA
    exact fallback da.heap_extends (callBoth (by rfl) (by rfl) noA.2)

/-- Running the guarded addition wrapper represents `StarkWire.glAdd` for arbitrary incoming
limb magnitudes: the native field branch handles canonical single-limb operands `< glPrime`,
and the saved fallback handles all multi-limb or non-canonical operands. -/
theorem guarded_add {s : Source GLF} (agree : Agree s.world W (· ∈ byteNames))
    {P : Fir.Program} {id : Fir.FunId} {f : Fir.Fun}
    (source : P.fun? id = some f) (accepted : matchesAdd f = true)
    {raw : Lower.Fn} {layout : BigNatGlAdd.Layout}
    (matched : BigNatGlAdd.layout? raw = some layout)
    (kernelChecked : KernelPrimSpec.checkKernelPrimWorld s = true)
    (prim : GuardedGlMul.checkGlDecodePrim s = true)
    (decoder : World.checkFunction s decodeFn = true)
    (copied : World.checkFunction s (fallbackAddFn raw id) = true)
    (wrapper : World.checkFunction s (wrapperAddFn raw id) = true)
    {a b : Nat} {x y out : SourceValue GLF} {h h' : Heap GLF} (rx : RepLimbs h a x) (ry : RepLimbs h b y)
    (ev : EvalFn s.world (qualified (Lower.funName id)) [x, y] h out h') :
    Fir.run P 1 id [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glAdd a b))) ∧
    Heap.Extends h h' ∧ RepLimbsC h' (StarkWire.glAdd a b) out :=
  guarded_add_world agree source accepted matched
    (KernelPrimSpec.kernelPrimWorld_of_check Gadgets.goldilocks_fieldCompatible kernelChecked)
    (GuardedGlMul.worldHasFn_of_checkGlDecodePrim prim)
    (World.worldHasFn_of_check s (by decide) decoder)
    (World.worldHasFn_of_check s (by simp [qualified, Lower.moduleName, String.toList_append]) copied)
    (World.worldHasFn_of_check s (by simp [qualified, Lower.moduleName, String.toList_append]) wrapper)
    rx ry ev

/-- Decidable-check form of `guarded_add` for a retained nonempty-plan lowering. -/
theorem guarded_add_of_checks {s : Source GLF} {P : Fir.Program}
    {cert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {id : Fir.FunId}
    (selected : RetainedAdd P cert sched id) {fuel : Nat}
    (bytes : NativeGlBytesProof.checkAgreement s fuel = true)
    (kernel : KernelPrimSpec.checkKernelPrimWorld s = true)
    (prim : GuardedGlMul.checkGlDecodePrim s = true)
    (decoder : World.checkFunction s decodeFn = true)
    (copied : World.checkFunction s (fallbackAddFn selected.lowered id) = true)
    (wrapper : World.checkFunction s (wrapperAddFn selected.lowered id) = true)
    {a b : Nat} {x y out : SourceValue GLF} {h h' : Heap GLF}
    (rx : RepLimbs h a x) (ry : RepLimbs h b y)
    (ev : EvalFn s.world (qualified (Lower.funName id)) [x, y] h out h') :
    Fir.run P 1 id [.lit (.nat a), .lit (.nat b)] = .ok (.lit (.nat (StarkWire.glAdd a b))) ∧
    Heap.Extends h h' ∧ RepLimbsC h' (StarkWire.glAdd a b) out :=
  guarded_add (NativeGlBytesProof.agreement_of_check bytes) selected.sourceAt selected.sourceChecked
    selected.loweredChecked kernel prim decoder copied wrapper rx ry ev

end IxCC.AiurBackend.GuardedGlAdd

namespace IxCC.AiurBackend.SelectedAddContract

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Fir (Program FunId)
open Fir.Shape (ShapeCert)
open Lower (qualified funName)
open BigNatWholeProof BigNatChainBridge KernelPrimSpec GoldilocksLimbMul BigNatGlAdd
open BigNatLower (BigNatPlan)
open CompressionIntrinsicsProof (GLF)

def addSpec (vs : List Fir.Val) (v : Fir.Val) : Prop :=
  ∃ a b : Nat, vs = [.lit (.nat a), .lit (.nat b)] ∧ v = .lit (.nat (StarkWire.glAdd a b))

/-- Explicit chip premise for two limb operands and a limb result computing `StarkWire.glAdd`. -/
theorem addBigChip {F : Type} [Field F] [DecidableEq F]
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String}
    (args : ∀ fd, P.fun? g = some fd →
      paramBigReps cert plan (bigFast P cert) g fd = [.bigNat, .bigNat])
    (ret : retBigRep cert plan (bigFast P cert) g = .bigNat)
    (exec : ∀ {a b : Nat} {pa pb out : SourceValue F} {h h' : Heap F},
      RepLimbs h a pa → RepLimbs h b pb → EvalFn world chip [pa, pb] h out h' →
      RepLimbsC h' (StarkWire.glAdd a b) out) :
    BigChipSpec P cert plan world g chip addSpec := by
  constructor
  intro fd fdAt vs ws h out h' inputs _ call
  rw [args fd fdAt] at inputs
  cases inputs with
  | cons left tail =>
    cases tail with
    | cons right endArgs =>
      cases endArgs
      obtain ⟨a, rfl, ha⟩ := BTVR_bigNat_inv left
      obtain ⟨b, rfl, hb⟩ := BTVR_bigNat_inv right
      refine ⟨_, ⟨a, b, rfl, rfl⟩, ?_⟩
      rw [ret]
      exact BTVR.bigNat (exec ha hb call).toRepLimbs

/-- Decidable check validating the prepared guard, native byte conversion, and saved
arbitrary-precision fallback on the limb slots chosen by the compiler for `glAdd`. -/
def checkGuardedAdd {P : Program} {cert : ShapeCert} {sched : Schedule.CircuitSchedule}
    {g : FunId} (s : Source GLF) (r : RetainedAdd P cert sched g) (fuel : Nat) : Bool :=
  decide (paramBigReps cert r.plan (bigFast P cert) g r.source = [.bigNat, .bigNat]) &&
  decide (retBigRep cert r.plan (bigFast P cert) g = .bigNat) &&
  NativeGlBytesProof.checkAgreement s fuel && KernelPrimSpec.checkKernelPrimWorld s &&
  GuardedGlMul.checkGlDecodePrim s && World.checkFunction s decodeFn &&
  World.checkFunction s (GuardedGlAdd.fallbackAddFn r.lowered g) &&
  World.checkFunction s (GuardedGlAdd.wrapperAddFn r.lowered g)

theorem guardedAddRelative_world {P : Program} {cert : ShapeCert} {sched : Schedule.CircuitSchedule}
    {g : FunId} {world : SourceSemantics.World GLF} (r : RetainedAdd P cert sched g)
    (args : paramBigReps cert r.plan (bigFast P cert) g r.source = [.bigNat, .bigNat])
    (ret : retBigRep cert r.plan (bigFast P cert) g = .bigNat)
    (agree : MultiStarkSource.Transfer.Agree world MultiStarkSource.Aggregate.W
      (· ∈ NativeGlBytesProof.byteNames))
    (kw : KernelPrimSpec.KernelPrimWorld world)
    (wfPrim : Gadgets.WorldHasFn world glDecodePrimName ["p"] GuardedGlMul.expectedGlDecodePrimBody)
    (wfDec : Gadgets.WorldHasFn world (qualified decodeName) ["p"]
      (Lower.qualifyExprF GLF decodeFn.body))
    (wfCopy : Gadgets.WorldHasFn world
      (qualified (Lower.funName g ++ "_goldilocks_limb_add_fallback"))
      (r.lowered.params.map Prod.fst) (Lower.qualifyExprF GLF r.lowered.body))
    (wfWrap : Gadgets.WorldHasFn world (qualified (Lower.funName g)) ["x", "y"]
      (Lower.qualifyExprF GLF (guardedAddBody (Lower.funName g ++ "_goldilocks_limb_add_fallback")))) :
    BigBoundSoundRelative P cert r.plan world g (qualified (funName g)) 0 0 := by
  have chip : BigChipSpec P cert r.plan world g (qualified (funName g)) addSpec :=
    addBigChip (fun fd found => by rw [r.sourceAt] at found; cases found; exact args) ret
      (fun ha hb call => (GuardedGlAdd.guarded_add_world agree r.sourceAt r.sourceChecked
        r.loweredChecked kw wfPrim wfDec wfCopy wfWrap ha hb call).2.2)
  apply BigBoundSoundRelative.ofChipAndBody chip.toBigChipSpecN
  · intro _ vs v spec
    obtain ⟨a, b, rfl, rfl⟩ := spec
    exact ⟨1, by omega, matchesAdd_sound r.sourceAt r.sourceChecked a b 0⟩
  · intro _ _ _ _ _ ev
    exact ev

/-- Relative FIR clock bound (slope `0`, slack `0`) for a guarded Goldilocks limb-addition
binding: both guard outcomes preserve execution depth and final heap, and the source FIR
addition takes one tick. -/
theorem guardedAddRelative {P : Program} {cert : ShapeCert} {sched : Schedule.CircuitSchedule}
    {g : FunId} {s : Source GLF} (r : RetainedAdd P cert sched g) {fuel : Nat}
    (checked : checkGuardedAdd s r fuel = true) :
    BigBoundSoundRelative P cert r.plan s.world g (qualified (funName g)) 0 0 := by
  simp only [checkGuardedAdd, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at checked
  obtain ⟨args, ret, bytes, kernel, prim, decoder, copied, wrapper⟩ := checked
  have chip : BigChipSpec P cert r.plan s.world g (qualified (funName g)) addSpec :=
    addBigChip (fun fd found => by rw [r.sourceAt] at found; cases found; exact args) ret
      (fun ha hb call => (GuardedGlAdd.guarded_add_of_checks r bytes kernel prim decoder copied wrapper
        ha hb call).2.2)
  apply BigBoundSoundRelative.ofChipAndBody chip.toBigChipSpecN
  · intro _ vs v spec
    obtain ⟨a, b, rfl, rfl⟩ := spec
    exact ⟨1, by omega, matchesAdd_sound r.sourceAt r.sourceChecked a b 0⟩
  · intro _ _ _ _ _ ev
    exact ev

/-- Recompute the nonempty lowering and validate the guarded addition binding against its
prepared source world. -/
def guardedAddPlan? (s : Source GLF) (P : Program) (cert : ShapeCert)
    (sched : Schedule.CircuitSchedule) (g : FunId) (fuel : Nat) : Option BigNatPlan := do
  let r ← selectRetainedAdd? P cert sched g
  if checkGuardedAdd s r fuel then some r.plan else none

theorem guardedAddRelative_of_plan {P : Program} {cert : ShapeCert} {sched : Schedule.CircuitSchedule}
    {g : FunId} {s : Source GLF} {fuel : Nat} {plan : BigNatPlan}
    (checked : guardedAddPlan? s P cert sched g fuel = some plan) :
    (∃ lp, BigNatLower.lowerProgramWithBigNat P cert sched true = .ok (lp, plan)) ∧
    plan.isEmpty = false ∧
    BigBoundSoundRelative P cert plan s.world g (qualified (funName g)) 0 0 := by
  cases hr : selectRetainedAdd? P cert sched g with
  | none => simp [guardedAddPlan?, hr] at checked
  | some r =>
    cases hc : checkGuardedAdd s r fuel with
    | false => simp [guardedAddPlan?, hr, hc] at checked
    | true =>
      have he : r.plan = plan := by simpa [guardedAddPlan?, hr, hc] using checked
      subst plan
      exact ⟨⟨r.program, r.compiled⟩, r.nonempty, guardedAddRelative r hc⟩

/-! ## Concrete Matcher Controls and Axiom Locks -/

private def sampleAddFun : Fir.Fun :=
  { key := .const 0 []
    params := [(0, .tobj), (1, .tobj)]
    vars := 4
    body := BigNatGlAdd.firBody }

private def sampleMulFun : Fir.Fun :=
  { key := .const 0 []
    params := [(0, .tobj), (1, .tobj)]
    vars := 4
    body := BigNatGlMul.firBody }

private def sampleLoweredAddFn : Lower.Fn :=
  { name := "f0"
    params := [("x", BigNatLower.limbsTy), ("y", BigNatLower.limbsTy)]
    result := BigNatLower.limbsTy
    body := BigNatGlAdd.boundBody "x" "y" "s" "r" }

#guard GoldilocksLimbMul.matchesAdd sampleAddFun == true
#guard GoldilocksLimbMul.matchesAdd sampleMulFun == false
#guard (BigNatGlAdd.layout? sampleLoweredAddFn).isSome == true
#guard (BigNatGlAdd.layout? { sampleLoweredAddFn with body := BigNatGlMul.boundBody "x" "y" "p" "r" }).isNone == true

/-- info: 'IxCC.AiurBackend.GuardedGlAdd.guarded_add_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GuardedGlAdd.guarded_add_of_checks

/-- info: 'IxCC.AiurBackend.SelectedAddContract.guardedAddRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedAddRelative

/-- info: 'IxCC.AiurBackend.SelectedAddContract.guardedAddRelative_of_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedAddRelative_of_plan

end IxCC.AiurBackend.SelectedAddContract
