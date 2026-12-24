import IxCCAiur.TypedWordBackward
import IxCCAiur.BigNatBindingContracts

/-! # UInt32 shifts at word slots of the nonempty BigNat lowering -/

set_option autoImplicit false

namespace IxCC.AiurBackend.BigNatWord32Shift

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open Fir (Program Arg Env evalRhs)
open Fir.Shape (ShapeCert)
open Lower (Fn Expr qualified qualifyExprF callE vE)
open TypedLower TypedGadgets BigNatLower BigNatWholeProof
open private TypedWordBackward.isU32Word_lt from IxCCAiur.TypedWordBackward

inductive Direction where
  | left | right
  deriving DecidableEq

def Direction.op : Direction → Src.WordOp
  | .left => .shiftLeft
  | .right => .shiftRight

def Direction.helper : Direction → String
  | .left => "u32_shl"
  | .right => "u32_shr"

/-- The count operand is reduced modulo the word width before either shift. -/
def Direction.result : Direction → Nat → Nat → Nat
  | .left, a, b => (a <<< (b % 32)) % U32.base
  | .right, a, b => a >>> (b % 32)

variable {F : Type} [Field F] [DecidableEq F]

/-- Check the helper bodies used by the pair-table UInt32 lowering. -/
def checkShiftWorld (s : Source F) (dir : Direction) : Bool :=
  World.checkTables s && TypedWorld.checkU32Functions s && checkU8FromFields s &&
  World.checkFunction s (split32_24Fn true) && World.checkFunction s (checkU24Fn true) &&
  World.checkFunction s (checkU56Fn true) && World.checkFunction s (subBorrow56Fn true) &&
  World.checkFunction s mul56Fn && World.checkFunction s divmod56Fn &&
  World.checkFunction s pow56LoopFn && World.checkFunction s pow56Fn &&
  match dir with
  | .left => World.checkFunction s u32MulFn && World.checkFunction s u32ShlFn
  | .right => World.checkFunction s u32ShrFn

private theorem hasFn {s : Source F} (f : Lower.Fn) (ok : World.checkFunction s f = true) :
    Gadgets.WorldHasFn s.world (qualified f.name) (f.params.map Prod.fst)
      (qualifyExprF F f.body) :=
  World.worldHasFn_of_check s (by simp [qualified, Lower.moduleName, String.toList_append]) ok

theorem helper_sound {s : Source F} (fc : FieldCompatible64 F) (dir : Direction)
    (checked : checkShiftWorld s dir = true) {a b : Nat} {wa wb out : SourceValue F} {h h' : Heap F}
    (ha : isU32Val a wa) (hb : isU32Val b wb)
    (ev : EvalFn s.world (qualified dir.helper) [wa, wb] h out h') :
    h' = h ∧ isU32Val (dir.result a b) out := by
  simp only [checkShiftWorld, Bool.and_eq_true, and_assoc] at checked
  obtain ⟨tables, fns, u8, split32, check24, check56, sub, mul, divmod, loop, pow, last⟩ := checked
  have bytes := byteCheckSpec_true_of_check tables u8
  have u32 := U32Contracts.ofCheck fc tables fns
  cases dir with
  | left =>
    simp only [Bool.and_eq_true] at last
    obtain ⟨mul32, shl⟩ := last
    exact TypedBackward.eval_u32_shl fc bytes u32 (hasFn _ split32) (hasFn _ check24)
      (hasFn _ check56) (hasFn _ sub) (hasFn _ mul) (hasFn _ divmod)
      (hasFn _ loop) (hasFn _ pow) (hasFn _ mul32) (hasFn _ shl) ha hb ev
  | right =>
    exact eval_u32_shr fc bytes u32 (hasFn _ split32) (hasFn _ check24)
      (hasFn _ check56) (hasFn _ sub) (hasFn _ mul) (hasFn _ divmod)
      (hasFn _ loop) (hasFn _ pow) (hasFn _ last) ha hb ev

/-- A successful helper call on related word operands realizes the FIR primitive and its
BigNat-plan value relation at the word result slot. The argument bound follows from the
four-byte representations, including for shift counts of 32 or greater. -/
theorem fir_primitive_of_call {s : Source F} (fc : FieldCompatible64 F) (dir : Direction)
    (checked : checkShiftWorld s dir = true) {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {ρ : Env} {x y : Arg} {a b : Nat} {wa wb out : SourceValue F} {h h' : Heap F}
    (ax : x.eval ρ = some (.lit (.nat a))) (ay : y.eval ρ = some (.lit (.nat b)))
    (ha : isU32Val a wa) (hb : isU32Val b wb)
    (ev : EvalFn s.world (qualified dir.helper) [wa, wb] h out h') :
    evalRhs P ρ (.prim (.word .w32 dir.op) [x,y]) = .ok (.lit (.nat (dir.result a b))) ∧
    BTVR P cert plan (bigFast P cert) h' (.base .w32) (.lit (.nat (dir.result a b))) out ∧ h' = h := by
  have hal := TypedWordBackward.isU32Word_lt ha
  have hbl := TypedWordBackward.isU32Word_lt hb
  obtain ⟨eq, word⟩ := helper_sound fc dir checked ha hb ev
  refine ⟨?_, .w32 word, eq⟩
  have ir (op : Src.WordOp) (arity : op.arity = 2) (nondecision : op.isDecision = false) :
      evalRhs P ρ (.prim (.word .w32 op) [x,y]) = .ok (.lit (.nat (op.eval .w32 a b).val)) := by
    simp [evalRhs, Fir.evalArgs, ax, ay, Fir.primResult, Fir.natArgs, Lam.Prim.sem, Lam.wordSem,
      arity, nondecision, hal, hbl]
  cases dir
  · exact ir .shiftLeft rfl rfl
  · exact ir .shiftRight rfl rfl

open private BigNatLower.bvmToTvm BigNatLower.isObjArg BigNatLower.isBigArg
  BigNatLower.wordOutRep BigNatLower.wordRepOf BigNatLower.liftBase from IxCCAiur.BigNatLower
open private TypedLower.tMark from IxCCAiur.TypedLower

private theorem lookup_base (vm : BVarMap) (x : Fir.Var) :
    (BigNatLower.bvmToTvm vm).lookup x = (vm.lookup x).map fun p => (p.1, p.2.toBaseRep) := by
  induction vm with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨k, nm, rep⟩
    change ((k, nm, rep.toBaseRep) :: BigNatLower.bvmToTvm tail).lookup x = _
    simp only [List.lookup]
    cases x == k <;> first | exact ih | rfl

/-- At two word-valued variables the BigNat lowering delegates to the word shift helper.
The word slots do not need heap loads, limb conversion or a bounded natural cast. -/
theorem shift_expr {cx : BigCx} {vm : BVarMap} {x y : Fir.Var} {nx ny : String}
    (hx : vm.lookup x = some (nx, .base .w32)) (hy : vm.lookup y = some (ny, .base .w32))
    (dir : Direction) {st st' : BState} {e : Lower.Expr}
    (compiled : tPrimBigE cx vm (.word .w32 dir.op) [.var x,.var y] (.base .w32) st = .ok (e,st')) :
    e = callE dir.helper [vE nx, vE ny] := by
  have hxb : (BigNatLower.bvmToTvm vm).lookup x = some (nx,.w32) := by rw [lookup_base, hx]; rfl
  have hyb : (BigNatLower.bvmToTvm vm).lookup y = some (ny,.w32) := by rw [lookup_base, hy]; rfl
  cases dir <;>
    simp [Direction.op, Direction.helper, tPrimBigE, BigNatLower.wordOutRep, BigNatLower.wordRepOf, BigNatLower.isObjArg, BigNatLower.isBigArg,
      hx, hy, coerceBigE, BigNatLower.liftBase, tPrimE, tArgE, tArgRaw, hxb, hyb, coerceE, TypedLower.tMark,
      bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure] at compiled ⊢ <;>
    exact compiled.1.symm

theorem big_shift_backward {s : Source F} (fc : FieldCompatible64 F) (dir : Direction)
    (checked : checkShiftWorld s dir = true) {cx : BigCx} {plan : BigNatPlan}
    {vm : BVarMap} {x y : Fir.Var} {nx ny : String}
    (hx : vm.lookup x = some (nx,.base .w32)) (hy : vm.lookup y = some (ny,.base .w32))
    {st st' : BState} {e : Lower.Expr}
    (compiled : tPrimBigE cx vm (.word .w32 dir.op) [.var x, .var y] (.base .w32) st = .ok (e,st'))
    {depth : Nat} {ρ : Env} {locals : Environment F Nat} {h h' : Heap F}
    {va vb : Fir.Val} {wa wb out : SourceValue F}
    (atX : ρ.get? x = some va) (atY : ρ.get? y = some vb)
    (atA : locals.find? (·.1 == nx) = some (nx,wa)) (atB : locals.find? (·.1 == ny) = some (ny,wb))
    (ra : BTVR cx.base.P cx.base.cert plan (bigFast cx.base.P cx.base.cert) h (.base .w32) va wa)
    (rb : BTVR cx.base.P cx.base.cert plan (bigFast cx.base.P cx.base.cert) h (.base .w32) vb wb)
    (ev : Backward.EvalExprN s.world depth [] locals (qualifyExprF F e) h out h') :
    ∃ v, evalRhs cx.base.P ρ (.prim (.word .w32 dir.op) [.var x,.var y]) = .ok v ∧
      BTVR cx.base.P cx.base.cert plan (bigFast cx.base.P cx.base.cert) h' (.base .w32) v out ∧ h' = h := by
  rw [shift_expr hx hy dir compiled] at ev
  have hq : Lower.qualifyName dir.helper = qualified dir.helper := by cases dir <;> rfl
  simp only [callE, vE, qualifyExprF, Lower.qualifyExpr, Aiur.Generic.Expr.map, List.map, hq] at ev
  obtain ⟨_,av,bv,_,_,_, ae,be,run⟩ := TypedBackward.evalExprN_call2_inv ev
  obtain ⟨aloc,rfl⟩ := Backward.evalExprN_var_inv ae
  obtain ⟨bloc,rfl⟩ := Backward.evalExprN_var_inv be
  have aeq : wa = av := (Prod.mk.inj (Option.some.inj (atA.symm.trans aloc))).2
  have beqv : wb = bv := (Prod.mk.inj (Option.some.inj (atB.symm.trans bloc))).2
  subst av
  subst bv
  cases ra with | w32 ha =>
  cases rb with | w32 hb =>
  exact ⟨_, fir_primitive_of_call fc dir checked (x := .var x) (y := .var y) atX atY ha hb run.toEvalFn⟩

/-- info: 'IxCC.AiurBackend.BigNatWord32Shift.big_shift_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms big_shift_backward

#guard Direction.left.result 3 32 == 3 && Direction.right.result 9 33 == 4
#guard Direction.left.result 0x80000001 33 == 2 && Direction.right.result 0x80000000 0xffffffff == 1

end IxCC.AiurBackend.BigNatWord32Shift
